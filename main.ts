// Two-phase Rubik's Cube solver with combined pruning tables and multi-view search.
// Written for make.fun rubiks-cube-solver-01-run-20261206 (Node 22, no dependencies).
//
// Method (Kociemba's two-phase algorithm, implemented from scratch):
//   Phase 1 drives twist, flip and UD-slice coordinates to the subgroup <U,D,R2,L2,F2,B2>.
//   Phase 2 solves inside the subgroup with corner/edge/slice permutation coordinates.
//   Pruning tables (BFS distances): slice x twist, slice x flip, twist x flip in phase 1;
//   slice-perm x corner-perm and slice-perm x edge-perm in phase 2.
//   The search tries several views of the cube (three choices of the phase axis, each also
//   inverted) and keeps the shortest solution found. Work is budgeted by node count, never
//   by the clock, so two runs write identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Corners: URF UFL ULB UBR DFR DLF DBL DRB. Edges: UR UF UL UB DR DF DL DB FR FL BL BR.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const FACE_LETTER = 'URFDLB';

// 3D coordinates (x=R, y=U, z=F) of each cubie position and the outward normals
// of its facelets, in the same order as the facelet tables above.
const CORNER_POS = [
  [1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1],
  [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1],
];
const CORNER_NORMALS = [
  [[0, 1, 0], [1, 0, 0], [0, 0, 1]], [[0, 1, 0], [0, 0, 1], [-1, 0, 0]],
  [[0, 1, 0], [-1, 0, 0], [0, 0, -1]], [[0, 1, 0], [0, 0, -1], [1, 0, 0]],
  [[0, -1, 0], [0, 0, 1], [1, 0, 0]], [[0, -1, 0], [-1, 0, 0], [0, 0, 1]],
  [[0, -1, 0], [0, 0, -1], [-1, 0, 0]], [[0, -1, 0], [1, 0, 0], [0, 0, -1]],
];
const EDGE_POS = [
  [1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1],
  [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1],
  [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1],
];
const EDGE_NORMALS = [
  [[0, 1, 0], [1, 0, 0]], [[0, 1, 0], [0, 0, 1]], [[0, 1, 0], [-1, 0, 0]], [[0, 1, 0], [0, 0, -1]],
  [[0, -1, 0], [1, 0, 0]], [[0, -1, 0], [0, 0, 1]], [[0, -1, 0], [-1, 0, 0]], [[0, -1, 0], [0, 0, -1]],
  [[0, 0, 1], [1, 0, 0]], [[0, 0, 1], [-1, 0, 0]], [[0, 0, -1], [-1, 0, 0]], [[0, 0, -1], [1, 0, 0]],
];

// Clockwise quarter turn of each face, as a rotation of the turned layer.
const FACE_ROT = [
  (v) => [-v[2], v[1], v[0]],   // U
  (v) => [v[0], v[2], -v[1]],   // R
  (v) => [v[1], -v[0], v[2]],   // F
  (v) => [v[2], v[1], -v[0]],   // D
  (v) => [v[0], -v[2], v[1]],   // L
  (v) => [-v[1], v[0], v[2]],   // B
];
const FACE_AXIS = [1, 0, 2, 1, 0, 2];
const FACE_LAYER = [1, 1, 1, -1, -1, -1];

function posIndex(list, v) {
  for (let i = 0; i < list.length; i++) {
    const p = list[i];
    if (p[0] === v[0] && p[1] === v[1] && p[2] === v[2]) return i;
  }
  throw new Error('no such position');
}
function normalIndex(list, v) {
  for (let i = 0; i < list.length; i++) {
    const p = list[i];
    if (p[0] === v[0] && p[1] === v[1] && p[2] === v[2]) return i;
  }
  throw new Error('no such normal');
}

// Cubie move tables for the 18 moves (move = face*3 + power-1, power 1..3 clockwise quarters).
// moveCp[m][to] = from; moveCo[m][to][co] = co'; likewise edges.
const moveCp = [], moveCo = [], moveEp = [], moveEo = [];
{
  const basic = [];
  for (let f = 0; f < 6; f++) {
    const rot = FACE_ROT[f], axis = FACE_AXIS[f], layer = FACE_LAYER[f];
    const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
    for (let p = 0; p < 8; p++) {
      const c = CORNER_POS[p];
      if (c[axis] !== layer) { cp[p] = p; co[p] = [0, 1, 2]; continue; }
      const q = posIndex(CORNER_POS, rot(c));
      cp[q] = p;
      co[q] = [0, 1, 2].map((o) => normalIndex(CORNER_NORMALS[q], rot(CORNER_NORMALS[p][o])));
    }
    for (let p = 0; p < 12; p++) {
      const c = EDGE_POS[p];
      if (c[axis] !== layer) { ep[p] = p; eo[p] = [0, 1]; continue; }
      const q = posIndex(EDGE_POS, rot(c));
      ep[q] = p;
      eo[q] = [0, 1].map((o) => normalIndex(EDGE_NORMALS[q], rot(EDGE_NORMALS[p][o])));
    }
    basic.push({ cp, co, ep, eo });
  }
  const compose = (a, b) => { // apply a, then b
    const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
    for (let to = 0; to < 8; to++) {
      const mid = b.cp[to];
      cp[to] = a.cp[mid];
      co[to] = [0, 1, 2].map((o) => b.co[to][a.co[mid][o]]);
    }
    for (let to = 0; to < 12; to++) {
      const mid = b.ep[to];
      ep[to] = a.ep[mid];
      eo[to] = [0, 1].map((o) => b.eo[to][a.eo[mid][o]]);
    }
    return { cp, co, ep, eo };
  };
  const ident = {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: Array.from({ length: 8 }, () => [0, 1, 2]),
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: Array.from({ length: 12 }, () => [0, 1]),
  };
  for (let f = 0; f < 6; f++) {
    let cur = ident;
    for (let pw = 1; pw <= 3; pw++) {
      cur = compose(cur, basic[f]);
      moveCp.push(cur.cp); moveCo.push(cur.co); moveEp.push(cur.ep); moveEo.push(cur.eo);
    }
  }
}

function applyMove(cube, m) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const mcp = moveCp[m], mco = moveCo[m], mep = moveEp[m], meo = moveEo[m];
  for (let to = 0; to < 8; to++) { const fr = mcp[to]; cp[to] = cube.cp[fr]; co[to] = mco[to][cube.co[fr]]; }
  for (let to = 0; to < 12; to++) { const fr = mep[to]; ep[to] = cube.ep[fr]; eo[to] = meo[to][cube.eo[fr]]; }
  return { cp, co, ep, eo };
}

function parseFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const cols = CORNER_FACELET[i].map((f) => s[f]);
    const j = CORNER_COLOR.findIndex((c) => cols.every((x) => c.includes(x)));
    if (j < 0) throw new Error('bad corner');
    cp[i] = j;
    co[i] = cols.indexOf(CORNER_COLOR[j][0]);
  }
  for (let i = 0; i < 12; i++) {
    const cols = EDGE_FACELET[i].map((f) => s[f]);
    const j = EDGE_COLOR.findIndex((c) => cols.every((x) => c.includes(x)));
    if (j < 0) throw new Error('bad edge');
    ep[i] = j;
    eo[i] = cols[0] === EDGE_COLOR[j][0] ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

function invertCube(cube) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[cube.cp[i]] = i; co[cube.cp[i]] = (3 - cube.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[cube.ep[i]] = i; eo[cube.ep[i]] = cube.eo[i]; }
  return { cp, co, ep, eo };
}

// Whole-cube rotation views: rotate every facelet's position and normal, re-read the cube.
// Returns { cube, faceMap } where a move on view-face f is the original move on face faceMap[f].
function rotateView(facelets, rot) {
  // facelet -> (pos, normal): rebuild from cubie tables plus centres.
  const out = new Array(54);
  const faceOfNormal = (n) => {
    if (n[1] === 1) return 0; if (n[0] === 1) return 1; if (n[2] === 1) return 2;
    if (n[1] === -1) return 3; if (n[0] === -1) return 4; return 5;
  };
  const faceletAt = (pos, normal) => {
    const f = faceOfNormal(normal);
    // find facelet index with this pos+normal among corner/edge/centre tables
    for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) {
      const p = CORNER_POS[i], nm = CORNER_NORMALS[i][n];
      if (p[0] === pos[0] && p[1] === pos[1] && p[2] === pos[2] && nm[0] === normal[0] && nm[1] === normal[1] && nm[2] === normal[2]) return CORNER_FACELET[i][n];
    }
    for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) {
      const p = EDGE_POS[i], nm = EDGE_NORMALS[i][n];
      if (p[0] === pos[0] && p[1] === pos[1] && p[2] === pos[2] && nm[0] === normal[0] && nm[1] === normal[1] && nm[2] === normal[2]) return EDGE_FACELET[i][n];
    }
    return f * 9 + 4;
  };
  const place = (pos, normal, ch) => { out[faceletAt(rot(pos), rot(normal))] = ch; };
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) place(CORNER_POS[i], CORNER_NORMALS[i][n], facelets[CORNER_FACELET[i][n]]);
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) place(EDGE_POS[i], EDGE_NORMALS[i][n], facelets[EDGE_FACELET[i][n]]);
  for (let f = 0; f < 6; f++) {
    const n = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]][f];
    out[faceOfNormal(rot(n)) * 9 + 4] = facelets[f * 9 + 4];
  }
  // The rotated cube's centres carry the original colours, so relabel colours by centre:
  // view colour of face f = original face whose centre rotated onto f.
  const relabel = new Array(6);
  for (let f = 0; f < 6; f++) relabel[FACE_LETTER.indexOf(out[f * 9 + 4])] = FACE_LETTER[f];
  const view = out.map((ch) => relabel[FACE_LETTER.indexOf(ch)]).join('');
  // A turn of view-face f turns the original face whose outward normal rotates to f's normal.
  const faceMap = new Array(6);
  for (let g = 0; g < 6; g++) {
    const n = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]][g];
    faceMap[faceOfNormal(rot(n))] = g;
  }
  return { cube: parseFacelets(view), faceMap };
}

// ---------------------------------------------------------------- coordinates
const C = [];
for (let n = 0; n <= 12; n++) { C.push(new Array(13).fill(0)); C[n][0] = 1; for (let k = 1; k <= n; k++) C[n][k] = C[n - 1][k - 1] + C[n - 1][k]; }
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function flipOf(eo) { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + eo[i]; return t; }
function sliceOf(ep) {
  let s = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { s += C[i][k + 1]; k++; }
  return s;
}
const SLICE_GOAL = sliceOf([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
function permOf(p, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++;
    idx += cnt * FACT[n - 1 - i];
  }
  return idx;
}
function permFrom(idx, n, base) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(base + i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const k = Math.floor(idx / f);
    idx -= k * f;
    p[i] = avail.splice(k, 1)[0];
  }
  return p;
}

// Move tables per coordinate.
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
for (let t = 0; t < 2187; t++) {
  const co = new Array(8);
  let x = t, sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = x % 3; x = Math.floor(x / 3); sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
  for (let m = 0; m < 18; m++) {
    const nco = new Array(8);
    for (let to = 0; to < 8; to++) nco[to] = moveCo[m][to][co[moveCp[m][to]]];
    twistMove[t * 18 + m] = twistOf(nco);
  }
}
for (let t = 0; t < 2048; t++) {
  const eo = new Array(12);
  let x = t, sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = x % 2; x = Math.floor(x / 2); sum += eo[i]; }
  eo[11] = sum % 2;
  for (let m = 0; m < 18; m++) {
    const neo = new Array(12);
    for (let to = 0; to < 12; to++) neo[to] = moveEo[m][to][eo[moveEp[m][to]]];
    flipMove[t * 18 + m] = flipOf(neo);
  }
}
for (let s = 0; s < 495; s++) {
  // decode combination: positions of slice cubies
  const pos = [];
  let x = s;
  for (let k = 4; k >= 1; k--) {
    let i = k - 1;
    while (C[i + 1][k] <= x) i++;
    pos.push(i);
    x -= C[i][k];
  }
  const ep = new Array(12);
  let si = 0, ui = 0;
  const set = new Set(pos);
  for (let i = 0; i < 12; i++) ep[i] = set.has(i) ? 8 + si++ : ui++;
  for (let m = 0; m < 18; m++) {
    const nep = new Array(12);
    for (let to = 0; to < 12; to++) nep[to] = ep[moveEp[m][to]];
    sliceMove[s * 18 + m] = sliceOf(nep);
  }
}

// Phase-2 moves: U,U2,U' D,D2,D' R2 L2 F2 B2 (move indices into the 18).
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const cornerMove = new Uint16Array(40320 * 10);
const udEdgeMove = new Uint16Array(40320 * 10);
const slicePermMove = new Uint16Array(24 * 10);
for (let i = 0; i < 40320; i++) {
  const cp = permFrom(i, 8, 0);
  const ep8 = permFrom(i, 8, 0);
  for (let k = 0; k < 10; k++) {
    const m = P2_MOVES[k];
    const ncp = new Array(8);
    for (let to = 0; to < 8; to++) ncp[to] = cp[moveCp[m][to]];
    cornerMove[i * 10 + k] = permOf(ncp, 8);
    const nep = new Array(12);
    const epFull = ep8.concat([8, 9, 10, 11]);
    for (let to = 0; to < 12; to++) nep[to] = epFull[moveEp[m][to]];
    udEdgeMove[i * 10 + k] = permOf(nep.slice(0, 8), 8);
  }
}
for (let i = 0; i < 24; i++) {
  const sp = permFrom(i, 4, 8);
  const epFull = [0, 1, 2, 3, 4, 5, 6, 7].concat(sp);
  for (let k = 0; k < 10; k++) {
    const m = P2_MOVES[k];
    const nep = new Array(12);
    for (let to = 0; to < 12; to++) nep[to] = epFull[moveEp[m][to]];
    slicePermMove[i * 10 + k] = permOf(nep.slice(8).map((v) => v - 8), 4);
  }
}

// ---------------------------------------------------------------- pruning tables (BFS)
function bfs(size, goal, moves, step) {
  const dist = new Uint8Array(size).fill(255);
  dist[goal] = 0;
  const queue = new Int32Array(size);
  queue[0] = goal;
  let head = 0, tail = 1, d = 0, levelEnd = 1;
  while (head < tail) {
    d++;
    while (head < levelEnd) {
      const s = queue[head++];
      for (let k = 0; k < moves; k++) {
        const ns = step(s, k);
        if (dist[ns] === 255) { dist[ns] = d; queue[tail++] = ns; }
      }
    }
    levelEnd = tail;
  }
  return dist;
}
const pruneST = bfs(2187 * 495, 0 * 495 + SLICE_GOAL, 18, (s, m) => twistMove[Math.floor(s / 495) * 18 + m] * 495 + sliceMove[(s % 495) * 18 + m]);
const pruneSF = bfs(2048 * 495, 0 * 495 + SLICE_GOAL, 18, (s, m) => flipMove[Math.floor(s / 495) * 18 + m] * 495 + sliceMove[(s % 495) * 18 + m]);
const pruneTF = bfs(2187 * 2048, 0, 18, (s, m) => twistMove[Math.floor(s / 2048) * 18 + m] * 2048 + flipMove[(s % 2048) * 18 + m]);
const pruneSC = bfs(24 * 40320, 0, 10, (s, k) => slicePermMove[Math.floor(s / 40320) * 10 + k] * 40320 + cornerMove[(s % 40320) * 10 + k]);
const pruneSE = bfs(24 * 40320, 0, 10, (s, k) => slicePermMove[Math.floor(s / 40320) * 10 + k] * 40320 + udEdgeMove[(s % 40320) * 10 + k]);

// ---------------------------------------------------------------- search
const AXIS = [0, 1, 2, 0, 1, 2]; // U/D, R/L, F/B pairs share an axis index
let nodes = 0;
let nodeBudget = 0;
let attemptCap = 0;
let bestLen = 99;
let bestMoves = null;

// Cubie stacks per phase-1 depth (no allocation inside the search).
const MAXD = 26;
const cpStack = [], coStack = [], epStack = [], eoStack = [];
for (let d = 0; d < MAXD; d++) {
  cpStack.push(new Int8Array(8)); coStack.push(new Int8Array(8));
  epStack.push(new Int8Array(12)); eoStack.push(new Int8Array(12));
}
// Flat move tables for the search hot loop.
const moveCpF = new Int8Array(18 * 8);
const moveCoF = new Int8Array(18 * 8 * 3);
const moveEpF = new Int8Array(18 * 12);
const moveEoF = new Int8Array(18 * 12 * 2);
for (let m = 0; m < 18; m++) {
  for (let to = 0; to < 8; to++) {
    moveCpF[m * 8 + to] = moveCp[m][to];
    for (let o = 0; o < 3; o++) moveCoF[(m * 8 + to) * 3 + o] = moveCo[m][to][o];
  }
  for (let to = 0; to < 12; to++) {
    moveEpF[m * 12 + to] = moveEp[m][to];
    for (let o = 0; o < 2; o++) moveEoF[(m * 12 + to) * 2 + o] = moveEo[m][to][o];
  }
}
function applyInto(depth, m) {
  const scp = cpStack[depth], sco = coStack[depth], sep = epStack[depth], seo = eoStack[depth];
  const dcp = cpStack[depth + 1], dco = coStack[depth + 1], dep = epStack[depth + 1], deo = eoStack[depth + 1];
  const cb = m * 8, eb = m * 12;
  for (let to = 0; to < 8; to++) { const fr = moveCpF[cb + to]; dcp[to] = scp[fr]; dco[to] = moveCoF[(cb + to) * 3 + sco[fr]]; }
  for (let to = 0; to < 12; to++) { const fr = moveEpF[eb + to]; dep[to] = sep[fr]; deo[to] = moveEoF[(eb + to) * 2 + seo[fr]]; }
}
function permOfArr(a, off, n, sub) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let cnt = 0;
    const v = a[off + i] - sub;
    for (let j = i + 1; j < n; j++) if (a[off + j] - sub < v) cnt++;
    idx += cnt * FACT[n - 1 - i];
  }
  return idx;
}

const path2 = new Int8Array(26);
const bestPath2 = new Int8Array(26);
let foundDepth2 = -1;
const kid2K = new Int32Array(MAXD * 10);
const kid2H = new Int32Array(MAXD * 10);
function h2(cpIdx, udIdx, spIdx) {
  const a = pruneSC[spIdx * 40320 + cpIdx];
  const b = pruneSE[spIdx * 40320 + udIdx];
  return a > b ? a : b;
}
function dfs2(cpIdx, udIdx, spIdx, depth, limit, lastAxis) {
  nodes++;
  if (nodes > attemptCap) return false;
  const h = h2(cpIdx, udIdx, spIdx);
  if (depth + h > limit) return false;
  if (h === 0) { foundDepth2 = depth; return true; }
  const base = depth * 10;
  let nk = 0;
  for (let k = 0; k < 10; k++) {
    const m = P2_MOVES[k];
    const axis = AXIS[(m / 3) | 0];
    if (axis === lastAxis) continue;
    const ncp = cornerMove[cpIdx * 10 + k], nud = udEdgeMove[udIdx * 10 + k], nsp = slicePermMove[spIdx * 10 + k];
    const nh = h2(ncp, nud, nsp);
    if (depth + 1 + nh > limit) continue;
    let i = nk++;
    while (i > 0 && (kid2H[base + i - 1] > nh || (kid2H[base + i - 1] === nh && kid2K[base + i - 1] > k))) {
      kid2H[base + i] = kid2H[base + i - 1]; kid2K[base + i] = kid2K[base + i - 1];
      i--;
    }
    kid2H[base + i] = nh; kid2K[base + i] = k;
  }
  for (let i = 0; i < nk; i++) {
    const k = kid2K[base + i];
    const m = P2_MOVES[k];
    path2[depth] = m;
    if (dfs2(cornerMove[cpIdx * 10 + k], udEdgeMove[udIdx * 10 + k], slicePermMove[spIdx * 10 + k], depth + 1, limit, AXIS[(m / 3) | 0])) return true;
    if (nodes > attemptCap) return false;
  }
  return false;
}
// mode 'first': one depth-limited search, returns the first solution found.
// mode 'tighten': IDA* from the lower bound up to maxDepth, returns the optimal
// phase-2 length within maxDepth, or -1 when none exists (conclusive unless capped).
function phase2Search(cpIdx, udIdx, spIdx, maxDepth, mode) {
  const lb = h2(cpIdx, udIdx, spIdx);
  if (mode === 'first') {
    foundDepth2 = -1;
    if (dfs2(cpIdx, udIdx, spIdx, 0, Math.min(maxDepth, 18), -1)) return foundDepth2;
    return -1;
  }
  for (let limit = lb; limit <= maxDepth; limit++) {
    foundDepth2 = -1;
    if (dfs2(cpIdx, udIdx, spIdx, 0, limit, -1)) return foundDepth2;
    if (nodes > attemptCap) return -1;
  }
  return -1;
}

// Phase-1 endpoints: collected by DFS and by greedy walks, then tried in phase 2
// in order of (depth + phase-2 lower bound). Endpoints are deduplicated by their
// phase-2 coordinates; attempts that hit their node cap stay eligible for a retry
// with a larger cap.
let endpoints = [];
let endpointKeys = new Set();
let collectCap = 0;
const ATTEMPT_NODES = 20000;
const ATTEMPT_NODES_BIG = 150000;

function h1(twist, flip, slice) {
  return Math.max(pruneST[twist * 495 + slice], pruneSF[flip * 495 + slice], pruneTF[twist * 2048 + flip]);
}

function collectEndpoint(depth, path1) {
  // Reconstruct the cubie at the endpoint from the root cube and the path.
  for (let i = 0; i < depth; i++) applyInto(i, path1[i]);
  const cpIdx = permOfArr(cpStack[depth], 0, 8, 0);
  const udIdx = permOfArr(epStack[depth], 0, 8, 0);
  const spIdx = permOfArr(epStack[depth], 8, 4, 8);
  const key = (cpIdx * 40320 + udIdx) * 24 + spIdx;
  if (endpointKeys.has(key)) return;
  const lb = h2(cpIdx, udIdx, spIdx);
  if (depth + lb >= bestLen) return;
  endpointKeys.add(key);
  endpoints.push({ depth, path: Array.from(path1.slice(0, depth)), cpIdx, udIdx, spIdx, lb, tried: 0 });
}

const FACE_OF = new Int8Array(18);
const AXIS_OF = new Int8Array(18);
for (let m = 0; m < 18; m++) { FACE_OF[m] = (m / 3) | 0; AXIS_OF[m] = AXIS[FACE_OF[m]]; }
const sT = new Int32Array(MAXD * 18);
const sF = new Int32Array(MAXD * 18);
const sS = new Int32Array(MAXD * 18);
const sH = new Int32Array(MAXD * 18);
const oM = new Int32Array(MAXD * 18);
const oT = new Int32Array(MAXD * 18);
const oF = new Int32Array(MAXD * 18);
const oS = new Int32Array(MAXD * 18);
const oH = new Int32Array(MAXD * 18);
const startsArr = new Int32Array(MAXD * 16);

function dfs1(twist, flip, slice, h, depth, bound, lastAxis, lastFace, path1) {
  nodes++;
  if (nodes > nodeBudget || endpoints.length >= collectCap) return;
  if (depth + h > bound) return;
  if (h === 0) { collectEndpoint(depth, path1); return; }
  const tBase = twist * 18, fBase = flip * 18, sBase = slice * 18;
  const d1 = depth + 1;
  const rem = bound - d1;
  for (let m = 0; m < 18; m++) {
    const face = FACE_OF[m];
    if (face === lastFace) continue;
    if (AXIS_OF[m] === lastAxis && face < lastFace) continue;
    const nt = twistMove[tBase + m], nf = flipMove[fBase + m], ns = sliceMove[sBase + m];
    let nh = pruneST[nt * 495 + ns];
    if (nh > rem) continue;
    const hsf = pruneSF[nf * 495 + ns];
    if (hsf > nh) { nh = hsf; if (nh > rem) continue; }
    const htf = pruneTF[nt * 2048 + nf];
    if (htf > nh) { nh = htf; if (nh > rem) continue; }
    path1[depth] = m;
    dfs1(nt, nf, ns, nh, d1, bound, AXIS_OF[m], face, path1);
    if (nodes > nodeBudget || endpoints.length >= collectCap) return;
  }
}

// Deterministic PRNG (mulberry32) for greedy walks; seeded from the cube itself.
function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6D2B79F5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function greedyWalk(twist0, flip0, slice0, rand, path1) {
  let twist = twist0, flip = flip0, slice = slice0;
  let lastAxis = -1, lastFace = -1, depth = 0;
  let h = h1(twist, flip, slice);
  while (h > 0 && depth < 22) {
    nodes++;
    if (nodes > nodeBudget) return;
    // Candidate moves preferring the smallest resulting heuristic; ties and the
    // occasional uphill step (nh = h + 1, for deeper endpoints) come from the PRNG.
    const uphill = rand() < 0.18;
    let bestH = 99;
    const candM = [], candT = [], candF = [], candS = [], candH = [];
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      const axis = AXIS[face];
      if (axis === lastAxis && face < lastFace) continue;
      const nt = twistMove[twist * 18 + m], nf = flipMove[flip * 18 + m], ns = sliceMove[slice * 18 + m];
      const nh = h1(nt, nf, ns);
      if (nh > h + (uphill ? 1 : 0)) continue;
      if (nh < bestH) { bestH = nh; candM.length = 0; candT.length = 0; candF.length = 0; candS.length = 0; candH.length = 0; }
      if (nh === bestH || (uphill && nh === bestH + 1)) { candM.push(m); candT.push(nt); candF.push(nf); candS.push(ns); candH.push(nh); }
    }
    if (!candM.length) return;
    const pick = Math.floor(rand() * candM.length);
    const m = candM[pick];
    path1[depth] = m;
    twist = candT[pick]; flip = candF[pick]; slice = candS[pick];
    lastAxis = AXIS[(m / 3) | 0]; lastFace = (m / 3) | 0;
    depth++;
    h = candH[pick];
  }
  if (h === 0) collectEndpoint(depth, path1);
}

function attemptEndpoints() {
  endpoints.sort((a, b) => (a.depth + a.lb) - (b.depth + b.lb) || a.depth - b.depth);
  for (const ep of endpoints) {
    if (nodes > nodeBudget || bestLen <= 14) return;
    if (ep.depth + ep.lb >= bestLen) continue;
    if (ep.tried >= 2) continue;
    const promising = ep.depth + ep.lb <= bestLen - 3;
    const cap = promising ? ATTEMPT_NODES_BIG : ATTEMPT_NODES;
    if (ep.tried === 1 && !promising) continue;
    ep.tried++;
    const before = nodes;
    attemptCap = Math.min(nodeBudget, nodes + cap);
    const mode = bestLen >= 99 ? 'first' : 'tighten';
    const len2 = phase2Search(ep.cpIdx, ep.udIdx, ep.spIdx, Math.min(bestLen - ep.depth - 1, 24), mode);
    if (len2 >= 0) {
      bestLen = ep.depth + len2;
      bestMoves = ep.path.concat(Array.from(path2.slice(0, len2)));
      ep.tried = 2;
    } else if (nodes <= before + cap && nodes < nodeBudget) {
      ep.tried = 2; // proven: no phase-2 solution within the limit
    }
  }
}

function solveView(cube, budget) {
  nodes = 0;
  nodeBudget = budget;
  cpStack[0].set(cube.cp); coStack[0].set(cube.co);
  epStack[0].set(cube.ep); eoStack[0].set(cube.eo);
  const twist = twistOf(cube.co), flip = flipOf(cube.eo), slice = sliceOf(cube.ep);
  const lb = h1(twist, flip, slice);
  const path1 = new Int8Array(26);
  endpointKeys = new Set();
  endpoints = [];
  // Round 0: shallow DFS for a first solution.
  collectCap = 400;
  dfs1(twist, flip, slice, lb, 0, lb, -1, -1, path1);
  attemptEndpoints();
  // Hash of the cube seeds the walks.
  let hash = 2166136261;
  for (const v of cube.cp) hash = Math.imul(hash ^ v, 16777619);
  for (const v of cube.ep) hash = Math.imul(hash ^ v, 16777619);
  for (const v of cube.co) hash = Math.imul(hash ^ v, 16777619);
  for (const v of cube.eo) hash = Math.imul(hash ^ v, 16777619);
  let walkIdx = 0;
  for (let bound = lb + 1; bound < bestLen && bound <= 20 && nodes <= nodeBudget && bestLen > 14; bound++) {
    collectCap = endpoints.length + 25000;
    dfs1(twist, flip, slice, lb, 0, bound, -1, -1, path1);
    for (let w = 0; w < 2000 && nodes <= nodeBudget; w++) {
      greedyWalk(twist, flip, slice, mulberry32(hash ^ Math.imul(walkIdx + 1, 2654435761)), path1);
      walkIdx++;
    }
    attemptEndpoints();
  }
  // Final pass: retry the most promising inconclusive endpoints with big caps.
  if (nodes <= nodeBudget && bestLen > 14) attemptEndpoints();
  return nodes;
}

function moveName(m) {
  const pw = (m % 3) + 1;
  return FACE_LETTER[Math.floor(m / 3)] + (pw === 2 ? '2' : pw === 3 ? "'" : '');
}
function invertMoves(moves) {
  return moves.slice().reverse().map((m) => Math.floor(m / 3) * 3 + (2 - (m % 3)));
}

const ROT_X = (v) => [v[0], -v[2], v[1]];
const ROT_Z = (v) => [-v[1], v[0], v[2]];

function solveCube(facelets, totalBudget) {
  const cube = parseFacelets(facelets);
  bestLen = 99;
  bestMoves = null;
  let remaining = totalBudget;
  const views = [];
  views.push({ cube, map: null, inv: false });
  views.push({ cube: invertCube(cube), map: null, inv: true });
  for (const rot of [ROT_X, ROT_Z]) {
    const v = rotateView(facelets, rot);
    views.push({ cube: v.cube, map: v.faceMap, inv: false });
    views.push({ cube: invertCube(v.cube), map: v.faceMap, inv: true });
  }
  const weights = [30, 30, 15, 15, 5, 5];
  let tpRemaining = totalBudget;
  for (let vi = 0; vi < views.length; vi++) {
    const view = views[vi];
    if (bestLen <= 14 || tpRemaining <= 0) break;
    let wsum = 0;
    for (let j = vi; j < views.length; j++) wsum += weights[j];
    const share = Math.ceil((tpRemaining * weights[vi]) / wsum);
    const before = bestMoves;
    const used = solveView(view.cube, share);
    tpRemaining -= used;
    if (bestMoves !== before && bestMoves) {
      // translate the winning moves back to the original frame
      let moves = bestMoves;
      if (view.inv) moves = invertMoves(moves);
      if (view.map) moves = moves.map((m) => view.map[Math.floor(m / 3)] * 3 + (m % 3));
      bestMoves = moves;
    }
  }
  if (!bestMoves) {
    // Fallback: a long first-solution search (should never trigger with sane budgets).
    bestLen = 99;
    solveView(cube, 60000000);
    if (!bestMoves) bestMoves = [];
  }
  return bestMoves.map(moveName).join(' ');
}

// ---------------------------------------------------------------- main
const NODE_BUDGET_PER_CUBE = 5000000;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const solution = solveCube(facelets, NODE_BUDGET_PER_CUBE);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solution + '\n');
}
