// Nonogram solver for make.fun competition nonogram-solver-01-run-20261202.
// "kerjain yg bener bukan asal jadi" — built properly, not thrown together.
//
// Method, from first principles:
//   1. Line propagation to a fixed point. For each row/column, an exact
//      dynamic program over its clue blocks finds every cell that is the
//      same in all placements consistent with the cells already known, and
//      fixes those cells. Repeat until nothing changes.
//   2. Deterministic backtracking search. When propagation stalls, branch
//      on the placements of the most constrained unknown line (fewest
//      placements), propagate after each choice, backtrack on contradiction.
//   3. A deterministic work budget shared across all 10 instances caps the
//      search. No wall clock, no randomness, no environment reads: two runs
//      write byte-identical output.
//
// Plain JavaScript in a .ts file (Node 22 runs it as-is; erasable syntax
// only). Only Node built-ins. Input /input/<id>/puzzle.txt (or
// MAKEFUN_INPUT_DIR), output /output/<id>/solution.txt (or
// MAKEFUN_OUTPUT_DIR).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ----- deterministic work budget (shared across all instances) -----
let WORK = 0;
let WORK_LIMIT = 22000000;
const PER_INSTANCE_MAX = 13000000; // one puzzle may never take more than this
const RESERVE_PER = 150000; // work kept per remaining instance for a plain pass
let WORK_DEADLINE = 0; // per-instance cap, set before each instance
const BUDGET = Symbol('budget');

// ----- reusable scratch (analyzeLine is never re-entrant) -----
const MAXN = 80; // longest line: puzzles are at most 70 a side
const MAXK = 40; // most blocks in a line of 70 cells
const STRIDE = MAXN + 1;
const P = new Uint8Array((MAXK + 1) * STRIDE); // prefix feasibility
const S = new Uint8Array((MAXK + 1) * STRIDE); // suffix feasibility
const CNT = new Float64Array((MAXK + 1) * STRIDE); // placement counts
const filledPref = new Int32Array(STRIDE);
const emptyPref = new Int32Array(STRIDE);
const validStart = new Uint8Array(MAXK * MAXN); // validStart[j][s]
const COUNT_CAP = 1000000;
const ENUM_CAP = 96; // only enumerate a line's placements when count <= this

// Analyze one line exactly.
//   cells: Int8Array length n, values UNKNOWN/FILLED/EMPTY
//   clue:  block lengths, [] for an empty clue
//   forced: Int8Array length n, output: UNKNOWN/FILLED/EMPTY per cell
// Returns the number of placements consistent with the known cells
// (capped at COUNT_CAP), or -1 when the line has no valid placement.
// After the call, validStart holds, per block, which starts can occur in
// some valid placement, and P/S hold the prefix/suffix tables.
function analyzeLine(cells, clue, n, forced) {
  const k = clue.length;
  const stride = n + 1;
  filledPref[0] = 0;
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) {
    filledPref[i + 1] = filledPref[i] + (cells[i] === FILLED ? 1 : 0);
    emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  // P[j][i]: blocks 0..j-1 fit in cells [0..i), every filled cell there covered.
  for (let i = 0; i <= n; i++) P[i] = filledPref[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const b = clue[j - 1];
    const row = j * stride;
    const prev = (j - 1) * stride;
    for (let i = 0; i <= n; i++) {
      let v = 0;
      if (i > 0 && P[row + i - 1] && cells[i - 1] !== FILLED) v = 1; // skip cell i-1
      if (v === 0 && i >= b) {
        const s = i - b; // block j-1 ends at i-1, occupies [s..i)
        if (emptyPref[i] - emptyPref[s] === 0) {
          if (s === 0) { if (j === 1) v = 1; }
          else if (cells[s - 1] !== FILLED && P[prev + s - 1]) v = 1;
        }
      }
      P[row + i] = v;
    }
  }
  // S[j][i]: blocks j..k-1 fit in cells [i..n), every filled cell there covered.
  for (let i = 0; i <= n; i++) S[k * stride + i] = filledPref[n] - filledPref[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const b = clue[j];
    const row = j * stride;
    const next = (j + 1) * stride;
    for (let i = n; i >= 0; i--) {
      let v = 0;
      if (i < n && S[row + i + 1] && cells[i] !== FILLED) v = 1; // skip cell i
      if (v === 0 && i + b <= n) {
        if (emptyPref[i + b] - emptyPref[i] === 0) {
          const e = i + b; // block j occupies [i..e), e is the separator
          if (e === n) { if (j === k - 1) v = 1; }
          else if (cells[e] !== FILLED && S[next + e + 1]) v = 1;
        }
      }
      S[row + i] = v;
    }
  }
  if (!P[k * stride + n]) return -1;
  // Valid starts per block: prefix feasible, block cells not empty, suffix feasible.
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    const base = j * MAXN;
    for (let s = 0; s + b <= n; s++) {
      let ok = emptyPref[s + b] - emptyPref[s] === 0;
      if (ok) {
        if (s === 0) ok = j === 0;
        else ok = cells[s - 1] !== FILLED && P[j * stride + s - 1] === 1;
      }
      if (ok) {
        const e = s + b;
        if (e === n) ok = j === k - 1;
        else ok = cells[e] !== FILLED && S[(j + 1) * stride + e + 1] === 1;
      }
      validStart[base + s] = ok ? 1 : 0;
    }
    for (let s = n - b + 1; s < MAXN; s++) validStart[base + s] = 0;
  }
  // Placement count, capped (counts only placements consistent with known cells).
  for (let i = 0; i <= n; i++) CNT[i] = filledPref[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const b = clue[j - 1];
    const row = j * stride;
    const prev = (j - 1) * stride;
    for (let i = 0; i <= n; i++) {
      let v = 0;
      if (i > 0 && cells[i - 1] !== FILLED) v += CNT[row + i - 1];
      if (i >= b) {
        const s = i - b;
        if (emptyPref[i] - emptyPref[s] === 0) {
          if (s === 0) { if (j === 1) v += 1; }
          else if (cells[s - 1] !== FILLED) v += CNT[prev + s - 1];
        }
      }
      CNT[row + i] = v > COUNT_CAP ? COUNT_CAP : v;
    }
  }
  const count = CNT[k * stride + n];
  // Forced cells: filled in every placement, empty in every placement, or neither.
  for (let p = 0; p < n; p++) {
    let pf = 0;
    for (let j = 0; j < k && !pf; j++) {
      const b = clue[j];
      const base = j * MAXN;
      const lo = p - b + 1 < 0 ? 0 : p - b + 1;
      for (let s = lo; s <= p; s++) {
        if (s + b <= n && validStart[base + s]) { pf = 1; break; }
      }
    }
    let pe = 0;
    for (let j = 0; j <= k; j++) {
      if (P[j * stride + p] && S[j * stride + p + 1]) { pe = 1; break; }
    }
    forced[p] = pf ? (pe ? UNKNOWN : FILLED) : (pe ? EMPTY : -1);
    if (forced[p] === -1) return -1;
  }
  return count;
}

// Propagate every line to a fixed point, mutating grid in place.
// state: { unknown, rowCount, colCount } — rowCount/colCount hold each
// line's placement count from its latest analysis (current at a fixed point).
// Returns 'solved' | 'stalled' | 'contradiction' | 'budget'.
function propagate(grid, W, H, rowClues, colClues, state) {
  const lineCells = new Int8Array(MAXN);
  const forced = new Int8Array(MAXN);
  const total = W + H;
  const inQueue = new Uint8Array(total);
  const q = [];
  for (let i = 0; i < total; i++) { q.push(i); inQueue[i] = 1; }
  let head = 0;
  while (head < q.length) {
    const id = q[head++];
    inQueue[id] = 0;
    let n;
    let clue;
    let isRow;
    if (id < H) {
      isRow = true; n = W; clue = rowClues[id];
      for (let x = 0; x < W; x++) lineCells[x] = grid[id * W + x];
    } else {
      isRow = false; n = H; clue = colClues[id - H];
      const x = id - H;
      for (let y = 0; y < H; y++) lineCells[y] = grid[y * W + x];
    }
    WORK += n;
    if (WORK >= WORK_DEADLINE) return 'budget';
    const count = analyzeLine(lineCells, clue, n, forced);
    if (count < 0) return 'contradiction';
    if (isRow) state.rowCount[id] = count; else state.colCount[id - H] = count;
    if (isRow) {
      for (let x = 0; x < W; x++) {
        const f = forced[x];
        if (f !== UNKNOWN && grid[id * W + x] === UNKNOWN) {
          grid[id * W + x] = f;
          state.unknown--;
          const cid = H + x;
          if (!inQueue[cid]) { q.push(cid); inQueue[cid] = 1; }
        }
      }
    } else {
      const x = id - H;
      for (let y = 0; y < H; y++) {
        const f = forced[y];
        if (f !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = f;
          state.unknown--;
          if (!inQueue[y]) { q.push(y); inQueue[y] = 1; }
        }
      }
    }
  }
  return state.unknown === 0 ? 'solved' : 'stalled';
}

// ----- backtracking search -----

// Best partial grid seen for the current instance (fewest unknowns), used
// as the fallback answer when the work budget runs out.
let BEST = null;
function noteBest(grid, unknown) {
  if (!BEST || unknown < BEST.unknown) BEST = { unknown, grid: grid.slice() };
}

function makeState(grid, W, H) {
  let unknown = 0;
  for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) unknown++;
  return { unknown, rowCount: new Float64Array(H), colCount: new Float64Array(W) };
}

const coveredScratch = new Uint8Array(MAXN);

// A candidate placement (block starts) is valid only if no block covers a
// known-empty cell and every known-filled cell is covered by some block.
// (Individually valid starts can combine into an invalid placement, so
// every enumerated candidate is checked.)
function placementValid(starts, cells, clue, n) {
  coveredScratch.fill(0, 0, n);
  for (let j = 0; j < clue.length; j++) {
    const s = starts[j];
    const b = clue[j];
    for (let p = s; p < s + b; p++) {
      if (cells[p] === EMPTY) return false;
      coveredScratch[p] = 1;
    }
  }
  for (let p = 0; p < n; p++) if (cells[p] === FILLED && !coveredScratch[p]) return false;
  return true;
}

// Enumerate a line's valid placements (block-start arrays) in deterministic
// order, using the validStart table of the latest analyzeLine call on this
// line. Returns null when the enumeration itself exceeds its exploration cap
// (caller then falls back to branching on a single cell).
function enumeratePlacements(cells, clue, n) {
  const k = clue.length;
  const starts = new Int32Array(k);
  const out = [];
  let explored = 0;
  const ENUM_EXPLORE_CAP = 20000;
  function rec(j, minStart) {
    if (out.length >= ENUM_CAP || explored > ENUM_EXPLORE_CAP) return;
    if (j === k) {
      explored++;
      if (placementValid(starts, cells, clue, n)) out.push(Array.from(starts));
      return;
    }
    const b = clue[j];
    const base = j * MAXN;
    for (let s = minStart; s + b <= n; s++) {
      if (!validStart[base + s]) continue;
      explored++;
      if (explored > ENUM_EXPLORE_CAP) return;
      starts[j] = s;
      rec(j + 1, s + b + 1);
      if (out.length >= ENUM_CAP || explored > ENUM_EXPLORE_CAP) return;
    }
  }
  rec(0, 0);
  return explored > ENUM_EXPLORE_CAP ? null : out;
}

function applyPlacement(grid, W, H, isRow, index, starts, clue) {
  if (isRow) {
    for (let x = 0; x < W; x++) grid[index * W + x] = EMPTY;
    for (let j = 0; j < clue.length; j++) {
      for (let p = starts[j]; p < starts[j] + clue[j]; p++) grid[index * W + p] = FILLED;
    }
  } else {
    for (let y = 0; y < H; y++) grid[y * W + index] = EMPTY;
    for (let j = 0; j < clue.length; j++) {
      for (let p = starts[j]; p < starts[j] + clue[j]; p++) grid[p * W + index] = FILLED;
    }
  }
}

// Limited propagation seeded with a few lines only, capped at `cap` line
// analyses. Sound for contradiction detection: it only ever applies the
// exact line forcing, so any contradiction it finds is genuine. Returns
// 'solved' | 'stalled' | 'contradiction' | 'budget' | 'cap' (cap = the
// analysis cap was hit without a verdict).
function propagateSeeded(grid, W, H, rowClues, colClues, state, seedLines, cap) {
  const lineCells = new Int8Array(MAXN);
  const forced = new Int8Array(MAXN);
  const total = W + H;
  const inQueue = new Uint8Array(total);
  const q = [];
  for (const id of seedLines) {
    if (!inQueue[id]) { q.push(id); inQueue[id] = 1; }
  }
  let head = 0;
  let analyses = 0;
  while (head < q.length) {
    if (analyses >= cap) return 'cap';
    const id = q[head++];
    inQueue[id] = 0;
    let n;
    let clue;
    let isRow;
    if (id < H) {
      isRow = true; n = W; clue = rowClues[id];
      for (let x = 0; x < W; x++) lineCells[x] = grid[id * W + x];
    } else {
      isRow = false; n = H; clue = colClues[id - H];
      const x = id - H;
      for (let y = 0; y < H; y++) lineCells[y] = grid[y * W + x];
    }
    WORK += n;
    if (WORK >= WORK_DEADLINE) return 'budget';
    analyses++;
    const count = analyzeLine(lineCells, clue, n, forced);
    if (count < 0) return 'contradiction';
    if (isRow) state.rowCount[id] = count; else state.colCount[id - H] = count;
    if (isRow) {
      for (let x = 0; x < W; x++) {
        const f = forced[x];
        if (f !== UNKNOWN && grid[id * W + x] === UNKNOWN) {
          grid[id * W + x] = f;
          state.unknown--;
          const cid = H + x;
          if (!inQueue[cid]) { q.push(cid); inQueue[cid] = 1; }
        }
      }
    } else {
      const x = id - H;
      for (let y = 0; y < H; y++) {
        const f = forced[y];
        if (f !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
          grid[y * W + x] = f;
          state.unknown--;
          if (!inQueue[y]) { q.push(y); inQueue[y] = 1; }
        }
      }
    }
  }
  return state.unknown === 0 ? 'solved' : 'stalled';
}

// ----- probing -----
// Batched probing: try every unknown cell both ways with a capped local
// propagation seeded with the cell's own row and column. All forcings found
// in one pass are logical consequences of the same grid state, so they are
// applied together, then the caller re-propagates. Returns 'progress' |
// 'none' | 'solved' | 'contradiction'; throws BUDGET when the shared work
// budget runs out.
function probe(grid, W, H, rowClues, colClues, state) {
  const PROBE_CAP = 100000000; // effectively uncapped: full propagation per probe
  const forced = new Int8Array(W * H); // 0 = no info, else FILLED/EMPTY
  // Reused scratch state for probe propagations (its counts are never read).
  const pst = { unknown: 0, rowCount: new Float64Array(H), colCount: new Float64Array(W) };
  let anyForced = false;
  for (let cell = 0; cell < W * H; cell++) {
    if (grid[cell] !== UNKNOWN) continue;
    const y = Math.floor(cell / W);
    const x = cell % W;
    const seeds = [y, H + x];
    let contraFilled = false;
    let contraEmpty = false;
    let solvedGrid = null;
    pst.unknown = state.unknown - 1;
    const g2 = grid.slice();
    g2[cell] = FILLED;
    const r1 = propagateSeeded(g2, W, H, rowClues, colClues, pst, seeds, PROBE_CAP);
    if (r1 === 'contradiction') contraFilled = true;
    else if (r1 === 'budget') { noteBest(grid, state.unknown); throw BUDGET; }
    else if (r1 === 'solved') solvedGrid = g2;
    if (!contraFilled && !solvedGrid) {
      pst.unknown = state.unknown - 1;
      const g3 = grid.slice();
      g3[cell] = EMPTY;
      const r2 = propagateSeeded(g3, W, H, rowClues, colClues, pst, seeds, PROBE_CAP);
      if (r2 === 'contradiction') contraEmpty = true;
      else if (r2 === 'budget') { noteBest(grid, state.unknown); throw BUDGET; }
      else if (r2 === 'solved') solvedGrid = g3;
    }
    if (solvedGrid) {
      grid.set(solvedGrid);
      state.unknown = 0;
      return 'solved';
    }
    if (contraFilled) { forced[cell] = EMPTY; anyForced = true; }
    else if (contraEmpty) { forced[cell] = FILLED; anyForced = true; }
  }
  if (!anyForced) return 'none';
  for (let cell = 0; cell < W * H; cell++) {
    if (forced[cell] && grid[cell] === UNKNOWN) {
      grid[cell] = forced[cell];
      state.unknown--;
    }
  }
  return 'progress';
}

// Depth-first search: propagate, then branch on the most constrained line.
// Returns a solved grid, or null when this subtree holds no solution.
// Throws BUDGET when the shared work budget runs out.
function search(grid, W, H, rowClues, colClues, state, depth) {
  const status = propagate(grid, W, H, rowClues, colClues, state);
  if (status === 'solved') return grid;
  if (status === 'contradiction') return null;
  if (status === 'budget') { noteBest(grid, state.unknown); throw BUDGET; }
  noteBest(grid, state.unknown);
  // Probe near the root: forcing cells this way often cracks the puzzle
  // without branching. Deeper nodes rely on branching alone.
  if (depth <= 1) {
    const pr = probe(grid, W, H, rowClues, colClues, state);
    if (pr === 'solved') return grid;
    if (pr === 'contradiction') return null;
    if (pr === 'progress') return search(grid, W, H, rowClues, colClues, state, depth);
    if (pr === 'none' && depth === 0 && W * H >= 1500) {
      // Probing is exhausted on a large puzzle: backtracking from here is
      // almost never productive (a probing-inert 45x49 burned 148M units
      // of DFS to nowhere). Cap the remaining search for this instance so
      // the shared budget survives for the later instances.
      const tail = WORK + 3000000;
      if (tail < WORK_DEADLINE) WORK_DEADLINE = tail;
    }
  }
  // Most constrained unknown line (fewest placements, more than one).
  let bestId = -1;
  let bestCount = Infinity;
  let bestIsRow = true;
  for (let y = 0; y < H; y++) {
    const c = state.rowCount[y];
    if (c > 1 && c < bestCount) { bestCount = c; bestId = y; bestIsRow = true; }
  }
  for (let x = 0; x < W; x++) {
    const c = state.colCount[x];
    if (c > 1 && c < bestCount) { bestCount = c; bestId = x; bestIsRow = false; }
  }
  if (bestId < 0) return null; // stalled but no line has >1 placement: should not happen
  const n = bestIsRow ? W : H;
  const clue = bestIsRow ? rowClues[bestId] : colClues[bestId];
  const lineCells = new Int8Array(MAXN);
  if (bestIsRow) {
    for (let x = 0; x < W; x++) lineCells[x] = grid[bestId * W + x];
  } else {
    for (let y = 0; y < H; y++) lineCells[y] = grid[y * W + bestId];
  }
  if (bestCount <= ENUM_CAP) {
    // Re-analyze to refresh the validStart table, then branch on placements.
    const forced = new Int8Array(MAXN);
    WORK += n;
    if (WORK >= WORK_DEADLINE) { noteBest(grid, state.unknown); throw BUDGET; }
    if (analyzeLine(lineCells, clue, n, forced) < 0) return null;
    const placements = enumeratePlacements(lineCells, clue, n);
    if (placements !== null) {
      for (const starts of placements) {
        const g2 = grid.slice();
        applyPlacement(g2, W, H, bestIsRow, bestId, starts, clue);
        const r = search(g2, W, H, rowClues, colClues, makeState(g2, W, H), depth + 1);
        if (r) return r;
      }
      return null;
    }
    // Enumeration too big: fall through to single-cell branching.
  }
  // Branch on the first unknown cell of the chosen line: filled, then empty.
  let cell = -1;
  for (let p = 0; p < n; p++) if (lineCells[p] === UNKNOWN) { cell = p; break; }
  if (cell < 0) return null;
  for (const value of [FILLED, EMPTY]) {
    const g2 = grid.slice();
    if (bestIsRow) g2[bestId * W + cell] = value;
    else g2[cell * W + bestId] = value;
    const r = search(g2, W, H, rowClues, colClues, makeState(g2, W, H), depth + 1);
    if (r) return r;
  }
  return null;
}

// ----- per-instance driver -----

function clueOfLine(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

// Independent check that a finished grid satisfies every clue.
function verifyGrid(grid, W, H, rowClues, colClues) {
  const line = new Array(Math.max(W, H));
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) line[x] = grid[y * W + x] === FILLED ? 1 : 0;
    const got = clueOfLine(line.slice(0, W));
    const want = rowClues[y];
    if (got.length !== want.length || got.some((v, i) => v !== want[i])) return false;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) line[y] = grid[y * W + x] === FILLED ? 1 : 0;
    const got = clueOfLine(line.slice(0, H));
    const want = colClues[x];
    if (got.length !== want.length || got.some((v, i) => v !== want[i])) return false;
  }
  return true;
}

function solvePuzzle(puzzle) {
  const { W, H, rowClues, colClues } = puzzle;
  const grid = new Int8Array(W * H); // all UNKNOWN
  BEST = null;
  try {
    const solved = search(grid, W, H, rowClues, colClues, makeState(grid, W, H), 0);
    if (solved && verifyGrid(solved, W, H, rowClues, colClues)) return solved;
  } catch (e) {
    if (e !== BUDGET) throw e;
  }
  // Fallback: best partial grid seen, unknowns written as empty (valid format).
  return BEST ? BEST.grid : grid;
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    W,
    H,
    rowClues: lines.slice(1, 1 + H).map(clue),
    colClues: lines.slice(1 + H, 1 + H + W).map(clue),
  };
}

function main() {
  const ids = readdirSync(INPUT_DIR).sort();
  const puzzles = ids.map((id) => ({
    id,
    ...parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8')),
  }));
  // Reserve enough work per remaining instance for a plain propagation pass,
  // so one hard puzzle can never starve the rest of the set; and cap what
  // any single puzzle may take, so a hopeless one cannot eat the whole wall.
  for (let i = 0; i < puzzles.length; i++) {
    const remaining = puzzles.length - i - 1;
    let deadline = WORK_LIMIT - remaining * RESERVE_PER;
    const maxForThis = WORK + PER_INSTANCE_MAX;
    if (deadline > maxForThis) deadline = maxForThis;
    const minForThis = Math.min(WORK_LIMIT, WORK + RESERVE_PER);
    if (deadline < minForThis) deadline = minForThis;
    WORK_DEADLINE = deadline;
    const p = puzzles[i];
    const solved = solvePuzzle(p);
    const outDir = join(OUTPUT_DIR, p.id);
    mkdirSync(outDir, { recursive: true });
    const rows = [];
    for (let y = 0; y < p.H; y++) {
      let s = '';
      for (let x = 0; x < p.W; x++) s += solved[y * p.W + x] === FILLED ? '#' : '.';
      rows.push(s);
    }
    writeFileSync(join(outDir, 'solution.txt'), rows.join('\n') + '\n');
  }
}

main();
