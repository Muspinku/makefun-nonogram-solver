// Nonogram solver — original implementation written for make.fun's
// "Build the best nonogram solver, 2 December 2026" bounty.
//
// Method:
//  * Exact line solving by dynamic programming (forward/backward
//    feasibility over block placements), which yields every forced cell
//    of a line without enumerating placements. Iterated to a fixed
//    point over rows and columns.
//  * Probing: for each unknown cell of the most constrained line, try
//    both values with propagation; a contradiction forces the other.
//  * Search: branch over the placements of the line with the fewest
//    placements (counted by DP, capped), falling back to branching on
//    a single cell when every line has too many placements. A whole
//    line assignment propagates far harder than a single cell guess.
// Deterministic: the search is budgeted by node/probe counts, never by
// the wall clock; no clock, environment, or outside file is read.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Work budgets (deterministic: counted in nodes / trials, not time).
const MAX_NODES_PER_PUZZLE = 3000;
const MAX_PROBE_TRIALS_PER_PUZZLE = 200000;
const MAX_LINE_SOLVES_PER_PUZZLE = 150000;
const MAX_PLACEMENTS_BRANCH = 512;

let lineSolves = 0;
let nodesUsed = 0;
let probeTrials = 0;

function parsePuzzle(text) {
  const lines = text.split('\n').map((s) => s.trim()).filter((s) => s.length > 0);
  const [width, height] = lines[0].split(/\s+/).map(Number);
  const clue = (line) => (line === '0' ? [] : line.split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let r = 0; r < height; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < width; c++) cols.push(clue(lines[1 + height + c]));
  return { width, height, rows, cols };
}

// ---- scratch buffers reused by the line DP (max line length 70, max ~35 blocks)
const MAXN = 80;
const MAXK = 40;
const _canFill = new Uint8Array(MAXN);
const _canEmpty = new Uint8Array(MAXN);
const _fillBad = new Int32Array(MAXN + 1);
const _pref = new Uint8Array((MAXK + 1) * (MAXN + 1));
const _suff = new Uint8Array((MAXK + 1) * (MAXN + 1));
const _cnt = new Int32Array((MAXK + 1) * (MAXN + 1));
const _mayFill = new Uint8Array(MAXN);
const _forced = new Int8Array(MAXN);

function rangeFillOK(s, e) { return _fillBad[e] - _fillBad[s] === 0; }

// Solve one line exactly.
// cells: length n, values UNKNOWN/EMPTY/FILLED. blocks: block lengths.
// Returns an Int8Array of forced values (-1 undetermined, 0/1 forced),
// or null when no placement is consistent with the known cells.
function solveLine(cells, blocks) {
  lineSolves++;
  const n = cells.length;
  const k = blocks.length;
  const W = MAXN + 1;
  for (let i = 0; i < n; i++) {
    _canFill[i] = cells[i] !== EMPTY ? 1 : 0;
    _canEmpty[i] = cells[i] !== FILLED ? 1 : 0;
  }
  for (let i = 0; i < n; i++) _fillBad[i + 1] = _fillBad[i] + (_canFill[i] ? 0 : 1);

  // pref[i][p]: first i blocks fit inside cells [0, p).
  // NOTE: pref[i][0] is 0 for i >= 1 and suff[i][n] is 0 for i < k; the
  // scratch rows are reused across calls, so these edges must be set
  // explicitly every call (stale values here silently invent placements).
  const pref = _pref;
  pref[0] = 1;
  for (let i = 1; i <= k; i++) pref[i * W] = 0;
  for (let p = 1; p <= n; p++) pref[p] = pref[p - 1] && _canEmpty[p - 1] ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = blocks[i - 1];
    const row = i * W;
    const prev = (i - 1) * W;
    for (let p = 1; p <= n; p++) {
      let ok = 0;
      if (pref[row + p - 1] && _canEmpty[p - 1]) ok = 1;
      if (!ok && p >= b) {
        const s = p - b;
        if (rangeFillOK(s, p)) {
          if (s === 0) ok = pref[prev] ? 1 : 0;
          else if (_canEmpty[s - 1] && pref[prev + s - 1]) ok = 1;
        }
      }
      pref[row + p] = ok;
    }
  }
  if (!pref[k * W + n]) return null;

  // suff[i][p]: blocks i..k-1 fit inside cells [p, n).
  const suff = _suff;
  const krow = k * W;
  suff[krow + n] = 1;
  for (let i = 0; i < k; i++) suff[i * W + n] = 0;
  for (let p = n - 1; p >= 0; p--) suff[krow + p] = suff[krow + p + 1] && _canEmpty[p] ? 1 : 0;
  for (let i = k - 1; i >= 0; i--) {
    const b = blocks[i];
    const row = i * W;
    const next = (i + 1) * W;
    for (let p = n - 1; p >= 0; p--) {
      let ok = 0;
      if (suff[row + p + 1] && _canEmpty[p]) ok = 1;
      if (!ok) {
        const e = p + b;
        if (e <= n && rangeFillOK(p, e)) {
          if (e === n) ok = suff[next + n] ? 1 : 0;
          else if (_canEmpty[e] && suff[next + e + 1]) ok = 1;
        }
      }
      suff[row + p] = ok;
    }
  }

  const mayFill = _mayFill;
  for (let c = 0; c < n; c++) mayFill[c] = 0;
  for (let i = 0; i < k; i++) {
    const b = blocks[i];
    const before = i * W;
    const after = (i + 1) * W;
    for (let s = 0; s + b <= n; s++) {
      if (!rangeFillOK(s, s + b)) continue;
      if (s > 0 && !(_canEmpty[s - 1] && pref[before + s - 1])) continue;
      if (s === 0 && !pref[before]) continue;
      const e = s + b;
      if (e < n && !(_canEmpty[e] && suff[after + e + 1])) continue;
      if (e === n && !suff[after + n]) continue;
      for (let c = s; c < e; c++) mayFill[c] = 1;
    }
  }
  const out = _forced;
  for (let c = 0; c < n; c++) {
    if (!_canEmpty[c]) {
      if (!mayFill[c]) return null;
      out[c] = FILLED;
      continue;
    }
    let mayEmpty = 0;
    for (let i = 0; i <= k; i++) {
      if (pref[i * W + c] && suff[i * W + c + 1]) { mayEmpty = 1; break; }
    }
    if (mayFill[c] && !mayEmpty) out[c] = FILLED;
    else if (mayEmpty && !mayFill[c]) out[c] = EMPTY;
    else if (!mayFill[c] && !mayEmpty) return null;
    else out[c] = UNKNOWN;
  }
  return out;
}

// Count placements of a line (capped at cap+1). Returns 0 when impossible.
function countPlacements(cells, blocks, cap) {
  const n = cells.length;
  const k = blocks.length;
  const W = MAXN + 1;
  for (let i = 0; i < n; i++) {
    _canFill[i] = cells[i] !== EMPTY ? 1 : 0;
    _canEmpty[i] = cells[i] !== FILLED ? 1 : 0;
  }
  for (let i = 0; i < n; i++) _fillBad[i + 1] = _fillBad[i] + (_canFill[i] ? 0 : 1);
  const cnt = _cnt;
  const LIM = cap + 1;
  cnt[0] = 1;
  for (let p = 1; p <= n; p++) cnt[p] = _canEmpty[p - 1] ? cnt[p - 1] : 0;
  for (let i = 1; i <= k; i++) {
    const b = blocks[i - 1];
    const row = i * W;
    const prev = (i - 1) * W;
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && _canEmpty[p - 1]) v += cnt[row + p - 1];
      if (p >= b) {
        const s = p - b;
        if (rangeFillOK(s, p)) {
          if (s === 0) v += cnt[prev];
          else if (_canEmpty[s - 1]) v += cnt[prev + s - 1];
        }
      }
      cnt[row + p] = v > LIM ? LIM : v;
    }
  }
  return cnt[k * W + n];
}

// Enumerate all placements of a line (caller guarantees the count is
// small). Each placement is an Int8Array of 0/1 of length n.
function enumeratePlacements(cells, blocks) {
  const n = cells.length;
  const k = blocks.length;
  const out = [];
  const cur = new Int8Array(n); // 0 = empty, 1 = filled
  // suffix minimum length needed for blocks i..k-1 (blocks + gaps)
  const minLen = new Int32Array(k + 1);
  for (let i = k - 1; i >= 0; i--) minLen[i] = minLen[i + 1] + blocks[i] + (i + 1 < k ? 1 : 0);
  function rec(i, pos) {
    if (out.length > MAX_PLACEMENTS_BRANCH) return;
    if (i === k) {
      for (let p = pos; p < n; p++) if (cells[p] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const b = blocks[i];
    const last = n - minLen[i];
    // Start at pos (+1 when a previous block exists: at least one empty
    // cell must separate two blocks). The gap cells [pos, s) are checked
    // for known FILLED cells, including the separator right after the
    // previous block, which pos still points past.
    for (let s = pos + (i > 0 ? 1 : 0); s <= last; s++) {
      // gap cells [pos, s) must be empty-able; a known FILLED there kills
      // this and every larger s.
      let gapBad = false;
      for (let p = pos; p < s; p++) {
        if (cells[p] === FILLED) { gapBad = true; break; }
      }
      if (gapBad) break;
      let fillBad = false;
      for (let p = s; p < s + b; p++) if (cells[p] === EMPTY) { fillBad = true; break; }
      if (fillBad) continue;
      for (let p = s; p < s + b; p++) cur[p] = 1;
      rec(i + 1, s + b);
      for (let p = s; p < s + b; p++) cur[p] = 0;
      if (out.length > MAX_PLACEMENTS_BRANCH) return;
    }
  }
  rec(0, 0);
  return out;
}

function solvePuzzle(puzzle) {
  const { width: W, height: H, rows, cols } = puzzle;
  const N = W * H;
  const grid = new Int8Array(N).fill(UNKNOWN);
  const startNodes = nodesUsed;
  const startSolves = lineSolves;
  const baseTrials = probeTrials;

  const colBuf = new Int8Array(H);
  const rowBuf = new Int8Array(W);

  function propagate(g, seeds) {
    const queue = [];
    const inQueue = new Uint8Array(H + W);
    for (const id of seeds) { queue.push(id); inQueue[id] = 1; }
    let head = 0;
    while (head < queue.length) {
      if (lineSolves - startSolves > MAX_LINE_SOLVES_PER_PUZZLE) return 'abort';
      const id = queue[head++];
      inQueue[id] = 0;
      let forced;
      let isRow;
      if (id < H) {
        isRow = true;
        for (let c = 0; c < W; c++) rowBuf[c] = g[id * W + c];
        forced = solveLine(rowBuf, rows[id]);
      } else {
        isRow = false;
        const c = id - H;
        for (let r = 0; r < H; r++) colBuf[r] = g[r * W + c];
        forced = solveLine(colBuf, cols[c]);
      }
      if (forced === null) return 'contradiction';
      // NOTE: `forced` is a reused scratch buffer of length MAXN, so loop
      // over the line's own length, never forced.length.
      const len = isRow ? W : H;
      for (let i = 0; i < len; i++) {
        const v = forced[i];
        if (v === UNKNOWN) continue;
        const idx = isRow ? id * W + i : i * W + (id - H);
        if (g[idx] === UNKNOWN) {
          g[idx] = v;
          const cross = isRow ? H + i : i;
          if (!inQueue[cross]) { queue.push(cross); inQueue[cross] = 1; }
        } else if (g[idx] !== v) {
          return 'contradiction';
        }
      }
    }
    return 'stable';
  }

  function isComplete(g) {
    for (let i = 0; i < N; i++) if (g[i] === UNKNOWN) return false;
    return true;
  }

  // The line (row or column) with the fewest unknown cells.
  function mostConstrainedLine(g) {
    let bestCount = Infinity;
    let best = null;
    for (let r = 0; r < H; r++) {
      let cnt = 0;
      for (let c = 0; c < W; c++) if (g[r * W + c] === UNKNOWN) cnt++;
      if (cnt > 0 && cnt < bestCount) {
        bestCount = cnt;
        const cells = [];
        for (let c = 0; c < W; c++) if (g[r * W + c] === UNKNOWN) cells.push(r * W + c);
        best = { isRow: true, idx: r, cells };
        if (cnt === 1) return best;
      }
    }
    for (let c = 0; c < W; c++) {
      let cnt = 0;
      for (let r = 0; r < H; r++) if (g[r * W + c] === UNKNOWN) cnt++;
      if (cnt > 0 && cnt < bestCount) {
        bestCount = cnt;
        const cells = [];
        for (let r = 0; r < H; r++) if (g[r * W + c] === UNKNOWN) cells.push(r * W + c);
        best = { isRow: false, idx: c, cells };
        if (cnt === 1) return best;
      }
    }
    return best;
  }

  // Full probing: try both values for EVERY unknown cell, with
  // propagation; a contradiction forces the other value. Repeat while
  // it keeps forcing cells. This is what cracks puzzles where a single
  // line's probing stalls: forcing a few cells can unlock a cascade
  // that resolves almost the whole grid (i005/i006). Expensive
  // (~2 trials per unknown cell per round), so it runs only at the
  // root of the search. Returns 'contradiction' | 'abort' | 'stable'.
  function fullProbe(g) {
    for (let round = 0; round < 8; round++) {
      let forcedThisRound = 0;
      for (let cell = 0; cell < N; cell++) {
        if (g[cell] !== UNKNOWN) continue;
        const r = Math.floor(cell / W);
        const c = cell % W;
        let filledBad = false;
        let emptyBad = false;
        for (const v of [FILLED, EMPTY]) {
          probeTrials++;
          if (probeTrials - baseTrials > MAX_PROBE_TRIALS_PER_PUZZLE) return 'abort';
          const g2 = g.slice();
          g2[cell] = v;
          const st = propagate(g2, [r, H + c]);
          if (st === 'contradiction') {
            if (v === FILLED) filledBad = true; else emptyBad = true;
          } else if (st === 'abort') {
            return 'abort';
          }
        }
        if (filledBad && emptyBad) return 'contradiction';
        if (filledBad || emptyBad) {
          g[cell] = filledBad ? EMPTY : FILLED;
          const st = propagate(g, [r, H + c]);
          if (st === 'contradiction' || st === 'abort') return st;
          forcedThisRound++;
        }
      }
      if (forcedThisRound === 0) return 'stable';
    }
    return 'stable';
  }

  function probe(g) {
    let anyForced = false;
    for (let round = 0; round < 500; round++) {
      const line = mostConstrainedLine(g);
      if (!line) return anyForced ? 'changed' : 'stable';
      let forcedThisRound = false;
      for (const cell of line.cells) {
        if (g[cell] !== UNKNOWN) continue;
        const r = Math.floor(cell / W);
        const c = cell % W;
        let filledBad = false;
        let emptyBad = false;
        for (const v of [FILLED, EMPTY]) {
          probeTrials++;
          if (probeTrials - baseTrials > MAX_PROBE_TRIALS_PER_PUZZLE) return 'abort';
          const g2 = g.slice();
          g2[cell] = v;
          const st = propagate(g2, [r, H + c]);
          if (st === 'contradiction') {
            if (v === FILLED) filledBad = true; else emptyBad = true;
          } else if (st === 'abort') {
            return 'abort';
          }
        }
        if (filledBad && emptyBad) return 'contradiction';
        if (filledBad || emptyBad) {
          g[cell] = filledBad ? EMPTY : FILLED;
          const st = propagate(g, [r, H + c]);
          if (st === 'contradiction' || st === 'abort') return st;
          anyForced = true;
          forcedThisRound = true;
          break;
        }
      }
      if (!forcedThisRound) return anyForced ? 'changed' : 'stable';
    }
    return anyForced ? 'changed' : 'stable';
  }

  // Read the cells of a line (by id) out of the grid into a buffer.
  function lineCells(g, id, buf) {
    if (id < H) {
      for (let c = 0; c < W; c++) buf[c] = g[id * W + c];
      return rows[id];
    }
    const c = id - H;
    for (let r = 0; r < H; r++) buf[r] = g[r * W + c];
    return cols[c];
  }

  function dfs(g, seeds, depth) {
    nodesUsed++;
    if (nodesUsed - startNodes > MAX_NODES_PER_PUZZLE) return 'abort';
    const status = propagate(g, seeds);
    if (status === 'contradiction' || status === 'abort') return status;
    // Probing is most valuable near the root, where it can force many
    // cells; deep in the tree its cost outweighs its benefit. At the
    // root, probe every cell (full probing); deeper, probe only the
    // most constrained line.
    if (depth === 0) {
      const fp = fullProbe(g);
      if (fp === 'contradiction' || fp === 'abort') return fp;
    } else if (depth <= 12) {
      const p = probe(g);
      if (p === 'contradiction' || p === 'abort') return p;
    }
    if (isComplete(g)) return g;

    // Branch over placements of the line with the fewest placements.
    // Only lines with few unknowns can have a small placement count, so
    // count placements for the few most-constrained lines only (counting
    // every line at every node dominates the runtime).
    let bestId = -1;
    let bestCount = Infinity;
    let bestBlocks = null;
    const buf = new Int8Array(Math.max(W, H));
    const lineUnknown = [];
    for (let id = 0; id < H + W; id++) {
      const blocks = lineCells(g, id, buf);
      const len = id < H ? W : H;
      let unknown = 0;
      for (let i = 0; i < len; i++) if (buf[i] === UNKNOWN) unknown++;
      if (unknown > 0) lineUnknown.push([unknown, id, blocks]);
    }
    lineUnknown.sort((a, b) => a[0] - b[0]);
    for (const [unknown, id, blocks] of lineUnknown.slice(0, 6)) {
      if (unknown === 0) continue;
      const len = id < H ? W : H;
      lineCells(g, id, buf);
      const cnt = countPlacements(buf.subarray(0, len), blocks, MAX_PLACEMENTS_BRANCH);
      // cnt == MAX_PLACEMENTS_BRANCH + 1 means "more than the cap": the
      // count is not exact, so this line must NOT be used for placement
      // branching (enumerating only the first placements could miss
      // the solution and wrongly conclude contradiction).
      if (cnt >= 2 && cnt <= MAX_PLACEMENTS_BRANCH && cnt < bestCount) {
        bestCount = cnt;
        bestId = id;
        bestBlocks = blocks;
        if (cnt === 2) break;
      }
    }
    if (bestId >= 0) {
      const len = bestId < H ? W : H;
      const blocks = bestBlocks;
      lineCells(g, bestId, buf);
      const placements = enumeratePlacements(buf.subarray(0, len), blocks);
      for (const pl of placements) {
        const g2 = g.slice();
        // Seed propagation with the branched line AND every crossing line:
        // the placement sets many cells at once, so each crossed line
        // must be re-solved against the new values.
        const seeds = [bestId];
        if (bestId < H) {
          for (let c = 0; c < W; c++) { g2[bestId * W + c] = pl[c]; seeds.push(H + c); }
        } else {
          const c = bestId - H;
          for (let r = 0; r < H; r++) { g2[r * W + c] = pl[r]; seeds.push(r); }
        }
        const res = dfs(g2, seeds, depth + 1);
        if (res !== 'contradiction' && res !== 'abort') return res;
        if (res === 'abort') return 'abort';
      }
      return 'contradiction';
    }

    // Fallback: branch on one cell of the most constrained line.
    const line = mostConstrainedLine(g);
    if (!line) return g;
    const cell = line.cells[0];
    const r = Math.floor(cell / W);
    const c = cell % W;
    for (const v of [FILLED, EMPTY]) {
      const g2 = g.slice();
      g2[cell] = v;
      const res = dfs(g2, [r, H + c], depth + 1);
      if (res !== 'contradiction' && res !== 'abort') return res;
      if (res === 'abort') return 'abort';
    }
    return 'contradiction';
  }

  const allLines = [];
  for (let i = 0; i < H + W; i++) allLines.push(i);
  const result = dfs(grid, allLines, 0);
  if (result !== 'contradiction' && result !== 'abort') return result;
  // Unsolved (budget exhausted): best-effort propagated partial grid,
  // unknowns left empty — always a well-formed answer.
  const g2 = new Int8Array(N).fill(UNKNOWN);
  propagate(g2, allLines);
  const fallback = new Int8Array(N);
  for (let i = 0; i < N; i++) fallback[i] = g2[i] === UNKNOWN ? EMPTY : g2[i];
  return fallback;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle);
  const lines = [];
  for (let r = 0; r < puzzle.height; r++) {
    let s = '';
    for (let c = 0; c < puzzle.width; c++) s += grid[r * puzzle.width + c] === FILLED ? '#' : '.';
    lines.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
