// Top-10 word frequency: one pass over the input bytes, exact
// open-addressing counter, no string allocated per occurrence.
// Words of up to three letters count in a direct array indexed by
// their base-27 packing; words up to 11 letters pack uniquely into
// a base-27 number used as the table key; longer words are compared
// byte for byte against their first occurrence, so hash collisions
// can never merge distinct words.
const { readFileSync, writeFileSync, readdirSync } = require('node:fs');

const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const name = readdirSync(inDir)[0];
const buf = readFileSync(inDir + '/' + name);
const n = buf.length;

// Direct counter for words of one to three letters (27^3 packings).
const small = new Int32Array(19683);
const smallStart = new Int32Array(19683);
const touched = [];

// Table sized from the input length; grows if the load gets high.
let cap = 4096;
while (cap < n / 8 && cap < 524288) cap *= 2;
let mask = cap - 1;
let keys = new Float64Array(cap); // packed base-27 key, -1 = empty
keys.fill(-1);
let hashes = new Int32Array(cap);
let starts = new Int32Array(cap);
let lens = new Int32Array(cap);
let counts = new Int32Array(cap);
let slots = new Int32Array(1024); // occupied slot indices, for selection
let distinct = 0;

function grow() {
  const oldKeys = keys, oldHashes = hashes;
  const oldStarts = starts, oldLens = lens, oldCounts = counts;
  cap *= 2;
  mask = cap - 1;
  keys = new Float64Array(cap);
  keys.fill(-1);
  hashes = new Int32Array(cap);
  starts = new Int32Array(cap);
  lens = new Int32Array(cap);
  counts = new Int32Array(cap);
  let used = 0;
  for (let s = 0; s < oldKeys.length; s++) {
    if (oldKeys[s] === -1) continue;
    let idx = oldHashes[s] & mask;
    while (keys[idx] !== -1) idx = (idx + 1) & mask;
    keys[idx] = oldKeys[s];
    hashes[idx] = oldHashes[s];
    starts[idx] = oldStarts[s];
    lens[idx] = oldLens[s];
    counts[idx] = oldCounts[s];
    slots[used++] = idx;
  }
}

let i = 0;
while (i < n) {
  const c = buf[i];
  if (c < 97 || c > 122) { i++; continue; }
  const start = i;
  let packed = 0;
  let len = 0;
  let h = 0;
  while (i < n) {
    const b = buf[i];
    if (b < 97 || b > 122) break;
    if (len < 11) {
      packed = packed * 27 + (b - 96);
    } else if (len === 11) {
      // Long word: seed the hash from the packed first 11 letters,
      // then fold in every remaining letter.
      h = Math.imul((packed | 0) ^ ((packed * 2.3283064365386963e-10) | 0), 2654435761);
      h = Math.imul(h ^ b, 16777619);
    } else {
      h = Math.imul(h ^ b, 16777619);
    }
    len++;
    i++;
  }
  if (len <= 3) {
    if (small[packed] === 0) {
      smallStart[packed] = start;
      touched.push(packed);
    }
    small[packed]++;
    continue;
  }
  if (len <= 11) {
    h = Math.imul((packed | 0) ^ ((packed * 2.3283064365386963e-10) | 0), 2654435761);
  } else {
    packed = -2; // long word: identity is its bytes, checked in full
  }
  h = Math.imul(h ^ (h >>> 16), 0x45d9f3b);
  h ^= h >>> 16;
  let idx = h & mask;
  for (;;) {
    const k = keys[idx];
    if (k === -1) {
      keys[idx] = packed;
      hashes[idx] = h;
      starts[idx] = start;
      lens[idx] = len;
      counts[idx] = 1;
      if (distinct === slots.length) {
        const bigger = new Int32Array(slots.length * 2);
        bigger.set(slots);
        slots = bigger;
      }
      slots[distinct++] = idx;
      if (distinct * 10 > cap * 7) grow();
      break;
    }
    if (k === packed && lens[idx] === len) {
      if (len <= 11) {
        counts[idx]++;
        break;
      }
      let same = true;
      const other = starts[idx];
      for (let j = 0; j < len; j++) {
        if (buf[other + j] !== buf[start + j]) { same = false; break; }
      }
      if (same) {
        counts[idx]++;
        break;
      }
    }
    idx = (idx + 1) & mask;
  }
}

// Park the direct-array words in empty table slots for selection,
// growing first if they would not fit beside the table words.
while ((distinct + touched.length) * 10 > cap * 9) grow();
for (const p of touched) {
  let idx = Math.imul(p, 2654435761) & mask;
  while (keys[idx] !== -1) idx = (idx + 1) & mask;
  keys[idx] = p;
  starts[idx] = smallStart[p];
  lens[idx] = p < 27 ? 1 : p < 729 ? 2 : 3;
  counts[idx] = small[p];
  if (distinct === slots.length) {
    const bigger = new Int32Array(slots.length * 2);
    bigger.set(slots);
    slots = bigger;
  }
  slots[distinct++] = idx;
}

// Byte-order word comparison between two slots: negative if a < b.
function wordCmp(a, b) {
  const la = lens[a], lb = lens[b];
  const m = la < lb ? la : lb;
  const sa = starts[a], sb = starts[b];
  for (let j = 0; j < m; j++) {
    const d = buf[sa + j] - buf[sb + j];
    if (d !== 0) return d;
  }
  return la - lb;
}

// Keep the best ten slots, best first: count descending, word ascending.
const top = [];
for (let s = 0; s < distinct; s++) {
  const slot = slots[s];
  const cnt = counts[slot];
  if (top.length === 10) {
    const worst = top[9];
    if (cnt < counts[worst]) continue;
    if (cnt === counts[worst] && wordCmp(slot, worst) >= 0) continue;
  }
  let pos = top.length < 10 ? top.length : 9;
  while (pos > 0) {
    const other = top[pos - 1];
    if (counts[other] > cnt) break;
    if (counts[other] === cnt && wordCmp(other, slot) < 0) break;
    pos--;
  }
  top.splice(pos, 0, slot);
  if (top.length > 10) top.length = 10;
}

let out = '';
for (const slot of top) {
  out += buf.toString('latin1', starts[slot], starts[slot] + lens[slot]) +
    ' ' + counts[slot] + '\n';
}
writeFileSync(outDir + '/' + name.replace(/\.in$/, '.out'), out);
