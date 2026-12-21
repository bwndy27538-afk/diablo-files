/* Minimal QR encoder: byte mode, ECC L/M, versions 1-10. No dependencies. */
(function (g) {
  var EXP = [], LOG = [];
  (function () {
    var x = 1;
    for (var i = 0; i < 256; i++) { EXP[i] = x; LOG[x] = i; x <<= 1; if (x & 0x100) x ^= 0x11d; }
  })();
  function mul(a, b) { return (a === 0 || b === 0) ? 0 : EXP[(LOG[a] + LOG[b]) % 255]; }
  function rsPoly(n) {
    var p = [1];
    for (var i = 0; i < n; i++) {
      var np = new Array(p.length + 1).fill(0);
      for (var j = 0; j < p.length; j++) { np[j] ^= mul(p[j], 1); np[j + 1] ^= mul(p[j], EXP[i]); }
      p = np;
    }
    return p;
  }
  function rsEncode(data, ecLen) {
    var gen = rsPoly(ecLen), res = data.concat(new Array(ecLen).fill(0));
    for (var i = 0; i < data.length; i++) {
      var f = res[i];
      if (f === 0) continue;
      for (var j = 0; j < gen.length; j++) res[i + j] ^= mul(gen[j], f);
    }
    return res.slice(data.length);
  }
  // [version][ecc] -> {ec, blocks:[ [count, dataCodewords], ... ]}
  var SPEC = {
    1: { L: [7, [[1, 19]]], M: [10, [[1, 16]]], Q: [13, [[1, 13]]], H: [17, [[1, 9]]] },
    2: { L: [10, [[1, 34]]], M: [16, [[1, 28]]], Q: [22, [[1, 22]]], H: [28, [[1, 16]]] },
    3: { L: [15, [[1, 55]]], M: [26, [[1, 44]]], Q: [18, [[2, 17]]], H: [22, [[2, 13]]] },
    4: { L: [20, [[1, 80]]], M: [18, [[2, 32]]], Q: [26, [[2, 24]]], H: [16, [[4, 9]]] },
    5: { L: [26, [[1, 108]]], M: [24, [[2, 43]]], Q: [18, [[2, 15], [2, 16]]], H: [22, [[2, 11], [2, 12]]] },
    6: { L: [18, [[2, 68]]], M: [16, [[4, 27]]], Q: [24, [[4, 19]]], H: [28, [[4, 15]]] },
    7: { L: [20, [[2, 78]]], M: [18, [[4, 31]]], Q: [18, [[2, 14], [4, 15]]], H: [26, [[4, 13], [1, 14]]] },
    8: { L: [24, [[2, 97]]], M: [22, [[2, 38], [2, 39]]], Q: [22, [[4, 18], [2, 19]]], H: [26, [[4, 14], [2, 15]]] },
    9: { L: [30, [[2, 116]]], M: [22, [[3, 36], [2, 37]]], Q: [20, [[4, 16], [4, 17]]], H: [24, [[4, 12], [4, 13]]] },
    10: { L: [18, [[2, 68], [2, 69]]], M: [26, [[4, 43], [1, 44]]], Q: [24, [[6, 19], [2, 20]]], H: [28, [[6, 15], [2, 16]]] }
  };
  var ALIGN = { 1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30], 6: [6, 34], 7: [6, 22, 38], 8: [6, 24, 42], 9: [6, 26, 46], 10: [6, 28, 50] };

  function utf8(str) {
    var out = [];
    for (var i = 0; i < str.length; i++) {
      var c = str.charCodeAt(i);
      if (c < 0x80) out.push(c);
      else if (c < 0x800) { out.push(0xc0 | (c >> 6), 0x80 | (c & 63)); }
      else if (c < 0xd800 || c >= 0xe000) { out.push(0xe0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63)); }
      else { i++; c = 0x10000 + (((c & 0x3ff) << 10) | (str.charCodeAt(i) & 0x3ff)); out.push(0xf0 | (c >> 18), 0x80 | ((c >> 12) & 63), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63)); }
    }
    return out;
  }

  function build(data, ecc) {
    ecc = ecc || 'L';
    var bytes = utf8(data);
    var ver = 0, spec = null, totalData = 0;
    for (var v = 1; v <= 10; v++) {
      var s = SPEC[v][ecc];
      if (!s) continue;
      totalData = 0;
      for (var b = 0; b < s[1].length; b++) totalData += s[1][b][0] * s[1][b][1];
      var countBits = v < 10 ? 8 : 16;
      var need = Math.ceil((4 + countBits + bytes.length * 8) / 8);
      if (need <= totalData) { ver = v; spec = s; break; }
    }
    if (!ver) throw new Error('too long for QR v10');
    var bits = [];
    function put(val, len) { for (var i = len - 1; i >= 0; i--) bits.push((val >> i) & 1); }
    put(4, 4);
    put(bytes.length, ver < 10 ? 8 : 16);
    for (var i = 0; i < bytes.length; i++) put(bytes[i], 8);
    var cap = totalData * 8;
    for (var t = 0; t < 4 && bits.length < cap; t++) bits.push(0);
    while (bits.length % 8) bits.push(0);
    var padBytes = [];
    for (var p = 0; p < bits.length; p += 8) {
      var byte = 0;
      for (var k = 0; k < 8; k++) byte = (byte << 1) | bits[p + k];
      padBytes.push(byte);
    }
    var pads = [0xec, 0x11], pi = 0;
    while (padBytes.length < totalData) padBytes.push(pads[pi++ % 2]);
    // split into blocks
    var blocks = [], off = 0;
    for (var bi = 0; bi < spec[1].length; bi++) {
      for (var n = 0; n < spec[1][bi][0]; n++) {
        var d = padBytes.slice(off, off + spec[1][bi][1]);
        off += spec[1][bi][1];
        blocks.push({ data: d, ec: rsEncode(d, spec[0]) });
      }
    }
    var maxD = Math.max.apply(null, blocks.map(function (x) { return x.data.length; }));
    var maxE = spec[0];
    var stream = [];
    for (var c = 0; c < maxD; c++) for (var bb = 0; bb < blocks.length; bb++) if (c < blocks[bb].data.length) stream.push(blocks[bb].data[c]);
    for (var c2 = 0; c2 < maxE; c2++) for (var bb2 = 0; bb2 < blocks.length; bb2++) stream.push(blocks[bb2].ec[c2]);

    var size = 17 + 4 * ver;
    var mod = [], fn = [];
    for (var r = 0; r < size; r++) { mod.push(new Array(size).fill(0)); fn.push(new Array(size).fill(0)); }
    function setFn(r, c, v) { mod[r][c] = v; fn[r][c] = 1; }
    function finder(r0, c0) {
      for (var r = -1; r <= 7; r++) for (var c = -1; c <= 7; c++) {
        var rr = r0 + r, cc = c0 + c;
        if (rr < 0 || cc < 0 || rr >= size || cc >= size) continue;
        var v = (r >= 0 && r <= 6 && (c === 0 || c === 6)) || (c >= 0 && c <= 6 && (r === 0 || r === 6)) || (r >= 2 && r <= 4 && c >= 2 && c <= 4) ? 1 : 0;
        setFn(rr, cc, v);
      }
    }
    finder(0, 0); finder(0, size - 7); finder(size - 7, 0);
    for (var i2 = 8; i2 < size - 8; i2++) { setFn(6, i2, i2 % 2 === 0 ? 1 : 0); setFn(i2, 6, i2 % 2 === 0 ? 1 : 0); }
    var al = ALIGN[ver];
    for (var a = 0; a < al.length; a++) for (var b2 = 0; b2 < al.length; b2++) {
      var ar = al[a], ac = al[b2];
      if ((ar === 6 && ac === 6) || (ar === 6 && ac === size - 7) || (ar === size - 7 && ac === 6)) continue;
      for (var dr = -2; dr <= 2; dr++) for (var dc = -2; dc <= 2; dc++) {
        var v2 = (Math.max(Math.abs(dr), Math.abs(dc)) !== 1) ? 1 : 0;
        setFn(ar + dr, ac + dc, v2);
      }
    }
    // reserve format areas
    for (var i3 = 0; i3 < 9; i3++) { if (!fn[8][i3]) setFn(8, i3, 0); if (!fn[i3][8]) setFn(i3, 8, 0); }
    for (var i4 = 0; i4 < 8; i4++) { setFn(8, size - 1 - i4, 0); setFn(size - 1 - i4, 8, 0); }
    setFn(8, size - 8, 1); // dark module
    // version info for v>=7
    if (ver >= 7) {
      var rem = ver;
      for (var i5 = 0; i5 < 12; i5++) rem = (rem << 1) ^ ((rem >> 11) * 0x1f25);
      var vb = (ver << 12) | rem;
      for (var i6 = 0; i6 < 18; i6++) {
        var bit = (vb >> i6) & 1;
        setFn(Math.floor(i6 / 3), size - 11 + (i6 % 3), bit);
        setFn(size - 11 + (i6 % 3), Math.floor(i6 / 3), bit);
      }
    }
    // data placement
    var idx = 0, total = stream.length * 8;
    function bitAt(n) { return n < total ? (stream[n >> 3] >> (7 - (n & 7))) & 1 : 0; }
    var up = true;
    for (var col = size - 1; col > 0; col -= 2) {
      if (col === 6) col--;
      for (var k2 = 0; k2 < size; k2++) {
        var row = up ? size - 1 - k2 : k2;
        for (var cc2 = 0; cc2 < 2; cc2++) {
          var c3 = col - cc2;
          if (!fn[row][c3]) { mod[row][c3] = bitAt(idx++); }
        }
      }
      up = !up;
    }
    // masks
    function maskFn(m, r, c) {
      switch (m) {
        case 0: return (r + c) % 2 === 0;
        case 1: return r % 2 === 0;
        case 2: return c % 3 === 0;
        case 3: return (r + c) % 3 === 0;
        case 4: return (Math.floor(r / 2) + Math.floor(c / 3)) % 2 === 0;
        case 5: return ((r * c) % 2) + ((r * c) % 3) === 0;
        case 6: return (((r * c) % 2) + ((r * c) % 3)) % 2 === 0;
        default: return (((r + c) % 2) + ((r * c) % 3)) % 2 === 0;
      }
    }
    var eccBits = { L: 1, M: 0, Q: 3, H: 2 }[ecc];
    function applyMask(m, m2) {
      for (var r = 0; r < size; r++) for (var c = 0; c < size; c++) {
        if (!fn[r][c] && maskFn(m, r, c)) m2[r][c] ^= 1;
      }
    }
    function drawFormat(m2, m) {
      var data = (eccBits << 3) | m;
      var rem2 = data;
      for (var i = 0; i < 10; i++) rem2 = (rem2 << 1) ^ ((rem2 >> 9) * 0x537);
      var fbits = (((data << 10) | rem2) ^ 0x5412) & 0x7fff;
      for (var i1 = 0; i1 < 15; i1++) {
        var bit = (fbits >> i1) & 1;
        if (i1 < 6) m2[i1][8] = bit;
        else if (i1 < 8) m2[i1 + 1][8] = bit;
        else m2[size - 15 + i1][8] = bit;
      }
      for (var i2b = 0; i2b < 15; i2b++) {
        var bit2 = (fbits >> i2b) & 1;
        if (i2b < 8) m2[8][size - i2b - 1] = bit2;
        else if (i2b < 9) m2[8][15 - i2b - 1 + 1] = bit2;
        else m2[8][15 - i2b - 1] = bit2;
      }
      m2[size - 8][8] = 1;
    }
    function penalty(m2) {
      var score = 0, r, c, run, dark = 0;
      for (r = 0; r < size; r++) {
        run = 1;
        for (c = 1; c < size; c++) {
          if (m2[r][c] === m2[r][c - 1]) { run++; if (run === 5) score += 3; else if (run > 5) score++; }
          else run = 1;
        }
      }
      for (c = 0; c < size; c++) {
        run = 1;
        for (r = 1; r < size; r++) {
          if (m2[r][c] === m2[r - 1][c]) { run++; if (run === 5) score += 3; else if (run > 5) score++; }
          else run = 1;
        }
      }
      for (r = 0; r < size - 1; r++) for (c = 0; c < size - 1; c++) {
        var s2 = m2[r][c] + m2[r][c + 1] + m2[r + 1][c] + m2[r + 1][c + 1];
        if (s2 === 0 || s2 === 4) score += 3;
      }
      for (r = 0; r < size; r++) for (c = 0; c < size; c++) if (m2[r][c]) dark++;
      var ratio = Math.abs(dark * 100 / (size * size) - 50);
      score += Math.floor(ratio / 5) * 10;
      return score;
    }
    var best = null, bestScore = Infinity, bestMask = 0;
    for (var m3 = 0; m3 < 8; m3++) {
      var cand = mod.map(function (row) { return row.slice(); });
      applyMask(m3, cand);
      drawFormat(cand, m3);
      var sc = penalty(cand);
      if (sc < bestScore) { bestScore = sc; best = cand; bestMask = m3; }
    }
    return { size: size, modules: best, version: ver, mask: bestMask };
  }
  g.QR = { build: build };
})(typeof window !== 'undefined' ? window : global);
