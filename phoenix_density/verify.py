#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the phoenix 1/4 density counterexamples and the
LP + integer-dual phoenix density bound certificates (ConwayLife t=3180 #324).

Checks, in exact arithmetic, using only the Python standard library:
  1. The two 7x14 period-2 phoenix agars from scan_p2_144.log: B3/S23 transitions, period 2,
     phoenix (disjoint consecutive phases), population 28, density 2/7 > 1/4, neither phase
     venetian blinds, and the two agars are distinct.
  2. Universal 3x3x2 phoenix bound <= 1/2 (cert33_tables.json & Bound3x3x2.lean):
     all 2^25 five-by-five preimages checked.
  3. General-period 3x3x2 No-VB phoenix bound <= 383679/1000000 = 0.383679 (Bound3x3x2NoVB.lean):
     decodes base64 tables directly from Lean source and checks all 3x3x2 phoenix windows
     excluding the 8 exact 3x3x2 VB space-time motifs.
  4. Period-2 3x4x2 No-VB phoenix bound <= 2857143/10000000 = 0.2857143 (Bound3x4x2P2.lean):
     decodes sparse base64 tables directly from Lean source and checks all period-2 reachable
     3x4x2 phoenix windows excluding the 8 exact 3x4x2 VB space-time motifs.
"""
import base64, json, os, re, struct, sys, time

ROOT = os.path.dirname(os.path.abspath(__file__))

A1 = [".......", "..OO.OO", ".......", "O.OO..O", ".......", "O..OO.O", ".......",
      "OO.OO..", ".......", "OO..OO.", ".......", ".OO.OO.", ".......", ".OO..OO"]
A2 = [".......", ".O.OO.O", ".......", "OO.O.O.", ".......", "O.O.OO.", ".......",
      ".OO.O.O", ".......", ".O.O.OO", ".......", "O.OO.O.", ".......", "O.O.O.O"]

def parse(rows):
    return [[1 if c == 'O' else 0 for c in r] for r in rows]

def step(g):
    H, W = len(g), len(g[0])
    out = [[0] * W for _ in range(H)]
    for y in range(H):
        for x in range(W):
            n = sum(g[(y + j) % H][(x + i) % W] for j in (-1, 0, 1) for i in (-1, 0, 1) if (i, j) != (0, 0))
            out[y][x] = 1 if (n == 3 or (g[y][x] and n == 2)) else 0
    return out

def is_vb(g):
    H, W = len(g), len(g[0])
    def stripe(seq, n):
        if n % 4:
            return False
        return any(all(seq[(k + s) % n] == (1 if k % 4 in (0, 1) else 0) for k in range(n)) for s in range(4))
    if all(r == g[0] for r in g) and stripe(g[0], W):
        return True
    cols = [[g[y][x] for y in range(H)] for x in range(W)]
    if all(c == cols[0] for c in cols) and stripe(cols[0], H):
        return True
    return False

def check_counterexamples():
    ok = True
    phases = {}
    for name, rows in (("agar1", A1), ("agar2", A2)):
        a = parse(rows)
        b = step(a)
        c = step(b)
        H, W = len(a), len(a[0])
        pop = sum(map(sum, a))
        popb = sum(map(sum, b))
        overlap = sum(a[y][x] & b[y][x] for y in range(H) for x in range(W))
        res = dict(size=f"{W}x{H}", popA=pop, popB=popb, period2=(c == a), not_still=(b != a),
                   phoenix=(overlap == 0), vbA=is_vb(a), vbB=is_vb(b), density=f"{pop}/{W*H}")
        good = (W, H) == (7, 14) and pop == 28 and popb == 28 and c == a and b != a and overlap == 0 \
            and not is_vb(a) and not is_vb(b) and 4 * pop > W * H
        print(name, res, "OK" if good else "FAIL")
        ok &= good
        phases[name] = (a, b)
    distinct = all(phases["agar2"][0] != p for p in phases["agar1"]) and \
        all(phases["agar2"][1] != p for p in phases["agar1"])
    print("agar1 and agar2 distinct phases:", distinct)
    return ok and distinct

def nxt3(ra, rb, rc):
    out = 0
    for j in range(3):
        col = j + 1
        cc = (rb >> col) & 1
        cnt = (((ra >> (col - 1)) & 1) + ((ra >> col) & 1) + ((ra >> (col + 1)) & 1)
               + ((rb >> (col - 1)) & 1) + ((rb >> (col + 1)) & 1)
               + ((rc >> (col - 1)) & 1) + ((rc >> col) & 1) + ((rc >> (col + 1)) & 1))
        if cnt == 3 or (cc and cnt == 2):
            out |= 1 << j
    return out

def load_tables():
    tabs = json.load(open(os.path.join(ROOT, "cert33_tables.json")))
    d = json.load(open(os.path.join(ROOT, "cert33_int.json")))
    t2 = {n: [0] * s for n, s in [('FX0', 64), ('FY0', 64), ('FX1', 64), ('FY1', 64), ('FT', 512)]}
    for k, v in d.items():
        key, i = eval(k)
        t2[key[0] + (str(key[1]) if len(key) > 1 else '')][i] = v
    assert t2 == tabs, "cert33_int.json and cert33_tables.json disagree"
    lean = open(os.path.join(ROOT, "lean4", "PhoenixDensity", "Bound3x3x2.lean")).read()
    for n in tabs:
        m = re.search(rf"def {n}Arr : Array Int := #\[([^\]]*)\]", lean)
        assert m, f"{n}Arr not found in Lean source"
        vals = [int(v) for v in m.group(1).split(",")]
        assert vals == tabs[n], f"Lean table {n} differs from cert33_tables.json"
    return tabs

def check_certificate_33():
    t0 = time.time()
    tabs = load_tables()
    FX0, FY0, FX1, FY1, FT = (tabs[n] for n in ['FX0', 'FY0', 'FX1', 'FY1', 'FT'])
    NR = {(a, b, c): nxt3(a, b, c) for a in range(32) for b in range(32) for c in range(32)}
    def k23(c0, c1, c2, x0):
        return (((c0 >> x0) & 1) + 2 * ((c0 >> (x0 + 1)) & 1) + 4 * ((c1 >> x0) & 1) + 8 * ((c1 >> (x0 + 1)) & 1)
                + 16 * ((c2 >> x0) & 1) + 32 * ((c2 >> (x0 + 1)) & 1))
    def pc3(c):
        return (c & 1) + ((c >> 1) & 1) + ((c >> 2) & 1)
    D = 12
    mx = -10**9
    checked = 0
    phx = 0
    for r0 in range(32):
        for r1 in range(32):
            c0 = (r1 >> 1) & 7
            for r2 in range(32):
                c1 = (r2 >> 1) & 7
                for r3 in range(32):
                    c2 = (r3 >> 1) & 7
                    n1 = NR[(r1, r2, r3)]
                    for r4 in range(32):
                        n0 = NR[(r0, r1, r2)]
                        n2 = NR[(r2, r3, r4)]
                        checked += 1
                        if (c0 & n0) or (c1 & n1) or (c2 & n2):
                            continue
                        phx += 1
                        s = D * (pc3(c0) + pc3(c1) + pc3(c2))
                        s += 9 * (FX0[k23(c0, c1, c2, 0)] - FX0[k23(c0, c1, c2, 1)])
                        s += 9 * (FY0[c0 + 8 * c1] - FY0[c1 + 8 * c2])
                        s += 9 * (FX1[k23(n0, n1, n2, 0)] - FX1[k23(n0, n1, n2, 1)])
                        s += 9 * (FY1[n0 + 8 * n1] - FY1[n1 + 8 * n2])
                        s += 9 * (FT[c0 + 8 * c1 + 64 * c2] - FT[n0 + 8 * n1 + 64 * n2])
                        if s > mx:
                            mx = s
    dt = time.time() - t0
    print(f"cert 3x3x2 universal: preimages={checked}, phx={phx}, max={mx}, bound={9*D//2}, time={dt:.1f}s")
    return mx <= 9 * D // 2

def extract_b64(src, name):
    m = re.search(rf'def {name} : String :=\s*"([^"]+)"', src)
    assert m, f"{name} not found"
    return base64.b64decode(m.group(1))

def check_certificate_33_novb():
    t0 = time.time()
    lean = open(os.path.join(ROOT, "lean4", "PhoenixDensity", "Bound3x3x2NoVB.lean")).read()
    FX = list(struct.unpack("<4096i", extract_b64(lean, "fx33NoVBB64")))
    FY = list(struct.unpack("<4096i", extract_b64(lean, "fy33NoVBB64")))
    FT = list(struct.unpack("<512i", extract_b64(lean, "ft33NoVBB64")))
    mask_top = [0] * 1024
    mask_bot = [0] * 1024
    for r1 in range(32):
        for r2 in range(32):
            m1 = 0
            m2 = 0
            for r in range(32):
                m1 |= 1 << nxt3(r, r1, r2)
                m2 |= 1 << nxt3(r1, r2, r)
            mask_top[(r1 << 5) | r2] = m1
            mask_bot[(r1 << 5) | r2] = m2
    NR = {(a, b, c): nxt3(a, b, c) for a in range(32) for b in range(32) for c in range(32)}
    vb33 = {
        (219, 292), (73, 438), (292, 219), (438, 73),
        (63, 448), (7, 504), (448, 63), (504, 7),
    }
    def k23(c0, c1, c2, x0):
        return (((c0 >> x0) & 1) + 2 * ((c0 >> (x0 + 1)) & 1) + 4 * ((c1 >> x0) & 1) + 8 * ((c1 >> (x0 + 1)) & 1)
                + 16 * ((c2 >> x0) & 1) + 32 * ((c2 >> (x0 + 1)) & 1))
    D = 10_000_000
    M = 3_836_790
    mx = -10**18
    checked = 0
    for r1 in range(32):
        c0 = (r1 >> 1) & 7
        for r2 in range(32):
            c1 = (r2 >> 1) & 7
            mt = mask_top[(r1 << 5) | r2]
            for r3 in range(32):
                c2 = (r3 >> 1) & 7
                n1 = NR[(r1, r2, r3)]
                if c1 & n1:
                    continue
                mb = mask_bot[(r2 << 5) | r3]
                w0 = c0 | (c1 << 3) | (c2 << 6)
                dens = (c1 >> 1) & 1
                for n0 in range(8):
                    if not ((mt >> n0) & 1) or (c0 & n0):
                        continue
                    for n2 in range(8):
                        if not ((mb >> n2) & 1) or (c2 & n2):
                            continue
                        w1 = n0 | (n1 << 3) | (n2 << 6)
                        if (w0, w1) in vb33:
                            continue
                        checked += 1
                        s = (D * dens
                             + (FX[k23(c0, c1, c2, 0) | (k23(n0, n1, n2, 0) << 6)]
                                - FX[k23(c0, c1, c2, 1) | (k23(n0, n1, n2, 1) << 6)])
                             + (FY[(c0 | (c1 << 3)) | ((n0 | (n1 << 3)) << 6)]
                                - FY[(c1 | (c2 << 3)) | ((n1 | (n2 << 3)) << 6)])
                             + (FT[w0] - FT[w1]))
                        if s > mx:
                            mx = s
    dt = time.time() - t0
    print(f"cert 3x3x2 No-VB general: states={checked}, max={mx}, bound={M}, ratio={M/D:.6f}, time={dt:.1f}s")
    return mx <= M

def decode_sparse(raw, size):
    arr = [0] * size
    n = len(raw) // 8
    for i in range(n):
        idx, val = struct.unpack_from("<Ii", raw, i * 8)
        arr[idx] = val
    return arr

def check_certificate_34_p2():
    t0 = time.time()
    lean = open(os.path.join(ROOT, "lean4", "PhoenixDensity", "Bound3x4x2P2.lean")).read()
    FX = decode_sparse(extract_b64(lean, "fx34P2B64"), 65536)
    FY = decode_sparse(extract_b64(lean, "fy34P2B64"), 262144)
    FT = decode_sparse(extract_b64(lean, "ft34P2B64"), 4096)
    mask_top = [0] * 1024
    mask_bot = [0] * 1024
    for r1 in range(32):
        for r2 in range(32):
            m1 = 0
            m2 = 0
            for r in range(32):
                m1 |= 1 << nxt3(r, r1, r2)
                m2 |= 1 << nxt3(r1, r2, r)
            mask_top[(r1 << 5) | r2] = m1
            mask_bot[(r1 << 5) | r2] = m2
    NR = {(a, b, c): nxt3(a, b, c) for a in range(32) for b in range(32) for c in range(32)}
    reach = set()
    for r1 in range(32):
        c0 = (r1 >> 1) & 7
        for r2 in range(32):
            c1 = (r2 >> 1) & 7
            mt = mask_top[(r1 << 5) | r2]
            for r3 in range(32):
                c2 = (r3 >> 1) & 7
                n1 = NR[(r1, r2, r3)]
                if c1 & n1:
                    continue
                for r4 in range(32):
                    c3 = (r4 >> 1) & 7
                    n2 = NR[(r2, r3, r4)]
                    if c2 & n2:
                        continue
                    mb = mask_bot[(r3 << 5) | r4]
                    w0 = c0 | (c1 << 3) | (c2 << 6) | (c3 << 9)
                    for n0 in range(8):
                        if not ((mt >> n0) & 1) or (c0 & n0):
                            continue
                        for n3 in range(8):
                            if not ((mb >> n3) & 1) or (c3 & n3):
                                continue
                            w1 = n0 | (n1 << 3) | (n2 << 6) | (n3 << 9)
                            reach.add((w0, w1))
    vb34 = {
        (1755, 2340), (585, 3510), (2340, 1755), (3510, 585),
        (63, 4032), (3591, 504), (4032, 63), (504, 3591),
    }
    def k24(c0, c1, c2, c3, x0):
        return (((c0 >> x0) & 1) | (((c0 >> (x0 + 1)) & 1) << 1)
                | (((c1 >> x0) & 1) << 2) | (((c1 >> (x0 + 1)) & 1) << 3)
                | (((c2 >> x0) & 1) << 4) | (((c2 >> (x0 + 1)) & 1) << 5)
                | (((c3 >> x0) & 1) << 6) | (((c3 >> (x0 + 1)) & 1) << 7))
    D = 70_000_000
    M = 40_000_002
    mx = -10**18
    checked = 0
    for w0, w1 in reach:
        if (w1, w0) not in reach or (w0, w1) in vb34:
            continue
        checked += 1
        c0, c1, c2, c3 = w0 & 7, (w0 >> 3) & 7, (w0 >> 6) & 7, (w0 >> 9) & 7
        n0, n1, n2, n3 = w1 & 7, (w1 >> 3) & 7, (w1 >> 6) & 7, (w1 >> 9) & 7
        dens = ((c1 >> 1) & 1) + ((c2 >> 1) & 1)
        s = (D * dens
             + (FX[k24(c0, c1, c2, c3, 0) | (k24(n0, n1, n2, n3, 0) << 8)]
                - FX[k24(c0, c1, c2, c3, 1) | (k24(n0, n1, n2, n3, 1) << 8)])
             + (FY[(c0 | (c1 << 3) | (c2 << 6)) | ((n0 | (n1 << 3) | (n2 << 6)) << 9)]
                - FY[(c1 | (c2 << 3) | (c3 << 6)) | ((n1 | (n2 << 3) | (n3 << 6)) << 9)])
             + (FT[w0] - FT[w1]))
        if s > mx:
            mx = s
    dt = time.time() - t0
    print(f"cert 3x4x2 No-VB P=2: states={checked}, max={mx}, bound={M}, ratio={M/(2*D):.7f}, time={dt:.1f}s")
    return mx <= M

if __name__ == "__main__":
    ok1 = check_counterexamples()
    ok2 = check_certificate_33()
    ok3 = check_certificate_33_novb()
    ok4 = check_certificate_34_p2()
    all_ok = ok1 and ok2 and ok3 and ok4
    print("ALL CHECKS PASSED" if all_ok else "SOME CHECK FAILED")
    sys.exit(0 if all_ok else 1)
