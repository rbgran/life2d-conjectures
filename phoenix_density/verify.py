#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the phoenix 1/4 density counterexamples and the
3x3x2 phoenix density bound certificate (ConwayLife t=3180 #324).

Checks, in exact arithmetic, using only the Python standard library:
  1. The two 7x14 period-2 phoenix agars from scan_p2_144.log: B3/S23 transitions, period 2,
     phoenix (disjoint consecutive phases), population 28, density 2/7 > 1/4, neither phase
     venetian blinds, and the two agars are distinct.
  2. The integer dual certificate cert33_tables.json / cert33_int.json: for EVERY 5x5
     preimage (all 2^25 of them) whose inner 3x3 window is phoenix between t and t+1,
       12*pop(w0) + 9*[FX0(L0)-FX0(R0) + FY0(T0)-FY0(B0) + FX1(L1)-FX1(R1) + FY1(T1)-FY1(B1)
                       + FT(w0)-FT(w1)] <= 54,
     which implies 2 * liveCount <= X*Y*T for every doubly-periodic phoenix agar.
  3. That the tables embedded in lean4/PhoenixDensity/Bound3x3x2.lean equal cert33_tables.json.
"""
import json, os, re, sys, time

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
    """Venetian blinds: all rows identical with a period-4 OO.. pattern (width % 4 == 0), or the
    same for columns (height % 4 == 0)."""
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

def load_tables():
    tabs = json.load(open(os.path.join(ROOT, "cert33_tables.json")))
    d = json.load(open(os.path.join(ROOT, "cert33_int.json")))
    t2 = {n: [0] * s for n, s in [('FX0', 64), ('FY0', 64), ('FX1', 64), ('FY1', 64), ('FT', 512)]}
    for k, v in d.items():
        key, i = eval(k)
        t2[key[0] + (str(key[1]) if len(key) > 1 else '')][i] = v
    assert t2 == tabs, "cert33_int.json and cert33_tables.json disagree"
    # compare with Lean source
    lean = open(os.path.join(ROOT, "lean4", "PhoenixDensity", "Bound3x3x2.lean")).read()
    for n in tabs:
        m = re.search(rf"def {n}Arr : Array Int := #\[([^\]]*)\]", lean)
        assert m, f"{n}Arr not found in Lean source"
        vals = [int(v) for v in m.group(1).split(",")]
        assert vals == tabs[n], f"Lean table {n} differs from cert33_tables.json"
    return tabs

def check_certificate():
    t0 = time.time()
    tabs = load_tables()
    FX0, FY0, FX1, FY1, FT = (tabs[n] for n in ['FX0', 'FY0', 'FX1', 'FY1', 'FT'])
    # next-row tables: rows are 5-bit ints
    def nxt(ra, rb, rc):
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
    NR = {(a, b, c): nxt(a, b, c) for a in range(32) for b in range(32) for c in range(32)}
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
                n1 = NR[(r1, r2, 0)]  # placeholder, replaced below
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
    print(f"certificate: 5x5 preimages checked {checked}, phoenix windows {phx}, max score {mx}, bound {9*D//2}, time {dt:.1f}s")
    return mx <= 9 * D // 2

if __name__ == "__main__":
    ok1 = check_counterexamples()
    ok2 = check_certificate()
    print("ALL CHECKS PASSED" if ok1 and ok2 else "SOME CHECK FAILED")
    sys.exit(0 if ok1 and ok2 else 1)
