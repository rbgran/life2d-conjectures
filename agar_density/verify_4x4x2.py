#!/usr/bin/env python3
"""
Standalone ZERO-DEPENDENCY Python 3 verifier for the 4x4x2 B3/S23 oscillating-agar
density bound  density <= 51034547 / 100000000 = 0.51034547.

Reads the four base64 signed-32-bit tables (fx44B64, fy44B64, fd44B64, ft44B64)
directly from the Lean 4 file lean4/AgarDensity/Tables4x4x2.lean, rebuilds the
11 expanded lookup tables exactly as Lean's permTable18 / permTable16 do, then
enumerates EVERY reachable 4x4x2 window by exhaustive 6x6 row enumeration
(all 2^36 preimages) and checks that score4x4x2 <= 51034547 for each of them,
in exact integer arithmetic.
"""
import base64, os, re, struct, sys, time
from fractions import Fraction

LEAN_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lean4", "AgarDensity")
PATH = os.path.join(LEAN_DIR, "Tables4x4x2.lean")
BOUND = 51034547
D = 25000000
DEN = 100000000

def extract_b64(text, name):
    m = re.search(rf'def {name} : String := "([A-Za-z0-9+/=]+)"', text)
    assert m, name
    return m.group(1)

def decode_i32(s):
    raw = base64.b64decode(s)
    return list(struct.unpack(f"<{len(raw)//4}i", raw))

t_start = time.time()
text = open(PATH, encoding="utf-8").read()
FX = decode_i32(extract_b64(text, "fx44B64"))
FY = decode_i32(extract_b64(text, "fy44B64"))
FD = decode_i32(extract_b64(text, "fd44B64"))
FT = decode_i32(extract_b64(text, "ft44B64"))
assert len(FX) == 262144 and len(FD) == 262144 and len(FY) == 65536 and len(FT) == 65536

def vf9(m):
    return ((m >> 6) & 7) | (m & 56) | ((m & 7) << 6)
def hf9(m):
    def s3(r): return ((r & 1) << 2) | (r & 2) | ((r >> 2) & 1)
    return s3(m & 7) | (s3((m >> 3) & 7) << 3) | (s3((m >> 6) & 7) << 6)
def tr9(m):
    b = lambda k: (m >> k) & 1
    return b(0) | (b(3) << 1) | (b(6) << 2) | (b(1) << 3) | (b(4) << 4) | (b(7) << 5) | (b(2) << 6) | (b(5) << 7) | (b(8) << 8)
def vf8_24(m): return ((m & 15) << 4) | ((m >> 4) & 15)
def tr8_42(m):
    b = lambda k: (m >> k) & 1
    return b(0) | (b(2) << 1) | (b(4) << 2) | (b(6) << 3) | (b(1) << 4) | (b(3) << 5) | (b(5) << 6) | (b(7) << 7)

def perm18(base, f, neg=False):
    out = [0] * 262144
    for k in range(262144):
        kp = f(k & 511) | (f((k >> 9) & 511) << 9)
        v = base[kp]
        out[k] = -v if neg else v
    return out
def perm16(base, f, neg=False):
    out = [0] * 65536
    for k in range(65536):
        kp = f(k & 255) | (f((k >> 8) & 255) << 8)
        v = base[kp]
        out[k] = -v if neg else v
    return out

fx1 = FX
fx2 = perm18(FX, vf9)
fy1 = perm18(FX, tr9)
fy2 = perm18(FX, lambda m: vf9(tr9(m)))
fhy1 = FY
fhy2 = perm16(FY, vf8_24, True)
fhx1 = perm16(FY, tr8_42)
fhx2 = perm16(FY, lambda m: vf8_24(tr8_42(m)), True)
fd1 = FD
fd2 = perm18(FD, hf9)
ft = FT
print(f"Decoded & expanded tables from Lean ({time.time()-t_start:.1f}s)", flush=True)

def life_row4(ra, rb, rc):
    out = 0
    for i in range(4):
        col = 1 + i
        cc = (rb >> col) & 1
        cnt = ((ra >> (col-1)) & 1) + ((ra >> col) & 1) + ((ra >> (col+1)) & 1) \
            + ((rb >> (col-1)) & 1) + ((rb >> (col+1)) & 1) \
            + ((rc >> (col-1)) & 1) + ((rc >> col) & 1) + ((rc >> (col+1)) & 1)
        if cnt == 3 or (cc and cnt == 2):
            out |= 1 << i
    return out

NEXT = [0] * 262144
MASK = [0] * 4096
for ra in range(64):
    for rb in range(64):
        for rc in range(64):
            n = life_row4(ra, rb, rc)
            NEXT[(ra << 12) | (rb << 6) | rc] = n
            MASK[(rb << 6) | rc] |= 1 << n
bits = {m: [n for n in range(16) if (m >> n) & 1] for m in set(MASK)}

def sub33(g, r0, c0):
    return ((g >> (r0*4 + c0)) & 7) | (((g >> ((r0+1)*4 + c0)) & 7) << 3) | (((g >> ((r0+2)*4 + c0)) & 7) << 6)
def sub24(g, r0): return (g >> (r0*4)) & 255
def sub42(g, c0):
    return ((g >> c0) & 3) | (((g >> (4+c0)) & 3) << 2) | (((g >> (8+c0)) & 3) << 4) | (((g >> (12+c0)) & 3) << 6)

seen = bytearray(1 << 25)   # 28-bit compact reachability codes
unique = 0
max_score = -(1 << 62)
max_win = None
viol = 0
for r1 in range(64):
    c0 = (r1 >> 1) & 15
    for r2 in range(64):
        c1 = (r2 >> 1) & 15
        n0_list = bits[(MASK[(r1 << 6) | r2])]
        base12 = (r1 << 12) | (r2 << 6)
        for r3 in range(64):
            c2 = (r3 >> 1) & 15
            n1 = NEXT[base12 | r3]
            n1e = (n1 & 1) | ((n1 >> 2) & 2)
            for r4 in range(64):
                c3 = (r4 >> 1) & 15
                n2 = NEXT[(r2 << 12) | (r3 << 6) | r4]
                n2e = (n2 & 1) | ((n2 >> 2) & 2)
                n3_list = bits[MASK[(r4 << 6) | r3]]
                core = c0 | (c1 << 4) | (c2 << 8) | (c3 << 12)
                live4 = ((c1 >> 1) & 1) + ((c1 >> 2) & 1) + ((c2 >> 1) & 1) + ((c2 >> 2) & 1)
                base_c = D * live4 + ft[core]
                s00 = sub33(core, 0, 0); s01 = sub33(core, 0, 1)
                s10 = sub33(core, 1, 0); s11 = sub33(core, 1, 1)
                q0 = sub24(core, 0); q1 = sub24(core, 1); q2 = sub24(core, 2)
                v0 = sub42(core, 0); v1 = sub42(core, 1); v2 = sub42(core, 2)
                code_base = (core << 12) | (n1e << 10) | (n2e << 8)
                for n0 in n0_list:
                    for n3 in n3_list:
                        code = code_base | (n0 << 4) | n3
                        bi = code >> 3
                        bb = 1 << (code & 7)
                        if seen[bi] & bb:
                            continue
                        seen[bi] |= bb
                        unique += 1
                        t1 = n0 | (n1 << 4) | (n2 << 8) | (n3 << 12)
                        k00 = s00 | (sub33(t1, 0, 0) << 9)
                        k01 = s01 | (sub33(t1, 0, 1) << 9)
                        k10 = s10 | (sub33(t1, 1, 0) << 9)
                        k11 = s11 | (sub33(t1, 1, 1) << 9)
                        h0 = q0 | (sub24(t1, 0) << 8)
                        h1 = q1 | (sub24(t1, 1) << 8)
                        h2 = q2 | (sub24(t1, 2) << 8)
                        w0 = v0 | (sub42(t1, 0) << 8)
                        w1 = v1 | (sub42(t1, 1) << 8)
                        w2 = v2 | (sub42(t1, 2) << 8)
                        sc = base_c - ft[t1] \
                            + (fx1[k00] - fx1[k01]) + (fx2[k10] - fx2[k11]) \
                            + (fy1[k00] - fy1[k10]) + (fy2[k01] - fy2[k11]) \
                            + (fhy1[h0] - fhy1[h1]) + (fhy2[h1] - fhy2[h2]) \
                            + (fhx1[w0] - fhx1[w1]) + (fhx2[w1] - fhx2[w2]) \
                            + (fd1[k00] - fd1[k11]) + (fd2[k01] - fd2[k10])
                        if sc > max_score:
                            max_score = sc
                            max_win = (core, t1)
                        if sc > BOUND:
                            viol += 1
    print(f"  r1={r1}: unique={unique} max={max_score} ({time.time()-t_start:.0f}s)", flush=True)

f = Fraction(max_score, DEN)
print(f"[4x4x2] Verified {unique} unique reachable windows; violations of bound: {viol}")
print(f"        Exact max score: {max_score}/{DEN} = {f} = {float(f):.12f}; argmax window t0={max_win[0]:#06x} t1={max_win[1]:#06x}")
print(f"        Beats 88/171: {f < Fraction(88,171)}; margin = {float(Fraction(88,171) - f):.12f}")
print(f"        Total time {time.time()-t_start:.1f}s")
assert unique == 102964499, unique
assert viol == 0
assert max_score == BOUND
