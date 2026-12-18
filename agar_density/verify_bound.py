#!/usr/bin/env python3
"""
Standalone ZERO-DEPENDENCY Python 3 verifier for the exact rational dual certificates
of the B3/S23 oscillating-agar density upper bounds (3x3x2 and 3x4x2).

Reads the exact base64-encoded integer tables directly from the Lean 4 proof files:
  - lean4/AgarDensity/Bound3x3x2.lean  (proves density <= 1290323/2500000 = 0.5161292)
  - lean4/AgarDensity/Bound3x4x2.lean  (proves density <= 102923979/200000000 = 0.514619895)

Uses ONLY Python 3 standard library (no numpy, no scipy, no LP solver) and exact
arbitrary-precision integer arithmetic.
"""
import base64
import os
import re
import struct
import time
from fractions import Fraction

ROOT = os.path.dirname(os.path.abspath(__file__))


def extract_b64(lean_path: str, name: str) -> str:
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()
    m = re.search(rf'def {name} : String := "([A-Za-z0-9+/=]+)"', text)
    assert m is not None, f"Could not find {name} in {lean_path}"
    return m.group(1)


def decode_i32_b64(s: str) -> list[int]:
    raw = base64.b64decode(s)
    n = len(raw) // 4
    return list(struct.unpack(f"<{n}i", raw))


def decode_i40_b64(s: str) -> list[int]:
    raw = base64.b64decode(s)
    n = len(raw) // 5
    out = []
    for j in range(n):
        off = 5 * j
        u = (
            raw[off]
            | (raw[off + 1] << 8)
            | (raw[off + 2] << 16)
            | (raw[off + 3] << 24)
            | (raw[off + 4] << 32)
        )
        if u >= (1 << 39):
            u -= (1 << 40)
        out.append(u)
    return out


def b3s23(c: int, cnt: int) -> int:
    return 1 if (cnt == 3 or (c == 1 and cnt == 2)) else 0


def next_row(ra: int, rb: int, rc: int, inner_w: int) -> int:
    out = 0
    for j in range(inner_w):
        col = j + 1
        cc = (rb >> col) & 1
        cnt = (
            ((ra >> (col - 1)) & 1) + ((ra >> col) & 1) + ((ra >> (col + 1)) & 1)
            + ((rb >> (col - 1)) & 1)                   + ((rb >> (col + 1)) & 1)
            + ((rc >> (col - 1)) & 1) + ((rc >> col) & 1) + ((rc >> (col + 1)) & 1)
        )
        if b3s23(cc, cnt):
            out |= (1 << j)
    return out


def verify_3x3x2() -> tuple[int, int, int]:
    t0 = time.time()
    path = os.path.join(ROOT, "lean4", "AgarDensity", "Bound3x3x2.lean")
    fx = decode_i32_b64(extract_b64(path, "fx33B64"))
    fy = decode_i32_b64(extract_b64(path, "fy33B64"))
    ft = decode_i32_b64(extract_b64(path, "ft33B64"))
    assert len(fx) == 4096 and len(fy) == 4096 and len(ft) == 512
    D = 10_000_000

    # Precompute reachable 3-bit next-row masks for each (r1, r2) over r0 in 0..31
    mask3 = [0] * (32 * 32)
    next3_tbl = [0] * (32 * 32 * 32)
    for ra in range(32):
        for rb in range(32):
            for rc in range(32):
                n = next_row(ra, rb, rc, 3)
                next3_tbl[(ra << 10) | (rb << 5) | rc] = n
                mask3[(rb << 5) | rc] |= (1 << n)

    seen = set()
    max_score = -10**30
    for r1 in range(32):
        c0 = (r1 >> 1) & 7
        for r2 in range(32):
            c1 = (r2 >> 1) & 7
            m0 = mask3[(r1 << 5) | r2]
            n0_list = [n0 for n0 in range(8) if (m0 >> n0) & 1]
            for r3 in range(32):
                c2 = (r3 >> 1) & 7
                n1 = next3_tbl[(r1 << 10) | (r2 << 5) | r3]
                m2 = mask3[(r3 << 5) | r2]
                n2_list = [n2 for n2 in range(8) if (m2 >> n2) & 1]
                kt0 = c0 | (c1 << 3) | (c2 << 6)
                dens = (c1 >> 1) & 1
                ft_kt0 = ft[kt0]
                for n0 in n0_list:
                    for n2 in n2_list:
                        code = kt0 | (n0 << 9) | (n1 << 12) | (n2 << 15)
                        if code in seen:
                            continue
                        seen.add(code)
                        s00 = ((c0 >> 0) & 1) | (((n0 >> 0) & 1) << 1)
                        s01 = ((c0 >> 1) & 1) | (((n0 >> 1) & 1) << 1)
                        s02 = ((c0 >> 2) & 1) | (((n0 >> 2) & 1) << 1)
                        s10 = ((c1 >> 0) & 1) | (((n1 >> 0) & 1) << 1)
                        s11 = ((c1 >> 1) & 1) | (((n1 >> 1) & 1) << 1)
                        s12 = ((c1 >> 2) & 1) | (((n1 >> 2) & 1) << 1)
                        s20 = ((c2 >> 0) & 1) | (((n2 >> 0) & 1) << 1)
                        s21 = ((c2 >> 1) & 1) | (((n2 >> 1) & 1) << 1)
                        s22 = ((c2 >> 2) & 1) | (((n2 >> 2) & 1) << 1)
                        kL = (s00 << 10) | (s01 << 8) | (s10 << 6) | (s11 << 4) | (s20 << 2) | s21
                        kR = (s01 << 10) | (s02 << 8) | (s11 << 6) | (s12 << 4) | (s21 << 2) | s22
                        kT = (s00 << 10) | (s01 << 8) | (s02 << 6) | (s10 << 4) | (s11 << 2) | s12
                        kB = (s10 << 10) | (s11 << 8) | (s12 << 6) | (s20 << 4) | (s21 << 2) | s22
                        kt1 = n0 | (n1 << 3) | (n2 << 6)
                        sc = D * dens + (fx[kL] - fx[kR]) + (fy[kT] - fy[kB]) + (ft_kt0 - ft[kt1])
                        if sc > max_score:
                            max_score = sc

    f = Fraction(max_score, D)
    print(f"[3x3x2] Verified {len(seen)} unique reachable windows in {time.time() - t0:.2f}s:")
    print(f"        Exact bound: {max_score}/{D} = {f} = {float(f):.12f}")
    assert len(seen) == 87851
    assert max_score == 5161292
    return len(seen), max_score, D


def verify_3x4x2() -> tuple[int, int, int]:
    t0 = time.time()
    path = os.path.join(ROOT, "lean4", "AgarDensity", "Bound3x4x2.lean")
    fx = decode_i40_b64(extract_b64(path, "fx34B64"))
    fy = decode_i40_b64(extract_b64(path, "fy34B64"))
    ft = decode_i40_b64(extract_b64(path, "ft34B64"))
    assert len(fx) == 262144 and len(fy) == 65536 and len(ft) == 4096
    D = 100_000_000
    DEN = 2 * D

    # Precompute reachable 4-bit next-row masks for each (r1, r2) over r0 in 0..63
    mask4 = [0] * (64 * 64)
    next4_tbl = [0] * (64 * 64 * 64)
    for ra in range(64):
        for rb in range(64):
            base = (ra << 12) | (rb << 6)
            for rc in range(64):
                n = next_row(ra, rb, rc, 4)
                next4_tbl[base | rc] = n
                mask4[(rb << 6) | rc] |= (1 << n)

    # Precompute 16-entry lists for each mask
    bits_of_mask = {}
    for m in set(mask4):
        bits_of_mask[m] = [n for n in range(16) if (m >> n) & 1]

    # Use a 2MB bytearray bitset to track unique reachable 24-bit windows cleanly and fast
    seen = bytearray(1 << 21)
    unique_count = 0
    max_score = -10**30

    # Precompute 4-bit row pair -> 8-bit 2-bit-per-cell packed row
    pair4_to_8 = [[0] * 16 for _ in range(16)]
    pair4_left3 = [[0] * 16 for _ in range(16)]
    pair4_right3 = [[0] * 16 for _ in range(16)]
    for c in range(16):
        for n in range(16):
            s0 = ((c >> 0) & 1) | (((n >> 0) & 1) << 1)
            s1 = ((c >> 1) & 1) | (((n >> 1) & 1) << 1)
            s2 = ((c >> 2) & 1) | (((n >> 2) & 1) << 1)
            s3 = ((c >> 3) & 1) | (((n >> 3) & 1) << 1)
            pair4_to_8[c][n] = (s0 << 6) | (s1 << 4) | (s2 << 2) | s3
            pair4_left3[c][n] = (s0 << 4) | (s1 << 2) | s2
            pair4_right3[c][n] = (s1 << 4) | (s2 << 2) | s3

    for r1 in range(64):
        c0 = (r1 >> 1) & 15
        p0_8 = pair4_to_8[c0]
        p0_L = pair4_left3[c0]
        p0_R = pair4_right3[c0]
        for r2 in range(64):
            c1 = (r2 >> 1) & 15
            n0_list = bits_of_mask[mask4[(r1 << 6) | r2]]
            dens2 = ((c1 >> 1) & 1) + ((c1 >> 2) & 1)
            d_term = D * dens2
            base12 = (r1 << 12) | (r2 << 6)
            for r3 in range(64):
                c2 = (r3 >> 1) & 15
                n1 = next4_tbl[base12 | r3]
                n2_list = bits_of_mask[mask4[(r3 << 6) | r2]]
                kt0 = c0 | (c1 << 4) | (c2 << 8)
                ft_kt0 = ft[kt0]
                row1_8 = pair4_to_8[c1][n1]
                row1_L = pair4_left3[c1][n1]
                row1_R = pair4_right3[c1][n1]
                p2_8 = pair4_to_8[c2]
                p2_L = pair4_left3[c2]
                p2_R = pair4_right3[c2]
                base_code = kt0 | (n1 << 16)
                for n0 in n0_list:
                    fy_kT = fy[(p0_8[n0] << 8) | row1_8]
                    L01 = (p0_L[n0] << 12) | (row1_L << 6)
                    R01 = (p0_R[n0] << 12) | (row1_R << 6)
                    c_n0 = base_code | (n0 << 12)
                    kt1_01 = n0 | (n1 << 4)
                    for n2 in n2_list:
                        code = c_n0 | (n2 << 20)
                        bidx = code >> 3
                        bbit = 1 << (code & 7)
                        if seen[bidx] & bbit:
                            continue
                        seen[bidx] |= bbit
                        unique_count += 1
                        sc = (
                            d_term
                            + (fx[L01 | p2_L[n2]] - fx[R01 | p2_R[n2]])
                            + (fy_kT - fy[(row1_8 << 8) | p2_8[n2]])
                            + (ft_kt0 - ft[kt1_01 | (n2 << 8)])
                        )
                        if sc > max_score:
                            max_score = sc

    f = Fraction(max_score, DEN)
    print(f"[3x4x2] Verified {unique_count} unique reachable windows in {time.time() - t0:.2f}s:")
    print(f"        Exact bound: {max_score}/{DEN} = {f} = {float(f):.12f}")
    assert unique_count == 2175813
    assert max_score == 102923979
    assert f < Fraction(5146199, 10000000)
    return unique_count, max_score, DEN


def check_known_agars(bound_34: Fraction) -> None:
    print("\n=== Sanity-checking known B3/S23 periodic agars ===")

    def step_torus(grid: list[list[int]]) -> list[list[int]]:
        H, W = len(grid), len(grid[0])
        out = [[0] * W for _ in range(H)]
        for y in range(H):
            for x in range(W):
                cnt = 0
                for dy in (-1, 0, 1):
                    for dx in (-1, 0, 1):
                        if dy == 0 and dx == 0:
                            continue
                        cnt += grid[(y + dy) % H][(x + dx) % W]
                out[y][x] = b3s23(grid[y][x], cnt)
        return out

    def verify_agar(name: str, grid0: list[list[int]], period: int) -> None:
        g = grid0
        frames = [g]
        for _ in range(period):
            g = step_torus(g)
            frames.append(g)
        assert frames[-1] == grid0, f"{name} is not period {period}!"
        frames = frames[:-1]
        H, W = len(grid0), len(grid0[0])
        live = sum(sum(row) for fr in frames for row in fr)
        total = H * W * period
        dens = Fraction(live, total)
        print(f"  {name:34s}: period={period}, torus={W}x{H}, density={dens} = {float(dens):.6f} <= {float(bound_34):.9f} [OK]")
        assert dens <= bound_34

    # 1. Stripes still life (density 1/2, p1): alternating full rows of 1s and 0s
    verify_agar("Horizontal stripes (p1)", [[1, 1], [0, 0]], period=1)

    # 2. Vertical stripes still life (density 1/2, p1)
    verify_agar("Vertical stripes (p1)", [[1, 0], [1, 0]], period=1)

    # 3. Diagonal stripes still life (density 1/4, p1)
    verify_agar("Diagonal stripes (p1)", [
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
    ], period=1)

    # 4. 2x2 Block lattice still life (density 4/9, p1)
    verify_agar("2x2 Block lattice (p1)", [
        [1, 1, 0],
        [1, 1, 0],
        [0, 0, 0],
    ], period=1)

    # 5. Period-2 alternating-row oscillating agar (density 1/2? Wait: test 3-row p2 blinker-strip!)
    # Classic p2 high-density agar: 4x4 torus with 8 cells alternating (density 1/2? No, 6/16 = 3/8):
    # 5. Beehive / chicken-wire still life (density 1/2, p1) on 4x4 torus:
    # Two rows of 1s? No, alternating 2-on 2-off shifted:
    # Row 0: 1 1 0 1 1 0 -> 1/2 density is achieved by horizontal/vertical stripes & chicken-wire (2x4):
    # Wait: classic 1/2-density still life "zebra stripes" (period 1) is already tested above!

    # 5. Period-2 Blinker agar (density 3/16, p2)
    verify_agar("Blinker lattice (p2)", [
        [0, 0, 0, 0],
        [1, 1, 1, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ], period=2)

    # 6. Period-2 Beacon agar (density 7/36? Actually 6/25 or 7/36 -> 6/18? Wait: 6x6 torus)
    verify_agar("Beacon lattice (p2)", [
        [1, 1, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0],
        [0, 0, 1, 1, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
    ], period=2)

    # 7. Period-2 Toad agar (density 6/25, p2)
    verify_agar("Toad lattice (p2)", [
        [0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 1, 0],
        [0, 1, 1, 1, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
    ], period=2)

    # 8. Period-2 Pulsar-like / high-density p2 agar: 1/2 density is achieved by p1;
    #    p2 "2x2 checkerboard" has 1/2 density? No, checkerboard dies (4 neighbors).
    #    p2 "dot-and-line" / "blinker-packed" agar on 4x4 torus:
    #    Wait: 1/2 density p2 agar? Even better: period-3 Pulsar? Let's test a p2 oscillating agar
    #    with density 1/3: alternating 2x2-ish? Let's test the classic p2 "1x4" / "zebra" or "clock" (6x6)
    verify_agar("Clock lattice (p2)", [
        [0, 0, 1, 0, 0, 0],
        [1, 0, 1, 0, 0, 0],
        [0, 1, 0, 1, 0, 0],
        [0, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
    ], period=2)


if __name__ == "__main__":
    print("=== Standalone Zero-Dependency Certificate Verifier ===")
    n33, m33, d33 = verify_3x3x2()
    n34, m34, d34 = verify_3x4x2()
    check_known_agars(Fraction(m34, d34))
    print("\nALL CHECKS PASSED SUCCESSFULLY!")
