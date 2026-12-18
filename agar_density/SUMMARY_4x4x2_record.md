# B3/S23 Oscillating-Agar Density: New Record Bound 51034547/100000000 = 0.51034547 (4x4x2 window)

## Result

For EVERY doubly-periodic B3/S23 oscillating agar with spatial periods X, Y >= 1 and temporal period T >= 1:

    100000000 * liveCount <= 51034547 * X * Y * T,   i.e.  density <= 51034547/100000000 = 0.51034547.

This beats the previous certified 3x4x2 bound 102923979/200000000 = 0.514619895 (LP optimum 88/171 = 0.514619883) by 0.00427441,
and beats 16/31 = 0.516129 and LuveelVoom's unverified 0.5146199.

Lean 4 theorem: AgarDensity.agar_density_bound_4x4x2 in lean4/AgarDensity/Bound4x4x2.lean.

## Window geometries

| Window | Reachable windows | LP optimum | Status |
|---|---:|---|---|
| 3x3x2 | 87,851 | 16/31 = 0.516129032 | certified earlier |
| 3x4x2 | 2,175,813 | 88/171 = 0.514619883 | certified earlier |
| 3x3 (t=0,1) + plus5 (t=2) | 1,101,883 | 16/31 | diagnostic earlier, no gain |
| oct12 x 2 gens | 3,133,217 | 19/36 | diagnostic earlier, weaker |
| 4x4 (t=0) + 2x2 (t=1) | 65,536 | 134/241 | diagnostic earlier, weaker |
| (4x4 t=0, 3x3 t=1) | 1,316,672 | not solved | counted only |
| (4x4 t=0, 3x4 t=1) | 8,292,399 | not solved | counted only |
| 3x5x2 | 51,374,847 | not solved | counted only |
| 4x4x2 | 102,964,499 | 74/145 = 0.510344828 | certified 0.51034547 |

The 4x4x2 LP uses a compact dual: potentials on 3x3x2 sub-windows (horizontal and vertical shifts of the 3x3 blocks),
2x4x2 strips (vertical shift), 4x2x2 strips (horizontal shift), diagonal 3x3x2 differences, and the 4x4 time slice,
all D4-symmetrized. Every term telescopes on the torus, so any such dual is valid for every agar.

## How it was solved

Column generation in the D4-invariant dual, with box-step stabilization and line search along the dual step,
warm-started from the certified 3x4x2 dual embedded in 4x4x2. A C/OpenMP pricer scans all 102,964,499 reachable
4x4x2 windows in about 0.25 s. Converged to UB 0.510345453 (LB 0.510344828).

Exact LP optimum 74/145: an exact rational primal solution (418 reachable support windows, weights multiples of 1/580,
all 11 shift-balance families exactly zero, weighted density exactly 74/145) proves optimum >= 74/145
(check_primal_exact_4x4x2.py). The matching upper side is the numerical column-generation value near 74/145,
so 74/145 is confirmed exactly from below and numerically from above.

## Exact integer certificate

Scale D = 25,000,000 (score is D times the centre-2x2 live count; denominator 4D = 100,000,000).
Max score over all 102,964,499 reachable windows = 51,034,547. Tables FX (262144), FY (65536), FD (262144), FT (65536), int32.

## Verification

* Lean 4.37.1, no Mathlib: lake build passes, 0 errors, 0 warnings, 0 sorry.
* #print axioms AgarDensity.agar_density_bound_4x4x2: propext, Classical.choice, Quot.sound, plus native_decide compiler-trust axioms
  (chunk reachability/score checks) and bv_decide axioms for small bit-vector lemmas about bitset indexing. No sorryAx.
* Standalone zero-dependency Python verifier verify_4x4x2.py reads the base64 tables straight from Tables4x4x2.lean,
  re-enumerates all reachable windows from all 2^36 6x6 preimages, and found 102,964,499 unique reachable windows,
  0 violations, max score 51034547 (691 s).
* C int64 checker verify_i64_4x4x2 agrees (0.3 s).
* Existing Bound3x3x2.lean and Bound3x4x2.lean were not modified.

## Files in this repository folder (`agar_density/`)

- `lean4/` — Lean 4 project containing `AgarDensity/Tables4x4x2.lean`, `AgarDensity/Cert4x4x2_0..7.lean`,
  `AgarDensity/Bound4x4x2.lean` and the root `AgarDensity.lean` (which also imports `Bound4x4x2`).
- `verify_4x4x2.py` — standalone zero-dependency Python 3 verifier that reads the base64 tables straight
  from `Tables4x4x2.lean` and re-enumerates all reachable 4x4x2 windows.
- `SUMMARY_4x4x2_record.md` — this report; `results_4x4x2.json` — machine-readable summary.

(The LP solver sources, `.npz`/`.bin` intermediates and the C checkers used to obtain the certificate are
working files and are not part of this repository; the certificate itself is embedded in the Lean sources.)
