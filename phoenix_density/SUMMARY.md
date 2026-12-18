# Phoenix 1/4 density conjecture (ConwayLife t=3180, #324): verified results

**Conjecture (#324):** the maximum density of a non-venetian-blinds phoenix phase is 1/4.

**Result: DISPROVED.** Two inequivalent 7×14 (7 columns × 14 rows) period-2 phoenix agars have
phase density 28/98 = 2/7 ≈ 0.28571 > 1/4, and none of their phases is venetian blinds.
No denser non-venetian-blinds phoenix appears in the existing search logs (see below).

## 1. Counterexamples

Agar 1, phase A (phase B is the B3/S23 successor; both phases have 28 live cells):
~~~
.......
..OO.OO
.......
O.OO..O
.......
O..OO.O
.......
OO.OO..
.......
OO..OO.
.......
.OO.OO.
.......
.OO..OO
~~~
Agar 2, phase A:
~~~
.......
.O.OO.O
.......
OO.O.O.
.......
O.O.OO.
.......
.OO.O.O
.......
.O.O.OO
.......
O.OO.O.
.......
O.O.O.O
~~~
Source: scan_p2_144.log (7x14: 56 solutions, 2 classes, 2 non-VB classes), scanmax_p2.log
(7x14 max non-VB = 28/98), maxnonvb_p2_120.json. family.log only contains density-2/7 members.

Checked for both agars (Lean 4 and verify.py): B3/S23 successor relations A→B→A, B ≠ A
(exact period 2), A and B disjoint (phoenix), population 28 in each phase, 4·28 = 112 > 98,
and neither phase is venetian blinds (in fact on a 7×14 torus neither dimension is divisible
by 4, so no venetian-blinds phase exists there at all). The two agars have no phase in common.

## 2. 3×3×2 phoenix density upper bound

cert33_int.json / cert33_tables.json hold an exact integer dual certificate (D = 12) for the
3×3×2 local phoenix-window LP. Verified over all 2^25 = 33,554,432 five-by-five preimages
(7,451,318 phoenix window occurrences): max score 54 = 9·12/2. Consequence, proved in Lean 4:

  every doubly-periodic B3/S23 phoenix agar (no cell alive in two consecutive generations),
  of any spatial periods X, Y ≥ 1 and temporal period T ≥ 1, satisfies
  2 · liveCount ≤ X · Y · T, i.e. average density over the space-time period ≤ 1/2.

This is tight (venetian blinds has density 1/2) and does not separate non-venetian-blinds
phases; it is the bound delivered by the 3×3×2 certificate.

## 3. Lean 4 (leanprover/lean4:v4.37.1, no Mathlib)

lake clean && lake build: exit 0, 0 errors, 0 warnings, 0 sorry.

- PhoenixDensity/Torus.lean, Life.lean: torus sums, shift invariance, PeriodicAgar.
- PhoenixDensity/Bound3x3x2.lean: PeriodicAgar.IsPhoenix, certificate tables, exhaustive
  native_decide checks, theorem phoenix_density_bound_3x3x2.
- PhoenixDensity/Counterexample.lean: the two agars as PeriodicAgar 7 14 2
  (agar1_model_valid, agar2_model_valid), phoenix property, phase populations 28,
  period 2, not venetian blinds, distinctness, 4*28 > 98.

#print axioms: standard axioms propext, Classical.choice, Quot.sound, plus
native_decide compiler-trust axioms for the finite exhaustive checks.

## 4. Files

- verify.py: standalone stdlib verifier (counterexamples + certificate over all 2^25 preimages
  + Lean tables match JSON). Prints ALL CHECKS PASSED.
- results.json: machine-readable summary.
- SUMMARY.md: this file.
