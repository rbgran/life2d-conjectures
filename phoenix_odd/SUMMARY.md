# B3/S23 Odd-Population & Odd-Period Phoenix Conjectures (ConwayLife t=3180)

Work directory: `phoenix_odd/`
Lean 4 formalization: `phoenix_odd/lean4/` (Lean `v4.37.1`, zero Mathlib, zero `sorry`, zero errors/warnings; `lake clean && lake build` passes in **70.60 s**, 77 jobs).

---

## 1. Conjecture #503 (Rhombicubocta): "Odd-population phoenices are impossible in Life"

- **Status:** **DISPROVED** (and formally verified in Lean 4: `PhoenixOdd.conjecture_503_disproved`).
- **Thread context:** Post #505 (hotdogPi, 6 minutes after #503) already gave a 75-cell `43×18` period-2 phoenix counterexample.
- **New record 39-cell, `16×18` counterexample (CaDiCaL SAT, asymmetric, formally verified in `PhoenixOdd.oddPhoenix39_valid`):** Fits in `18×18`, whereas **no odd-population p2 phoenix of any symmetry fits in `17×17`** (external CaDiCaL UNSAT search in 108.7 s), making `18` the exact minimum square bounding-box side.
  ```
  x = 16, y = 18, rule = B3/S23
  11bo$11bobo$9bo$14b2o$8b2o$3bo10bo$3bobobo4bo$bo8bobo$6bobo$2o7bo$6b2o3bo$2bobo6bobo$4bo3bo$14b2o$8b2o$14bo$10bobo$12bo!
  ```
- **Smaller D2-vertical counterexample (CaDiCaL SAT, `PhoenixOdd.oddPhoenix63_valid`):** 63-cell, `23×18`, single-component, D2-vertical-symmetric period-2 phoenix (exact minimum population within `23×19` D2-vertical).
- **Pure Lean 4 structural theorems (standard axioms only, zero `native_decide`):**
  - `PhoenixOdd.p2_phoenix_constant_pop`: Every finite period-2 phoenix has constant population `|A| = |B|`.
  - `PhoenixOdd.p2_phoenix_c2_even_pop`: Every finite period-2 phoenix with C2 rotational symmetry (cell-centered or midpoint-centered, covering C2, C4, and D4) **must have even population**.

---

## 2. Conjecture #261–#263 (HaycatD): "Phoenix oscillators of odd period are impossible"

- **Literature status:**
  - **All finite phoenices:** Adam P. Goucher (Jan 2024) proved that *every* finite phoenix in `B3/S23` has period 2.
  - **Infinite phoenices (agars/wicks):** Period 1 is trivial; period 3 (Stephen Silver 2000) and period 5 (Alex Greason 2019) are impossible even for infinite configurations; periods 7, 9, 11 were ruled out computationally by Keith Amling (Dec 2023); general odd period for infinite phoenices remains open.
- **Our Lean 4 formally verified theorems (ALL hold for BOTH finite AND infinite configurations `S : ℤ² → Bool`):**
  1. **`PhoenixOdd.no_p1_phoenix`** (0 axioms!): No nonempty period-1 phoenix exists.
  2. **`PhoenixOdd.no_p3_phoenix`**: No nonempty period-3 phoenix exists (finite or infinite). Certified via 1 trimmed LRAT proof (`R = 5`, 26,851 steps).
  3. **`PhoenixOdd.p5_no_heavy_2x2` & `PhoenixOdd.no_p5_phoenix`**: No nonempty period-5 phoenix exists (finite or infinite). Certified via 10 trimmed LRAT proofs (`R = 5` and `R = 6`).
  4. **`PhoenixOdd.no_p7_phoenix`**: **No nonempty period-7 phoenix exists (finite or infinite)!**
     Proved via a non-circular **6-stage cascading prime-implicate + cube-and-conquer LRAT proof** (25 trimmed LRAT certificates totaling 283.84 MB and 1,183,229 steps, verified via `Std.Tactic.BVDecide.LRAT.check_sound`):
     - **Stage 0 (`PhoenixOdd.p7_no_heavy_2x2`):** `p7_heavy_r5.lrat` (`R = 5`, 83,328 steps, 18.30 MB) — eliminates every heavy `2×2` square and **orbit 1**.
     - **Stage 1 (`PhoenixOdd.p7_valid99`):** `p7_line_r3.lrat` (7 steps), `p7_kd_r3.lrat` (7 steps), `p7_ot_r3.lrat` (450 steps), `p7_x5_r3.lrat` (202 steps) at `R = 3` — eliminates `line_1x3` (**orbit 0**), `knight_domino` (**orbit 2**), `ortho_T` (**orbit 9**), and `X_5`, proving every `3×3 → next` transition satisfies the exact 99-state prime-implicate table **`pi99`** (129 clauses, verified by `pi99_sound`).
     - **Stage 2 (`PhoenixOdd.p7_no_orb8`):** 8 cubes `p7_orb8_r6_h0..h7.lrat` (`R = 6`, splitting on the 8 phoenix-valid histories of `(0,0)` at `t = 2,3,4,5`, 15k–152k steps, 2.55–40.04 MB each) — eliminates **orbit 8** and upgrades `pi99` → **`pi95`** (95 states, 141 clauses, `pi95_sound`).
     - **Stage 3 (`PhoenixOdd.p7_no_orb3`):** 8 cubes `p7_orb3_r6_h0..h7.lrat` (`R = 6`, 28k–126k steps, 5.65–32.19 MB each) — eliminates **orbit 3** and upgrades `pi95` → **`pi87`** (87 states, 141 clauses, `pi87_sound`).
     - **Stage 4 (`PhoenixOdd.p7_no_orb4`):** `p7_orb4_r5.lrat` (`R = 5`, 10,587 steps, 1.70 MB) — eliminates **orbit 4** and upgrades `pi87` → **`pi79`** (79 states, 130 clauses, `pi79_sound`).
     - **Stage 5 (`PhoenixOdd.no_p7_phoenix`):** `p7_orb5_r4.lrat` (160 steps), `p7_orb6_r4.lrat` (169 steps), `p7_orb7_r4.lrat` (262 steps) at `R = 4` — eliminates **orbits 5, 6, 7**, closing all 10 D4 birth orbits!

---

## 3. Lean 4 Modules & Axiom Audit

| Module | Theorems | Axioms |
|---|---|---|
| `PhoenixOdd.Basic` | `no_p1_phoenix`, translation & `D4` invariance | None (for `no_p1_phoenix`) |
| `PhoenixOdd.Symmetry` | `p2_phoenix_constant_pop`, `p2_phoenix_c2_even_pop` | `[propext, Classical.choice, Quot.sound]` |
| `PhoenixOdd.Counterexample503` | `oddPhoenix39_valid`, `oddPhoenix63_valid`, `oddPhoenix75_valid`, `conjecture_503_disproved` | Standard + finite box `native_decide` |
| `PhoenixOdd.CNFBridge` | Exact `B3/S23` → `Std.Sat.CNF Nat` soundness bridge | Standard only |
| `PhoenixOdd.NoPeriod3` | `no_p3_phoenix` (finite or infinite) | Standard + 1 LRAT `native_decide` |
| `PhoenixOdd.P5Certs` / `NoPeriod5` | `p5_no_heavy_2x2`, `no_p5_phoenix` (finite or infinite) | Standard + 10 LRAT `native_decide` |
| `PhoenixOdd.P7Tables` / `P7Certs*` / `NoPeriod7` | `p7_no_heavy_2x2`, `p7_valid99`, `p7_no_orb8`, `p7_no_orb3`, `p7_no_orb4`, `no_p7_phoenix` (finite or infinite) | Standard + 25 LRAT + 4 finite `Bool^10` prime-implicate `native_decide` |
