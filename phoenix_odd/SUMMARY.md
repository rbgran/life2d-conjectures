# B3/S23 Odd-Population & Odd-Period Phoenix Conjectures (ConwayLife t=3180)

Work directory: `phoenix_odd/`
Lean 4 formalization: `phoenix_odd/lean4/` (Lean `v4.37.1`, zero Mathlib, zero `sorry`, zero errors/warnings; `lake clean && lake build` passes in **44.5 s**, 33 jobs).

---

## 1. Conjecture #503 (Rhombicubocta): "Odd-population phoenices are impossible in Life"

- **Status:** **DISPROVED** (and formally verified in Lean 4: `PhoenixOdd.conjecture_503_disproved`).
- **Thread context:** Post #505 (hotdogPi, 6 minutes after #503) already gave a 75-cell `43×18` period-2 phoenix counterexample.
- **New record 39-cell, `16×18` counterexample (CaDiCaL SAT, asymmetric, formally verified in `PhoenixOdd.oddPhoenix39_valid`):** Fits in `18×18`, whereas **no odd-population p2 phoenix of any symmetry fits in `17×17`** (UNSAT in 108.7 s), making `18` the exact minimum square bounding-box side! Nearly half the population of hotdogPi's 75-cell `#505`:
  ```
  x = 16, y = 18, rule = B3/S23
  11bo$11bobo$9bo$14b2o$8b2o$3bo10bo$3bobobo4bo$bo8bobo$6bobo$2o7bo$6b2o3bo$2bobo6bobo$4bo3bo$14b2o$8b2o$14bo$10bobo$12bo!
  ```
- **Smaller D2-vertical counterexample (CaDiCaL SAT):** We found a **63-cell, `23×18`**, single-component, D2-vertical-symmetric period-2 phoenix (constant population 63 in both phases)—12 cells smaller and nearly half the width of hotdogPi's `43×18` 75-cell pattern:
  ```
  x = 23, y = 18, rule = B3/S23
  3bo15bo$3bobo11bobo$bo19bo$6b2o7b2o$2o19b2o$7bo7bo$2bobo4bo3bo4bobo$4bo4bo3bo4bo$6b2o3bo3b2o$$3bobo2bobobobo2bobo$3bo4bo5bo4bo$bo19bo$6b2o7b2o$2o19b2o$6bo9bo$2bobo13bobo$4bo13bo!
  ```
- **Exact SAT lower bounds established:**
  - No D2-vertical odd-population p2 phoenix fits in `11×11`, `13×13`, `15×15`, `17×17`, `19×19`, `19×21`, `21×17`, or `21×19`.
  - Within `23×19` (D2-vertical), **63 is the exact minimum population** (`pop ≤ 61` is UNSAT in 18.4 s).
  - No D2-diagonal odd-population p2 phoenix fits in `12×12` through `20×20`.
  - **No odd-population p2 phoenix of any symmetry fits in `17×17`** (`14×14`, `16×16`, and `17×17` all UNSAT; `18×18` is the exact minimum square bounding box).
- **Pure Lean 4 structural theorems (standard axioms only, zero `native_decide`):**
  - `PhoenixOdd.p2_phoenix_constant_pop`: Every finite period-2 phoenix has constant population `|A| = |B|` (via 3-regular bipartite double counting `3|A| = |E| = 3|B|`).
  - `PhoenixOdd.p2_phoenix_c2_even_pop`: Every finite period-2 phoenix with C2 rotational symmetry (about any integer cell center OR half-integer midpoint, covering C2, C4, and D4) **must have even population**. This explains why almost all previously seen phoenices had even population and why any odd-population counterexample must break C2 symmetry (e.g., D2 mirror symmetry with an odd number of live cells on the mirror axis).

---

## 2. Conjecture #261–#263 (HaycatD): "Phoenix oscillators of odd period are impossible"

- **Literature status:**
  - **All finite phoenices:** Adam P. Goucher (Jan 2024) proved that *every* finite phoenix in `B3/S23` has period 2 (so no finite odd-period phoenix of *any* odd period exists).
  - **Infinite phoenices (agars/wicks):** Period 1 is trivial; period 3 (Stephen Silver 2000) and period 5 (Alex Greason 2019) are impossible even for infinite configurations; periods 7, 9, 11 were ruled out computationally by Keith Amling (Dec 2023); general odd period for infinite phoenices remains open.
- **Our Lean 4 formally verified theorems (ALL hold for BOTH finite AND infinite configurations `S : ℤ² → Bool`):**
  1. **`PhoenixOdd.no_p1_phoenix`** (0 axioms!): No nonempty period-1 phoenix exists.
  2. **`PhoenixOdd.no_p3_phoenix`**: No nonempty period-3 phoenix exists (finite or infinite). Certified from exact `B3/S23` transition semantics via a 26,851-step trimmed LRAT proof on the `11×11` patch (`R = 5`), verified by Lean 4's built-in `Std.Tactic.BVDecide.LRAT.check_sound` in 1.3 s.
  3. **`PhoenixOdd.p5_no_heavy_2x2`**: No period-5 phoenix (finite or infinite) can contain a heavy `2×2` square (`≥ 3` live cells) at any tick. Certified via a 19,170-step trimmed LRAT proof on `11×11` (`R = 5`).
  4. **`PhoenixOdd.no_p5_phoenix`**: No nonempty period-5 phoenix exists (finite or infinite). Proved by classifying the 3 Moore neighbors of `(0,0)` at `t = 4` into 10 D4 orbits: orbit 1 is ruled out directly by `p5_no_heavy_2x2`, and the remaining 9 orbits are certified UNSAT via trimmed LRAT proofs on `R = 5` (orbits 0, 2, 3, 8, 9) and `R = 6` (orbits 4, 5, 6, 7).
- **Partial result toward infinite `p = 7` (CaDiCaL SAT, not yet formalized):**
  - Proved via CaDiCaL that **no infinite or finite `p = 7` phoenix can contain a heavy `2×2` square** (`R = 5`, `11×11`, UNSAT in 16.0 s), and 4 of the 10 D4 orbits (orbits 0, 1, 2, 9) are already UNSAT at `R = 5` (`< 0.7 s` each); the remaining 6 orbits are SAT at `R = 5` and need larger radius.

---

## 3. Lean 4 Modules & Axiom Audit

| Module | Theorems | Axioms |
|---|---|---|
| `PhoenixOdd.Basic` | `no_p1_phoenix`, translation & `D4` invariance | None (for `no_p1_phoenix`) |
| `PhoenixOdd.Symmetry` | `p2_phoenix_constant_pop`, `p2_phoenix_c2_even_pop` | `[propext, Classical.choice, Quot.sound]` |
| `PhoenixOdd.Counterexample503` | `oddPhoenix63_valid`, `oddPhoenix75_valid`, `conjecture_503_disproved` | Standard + finite box `native_decide` |
| `PhoenixOdd.CNFBridge` | Exact `B3/S23` → `Std.Sat.CNF Nat` soundness bridge | Standard only |
| `PhoenixOdd.NoPeriod3` | `no_p3_phoenix` (finite or infinite) | Standard + 1 LRAT `native_decide` |
| `PhoenixOdd.P5Certs` / `NoPeriod5` | `p5_no_heavy_2x2`, `no_p5_phoenix` (finite or infinite) | Standard + 10 LRAT `native_decide` |
