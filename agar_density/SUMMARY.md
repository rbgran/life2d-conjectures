# Formal Certification of the B3/S23 Oscillating-Agar Density Upper Bound

## Executive Summary

We independently solved the space-time shift-invariance linear programs for Conway's Game of Life (`B3/S23`), extracted **exact integer dual certificates** (zero floating-point trust), and **formally verified both bounds in Lean 4 with zero `sorry`** (and zero external Mathlib dependencies):

| Window Shape | Reachable Windows | Symmetry Orbits | Exact LP Optimum | Formally Certified Bound (Lean 4) | Decimal |
| :--- | ---: | ---: | :--- | :--- | :--- |
| **`3×3×2`** | 87,851 | 11,741 (`D4`) | `16/31 ≈ 0.516129032` | **`1290323 / 2500000`** (`5161292 / 10000000`) | **`0.516129200`** |
| **`3×4×2`** | 2,175,813 | 547,016 (`D2`) | **`88/171 ≈ 0.514619883`** | **`102923979 / 200000000`** | **`0.514619895`** |

Both theorems apply to **every** doubly-periodic `B3/S23` oscillating agar of **any** spatial periods `X, Y ≥ 1` and **any** temporal period `T ≥ 1` (including still lifes `T = 1` and oscillators of arbitrary period `T ≥ 2`).

## Comparison with Prior Bounds (ConwayLife Thread `t=3180`)

| Source | Bound | Decimal | Status |
| :--- | :--- | :--- | :--- |
| Hartmut Holzwart (1992) | `8/13` | `0.615384615` | Rigorous |
| 400spartans (Dec 2023, #309) | `17/28` | `0.607142857` | Rigorous |
| amling (Jan 2024, #317) | `1176/2087` | `0.563488261` | Rigorous |
| LuveelVoom / AI-assisted (Sep 2026, #543, `3×3×2`) | `16/31` | `0.516129032` | Unverified in thread |
| LuveelVoom / AI-assisted (Sep 2026, #543, `3×4×2`) | `5146199/10000000` | `0.514619900` | Unverified in thread |
| **This work (`3×3×2`, Lean 4 certified)** | **`1290323/2500000`** | **`0.516129200`** | **Formally verified (Lean 4, 0 `sorry`)** |
| **This work (`3×4×2`, Lean 4 certified)** | **`102923979/200000000`** | **`0.514619895`** | **Formally verified (Lean 4, 0 `sorry`), beats `5146199/10000000`** |

## Mathematical Formulation & Proof Structure

1. **Model (`AgarDensity/Life.lean`):** A `PeriodicAgar X Y T` is a function `cell : Fin X → Fin Y → Fin T → Bool` (for arbitrary `X, Y, T > 0`) satisfying the exact `B3/S23` local rule at every `(x, y, t)` with wraparound modulo `X, Y, T`.
2. **Telescoping Potential (`AgarDensity/Torus.lean`):** For any potential functions `fx`, `fy`, `ft` defined on horizontal overlaps, vertical overlaps, and single-generation slices, summing the shifted differences over the entire 3D torus `Fin X × Fin Y × Fin T` vanishes identically:
   - `∑_{x,y,t} (fx(left(x,y,t)) - fx(left(x+1,y,t))) = 0`
   - `∑_{x,y,t} (fy(top(x,y,t)) - fy(top(x,y+1,t))) = 0`
   - `∑_{x,y,t} (ft(slice(x,y,t)) - ft(slice(x,y,t+1))) = 0`
   This is proved completely in the Lean 4 kernel with zero external dependencies.
3. **Exact Integer Dual Certificate (`Bound3x3x2.lean`, `Bound3x4x2.lean`):**
   - For `3×3×2` (`D = 10,000,000`): for every valid `5×5` preimage at time `t`, the local score `D · center(t) + Δfx + Δfy + Δft ≤ 5,161,292`. Summing over the torus yields `10,000,000 · liveCount ≤ 5,161,292 · (X · Y · T)`.
   - For `3×4×2` (`D = 100,000,000`, two interior cells counted so `2D = 200,000,000`): for every valid `5×6` preimage at time `t`, the local score `D · (c_{1,1}(t) + c_{1,2}(t)) + Δfx + Δfy + Δft ≤ 102,923,979`. Summing over the torus yields `200,000,000 · liveCount ≤ 102,923,979 · (X · Y · T)`.
4. **Row-by-Row Reachability Reduction:** Because the top row `r0` of a `5×5` (or `5×6`) preimage only affects `next_row0` and the bottom row `r4` only affects `next_row2`, the universal bound over all `2^{25}` (resp. `2^{30}`) preimages is reduced by a kernel-checked implication (`allLt_spec`) to:
   - Soundness of the per-`(r1, r2)` reachable-row bitmask (`32^3 = 32,768` checks for `3×3×2`; `64^3 = 262,144` checks for `3×4×2`), and
   - Exhaustive evaluation of `score ≤ M` over all reachable `(r1, r2, r3, n0, n2)` tuples.
5. **Lean 4 Verification Notes:**
   - Toolchain: `leanprover/lean4:v4.37.1`, zero external packages, `lake build` succeeds with **0 errors, 0 warnings, 0 `sorry`**.
   - Axioms used (verified via `#print axioms`): standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus `native_decide` (`*.native_decide.ax_1_1`) for the finite exhaustive Boolean checks (`mask*_sound_top`, `mask*_sound_bot`, `all_*_cert`).

## Additional Diagnostic Findings

- **`3×3 (t=0) + 3×3 (t=1) + plus5 (t=2)` (3 generations, 1,101,883 reachable windows, 141,276 `D4` orbits):** LP optimum remained **`16/31`**, showing that extending in time without expanding spatial width does not break the `16/31` barrier.
- **`oct12×2` (`4×4` minus 4 corners × 2 gens, 3,133,217 reachable windows, 393,462 `D4` orbits):** LP optimum was **`19/36 ≈ 0.5278`** (weaker than `3×3×2`), because `oct12` contains no complete `3×3` neighborhood (so no cell at `t=1` is deterministically determined by `t=0`).
- **`4×4 (t=0) + 2×2 (t=1)` (65,536 windows, 8,548 `D4` orbits):** LP optimum was **`134/241 ≈ 0.5560`**, weaker because time-stationarity only constrains a `2×2` patch.
- **Primal structure of `3×3×2`:** The optimal `3×3×2` LP solution is supported on only **19** `D4` orbits with rational weights `1/31` and `2/31`, explaining the exact `16/31` optimum.

## Files in `agar_density/`

- `SUMMARY.md` — This report.
- `results_3x3x2_3x4x2.json` — Machine-readable summary of all bounds, solver metrics, and Lean 4 verification status.
- `verify_bound.py` — Standalone zero-dependency Python 3 verifier that extracts the base64 tables directly from the Lean 4 source files, checks all 87,851 (`3×3×2`) and 2,175,813 (`3×4×2`) reachable windows in exact integer arithmetic, and sanity-checks known `B3/S23` periodic agars.
- `lean4/` — Self-contained Lean 4 project (`lakefile.toml`, `AgarDensity/Torus.lean`, `AgarDensity/Life.lean`, `AgarDensity/Bound3x3x2.lean`, `AgarDensity/Bound3x4x2.lean`, and the `4×4×2` record modules; root `AgarDensity.lean`).
- See also `SUMMARY_4x4x2_record.md`, `verify_4x4x2.py`, `results_4x4x2.json`.
