# Phoenix 1/4 density conjecture (ConwayLife t=3180, #324): verified results

**Conjecture (#324):** the maximum density of a non-venetian-blinds phoenix phase is 1/4.

**Result: DISPROVED — and the non-VB period-2 phoenix maximum phase density is formally pinned to 2/7 (within `1.43 × 10⁻⁸`).**

- **Lower bound (counterexamples):** Two genuinely inequivalent 7×14 period-2 phoenix agars (`agar1`, `agar2` — formally proved distinct on `ℤ²` under **all** 8 dihedral `D4` symmetries, **all** `ℤ²` translations, and both phase pairings in `PhoenixDensity.agars_inequivalent_d4_shift`) have phase density **28/98 = 2/7 ≈ 0.285714 > 1/4**, and neither phase is venetian blinds (`agar1_not_vb`, `agar2_not_vb`, `agar1_model_not_globalVB`, `agar2_model_not_globalVB`). Extensive SAT searches across larger rectangular and skewed tori for periods 2, 4, and 6 found **no** denser non-VB phoenix agar.
- **Upper bounds (LP + exact integer dual certificates + kernel-verified rigidity in Lean 4):**
  1. **Universal phoenix (any period T ≥ 1, no exclusion, 3×3×2):** density **≤ 1/2 = 0.500000** (`PhoenixDensity.phoenix_density_bound_3x3x2`).
  2. **General-period No-VB phoenix (any period T ≥ 1, 3×3×2, `NoVB33ST`):** density **≤ 383679/1000000 = 0.383679** (`PhoenixDensity.phoenix_density_bound_3x3x2_novb`).
  3. **Unconditional non-VB period-2 phoenix (T = 2, `¬IsGlobalVB`):** LP optimum is **exact 2/7**, certified in Lean 4 to **≤ 2857143/10000000 = 0.2857143** (within `1.43 × 10^-8` of `2/7`) both for space-time density (`PhoenixDensity.p2_phoenix_density_bound_of_not_vb`) and for **each individual generation `t : Fin 2`** (`PhoenixDensity.p2_phoenix_phase_density_bound_of_not_vb`), via kernel-verified `3×4×2` local-to-global Venetian-Blinds rigidity (`PeriodicAgar.noVB34ST_of_not_isGlobalVB`) and toroidal phase-population equality (`PeriodicAgar.p2_phoenix_phasePop_eq`).

---

## 1. Counterexamples (Lower Bound: 2/7 ≈ 0.285714)

Agar 1, phase A (7×14 torus, period 2, 28 live cells per phase):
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
Agar 2, phase A (7×14 torus, period 2, 28 live cells per phase):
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

### SAT Search for Denser Non-VB Phoenices (> 2/7)
- `sat_search_dense.py` (781 skewed-torus tasks across P=2, 4, 6): 271 UNSAT, 510 timeouts, **0 hits**.
- `sat_higher_p.py` (243 tasks: P=4 skewed/rectangular area ≤ 48, P=6 area ≤ 36, P=2 rectangular 8×8..16×16 area ≤ 180): 145 UNSAT, 98 timeouts, **0 hits**.
- Best non-VB phoenix density remains **28/98 = 2/7 ≈ 0.285714** (also representable on a 7×2 skewed torus of area 14 with 4 live cells per phase).

---

## 2. Formally Verified Upper Bounds (Lean 4 + Python)

### A. Universal Phoenix Bound (3×3×2, no exclusion) — ≤ 1/2
- File: `lean4/PhoenixDensity/Bound3x3x2.lean`
- Theorem: `PhoenixDensity.phoenix_density_bound_3x3x2`
- Statement: `2 * agar.liveCount ≤ X * Y * T` for every doubly-periodic phoenix agar.

### B. General-Period No-VB Phoenix Bound (3×3×2, `NoVB33ST`) — ≤ 383679/1000000 = 0.383679
- Exclusion `NoVB33ST`: no 3×3×2 space-time window `(w0, w1)` equals any of the 8 exact 3×3×2 Venetian-Blinds stripe motifs (4 vertical-stripe phases + 4 horizontal-stripe phases, each evolving to its complement).
- LP optimum: `~0.383678826`. Exact integer dual certificate: `D = 10,000,000`, `M = 3,836,790`, joint space-time potentials `FX[4096], FY[4096], FT[512]`.
- File: `lean4/PhoenixDensity/Bound3x3x2NoVB.lean`
- Theorem: `PhoenixDensity.phoenix_density_bound_3x3x2_novb`
- Statement: `1000000 * agar.liveCount ≤ 383679 * (X * Y * T)` for every doubly-periodic phoenix agar (`X, Y, T ≥ 1`) satisfying `agar.NoVB33ST`.

### C. Period-2 Non-VB Phoenix Bound (3×4×2 LP + Kernel-Verified Rigidity & Phase Equality) — ≤ 2857143/10000000 = 0.2857143
- Local exclusion `NoVB34ST`: no 3×4×2 space-time window `(w0, w1)` equals any of the 8 exact 3×4×2 Venetian-Blinds stripe motifs.
- **Formal local-to-global Venetian-Blinds rigidity (`lean4/PhoenixDensity/Rigidity.lean`, standard axioms only):** Using a self-contained verified RUP/LRAT checker on `8 × 9 × 2` torus patches (8 pruned certificates totaling 62 steps, checked in the Lean 4 kernel by `decide`) and phase-swap symmetry, `PeriodicAgar.isGlobalVB_of_hasVB34ST` and `PeriodicAgar.noVB34ST_of_not_isGlobalVB` prove that any period-2 phoenix on `X × Y` containing even a single `3 × 4 × 2` VB window is globally Venetian Blinds (`IsGlobalVB`, with `4 ∣ X` or `4 ∣ Y`).
- **Formal toroidal phase-population equality (`PeriodicAgar.p2_phoenix_phasePop_eq`, standard axioms only):** Every doubly-periodic period-2 phoenix satisfies `agar.phasePop 0 = agar.phasePop 1` and `agar.liveCount = 2 * agar.phasePop t`.
- LP optimum: **exact `2/7 = 0.2857142857142857...`** (diff `-8.3e-16`). Exact integer dual certificate: `D = 70,000,000`, `2D = 140,000,000`, `M = 40,000,002`, sparse joint space-time potentials `FX` (3056 nonzeros), `FY` (2252 nonzeros), `FT` (627 nonzeros).
- Files: `lean4/PhoenixDensity/Bound3x4x2P2.lean`, `lean4/PhoenixDensity/Rigidity.lean`
- Theorems:
  - `PhoenixDensity.p2_phoenix_density_bound_3x4x2_novb` (`NoVB34ST` hypothesis)
  - `PhoenixDensity.p2_phoenix_density_bound_of_not_vb` (`¬IsGlobalVB` hypothesis, space-time bound)
  - `PhoenixDensity.p2_phoenix_phase_density_bound_of_not_vb`: `10000000 * agar.phasePop t ≤ 2857143 * (X * Y)` for every generation `t : Fin 2` of every period-2 phoenix agar (`X, Y ≥ 1`) with `¬agar.IsGlobalVB`.

---

## 3. Verification
- `cd phoenix_density/lean4 && lake clean && lake build`: exit 0, 0 errors, 0 warnings, 0 `sorry` (Lean `v4.37.1`, no Mathlib).
- `lake env lean Audit.lean`: `p2_phoenix_phasePop_eq`, `p2_phoenix_liveCount_eq`, `isGlobalVB_of_hasVB34ST`, and `noVB34ST_of_not_isGlobalVB` depend **only** on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the LP dual certificate and counterexample theorems depend only on standard axioms + `native_decide`.
- `python3 phoenix_density/verify.py`: `ALL CHECKS PASSED` (independently verifies both counterexamples and all 3 Lean certificates in pure Python stdlib).
