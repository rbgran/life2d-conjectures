# Attack on the B3/S23 Still-Life Finitization Conjecture

## 1. Exact Conjecture & Context (ConwayLife `t=3180`)

**Still-Life Finitization Conjecture** (`pcallahan` #22, #107, #569):
> Take any finite region of the `B3/S23` Life grid and fix each of its cells as alive or dead. Suppose this patch can be extended outward forever into a still life that covers the whole infinite plane `ℤ²`, so that every cell everywhere stays the same in the next generation. Then the patch can also be completed into an ordinary finite still life: a stable pattern containing the patch, with only finitely many live cells and nothing but empty space beyond them.

- The stronger **constant-border** conjecture (Dean Hickerson) was disproved by **Extrementhusiast (#68)** using a `3 × 90` slice of a period-9, vertical-period-3, `4/9`-density self-forcing agar (`B_+`), which forces a triangle of height `O(W)` bounded by a line of slope `-1/3`.
- **Ilkka Törmä (#570)** proposed a finite-automaton proof technique:
  > *"Suppose there exists `N` such that whenever you can extend a horizontal width-2 strip upward for `N` steps without breaking still life constraints, then you can do it so that the 2 top rows consist of dead cells and runs of the linked 'bad' pattern [Extrementhusiast's `p = 9` pattern]. ... The bad runs can then be eroded away. The condition can be checked with finite automata for any given `N`."*

---

## 2. Main Mathematical Discoveries

### Discovery A: Refutation of Törmä's #570 Single-Bad-Pattern Condition & the Uncountable Self-Forcing Shift `Σ_+` (Formally Proved in Lean 4)

Define the three `3 × 3` still-life tiles (cyclic vertical shifts of a single tile, represented by their three 3-bit vertical columns):
- `A = [4, 2, 3]`: `y=0: ..O`, `y=1: .OO`, `y=2: O..`
- `B = [1, 4, 6]`: `y=0: O..`, `y=1: ..O`, `y=2: .OO`
- `C = [2, 1, 5]`: `y=0: .OO`, `y=1: O..`, `y=2: ..O`

Let `Σ_+ = (A⁺ B⁺ C⁺)^ℤ` be the shift of bi-infinite sequences over `{A, B, C}` with transitions `A → {A, B}`, `B → {B, C}`, `C → {C, A}` and finite run lengths (no infinite constant tail `A^∞, B^∞, C^∞`), and let `Σ_-` be its horizontal mirror.

We proved **formally in Lean 4 (zero `sorry`, core axioms only)**:
1. **Uncountable `4/9`-density still-life shift (`tileGrid_isStillLife`):** For *every* `seq : ℤ → {A, B, C}` (all `3^ℤ` sequences), `tileGrid seq` is a valid full-plane `B3/S23` still life. Every `3 × 3` window has total weight `1 + 1 + 2 = 4`, so every live cell has 3 live neighbors (`S3`) and every dead cell has 4 (`≠ B3`).
2. **Deterministic upward self-forcing on bi-infinite rows (`sigmaPlus_row_unique`, `sigmaPlus_forced_forever`):** For *every* `seq ∈ Σ_+`, any upward half-plane still-life extension `g` agreeing with `tileGrid seq` on two consecutive rows `(0, 1)` **must equal `tileGrid seq` on every row `y ≥ 0` forever**.
3. **Infinite periodic family `F_k` (`periodicSeq_isSigmaPlus`, `periodicFamily_forced_forever`, `periodicFamily_not_dead_on_row`, `F1_not_period9_on_row`):**
   - Setting `F_k = (A^{k+1} B C)^ℤ` gives an infinite family of deterministically self-forcing periodic agars of minimal horizontal period `9 + 3k` and vertical period `3`:
     - `k = 0` (`p = 9`, `ABC`): Extrementhusiast's #68 pattern `B_+`.
     - `k = 1` (`p = 12`, `AABC`): **Newly discovered `12 × 3` one-way self-forcing agar** (`OO..O..OO... / .OO.OO...OO. / ...O..OO..OO`), self-forcing upward with erosion slope `-1/4`, cappable downward!
     - `k = 2, 3, ...` (`p = 15, 18, ...`), plus uncountably many aperiodic self-forcing strips in `Σ_+`.
4. **Finite-strip upward forcing cone & complete finite-strip refutation of Törmä #570 (`boundedSigmaPlus_row_unique`, `boundedSigmaPlus_finiteStrip_forced`, `periodicFamily_finiteStrip_forced`, `torma570_finiteStrip_refuted`, `torma570_refuted`):**
   - For every `M`-bounded sequence `seq ∈ Σ_+(M)` (where every `M`-block interval contains `A → B`, `B → C`, and `C → A`), any `N`-step upward still-life extension of the *finite* height-2 strip `[3L, 3R) × {0, 1}` is uniquely forced on the interior cone `[3(L + NM), 3(R - N(M + 1))) × {N, N + 1}`.
   - Specializing to phase-aligned `F_1` (`M = 4`), for **every** `N : Nat` there exists a finite height-2 horizontal strip of width `W = 27N + 12` that extends to a full-plane `B3/S23` still life, yet in **every** `N`-step upward still-life extension on `[0, W)`, its forced `12`-column interior window `[12N, 12N + 12)` on the top two rows `{N, N + 1}` is not period-9 and has 6 consecutive non-dead columns (whereas every 5 consecutive columns of `B_+` or `B_-` contain a dead column `00`), proving `∀ N : Nat, ¬ Torma570Condition N`!

### Discovery B: Exhaustive Periodic Census (`p = 1..12`, 346,771 Canonical Strips, External C + CaDiCaL Computation) & Refined Törmä Condition

We exhaustively enumerated and tested all **346,771** canonical extendable height-2 periodic strips of horizontal periods `p = 1..12` using a C necklace/transfer-matrix enumerator + 8-core incremental CaDiCaL (`cadical195`):

| Period `p` | Canonical Strips Checked | Uncappable (any mult, `K ≤ 10`) | Notes |
|---:|---:|---:|---|
| 1 | 3 | 0 | All cap with `K ≤ 2, mult ≤ 3` |
| 2 | 5 | 0 | All cap with `K ≤ 2, mult ≤ 3` |
| 3 | 17 | 0 | All cap with `K ≤ 3, mult ≤ 2` |
| 4 | 28 | 0 | All cap with `K ≤ 6, mult = 1` |
| 5 | 78 | 0 | All cap with `K ≤ 6, mult = 1` |
| 6 | 265 | 0 | All cap with `K ≤ 6, mult = 1` |
| 7 | 625 | 0 | All cap with `K ≤ 6, mult = 1` |
| 8 | 2,094 | 0 | Exact min-`K` histogram: `K=0:86, 1:289, 2:678, 3:788, 4:233, 5:20, 6:0` |
| 9 | 6,839 | **1** | **Only** `F_0 = (ABC)^ℤ` (Extrementhusiast #68); all 6,838 others cap in `K ≤ 6` |
| 10 | 21,476 | 0 | All 21,476 cap in `K ≤ 6` |
| 11 | 71,908 | 0 | All extendable strips cap in `K ≤ 6` |
| 12 | 243,441 | **3** | **Only** the 3 row-pairs of `F_1 = (AABC)^ℤ`; all others cap (`≤ 6`, 1 at `≤ 10`) |

**Key structural insight:** Every single uncappable periodic strip up to `p = 12` belongs to our **9-state regular shift `Σ_+ ∪ Σ_-`** (just adding 3 self-loops `A → A, B → B, C → C` to Extrementhusiast's 9-state cycle!). Furthermore:
- All 81 `(start_phase, end_phase)` finite runs of `B_+` erode cleanly to all-0s within `PAD = 4` columns on each side.
- Finite runs of `Σ_+` (including `AAAABBBCCC` in `K = 5` rows, and a `3 × 24` patch of `F_1` inside a verified `44 × 27` finite still life of 394 cells) also erode cleanly to empty space — and even `B_- | B_+` junctions with `J = 0` gap split open in the middle and erode cleanly.
- In `G_3` (the 64-state graph of vertical-period-3 still lifes), the entire non-empty SCC consists of the 27-state `4/9`-density `(w1, w1, w2)` shift; out of all 27 3-column blocks, **only** `A, B, C` preserve upward self-forcing when inserted into `ABC`.

### Computational Status of the Refined Automaton Check
- Using sparse-transition bitset BFS in C, `L_bi(1, 3) ⊆ L_0(6)` (33,181-state NFA) has **no counterexample of length `≤ 12`** (exhausting 400,000 BFS states up to depth 13).
- However, naive subset-construction BFS on `L_cap(K=6)` (allowing `00` + `Σ_±`) grows exponentially with depth, and the 0-lookahead 2-player simulation safety game fails (Duplicator needs positive lookahead `d ≥ 1`). Thus **the full 2D still-life finitization conjecture remains OPEN**, with the **refined Törmä condition** (`L_bi(M, N) ⊆ L_cap(K = 6, T = {00} ∪ Σ_+ ∪ Σ_-)`) identified as the sharp next computational target.

---

## 3. Files & Verification

- **Lean 4 formal proof (0 errors, 0 warnings, 0 `sorry`):**
  - `still_life_finitization/lean4/StillLifeFinitization.lean`
  - `still_life_finitization/lean4/lakefile.toml`
  - Verified with `lake build` and `#print axioms` (only `[propext, Classical.choice, Quot.sound]`).
- **Standalone Python verifier:**
  - `still_life_finitization/verify_finitization.py` (all checks pass).
- **Structured results:**
  - `still_life_finitization/results.json`
- **C search & automaton tools** (`enum_periodic.c`, `sparse_check.c`, `sim_game.c`) were used to produce the census above; they are working files and are not included in this repository.
