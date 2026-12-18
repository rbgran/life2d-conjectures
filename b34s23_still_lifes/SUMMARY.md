# B34/S23 still lifes (ConwayLife t=3180 #19, #357; t=1528): COMPLETE ARBITRARY-SIZE PROOF

## Statement
Every finite 8-connected still life in Life-like rule **B34/S23** (dead cell born with 3 or 4 Moore neighbours; live cell survives with 2 or 3) is a translate and $D_4$-symmetry of one of the **five** known still lifes: **block** (4), **boat** (5), **ship** (6), **beehive** (6), or **long ship** (8).

More generally, every nonempty finite B34/S23 still life contains a nonempty 8-isolated component (its entire 1-cell Moore halo dead) which is a translate and $D_4$-symmetry of one of those five.

## Arbitrary-Size Proof Structure
1. **Topmost-leftmost normalization:** Given any nonempty finite B34/S23 still life $S$, translate $S$ so its lexicographically topmost-leftmost live cell $(x_0, y_0)$ (minimal $y$, then minimal $x$) sits at $(0, 0)$. The translated still life $T$ satisfies $(0, 0) \in T$ and $\forall p \in T,\; 0 < p.2 \lor (p.2 = 0 \land 0 \le p.1)$.
2. **7-cell period-5 horizontal wave invariant:**
   $$\mathrm{Wave}(T, k) \;:\iff\; (k, 0) \in T \land (k, 1) \notin T \land (k, 2) \notin T \land (k, 3) \notin T \land (k+1, 4) \notin T \land (k+1, 5) \notin T \land (k+3, 6) \notin T.$$
3. **Top-corner dichotomy (`B34S23.CertCorner.top_corner_dichotomy`):** On the finite local window $[-8, 9] \times [0, 10]$ inside the corner half-plane, either $T$ matches one of the 11 oriented placements of `{block, boat, ship, beehive, longship}` containing $(0, 0)$ with its entire Moore halo dead, or $\mathrm{Wave}(T, 0)$ holds. Certified by a trimmed 705-step pure-RUP/LRAT proof (190 cell vars, 1056 cell clauses, 13 hypothesis clauses).
4. **Wave propagation (`B34S23.CertWave.wave_step_zero` + horizontal translation invariance):** On $[-2, 12] \times [0, 10]$ in the upper half-plane $y \ge 0$, $\mathrm{Wave}(T, 0) \implies \mathrm{Wave}(T, 5)$, hence $\mathrm{Wave}(T, k) \implies \mathrm{Wave}(T, k+5)$ for all $k \in \mathbb{Z}$. Certified by a trimmed 402-step pure-RUP/LRAT proof (165 cell vars, 575 cell clauses, 8 hypothesis clauses).
5. **Contradiction with finiteness (`B34S23.not_wave_zero`):** If $\mathrm{Wave}(T, 0)$, induction yields $(5n, 0) \in T$ for all $n \in \mathbb{N}$, contradicting finiteness of $T$ (picking $n = (\max_{p \in T} p.1)^+ + 1$).
6. **Global classification (`B34S23.exists_isolated_known_component` and `B34S23.b34s23_still_life_classification`):** Every finite B34/S23 still life therefore contains an 8-isolated copy of one of the 5 known still lifes; if $S$ is 8-connected, $S$ equals that copy as a set.

## Lean 4 Verification (`lean4/`, v4.37.1, zero Mathlib)
- `lake clean && lake build`: **success in 30s, 0 errors, 0 warnings, 0 `sorry`.**
- Modules:
  - `B34S23/Basic.lean`: definitions, 5 still lifes, 4 non-examples, `still_append_of_separated`, `no_three_on_top_row`.
  - `B34S23/LRAT.lean`: sound pure-RUP/LRAT checker (`checkSteps_sound`, pure standard axioms `[propext, Classical.choice, Quot.sound]`).
  - `B34S23/CellClauses.lean`: $O(9)$ decidable B34/S23 cell-clause and hypothesis-clause validators (`validCellClause_sound`, `matchesHypClause_sound`, pure standard axioms `[propext, Classical.choice, Quot.sound]`).
  - `B34S23/CertWave.lean`: 402-step LRAT certificate for `wave_step_zero` (3 isolated `native_decide` checks).
  - `B34S23/CertCorner.lean`: 705-step LRAT certificate for `top_corner_dichotomy` (3 isolated `native_decide` checks).
  - `B34S23/Main.lean`: translation invariance, lexicographic minimum, wave induction/finiteness contradiction, pure kernel `decide` checks on `known11`, and main theorems `exists_isolated_known_component` & `b34s23_still_life_classification`.
- `#print axioms B34S23.b34s23_still_life_classification`: `[propext, Classical.choice, Quot.sound]` plus the 6 isolated `native_decide` certificate checks in `CertWave` and `CertCorner`.

## Status
**PROVED (complete, arbitrary size, formalized in Lean 4).**
