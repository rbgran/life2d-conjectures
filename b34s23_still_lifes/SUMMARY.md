# B34/S23 still lifes (ConwayLife t=3180 #19, #357): status report

## Statement
- #19 (praosylen, 2017): "There are no still lives besides the block, beehive, boat, ship, and long ship in B34/S23."
- #357 (Supersuthiastic, 2024): lists the same 5 and asks for a proof; dvgrn points to Tropylium's 2014 thread "Proof Sought: B34/S23-ish still lifes" (t=1528).
- Rule B34/S23: dead cell born with 3 or 4 neighbours; live cell survives with 2 or 3.
- The five: **block** (4), **boat** (5), **ship** (6), **beehive** (6), **long ship** (8). Tub, loaf, pond and long boat are *not* still lifes in B34/S23.
- Meaning of "only 5": there are infinitely many finite still lifes if constellations count (two well-separated blocks, etc.). So the conjecture means: every finite B34/S23 still life is a union of well-separated (Chebyshev distance >= 3) copies, under D4 and translation, of these five; equivalently every 8-connected finite still life is one of the five.

## What was done
1. **CaDiCaL SAT search** (`sat_conn.py`): exact bounding box W x H, 8-connectivity enforced (root cell + strictly decreasing levels), all D4 placements of the five known still lifes excluded. All **169 boxes with 2 <= W, H <= 14**: **UNSAT**. No 6th connected still life with bounding box inside 14x14. (Sanity: without exclusions the solver finds block 2x2, ship 3x3, beehive 4x3 / 3x4, long ship 4x4.)
2. Independent brute-force enumeration in 4x4 boxes: exactly the 5 known classes.
3. Observations: no finite still life in a 14x14 box has 3 orthogonally consecutive live cells (SAT), but 3-in-a-row is locally consistent in windows up to radius 6 with free boundary, so the obstruction (if global) is non-local and uses finiteness. Diagonal runs of 3 occur (long ship). Infinite stable wicks exist, so finiteness is essential.

## Lean 4 (`lean4/`, v4.37.1, no Mathlib)
`lake clean && lake build`: success, 0 errors, 0 warnings, 0 `sorry`. All theorems use only `[propext, Classical.choice, Quot.sound]`.
- `block_still`, `boat_still`, `ship_still`, `beehive_still`, `longship_still`
- `tub_not_still`, `loaf_not_still`, `pond_not_still`, `longboat_not_still`
- `dead_outside_halo`
- `still_append_of_separated`: union of two well-separated still lifes is a still life (formal justification of the constellation reading)
- `no_three_on_top_row`: on a topmost occupied row, no three horizontally consecutive live cells

## Status
**Partial.** The full conjecture for arbitrary size is **not proved** here. SAT supports it for connected still lifes with bounding box up to 14x14. The Lean development proves the five examples, the non-examples, the separation theorem, and one boundary lemma, but not the classification.

Prior claim: g0t0 (forum t=1528, Sep 25, 2026) posted a sketch claiming a proof by enumerating ~30 cases; no full write-up was visible.

## Files
`sat_conn.py`, `sat_search.py`, `sweep14.txt`, `lib.py`, `results.json`, `lean4/`.
