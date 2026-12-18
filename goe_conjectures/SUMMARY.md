# dvgrn #4 Garden-of-Eden conjectures (B3/S23)

Source: ConwayLife "Unproven conjectures" thread t=3180, post #4 (dvgrn, 18 Dec 2017).

## Wording

1. "Any rectangular repetition of any 3x3 pattern can be shown to have at least one parent pattern -- i.e. such a pattern is not a Garden of Eden. (No way is known for a 3x3 pattern to be tiled into an MxN rectangle to produce a Garden of Eden, but there are 4x3, 4x4 and larger tiles that can be repeated in this way to produce GoEs.)"
2. "There exists a Garden of Eden inside a 4xN bounding box. (... it is currently an open question whether a 4-cell-high GoE can be constructed.)"

The M×N rectangle in conjecture 1 is a **finite pattern**: the live cells of an m×n array of copies of the 3×3 tile, with everything outside the rectangle dead. A "parent" is a predecessor of that finite pattern. This is stronger than saying the rectangle is not an orphan.

## Conjecture 1: results

### Proved and verified in Lean 4
- **All 512 doubly periodic 3×3 tilings have a periodic predecessor.** The smallest torus that worked was 3×3 for 128 patterns, 3×6 for 24, 6×3 for 15, and 6×6 for 345. The certificates are in `periodic_certs_512.json`, and an independent Python checker re-verified all 512.
  - Lean: `GoeConj.tiling_hasParent (p) (hp : p < 512) : HasParent (tiling p)`.
  - So no infinite 3×3 tiling is a Garden of Eden.
- **No fully specified finite 3m × 3n rectangular repetition is an orphan**, for any p < 512 and any m, n. Each one is a sub-patch of its doubly periodic tiling, and that tiling has a predecessor.
  - Lean: `GoeConj.rectPatch_not_orphan`.

### Not proved: finite rectangles as finite patterns (the literal conjecture)
A predecessor of the infinite tiling does not give a predecessor of the finite rectangle, because the finite pattern must be dead everywhere outside the rectangle. So the literal conjecture is **still open** from this work.

SAT evidence (CaDiCaL via pysat): for every one of the 512 patterns, the finite repetition surrounded by dead cells has a predecessor on each of these tile grids: 1×1, 1×2, 2×2, 1×3, 2×3, 3×3, 1×4, 2×4, 3×4, 4×4, 5×5, 6×6, 1×8, 3×8, 8×8 and 10×10. That is 16 × 512 = 8192 instances, with no failures. Every predecessor found fit within a margin of 2 beyond the one-cell halo. See `scan_finite_small.json` and `scan_finite_big.json`.

The framed-grid search (`framed.py`) fixes the interior of the predecessor to a periodic predecessor and solves for a boundary frame. Its full scan was stopped before producing any output, so there are no framed-grid findings.

## Conjecture 2: 4-cell-high Gardens of Eden
- Published status (LifeWiki): Eker showed that no Garden of Eden is 3 cells high or less. Wade proved on 2023-06-11 that there are **no height-4 orphans**, meaning patches with both live and dead cells specified. Whether a Garden of Eden whose live cells lie in four consecutive rows exists is still listed as open.
- Our check: we built the 4096-state strip automaton and ran its subset construction with a time limit of about 170 s. It reached 4053 subset states by level 3 and did not finish. With a bisimulation quotient (3025 classes), the determinization reached 62117 states at level 4 before timing out. We therefore **did not independently verify** the no-height-4-orphan result, and we have **no new result** on height-4 Gardens of Eden.

## Lean 4
Project: `lean4/` (Lean 4.37.1, no Mathlib). Files: `GoeConj/Life.lean`, `GoeConj/Certs.lean`, `GoeConj/Main.lean`.
`lake build` succeeds with 0 errors, 0 warnings and 0 `sorry`.

Axiom audit:
- `checkCert_sound` uses only `[propext, Classical.choice, Quot.sound]`.
- `certs_checked` uses `[propext, Classical.choice, native_decide]`.
- `tiling_hasParent` and `rectPatch_not_orphan` use `[propext, Classical.choice, Quot.sound, native_decide]`.
