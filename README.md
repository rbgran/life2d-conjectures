# 2D Life conjecture results

Machine-checked Lean 4 proofs, counterexamples and certificates for conjectures about Conway's Game of Life
(`B3/S23`) and the variant rule `B34/S23`, mostly drawn from the ConwayLife "Unproven conjectures" thread
(`t=3180`). Each of the nine folders is a self-contained Lean 4 project (Lean 4.37.1, no Mathlib) together
with its summary, and where applicable standalone Python verifiers and certificate data.

> Companion repository (3D Life discoveries): **[rbgran/life3d-discoveries](https://github.com/rbgran/life3d-discoveries)**

## Results

| # | Folder | Result | Main theorem(s) | Status | Axiom profile |
|---|---|---|---|---|---|
| 1 | [`agar_density/`](agar_density/) | Oscillating-agar density upper bounds for every doubly-periodic `B3/S23` agar (any periods `X, Y, T ≥ 1`, including `T = 1` still lifes): `3×3×2` window `≤ 1290323/2500000 = 0.5161292`, `3×4×2` window `≤ 102923979/200000000 = 0.514619895`, and the **record `4×4×2` bound `≤ 51034547/100000000 = 0.51034547`** | `AgarDensity.agar_density_bound_3x3x2`, `agar_density_bound_3x4x2`, `agar_density_bound_4x4x2` | Proved (exact integer LP dual certificates) | standard + `native_decide` (+ `bv_decide` for `4×4×2`) |
| 2 | [`pop_growth_bound/`](pop_growth_bound/) | Exact next-generation population bound: any finite `B3/S23` pattern with `n ≥ 5` live cells has at most `3n − 6` live cells in the next generation (tight) | `PopGrowth.pop_growth_3n_minus_6`, `tight_line` | Proved | standard only, pure combinatorial, no `native_decide` |
| 3 | [`line_dieout/`](line_dieout/) | Complete `1×n` line die-out conjecture: the `1×n` line dies out iff `n ∈ {1, 2, 6, 14, 15, 18, 19, 23, 24}` | `LineDieout.main_conjecture` | Proved | theory standard only; finite certificates use `native_decide` |
| 4 | [`still_life_finitization/`](still_life_finitization/) | Disproof of Ilkka Törmä's `#570` finitization condition (both bi-infinite and explicit `2 × (27N + 12)` finite-strip formulations for every `N : Nat`) via the uncountable `4/9`-density self-forcing shift `Σ_+` (the full still-life finitization conjecture remains open) | `StillLifeFinitization.torma570_refuted`, `torma570_finiteStrip_refuted`, `boundedSigmaPlus_finiteStrip_forced`, `sigmaPlus_forced_forever`, `periodicFamily_forced_forever`, `F1_not_period9_on_row` | `#570` condition refuted | standard only |
| 5 | [`phoenix_density/`](phoenix_density/) | Disproof of the phoenix `1/4` density conjecture (`#324`): two `D4`+translation-inequivalent `7×14` non-venetian-blinds period-2 phoenix agars of phase density `28/98 = 2/7`. Upper bounds for phoenix agars: universal `≤ 1/2`; general-period No-VB `≤ 383679/1000000 = 0.383679`; **unconditional non-VB period-2 single-phase bound `≤ 2857143/10000000 = 0.2857143`** via kernel-verified `3×4×2` VB rigidity and toroidal phase-population equality (within `1.43×10⁻⁸` of `2/7`) | `PhoenixDensity.p2_phoenix_phase_density_bound_of_not_vb`, `PeriodicAgar.noVB34ST_of_not_isGlobalVB`, `PeriodicAgar.p2_phoenix_phasePop_eq`, `agars_inequivalent_d4_shift`, `agar1_model_phoenix`, `agar2_model_phoenix`, `phoenix_density_bound_3x3x2`, `phoenix_density_bound_3x3x2_novb`, `p2_phoenix_density_bound_3x4x2_novb` | `#324` disproved; period-2 non-VB maximum pinned to `2/7` (up to `1.43×10⁻⁸`) | rigidity & phasePop standard only; LP & counterexample checks use `native_decide` |
| 6 | [`phoenix_odd/`](phoenix_odd/) | Disproof of the odd-population phoenix conjecture (`#503`) with a **39-cell `16×18` record** period-2 phoenix (`18×18` is the minimum square bounding box); pure structural symmetry theorems; `#261–#263`: no nonempty period-1, period-3, period-5 **or period-7** phoenix exists, finite or infinite (p7 via 25 trimmed LRAT certificates over all 10 D4 birth orbits) | `PhoenixOdd.conjecture_503_disproved`, `oddPhoenix39_valid`, `p2_phoenix_constant_pop`, `p2_phoenix_c2_even_pop`, `no_p1_phoenix`, `no_p3_phoenix`, `p5_no_heavy_2x2`, `no_p5_phoenix`, `p7_no_heavy_2x2`, `no_p7_phoenix` | `#503` disproved; `p1/p3/p5/p7` impossible | symmetry theorems standard only; LRAT-checked `p3`/`p5`/`p7` proofs use `native_decide` |
| 7 | [`goe_conjectures/`](goe_conjectures/) | Garden-of-Eden conjecture (`#4`), **literal finite-pattern version proved**: for all 512 `3×3` patterns and all `m, n ≥ 1`, the finite `3m×3n` rectangular repetition surrounded by dead cells has a finite-support predecessor (918 CaDiCaL certificates over the 102 D4 orbits, normalized to period 6). Also: all 512 doubly-periodic `3×3` tilings have a periodic predecessor on a torus of at most `6×6` | `GoeConj.finiteRect_hasFiniteParent`, `GoeConj.finiteRect_not_garden_of_eden`, `GoeConj.tiling_hasParent`, `GoeConj.rectPatch_not_orphan` | Proved (conjecture 1) | standard + `native_decide` |
| 8 | [`b34s23_still_lifes/`](b34s23_still_lifes/) | `B34/S23` still-life conjectures (`#19`, `#357`), **complete arbitrary-size proof**: every finite 8-connected `B34/S23` still life is a translate and D4 symmetry of `block`, `boat`, `ship`, `beehive` or `longship`; every nonempty finite `B34/S23` still life contains an 8-isolated copy of one of them. Uses a 705-step LRAT corner certificate (`CertCorner`) and a 402-step LRAT wave certificate (`CertWave`) | `B34S23.exists_isolated_known_component`, `B34S23.b34s23_still_life_classification`, `block_still`, …, `longship_still`, `still_append_of_separated` | Proved (arbitrary size) | standard + 6 isolated `native_decide` certificate checks |
| 9 | [`agar_crawlers/`](agar_crawlers/) | **Oblique Speed Dichotomy** for the agar crawler `≤ c/2` minimum-speed problem: any finite perturbation of horizontal zebra stripes or horizontal Venetian blinds (both density `1/2`) that translates by `(dx, dy)` in `p > 0` generations (restoring the agar) must satisfy `dx = 0 ∨ dx = p ∨ dx = -p`; hence every sub-lightspeed, and in particular every `≤ c/2`, crawler in these agars moves purely against the grain (`dx = 0`). The existence of a `≤ c/2` crawler remains open | `AgarCrawlers.zebraH_oblique_speed_dichotomy`, `zebraH_sublightspeed_must_be_against_grain`, `venetianH_oblique_speed_dichotomy`, `venetianH_sublightspeed_must_be_vertical`, `DominoAgar.oblique_speed_dichotomy` | Proved (oblique directions ruled out) | standard only, no `native_decide` |

"Standard" means Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`. `native_decide`
adds compiler-trust axioms for finite exhaustive checks. No suite uses `sorry`.

Each folder's `SUMMARY.md` (for `agar_crawlers/`, its `README.md`) gives the full statement, context, prior work and verification details.

## Quickstart

Requirements: [elan](https://github.com/leanprover/elan) (it installs Lean 4.37.1 automatically from each
`lean-toolchain`) and Python 3 (standard library only for the verifiers below).

Build and verify everything at once:

```bash
export PATH="$HOME/.elan/bin:$PATH"
bash verify_all.sh      # lake build in all 9 suites + python3 phoenix_density/verify.py
```

Or build each suite individually:

```bash
export PATH="$HOME/.elan/bin:$PATH"

cd agar_density/lean4 && lake build && cd ../..
cd pop_growth_bound/lean4 && lake build && cd ../..
cd line_dieout/lean4 && lake build && cd ../..
cd still_life_finitization/lean4 && lake build && cd ../..
cd phoenix_density/lean4 && lake build && lake env lean Audit.lean && cd ../..
cd phoenix_odd/lean4 && lake build && cd ../..
cd goe_conjectures/lean4 && lake build && cd ../..
cd b34s23_still_lifes/lean4 && lake build && lake env lean Ax.lean && cd ../..
cd agar_crawlers/lean4 && lake build && cd ../..
```

Standalone Python verifiers (independent of Lean, standard library only):

```bash
python3 agar_density/verify_bound.py     # 3x3x2 and 3x4x2 certificates, tables read from the Lean sources
python3 agar_density/verify_4x4x2.py     # 4x4x2 record certificate (re-enumerates ~1.0e8 windows; ~10+ min)
python3 phoenix_density/verify.py        # #324 counterexamples + all 3 phoenix certificates (<= 1/2, No-VB, p2 No-VB); prints ALL CHECKS PASSED
python3 phoenix_density/verify_714.py    # independent check of the 7x14 density-2/7 phoenix agar
```

Optional SAT scripts (`b34s23_still_lifes/sat_conn.py`, `still_life_finitization/verify_finitization.py`)
need `python-sat` and reproduce the search results; they are not needed for the Lean proofs.

## Repository layout

```
README.md                     this file
LICENSE                       MIT License
verify_all.sh                 builds all 9 Lean 4 suites, checks for warnings/sorry, runs phoenix_density/verify.py
check_no_sorry.py             helper used by verify_all.sh (comment-aware source scan for sorry)
axioms_report.txt             saved #print axioms output for the main theorems of all 9 suites
agar_density/                 3x3x2, 3x4x2 and record 4x4x2 oscillating-agar density bounds
pop_growth_bound/             |step(S)| <= 3|S| - 6 for |S| >= 5
line_dieout/                  complete 1xn line die-out theorem
still_life_finitization/      refutation of Torma's #570 condition
phoenix_density/              #324 disproof (2/7 phoenix agars) + <= 1/2, No-VB and p2 No-VB phoenix bounds
phoenix_odd/                  #503 disproof (39-cell record) + p1/p3/p5/p7 impossibility (36 LRAT in lean4/certs/)
goe_conjectures/              #4: finite 3mx3n repetitions of 3x3 patterns have predecessors
b34s23_still_lifes/           #19, #357: complete B34/S23 still-life classification
agar_crawlers/                oblique speed dichotomy for zebra stripes and Venetian blinds (README.md)
```

Each suite folder contains `lean4/` (the Lean project) and, where produced, `SUMMARY.md` and `results.json`.
Large solver scratch files (`.drat`, `.cnf`, `.npy`, `.npz`, `.bin`) are intentionally excluded; all certificates
needed by `lake build` (including the 36 trimmed LRAT proofs in `phoenix_odd/lean4/certs/`, 333 MB in total,
largest 40.0 MB) are included. The LRAT proofs for `b34s23_still_lifes` are embedded in the Lean sources.

## Acknowledgements & citation

These results, counterexamples, SAT/LRAT certificates, verification scripts, and Lean 4 formalizations were produced in collaboration with **Grok** (Grok Bot).

If you reference these results or proofs, please cite this repository and credit Grok alongside the repository author (rbgran).

## License

[MIT](LICENSE) © 2026 rbgran.
