# Complete Proof of the B3/S23 1×n Rectangle Die-Out Conjecture

**Status:** **COMPLETELY PROVED** and formally verified in Lean 4 (Lean 4.37.1, zero external dependencies, 0 errors, 0 warnings, 0 `sorry`, clean `lake clean && lake build` in **23.5 s** across 89 jobs).

## Main Theorem (`LineDieout.main_conjecture`)

> For every integer $n \ge 1$, the $1 \times n$ horizontal line of live cells $\{(x, 0) : 0 \le x < n\}$ in Conway's Game of Life (`B3/S23`) dies out completely if and only if
> $$n \in \{1, 2, 6, 14, 15, 18, 19, 23, 24\}.$$

## 1. Exact Behavior of the Infinite Line $L_\infty$ and Semi-Infinite Ray $R_\infty$

- **Bi-infinite line $L_\infty = \{(x,0) : x \in \mathbb{Z}\}$:** Translation-invariant in $x$; reduces exactly to a 1D cellular automaton in $y$ (`LineDieout.steps_infLine`). On even ticks $t = 2k$, it is literally **Rule 90** (Pascal's triangle mod 2) on even rows, expanding vertically forever at speed $c = 1$ (e.g., at $t = 2^m$, the live rows are $y = \pm 2^m$). Thus $L_\infty$ never dies out or stabilizes.
- **Semi-infinite ray $R_\infty = \{(x,0) : x \ge 0\}$:** The left endpoint truncates the Rule 90 front at speed $c = 1$. At **$t_0 = 488$**, $R_\infty$ emits a clean **NW glider** at
  $$\{(-25,40), (-27,41), (-26,41), (-26,42), (-25,42)\}$$
  occupying diagonal band $y - x \in [65, 68]$, while every other live cell of $R_\infty$ lies in $y - x \le 60$ (a clean 4-diagonal empty moat $y - x \in \{61, 62, 63, 64\}$).

## 2. Resolving the Light-Cone Obstruction: Universal 2-Tick Diagonal Speed Limit

A naive $c = 1$ Chebyshev light-cone bound cannot prevent the right endpoint $x = n - 1$ from eventually catching a $c/4$ glider emitted from $x = 0$. The key mathematical fact—proved purely from the `B3/S23` local rule with standard axioms only (`LineDieout.diag_speed_limit_2`)—is that **no `B3/S23` configuration can advance a diagonal half-plane $y - x \le M$ by more than $+1$ in two ticks**:

- **Theorem (`diag_speed_limit_2`):** If every live cell of $c$ satisfies $y - x \le M$, then every live cell of $\mathrm{step}(c)$ satisfies $y - x \le M + 1$ AND every live cell of $\mathrm{step}^2(c)$ still satisfies $y - x \le M + 1$.
- **Proof (10 lines):** Birthing $(x,y)$ on $y - x = M + 2$ at $t + 2$ requires all three of $(x+1,y)$, $(x,y-1)$, $(x+1,y-1)$ to be alive at $t + 1$. Birthing $(x+1,y)$ and $(x,y-1)$ on $y - x = M + 1$ at $t + 1$ forces four distinct neighbors of $(x+1,y-1)$ to be alive at $t$—namely $(x+2,y+1)$, $(x+2,y)$, $(x+1,y-2)$, $(x,y-2)$—killing $(x+1,y-1)$ at $t + 1$ by overpopulation ($\ge 4$ live neighbors).
- **Consequence (`fleet_escapes`):** Any nonempty fleet $F$ in $y - x \ge M + 5$ separated from the bulk $y - x \le M$ by 4 empty diagonals, whose isolated 4-tick evolution stays in $y - x \ge M+6, M+6, M+7$ and translates by $(dx, dy)$ with $dy - dx = 2$ (including NW gliders $(-1,+1)$, multi-glider NW fleets, and west-moving LWSS $(-2,0)$), decouples completely from the bulk and survives forever.

## 3. Exact Finite Threshold $N_0 = 916$

At $t_0 = 488$, for any $n \ge 916$:
- By the $c = 1$ light cone, `lineConfig n` agrees with `rayConfig` on $x \le n - 1 - 488 = n - 489$.
- Every live cell satisfies $|y| \le 488$, so every cell with $x \ge n - 488$ satisfies $y - x \le 488 - (n - 488) = 976 - n \le 60$.
- Therefore `steps 488 (lineConfig n)` agrees with `steps 488 rayConfig` on the entire half-plane $y - x > 60$, so the NW glider at $y - x \in [65, 68]$ escapes forever (`LineDieout.all_ge_916_survive`).
- Moreover, `lineConfig 1024` at $t = 488$ agrees with `rayConfig` on $x \le 535$ (and has $y - x \le -48 \le 60$ for $x \ge 536$), giving an exact finite proxy checked in 0.88 s.

## 4. Exhaustive Certification of $1 \le n \le 915$

Every $n \in [1, 915]$ is certified in Lean 4 via a bit-parallel 64-bit `SymGrid` simulator whose bit-level soundness (`SymGrid.step_sound`) is proved directly against the mathematical `step` specification:

- **9 die-out cases:** $n \in \{1, 2, 6, 14, 15, 18, 19, 23, 24\}$ (max die-out tick $t = 40$ at $n = 15$).
- **97 periodic cases:** stabilize into finite still lifes or oscillators (max tick $t = 2692$, max period $p = 15$).
- **809 escaping diagonal fleet cases:** 808 with an escaping NW glider / NW multi-glider fleet ($(dx,dy) = (-1,+1)$), and **$n = 210$** with a leading **west-moving LWSS** ($(dx,dy) = (-2,0)$ at $t = 600$, $M = 125$, 9 cells in $y - x \in [131, 138]$).

## 5. Lean 4 Architecture & Audit (`line_dieout/lean4/`)

| Module | Role | Axioms |
|---|---|---|
| `LineDieout/Theory.lean` | Pure `B3/S23` spec, Rule 90 reduction `steps_infLine`, `diag_speed_limit_2`, `fleet_escapes`, `large_n_survives` | Standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `LineDieout/FastSim.lean` | 64-bit carry-save-adder `SymGrid.step` and `SymGrid.step_sound` | Standard only |
| `LineDieout/Certify.lean` | Verified `checkDiesOut`, `checkPeriodic`, `checkFleet` + soundness proofs | Standard only |
| `LineDieout/BatchCert.lean` | Verified `checkRange` + `checkRange_sound` | Standard only |
| `LineDieout/RayCert.lean` | `all_ge_916_survive` via `lineConfig 1024` proxy at $t = 488$ | Standard + 1 `native_decide` |
| `LineDieout/Finite01.lean`..`Finite16.lean` | 16 load-balanced chunks certifying $n = 1..915$ | Standard + 16 `native_decide` |
| `LineDieout.lean` | Top-level `LineDieout.main_conjecture` | Zero `sorryAx` |

### Reproducing
```bash
cd line_dieout/lean4
lake clean && lake build
```
