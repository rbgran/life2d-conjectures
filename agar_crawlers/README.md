# Agar crawlers: the Oblique Speed Dichotomy Theorem

## 1. The open problem (LifeWiki "Problem" page)

**Agar crawlers / Minimum speed** (open):
> Does there exist a negative spaceship in an agar of density 1/2 that travels at a speed ≤ c/2?

LifeWiki notes the known partial results:
> In zebra stripes, a with-the-grain agar crawler must travel at c (making it a lightspeed bubble), but Hartmut
> Holzwart proved in 2006 that an against-the-grain agar crawler's speed is ≤ 2c/3.

So for horizontal zebra stripes the with-the-grain (horizontal) direction is already settled at speed `c`. The
remaining candidates for a `≤ c/2` crawler are the against-the-grain (vertical) direction and **oblique**
directions, i.e. displacements with a nonzero horizontal component that is still slower than `c`. This suite
rules out every such oblique direction, in **horizontal zebra stripes** and in **horizontal Venetian blinds**
(both density `1/2`), by a purely local argument formalized in Lean 4.

## 2. Formal setup

A configuration is `Config := Int → Int → Bool` on `ℤ × ℤ`, and `step` is one generation of `B3/S23`
(`AgarCrawlers/Life.lean`). `shift dx dy S` is `fun x y => S (x - dx) (y - dy)`, i.e. the pattern translated by
the vector `(dx, dy)`.

- `zebraH x y := decide (y % 2 = 0)`: horizontal zebra stripes (still-life agar, period 1).
- `venetianH t x y := decide ((y + 2*t) % 4 < 2)`: horizontal Venetian blinds at generation `t` (period-2
  phoenix agar).

`FinitePert A0 S` means `S` differs from the background `A0` somewhere, but only inside some finite box
`[-M, M]²`. The generic theorems are stated for the weaker `HorizBoundedPert` (the differences are confined to
a vertical strip `-M ≤ x ≤ M`, unbounded vertically).

An **agar crawler** is a finite (or horizontally bounded) perturbation `S` of the agar that, after `p > 0`
generations, equals its own translate by `(dx, dy)`, where the translate also restores the background agar.

## 3. The 1-step Left-Boundary Domino Property

Let `x₀` be the leftmost column in which a configuration `S` differs from the agar at generation `t`. The
**domino property** says: if the *next* generation `step S` differs from the agar at generation `t + 1`
somewhere in column `x₀ - 1` (one column to the left of the leftmost difference), then the generation after
that, `step (step S)`, differs from the agar at generation `t + 2` somewhere in column `x₀ - 2`.

In words: once the leftmost difference moves one column to the left, the neighbour counts in that column force
it to keep moving left by one column every generation, i.e. at full lightspeed `c`, forever.

```lean
structure DominoAgar where
  A : Nat → Config
  step_A : ∀ t, step (A t) = A (t + 1)
  flipX_A : ∀ t, flipX (A t) = A t
  domino : ∀ (t : Nat) (S : Config) (x₀ : Int),
    (∀ x y, x < x₀ → S x y = A t x y) →
    (∃ y, step S (x₀ - 1) y ≠ A (t + 1) (x₀ - 1) y) →
    ∃ y', step (step S) (x₀ - 2) y' ≠ A (t + 2) (x₀ - 2) y'
```

Both agars are proved to satisfy it (`zebraH_domino`, `venetianH_domino`), and both are invariant under the
horizontal reflection `flipX`.

**Proof idea (`DominoAgar.oblique_speed_dichotomy`).** Suppose `dx < 0`. The perturbation stays different from
the agar at every generation up to `p` (otherwise the whole configuration would be the agar, which the shift
would preserve). Let `x₀` be the leftmost differing column at generation 0.
- If the leftmost difference never steps left during the first `p` generations, it stays at column `≥ x₀`,
  but at generation `p` the configuration is the translate of the original by `(dx, dy)`, whose leftmost
  differing column is `x₀ + dx < x₀`. Contradiction.
- Otherwise, at the first generation `t₀` where the leftmost difference steps left, the domino property makes
  it advance left at speed `c` for the next `p` generations, so at generation `t₀ + p` its leftmost differing
  column is `x_t₀ - p`. But that generation is the translate of generation `t₀` by `(dx, dy)`, whose leftmost
  differing column is `x_t₀ + dx`. Hence `dx = -p`.

The case `dx > 0` reduces to `dx < 0` by reflecting with `flipX`, giving `dx = p`.

## 4. Theorems

| Theorem | Statement |
|---|---|
| `AgarCrawlers.DominoAgar.oblique_speed_dichotomy` | For any `DominoAgar`: if a non-empty horizontally bounded perturbation `S` of `D.A 0` satisfies `shift dx dy (D.A 0) = D.A p` and `stepN p S = shift dx dy S` with `p > 0`, then `dx = 0 ∨ dx = p ∨ dx = -p`. |
| `AgarCrawlers.DominoAgar.no_sublightspeed_horizontal_shift` | Under the same hypotheses with a finite perturbation and `-(p : Int) < dx ∧ dx < p`, necessarily `dx = 0`. |
| `AgarCrawlers.zebraH_oblique_speed_dichotomy` | Any non-empty finite perturbation `S` of `zebraH` with `stepN p S = shift dx dy S`, `p > 0` and `dy % 2 = 0` (so the stripes are restored) satisfies `dx = 0 ∨ dx = p ∨ dx = -p`. |
| `AgarCrawlers.zebraH_sublightspeed_must_be_against_grain` | Under the same hypotheses, if `-(p : Int) < dx ∧ dx < p` (horizontal speed `< c`), then `dx = 0`. |
| `AgarCrawlers.venetianH_oblique_speed_dichotomy` | Any non-empty finite perturbation `S` of `venetianH 0` with `stepN p S = shift dx dy S`, `p > 0` and `(dy + 2*p) % 4 = 0` (so the blinds are restored) satisfies `dx = 0 ∨ dx = p ∨ dx = -p`. |
| `AgarCrawlers.venetianH_sublightspeed_must_be_vertical` | Under the same hypotheses, if `-(p : Int) < dx ∧ dx < p`, then `dx = 0`. |

Consequences:
- In horizontal zebra stripes and horizontal Venetian blinds, **no agar crawler can move obliquely at a
  horizontal speed strictly between 0 and `c`**. Every sub-lightspeed crawler, and in particular every crawler
  of speed `≤ c/2`, must satisfy `dx = 0`, i.e. move purely against the grain (vertically).
- A crawler with `dx = ±p` moves horizontally at speed `c`, a lightspeed bubble; this is the only other
  possibility with a horizontal component.
- The open `≤ c/2` agar crawler problem is therefore reduced, in these two agars, to purely vertical
  (against-the-grain) motion. The problem itself, the existence or non-existence of a `≤ c/2` crawler, remains
  open.

## 5. Building and verifying

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean4 && lake build
```

Lean 4.37.1 (`lean-toolchain`), no Mathlib, no `native_decide`, no `sorry`. The root module
`lean4/AgarCrawlers.lean` runs `#print axioms` on the four agar-specific theorems, so `lake build` prints:

```
'AgarCrawlers.zebraH_oblique_speed_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgarCrawlers.zebraH_sublightspeed_must_be_against_grain' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgarCrawlers.venetianH_oblique_speed_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgarCrawlers.venetianH_sublightspeed_must_be_vertical' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The generic theorems have the same profile:

```
'AgarCrawlers.DominoAgar.oblique_speed_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgarCrawlers.DominoAgar.no_sublightspeed_horizontal_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgarCrawlers.zebraH_domino' depends on axioms: [propext, Classical.choice, Quot.sound]
'AgarCrawlers.venetianH_domino' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Files

```
README.md                   this file
lean4/AgarCrawlers.lean      root module (imports all files, #print axioms audit)
lean4/AgarCrawlers/Life.lean     B3/S23 on ℤ × ℤ, shift, flipX, FinitePert / HorizBoundedPert
lean4/AgarCrawlers/Domino.lean   DominoAgar and the generic Oblique Speed Dichotomy
lean4/AgarCrawlers/Zebra.lean    zebraH, zebraH_domino, zebraH_oblique_speed_dichotomy
lean4/AgarCrawlers/Venetian.lean venetianH, venetianH_domino, venetianH_oblique_speed_dichotomy
```
