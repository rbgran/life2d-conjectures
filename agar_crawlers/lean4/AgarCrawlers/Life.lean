/-
  Conway's Game of Life (B3/S23) on ℤ × ℤ.
  Zero Mathlib, pure Lean 4.
-/

namespace AgarCrawlers

/-- Infinite 2D binary configuration on ℤ × ℤ. -/
abbrev Config := Int → Int → Bool

/-- Convert a Bool to 0 or 1. -/
@[inline] def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Moore neighborhood live-cell count (8 neighbors). -/
def nbrCount (S : Config) (x y : Int) : Nat :=
  b2n (S (x - 1) (y - 1)) + b2n (S x (y - 1)) + b2n (S (x + 1) (y - 1)) +
  b2n (S (x - 1) y)                           + b2n (S (x + 1) y) +
  b2n (S (x - 1) (y + 1)) + b2n (S x (y + 1)) + b2n (S (x + 1) (y + 1))

/-- One generation of Conway's Game of Life (B3/S23). -/
def step (S : Config) (x y : Int) : Bool :=
  let n := nbrCount S x y
  decide (n = 3) || (S x y && decide (n = 2))

/-- Iterate step for k generations. -/
def stepN : Nat → Config → Config
  | 0, S => S
  | k + 1, S => step (stepN k S)

theorem stepN_zero (S : Config) : stepN 0 S = S := rfl

theorem stepN_succ (k : Nat) (S : Config) : stepN (k + 1) S = step (stepN k S) := rfl

theorem stepN_add (m n : Nat) (S : Config) : stepN (m + n) S = stepN n (stepN m S) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change step (stepN (m + k) S) = step (stepN k (stepN m S))
    rw [ih]

/-- Locality of step: if S and T agree on the 3×3 neighborhood of (x, y), then step S x y = step T x y. -/
theorem step_eq_of_nbrs {S T : Config} {x y : Int}
    (h : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → S (x + dx) (y + dy) = T (x + dx) (y + dy)) :
    step S x y = step T x y := by
  have h00 : S x y = T x y := by simpa using h 0 0 (by omega) (by omega) (by omega) (by omega)
  have h11 : S (x - 1) (y - 1) = T (x - 1) (y - 1) := by
    simpa [Int.sub_eq_add_neg] using h (-1) (-1) (by omega) (by omega) (by omega) (by omega)
  have h01 : S x (y - 1) = T x (y - 1) := by
    simpa [Int.sub_eq_add_neg] using h 0 (-1) (by omega) (by omega) (by omega) (by omega)
  have hp1 : S (x + 1) (y - 1) = T (x + 1) (y - 1) := by
    simpa [Int.sub_eq_add_neg] using h 1 (-1) (by omega) (by omega) (by omega) (by omega)
  have hm0 : S (x - 1) y = T (x - 1) y := by
    simpa [Int.sub_eq_add_neg] using h (-1) 0 (by omega) (by omega) (by omega) (by omega)
  have hp0 : S (x + 1) y = T (x + 1) y := by
    simpa using h 1 0 (by omega) (by omega) (by omega) (by omega)
  have hmp : S (x - 1) (y + 1) = T (x - 1) (y + 1) := by
    simpa [Int.sub_eq_add_neg] using h (-1) 1 (by omega) (by omega) (by omega) (by omega)
  have h0p : S x (y + 1) = T x (y + 1) := by
    simpa using h 0 1 (by omega) (by omega) (by omega) (by omega)
  have hpp : S (x + 1) (y + 1) = T (x + 1) (y + 1) := by
    simpa using h 1 1 (by omega) (by omega) (by omega) (by omega)
  unfold step nbrCount
  rw [h00, h11, h01, hp1, hm0, hp0, hmp, h0p, hpp]

/-- Spatial translation of a configuration by (dx, dy). -/
def shift (dx dy : Int) (S : Config) : Config :=
  fun x y => S (x - dx) (y - dy)

theorem nbrCount_shift (dx dy : Int) (S : Config) (x y : Int) :
    nbrCount (shift dx dy S) x y = nbrCount S (x - dx) (y - dy) := by
  unfold nbrCount shift
  have h1 : x - 1 - dx = (x - dx) - 1 := by omega
  have h2 : x + 1 - dx = (x - dx) + 1 := by omega
  have h3 : y - 1 - dy = (y - dy) - 1 := by omega
  have h4 : y + 1 - dy = (y - dy) + 1 := by omega
  rw [h1, h2, h3, h4]

theorem step_shift (dx dy : Int) (S : Config) :
    step (shift dx dy S) = shift dx dy (step S) := by
  funext x y
  unfold step
  rw [nbrCount_shift]
  rfl

theorem stepN_shift (k : Nat) (dx dy : Int) (S : Config) :
    stepN k (shift dx dy S) = shift dx dy (stepN k S) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stepN_succ, ih, step_shift, ← stepN_succ]

/-- Horizontal reflection x ↦ -x. -/
def flipX (S : Config) : Config :=
  fun x y => S (-x) y

theorem nbrCount_flipX (S : Config) (x y : Int) :
    nbrCount (flipX S) x y = nbrCount S (-x) y := by
  unfold nbrCount flipX
  have h1 : -(x - 1) = -x + 1 := by omega
  have h2 : -(x + 1) = -x - 1 := by omega
  rw [h1, h2]
  omega

theorem step_flipX (S : Config) : step (flipX S) = flipX (step S) := by
  funext x y
  unfold step
  rw [nbrCount_flipX]
  rfl

theorem stepN_flipX (k : Nat) (S : Config) : stepN k (flipX S) = flipX (stepN k S) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stepN_succ, ih, step_flipX, ← stepN_succ]

theorem flipX_shift (dx dy : Int) (S : Config) :
    flipX (shift dx dy S) = shift (-dx) dy (flipX S) := by
  funext x y
  unfold flipX shift
  have h : -x - dx = -(x - -dx) := by omega
  rw [h]

/-- A non-empty horizontally bounded perturbation of background A0. -/
def HorizBoundedPert (A0 S : Config) : Prop :=
  (∃ x y, S x y ≠ A0 x y) ∧ (∃ M : Int, ∀ x y, (x < -M ∨ x > M) → S x y = A0 x y)

/-- A non-empty finite perturbation of background A0. -/
def FinitePert (A0 S : Config) : Prop :=
  (∃ x y, S x y ≠ A0 x y) ∧
  (∃ M : Int, ∀ x y, (x < -M ∨ x > M ∨ y < -M ∨ y > M) → S x y = A0 x y)

theorem FinitePert.toHorizBounded {A0 S : Config} (h : FinitePert A0 S) :
    HorizBoundedPert A0 S :=
  ⟨h.1, let ⟨M, hM⟩ := h.2; ⟨M, fun x y hx => hM x y (by omega)⟩⟩

end AgarCrawlers
