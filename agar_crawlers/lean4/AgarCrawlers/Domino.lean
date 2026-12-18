/-
  Abstract Left-Boundary Domino → Oblique Speed Dichotomy Theorem.
  Applies uniformly to any horizontally reflection-invariant agar satisfying the
  1-step left-boundary domino property (including zebra stripes and Venetian blinds).
-/
import AgarCrawlers.Life

namespace AgarCrawlers

/-- x₀ is the exact leftmost column where S differs from A. -/
def IsLeftmostDiff (A S : Config) (x₀ : Int) : Prop :=
  (∀ x y, x < x₀ → S x y = A x y) ∧ (∃ y, S x₀ y ≠ A x₀ y)

theorem IsLeftmostDiff.unique {A S : Config} {x₀ x₁ : Int}
    (h0 : IsLeftmostDiff A S x₀) (h1 : IsLeftmostDiff A S x₁) : x₀ = x₁ := by
  rcases h0 with ⟨hl0, ⟨y0, hd0⟩⟩
  rcases h1 with ⟨hl1, ⟨y1, hd1⟩⟩
  apply Classical.byContradiction; intro hne
  rcases Int.lt_or_gt_of_ne hne with hlt | hgt
  · exact hd0 (hl1 x₀ y0 hlt)
  · exact hd1 (hl0 x₁ y1 hgt)

/-- Every non-empty perturbation that agrees with A for x < L has a leftmost differing column. -/
theorem exists_leftmostDiff {A S : Config} {L : Int}
    (hL : ∀ x y, x < L → S x y = A x y)
    (hne : ∃ x y, S x y ≠ A x y) :
    ∃ x₀ : Int, IsLeftmostDiff A S x₀ := by
  rcases hne with ⟨x1, y1, h1⟩
  have hge : L ≤ x1 := by
    apply Classical.byContradiction; intro hlt
    exact h1 (hL x1 y1 (by omega))
  suffices ∀ n : Nat, (∃ y, S (L + n) y ≠ A (L + n) y) → ∃ x₀ : Int, IsLeftmostDiff A S x₀ by
    apply this (x1 - L).toNat
    refine ⟨y1, ?_⟩
    have heq : L + ↑(x1 - L).toNat = x1 := by omega
    rw [heq]
    exact h1
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hex
    by_cases hprev : ∃ m : Nat, m < n ∧ ∃ y, S (L + m) y ≠ A (L + m) y
    · rcases hprev with ⟨m, hmn, hm⟩
      exact ih m hmn hm
    · refine ⟨L + n, ?_, hex⟩
      intro x y hx
      by_cases hltL : x < L
      · exact hL x y hltL
      · apply Classical.byContradiction; intro hdiff
        have hmn : (x - L).toNat < n := by omega
        have heq : L + ↑(x - L).toNat = x := by omega
        apply hprev
        exact ⟨(x - L).toNat, hmn, y, by rw [heq]; exact hdiff⟩

/-- Agreement to the left of x₀ propagates to x₀ - 1 after one step. -/
theorem step_agree_left {A S : Config} {x₀ : Int}
    (h : ∀ x y, x < x₀ → S x y = A x y) :
    ∀ x y, x < x₀ - 1 → step S x y = step A x y := by
  intro x y hx
  apply step_eq_of_nbrs
  intro dx dy hdx1 hdx2 _ _
  exact h (x + dx) (y + dy) (by omega)

/-- Structure packaging a time-evolving agar with the 1-step left-boundary domino property. -/
structure DominoAgar where
  A : Nat → Config
  step_A : ∀ t, step (A t) = A (t + 1)
  flipX_A : ∀ t, flipX (A t) = A t
  domino : ∀ (t : Nat) (S : Config) (x₀ : Int),
    (∀ x y, x < x₀ → S x y = A t x y) →
    (∃ y, step S (x₀ - 1) y ≠ A (t + 1) (x₀ - 1) y) →
    ∃ y', step (step S) (x₀ - 2) y' ≠ A (t + 2) (x₀ - 2) y'

namespace DominoAgar

theorem stepN_A (D : DominoAgar) (k t : Nat) : stepN k (D.A t) = D.A (t + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stepN_succ, ih, D.step_A]
    rfl

theorem domino_iter_aux (D : DominoAgar) (t : Nat) (S : Config) (x₀ : Int)
    (hleft : ∀ x y, x < x₀ → S x y = D.A t x y)
    (hstep : ∃ y, step S (x₀ - 1) y ≠ D.A (t + 1) (x₀ - 1) y) :
    ∀ k : Nat,
      (∀ x y, x < x₀ - k → stepN k S x y = D.A (t + k) x y) ∧
      (∃ y, stepN (k + 1) S (x₀ - k - 1) y ≠ D.A (t + k + 1) (x₀ - k - 1) y) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro x y hx; exact hleft x y (by omega)
    · simpa [stepN_succ, stepN_zero] using hstep
  | succ k ih =>
    rcases ih with ⟨hlk, hdk⟩
    have hl_next : ∀ x y, x < x₀ - (k + 1 : Nat) → stepN (k + 1) S x y = D.A (t + (k + 1)) x y := by
      intro x y hx
      rw [stepN_succ]
      have h1 := step_agree_left hlk x y (by omega)
      rw [h1, D.step_A]; rfl
    have hd_next : ∃ y, stepN (k + 2) S (x₀ - (k + 1 : Nat) - 1) y ≠ D.A (t + (k + 1) + 1) (x₀ - (k + 1 : Nat) - 1) y := by
      have hdom := D.domino (t + k) (stepN k S) (x₀ - k) hlk (by simpa [stepN_succ] using hdk)
      rcases hdom with ⟨y', hy'⟩
      refine ⟨y', ?_⟩
      have hx : x₀ - ↑(k + 1) - 1 = x₀ - ↑k - 2 := by omega
      have ht : t + (k + 1) + 1 = t + k + 2 := by omega
      rw [hx, ht]
      simpa [stepN_succ] using hy'
    exact ⟨hl_next, hd_next⟩

theorem domino_leftmost (D : DominoAgar) (t : Nat) (S : Config) (x₀ : Int)
    (hleft : ∀ x y, x < x₀ → S x y = D.A t x y)
    (hstep : ∃ y, step S (x₀ - 1) y ≠ D.A (t + 1) (x₀ - 1) y)
    (k : Nat) (hk : 1 ≤ k) :
    IsLeftmostDiff (D.A (t + k)) (stepN k S) (x₀ - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 := D.domino_iter_aux t S x₀ hleft hstep m
  have h2 := D.domino_iter_aux t S x₀ hleft hstep (m + 1)
  refine ⟨h2.1, ?_⟩
  rcases h1.2 with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  have hx : x₀ - ↑(m + 1) = x₀ - ↑m - 1 := by omega
  have ht : t + (m + 1) = t + m + 1 := by omega
  rw [hx, ht]
  exact hy

theorem isLeftmostDiff_shift {A S : Config} {dx dy x₀ : Int}
    (h : IsLeftmostDiff A S x₀) :
    IsLeftmostDiff (shift dx dy A) (shift dx dy S) (x₀ + dx) := by
  rcases h with ⟨hl, ⟨y, hd⟩⟩
  refine ⟨?_, ⟨y + dy, ?_⟩⟩
  · intro x y' hx
    exact hl (x - dx) (y' - dy) (by omega)
  · unfold shift
    have hx : x₀ + dx - dx = x₀ := by omega
    have hy : y + dy - dy = y := by omega
    rw [hx, hy]
    exact hd

/-- Negative-dx case: if dx < 0, then dx = -(p : Int). -/
theorem neg_dx_eq_neg_p (D : DominoAgar) {S : Config} {dx dy : Int} {p : Nat}
    (hp : 0 < p)
    (hpert : HorizBoundedPert (D.A 0) S)
    (hA_shift : shift dx dy (D.A 0) = D.A p)
    (hS_shift : stepN p S = shift dx dy S)
    (hdx : dx < 0) :
    dx = -(p : Int) := by
  rcases hpert with ⟨hne0, ⟨M, hM⟩⟩
  have hagree : ∀ t : Nat, ∀ x y, x < -M - t → stepN t S x y = D.A t x y := by
    intro t
    induction t with
    | zero =>
      intro x y hx
      exact hM x y (Or.inl (by omega))
    | succ t ih =>
      intro x y hx
      rw [stepN_succ]
      have h1 := step_agree_left ih x y (by omega)
      rw [h1, D.step_A]
  have hne : ∀ t : Nat, t ≤ p → ∃ x y, stepN t S x y ≠ D.A t x y := by
    intro t htp
    apply Classical.byContradiction; intro heq
    have hfun : stepN t S = D.A t := by
      funext x y
      apply Classical.byContradiction; intro hdiff
      exact heq ⟨x, y, hdiff⟩
    have hstep_p : stepN p S = D.A p := by
      have hsplit : p = t + (p - t) := by omega
      rw [hsplit, stepN_add, hfun, D.stepN_A]
    rw [hS_shift, ← hA_shift] at hstep_p
    rcases hne0 with ⟨x0, y0, h0⟩
    have hpt := congrFun (congrFun hstep_p (x0 + dx)) (y0 + dy)
    unfold shift at hpt
    have hx : x0 + dx - dx = x0 := by omega
    have hy : y0 + dy - dy = y0 := by omega
    rw [hx, hy] at hpt
    exact h0 hpt
  have hex : ∀ t : Nat, t ≤ p → ∃ x₀ : Int, IsLeftmostDiff (D.A t) (stepN t S) x₀ :=
    fun t htp => exists_leftmostDiff (hagree t) (hne t htp)
  obtain ⟨x0, hx0⟩ := hex 0 (Nat.zero_le p)
  have hdec : ∃ t : Nat, t < p ∧ ∃ xt : Int,
      IsLeftmostDiff (D.A t) (stepN t S) xt ∧
      ∃ y, step (stepN t S) (xt - 1) y ≠ D.A (t + 1) (xt - 1) y := by
    apply Classical.byContradiction; intro hno
    have hmono : ∀ k : Nat, k ≤ p → ∀ x y, x < x0 → stepN k S x y = D.A k x y := by
      intro k
      induction k with
      | zero => intro _ x y hx; exact hx0.1 x y hx
      | succ k ih =>
        intro hkp
        have hlk := ih (by omega)
        obtain ⟨xk, hxk⟩ := hex k (by omega)
        have hx0_le : x0 ≤ xk := by
          apply Classical.byContradiction; intro hlt
          rcases hxk.2 with ⟨yk, hyk⟩
          exact hyk (hlk xk yk (by omega))
        intro x y hx
        rw [stepN_succ]
        by_cases hlt1 : x < xk - 1
        · have h1 := step_agree_left hxk.1 x y hlt1
          rw [h1, D.step_A]
        · have hxeq : x = xk - 1 := by omega
          rw [hxeq]
          apply Classical.byContradiction; intro hdiff
          exact hno ⟨k, by omega, xk, hxk, y, hdiff⟩
    have hxp : IsLeftmostDiff (D.A p) (stepN p S) (x0 + dx) := by
      rw [hS_shift, ← hA_shift]
      exact isLeftmostDiff_shift hx0
    rcases hxp.2 with ⟨yp, hyp⟩
    exact hyp (hmono p (Nat.le_refl p) (x0 + dx) yp (by omega))
  rcases hdec with ⟨t0, ht0p, xt0, hxt0, hstep_t0⟩
  have hdom_p : IsLeftmostDiff (D.A (t0 + p)) (stepN p (stepN t0 S)) (xt0 - p) :=
    D.domino_leftmost t0 (stepN t0 S) xt0 hxt0.1 hstep_t0 p hp
  have hS_tp : stepN p (stepN t0 S) = shift dx dy (stepN t0 S) := by
    rw [← stepN_add, Nat.add_comm t0 p, stepN_add, hS_shift, stepN_shift]
  have hA_tp : D.A (t0 + p) = shift dx dy (D.A t0) := by
    have h1 : D.A (t0 + p) = stepN t0 (D.A p) := by
      rw [D.stepN_A, Nat.add_comm]
    rw [h1, ← hA_shift, stepN_shift, D.stepN_A, Nat.zero_add]
  have hshift_p : IsLeftmostDiff (D.A (t0 + p)) (stepN p (stepN t0 S)) (xt0 + dx) := by
    rw [hS_tp, hA_tp]
    exact isLeftmostDiff_shift hxt0
  have heq := IsLeftmostDiff.unique hshift_p hdom_p
  omega

/-- Main Oblique Speed Dichotomy Theorem for any DominoAgar:
    Every horizontally bounded (in particular, every finite) agar crawler translating
    by (dx, dy) in p > 0 generations must satisfy dx = 0 ∨ dx = p ∨ dx = -p. -/
theorem oblique_speed_dichotomy (D : DominoAgar) {S : Config} {dx dy : Int} {p : Nat}
    (hp : 0 < p)
    (hpert : HorizBoundedPert (D.A 0) S)
    (hA_shift : shift dx dy (D.A 0) = D.A p)
    (hS_shift : stepN p S = shift dx dy S) :
    dx = 0 ∨ dx = (p : Int) ∨ dx = -(p : Int) := by
  by_cases h0 : dx = 0
  · exact Or.inl h0
  · rcases Int.lt_or_gt_of_ne h0 with hlt | hgt
    · exact Or.inr (Or.inr (D.neg_dx_eq_neg_p hp hpert hA_shift hS_shift hlt))
    · have hpert' : HorizBoundedPert (D.A 0) (flipX S) := by
        rcases hpert with ⟨⟨x, y, hne⟩, ⟨M, hM⟩⟩
        refine ⟨⟨-x, y, ?_⟩, ⟨M, ?_⟩⟩
        · have hA0 : D.A 0 (-x) y = D.A 0 x y := congrFun (congrFun (D.flipX_A 0) x) y
          unfold flipX
          rw [Int.neg_neg, hA0]
          exact hne
        · intro x' y' hx'
          have hA0 : D.A 0 x' y' = D.A 0 (-x') y' := (congrFun (congrFun (D.flipX_A 0) x') y').symm
          unfold flipX
          rw [hA0]
          exact hM (-x') y' (by omega)
      have hA_shift' : shift (-dx) dy (D.A 0) = D.A p := by
        rw [← D.flipX_A 0, ← flipX_shift, hA_shift, D.flipX_A p]
      have hS_shift' : stepN p (flipX S) = shift (-dx) dy (flipX S) := by
        rw [stepN_flipX, hS_shift, flipX_shift]
      have hneg := D.neg_dx_eq_neg_p hp hpert' hA_shift' hS_shift' (by omega)
      exact Or.inr (Or.inl (by omega))

/-- Corollary: No sub-lightspeed oblique/horizontal crawler (0 < |dx| < p) exists. -/
theorem no_sublightspeed_horizontal_shift (D : DominoAgar) {S : Config} {dx dy : Int} {p : Nat}
    (hp : 0 < p)
    (hpert : FinitePert (D.A 0) S)
    (hA_shift : shift dx dy (D.A 0) = D.A p)
    (hS_shift : stepN p S = shift dx dy S)
    (hsub : -(p : Int) < dx ∧ dx < (p : Int)) :
    dx = 0 := by
  have hd := D.oblique_speed_dichotomy hp hpert.toHorizBounded hA_shift hS_shift
  omega

end DominoAgar
end AgarCrawlers
