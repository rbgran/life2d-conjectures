import GoeConj.Life

/-!
# Finite Rectangular Repetitions and D4 Symmetry of B3/S23

Defines `finiteRect p m n` (the `3m × 3n` rectangular repetition of `3×3` pattern `p`
surrounded by infinite dead cells), `FiniteSupport`, `HasFiniteParent`, and proves
that `HasFiniteParent (finiteRect p m n)` is preserved under transpose and horizontal
reflection (which generate the full D4 symmetry group).
-/

namespace GoeConj

/-- The finite `3m × 3n` rectangular repetition of `3×3` pattern `p`, dead outside `[0, 3n) × [0, 3m)`. -/
def finiteRect (p m n : Nat) : Cfg := fun x y =>
  if 0 ≤ x ∧ x < (3 * n : Int) ∧ 0 ≤ y ∧ y < (3 * m : Int) then tiling p x y else false

/-- A configuration has finite support if all cells outside some bounding box `[-B, B)²` are dead. -/
def FiniteSupport (X : Cfg) : Prop :=
  ∃ B : Int, ∀ x y, (x < -B ∨ B ≤ x ∨ y < -B ∨ B ≤ y) → X x y = false

/-- A target configuration has a finite predecessor if some finite-support `X` evolves to it. -/
def HasFiniteParent (T : Cfg) : Prop :=
  ∃ X : Cfg, FiniteSupport X ∧ ∀ x y, step X x y = T x y

/-- Transpose of a `3×3` pattern: `(i, j) ↦ (j, i)`. -/
def transposePat (p : Nat) : Nat :=
  (List.range 3).foldl (fun acc i =>
    (List.range 3).foldl (fun acc2 j =>
      if tileBit p j i then acc2 ||| (1 <<< (3 * i + j)) else acc2) acc) 0

/-- Horizontal reflection of a `3×3` pattern: `(i, j) ↦ (i, 2 - j)`. -/
def flipXPat (p : Nat) : Nat :=
  (List.range 3).foldl (fun acc i =>
    (List.range 3).foldl (fun acc2 j =>
      if tileBit p i (2 - j) then acc2 ||| (1 <<< (3 * i + j)) else acc2) acc) 0

private theorem tileBit_transposePat_aux :
    ((List.range 512).all fun p =>
      (List.range 3).all fun i =>
        (List.range 3).all fun j =>
          tileBit (transposePat p) i j == tileBit p j i) = true := by native_decide

private theorem tileBit_flipXPat_aux :
    ((List.range 512).all fun p =>
      (List.range 3).all fun i =>
        (List.range 3).all fun j =>
          tileBit (flipXPat p) i j == tileBit p i (2 - j)) = true := by native_decide

private theorem transposePat_lt_aux :
    ((List.range 512).all fun p => decide (transposePat p < 512)) = true := by native_decide

private theorem flipXPat_lt_aux :
    ((List.range 512).all fun p => decide (flipXPat p < 512)) = true := by native_decide

theorem transposePat_lt (p : Nat) (hp : p < 512) : transposePat p < 512 := by
  have h := List.all_eq_true.mp transposePat_lt_aux p (List.mem_range.mpr hp)
  exact of_decide_eq_true h

theorem flipXPat_lt (p : Nat) (hp : p < 512) : flipXPat p < 512 := by
  have h := List.all_eq_true.mp flipXPat_lt_aux p (List.mem_range.mpr hp)
  exact of_decide_eq_true h

theorem tileBit_transposePat (p i j : Nat) (hp : p < 512) (hi : i < 3) (hj : j < 3) :
    tileBit (transposePat p) i j = tileBit p j i := by
  have h1 := List.all_eq_true.mp tileBit_transposePat_aux p (List.mem_range.mpr hp)
  have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
  have h3 := List.all_eq_true.mp h2 j (List.mem_range.mpr hj)
  exact beq_iff_eq.mp h3

theorem tileBit_flipXPat (p i j : Nat) (hp : p < 512) (hi : i < 3) (hj : j < 3) :
    tileBit (flipXPat p) i j = tileBit p i (2 - j) := by
  have h1 := List.all_eq_true.mp tileBit_flipXPat_aux p (List.mem_range.mpr hp)
  have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
  have h3 := List.all_eq_true.mp h2 j (List.mem_range.mpr hj)
  exact beq_iff_eq.mp h3

/-- Transpose of a configuration: `(x, y) ↦ X y x`. -/
def transposeCfg (X : Cfg) : Cfg := fun x y => X y x

theorem step_transposeCfg (X : Cfg) (x y : Int) :
    step (transposeCfg X) x y = step X y x := by
  simp only [step, nbrCount, transposeCfg]
  congr 1
  omega

theorem finiteSupport_transposeCfg {X : Cfg} (h : FiniteSupport X) : FiniteSupport (transposeCfg X) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun x y hxy => hB y x ?_⟩
  rcases hxy with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h2))
  · exact Or.inl h3
  · exact Or.inr (Or.inl h4)

theorem hasFiniteParent_of_transpose (p m n : Nat) (hp : p < 512)
    (h : HasFiniteParent (finiteRect (transposePat p) n m)) :
    HasFiniteParent (finiteRect p m n) := by
  obtain ⟨X, hfin, hstep⟩ := h
  refine ⟨transposeCfg X, finiteSupport_transposeCfg hfin, fun x y => ?_⟩
  rw [step_transposeCfg, hstep y x]
  unfold finiteRect tiling
  by_cases hbox : 0 ≤ x ∧ x < (3 * n : Int) ∧ 0 ≤ y ∧ y < (3 * m : Int)
  · have hbox' : 0 ≤ y ∧ y < (3 * m : Int) ∧ 0 ≤ x ∧ x < (3 * n : Int) := by omega
    rw [ite_eq_left hbox', ite_eq_left hbox]
    exact tileBit_transposePat p (res x 3) (res y 3) hp (res_lt x 3 (by omega)) (res_lt y 3 (by omega))
  · have hbox' : ¬ (0 ≤ y ∧ y < (3 * m : Int) ∧ 0 ≤ x ∧ x < (3 * n : Int)) := by omega
    rw [ite_eq_right hbox', ite_eq_right hbox]

/-- Horizontal reflection of a configuration across `x ↦ W - 1 - x`. -/
def flipXCfg (W : Int) (X : Cfg) : Cfg := fun x y => X (W - 1 - x) y

theorem step_flipXCfg (W : Int) (X : Cfg) (x y : Int) :
    step (flipXCfg W X) x y = step X (W - 1 - x) y := by
  simp only [step, nbrCount, flipXCfg]
  have e1 : W - 1 - (x - 1) = (W - 1 - x) + 1 := by omega
  have e2 : W - 1 - (x + 1) = (W - 1 - x) - 1 := by omega
  rw [e1, e2]
  congr 1
  omega

theorem finiteSupport_flipXCfg (W : Int) {X : Cfg} (h : FiniteSupport X) : FiniteSupport (flipXCfg W X) := by
  obtain ⟨B, hB⟩ := h
  let B' := max B (max (W - 1 + B + 1) (1 - W + B + 1))
  refine ⟨B', fun x y hxy => hB (W - 1 - x) y ?_⟩
  omega

theorem res_flip3 (n : Nat) (x : Int) : res ((3 * n : Int) - 1 - x) 3 = 2 - res x 3 := by
  have h1 : ((res x 3 : Nat) : Int) = x % 3 := res_cast x 3 (by omega)
  have hlt : res x 3 < 3 := res_lt x 3 (by omega)
  have key : ((3 * n : Int) - 1 - x) % 3 = (((2 - res x 3 : Nat) : Int)) := by
    have hmod : ((3 * n : Int) - 1 - x) % 3 = (2 - x % 3) % 3 := by
      have e : (3 * n : Int) - 1 - x = (2 - x) + 3 * ((n : Int) - 1) := by omega
      rw [e, Int.add_mul_emod_self_left, Int.sub_emod]
      conv => rhs; rw [Int.sub_emod, Int.emod_emod]
    rw [hmod, ← h1]
    have h2 : (2 : Int) - (res x 3 : Int) = ((2 - res x 3 : Nat) : Int) := by omega
    rw [h2]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold res
  change (((3 * n : Int) - 1 - x) % 3).toNat = 2 - res x 3
  rw [key, Int.toNat_natCast]

theorem hasFiniteParent_of_flipX (p m n : Nat) (hp : p < 512)
    (h : HasFiniteParent (finiteRect (flipXPat p) m n)) :
    HasFiniteParent (finiteRect p m n) := by
  obtain ⟨X, hfin, hstep⟩ := h
  refine ⟨flipXCfg (3 * n : Int) X, finiteSupport_flipXCfg (3 * n : Int) hfin, fun x y => ?_⟩
  rw [step_flipXCfg, hstep ((3 * n : Int) - 1 - x) y]
  unfold finiteRect tiling
  by_cases hbox : 0 ≤ x ∧ x < (3 * n : Int) ∧ 0 ≤ y ∧ y < (3 * m : Int)
  · have hbox' : 0 ≤ (3 * n : Int) - 1 - x ∧ (3 * n : Int) - 1 - x < (3 * n : Int) ∧ 0 ≤ y ∧ y < (3 * m : Int) := by omega
    rw [ite_eq_left hbox', ite_eq_left hbox, res_flip3 n x]
    have hlt := res_lt x 3 (by omega)
    rw [tileBit_flipXPat p (res y 3) (2 - res x 3) hp (res_lt y 3 (by omega)) (by omega)]
    have h22 : 2 - (2 - res x 3) = res x 3 := by omega
    rw [h22]
  · have hbox' : ¬ (0 ≤ (3 * n : Int) - 1 - x ∧ (3 * n : Int) - 1 - x < (3 * n : Int) ∧ 0 ≤ y ∧ y < (3 * m : Int)) := by omega
    rw [ite_eq_right hbox', ite_eq_right hbox]

/-- Apply a sequence of D4 generators (`true = transpose`, `false = flipX`) to a pattern. -/
def applyD4 (ops : List Bool) (p : Nat) : Nat :=
  ops.foldl (fun cur op => if op then transposePat cur else flipXPat cur) p

theorem hasFiniteParent_of_applyD4 (ops : List Bool) (p : Nat) (hp : p < 512)
    (h : ∀ m n, 1 ≤ m → 1 ≤ n → HasFiniteParent (finiteRect (applyD4 ops p) m n)) :
    ∀ m n, 1 ≤ m → 1 ≤ n → HasFiniteParent (finiteRect p m n) := by
  induction ops generalizing p with
  | nil => exact h
  | cons op rest ih =>
    intro m n hm hn
    cases op with
    | true =>
      have hrec := ih (transposePat p) (transposePat_lt p hp) h
      exact hasFiniteParent_of_transpose p m n hp (hrec n m hn hm)
    | false =>
      have hrec := ih (flipXPat p) (flipXPat_lt p hp) h
      exact hasFiniteParent_of_flipX p m n hp (hrec m n hm hn)

end GoeConj
