/-
  Pure mathematical theory for the B3/S23 1×n Rectangle Die-Out Theorem.
  Zero native_decide, zero sorry, standard Lean axioms only.
-/

namespace LineDieout

abbrev Config := Int → Int → Bool

def b2n (b : Bool) : Nat := if b then 1 else 0

def nCount (c : Config) (x y : Int) : Nat :=
  b2n (c (x - 1) (y - 1)) + b2n (c x (y - 1)) + b2n (c (x + 1) (y - 1)) +
  b2n (c (x - 1) y)                           + b2n (c (x + 1) y) +
  b2n (c (x - 1) (y + 1)) + b2n (c x (y + 1)) + b2n (c (x + 1) (y + 1))

def ruleB3S23 (alive : Bool) (n : Nat) : Bool :=
  if alive then n == 2 || n == 3 else n == 3

def step (c : Config) (x y : Int) : Bool :=
  ruleB3S23 (c x y) (nCount c x y)

def steps : Nat → Config → Config
  | 0, c => c
  | k + 1, c => steps k (step c)

def emptyConfig : Config := fun _ _ => false

def diesOut (c : Config) : Prop :=
  ∃ t : Nat, ∀ x y : Int, steps t c x y = false

def survives (c : Config) : Prop :=
  ¬ diesOut c

def lineConfig (n : Nat) : Config :=
  fun x y => decide (y = 0 ∧ 0 ≤ x ∧ x < (n : Int))

def rayConfig : Config :=
  fun x y => decide (y = 0 ∧ 0 ≤ x)

def infLineConfig : Config :=
  fun _ y => decide (y = 0)

/-! ### Basic step lemmas -/

theorem steps_zero (c : Config) : steps 0 c = c := rfl

theorem steps_succ (k : Nat) (c : Config) : steps (k + 1) c = steps k (step c) := rfl

theorem steps_succ' (k : Nat) (c : Config) : steps (k + 1) c = step (steps k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [steps_succ, ih (step c), ← steps_succ]

theorem steps_add (a b : Nat) (c : Config) : steps (a + b) c = steps b (steps a c) := by
  induction a generalizing c with
  | zero => simp [steps]
  | succ a ih =>
    rw [Nat.succ_add, steps_succ, steps_succ, ih (step c)]

theorem step_empty : step emptyConfig = emptyConfig := by
  funext x y
  simp [step, emptyConfig, nCount, b2n, ruleB3S23]

theorem steps_empty (t : Nat) : steps t emptyConfig = emptyConfig := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps_succ, step_empty, ih]

theorem diesOut_mono {c : Config} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (h : ∀ x y, steps t₁ c x y = false) : ∀ x y, steps t₂ c x y = false := by
  have heq : steps t₁ c = emptyConfig := by funext x y; exact h x y
  have : t₂ = t₁ + (t₂ - t₁) := (Nat.add_sub_of_le hle).symm
  rw [this, steps_add, heq, steps_empty]
  intro x y; rfl

theorem survives_of_forall_exists {c : Config}
    (h : ∀ t : Nat, ∃ k : Nat, t ≤ k ∧ ∃ x y, steps k c x y = true) : survives c := by
  intro ⟨t, ht⟩
  obtain ⟨k, hle, x, y, hxy⟩ := h t
  have := diesOut_mono hle ht x y
  rw [hxy] at this
  exact Bool.noConfusion this

theorem survives_of_steps {c : Config} (t : Nat) (h : survives (steps t c)) : survives c := by
  intro ⟨t', ht'⟩
  apply h
  refine ⟨t', ?_⟩
  intro x y
  rw [← steps_add]
  exact diesOut_mono (Nat.le_add_left t' t) ht' x y

/-! ### Locality, light cones, symmetry, translation -/

theorem step_local {c₁ c₂ : Config} {x y : Int}
    (h : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      c₁ (x + dx) (y + dy) = c₂ (x + dx) (y + dy)) :
    step c₁ x y = step c₂ x y := by
  have h00 := h 0 0 (by omega) (by omega) (by omega) (by omega)
  have hm1m1 := h (-1) (-1) (by omega) (by omega) (by omega) (by omega)
  have h0m1 := h 0 (-1) (by omega) (by omega) (by omega) (by omega)
  have hp1m1 := h 1 (-1) (by omega) (by omega) (by omega) (by omega)
  have hm10 := h (-1) 0 (by omega) (by omega) (by omega) (by omega)
  have hp10 := h 1 0 (by omega) (by omega) (by omega) (by omega)
  have hm1p1 := h (-1) 1 (by omega) (by omega) (by omega) (by omega)
  have h0p1 := h 0 1 (by omega) (by omega) (by omega) (by omega)
  have hp1p1 := h 1 1 (by omega) (by omega) (by omega) (by omega)
  simp only [Int.add_zero, ← Int.sub_eq_add_neg] at h00 hm1m1 h0m1 hp1m1 hm10 hp10 hm1p1 h0p1 hp1p1
  simp only [step, nCount, h00, hm1m1, h0m1, hp1m1, hm10, hp10, hm1p1, h0p1, hp1p1]

theorem steps_agree_left {c₁ c₂ : Config} (X : Int)
    (h : ∀ x y, x ≤ X → c₁ x y = c₂ x y) :
    ∀ (t : Nat) (x y : Int), x ≤ X - (t : Int) → steps t c₁ x y = steps t c₂ x y := by
  intro t
  induction t generalizing c₁ c₂ X with
  | zero =>
    intro x y hx
    exact h x y (by omega)
  | succ t ih =>
    intro x y hx
    rw [steps_succ, steps_succ]
    apply ih (X - 1)
    · intro x' y' hx'
      apply step_local
      intro dx dy _ hdx _ _
      exact h (x' + dx) (y' + dy) (by omega)
    · omega

theorem steps_agree_right {c₁ c₂ : Config} (X : Int)
    (h : ∀ x y, x ≥ X → c₁ x y = c₂ x y) :
    ∀ (t : Nat) (x y : Int), x ≥ X + (t : Int) → steps t c₁ x y = steps t c₂ x y := by
  intro t
  induction t generalizing c₁ c₂ X with
  | zero =>
    intro x y hx
    exact h x y (by omega)
  | succ t ih =>
    intro x y hx
    rw [steps_succ, steps_succ]
    apply ih (X + 1)
    · intro x' y' hx'
      apply step_local
      intro dx dy hdx _ _ _
      exact h (x' + dx) (y' + dy) (by omega)
    · omega

theorem step_false_of_nbhd_false {c : Config} {x y : Int}
    (h : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → c (x + dx) (y + dy) = false) :
    step c x y = false := by
  rw [step_local (c₂ := emptyConfig) (fun dx dy h1 h2 h3 h4 => h dx dy h1 h2 h3 h4)]
  rw [step_empty]; rfl

theorem steps_bound_y {c : Config} (Y : Int)
    (h : ∀ x y, c x y = true → -Y ≤ y ∧ y ≤ Y) :
    ∀ (t : Nat) (x y : Int), steps t c x y = true → -(Y + (t : Int)) ≤ y ∧ y ≤ Y + (t : Int) := by
  intro t
  induction t generalizing c Y with
  | zero =>
    intro x y hxy
    have := h x y hxy
    omega
  | succ t ih =>
    intro x y hxy
    rw [steps_succ] at hxy
    have h1 : ∀ x' y', step c x' y' = true → -(Y + 1) ≤ y' ∧ y' ≤ Y + 1 := by
      intro x' y' h'
      exact Classical.byContradiction fun hnot => by
        have hfalse : step c x' y' = false := by
          apply step_false_of_nbhd_false
          intro dx dy _ _ hdy1 hdy2
          cases hval : c (x' + dx) (y' + dy) with
          | false => rfl
          | true =>
            have hb := h (x' + dx) (y' + dy) hval
            omega
        rw [hfalse] at h'
        exact Bool.noConfusion h'
    have := ih (Y + 1) h1 x y hxy
    omega

theorem step_sym_y {c : Config} (h : ∀ x y, c x (-y) = c x y) :
    ∀ x y, step c x (-y) = step c x y := by
  intro x y
  simp only [step, nCount]
  have h0 : c x (-y) = c x y := h x y
  have hm1 : c (x - 1) (-y) = c (x - 1) y := h (x - 1) y
  have hp1 : c (x + 1) (-y) = c (x + 1) y := h (x + 1) y
  have h_top_m : c (x - 1) (-y - 1) = c (x - 1) (y + 1) := by
    have : -y - 1 = -(y + 1) := by omega
    rw [this]; exact h (x - 1) (y + 1)
  have h_top_0 : c x (-y - 1) = c x (y + 1) := by
    have : -y - 1 = -(y + 1) := by omega
    rw [this]; exact h x (y + 1)
  have h_top_p : c (x + 1) (-y - 1) = c (x + 1) (y + 1) := by
    have : -y - 1 = -(y + 1) := by omega
    rw [this]; exact h (x + 1) (y + 1)
  have h_bot_m : c (x - 1) (-y + 1) = c (x - 1) (y - 1) := by
    have : -y + 1 = -(y - 1) := by omega
    rw [this]; exact h (x - 1) (y - 1)
  have h_bot_0 : c x (-y + 1) = c x (y - 1) := by
    have : -y + 1 = -(y - 1) := by omega
    rw [this]; exact h x (y - 1)
  have h_bot_p : c (x + 1) (-y + 1) = c (x + 1) (y - 1) := by
    have : -y + 1 = -(y - 1) := by omega
    rw [this]; exact h (x + 1) (y - 1)
  rw [h0, hm1, hp1, h_top_m, h_top_0, h_top_p, h_bot_m, h_bot_0, h_bot_p]
  congr 1
  omega

theorem steps_sym_y {c : Config} (h : ∀ x y, c x (-y) = c x y) :
    ∀ t x y, steps t c x (-y) = steps t c x y := by
  intro t
  induction t generalizing c with
  | zero => exact h
  | succ t ih =>
    rw [steps_succ]
    exact ih (step_sym_y h)

theorem step_shift (c : Config) (dx dy x y : Int) :
    step (fun x' y' => c (x' - dx) (y' - dy)) x y = step c (x - dx) (y - dy) := by
  simp only [step, nCount]
  have e1 : x - 1 - dx = x - dx - 1 := by omega
  have e2 : x + 1 - dx = x - dx + 1 := by omega
  have e3 : y - 1 - dy = y - dy - 1 := by omega
  have e4 : y + 1 - dy = y - dy + 1 := by omega
  simp only [e1, e2, e3, e4]

theorem steps_shift (t : Nat) (c : Config) (dx dy x y : Int) :
    steps t (fun x' y' => c (x' - dx) (y' - dy)) x y = steps t c (x - dx) (y - dy) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [steps_succ, steps_succ]
    have hfun : step (fun x' y' => c (x' - dx) (y' - dy)) = (fun x' y' => step c (x' - dx) (y' - dy)) := by
      funext x' y'; exact step_shift c dx dy x' y'
    rw [hfun]
    exact ih (step c)

/-! ### 1D Rule 90 reduction of the bi-infinite line L_∞ -/

def rule90Step (r : Int → Bool) (y : Int) : Bool :=
  if r y then (!r (y - 1) && !r (y + 1)) else (r (y - 1) != r (y + 1))

def infLine1D : Nat → Int → Bool
  | 0 => fun y => decide (y = 0)
  | k + 1 => rule90Step (infLine1D k)

theorem step_const_x (r : Int → Bool) (x y : Int) :
    step (fun _ y' => r y') x y = rule90Step r y := by
  have hbool : ∀ a b c : Bool,
      ruleB3S23 b (b2n a + b2n a + b2n a + b2n b + b2n b + b2n c + b2n c + b2n c) =
      (if b then (!a && !c) else (a != c)) := by decide
  exact hbool (r (y - 1)) (r y) (r (y + 1))

theorem steps_infLine (t : Nat) (x y : Int) :
    steps t infLineConfig x y = infLine1D t y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    rw [steps_succ', infLine1D]
    have hfun : steps t infLineConfig = (fun _ y' => infLine1D t y') := by
      funext x' y'; exact ih x' y'
    rw [hfun]
    exact step_const_x (infLine1D t) x y

/-! ### Universal 2-Tick Diagonal Speed Limit in B3/S23 -/

/-- In 1 tick, a half-plane y - x ≤ M can advance by at most 1 diagonal. -/
theorem diag_speed_limit_1 {c : Config} {M : Int}
    (h : ∀ x y, y - x > M → c x y = false) :
    ∀ x y, y - x > M + 1 → step c x y = false := by
  intro x y hd
  have hc : c x y = false := h x y (by omega)
  have h1 : c (x - 1) (y - 1) = false := h (x - 1) (y - 1) (by omega)
  have h2 : c (x - 1) y = false := h (x - 1) y (by omega)
  have h3 : c (x - 1) (y + 1) = false := h (x - 1) (y + 1) (by omega)
  have h4 : c x (y + 1) = false := h x (y + 1) (by omega)
  have h5 : c (x + 1) (y + 1) = false := h (x + 1) (y + 1) (by omega)
  have h6 : c x (y - 1) = false := h x (y - 1) (by omega)
  have h7 : c (x + 1) y = false := h (x + 1) y (by omega)
  simp only [step, nCount, ruleB3S23, b2n, hc, h1, h2, h3, h4, h5, h6, h7]
  cases c (x + 1) (y - 1) <;> rfl

/-- Auxiliary: if c is false above y - x = M, and (x, y) on y - x = M + 1 is born at step 1,
    then its 3 neighbors in y - x ≤ M are ALL alive at step 0. -/
theorem diag_birth_forces {c : Config} {M x y : Int}
    (h : ∀ x' y', y' - x' > M → c x' y' = false)
    (hd : y - x = M + 1)
    (hborn : step c x y = true) :
    c (x + 1) y = true ∧ c x (y - 1) = true ∧ c (x + 1) (y - 1) = true := by
  have hc : c x y = false := h x y (by omega)
  have h1 : c (x - 1) (y - 1) = false := h (x - 1) (y - 1) (by omega)
  have h2 : c (x - 1) y = false := h (x - 1) y (by omega)
  have h3 : c (x - 1) (y + 1) = false := h (x - 1) (y + 1) (by omega)
  have h4 : c x (y + 1) = false := h x (y + 1) (by omega)
  have h5 : c (x + 1) (y + 1) = false := h (x + 1) (y + 1) (by omega)
  simp only [step, nCount, ruleB3S23, b2n, hc, h1, h2, h3, h4, h5] at hborn
  cases ha : c (x + 1) y <;> cases hb : c x (y - 1) <;> cases hc' : c (x + 1) (y - 1) <;>
    simp_all

/-- Universal 2-tick Diagonal Speed Limit in B3/S23:
    If y - x > M is dead at t = 0, then y - x > M + 1 is STILL dead at t = 2! -/
theorem diag_speed_limit_2 {c : Config} {M : Int}
    (h : ∀ x y, y - x > M → c x y = false) :
    ∀ x y, y - x > M + 1 → step (step c) x y = false := by
  intro x y hd
  have h1 := diag_speed_limit_1 h
  by_cases hd2 : y - x > M + 1 + 1
  · exact diag_speed_limit_1 h1 x y hd2
  · have hdeq : y - x = M + 1 + 1 := by omega
    cases hval : step (step c) x y with
    | false => rfl
    | true =>
      have ⟨hA, hB, hC⟩ := diag_birth_forces h1 hdeq hval
      have ⟨hP1, _, hP3⟩ := diag_birth_forces h (x := x + 1) (y := y) (by omega) hA
      have ⟨_, hQ2, hQ3⟩ := diag_birth_forces h (x := x) (y := y - 1) (by omega) hB
      have hC_step : step c (x + 1) (y - 1) = false := by
        simp only [step, nCount, ruleB3S23]
        have e1 : x + 1 - 1 = x := by omega
        have e2 : x + 1 + 1 = x + 2 := by omega
        have e3 : y - 1 - 1 = y - 2 := by omega
        have e4 : y - 1 + 1 = y := by omega
        rw [e1, e2, e3, e4]
        have hP1' : c (x + 2) y = true := by
          have : x + 1 + 1 = x + 2 := by omega
          rwa [this] at hP1
        have hP3' : c (x + 2) (y - 1) = true := by
          have : x + 1 + 1 = x + 2 := by omega
          rwa [this] at hP3
        have hQ2' : c x (y - 2) = true := by
          have : y - 1 - 1 = y - 2 := by omega
          rwa [this] at hQ2
        have hQ3' : c (x + 1) (y - 2) = true := by
          have : y - 1 - 1 = y - 2 := by omega
          rwa [this] at hQ3
        rw [hP1', hP3', hQ2', hQ3']
        simp only [b2n]
        split <;> simp <;> omega
      rw [hC_step] at hC
      exact Bool.noConfusion hC

/-! ### General 4-Tick Diagonal Fleet Escape Theorem -/

theorem step_decouple {B F : Config} {b : Int}
    (hB : ∀ x y, y - x > b → B x y = false)
    (hF : ∀ x y, y - x < b + 5 → F x y = false) :
    ∀ x y, step (fun x' y' => B x' y' || F x' y') x y = (step B x y || step F x y) := by
  intro x y
  by_cases hd : y - x ≤ b + 2
  · have h1 : step (fun x' y' => B x' y' || F x' y') x y = step B x y := by
      apply step_local
      intro dx dy hdx1 hdx2 hdy1 hdy2
      have hF0 : F (x + dx) (y + dy) = false := hF (x + dx) (y + dy) (by omega)
      simp [hF0]
    have hFstep : step F x y = false := by
      apply step_false_of_nbhd_false
      intro dx dy hdx1 hdx2 hdy1 hdy2
      exact hF (x + dx) (y + dy) (by omega)
    rw [h1, hFstep, Bool.or_false]
  · have h1 : step (fun x' y' => B x' y' || F x' y') x y = step F x y := by
      apply step_local
      intro dx dy hdx1 hdx2 hdy1 hdy2
      have hB0 : B (x + dx) (y + dy) = false := hB (x + dx) (y + dy) (by omega)
      simp [hB0]
    have hBstep : step B x y = false := by
      apply step_false_of_nbhd_false
      intro dx dy hdx1 hdx2 hdy1 hdy2
      exact hB (x + dx) (y + dy) (by omega)
    rw [h1, hBstep, Bool.false_or]

structure HasEscapingFleet (c : Config) (M dx dy : Int) : Prop where
  hspeed : dy - dx = 2
  hgap : ∀ x y, M < y - x → y - x < M + 5 → c x y = false
  hnonempty : ∃ x₀ y₀, y₀ - x₀ ≥ M + 5 ∧ c x₀ y₀ = true
  hf1 : ∀ x y, step (fun x' y' => decide (y' - x' ≥ M + 5) && c x' y') x y = true → y - x ≥ M + 6
  hf2 : ∀ x y, steps 2 (fun x' y' => decide (y' - x' ≥ M + 5) && c x' y') x y = true → y - x ≥ M + 6
  hf3 : ∀ x y, steps 3 (fun x' y' => decide (y' - x' ≥ M + 5) && c x' y') x y = true → y - x ≥ M + 7
  hf4 : ∀ x y, steps 4 (fun x' y' => decide (y' - x' ≥ M + 5) && c x' y') x y =
               (decide ((y - dy) - (x - dx) ≥ M + 5) && c (x - dx) (y - dy))

theorem hasEscapingFleet_step4 {c : Config} {M dx dy : Int}
    (h : HasEscapingFleet c M dx dy) :
    HasEscapingFleet (steps 4 c) (M + 2) dx dy := by
  let B : Config := fun x y => decide (y - x ≤ M) && c x y
  let F : Config := fun x y => decide (y - x ≥ M + 5) && c x y
  have hsplit : c = (fun x y => B x y || F x y) := by
    funext x y
    by_cases h1 : y - x ≤ M
    · have h2 : ¬ (y - x ≥ M + 5) := by omega
      simp [B, F, h1, h2]
    · by_cases h2 : y - x ≥ M + 5
      · simp [B, F, h1, h2]
      · have hc : c x y = false := h.hgap x y (by omega) (by omega)
        simp [B, F, hc]
  have hB0 : ∀ x y, y - x > M → B x y = false := by
    intro x y hd; simp [B]; omega
  have hF0 : ∀ x y, y - x < M + 5 → F x y = false := by
    intro x y hd; simp [F]; omega
  -- Step 1
  have hs1 : step c = (fun x y => step B x y || step F x y) := by
    funext x y; rw [hsplit]; exact step_decouple hB0 hF0 x y
  have hB1 : ∀ x y, y - x > M + 1 → step B x y = false := diag_speed_limit_1 hB0
  have hF1 : ∀ x y, y - x < (M + 1) + 5 → step F x y = false := by
    intro x y hd
    cases hv : step F x y with
    | false => rfl
    | true => have := h.hf1 x y hv; omega
  -- Step 2
  have hs2 : steps 2 c = (fun x y => steps 2 B x y || steps 2 F x y) := by
    funext x y
    change step (step c) x y = (step (step B) x y || step (step F) x y)
    rw [hs1]; exact step_decouple hB1 hF1 x y
  have hB2 : ∀ x y, y - x > M + 1 → steps 2 B x y = false := diag_speed_limit_2 hB0
  have hF2 : ∀ x y, y - x < (M + 1) + 5 → steps 2 F x y = false := by
    intro x y hd
    cases hv : steps 2 F x y with
    | false => rfl
    | true => have := h.hf2 x y hv; omega
  -- Step 3
  have hs3 : steps 3 c = (fun x y => steps 3 B x y || steps 3 F x y) := by
    funext x y
    rw [steps_succ' 2 c, steps_succ' 2 B, steps_succ' 2 F, hs2]
    exact step_decouple hB2 hF2 x y
  have hB3 : ∀ x y, y - x > M + 2 → steps 3 B x y = false := by
    intro x y hd; rw [steps_succ' 2 B]; exact diag_speed_limit_1 hB2 x y (by omega)
  have hF3 : ∀ x y, y - x < (M + 2) + 5 → steps 3 F x y = false := by
    intro x y hd
    cases hv : steps 3 F x y with
    | false => rfl
    | true => have := h.hf3 x y hv; omega
  -- Step 4
  have hs4 : steps 4 c = (fun x y => steps 4 B x y || steps 4 F x y) := by
    funext x y
    rw [steps_succ' 3 c, steps_succ' 3 B, steps_succ' 3 F, hs3]
    exact step_decouple hB3 hF3 x y
  have hB4 : ∀ x y, y - x > M + 2 → steps 4 B x y = false := by
    intro x y hd
    rw [show (4 : Nat) = 2 + 2 by rfl, steps_add]
    exact diag_speed_limit_2 hB2 x y (by omega)
  have hF4_eq : steps 4 F = (fun x y => F (x - dx) (y - dy)) := by
    funext x y; exact h.hf4 x y
  have hF4_supp : ∀ x y, y - x < M + 7 → steps 4 F x y = false := by
    intro x y hd
    rw [hF4_eq]
    have hsp := h.hspeed
    exact hF0 (x - dx) (y - dy) (by omega)
  have hF4_extract : (fun x' y' => decide (y' - x' ≥ M + 2 + 5) && steps 4 c x' y') =
                     (fun x' y' => F (x' - dx) (y' - dy)) := by
    funext x' y'
    rw [hs4]
    by_cases hd : y' - x' ≥ M + 2 + 5
    · have hb : steps 4 B x' y' = false := hB4 x' y' (by omega)
      simp [hd, hb, hF4_eq]
    · have hf : F (x' - dx) (y' - dy) = false := by
        have hsp := h.hspeed; exact hF0 (x' - dx) (y' - dy) (by omega)
      simp [hd, hf]
  refine ⟨h.hspeed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h1 h2
    rw [hs4]
    dsimp only
    rw [hB4 x y (by omega), hF4_supp x y (by omega)]; rfl
  · obtain ⟨x₀, y₀, hd₀, hc₀⟩ := h.hnonempty
    refine ⟨x₀ + dx, y₀ + dy, ?_, ?_⟩
    · have hsp := h.hspeed; omega
    · rw [hs4]
      dsimp only
      rw [hF4_eq]
      dsimp only
      have hFtrue : F (x₀ + dx - dx) (y₀ + dy - dy) = true := by
        have ex : x₀ + dx - dx = x₀ := by omega
        have ey : y₀ + dy - dy = y₀ := by omega
        rw [ex, ey]
        simp [F, hd₀, hc₀]
      rw [hFtrue, Bool.or_true]
  · intro x y h1
    rw [hF4_extract, step_shift] at h1
    have := h.hf1 (x - dx) (y - dy) h1
    have hsp := h.hspeed; omega
  · intro x y h2
    rw [hF4_extract, steps_shift] at h2
    have := h.hf2 (x - dx) (y - dy) h2
    have hsp := h.hspeed; omega
  · intro x y h3
    rw [hF4_extract, steps_shift] at h3
    have := h.hf3 (x - dx) (y - dy) h3
    have hsp := h.hspeed; omega
  · intro x y
    rw [hF4_extract, steps_shift, hF4_eq]
    have hsp := h.hspeed
    rw [hs4]
    dsimp only
    by_cases hd : (y - dy) - (x - dx) ≥ M + 2 + 5
    · have hb : steps 4 B (x - dx) (y - dy) = false := hB4 (x - dx) (y - dy) (by omega)
      simp [hd, hb, hF4_eq]
    · have hf : F (x - dx - dx) (y - dy - dy) = false := hF0 _ _ (by omega)
      simp [hd, hf]

theorem fleet_escapes {c : Config} {M dx dy : Int}
    (h : HasEscapingFleet c M dx dy) : survives c := by
  have hiter : ∀ k : Nat, HasEscapingFleet (steps (4 * k) c) (M + 2 * (k : Int)) dx dy := by
    intro k
    induction k with
    | zero =>
      have hz : M + 2 * ((0 : Nat) : Int) = M := by omega
      rw [hz]
      exact h
    | succ k ih =>
      have heq : 4 * (k + 1) = 4 * k + 4 := by omega
      rw [heq, steps_add]
      have h' := hasEscapingFleet_step4 ih
      have hm : M + 2 * ((k + 1 : Nat) : Int) = M + 2 * (k : Int) + 2 := by omega
      rwa [hm]
  apply survives_of_forall_exists
  intro t
  refine ⟨4 * t, by omega, ?_⟩
  obtain ⟨x₀, y₀, _, hlive⟩ := (hiter t).hnonempty
  exact ⟨x₀, y₀, hlive⟩

/-! ### Periodic Survival Theorem -/

theorem periodic_survives {c : Config} {p : Nat} (hp : p > 0)
    (hnonempty : ∃ x y, c x y = true)
    (hper : steps p c = c) : survives c := by
  have hiter : ∀ k : Nat, steps (p * k) c = c := by
    intro k
    induction k with
    | zero => simp [steps]
    | succ k ih =>
      rw [Nat.mul_succ, steps_add, ih, hper]
  apply survives_of_forall_exists
  intro t
  refine ⟨p * t, Nat.le_mul_of_pos_left t hp, ?_⟩
  rw [hiter t]
  exact hnonempty

/-! ### Large-n Reduction Theorem (general T, M, N₀) -/

theorem large_n_survives_gen (T : Nat) (M : Int) (N₀ : Nat)
    (hbound : 2 * (T : Int) - (N₀ : Int) ≤ M)
    (hray : HasEscapingFleet (steps T rayConfig) M (-1) 1)
    (hray_x : ∀ x y, y - x > M → steps T rayConfig x y = true → x ≤ (N₀ : Int) - 1 - (T : Int)) :
    ∀ n : Nat, n ≥ N₀ → survives (lineConfig n) := by
  intro n hn
  apply survives_of_steps T
  have hagree0 : ∀ x y, x ≤ (n : Int) - 1 → lineConfig n x y = rayConfig x y := by
    intro x y hx
    simp only [lineConfig, rayConfig]
    by_cases hy : y = 0
    · by_cases hx0 : 0 ≤ x
      · have hxn : x < (n : Int) := by omega
        simp [hy, hx0, hxn]
      · simp [hy, hx0]
    · simp [hy]
  have hagree : ∀ x y, x ≤ (n : Int) - 1 - (T : Int) →
      steps T (lineConfig n) x y = steps T rayConfig x y :=
    steps_agree_left ((n : Int) - 1) hagree0 T
  have hby : ∀ x y, steps T (lineConfig n) x y = true → -(T : Int) ≤ y ∧ y ≤ (T : Int) := by
    have h0 : ∀ x y, lineConfig n x y = true → -0 ≤ y ∧ y ≤ 0 := by
      intro x y hxy
      simp [lineConfig] at hxy
      omega
    have hbt := steps_bound_y 0 h0 T
    intro x y hxy
    have := hbt x y hxy
    omega
  have heq_above : ∀ x y, y - x > M →
      steps T (lineConfig n) x y = steps T rayConfig x y := by
    intro x y hd
    by_cases hx : x ≤ (n : Int) - 1 - (T : Int)
    · exact hagree x y hx
    · have hline_false : steps T (lineConfig n) x y = false := by
        cases hv : steps T (lineConfig n) x y with
        | false => rfl
        | true =>
          have ⟨_, hy⟩ := hby x y hv
          omega
      have hray_false : steps T rayConfig x y = false := by
        cases hv : steps T rayConfig x y with
        | false => rfl
        | true =>
          have hxr := hray_x x y hd hv
          omega
      rw [hline_false, hray_false]
  have hF_eq : (fun x' y' => decide (y' - x' ≥ M + 5) && steps T (lineConfig n) x' y') =
               (fun x' y' => decide (y' - x' ≥ M + 5) && steps T rayConfig x' y') := by
    funext x' y'
    by_cases hd : y' - x' ≥ M + 5
    · have hdec : decide (y' - x' ≥ M + 5) = true := decide_eq_true hd
      rw [hdec, heq_above x' y' (by omega)]
    · have hdec : decide (y' - x' ≥ M + 5) = false := decide_eq_false hd
      rw [hdec]; rfl
  apply fleet_escapes (M := M) (dx := -1) (dy := 1)
  refine ⟨hray.hspeed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h1 h2; rw [heq_above x y h1]; exact hray.hgap x y h1 h2
  · obtain ⟨x₀, y₀, hd₀, hc₀⟩ := hray.hnonempty
    exact ⟨x₀, y₀, hd₀, by rw [heq_above x₀ y₀ (by omega)]; exact hc₀⟩
  · rw [hF_eq]; exact hray.hf1
  · rw [hF_eq]; exact hray.hf2
  · rw [hF_eq]; exact hray.hf3
  · intro x y
    rw [hF_eq, hray.hf4 x y]
    by_cases hd : (y - 1) - (x - -1) ≥ M + 5
    · have hdec : decide ((y - 1) - (x - -1) ≥ M + 5) = true := decide_eq_true hd
      rw [hdec, heq_above (x - -1) (y - 1) (by omega)]
    · have hdec : decide ((y - 1) - (x - -1) ≥ M + 5) = false := decide_eq_false hd
      rw [hdec]; rfl

theorem large_n_survives
    (hray : HasEscapingFleet (steps 488 rayConfig) 60 (-1) 1)
    (hray_x : ∀ x y, y - x > 60 → steps 488 rayConfig x y = true → x ≤ 427) :
    ∀ n : Nat, n ≥ 916 → survives (lineConfig n) :=
  large_n_survives_gen 488 60 916 (by omega) hray hray_x

end LineDieout
