/-
  Horizontal Venetian Blinds (venetianH: density 1/2, period 2 phoenix agar).
  Proves the 1-step Left-Boundary Domino Property (purely local, radius ≤ 3)
  and the Oblique Speed Dichotomy Theorem.
-/
import AgarCrawlers.Domino

namespace AgarCrawlers

/-- Horizontal Venetian blinds at generation t: alive iff (y + 2*t) % 4 < 2. -/
def venetianH (t : Nat) (_x y : Int) : Bool :=
  decide ((y + 2 * (t : Int)) % 4 < 2)

theorem step_venetianH (t : Nat) : step (venetianH t) = venetianH (t + 1) := by
  funext x y
  unfold step nbrCount venetianH
  have h0 : 0 ≤ (y + 2 * (t : Int)) % 4 := Int.emod_nonneg _ (by omega)
  have h4 : (y + 2 * (t : Int)) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  generalize hr : (y + 2 * (t : Int)) % 4 = r at h0 h4 ⊢
  have hm : (y - 1 + 2 * (t : Int)) % 4 = (r + 3) % 4 := by omega
  have hp : (y + 1 + 2 * (t : Int)) % 4 = (r + 1) % 4 := by omega
  have hn : (y + 2 * ((t + 1 : Nat) : Int)) % 4 = (r + 2) % 4 := by omega
  rw [hm, hp, hn]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with h | h | h | h <;> simp [h, b2n]

theorem flipX_venetianH (t : Nat) : flipX (venetianH t) = venetianH t := by
  funext x y; rfl

/-- Exact 1D column-transition formula for column x₀ - 1 when S agrees with venetianH t for x < x₀. -/
def venColStep (alive : Bool) (a b c : Bool) : Bool :=
  let s := b2n a + b2n b + b2n c
  if alive then decide (s = 0) else decide (s = 1)

theorem venetianH_step_col {S : Config} {t : Nat} {x₀ y : Int}
    (hleft : ∀ x y', x < x₀ → S x y' = venetianH t x y') :
    step S (x₀ - 1) y = venColStep (venetianH t (x₀ - 1) y) (S x₀ (y - 1)) (S x₀ y) (S x₀ (y + 1)) := by
  have hx1 : x₀ - 1 + 1 = x₀ := by omega
  have h1 : S (x₀ - 1 - 1) (y - 1) = venetianH t (x₀ - 1 - 1) (y - 1) := hleft _ _ (by omega)
  have h2 : S (x₀ - 1) (y - 1) = venetianH t (x₀ - 1) (y - 1) := hleft _ _ (by omega)
  have h3 : S (x₀ - 1 - 1) y = venetianH t (x₀ - 1 - 1) y := hleft _ _ (by omega)
  have h4 : S (x₀ - 1) y = venetianH t (x₀ - 1) y := hleft _ _ (by omega)
  have h5 : S (x₀ - 1 - 1) (y + 1) = venetianH t (x₀ - 1 - 1) (y + 1) := hleft _ _ (by omega)
  have h6 : S (x₀ - 1) (y + 1) = venetianH t (x₀ - 1) (y + 1) := hleft _ _ (by omega)
  unfold step nbrCount venColStep
  rw [h1, h2, h3, h4, h5, h6, hx1]
  unfold venetianH
  have h0 : 0 ≤ (y + 2 * (t : Int)) % 4 := Int.emod_nonneg _ (by omega)
  have h4' : (y + 2 * (t : Int)) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  generalize hr : (y + 2 * (t : Int)) % 4 = r at h0 h4' ⊢
  have hm : (y - 1 + 2 * (t : Int)) % 4 = (r + 3) % 4 := by omega
  have hp : (y + 1 + 2 * (t : Int)) % 4 = (r + 1) % 4 := by omega
  rw [hm, hp]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  cases S x₀ (y - 1) <;> cases S x₀ y <;> cases S x₀ (y + 1) <;>
    rcases hcases with h | h | h | h <;> simp [h, b2n]

@[inline] def vPhase (r : Nat) : Bool := decide (r % 4 < 2)

theorem vPhase_add4 (n : Nat) : vPhase (n + 4) = vPhase n := by
  unfold vPhase
  have : (n + 4) % 4 = n % 4 := by omega
  rw [this]

/-- 9-bit local check (radius 2 in c2): center c1_4 has phase (r + 4) % 4 = r. -/
def checkRad2 (r : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool) : Bool :=
  let c1_1 := venColStep (vPhase (r + 1)) a0 a1 a2
  let c1_2 := venColStep (vPhase (r + 2)) a1 a2 a3
  let c1_3 := venColStep (vPhase (r + 3)) a2 a3 a4
  let c1_4 := venColStep (vPhase (r + 4)) a3 a4 a5
  let c1_5 := venColStep (vPhase (r + 5)) a4 a5 a6
  let c1_6 := venColStep (vPhase (r + 6)) a5 a6 a7
  let c1_7 := venColStep (vPhase (r + 7)) a6 a7 a8
  let ok2 :=
    (venColStep (vPhase (r + 4)) c1_1 c1_2 c1_3 == vPhase (r + 2)) &&
    (venColStep (vPhase (r + 5)) c1_2 c1_3 c1_4 == vPhase (r + 3)) &&
    (venColStep (vPhase (r + 6)) c1_3 c1_4 c1_5 == vPhase (r + 4)) &&
    (venColStep (vPhase (r + 7)) c1_4 c1_5 c1_6 == vPhase (r + 5)) &&
    (venColStep (vPhase (r + 8)) c1_5 c1_6 c1_7 == vPhase (r + 6))
  (!ok2) || (c1_4 == vPhase (r + 6))

/-- 11-bit local check (radius 3 in c2): center c1_5 has phase (r + 5) % 4. -/
def checkRad3 (r : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bool) : Bool :=
  let c1_1 := venColStep (vPhase (r + 1)) a0 a1 a2
  let c1_2 := venColStep (vPhase (r + 2)) a1 a2 a3
  let c1_3 := venColStep (vPhase (r + 3)) a2 a3 a4
  let c1_4 := venColStep (vPhase (r + 4)) a3 a4 a5
  let c1_5 := venColStep (vPhase (r + 5)) a4 a5 a6
  let c1_6 := venColStep (vPhase (r + 6)) a5 a6 a7
  let c1_7 := venColStep (vPhase (r + 7)) a6 a7 a8
  let c1_8 := venColStep (vPhase (r + 8)) a7 a8 a9
  let c1_9 := venColStep (vPhase (r + 9)) a8 a9 a10
  let ok2 :=
    (venColStep (vPhase (r + 4)) c1_1 c1_2 c1_3 == vPhase (r + 2)) &&
    (venColStep (vPhase (r + 5)) c1_2 c1_3 c1_4 == vPhase (r + 3)) &&
    (venColStep (vPhase (r + 6)) c1_3 c1_4 c1_5 == vPhase (r + 4)) &&
    (venColStep (vPhase (r + 7)) c1_4 c1_5 c1_6 == vPhase (r + 5)) &&
    (venColStep (vPhase (r + 8)) c1_5 c1_6 c1_7 == vPhase (r + 6)) &&
    (venColStep (vPhase (r + 9)) c1_6 c1_7 c1_8 == vPhase (r + 7)) &&
    (venColStep (vPhase (r + 10)) c1_7 c1_8 c1_9 == vPhase (r + 8))
  (!ok2) || (c1_5 == vPhase (r + 7))

theorem checkRad2_0 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool, checkRad2 0 a0 a1 a2 a3 a4 a5 a6 a7 a8 = true := by decide
theorem checkRad2_1 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool, checkRad2 1 a0 a1 a2 a3 a4 a5 a6 a7 a8 = true := by decide
theorem checkRad3_1 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bool, checkRad3 1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = true := by decide
theorem checkRad3_2 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bool, checkRad3 2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = true := by decide

theorem venetianH_eq_vPhase {t dt : Nat} {x y y' : Int} {r m : Nat}
    (_hr : (y + 2 * (t : Int)) % 4 = (r : Int))
    (hm : (y' + 2 * ((t + dt : Nat) : Int)) % 4 = ((r + m) % 4 : Nat)) :
    venetianH (t + dt) x y' = vPhase (r + m) := by
  unfold venetianH vPhase
  rw [hm]
  by_cases h : (r + m) % 4 < 2
  · simp [h]; omega
  · simp [h]; omega

private theorem venetianH_rad2_aux {t : Nat} {S : Config} {x₀ y : Int} {r : Nat}
    (hleft : ∀ x y', x < x₀ → S x y' = venetianH t x y')
    (hall2 : ∀ y', step (step S) (x₀ - 2) y' = venetianH (t + 2) (x₀ - 2) y')
    (hy0 : ((y - 4) + 2 * (t : Int)) % 4 = (r : Int))
    (hchk : checkRad2 r
      (S x₀ (y - 4)) (S x₀ (y - 3)) (S x₀ (y - 2)) (S x₀ (y - 1))
      (S x₀ y) (S x₀ (y + 1)) (S x₀ (y + 2)) (S x₀ (y + 3)) (S x₀ (y + 4)) = true) :
    step S (x₀ - 1) y = venetianH (t + 1) (x₀ - 1) y := by
  have hleft1 : ∀ x y', x < x₀ - 1 → step S x y' = venetianH (t + 1) x y' := by
    intro x y' hx; rw [step_agree_left hleft x y' hx, step_venetianH]
  have hcol1 : ∀ y', step S (x₀ - 1) y' =
      venColStep (venetianH t (x₀ - 1) y') (S x₀ (y' - 1)) (S x₀ y') (S x₀ (y' + 1)) :=
    fun _ => venetianH_step_col hleft
  have hcol2 : ∀ y', step (step S) (x₀ - 2) y' =
      venColStep (venetianH (t + 1) (x₀ - 2) y')
        (step S (x₀ - 1) (y' - 1)) (step S (x₀ - 1) y') (step S (x₀ - 1) (y' + 1)) := by
    intro y'; have hx2 : x₀ - 2 = (x₀ - 1) - 1 := by omega
    rw [hx2]; exact venetianH_step_col (x₀ := x₀ - 1) hleft1
  have e2 := hall2 (y - 2)
  have e3 := hall2 (y - 1)
  have e4 := hall2 y
  have e5 := hall2 (y + 1)
  have e6 := hall2 (y + 2)
  rw [hcol2] at e2 e3 e4 e5 e6
  simp only [hcol1] at e2 e3 e4 e5 e6 ⊢
  have f1 : venetianH t (x₀ - 1) (y - 3) = vPhase (r + 1) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f2 : venetianH t (x₀ - 1) (y - 2) = vPhase (r + 2) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f3 : venetianH t (x₀ - 1) (y - 1) = vPhase (r + 3) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f4 : venetianH t (x₀ - 1) y = vPhase (r + 4) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f5 : venetianH t (x₀ - 1) (y + 1) = vPhase (r + 5) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f6 : venetianH t (x₀ - 1) (y + 2) = vPhase (r + 6) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f7 : venetianH t (x₀ - 1) (y + 3) = vPhase (r + 7) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have g2 : venetianH (t + 1) (x₀ - 2) (y - 2) = vPhase (r + 4) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have g3 : venetianH (t + 1) (x₀ - 2) (y - 1) = vPhase (r + 5) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have g4 : venetianH (t + 1) (x₀ - 2) y = vPhase (r + 6) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have g5 : venetianH (t + 1) (x₀ - 2) (y + 1) = vPhase (r + 7) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have g6 : venetianH (t + 1) (x₀ - 2) (y + 2) = vPhase (r + 8) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have q2 : venetianH (t + 2) (x₀ - 2) (y - 2) = vPhase (r + 2) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have q3 : venetianH (t + 2) (x₀ - 2) (y - 1) = vPhase (r + 3) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have q4 : venetianH (t + 2) (x₀ - 2) y = vPhase (r + 4) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have q5 : venetianH (t + 2) (x₀ - 2) (y + 1) = vPhase (r + 5) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have q6 : venetianH (t + 2) (x₀ - 2) (y + 2) = vPhase (r + 6) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have qy : venetianH (t + 1) (x₀ - 1) y = vPhase (r + 6) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have s1 : y - 2 - 1 = y - 3 := by omega
  have s2 : y - 2 + 1 = y - 1 := by omega
  have s3 : y - 3 - 1 = y - 4 := by omega
  have s4 : y - 3 + 1 = y - 2 := by omega
  have s5 : y - 1 - 1 = y - 2 := by omega
  have s6 : y - 1 + 1 = y := by omega
  have s7 : y + 1 - 1 = y := by omega
  have s8 : y + 1 + 1 = y + 2 := by omega
  have s9 : y + 2 - 1 = y + 1 := by omega
  have s10 : y + 2 + 1 = y + 3 := by omega
  have s11 : y + 3 - 1 = y + 2 := by omega
  have s12 : y + 3 + 1 = y + 4 := by omega
  simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12,
    f1, f2, f3, f4, f5, f6, f7, g2, g3, g4, g5, g6, q2, q3, q4, q5, q6, qy] at e2 e3 e4 e5 e6 ⊢
  unfold checkRad2 at hchk
  simp only [e2, e3, e4, e5, e6, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
  exact hchk

private theorem venetianH_rad3_aux {t : Nat} {S : Config} {x₀ y : Int} {r : Nat}
    (hleft : ∀ x y', x < x₀ → S x y' = venetianH t x y')
    (hall2 : ∀ y', step (step S) (x₀ - 2) y' = venetianH (t + 2) (x₀ - 2) y')
    (hy0 : ((y - 5) + 2 * (t : Int)) % 4 = (r : Int))
    (hchk : checkRad3 r
      (S x₀ (y - 5)) (S x₀ (y - 4)) (S x₀ (y - 3)) (S x₀ (y - 2)) (S x₀ (y - 1))
      (S x₀ y) (S x₀ (y + 1)) (S x₀ (y + 2)) (S x₀ (y + 3)) (S x₀ (y + 4)) (S x₀ (y + 5)) = true) :
    step S (x₀ - 1) y = venetianH (t + 1) (x₀ - 1) y := by
  have hleft1 : ∀ x y', x < x₀ - 1 → step S x y' = venetianH (t + 1) x y' := by
    intro x y' hx; rw [step_agree_left hleft x y' hx, step_venetianH]
  have hcol1 : ∀ y', step S (x₀ - 1) y' =
      venColStep (venetianH t (x₀ - 1) y') (S x₀ (y' - 1)) (S x₀ y') (S x₀ (y' + 1)) :=
    fun _ => venetianH_step_col hleft
  have hcol2 : ∀ y', step (step S) (x₀ - 2) y' =
      venColStep (venetianH (t + 1) (x₀ - 2) y')
        (step S (x₀ - 1) (y' - 1)) (step S (x₀ - 1) y') (step S (x₀ - 1) (y' + 1)) := by
    intro y'; have hx2 : x₀ - 2 = (x₀ - 1) - 1 := by omega
    rw [hx2]; exact venetianH_step_col (x₀ := x₀ - 1) hleft1
  have e2 := hall2 (y - 3)
  have e3 := hall2 (y - 2)
  have e4 := hall2 (y - 1)
  have e5 := hall2 y
  have e6 := hall2 (y + 1)
  have e7 := hall2 (y + 2)
  have e8 := hall2 (y + 3)
  rw [hcol2] at e2 e3 e4 e5 e6 e7 e8
  simp only [hcol1] at e2 e3 e4 e5 e6 e7 e8 ⊢
  have f1 : venetianH t (x₀ - 1) (y - 4) = vPhase (r + 1) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f2 : venetianH t (x₀ - 1) (y - 3) = vPhase (r + 2) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f3 : venetianH t (x₀ - 1) (y - 2) = vPhase (r + 3) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f4 : venetianH t (x₀ - 1) (y - 1) = vPhase (r + 4) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f5 : venetianH t (x₀ - 1) y = vPhase (r + 5) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f6 : venetianH t (x₀ - 1) (y + 1) = vPhase (r + 6) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f7 : venetianH t (x₀ - 1) (y + 2) = vPhase (r + 7) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f8 : venetianH t (x₀ - 1) (y + 3) = vPhase (r + 8) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have f9 : venetianH t (x₀ - 1) (y + 4) = vPhase (r + 9) := venetianH_eq_vPhase (dt := 0) hy0 (by omega)
  have g2 : venetianH (t + 1) (x₀ - 2) (y - 3) = vPhase (r + 4) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have g3 : venetianH (t + 1) (x₀ - 2) (y - 2) = vPhase (r + 5) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have g4 : venetianH (t + 1) (x₀ - 2) (y - 1) = vPhase (r + 6) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have g5 : venetianH (t + 1) (x₀ - 2) y = vPhase (r + 7) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have g6 : venetianH (t + 1) (x₀ - 2) (y + 1) = vPhase (r + 8) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have g7 : venetianH (t + 1) (x₀ - 2) (y + 2) = vPhase (r + 9) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have g8 : venetianH (t + 1) (x₀ - 2) (y + 3) = vPhase (r + 10) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have q2 : venetianH (t + 2) (x₀ - 2) (y - 3) = vPhase (r + 2) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have q3 : venetianH (t + 2) (x₀ - 2) (y - 2) = vPhase (r + 3) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have q4 : venetianH (t + 2) (x₀ - 2) (y - 1) = vPhase (r + 4) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have q5 : venetianH (t + 2) (x₀ - 2) y = vPhase (r + 5) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have q6 : venetianH (t + 2) (x₀ - 2) (y + 1) = vPhase (r + 6) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have q7 : venetianH (t + 2) (x₀ - 2) (y + 2) = vPhase (r + 7) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have q8 : venetianH (t + 2) (x₀ - 2) (y + 3) = vPhase (r + 8) := venetianH_eq_vPhase (dt := 2) hy0 (by omega)
  have qy : venetianH (t + 1) (x₀ - 1) y = vPhase (r + 7) := venetianH_eq_vPhase (dt := 1) hy0 (by omega)
  have s0 : y - 4 - 1 = y - 5 := by omega
  have s0b : y - 4 + 1 = y - 3 := by omega
  have s1 : y - 2 - 1 = y - 3 := by omega
  have s2 : y - 2 + 1 = y - 1 := by omega
  have s3 : y - 3 - 1 = y - 4 := by omega
  have s4 : y - 3 + 1 = y - 2 := by omega
  have s5 : y - 1 - 1 = y - 2 := by omega
  have s6 : y - 1 + 1 = y := by omega
  have s7 : y + 1 - 1 = y := by omega
  have s8 : y + 1 + 1 = y + 2 := by omega
  have s9 : y + 2 - 1 = y + 1 := by omega
  have s10 : y + 2 + 1 = y + 3 := by omega
  have s11 : y + 3 - 1 = y + 2 := by omega
  have s12 : y + 3 + 1 = y + 4 := by omega
  have s13 : y + 4 - 1 = y + 3 := by omega
  have s14 : y + 4 + 1 = y + 5 := by omega
  simp only [s0, s0b, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, g2, g3, g4, g5, g6, g7, g8,
    q2, q3, q4, q5, q6, q7, q8, qy] at e2 e3 e4 e5 e6 e7 e8 ⊢
  unfold checkRad3 at hchk
  simp only [e2, e3, e4, e5, e6, e7, e8, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
  exact hchk

/-- The 1-step Left-Boundary Domino Property for horizontal Venetian blinds. -/
theorem venetianH_domino (t : Nat) (S : Config) (x₀ : Int)
    (hleft : ∀ x y, x < x₀ → S x y = venetianH t x y)
    (hstep : ∃ y, step S (x₀ - 1) y ≠ venetianH (t + 1) (x₀ - 1) y) :
    ∃ y', step (step S) (x₀ - 2) y' ≠ venetianH (t + 2) (x₀ - 2) y' := by
  rcases hstep with ⟨y, hy⟩
  apply Classical.byContradiction; intro hno
  have hall2 : ∀ y', step (step S) (x₀ - 2) y' = venetianH (t + 2) (x₀ - 2) y' := by
    intro y'; apply Classical.byContradiction; intro hd; exact hno ⟨y', hd⟩
  have h0 : 0 ≤ (y + 2 * (t : Int)) % 4 := Int.emod_nonneg _ (by omega)
  have h4 : (y + 2 * (t : Int)) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  have hcases : (y + 2 * (t : Int)) % 4 = 0 ∨ (y + 2 * (t : Int)) % 4 = 1 ∨
                (y + 2 * (t : Int)) % 4 = 2 ∨ (y + 2 * (t : Int)) % 4 = 3 := by omega
  rcases hcases with hr | hr | hr | hr
  · exact hy (venetianH_rad2_aux hleft hall2 (r := 0) (by omega) (checkRad2_0 ..))
  · exact hy (venetianH_rad2_aux hleft hall2 (r := 1) (by omega) (checkRad2_1 ..))
  · exact hy (venetianH_rad3_aux hleft hall2 (r := 1) (by omega) (checkRad3_1 ..))
  · exact hy (venetianH_rad3_aux hleft hall2 (r := 2) (by omega) (checkRad3_2 ..))

/-- Horizontal Venetian blinds packaged as a DominoAgar. -/
def venetianDominoAgar : DominoAgar where
  A := venetianH
  step_A := step_venetianH
  flipX_A := flipX_venetianH
  domino := venetianH_domino

/-- Main Theorem for Horizontal Venetian Blinds (density 1/2, period 2):
    Any non-empty finite perturbation S of venetianH 0 that translates by (dx, dy) in p > 0
    generations (with (dy + 2*p) % 4 = 0 so the background agar is restored) must satisfy
    dx = 0 ∨ dx = p ∨ dx = -p. -/
theorem venetianH_oblique_speed_dichotomy {S : Config} {dx dy : Int} {p : Nat}
    (hp : 0 < p)
    (hpert : FinitePert (venetianH 0) S)
    (hphase : (dy + 2 * (p : Int)) % 4 = 0)
    (hS_shift : stepN p S = shift dx dy S) :
    dx = 0 ∨ dx = (p : Int) ∨ dx = -(p : Int) := by
  have hA_shift : shift dx dy (venetianH 0) = venetianH p := by
    funext x y
    unfold shift venetianH
    have : (y - dy + 2 * (0 : Nat)) % 4 = (y + 2 * (p : Int)) % 4 := by omega
    rw [this]
  exact venetianDominoAgar.oblique_speed_dichotomy hp hpert.toHorizBounded hA_shift hS_shift

/-- Corollary: Every < c (and in particular every ≤ c/2) agar crawler in horizontal Venetian blinds
    must travel purely vertically (dx = 0). -/
theorem venetianH_sublightspeed_must_be_vertical {S : Config} {dx dy : Int} {p : Nat}
    (hp : 0 < p)
    (hpert : FinitePert (venetianH 0) S)
    (hphase : (dy + 2 * (p : Int)) % 4 = 0)
    (hS_shift : stepN p S = shift dx dy S)
    (hsub : -(p : Int) < dx ∧ dx < (p : Int)) :
    dx = 0 := by
  have hd := venetianH_oblique_speed_dichotomy hp hpert hphase hS_shift
  omega

end AgarCrawlers
