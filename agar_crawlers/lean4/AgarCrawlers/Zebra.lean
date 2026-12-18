/-
  Horizontal Zebra Stripes (zebra_h: density 1/2, period 1 still-life agar).
  Proves the 1-step Left-Boundary Domino Property and the Oblique Speed Dichotomy Theorem.
-/
import AgarCrawlers.Domino

namespace AgarCrawlers

/-- Horizontal zebra stripes: y even is alive (true), y odd is dead (false). -/
def zebraH (_x y : Int) : Bool :=
  decide (y % 2 = 0)

theorem zebraH_even {x y : Int} (h : y % 2 = 0) : zebraH x y = true := by
  simp [zebraH, h]

theorem zebraH_odd {x y : Int} (h : y % 2 ≠ 0) : zebraH x y = false := by
  simp [zebraH, h]

theorem step_zebraH : step zebraH = zebraH := by
  funext x y
  unfold step nbrCount zebraH
  have hm : (y - 1) % 2 = if y % 2 = 0 then 1 else 0 := by omega
  have hp : (y + 1) % 2 = if y % 2 = 0 then 1 else 0 := by omega
  by_cases hy : y % 2 = 0
  · simp [hy, hm, hp, b2n]
  · simp [hy, hm, hp, b2n]

theorem flipX_zebraH : flipX zebraH = zebraH := by
  funext x y; rfl

/-- If S agrees with zebraH for all x < x₀, then at x₀ - 1, every odd row is dead after 1 step. -/
theorem zebraH_step_odd_false {S : Config} {x₀ y : Int}
    (hleft : ∀ x y', x < x₀ → S x y' = zebraH x y')
    (hodd : y % 2 ≠ 0) :
    step S (x₀ - 1) y = false := by
  have hme : (y - 1) % 2 = 0 := by omega
  have hpe : (y + 1) % 2 = 0 := by omega
  have h1 : S (x₀ - 1 - 1) (y - 1) = true := by rw [hleft _ _ (by omega)]; exact zebraH_even hme
  have h2 : S (x₀ - 1) (y - 1) = true := by rw [hleft _ _ (by omega)]; exact zebraH_even hme
  have h3 : S (x₀ - 1 - 1) (y + 1) = true := by rw [hleft _ _ (by omega)]; exact zebraH_even hpe
  have h4 : S (x₀ - 1) (y + 1) = true := by rw [hleft _ _ (by omega)]; exact zebraH_even hpe
  unfold step nbrCount
  rw [h1, h2, h3, h4]
  simp only [b2n]
  simp
  exact ⟨by omega, fun _ => by omega⟩

/-- The 1-step Left-Boundary Domino Property for horizontal zebra stripes. -/
theorem zebraH_domino (S : Config) (x₀ : Int)
    (hleft : ∀ x y, x < x₀ → S x y = zebraH x y)
    (hstep : ∃ y, step S (x₀ - 1) y ≠ zebraH (x₀ - 1) y) :
    ∃ y', step (step S) (x₀ - 2) y' ≠ zebraH (x₀ - 2) y' := by
  rcases hstep with ⟨y, hy⟩
  have heven : y % 2 = 0 := by
    apply Classical.byContradiction; intro hodd
    have h1 := zebraH_step_odd_false hleft hodd
    have h2 := zebraH_odd (x := x₀ - 1) hodd
    exact hy (h1.trans h2.symm)
  have hs_y : step S (x₀ - 1) y = false := by
    have hz : zebraH (x₀ - 1) y = true := zebraH_even heven
    rw [hz] at hy
    cases h : step S (x₀ - 1) y
    · rfl
    · exact False.elim (hy h)
  have hs_ym : step S (x₀ - 1) (y - 1) = false := zebraH_step_odd_false hleft (by omega)
  have hs_yp : step S (x₀ - 1) (y + 1) = false := zebraH_step_odd_false hleft (by omega)
  have hleft1 : ∀ x y', x < x₀ - 1 → step S x y' = zebraH x y' := by
    intro x y' hx
    rw [step_agree_left hleft x y' hx, step_zebraH]
  refine ⟨y, ?_⟩
  have hmo : (y - 1) % 2 ≠ 0 := by omega
  have hpo : (y + 1) % 2 ≠ 0 := by omega
  generalize hT : step S = T at hs_y hs_ym hs_yp hleft1 ⊢
  have n1 : T (x₀ - 2 - 1) (y - 1) = false := by rw [hleft1 _ _ (by omega)]; exact zebraH_odd hmo
  have n2 : T (x₀ - 2) (y - 1) = false := by rw [hleft1 _ _ (by omega)]; exact zebraH_odd hmo
  have n3 : T (x₀ - 2 + 1) (y - 1) = false := by
    have hx : x₀ - 2 + 1 = x₀ - 1 := by omega
    rw [hx]; exact hs_ym
  have n4 : T (x₀ - 2 - 1) y = true := by rw [hleft1 _ _ (by omega)]; exact zebraH_even heven
  have n5 : T (x₀ - 2 + 1) y = false := by
    have hx : x₀ - 2 + 1 = x₀ - 1 := by omega
    rw [hx]; exact hs_y
  have n6 : T (x₀ - 2 - 1) (y + 1) = false := by rw [hleft1 _ _ (by omega)]; exact zebraH_odd hpo
  have n7 : T (x₀ - 2) (y + 1) = false := by rw [hleft1 _ _ (by omega)]; exact zebraH_odd hpo
  have n8 : T (x₀ - 2 + 1) (y + 1) = false := by
    have hx : x₀ - 2 + 1 = x₀ - 1 := by omega
    rw [hx]; exact hs_yp
  have hres : step T (x₀ - 2) y = false := by
    unfold step nbrCount
    rw [n1, n2, n3, n4, n5, n6, n7, n8]
    simp [b2n]
  rw [hres, zebraH_even heven]
  decide

/-- Horizontal zebra stripes packaged as a DominoAgar. -/
def zebraDominoAgar : DominoAgar where
  A := fun _ => zebraH
  step_A := fun _ => step_zebraH
  flipX_A := fun _ => flipX_zebraH
  domino := fun _ S x₀ hleft hstep => zebraH_domino S x₀ hleft hstep

/-- Main Theorem for Horizontal Zebra Stripes:
    Any non-empty finite perturbation S of zebraH that translates by (dx, dy) in p > 0
    generations (with dy even so zebraH is preserved) must satisfy dx = 0 ∨ dx = p ∨ dx = -p. -/
theorem zebraH_oblique_speed_dichotomy {S : Config} {dx dy : Int} {p : Nat}
    (hp : 0 < p)
    (hpert : FinitePert zebraH S)
    (hdy : dy % 2 = 0)
    (hS_shift : stepN p S = shift dx dy S) :
    dx = 0 ∨ dx = (p : Int) ∨ dx = -(p : Int) := by
  have hA_shift : shift dx dy zebraH = zebraH := by
    funext x y
    unfold shift zebraH
    have : (y - dy) % 2 = y % 2 := by omega
    rw [this]
  exact zebraDominoAgar.oblique_speed_dichotomy hp hpert.toHorizBounded hA_shift hS_shift

/-- Corollary: Every < c (and in particular every ≤ c/2) agar crawler in horizontal zebra stripes
    must travel purely against-the-grain (dx = 0). -/
theorem zebraH_sublightspeed_must_be_against_grain {S : Config} {dx dy : Int} {p : Nat}
    (hp : 0 < p)
    (hpert : FinitePert zebraH S)
    (hdy : dy % 2 = 0)
    (hS_shift : stepN p S = shift dx dy S)
    (hsub : -(p : Int) < dx ∧ dx < (p : Int)) :
    dx = 0 := by
  have hd := zebraH_oblique_speed_dichotomy hp hpert hdy hS_shift
  omega

end AgarCrawlers
