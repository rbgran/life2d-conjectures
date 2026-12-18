import PhoenixOdd.P7CertsBase
import PhoenixOdd.P7CertsOrb8_0
import PhoenixOdd.P7CertsOrb8_1
import PhoenixOdd.P7CertsOrb8_2
import PhoenixOdd.P7CertsOrb8_3
import PhoenixOdd.P7CertsOrb3_0
import PhoenixOdd.P7CertsOrb3_1
import PhoenixOdd.P7CertsOrb3_2
import PhoenixOdd.P7CertsOrb3_3

namespace PhoenixOdd

open Std.Sat

private theorem phoenix_steps (k : Nat) (S : Config) (h : IsPhoenixOrbit S) :
    IsPhoenixOrbit (steps k S) := by
  intro t x y hlive
  rw [← steps_add] at hlive ⊢
  exact h (k + t) x y hlive

private theorem periodic_steps (k p : Nat) (S : Config) (h : IsPeriodic p S) :
    IsPeriodic p (steps k S) := by
  unfold IsPeriodic at *
  rw [← steps_add, Nat.add_comm, steps_add, h]

private theorem steps_next_7 (S : Config) (hper : IsPeriodic 7 S) (t : Nat) :
    steps ((t + 1) % 7) S = step (steps (t % 7) S) :=
  (step_steps_mod hper t).symm

private theorem steps_6_next_7 (S : Config) (hper : IsPeriodic 7 S) (t : Nat) :
    steps 6 (steps ((t + 1) % 7) S) = steps (t % 7) S := by
  rw [← steps_mod_periodic hper (t + 1), ← steps_mod_periodic hper t, ← steps_add]
  have : t + 1 + 6 = 7 + t := by omega
  rw [this, steps_add, hper]


/-! ### Stage 0: No heavy 2×2 square in any period-7 phoenix -/

private theorem no_p7_corner (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S)
    (h00 : S 0 0 = true) (h10 : S 1 0 = true) (h01 : S 0 1 = true) : False := by
  have hinit : (addClauses CNF.empty
      [[(vid 7 5 0 0 0, true)], [(vid 7 5 1 0 0, true)], [(vid 7 5 0 1 0, true)]]).eval
      (cfgAssign 7 5 S) = true := by
    rw [eval_addClauses]
    simp only [CNF.eval_empty, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
      evalLits, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true]
    rw [cfgAssign_vid 7 5 S 0 0 0 (by omega) (by omega),
        cfgAssign_vid 7 5 S 1 0 0 (by omega) (by omega),
        cfgAssign_vid 7 5 S 0 1 0 (by omega) (by omega)]
    exact ⟨by simpa [steps] using h00, by simpa [steps] using h10, by simpa [steps] using h01⟩
  have hsat : p7HeavyCNF.eval (cfgAssign 7 5 S) = true :=
    addInteriorTransitions_sat 7 5 S hph hper _ hinit
  have hunsat : p7HeavyCNF.eval (cfgAssign 7 5 S) = false := p7HeavyCNF_unsat (cfgAssign 7 5 S)
  rw [hsat] at hunsat
  cases hunsat

/-- Stage 0: No period-7 phoenix (finite or infinite) can contain a heavy 2×2 square at any tick. -/
theorem p7_no_heavy_2x2 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S) :
    ∀ t x y, ¬ IsHeavy2x2 (steps t S) x y := by
  intro t x y hheavy
  let S1 := shift x y (steps t S)
  have hph1 : IsPhoenixOrbit S1 := phoenix_shift x y _ (phoenix_steps t S hph)
  have hper1 : IsPeriodic 7 S1 := periodic_shift x y 7 _ (periodic_steps t 7 S hper)
  unfold IsHeavy2x2 at hheavy
  have e00 : S1 0 0 = steps t S x y := by simp [S1, shift]
  have e10 : S1 1 0 = steps t S (x + 1) y := by simp [S1, shift, Int.add_comm]
  have e01 : S1 0 1 = steps t S x (y + 1) := by simp [S1, shift, Int.add_comm]
  have e11 : S1 1 1 = steps t S (x + 1) (y + 1) := by simp [S1, shift, Int.add_comm]
  cases h00 : S1 0 0 <;> cases h10 : S1 1 0 <;> cases h01 : S1 0 1 <;> cases h11 : S1 1 1
  all_goals try (rw [← e00, ← e10, ← e01, ← e11, h00, h10, h01, h11] at hheavy; simp at hheavy)
  · let S2 := actD4 .r180 (shift 1 1 S1)
    exact no_p7_corner S2 (phoenix_actD4 .r180 _ (phoenix_shift 1 1 S1 hph1))
      (periodic_actD4 .r180 7 _ (periodic_shift 1 1 7 S1 hper1))
      (by simpa [S2, actD4, D4.apply, shift] using h11)
      (by simpa [S2, actD4, D4.apply, shift] using h01)
      (by simpa [S2, actD4, D4.apply, shift] using h10)
  · let S2 := actD4 .fy (shift 0 1 S1)
    exact no_p7_corner S2 (phoenix_actD4 .fy _ (phoenix_shift 0 1 S1 hph1))
      (periodic_actD4 .fy 7 _ (periodic_shift 0 1 7 S1 hper1))
      (by simpa [S2, actD4, D4.apply, shift] using h01)
      (by simpa [S2, actD4, D4.apply, shift] using h11)
      (by simpa [S2, actD4, D4.apply, shift] using h00)
  · let S2 := actD4 .fx (shift 1 0 S1)
    exact no_p7_corner S2 (phoenix_actD4 .fx _ (phoenix_shift 1 0 S1 hph1))
      (periodic_actD4 .fx 7 _ (periodic_shift 1 0 7 S1 hper1))
      (by simpa [S2, actD4, D4.apply, shift] using h10)
      (by simpa [S2, actD4, D4.apply, shift] using h00)
      (by simpa [S2, actD4, D4.apply, shift] using h11)
  · exact no_p7_corner S1 hph1 hper1 h00 h10 h01
  · exact no_p7_corner S1 hph1 hper1 h00 h10 h01

/-! ### Stage 1: Forbidden small motifs and the 99-state prime-implicate invariant -/

private theorem p7Motif_contradiction (pts : List (Int × Int))
    (hb : ∀ p ∈ pts, -3 ≤ p.1 ∧ p.1 ≤ 3 ∧ -3 ≤ p.2 ∧ p.2 ≤ 3)
    (hunsat : (p7MotifCNF pts).Unsat)
    (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S)
    (hpts : ∀ p ∈ pts, S p.1 p.2 = true) : False := by
  have hnh := p7_no_heavy_2x2 S hph hper
  have hinit : (addClauses CNF.empty (pts.map fun (x, y) => [(vid 7 3 x y 0, true)])).eval
      (cfgAssign 7 3 S) = true := by
    rw [eval_addClauses]
    simp only [CNF.eval_empty, Bool.true_and, List.all_map]
    rw [List.all_eq_true]
    intro ⟨x, y⟩ hmem
    simp only [Function.comp, evalLits, List.any_cons, List.any_nil, Bool.or_false]
    have ⟨hx1, hx2, hy1, hy2⟩ := hb (x, y) hmem
    rw [cfgAssign_vid 7 3 S x y 0 (by omega) (by omega)]
    simpa [steps] using hpts (x, y) hmem
  have hsat : (p7MotifCNF pts).eval (cfgAssign 7 3 S) = true :=
    addNoHeavyAndTransitions_sat 7 3 S hph hper hnh _ hinit
  have hf : (p7MotifCNF pts).eval (cfgAssign 7 3 S) = false := hunsat (cfgAssign 7 3 S)
  rw [hsat] at hf
  cases hf

private theorem p7_no_line_d4 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S)
    (g : D4) (x0 y0 : Int)
    (h1 : S ((g.apply (0, -1)).1 + x0) ((g.apply (0, -1)).2 + y0) = true)
    (h2 : S ((g.apply (0,  0)).1 + x0) ((g.apply (0,  0)).2 + y0) = true)
    (h3 : S ((g.apply (0,  1)).1 + x0) ((g.apply (0,  1)).2 + y0) = true) : False := by
  let S1 := actD4 g (shift x0 y0 S)
  refine p7Motif_contradiction [(0, -1), (0, 0), (0, 1)]
    (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> omega)
    p7LineCNF_unsat S1
    (phoenix_actD4 g _ (phoenix_shift x0 y0 S hph))
    (periodic_actD4 g 7 _ (periodic_shift x0 y0 7 S hper)) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa [S1, actD4, shift] using h1
  · simpa [S1, actD4, shift] using h2
  · simpa [S1, actD4, shift] using h3

private theorem p7_no_kd_d4 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S)
    (g : D4) (x0 y0 : Int)
    (h1 : S ((g.apply (0, 0)).1 + x0) ((g.apply (0, 0)).2 + y0) = true)
    (h2 : S ((g.apply (0, 1)).1 + x0) ((g.apply (0, 1)).2 + y0) = true)
    (h3 : S ((g.apply (1, 2)).1 + x0) ((g.apply (1, 2)).2 + y0) = true) : False := by
  let S1 := actD4 g (shift x0 y0 S)
  refine p7Motif_contradiction [(0, 0), (0, 1), (1, 2)]
    (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> omega)
    p7KDCNF_unsat S1
    (phoenix_actD4 g _ (phoenix_shift x0 y0 S hph))
    (periodic_actD4 g 7 _ (periodic_shift x0 y0 7 S hper)) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa [S1, actD4, shift] using h1
  · simpa [S1, actD4, shift] using h2
  · simpa [S1, actD4, shift] using h3

private theorem p7_no_ot_d4 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S)
    (g : D4) (x0 y0 : Int)
    (h1 : S ((g.apply (-1, 0)).1 + x0) ((g.apply (-1, 0)).2 + y0) = true)
    (h2 : S ((g.apply (0, -1)).1 + x0) ((g.apply (0, -1)).2 + y0) = true)
    (h3 : S ((g.apply (0,  1)).1 + x0) ((g.apply (0,  1)).2 + y0) = true) : False := by
  let S1 := actD4 g (shift x0 y0 S)
  refine p7Motif_contradiction [(-1, 0), (0, -1), (0, 1)]
    (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> omega)
    p7OTCNF_unsat S1
    (phoenix_actD4 g _ (phoenix_shift x0 y0 S hph))
    (periodic_actD4 g 7 _ (periodic_shift x0 y0 7 S hper)) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa [S1, actD4, shift] using h1
  · simpa [S1, actD4, shift] using h2
  · simpa [S1, actD4, shift] using h3

private theorem p7_no_x5 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S)
    (x0 y0 : Int)
    (h0 : S x0 y0 = true)
    (h1 : S (x0 - 1) (y0 - 1) = true) (h2 : S (x0 - 1) (y0 + 1) = true)
    (h3 : S (x0 + 1) (y0 - 1) = true) (h4 : S (x0 + 1) (y0 + 1) = true) : False := by
  let S1 := shift x0 y0 S
  refine p7Motif_contradiction [(0, 0), (-1, -1), (-1, 1), (1, -1), (1, 1)]
    (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega)
    p7X5CNF_unsat S1
    (phoenix_shift x0 y0 S hph) (periodic_shift x0 y0 7 S hper) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simpa [S1, shift] using h0
  · simpa [S1, shift, Int.sub_eq_add_neg, Int.add_comm] using h1
  · simpa [S1, shift, Int.sub_eq_add_neg, Int.add_comm] using h2
  · simpa [S1, shift, Int.sub_eq_add_neg, Int.add_comm] using h3
  · simpa [S1, shift, Int.sub_eq_add_neg, Int.add_comm] using h4

private theorem not_bool_and3 {a b c : Bool} (h : a = true → b = true → c = true → False) :
    !(a && b && c) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Stage 1: Every 3×3→next window in any period-7 phoenix satisfies valid99Bool. -/
theorem p7_valid99 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S) :
    ∀ t x y,
      valid99Bool
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
        (steps ((t + 1) % 7) S x y) = true := by
  intro t x y
  let St := steps (t % 7) S
  have hphT : IsPhoenixOrbit St := phoenix_steps (t % 7) S hph
  have hperT : IsPeriodic 7 St := periodic_steps (t % 7) 7 S hper
  have hnh := p7_no_heavy_2x2 S hph hper (t % 7)
  have hnext : steps ((t + 1) % 7) S x y = step St x y := by
    rw [steps_next_7 S hper t]
  change valid99Bool
    (St (x - 1) (y - 1)) (St x (y - 1)) (St (x + 1) (y - 1))
    (St (x - 1) y)       (St x y)       (St (x + 1) y)
    (St (x - 1) (y + 1)) (St x (y + 1)) (St (x + 1) (y + 1))
    (steps ((t + 1) % 7) S x y) = true
  rw [hnext]
  unfold valid99Bool
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- noHeavy: 4 2×2 squares
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have h := hnh (x - 1) (y - 1); unfold IsHeavy2x2 at h
      have e1 : (x - 1) + 1 = x := by omega
      have e2 : (y - 1) + 1 = y := by omega
      rw [e1, e2] at h; exact decide_eq_true (Nat.lt_of_not_ge h)
    · have h := hnh x (y - 1); unfold IsHeavy2x2 at h
      have e2 : (y - 1) + 1 = y := by omega
      rw [e2] at h; exact decide_eq_true (Nat.lt_of_not_ge h)
    · have h := hnh (x - 1) y; unfold IsHeavy2x2 at h
      have e1 : (x - 1) + 1 = x := by omega
      rw [e1] at h; exact decide_eq_true (Nat.lt_of_not_ge h)
    · have h := hnh x y; unfold IsHeavy2x2 at h
      exact decide_eq_true (Nat.lt_of_not_ge h)
  · -- noLine: 6 1×3 lines
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_line_d4 St hphT hperT .r90 x (y - 1)
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h3)
        (by simpa [D4.apply] using h2)
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h1)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_line_d4 St hphT hperT .r90 x y
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h3)
        (by simpa [D4.apply] using h2)
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h1)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_line_d4 St hphT hperT .r90 x (y + 1)
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h3)
        (by simpa [D4.apply] using h2)
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h1)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_line_d4 St hphT hperT .id (x - 1) y
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h1)
        (by simpa [D4.apply] using h2)
        (by simpa [D4.apply, Int.add_comm] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_line_d4 St hphT hperT .id x y
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h1)
        (by simpa [D4.apply] using h2)
        (by simpa [D4.apply, Int.add_comm] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_line_d4 St hphT hperT .id (x + 1) y
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h1)
        (by simpa [D4.apply] using h2)
        (by simpa [D4.apply, Int.add_comm] using h3)
  · -- noKD: 8 knight-domino orientations
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_kd_d4 St hphT hperT .id (x - 1) (y - 1)
        (by simpa [D4.apply] using h1)
        (by simpa [D4.apply, show (1 : Int) + (y - 1) = y by omega] using h2)
        (by simpa [D4.apply, show (1 : Int) + (x - 1) = x by omega, show (2 : Int) + (y - 1) = y + 1 by omega] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_kd_d4 St hphT hperT .fd1 (x - 1) (y - 1)
        (by simpa [D4.apply] using h1)
        (by simpa [D4.apply, show (1 : Int) + (x - 1) = x by omega] using h2)
        (by simpa [D4.apply, show (2 : Int) + (x - 1) = x + 1 by omega, show (1 : Int) + (y - 1) = y by omega] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_kd_d4 St hphT hperT .fx (x + 1) (y - 1)
        (by simpa [D4.apply] using h1)
        (by simpa [D4.apply, show (1 : Int) + (y - 1) = y by omega] using h2)
        (by simpa [D4.apply, show (-1 : Int) + (x + 1) = x by omega, show (2 : Int) + (y - 1) = y + 1 by omega] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_kd_d4 St hphT hperT .r90 (x + 1) (y - 1)
        (by simpa [D4.apply] using h1)
        (by simpa [D4.apply, show (-1 : Int) + (x + 1) = x by omega] using h2)
        (by simpa [D4.apply, show (-2 : Int) + (x + 1) = x - 1 by omega, show (1 : Int) + (y - 1) = y by omega] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_kd_d4 St hphT hperT .fy (x - 1) (y + 1)
        (by simpa [D4.apply] using h1)
        (by simpa [D4.apply, show (-1 : Int) + (y + 1) = y by omega] using h2)
        (by simpa [D4.apply, show (1 : Int) + (x - 1) = x by omega, show (-2 : Int) + (y + 1) = y - 1 by omega] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_kd_d4 St hphT hperT .r270 (x - 1) (y + 1)
        (by simpa [D4.apply] using h1)
        (by simpa [D4.apply, show (1 : Int) + (x - 1) = x by omega] using h2)
        (by simpa [D4.apply, show (2 : Int) + (x - 1) = x + 1 by omega, show (-1 : Int) + (y + 1) = y by omega] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_kd_d4 St hphT hperT .r180 (x + 1) (y + 1)
        (by simpa [D4.apply] using h1)
        (by simpa [D4.apply, show (-1 : Int) + (y + 1) = y by omega] using h2)
        (by simpa [D4.apply, show (-1 : Int) + (x + 1) = x by omega, show (-2 : Int) + (y + 1) = y - 1 by omega] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_kd_d4 St hphT hperT .fd2 (x + 1) (y + 1)
        (by simpa [D4.apply] using h1)
        (by simpa [D4.apply, show (-1 : Int) + (x + 1) = x by omega] using h2)
        (by simpa [D4.apply, show (-2 : Int) + (x + 1) = x - 1 by omega, show (-1 : Int) + (y + 1) = y by omega] using h3)
  · -- noOT: 4 ortho-T orientations
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_ot_d4 St hphT hperT .id x y
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h1)
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h2)
        (by simpa [D4.apply, Int.add_comm] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_ot_d4 St hphT hperT .fx x y
        (by simpa [D4.apply, Int.add_comm] using h1)
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h2)
        (by simpa [D4.apply, Int.add_comm] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_ot_d4 St hphT hperT .fd1 x y
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h1)
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h2)
        (by simpa [D4.apply, Int.add_comm] using h3)
    · exact not_bool_and3 fun h1 h2 h3 => p7_no_ot_d4 St hphT hperT .fd2 x y
        (by simpa [D4.apply, Int.add_comm] using h1)
        (by simpa [D4.apply, Int.add_comm] using h3)
        (by simpa [D4.apply, Int.sub_eq_add_neg, Int.add_comm] using h2)
  · -- noX5
    cases h0 : St x y <;> cases h1 : St (x - 1) (y - 1) <;> cases h2 : St (x + 1) (y - 1) <;>
    cases h3 : St (x - 1) (y + 1) <;> cases h4 : St (x + 1) (y + 1)
    all_goals try rfl
    exact False.elim (p7_no_x5 St hphT hperT x y h0 h1 h3 h2 h4)
  · -- phOk: phoenix + B3/S23 transition
    constructor
    · cases hlive : St x y
      · rfl
      · have hd : step St x y = false := hphT 0 x y hlive
        simp [hd]
    · simp only [step, nbrCount_eq_count8, beq_iff_eq]

/-! ### Generic prime-implicate orbit & 8-cube contradiction helpers -/

private theorem p7OrbitPI_none_contradiction (R : Nat) (hR : R ≥ 1)
    (orb : List (Int × Int)) (pi : List (List (Fin 10 × Bool)))
    (hunsat : (p7OrbitPICNF R orb none pi).Unsat)
    (S : Config)
    (hpi : ∀ t x y,
      evalPI pi (mkF10
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
        (steps ((t + 1) % 7) S x y)) = true)
    (h00 : S 0 0 = true)
    (horb : ∀ p ∈ nbrOffsets, steps 6 S p.1 p.2 = orb.contains p) : False := by
  have hinit : (addClauses CNF.empty
      ([[(vid 7 R 0 0 0, true)]] ++
       (nbrOffsets.map fun (dx, dy) => [(vid 7 R dx dy 6, orb.contains (dx, dy))]) ++ [])).eval
      (cfgAssign 7 R S) = true := by
    rw [eval_addClauses]
    simp only [CNF.eval_empty, Bool.true_and, List.append_nil, List.all_append, Bool.and_eq_true]
    constructor
    · simp only [List.all_cons, List.all_nil, Bool.and_true, evalLits, List.any_cons, List.any_nil, Bool.or_false]
      rw [cfgAssign_vid 7 R S 0 0 0 (by omega) (by omega)]
      simpa [steps] using h00
    · rw [List.all_map, List.all_eq_true]
      intro ⟨dx, dy⟩ hmem
      simp only [Function.comp, evalLits, List.any_cons, List.any_nil, Bool.or_false]
      have hbound : -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 := by
        unfold nbrOffsets at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                         ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [cfgAssign_vid 7 R S dx dy 6 (by omega) (by omega)]
      simpa using horb (dx, dy) hmem
  have hsat : (p7OrbitPICNF R orb none pi).eval (cfgAssign 7 R S) = true := by
    unfold p7OrbitPICNF
    exact addInteriorPI_sat 7 R S pi hpi _ hinit
  have hf : (p7OrbitPICNF R orb none pi).eval (cfgAssign 7 R S) = false := hunsat (cfgAssign 7 R S)
  rw [hsat] at hf
  cases hf

private theorem p7OrbitPI_hist4_contradiction (R : Nat) (hR : R ≥ 1)
    (orb : List (Int × Int)) (b2 b3 b4 b5 : Bool) (pi : List (List (Fin 10 × Bool)))
    (hunsat : (p7OrbitPICNF R orb (some [b2, b3, b4, b5]) pi).Unsat)
    (S : Config)
    (hpi : ∀ t x y,
      evalPI pi (mkF10
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
        (steps ((t + 1) % 7) S x y)) = true)
    (h00 : S 0 0 = true)
    (horb : ∀ p ∈ nbrOffsets, steps 6 S p.1 p.2 = orb.contains p)
    (h2 : steps 2 S 0 0 = b2) (h3 : steps 3 S 0 0 = b3)
    (h4 : steps 4 S 0 0 = b4) (h5 : steps 5 S 0 0 = b5) : False := by
  have hinit : (addClauses CNF.empty
      ([[(vid 7 R 0 0 0, true)]] ++
       (nbrOffsets.map fun (dx, dy) => [(vid 7 R dx dy 6, orb.contains (dx, dy))]) ++
       ((List.range 4).zip [b2, b3, b4, b5] |>.map fun (k, val) => [(vid 7 R 0 0 (2 + k), val)]))).eval
      (cfgAssign 7 R S) = true := by
    rw [eval_addClauses]
    simp only [CNF.eval_empty, Bool.true_and, List.all_append, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_true, evalLits, List.any_cons, List.any_nil, Bool.or_false]
      rw [cfgAssign_vid 7 R S 0 0 0 (by omega) (by omega)]
      simpa [steps] using h00
    · rw [List.all_map, List.all_eq_true]
      intro ⟨dx, dy⟩ hmem
      simp only [Function.comp, evalLits, List.any_cons, List.any_nil, Bool.or_false]
      have hbound : -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 := by
        unfold nbrOffsets at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                         ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [cfgAssign_vid 7 R S dx dy 6 (by omega) (by omega)]
      simpa using horb (dx, dy) hmem
    · simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, Bool.and_true, evalLits, List.any_cons, List.any_nil,
        Bool.or_false, Bool.and_eq_true]
      rw [cfgAssign_vid 7 R S 0 0 2 (by omega) (by omega),
          cfgAssign_vid 7 R S 0 0 3 (by omega) (by omega),
          cfgAssign_vid 7 R S 0 0 4 (by omega) (by omega),
          cfgAssign_vid 7 R S 0 0 5 (by omega) (by omega)]
      refine ⟨by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5⟩
  have hsat : (p7OrbitPICNF R orb (some [b2, b3, b4, b5]) pi).eval (cfgAssign 7 R S) = true := by
    unfold p7OrbitPICNF
    exact addInteriorPI_sat 7 R S pi hpi _ hinit
  have hf : (p7OrbitPICNF R orb (some [b2, b3, b4, b5]) pi).eval (cfgAssign 7 R S) = false :=
    hunsat (cfgAssign 7 R S)
  rw [hsat] at hf
  cases hf

private theorem p7OrbitPI_8cubes_contradiction (orb : List (Int × Int)) (pi : List (List (Fin 10 × Bool)))
    (hu0 : (p7OrbitPICNF 6 orb (some [false, false, false, false]) pi).Unsat)
    (hu1 : (p7OrbitPICNF 6 orb (some [false, false, false, true])  pi).Unsat)
    (hu2 : (p7OrbitPICNF 6 orb (some [false, false, true,  false]) pi).Unsat)
    (hu3 : (p7OrbitPICNF 6 orb (some [false, true,  false, false]) pi).Unsat)
    (hu4 : (p7OrbitPICNF 6 orb (some [false, true,  false, true])  pi).Unsat)
    (hu5 : (p7OrbitPICNF 6 orb (some [true,  false, false, false]) pi).Unsat)
    (hu6 : (p7OrbitPICNF 6 orb (some [true,  false, false, true])  pi).Unsat)
    (hu7 : (p7OrbitPICNF 6 orb (some [true,  false, true,  false]) pi).Unsat)
    (S : Config) (hph : IsPhoenixOrbit S)
    (hpi : ∀ t x y,
      evalPI pi (mkF10
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
        (steps ((t + 1) % 7) S x y)) = true)
    (h00 : S 0 0 = true)
    (horb : ∀ p ∈ nbrOffsets, steps 6 S p.1 p.2 = orb.contains p) : False := by
  cases h2 : steps 2 S 0 0 <;> cases h3 : steps 3 S 0 0 <;>
  cases h4 : steps 4 S 0 0 <;> cases h5 : steps 5 S 0 0
  · exact p7OrbitPI_hist4_contradiction 6 (by omega) orb false false false false pi hu0 S hpi h00 horb h2 h3 h4 h5
  · exact p7OrbitPI_hist4_contradiction 6 (by omega) orb false false false true  pi hu1 S hpi h00 horb h2 h3 h4 h5
  · exact p7OrbitPI_hist4_contradiction 6 (by omega) orb false false true  false pi hu2 S hpi h00 horb h2 h3 h4 h5
  · have := hph 4 0 0 h4; rw [h5] at this; cases this
  · exact p7OrbitPI_hist4_contradiction 6 (by omega) orb false true  false false pi hu3 S hpi h00 horb h2 h3 h4 h5
  · exact p7OrbitPI_hist4_contradiction 6 (by omega) orb false true  false true  pi hu4 S hpi h00 horb h2 h3 h4 h5
  · have := hph 3 0 0 h3; rw [h4] at this; cases this
  · have := hph 3 0 0 h3; rw [h4] at this; cases this
  · exact p7OrbitPI_hist4_contradiction 6 (by omega) orb true  false false false pi hu5 S hpi h00 horb h2 h3 h4 h5
  · exact p7OrbitPI_hist4_contradiction 6 (by omega) orb true  false false true  pi hu6 S hpi h00 horb h2 h3 h4 h5
  · exact p7OrbitPI_hist4_contradiction 6 (by omega) orb true  false true  false pi hu7 S hpi h00 horb h2 h3 h4 h5
  · have := hph 4 0 0 h4; rw [h5] at this; cases this
  · have := hph 2 0 0 h2; rw [h3] at this; cases this
  · have := hph 2 0 0 h2; rw [h3] at this; cases this
  · have := hph 2 0 0 h2; rw [h3] at this; cases this
  · have := hph 2 0 0 h2; rw [h3] at this; cases this

/-! ### Helper to turn a 3×3 neighborhood match at (t, x, y) into a shifted/rotated Config -/

private theorem shifted_d4_matches_orb (S : Config) (hper : IsPeriodic 7 S)
    (t : Nat) (x y : Int) (g : D4) (orb : List (Int × Int))
    (hm : ∀ p ∈ nbrOffsets,
      steps (t % 7) S ((g.apply p).1 + x) ((g.apply p).2 + y) = orb.contains p) :
    let S1 := actD4 g (shift x y (steps ((t + 1) % 7) S))
    ∀ p ∈ nbrOffsets, steps 6 S1 p.1 p.2 = orb.contains p := by
  intro S1 p hp
  have hcomm : steps 6 S1 = actD4 g (shift x y (steps (t % 7) S)) := by
    simp only [S1, steps_actD4, steps_shift, steps_6_next_7 S hper t]
  rw [hcomm]
  simpa [actD4, shift] using hm p hp

private theorem step_alive_of_3nbrs (C : Config) (x y : Int)
    (h3 : count8 (C (x - 1) (y - 1)) (C x (y - 1)) (C (x + 1) (y - 1))
                 (C (x - 1) y)                      (C (x + 1) y)
                 (C (x - 1) (y + 1)) (C x (y + 1)) (C (x + 1) (y + 1)) = 3) :
    step C x y = true := by
  unfold step
  rw [nbrCount_eq_count8, h3]; rfl


private def lookup8_7 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Int × Int → Bool
  | (-1, -1) => b0 | (0, -1) => b1 | (1, -1) => b2
  | (-1,  0) => b3                 | (1,  0) => b4
  | (-1,  1) => b5 | (0,  1) => b6 | (1,  1) => b7
  | _        => false

private theorem cfg_at_offset_eq_lookup8 (C : Config) (x y : Int)
    (b0 b1 b2 b3 b5 b6 b7 b8 : Bool)
    (e0 : C (x - 1) (y - 1) = b0) (e1 : C x (y - 1) = b1) (e2 : C (x + 1) (y - 1) = b2)
    (e3 : C (x - 1) y = b3)                               (e5 : C (x + 1) y = b5)
    (e6 : C (x - 1) (y + 1) = b6) (e7 : C x (y + 1) = b7) (e8 : C (x + 1) (y + 1) = b8)
    (q : Int × Int) (hq : q ∈ nbrOffsets) :
    C (q.1 + x) (q.2 + y) = lookup8_7 b0 b1 b2 b3 b5 b6 b7 b8 q := by
  have hx1 : (-1 : Int) + x = x - 1 := by omega
  have hx2 : (1 : Int) + x = x + 1 := by omega
  have hx0 : (0 : Int) + x = x := by omega
  have hy1 : (-1 : Int) + y = y - 1 := by omega
  have hy2 : (1 : Int) + y = y + 1 := by omega
  have hy0 : (0 : Int) + y = y := by omega
  unfold nbrOffsets at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hx1, hy1]; exact e0
  · rw [hx0, hy1]; exact e1
  · rw [hx2, hy1]; exact e2
  · rw [hx1, hy0]; exact e3
  · rw [hx2, hy0]; exact e5
  · rw [hx1, hy2]; exact e6
  · rw [hx0, hy2]; exact e7
  · rw [hx2, hy2]; exact e8

private theorem d4_mem_nbrOffsets (g : D4) (p : Int × Int) (hp : p ∈ nbrOffsets) :
    g.apply p ∈ nbrOffsets := by
  unfold nbrOffsets at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases g <;> decide

private theorem d4_nbr_match (C : Config) (x y : Int) (g : D4) (orb : List (Int × Int))
    (b0 b1 b2 b3 b5 b6 b7 b8 : Bool)
    (e0 : C (x - 1) (y - 1) = b0) (e1 : C x (y - 1) = b1) (e2 : C (x + 1) (y - 1) = b2)
    (e3 : C (x - 1) y = b3)                               (e5 : C (x + 1) y = b5)
    (e6 : C (x - 1) (y + 1) = b6) (e7 : C x (y + 1) = b7) (e8 : C (x + 1) (y + 1) = b8)
    (hcheck : nbrOffsets.all (fun p => lookup8_7 b0 b1 b2 b3 b5 b6 b7 b8 (g.apply p) == orb.contains p) = true) :
    ∀ p ∈ nbrOffsets, C ((g.apply p).1 + x) ((g.apply p).2 + y) = orb.contains p := by
  intro p hp
  rw [cfg_at_offset_eq_lookup8 C x y b0 b1 b2 b3 b5 b6 b7 b8 e0 e1 e2 e3 e5 e6 e7 e8 (g.apply p) (d4_mem_nbrOffsets g p hp)]
  exact beq_iff_eq.1 (List.all_eq_true.1 hcheck p hp)

/-! ### Stage 2: Orbit 8 is impossible in any period-7 phoenix -/

private theorem p7_pi99 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S) :
    ∀ t x y,
      evalPI pi99 (mkF10
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
        (steps ((t + 1) % 7) S x y)) = true :=
  fun t x y => pi99_sound _ _ _ _ _ _ _ _ _ _ (p7_valid99 S hph hper t x y)

private theorem p7_orb8_at_origin (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S)
    (h00 : S 0 0 = true)
    (horb : ∀ p ∈ nbrOffsets, steps 6 S p.1 p.2 = orb8.contains p) : False :=
  p7OrbitPI_8cubes_contradiction orb8 pi99
    p7Orb8_h0_unsat p7Orb8_h1_unsat p7Orb8_h2_unsat p7Orb8_h3_unsat
    p7Orb8_h4_unsat p7Orb8_h5_unsat p7Orb8_h6_unsat p7Orb8_h7_unsat
    S hph (p7_pi99 S hph hper) h00 horb

private theorem isOrb8_elim (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool)
    (h : isOrb8Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 = true) :
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b5 = true ∧ b6 = false ∧ b7 = true ∧ b8 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = true ∧ b5 = false ∧ b6 = false ∧ b7 = true ∧ b8 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b5 = true ∧ b6 = true ∧ b7 = false ∧ b8 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = true ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = true) := by
  unfold isOrb8Bool at h; simp [and_assoc, or_assoc] at h; exact h.2

/-- Stage 2: No period-7 phoenix can contain any D4 orientation of orbit 8. -/
theorem p7_no_orb8 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S) :
    ∀ t x y,
      isOrb8Bool
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1)) = false := by
  intro t x y
  cases h : isOrb8Bool
    (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
    (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
    (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
  · rfl
  · exfalso
    have go : ∀ g : D4,
        (∀ p ∈ nbrOffsets, steps (t % 7) S ((g.apply p).1 + x) ((g.apply p).2 + y) = orb8.contains p) →
        steps ((t + 1) % 7) S x y = true → False := by
      intro g hm hnext
      let S1 := actD4 g (shift x y (steps ((t + 1) % 7) S))
      have hph1 : IsPhoenixOrbit S1 := phoenix_actD4 g _ (phoenix_shift x y _ (phoenix_steps _ S hph))
      have hper1 : IsPeriodic 7 S1 := periodic_actD4 g 7 _ (periodic_shift x y 7 _ (periodic_steps _ 7 S hper))
      have h00 : S1 0 0 = true := by cases g <;> simpa [S1, actD4, D4.apply, shift] using hnext
      exact p7_orb8_at_origin S1 hph1 hper1 h00 (shifted_d4_matches_orb S hper t x y g orb8 hm)
    rcases isOrb8_elim _ _ _ _ _ _ _ _ _ h with
      ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ | ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ |
      ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ | ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩
    · exact go .id (d4_nbr_match _ x y .id orb8 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .fx (d4_nbr_match _ x y .fx orb8 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .fy (d4_nbr_match _ x y .fy orb8 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .r180 (d4_nbr_match _ x y .r180 orb8 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))

/-! ### Stage 3: Orbit 3 is impossible in any period-7 phoenix -/

private theorem p7_pi95 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S) :
    ∀ t x y,
      evalPI pi95 (mkF10
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
        (steps ((t + 1) % 7) S x y)) = true :=
  fun t x y => pi95_sound _ _ _ _ _ _ _ _ _ _ (p7_valid99 S hph hper t x y) (p7_no_orb8 S hph hper t x y)

private theorem p7_orb3_at_origin (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S)
    (h00 : S 0 0 = true)
    (horb : ∀ p ∈ nbrOffsets, steps 6 S p.1 p.2 = orb3.contains p) : False :=
  p7OrbitPI_8cubes_contradiction orb3 pi95
    p7Orb3_h0_unsat p7Orb3_h1_unsat p7Orb3_h2_unsat p7Orb3_h3_unsat
    p7Orb3_h4_unsat p7Orb3_h5_unsat p7Orb3_h6_unsat p7Orb3_h7_unsat
    S hph (p7_pi95 S hph hper) h00 horb

private theorem isOrb3_elim (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool)
    (h : isOrb3Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 = true) :
    (b0 = true ∧ b1 = false ∧ b2 = true ∧ b3 = true ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b5 = true ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b5 = false ∧ b6 = true ∧ b7 = false ∧ b8 = true) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b5 = true ∧ b6 = true ∧ b7 = false ∧ b8 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b5 = false ∧ b6 = true ∧ b7 = false ∧ b8 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b5 = false ∧ b6 = true ∧ b7 = true ∧ b8 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = true ∧ b3 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = true) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b5 = false ∧ b6 = false ∧ b7 = true ∧ b8 = true) := by
  unfold isOrb3Bool at h; simp [and_assoc, or_assoc] at h; exact h.2

/-- Stage 3: No period-7 phoenix can contain any D4 orientation of orbit 3. -/
theorem p7_no_orb3 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S) :
    ∀ t x y,
      isOrb3Bool
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1)) = false := by
  intro t x y
  cases h : isOrb3Bool
    (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
    (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
    (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
  · rfl
  · exfalso
    have go : ∀ g : D4,
        (∀ p ∈ nbrOffsets, steps (t % 7) S ((g.apply p).1 + x) ((g.apply p).2 + y) = orb3.contains p) →
        steps ((t + 1) % 7) S x y = true → False := by
      intro g hm hnext
      let S1 := actD4 g (shift x y (steps ((t + 1) % 7) S))
      have hph1 : IsPhoenixOrbit S1 := phoenix_actD4 g _ (phoenix_shift x y _ (phoenix_steps _ S hph))
      have hper1 : IsPeriodic 7 S1 := periodic_actD4 g 7 _ (periodic_shift x y 7 _ (periodic_steps _ 7 S hper))
      have h00 : S1 0 0 = true := by cases g <;> simpa [S1, actD4, D4.apply, shift] using hnext
      exact p7_orb3_at_origin S1 hph1 hper1 h00 (shifted_d4_matches_orb S hper t x y g orb3 hm)
    rcases isOrb3_elim _ _ _ _ _ _ _ _ _ h with
      ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ | ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ |
      ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ | ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ |
      ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ | ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ |
      ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ | ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩
    · exact go .id (d4_nbr_match _ x y .id orb3 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .fx (d4_nbr_match _ x y .fx orb3 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .fy (d4_nbr_match _ x y .fy orb3 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .r180 (d4_nbr_match _ x y .r180 orb3 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .fd1 (d4_nbr_match _ x y .fd1 orb3 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .r270 (d4_nbr_match _ x y .r270 orb3 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .r90 (d4_nbr_match _ x y .r90 orb3 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .fd2 (d4_nbr_match _ x y .fd2 orb3 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))

/-! ### Stage 4: Orbit 4 is impossible in any period-7 phoenix -/

private theorem p7_pi87 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S) :
    ∀ t x y,
      evalPI pi87 (mkF10
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
        (steps ((t + 1) % 7) S x y)) = true :=
  fun t x y => pi87_sound _ _ _ _ _ _ _ _ _ _
    (p7_valid99 S hph hper t x y) (p7_no_orb8 S hph hper t x y) (p7_no_orb3 S hph hper t x y)

private theorem p7_orb4_at_origin (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S)
    (h00 : S 0 0 = true)
    (horb : ∀ p ∈ nbrOffsets, steps 6 S p.1 p.2 = orb4.contains p) : False :=
  p7OrbitPI_none_contradiction 5 (by omega) orb4 pi87 p7Orb4_unsat S (p7_pi87 S hph hper) h00 horb

private theorem isOrb4_elim (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool)
    (h : isOrb4Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 = true) :
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b5 = true ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = true ∧ b5 = true ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b5 = true ∧ b6 = true ∧ b7 = false ∧ b8 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b5 = true ∧ b6 = false ∧ b7 = false ∧ b8 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b5 = false ∧ b6 = false ∧ b7 = true ∧ b8 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = true ∧ b3 = false ∧ b5 = false ∧ b6 = false ∧ b7 = true ∧ b8 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b5 = false ∧ b6 = true ∧ b7 = true ∧ b8 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b5 = false ∧ b6 = false ∧ b7 = true ∧ b8 = true) := by
  unfold isOrb4Bool at h; simp [and_assoc, or_assoc] at h; exact h.2

/-- Stage 4: No period-7 phoenix can contain any D4 orientation of orbit 4. -/
theorem p7_no_orb4 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S) :
    ∀ t x y,
      isOrb4Bool
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1)) = false := by
  intro t x y
  cases h : isOrb4Bool
    (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
    (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
    (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
  · rfl
  · exfalso
    have go : ∀ g : D4,
        (∀ p ∈ nbrOffsets, steps (t % 7) S ((g.apply p).1 + x) ((g.apply p).2 + y) = orb4.contains p) →
        steps ((t + 1) % 7) S x y = true → False := by
      intro g hm hnext
      let S1 := actD4 g (shift x y (steps ((t + 1) % 7) S))
      have hph1 : IsPhoenixOrbit S1 := phoenix_actD4 g _ (phoenix_shift x y _ (phoenix_steps _ S hph))
      have hper1 : IsPeriodic 7 S1 := periodic_actD4 g 7 _ (periodic_shift x y 7 _ (periodic_steps _ 7 S hper))
      have h00 : S1 0 0 = true := by cases g <;> simpa [S1, actD4, D4.apply, shift] using hnext
      exact p7_orb4_at_origin S1 hph1 hper1 h00 (shifted_d4_matches_orb S hper t x y g orb4 hm)
    rcases isOrb4_elim _ _ _ _ _ _ _ _ _ h with
      ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ | ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ |
      ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ | ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ |
      ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ | ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ |
      ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ | ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩
    · exact go .id (d4_nbr_match _ x y .id orb4 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .fx (d4_nbr_match _ x y .fx orb4 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .fy (d4_nbr_match _ x y .fy orb4 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .r180 (d4_nbr_match _ x y .r180 orb4 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .fd1 (d4_nbr_match _ x y .fd1 orb4 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .r90 (d4_nbr_match _ x y .r90 orb4 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .r270 (d4_nbr_match _ x y .r270 orb4 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))
    · exact go .fd2 (d4_nbr_match _ x y .fd2 orb4 _ _ _ _ _ _ _ _ e0 e1 e2 e3 e5 e6 e7 e8 (by decide))
        (by rw [steps_next_7 S hper t]; exact step_alive_of_3nbrs _ x y (by simp [count8, e0, e1, e2, e3, e5, e6, e7, e8]))

/-! ### Stage 5: Orbits 5, 6, 7 are impossible → complete proof of no_p7_phoenix -/

private theorem p7_pi79 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 7 S) :
    ∀ t x y,
      evalPI pi79 (mkF10
        (steps (t % 7) S (x - 1) (y - 1)) (steps (t % 7) S x (y - 1)) (steps (t % 7) S (x + 1) (y - 1))
        (steps (t % 7) S (x - 1) y)       (steps (t % 7) S x y)       (steps (t % 7) S (x + 1) y)
        (steps (t % 7) S (x - 1) (y + 1)) (steps (t % 7) S x (y + 1)) (steps (t % 7) S (x + 1) (y + 1))
        (steps ((t + 1) % 7) S x y)) = true :=
  fun t x y => pi79_sound _ _ _ _ _ _ _ _ _ _
    (p7_valid99 S hph hper t x y) (p7_no_orb8 S hph hper t x y)
    (p7_no_orb3 S hph hper t x y) (p7_no_orb4 S hph hper t x y)

private def allD4_7 : List D4 := [.id, .r90, .r180, .r270, .fx, .fy, .fd1, .fd2]

private def allOrbits_7 : List (List (Int × Int)) :=
  [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9]



private def permD4_7 (g : D4) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  match g with
  | .id   => (b0, b1, b2, b3, b4, b5, b6, b7)
  | .r90  => (b2, b4, b7, b1, b6, b0, b3, b5)
  | .r180 => (b7, b6, b5, b4, b3, b2, b1, b0)
  | .r270 => (b5, b3, b0, b6, b1, b7, b4, b2)
  | .fx   => (b2, b1, b0, b4, b3, b7, b6, b5)
  | .fy   => (b5, b6, b7, b3, b4, b0, b1, b2)
  | .fd1  => (b0, b3, b5, b1, b6, b2, b4, b7)
  | .fd2  => (b7, b4, b2, b6, b1, b5, b3, b0)

private def orbitMasks_7 : List (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  [ (true, false, false, true, false, true, false, false)
  , (true, true,  false, true, false, false, false, false)
  , (true, false, false, true, false, false, true, false)
  , (true, false, true,  true, false, false, false, false)
  , (true, false, false, true, true,  false, false, false)
  , (true, false, false, true, false, false, false, true)
  , (true, false, true,  false, false, true, false, false)
  , (true, false, false, false, true,  true, false, false)
  , (true, false, false, false, true,  false, true, false)
  , (false, true, false, true, false, false, true, false)
  ]

private theorem d4_orbit_classify_7 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (h3 : count8 b0 b1 b2 b3 b4 b5 b6 b7 = 3) :
    allD4_7.any (fun g => allOrbits_7.any (fun orb =>
      nbrOffsets.all (fun p => lookup8_7 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply p) == orb.contains p))) = true := by
  have h : allD4_7.any (fun g => orbitMasks_7.contains (permD4_7 g b0 b1 b2 b3 b4 b5 b6 b7)) = true := by
    revert h3; revert b0 b1 b2 b3 b4 b5 b6 b7; decide
  rcases List.any_eq_true.1 h with ⟨g, hg, hmem⟩
  rw [List.any_eq_true]
  refine ⟨g, hg, ?_⟩
  have hmem' := List.contains_iff_mem.1 hmem
  have hp : let (c0, c1, c2, c3, c4, c5, c6, c7) := permD4_7 g b0 b1 b2 b3 b4 b5 b6 b7
      (c0 = lookup8_7 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (-1, -1))) ∧
      (c1 = lookup8_7 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (0, -1))) ∧
      (c2 = lookup8_7 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (1, -1))) ∧
      (c3 = lookup8_7 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (-1, 0))) ∧
      (c4 = lookup8_7 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (1, 0))) ∧
      (c5 = lookup8_7 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (-1, 1))) ∧
      (c6 = lookup8_7 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (0, 1))) ∧
      (c7 = lookup8_7 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (1, 1))) := by
    cases g <;> simp [permD4_7, D4.apply, lookup8_7]
  rcases hperm : permD4_7 g b0 b1 b2 b3 b4 b5 b6 b7 with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  rw [hperm] at hmem' hp
  rcases hp with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  unfold orbitMasks_7 at hmem'
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
  rw [List.any_eq_true]
  rcases hmem' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨orb0, by simp [allOrbits_7], by simp [nbrOffsets, orb0, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb1, by simp [allOrbits_7], by simp [nbrOffsets, orb1, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb2, by simp [allOrbits_7], by simp [nbrOffsets, orb2, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb3, by simp [allOrbits_7], by simp [nbrOffsets, orb3, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb4, by simp [allOrbits_7], by simp [nbrOffsets, orb4, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb5, by simp [allOrbits_7], by simp [nbrOffsets, orb5, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb6, by simp [allOrbits_7], by simp [nbrOffsets, orb6, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb7, by simp [allOrbits_7], by simp [nbrOffsets, orb7, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb8, by simp [allOrbits_7], by simp [nbrOffsets, orb8, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb9, by simp [allOrbits_7], by simp [nbrOffsets, orb9, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩

private theorem no_p7_phoenix_of_orb (S2 : Config) (hph2 : IsPhoenixOrbit S2) (hper2 : IsPeriodic 7 S2)
    (h00_2 : S2 0 0 = true) (orb : List (Int × Int)) (horb_mem : orb ∈ allOrbits_7)
    (horb2 : ∀ p ∈ nbrOffsets, steps 6 S2 p.1 p.2 = orb.contains p) : False := by
  unfold allOrbits_7 at horb_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at horb_mem
  rcases horb_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p7_no_line_d4 (steps 6 S2) (phoenix_steps 6 S2 hph2) (periodic_steps 6 7 S2 hper2) .id (-1) 0
      (by simpa [D4.apply, orb0] using horb2 (-1, -1) (by simp [nbrOffsets]))
      (by simpa [D4.apply, orb0] using horb2 (-1, 0) (by simp [nbrOffsets]))
      (by simpa [D4.apply, orb0] using horb2 (-1, 1) (by simp [nbrOffsets]))
  · have hnh := p7_no_heavy_2x2 S2 hph2 hper2 6 (-1) (-1)
    apply hnh; unfold IsHeavy2x2
    have e1 : steps 6 S2 (-1) (-1) = true := by simpa [orb1] using horb2 (-1, -1) (by simp [nbrOffsets])
    have e2 : steps 6 S2 0 (-1) = true := by simpa [orb1] using horb2 (0, -1) (by simp [nbrOffsets])
    have e3 : steps 6 S2 (-1) 0 = true := by simpa [orb1] using horb2 (-1, 0) (by simp [nbrOffsets])
    have hx : (-1 : Int) + 1 = 0 := by omega
    rw [hx, e1, e2, e3]; cases steps 6 S2 0 0 <;> decide
  · exact p7_no_kd_d4 (steps 6 S2) (phoenix_steps 6 S2 hph2) (periodic_steps 6 7 S2 hper2) .id (-1) (-1)
      (by simpa [D4.apply, orb2] using horb2 (-1, -1) (by simp [nbrOffsets]))
      (by simpa [D4.apply, orb2] using horb2 (-1, 0) (by simp [nbrOffsets]))
      (by simpa [D4.apply, orb2] using horb2 (0, 1) (by simp [nbrOffsets]))
  · exact p7_orb3_at_origin S2 hph2 hper2 h00_2 horb2
  · exact p7_orb4_at_origin S2 hph2 hper2 h00_2 horb2
  · exact p7OrbitPI_none_contradiction 4 (by omega) orb5 pi79 p7Orb5_unsat S2 (p7_pi79 S2 hph2 hper2) h00_2 horb2
  · exact p7OrbitPI_none_contradiction 4 (by omega) orb6 pi79 p7Orb6_unsat S2 (p7_pi79 S2 hph2 hper2) h00_2 horb2
  · exact p7OrbitPI_none_contradiction 4 (by omega) orb7 pi79 p7Orb7_unsat S2 (p7_pi79 S2 hph2 hper2) h00_2 horb2
  · exact p7_orb8_at_origin S2 hph2 hper2 h00_2 horb2
  · exact p7_no_ot_d4 (steps 6 S2) (phoenix_steps 6 S2 hph2) (periodic_steps 6 7 S2 hper2) .id 0 0
      (by simpa [D4.apply, orb9] using horb2 (-1, 0) (by simp [nbrOffsets]))
      (by simpa [D4.apply, orb9] using horb2 (0, -1) (by simp [nbrOffsets]))
      (by simpa [D4.apply, orb9] using horb2 (0, 1) (by simp [nbrOffsets]))

private theorem no_p7_phoenix_at_origin (S1 : Config) (hph1 : IsPhoenixOrbit S1)
    (hper1 : IsPeriodic 7 S1) (h00_1 : S1 0 0 = true) : False := by
  have hstep7 : steps 7 S1 0 0 = true := by
    rw [hper1]; exact h00_1
  have hdead6 : steps 6 S1 0 0 = false := by
    cases h : steps 6 S1 0 0
    · rfl
    · have hd := hph1 6 0 0 h
      rw [hstep7] at hd; cases hd
  have h3 : nbrCount (steps 6 S1) 0 0 = 3 := by
    have hs : step (steps 6 S1) 0 0 = true := hstep7
    unfold step at hs
    rw [hdead6] at hs
    simpa using hs
  rw [nbrCount_eq_count8] at h3
  have hclass := d4_orbit_classify_7
    (steps 6 S1 (-1) (-1)) (steps 6 S1 0 (-1)) (steps 6 S1 1 (-1))
    (steps 6 S1 (-1) 0)                         (steps 6 S1 1 0)
    (steps 6 S1 (-1) 1)    (steps 6 S1 0 1)     (steps 6 S1 1 1) (by simpa using h3)
  rcases List.any_eq_true.1 hclass with ⟨g, _, horb_ex⟩
  rcases List.any_eq_true.1 horb_ex with ⟨orb, horb_mem, horb_all⟩
  have h00_2 : actD4 g S1 0 0 = true := by cases g <;> simpa [actD4, D4.apply] using h00_1
  have horb2 : ∀ p ∈ nbrOffsets, steps 6 (actD4 g S1) p.1 p.2 = orb.contains p := by
    intro p hp
    have hmatch := d4_nbr_match (steps 6 S1) 0 0 g orb
      (steps 6 S1 (-1) (-1)) (steps 6 S1 0 (-1)) (steps 6 S1 1 (-1))
      (steps 6 S1 (-1) 0)                         (steps 6 S1 1 0)
      (steps 6 S1 (-1) 1)    (steps 6 S1 0 1)     (steps 6 S1 1 1)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) horb_all p hp
    rw [steps_actD4]
    simpa [actD4] using hmatch
  exact no_p7_phoenix_of_orb (actD4 g S1) (phoenix_actD4 g S1 hph1) (periodic_actD4 g 7 S1 hper1)
    h00_2 orb horb_mem horb2

/-- No period-7 phoenix exists in B3/S23 (covers BOTH finite and infinite configurations!). -/
theorem no_p7_phoenix (S : Config) (hne : Nonempty S) (hph : IsPhoenixOrbit S) :
    ¬ IsPeriodic 7 S := by
  intro hper
  rcases hne with ⟨x0, y0, hlive0⟩
  exact no_p7_phoenix_at_origin (shift x0 y0 S)
    (phoenix_shift x0 y0 S hph) (periodic_shift x0 y0 7 S hper)
    (by simpa [shift] using hlive0)

end PhoenixOdd
