import PhoenixOdd.P5Certs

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

private theorem no_p5_corner (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 5 S)
    (h00 : S 0 0 = true) (h10 : S 1 0 = true) (h01 : S 0 1 = true) : False := by
  have hinit : (addClauses CNF.empty
      [[(vid 5 5 0 0 0, true)], [(vid 5 5 1 0 0, true)], [(vid 5 5 0 1 0, true)]]).eval
      (cfgAssign 5 5 S) = true := by
    rw [eval_addClauses]
    simp only [CNF.eval_empty, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
      evalLits, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true]
    rw [cfgAssign_vid 5 5 S 0 0 0 (by omega) (by omega),
        cfgAssign_vid 5 5 S 1 0 0 (by omega) (by omega),
        cfgAssign_vid 5 5 S 0 1 0 (by omega) (by omega)]
    exact ⟨by simpa [steps] using h00, by simpa [steps] using h10, by simpa [steps] using h01⟩
  have hsat : p5HeavyCNF.eval (cfgAssign 5 5 S) = true :=
    addInteriorTransitions_sat 5 5 S hph hper _ hinit
  have hunsat : p5HeavyCNF.eval (cfgAssign 5 5 S) = false := p5HeavyCNF_unsat (cfgAssign 5 5 S)
  rw [hsat] at hunsat
  cases hunsat

/-- Stage 1: No period-5 phoenix (finite or infinite) can contain a heavy 2×2 square at any tick. -/
theorem p5_no_heavy_2x2 (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 5 S) :
    ∀ t x y, ¬ IsHeavy2x2 (steps t S) x y := by
  intro t x y hheavy
  let S1 := shift x y (steps t S)
  have hph1 : IsPhoenixOrbit S1 := phoenix_shift x y _ (phoenix_steps t S hph)
  have hper1 : IsPeriodic 5 S1 := periodic_shift x y 5 _ (periodic_steps t 5 S hper)
  unfold IsHeavy2x2 at hheavy
  have e00 : S1 0 0 = steps t S x y := by simp [S1, shift]
  have e10 : S1 1 0 = steps t S (x + 1) y := by simp [S1, shift, Int.add_comm]
  have e01 : S1 0 1 = steps t S x (y + 1) := by simp [S1, shift, Int.add_comm]
  have e11 : S1 1 1 = steps t S (x + 1) (y + 1) := by simp [S1, shift, Int.add_comm]
  cases h00 : S1 0 0 <;> cases h10 : S1 1 0 <;> cases h01 : S1 0 1 <;> cases h11 : S1 1 1
  all_goals try (rw [← e00, ← e10, ← e01, ← e11, h00, h10, h01, h11] at hheavy; simp at hheavy)
  · -- (1,0), (0,1), (1,1) alive: reflect 180° around (1,1)
    let S2 := actD4 .r180 (shift 1 1 S1)
    exact no_p5_corner S2 (phoenix_actD4 .r180 _ (phoenix_shift 1 1 S1 hph1))
      (periodic_actD4 .r180 5 _ (periodic_shift 1 1 5 S1 hper1))
      (by simpa [S2, actD4, D4.apply, shift] using h11)
      (by simpa [S2, actD4, D4.apply, shift] using h01)
      (by simpa [S2, actD4, D4.apply, shift] using h10)
  · -- (0,0), (0,1), (1,1) alive: reflect y around (0,1)
    let S2 := actD4 .fy (shift 0 1 S1)
    exact no_p5_corner S2 (phoenix_actD4 .fy _ (phoenix_shift 0 1 S1 hph1))
      (periodic_actD4 .fy 5 _ (periodic_shift 0 1 5 S1 hper1))
      (by simpa [S2, actD4, D4.apply, shift] using h01)
      (by simpa [S2, actD4, D4.apply, shift] using h11)
      (by simpa [S2, actD4, D4.apply, shift] using h00)
  · -- (0,0), (1,0), (1,1) alive: reflect x around (1,0)
    let S2 := actD4 .fx (shift 1 0 S1)
    exact no_p5_corner S2 (phoenix_actD4 .fx _ (phoenix_shift 1 0 S1 hph1))
      (periodic_actD4 .fx 5 _ (periodic_shift 1 0 5 S1 hper1))
      (by simpa [S2, actD4, D4.apply, shift] using h10)
      (by simpa [S2, actD4, D4.apply, shift] using h00)
      (by simpa [S2, actD4, D4.apply, shift] using h11)
  · exact no_p5_corner S1 hph1 hper1 h00 h10 h01
  · exact no_p5_corner S1 hph1 hper1 h00 h10 h01

private theorem p5Orbit_contradiction (R : Nat) (hR : R ≥ 1) (orb : List (Int × Int))
    (hunsat : (p5OrbitCNF R orb).Unsat)
    (S : Config) (hph : IsPhoenixOrbit S) (hper : IsPeriodic 5 S)
    (hnh : ∀ t x y, ¬ IsHeavy2x2 (steps t S) x y)
    (h00 : S 0 0 = true)
    (horb : ∀ p ∈ nbrOffsets, steps 4 S p.1 p.2 = orb.contains p) : False := by
  have hinit : (addClauses CNF.empty
      ([[(vid 5 R 0 0 0, true)]] ++ nbrOffsets.map fun (dx, dy) => [(vid 5 R dx dy 4, orb.contains (dx, dy))])).eval
      (cfgAssign 5 R S) = true := by
    rw [eval_addClauses]
    simp only [CNF.eval_empty, Bool.true_and, List.cons_append, List.nil_append,
      List.all_cons, List.all_map, Bool.and_eq_true]
    constructor
    · simp only [evalLits, List.any_cons, List.any_nil, Bool.or_false]
      rw [cfgAssign_vid 5 R S 0 0 0 (by omega) (by omega)]
      simpa [steps] using h00
    · rw [List.all_eq_true]
      intro ⟨dx, dy⟩ hmem
      simp only [Function.comp, evalLits, List.any_cons, List.any_nil, Bool.or_false]
      have hbound : -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 := by
        unfold nbrOffsets at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                         ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [cfgAssign_vid 5 R S dx dy 4 (by omega) (by omega)]
      have hm := horb (dx, dy) hmem
      simpa using hm
  have hsat : (p5OrbitCNF R orb).eval (cfgAssign 5 R S) = true := by
    unfold p5OrbitCNF
    exact addNoHeavyAndTransitions_sat 5 R S hph hper hnh _ hinit
  have hf : (p5OrbitCNF R orb).eval (cfgAssign 5 R S) = false := hunsat (cfgAssign 5 R S)
  rw [hsat] at hf
  cases hf

/-- All 8 elements of D4. -/
private def allD4 : List D4 := [.id, .r90, .r180, .r270, .fx, .fy, .fd1, .fd2]

/-- All 10 canonical D4 orbits of 3 Moore neighbors. -/
private def allOrbits : List (List (Int × Int)) :=
  [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9]

/-- Pure finite Boolean classification using 8-tuples of Bool (0.01s in kernel decide!). -/
private def lookup8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Int × Int → Bool
  | (-1, -1) => b0 | (0, -1) => b1 | (1, -1) => b2
  | (-1,  0) => b3                 | (1,  0) => b4
  | (-1,  1) => b5 | (0,  1) => b6 | (1,  1) => b7
  | _        => false

private def permD4 (g : D4) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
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

private def orbitMasks : List (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  [ (true, false, false, true, false, true, false, false)  -- orb0: (-1,-1),(-1,0),(-1,1)
  , (true, true,  false, true, false, false, false, false) -- orb1: (-1,-1),(-1,0),(0,-1)
  , (true, false, false, true, false, false, true, false)  -- orb2: (-1,-1),(-1,0),(0,1)
  , (true, false, true,  true, false, false, false, false) -- orb3: (-1,-1),(-1,0),(1,-1)
  , (true, false, false, true, true,  false, false, false) -- orb4: (-1,-1),(-1,0),(1,0)
  , (true, false, false, true, false, false, false, true)  -- orb5: (-1,-1),(-1,0),(1,1)
  , (true, false, true,  false, false, true, false, false) -- orb6: (-1,-1),(-1,1),(1,-1)
  , (true, false, false, false, true,  true, false, false) -- orb7: (-1,-1),(-1,1),(1,0)
  , (true, false, false, false, true,  false, true, false) -- orb8: (-1,-1),(0,1),(1,0)
  , (false, true, false, true, false, false, true, false)  -- orb9: (-1,0),(0,-1),(0,1)
  ]

private theorem d4_orbit_classify_fast (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (h3 : count8 b0 b1 b2 b3 b4 b5 b6 b7 = 3) :
    allD4.any (fun g => orbitMasks.contains (permD4 g b0 b1 b2 b3 b4 b5 b6 b7)) = true := by
  revert h3
  revert b0 b1 b2 b3 b4 b5 b6 b7
  decide

private theorem permD4_eq_lookup8 (g : D4) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    let (c0, c1, c2, c3, c4, c5, c6, c7) := permD4 g b0 b1 b2 b3 b4 b5 b6 b7
    (c0 = lookup8 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (-1, -1))) ∧
    (c1 = lookup8 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (0, -1))) ∧
    (c2 = lookup8 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (1, -1))) ∧
    (c3 = lookup8 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (-1, 0))) ∧
    (c4 = lookup8 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (1, 0))) ∧
    (c5 = lookup8 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (-1, 1))) ∧
    (c6 = lookup8 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (0, 1))) ∧
    (c7 = lookup8 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply (1, 1))) := by
  cases g <;> simp [permD4, D4.apply, lookup8]

private theorem d4_orbit_classify (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (h3 : count8 b0 b1 b2 b3 b4 b5 b6 b7 = 3) :
    allD4.any (fun g => allOrbits.any (fun orb =>
      nbrOffsets.all (fun p => lookup8 b0 b1 b2 b3 b4 b5 b6 b7 (g.apply p) == orb.contains p))) = true := by
  have h := d4_orbit_classify_fast b0 b1 b2 b3 b4 b5 b6 b7 h3
  rcases List.any_eq_true.1 h with ⟨g, hg, hmem⟩
  rw [List.any_eq_true]
  refine ⟨g, hg, ?_⟩
  have hmem' := List.contains_iff_mem.1 hmem
  have hp := permD4_eq_lookup8 g b0 b1 b2 b3 b4 b5 b6 b7
  rcases hperm : permD4 g b0 b1 b2 b3 b4 b5 b6 b7 with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  rw [hperm] at hmem' hp
  rcases hp with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  unfold orbitMasks at hmem'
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
  · exact ⟨orb0, by simp [allOrbits], by simp [nbrOffsets, orb0, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb1, by simp [allOrbits], by simp [nbrOffsets, orb1, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb2, by simp [allOrbits], by simp [nbrOffsets, orb2, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb3, by simp [allOrbits], by simp [nbrOffsets, orb3, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb4, by simp [allOrbits], by simp [nbrOffsets, orb4, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb5, by simp [allOrbits], by simp [nbrOffsets, orb5, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb6, by simp [allOrbits], by simp [nbrOffsets, orb6, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb7, by simp [allOrbits], by simp [nbrOffsets, orb7, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb8, by simp [allOrbits], by simp [nbrOffsets, orb8, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩
  · exact ⟨orb9, by simp [allOrbits], by simp [nbrOffsets, orb9, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]⟩

private theorem lookup8_eq (M : Config) (p : Int × Int) (hp : p ∈ nbrOffsets) :
    lookup8 (M (-1) (-1)) (M 0 (-1)) (M 1 (-1)) (M (-1) 0)
            (M 1 0) (M (-1) 1) (M 0 1) (M 1 1) p = M p.1 p.2 := by
  unfold nbrOffsets at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem d4_apply_mem_nbrOffsets (g : D4) (p : Int × Int) (hp : p ∈ nbrOffsets) :
    g.apply p ∈ nbrOffsets := by
  unfold nbrOffsets at hp ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
  cases g <;> rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Theorem (No Period-5 Phoenix, Finite or Infinite):
    There is no nonempty configuration S : ℤ² → Bool (finite or infinite) in B3/S23
    that forms a period-5 phoenix oscillator. -/
theorem no_p5_phoenix (S : Config) (hne : Nonempty S) (hph : IsPhoenixOrbit S) :
    ¬ IsPeriodic 5 S := by
  intro hper
  obtain ⟨x0, y0, hlive⟩ := hne
  let S0 := shift x0 y0 S
  have h00 : S0 0 0 = true := by dsimp only [S0, shift]; simpa using hlive
  have hph0 : IsPhoenixOrbit S0 := phoenix_shift x0 y0 S hph
  have hper0 : IsPeriodic 5 S0 := periodic_shift x0 y0 5 S hper
  -- Since S0 0 0 = true and steps 5 S0 = S0, (0, 0) must be dead at t = 4 and have 3 neighbors at t = 4
  have hdead4 : steps 4 S0 0 0 = false := by
    cases h4 : steps 4 S0 0 0
    · rfl
    · have h5 := hph0 4 0 0 h4
      rw [hper0, h00] at h5
      cases h5
  have h5true : step (steps 4 S0) 0 0 = true := by
    have : steps 5 S0 = S0 := hper0
    simpa [steps] using (congrFun (congrFun this 0) 0).trans h00
  have hcnt3 : nbrCount (steps 4 S0) 0 0 = 3 := by
    change (let c := nbrCount (steps 4 S0) 0 0; c == 3 || (steps 4 S0 0 0 && c == 2)) = true at h5true
    rw [hdead4] at h5true
    simpa using h5true
  rw [nbrCount_eq_count8] at hcnt3
  have e0m1 : (0 : Int) - 1 = -1 := rfl
  have e0p1 : (0 : Int) + 1 = 1 := rfl
  simp only [e0m1, e0p1] at hcnt3
  have hcls := d4_orbit_classify
    (steps 4 S0 (-1) (-1)) (steps 4 S0 0 (-1)) (steps 4 S0 1 (-1)) (steps 4 S0 (-1) 0)
    (steps 4 S0 1 0) (steps 4 S0 (-1) 1) (steps 4 S0 0 1) (steps 4 S0 1 1) hcnt3
  rcases List.any_eq_true.1 hcls with ⟨g, _, horb_any⟩
  rcases List.any_eq_true.1 horb_any with ⟨orb, horb_mem, hall⟩
  let Sg := actD4 g S0
  have hphg : IsPhoenixOrbit Sg := phoenix_actD4 g S0 hph0
  have hperg : IsPeriodic 5 Sg := periodic_actD4 g 5 S0 hper0
  have hnhg : ∀ t x y, ¬ IsHeavy2x2 (steps t Sg) x y := p5_no_heavy_2x2 Sg hphg hperg
  have hg00 : Sg 0 0 = true := by
    cases g <;> simpa [Sg, actD4, D4.apply] using h00
  have hg_orb : ∀ p ∈ nbrOffsets, steps 4 Sg p.1 p.2 = orb.contains p := by
    intro p hp
    have h1 := beq_iff_eq.1 (List.all_eq_true.1 hall p hp)
    rw [lookup8_eq (steps 4 S0) (g.apply p) (d4_apply_mem_nbrOffsets g p hp)] at h1
    rw [steps_actD4]
    exact h1
  unfold allOrbits at horb_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at horb_mem
  rcases horb_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p5Orbit_contradiction 5 (by omega) orb0 p5Orb0_unsat Sg hphg hperg hnhg hg00 hg_orb
  · -- orb1 = [(-1,-1), (-1,0), (0,-1)] is directly a heavy 2×2 square at (-1, -1) at t = 4!
    apply hnhg 4 (-1) (-1)
    unfold IsHeavy2x2
    have a1 : steps 4 Sg (-1) (-1) = true := by simpa [orb1] using hg_orb (-1, -1) (by decide)
    have a2 : steps 4 Sg (-1 + 1) (-1) = true := by simpa [orb1] using hg_orb (0, -1) (by decide)
    have a3 : steps 4 Sg (-1) (-1 + 1) = true := by simpa [orb1] using hg_orb (-1, 0) (by decide)
    rw [a1, a2, a3]; simp
  · exact p5Orbit_contradiction 5 (by omega) orb2 p5Orb2_unsat Sg hphg hperg hnhg hg00 hg_orb
  · exact p5Orbit_contradiction 5 (by omega) orb3 p5Orb3_unsat Sg hphg hperg hnhg hg00 hg_orb
  · exact p5Orbit_contradiction 6 (by omega) orb4 p5Orb4_unsat Sg hphg hperg hnhg hg00 hg_orb
  · exact p5Orbit_contradiction 6 (by omega) orb5 p5Orb5_unsat Sg hphg hperg hnhg hg00 hg_orb
  · exact p5Orbit_contradiction 6 (by omega) orb6 p5Orb6_unsat Sg hphg hperg hnhg hg00 hg_orb
  · exact p5Orbit_contradiction 6 (by omega) orb7 p5Orb7_unsat Sg hphg hperg hnhg hg00 hg_orb
  · exact p5Orbit_contradiction 5 (by omega) orb8 p5Orb8_unsat Sg hphg hperg hnhg hg00 hg_orb
  · exact p5Orbit_contradiction 5 (by omega) orb9 p5Orb9_unsat Sg hphg hperg hnhg hg00 hg_orb

end PhoenixOdd
