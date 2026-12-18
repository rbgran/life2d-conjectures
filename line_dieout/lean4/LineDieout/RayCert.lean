/-
  Formal proof that EVERY 1×n line with n ≥ 916 survives forever in B3/S23.
  Uses lineConfig 1024 at t = 488 as a finite light-cone proxy for rayConfig on y - x > 60.
-/
import LineDieout.Certify

namespace LineDieout

def checkRayProxyGen (T : Nat) : Bool :=
  match simSym (initLineGrid 1024 9 492) T with
  | none => false
  | some g =>
    checkFleetOnGrid g 60 (-1) 1 &&
    g.allLive (fun x y => if y - x > 60 then decide (x ≤ 427) else true)

theorem checkRayProxyGen_sound (T : Nat) (hT : T = 488) (hok : checkRayProxyGen T = true) :
    ∀ n : Nat, n ≥ 916 → survives (lineConfig n) := by
  unfold checkRayProxyGen at hok
  cases hsim : simSym (initLineGrid 1024 9 492) T with
  | none => simp [hsim] at hok
  | some g =>
    simp only [hsim, Bool.and_eq_true] at hok
    obtain ⟨hfleet, hxbound⟩ := hok
    have hg_eq : g.toConfig = steps T (lineConfig 1024) := by
      have := simSym_sound _ T g hsim
      rwa [initLineGrid_sound 1024 9 492 (by omega)] at this
    have hagree0 : ∀ x y, x ≤ 1023 → lineConfig 1024 x y = rayConfig x y := by
      intro x y hx; simp only [lineConfig, rayConfig]
      by_cases hy : y = 0
      · by_cases hx0 : 0 ≤ x
        · have hlt : x < (1024 : Int) := by omega
          simp [hy, hx0, hlt]
        · simp [hy, hx0]
      · simp [hy]
    have hagree : ∀ x y, x ≤ 535 → steps T (lineConfig 1024) x y = steps T rayConfig x y := by
      intro x y hx; exact steps_agree_left 1023 hagree0 T x y (by omega)
    have hby_line : ∀ x y, steps T (lineConfig 1024) x y = true → -(T : Int) ≤ y ∧ y ≤ (T : Int) := by
      have h0 : ∀ x y, lineConfig 1024 x y = true → -0 ≤ y ∧ y ≤ 0 := by
        intro x y h; simp [lineConfig] at h; omega
      intro x y h; have := steps_bound_y 0 h0 T x y h; omega
    have hby_ray : ∀ x y, steps T rayConfig x y = true → -(T : Int) ≤ y ∧ y ≤ (T : Int) := by
      have h0 : ∀ x y, rayConfig x y = true → -0 ≤ y ∧ y ≤ 0 := by
        intro x y h; simp [rayConfig] at h; omega
      intro x y h; have := steps_bound_y 0 h0 T x y h; omega
    have heq_above : ∀ x y, y - x > 60 → steps T rayConfig x y = g.toConfig x y := by
      intro x y hd
      rw [hg_eq]
      by_cases hx : x ≤ 535
      · exact (hagree x y hx).symm
      · have hr : steps T rayConfig x y = false := by
          cases hv : steps T rayConfig x y with
          | false => rfl
          | true => have ⟨_, hy⟩ := hby_ray x y hv; omega
        have hl : steps T (lineConfig 1024) x y = false := by
          cases hv : steps T (lineConfig 1024) x y with
          | false => rfl
          | true => have ⟨_, hy⟩ := hby_line x y hv; omega
        rw [hr, hl]
    have hg_fleet : HasEscapingFleet g.toConfig 60 (-1) 1 := checkFleetOnGrid_sound g 60 (-1) 1 hfleet
    have hF_eq : (fun x' y' => decide (y' - x' ≥ 60 + 5) && steps T rayConfig x' y') =
                 (fun x' y' => decide (y' - x' ≥ 60 + 5) && g.toConfig x' y') := by
      funext x' y'
      by_cases hd : y' - x' ≥ 60 + 5
      · have hdec : decide (y' - x' ≥ 60 + 5) = true := decide_eq_true hd
        rw [hdec, heq_above x' y' (by omega)]
      · have hdec : decide (y' - x' ≥ 60 + 5) = false := decide_eq_false hd
        rw [hdec]; rfl
    have hray_fleet : HasEscapingFleet (steps T rayConfig) 60 (-1) 1 := by
      refine ⟨hg_fleet.hspeed, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y h1 h2; rw [heq_above x y h1]; exact hg_fleet.hgap x y h1 h2
      · obtain ⟨x₀, y₀, hd₀, hc₀⟩ := hg_fleet.hnonempty
        exact ⟨x₀, y₀, hd₀, by rw [heq_above x₀ y₀ (by omega)]; exact hc₀⟩
      · rw [hF_eq]; exact hg_fleet.hf1
      · rw [hF_eq]; exact hg_fleet.hf2
      · rw [hF_eq]; exact hg_fleet.hf3
      · intro x y; rw [hF_eq, hg_fleet.hf4 x y]
        by_cases hd : (y - 1) - (x - -1) ≥ 60 + 5
        · have hdec : decide ((y - 1) - (x - -1) ≥ 60 + 5) = true := decide_eq_true hd
          rw [hdec, heq_above (x - -1) (y - 1) (by omega)]
        · have hdec : decide ((y - 1) - (x - -1) ≥ 60 + 5) = false := decide_eq_false hd
          rw [hdec]; rfl
    have hray_x : ∀ x y, y - x > 60 → steps T rayConfig x y = true → x ≤ 427 := by
      intro x y hd hlive
      rw [heq_above x y hd] at hlive
      have := g.allLive_sound _ hxbound x y hlive
      simp [hd] at this; exact this
    exact large_n_survives_gen T 60 916 (by omega) hray_fleet (by intro x y hd hl; have := hray_x x y hd hl; omega)

theorem checkRayProxy_ok : checkRayProxyGen 488 = true := by native_decide

theorem all_ge_916_survive : ∀ n : Nat, n ≥ 916 → survives (lineConfig n) :=
  checkRayProxyGen_sound 488 rfl checkRayProxy_ok

end LineDieout
