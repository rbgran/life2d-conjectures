import PhoenixOdd.CNFBridge

namespace PhoenixOdd

open Std.Sat

/-- Exact CNF for a period-3 phoenix on [-5, 5]^2 with (0, 0) alive at t = 0. -/
def p3CNF : CNF Nat :=
  addInteriorTransitions 3 5 (addClauses CNF.empty [[(vid 3 5 0 0 0, true)]])

private def p3LRAT : String :=
  include_str "../certs/p3_r5.lrat"

private theorem p3CNF_unsat : p3CNF.Unsat :=
  verifyLRATStr_sound p3LRAT p3CNF (by native_decide)

/-- Theorem (No Period-3 Phoenix, Finite or Infinite):
    There is no nonempty configuration S : ℤ² → Bool (finite or infinite) in B3/S23
    that forms a period-3 phoenix oscillator. -/
theorem no_p3_phoenix (S : Config) (hne : Nonempty S) (hph : IsPhoenixOrbit S) :
    ¬ IsPeriodic 3 S := by
  intro hper
  obtain ⟨x0, y0, hlive⟩ := hne
  let S' := shift x0 y0 S
  have h00 : S' 0 0 = true := by
    dsimp only [S', shift]
    simpa using hlive
  have hph' : IsPhoenixOrbit S' := phoenix_shift x0 y0 S hph
  have hper' : IsPeriodic 3 S' := periodic_shift x0 y0 3 S hper
  have hinit : (addClauses CNF.empty [[(vid 3 5 0 0 0, true)]]).eval (cfgAssign 3 5 S') = true := by
    rw [eval_addClauses]
    simp only [CNF.eval_empty, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
      evalLits, List.any_cons, List.any_nil, Bool.or_false]
    rw [cfgAssign_vid 3 5 S' 0 0 0 (by omega) (by omega)]
    simpa [steps] using h00
  have hsat : p3CNF.eval (cfgAssign 3 5 S') = true :=
    addInteriorTransitions_sat 3 5 S' hph' hper' _ hinit
  have hunsat : p3CNF.eval (cfgAssign 3 5 S') = false := p3CNF_unsat (cfgAssign 3 5 S')
  rw [hsat] at hunsat
  cases hunsat

end PhoenixOdd
