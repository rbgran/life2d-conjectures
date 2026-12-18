import PhoenixOdd.CNFBridge

namespace PhoenixOdd

open Std.Sat

/-- CNF for period-5 phoenix with a heavy 2×2 square at (0,0),(1,0),(0,1) at t = 0. -/
def p5HeavyCNF : CNF Nat :=
  addInteriorTransitions 5 5
    (addClauses CNF.empty [[(vid 5 5 0 0 0, true)], [(vid 5 5 1 0 0, true)], [(vid 5 5 0 1 0, true)]])

/-- CNF for period-5 phoenix without heavy 2×2 squares, (0,0,0) alive, and t=4 neighbors matching orb. -/
def p5OrbitCNF (R : Nat) (orb : List (Int × Int)) : CNF Nat :=
  let unit0 : List (List (Nat × Bool)) := [[(vid 5 R 0 0 0, true)]]
  let unitNbrs : List (List (Nat × Bool)) :=
    nbrOffsets.map fun (dx, dy) => [(vid 5 R dx dy 4, orb.contains (dx, dy))]
  addNoHeavyAndTransitions 5 R (addClauses CNF.empty (unit0 ++ unitNbrs))

def orb0 : List (Int × Int) := [(-1, -1), (-1, 0), (-1, 1)]
def orb1 : List (Int × Int) := [(-1, -1), (-1, 0), (0, -1)]
def orb2 : List (Int × Int) := [(-1, -1), (-1, 0), (0, 1)]
def orb3 : List (Int × Int) := [(-1, -1), (-1, 0), (1, -1)]
def orb4 : List (Int × Int) := [(-1, -1), (-1, 0), (1, 0)]
def orb5 : List (Int × Int) := [(-1, -1), (-1, 0), (1, 1)]
def orb6 : List (Int × Int) := [(-1, -1), (-1, 1), (1, -1)]
def orb7 : List (Int × Int) := [(-1, -1), (-1, 1), (1, 0)]
def orb8 : List (Int × Int) := [(-1, -1), (0, 1), (1, 0)]
def orb9 : List (Int × Int) := [(-1, 0), (0, -1), (0, 1)]

private def lratHeavy : String := include_str "../certs/p5_heavy_r5.lrat"
private def lratOrb0  : String := include_str "../certs/p5_orb0_r5.lrat"
private def lratOrb2  : String := include_str "../certs/p5_orb2_r5.lrat"
private def lratOrb3  : String := include_str "../certs/p5_orb3_r5.lrat"
private def lratOrb4  : String := include_str "../certs/p5_orb4_r6.lrat"
private def lratOrb5  : String := include_str "../certs/p5_orb5_r6.lrat"
private def lratOrb6  : String := include_str "../certs/p5_orb6_r6.lrat"
private def lratOrb7  : String := include_str "../certs/p5_orb7_r6.lrat"
private def lratOrb8  : String := include_str "../certs/p5_orb8_r5.lrat"
private def lratOrb9  : String := include_str "../certs/p5_orb9_r5.lrat"

theorem p5HeavyCNF_unsat : p5HeavyCNF.Unsat :=
  verifyLRATStr_sound lratHeavy p5HeavyCNF (by native_decide)

theorem p5Orb0_unsat : (p5OrbitCNF 5 orb0).Unsat :=
  verifyLRATStr_sound lratOrb0 (p5OrbitCNF 5 orb0) (by native_decide)

theorem p5Orb2_unsat : (p5OrbitCNF 5 orb2).Unsat :=
  verifyLRATStr_sound lratOrb2 (p5OrbitCNF 5 orb2) (by native_decide)

theorem p5Orb3_unsat : (p5OrbitCNF 5 orb3).Unsat :=
  verifyLRATStr_sound lratOrb3 (p5OrbitCNF 5 orb3) (by native_decide)

theorem p5Orb4_unsat : (p5OrbitCNF 6 orb4).Unsat :=
  verifyLRATStr_sound lratOrb4 (p5OrbitCNF 6 orb4) (by native_decide)

theorem p5Orb5_unsat : (p5OrbitCNF 6 orb5).Unsat :=
  verifyLRATStr_sound lratOrb5 (p5OrbitCNF 6 orb5) (by native_decide)

theorem p5Orb6_unsat : (p5OrbitCNF 6 orb6).Unsat :=
  verifyLRATStr_sound lratOrb6 (p5OrbitCNF 6 orb6) (by native_decide)

theorem p5Orb7_unsat : (p5OrbitCNF 6 orb7).Unsat :=
  verifyLRATStr_sound lratOrb7 (p5OrbitCNF 6 orb7) (by native_decide)

theorem p5Orb8_unsat : (p5OrbitCNF 5 orb8).Unsat :=
  verifyLRATStr_sound lratOrb8 (p5OrbitCNF 5 orb8) (by native_decide)

theorem p5Orb9_unsat : (p5OrbitCNF 5 orb9).Unsat :=
  verifyLRATStr_sound lratOrb9 (p5OrbitCNF 5 orb9) (by native_decide)

end PhoenixOdd
