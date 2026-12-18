import PhoenixOdd.P7Tables

namespace PhoenixOdd

open Std.Sat

private def lratP7Heavy : String := include_str "../certs/p7_heavy_r5.lrat"
private def lratP7Line  : String := include_str "../certs/p7_line_r3.lrat"
private def lratP7KD    : String := include_str "../certs/p7_kd_r3.lrat"
private def lratP7OT    : String := include_str "../certs/p7_ot_r3.lrat"
private def lratP7X5    : String := include_str "../certs/p7_x5_r3.lrat"
private def lratP7Orb4  : String := include_str "../certs/p7_orb4_r5.lrat"
private def lratP7Orb5  : String := include_str "../certs/p7_orb5_r4.lrat"
private def lratP7Orb6  : String := include_str "../certs/p7_orb6_r4.lrat"
private def lratP7Orb7  : String := include_str "../certs/p7_orb7_r4.lrat"

theorem p7HeavyCNF_unsat : p7HeavyCNF.Unsat :=
  verifyLRATStr_sound lratP7Heavy p7HeavyCNF (by native_decide)

theorem p7LineCNF_unsat : (p7MotifCNF [(0, -1), (0, 0), (0, 1)]).Unsat :=
  verifyLRATStr_sound lratP7Line (p7MotifCNF [(0, -1), (0, 0), (0, 1)]) (by native_decide)

theorem p7KDCNF_unsat : (p7MotifCNF [(0, 0), (0, 1), (1, 2)]).Unsat :=
  verifyLRATStr_sound lratP7KD (p7MotifCNF [(0, 0), (0, 1), (1, 2)]) (by native_decide)

theorem p7OTCNF_unsat : (p7MotifCNF [(-1, 0), (0, -1), (0, 1)]).Unsat :=
  verifyLRATStr_sound lratP7OT (p7MotifCNF [(-1, 0), (0, -1), (0, 1)]) (by native_decide)

theorem p7X5CNF_unsat : (p7MotifCNF [(0, 0), (-1, -1), (-1, 1), (1, -1), (1, 1)]).Unsat :=
  verifyLRATStr_sound lratP7X5 (p7MotifCNF [(0, 0), (-1, -1), (-1, 1), (1, -1), (1, 1)]) (by native_decide)

theorem p7Orb4_unsat : (p7OrbitPICNF 5 orb4 none pi87).Unsat :=
  verifyLRATStr_sound lratP7Orb4 (p7OrbitPICNF 5 orb4 none pi87) (by native_decide)

theorem p7Orb5_unsat : (p7OrbitPICNF 4 orb5 none pi79).Unsat :=
  verifyLRATStr_sound lratP7Orb5 (p7OrbitPICNF 4 orb5 none pi79) (by native_decide)

theorem p7Orb6_unsat : (p7OrbitPICNF 4 orb6 none pi79).Unsat :=
  verifyLRATStr_sound lratP7Orb6 (p7OrbitPICNF 4 orb6 none pi79) (by native_decide)

theorem p7Orb7_unsat : (p7OrbitPICNF 4 orb7 none pi79).Unsat :=
  verifyLRATStr_sound lratP7Orb7 (p7OrbitPICNF 4 orb7 none pi79) (by native_decide)

end PhoenixOdd
