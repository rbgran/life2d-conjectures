import PhoenixOdd.P7Tables

namespace PhoenixOdd

open Std.Sat

private def lratP7Orb3_h0 : String := include_str "../certs/p7_orb3_r6_h0.lrat"
private def lratP7Orb3_h1 : String := include_str "../certs/p7_orb3_r6_h1.lrat"

theorem p7Orb3_h0_unsat : (p7OrbitPICNF 6 orb3 (some [false, false, false, false]) pi95).Unsat :=
  verifyLRATStr_sound lratP7Orb3_h0 (p7OrbitPICNF 6 orb3 (some [false, false, false, false]) pi95) (by native_decide)

theorem p7Orb3_h1_unsat : (p7OrbitPICNF 6 orb3 (some [false, false, false, true]) pi95).Unsat :=
  verifyLRATStr_sound lratP7Orb3_h1 (p7OrbitPICNF 6 orb3 (some [false, false, false, true]) pi95) (by native_decide)

end PhoenixOdd
