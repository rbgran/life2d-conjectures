import PhoenixOdd.P7Tables

namespace PhoenixOdd

open Std.Sat

private def lratP7Orb3_h4 : String := include_str "../certs/p7_orb3_r6_h4.lrat"
private def lratP7Orb3_h5 : String := include_str "../certs/p7_orb3_r6_h5.lrat"

theorem p7Orb3_h4_unsat : (p7OrbitPICNF 6 orb3 (some [false, true, false, true]) pi95).Unsat :=
  verifyLRATStr_sound lratP7Orb3_h4 (p7OrbitPICNF 6 orb3 (some [false, true, false, true]) pi95) (by native_decide)

theorem p7Orb3_h5_unsat : (p7OrbitPICNF 6 orb3 (some [true, false, false, false]) pi95).Unsat :=
  verifyLRATStr_sound lratP7Orb3_h5 (p7OrbitPICNF 6 orb3 (some [true, false, false, false]) pi95) (by native_decide)

end PhoenixOdd
