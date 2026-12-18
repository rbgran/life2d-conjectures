import PhoenixOdd.P7Tables

namespace PhoenixOdd

open Std.Sat

private def lratP7Orb3_h2 : String := include_str "../certs/p7_orb3_r6_h2.lrat"
private def lratP7Orb3_h3 : String := include_str "../certs/p7_orb3_r6_h3.lrat"

theorem p7Orb3_h2_unsat : (p7OrbitPICNF 6 orb3 (some [false, false, true, false]) pi95).Unsat :=
  verifyLRATStr_sound lratP7Orb3_h2 (p7OrbitPICNF 6 orb3 (some [false, false, true, false]) pi95) (by native_decide)

theorem p7Orb3_h3_unsat : (p7OrbitPICNF 6 orb3 (some [false, true, false, false]) pi95).Unsat :=
  verifyLRATStr_sound lratP7Orb3_h3 (p7OrbitPICNF 6 orb3 (some [false, true, false, false]) pi95) (by native_decide)

end PhoenixOdd
