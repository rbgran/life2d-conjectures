import PhoenixOdd.P7Tables

namespace PhoenixOdd

open Std.Sat

private def lratP7Orb8_h2 : String := include_str "../certs/p7_orb8_r6_h2.lrat"
private def lratP7Orb8_h3 : String := include_str "../certs/p7_orb8_r6_h3.lrat"

theorem p7Orb8_h2_unsat : (p7OrbitPICNF 6 orb8 (some [false, false, true, false]) pi99).Unsat :=
  verifyLRATStr_sound lratP7Orb8_h2 (p7OrbitPICNF 6 orb8 (some [false, false, true, false]) pi99) (by native_decide)

theorem p7Orb8_h3_unsat : (p7OrbitPICNF 6 orb8 (some [false, true, false, false]) pi99).Unsat :=
  verifyLRATStr_sound lratP7Orb8_h3 (p7OrbitPICNF 6 orb8 (some [false, true, false, false]) pi99) (by native_decide)

end PhoenixOdd
