import PhoenixOdd.P7Tables

namespace PhoenixOdd

open Std.Sat

private def lratP7Orb8_h6 : String := include_str "../certs/p7_orb8_r6_h6.lrat"
private def lratP7Orb8_h7 : String := include_str "../certs/p7_orb8_r6_h7.lrat"

theorem p7Orb8_h6_unsat : (p7OrbitPICNF 6 orb8 (some [true, false, false, true]) pi99).Unsat :=
  verifyLRATStr_sound lratP7Orb8_h6 (p7OrbitPICNF 6 orb8 (some [true, false, false, true]) pi99) (by native_decide)

theorem p7Orb8_h7_unsat : (p7OrbitPICNF 6 orb8 (some [true, false, true, false]) pi99).Unsat :=
  verifyLRATStr_sound lratP7Orb8_h7 (p7OrbitPICNF 6 orb8 (some [true, false, true, false]) pi99) (by native_decide)

end PhoenixOdd
