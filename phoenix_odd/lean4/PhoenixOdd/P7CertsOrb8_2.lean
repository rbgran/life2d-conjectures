import PhoenixOdd.P7Tables

namespace PhoenixOdd

open Std.Sat

private def lratP7Orb8_h4 : String := include_str "../certs/p7_orb8_r6_h4.lrat"
private def lratP7Orb8_h5 : String := include_str "../certs/p7_orb8_r6_h5.lrat"

theorem p7Orb8_h4_unsat : (p7OrbitPICNF 6 orb8 (some [false, true, false, true]) pi99).Unsat :=
  verifyLRATStr_sound lratP7Orb8_h4 (p7OrbitPICNF 6 orb8 (some [false, true, false, true]) pi99) (by native_decide)

theorem p7Orb8_h5_unsat : (p7OrbitPICNF 6 orb8 (some [true, false, false, false]) pi99).Unsat :=
  verifyLRATStr_sound lratP7Orb8_h5 (p7OrbitPICNF 6 orb8 (some [true, false, false, false]) pi99) (by native_decide)

end PhoenixOdd
