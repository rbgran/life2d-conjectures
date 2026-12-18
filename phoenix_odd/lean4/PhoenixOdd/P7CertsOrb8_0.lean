import PhoenixOdd.P7Tables

namespace PhoenixOdd

open Std.Sat

private def lratP7Orb8_h0 : String := include_str "../certs/p7_orb8_r6_h0.lrat"
private def lratP7Orb8_h1 : String := include_str "../certs/p7_orb8_r6_h1.lrat"

theorem p7Orb8_h0_unsat : (p7OrbitPICNF 6 orb8 (some [false, false, false, false]) pi99).Unsat :=
  verifyLRATStr_sound lratP7Orb8_h0 (p7OrbitPICNF 6 orb8 (some [false, false, false, false]) pi99) (by native_decide)

theorem p7Orb8_h1_unsat : (p7OrbitPICNF 6 orb8 (some [false, false, false, true]) pi99).Unsat :=
  verifyLRATStr_sound lratP7Orb8_h1 (p7OrbitPICNF 6 orb8 (some [false, false, false, true]) pi99) (by native_decide)

end PhoenixOdd
