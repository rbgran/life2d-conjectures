import LineDieout.BatchCert

namespace LineDieout

def certs_Finite16 : List CertKind := [
  .fleet 2 451 492 (61) (-1) (1),
  .fleet 2 451 492 (61) (-1) (1),
  .fleet 2 453 492 (61) (-1) (1),
  .fleet 2 452 492 (61) (-1) (1),
  .fleet 2 455 492 (61) (-1) (1),
  .fleet 2 453 492 (61) (-1) (1),
  .fleet 2 458 492 (61) (-1) (1),
  .fleet 2 454 492 (61) (-1) (1),
  .fleet 2 458 492 (61) (-1) (1),
  .fleet 2 455 492 (61) (-1) (1),
  .fleet 2 457 492 (61) (-1) (1),
  .fleet 2 456 492 (61) (-1) (1),
  .fleet 2 459 492 (61) (-1) (1),
  .fleet 2 457 492 (61) (-1) (1),
  .fleet 2 462 492 (61) (-1) (1),
  .fleet 2 460 492 (61) (-1) (1),
  .fleet 2 460 492 (61) (-1) (1),
  .fleet 2 459 492 (61) (-1) (1),
  .fleet 2 461 492 (61) (-1) (1)
]

theorem ok_Finite16 : checkRange 897 certs_Finite16 = true := by native_decide

theorem range_Finite16 : ∀ n : Nat, 897 ≤ n → n ≤ 915 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 897 certs_Finite16 ok_Finite16 n h1 (by simp [certs_Finite16]; omega)

end LineDieout
