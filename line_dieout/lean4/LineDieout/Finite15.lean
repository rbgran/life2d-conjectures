import LineDieout.BatchCert

namespace LineDieout

def certs_Finite15 : List CertKind := [
  .fleet 2 438 492 (61) (-1) (1),
  .fleet 2 444 492 (61) (-1) (1),
  .fleet 2 439 492 (61) (-1) (1),
  .fleet 2 441 492 (61) (-1) (1),
  .fleet 2 440 492 (61) (-1) (1),
  .fleet 2 443 492 (61) (-1) (1),
  .fleet 2 441 492 (61) (-1) (1),
  .fleet 2 447 492 (61) (-1) (1),
  .fleet 2 445 492 (61) (-1) (1),
  .fleet 2 448 492 (61) (-1) (1),
  .fleet 2 443 492 (61) (-1) (1),
  .fleet 2 445 492 (61) (-1) (1),
  .fleet 2 444 492 (61) (-1) (1),
  .fleet 2 447 492 (61) (-1) (1),
  .fleet 2 445 492 (61) (-1) (1),
  .fleet 2 450 492 (61) (-1) (1),
  .fleet 2 446 492 (61) (-1) (1),
  .fleet 2 450 492 (61) (-1) (1),
  .fleet 2 447 492 (61) (-1) (1),
  .fleet 2 449 492 (61) (-1) (1),
  .fleet 2 448 492 (61) (-1) (1),
  .fleet 2 451 492 (61) (-1) (1),
  .fleet 2 449 492 (61) (-1) (1),
  .fleet 2 454 492 (61) (-1) (1),
  .fleet 2 452 492 (61) (-1) (1)
]

theorem ok_Finite15 : checkRange 872 certs_Finite15 = true := by native_decide

theorem range_Finite15 : ∀ n : Nat, 872 ≤ n → n ≤ 896 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 872 certs_Finite15 ok_Finite15 n h1 (by simp [certs_Finite15]; omega)

end LineDieout
