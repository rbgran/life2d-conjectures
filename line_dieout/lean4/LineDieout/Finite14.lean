import LineDieout.BatchCert

namespace LineDieout

def certs_Finite14 : List CertKind := [
  .fleet 2 425 492 (61) (-1) (1),
  .fleet 2 432 492 (61) (-1) (1),
  .fleet 2 430 492 (61) (-1) (1),
  .fleet 2 432 492 (61) (-1) (1),
  .fleet 2 427 492 (61) (-1) (1),
  .fleet 2 433 492 (61) (-1) (1),
  .fleet 2 433 492 (61) (-1) (1),
  .fleet 2 431 492 (61) (-1) (1),
  .fleet 2 429 492 (61) (-1) (1),
  .fleet 2 434 492 (61) (-1) (1),
  .fleet 2 434 492 (61) (-1) (1),
  .fleet 2 434 492 (61) (-1) (1),
  .fleet 2 431 492 (61) (-1) (1),
  .fleet 2 433 492 (61) (-1) (1),
  .fleet 2 432 492 (61) (-1) (1),
  .fleet 2 435 492 (61) (-1) (1),
  .fleet 2 433 492 (61) (-1) (1),
  .fleet 2 438 492 (61) (-1) (1),
  .fleet 2 436 492 (61) (-1) (1),
  .fleet 2 435 492 (61) (-1) (1),
  .fleet 2 435 492 (61) (-1) (1),
  .fleet 2 437 492 (61) (-1) (1),
  .fleet 2 436 492 (61) (-1) (1),
  .fleet 2 439 492 (61) (-1) (1),
  .fleet 2 437 492 (61) (-1) (1),
  .fleet 2 442 492 (61) (-1) (1)
]

theorem ok_Finite14 : checkRange 846 certs_Finite14 = true := by native_decide

theorem range_Finite14 : ∀ n : Nat, 846 ≤ n → n ≤ 871 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 846 certs_Finite14 ok_Finite14 n h1 (by simp [certs_Finite14]; omega)

end LineDieout
