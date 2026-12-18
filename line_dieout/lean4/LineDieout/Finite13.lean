import LineDieout.BatchCert

namespace LineDieout

def certs_Finite13 : List CertKind := [
  .fleet 2 418 492 (61) (-1) (1),
  .fleet 2 418 492 (61) (-1) (1),
  .fleet 2 415 492 (61) (-1) (1),
  .fleet 2 413 492 (61) (-1) (1),
  .fleet 2 418 492 (61) (-1) (1),
  .fleet 2 425 492 (61) (-1) (1),
  .fleet 2 418 492 (61) (-1) (1),
  .fleet 2 415 492 (61) (-1) (1),
  .fleet 2 417 492 (61) (-1) (1),
  .fleet 2 416 492 (61) (-1) (1),
  .fleet 2 419 492 (61) (-1) (1),
  .fleet 2 417 492 (61) (-1) (1),
  .fleet 2 423 492 (61) (-1) (1),
  .fleet 2 420 492 (61) (-1) (1),
  .fleet 2 419 492 (61) (-1) (1),
  .fleet 2 420 492 (61) (-1) (1),
  .fleet 2 421 492 (61) (-1) (1),
  .fleet 2 420 492 (61) (-1) (1),
  .fleet 2 423 492 (61) (-1) (1),
  .fleet 2 421 492 (61) (-1) (1),
  .fleet 2 426 492 (61) (-1) (1),
  .fleet 2 422 492 (61) (-1) (1),
  .fleet 2 431 492 (61) (-1) (1),
  .fleet 2 423 492 (61) (-1) (1),
  .fleet 2 425 492 (61) (-1) (1),
  .fleet 2 424 492 (61) (-1) (1),
  .fleet 2 428 492 (61) (-1) (1)
]

theorem ok_Finite13 : checkRange 819 certs_Finite13 = true := by native_decide

theorem range_Finite13 : ∀ n : Nat, 819 ≤ n → n ≤ 845 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 819 certs_Finite13 ok_Finite13 n h1 (by simp [certs_Finite13]; omega)

end LineDieout
