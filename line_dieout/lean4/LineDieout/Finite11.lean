import LineDieout.BatchCert

namespace LineDieout

def certs_Finite11 : List CertKind := [
  .fleet 2 386 492 (61) (-1) (1),
  .fleet 2 398 492 (61) (-1) (1),
  .fleet 2 387 492 (61) (-1) (1),
  .fleet 2 387 492 (61) (-1) (1),
  .fleet 2 385 492 (61) (-1) (1),
  .fleet 2 384 492 (61) (-1) (1),
  .fleet 2 387 492 (61) (-1) (1),
  .fleet 2 385 492 (61) (-1) (1),
  .fleet 2 399 492 (61) (-1) (1),
  .fleet 2 388 492 (61) (-1) (1),
  .fleet 2 387 492 (61) (-1) (1),
  .fleet 2 390 492 (61) (-1) (1),
  .fleet 2 389 492 (61) (-1) (1),
  .fleet 2 388 492 (61) (-1) (1),
  .fleet 2 395 492 (61) (-1) (1),
  .fleet 2 389 492 (61) (-1) (1),
  .fleet 2 394 492 (61) (-1) (1),
  .fleet 2 390 492 (61) (-1) (1),
  .fleet 2 404 492 (61) (-1) (1),
  .fleet 2 391 492 (61) (-1) (1),
  .fleet 2 393 492 (61) (-1) (1),
  .fleet 2 392 492 (61) (-1) (1),
  .fleet 2 401 492 (61) (-1) (1),
  .fleet 2 393 492 (61) (-1) (1),
  .fleet 2 400 492 (61) (-1) (1),
  .fleet 2 398 492 (61) (-1) (1),
  .fleet 2 400 492 (61) (-1) (1),
  .fleet 2 396 492 (61) (-1) (1),
  .fleet 2 402 492 (61) (-1) (1),
  .fleet 2 402 492 (61) (-1) (1),
  .fleet 2 399 492 (61) (-1) (1)
]

theorem ok_Finite11 : checkRange 759 certs_Finite11 = true := by native_decide

theorem range_Finite11 : ∀ n : Nat, 759 ≤ n → n ≤ 789 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 759 certs_Finite11 ok_Finite11 n h1 (by simp [certs_Finite11]; omega)

end LineDieout
