import LineDieout.BatchCert

namespace LineDieout

def certs_Finite10 : List CertKind := [
  .fleet 2 365 492 (61) (-1) (1),
  .fleet 2 371 492 (61) (-1) (1),
  .fleet 2 382 492 (61) (-1) (1),
  .fleet 2 370 492 (61) (-1) (1),
  .fleet 2 367 492 (61) (-1) (1),
  .fleet 2 369 492 (61) (-1) (1),
  .fleet 2 368 492 (61) (-1) (1),
  .fleet 2 371 492 (61) (-1) (1),
  .fleet 2 369 492 (61) (-1) (1),
  .fleet 2 374 492 (61) (-1) (1),
  .fleet 2 372 492 (61) (-1) (1),
  .fleet 2 371 492 (61) (-1) (1),
  .fleet 2 375 492 (61) (-1) (1),
  .fleet 2 373 492 (61) (-1) (1),
  .fleet 2 372 492 (61) (-1) (1),
  .fleet 2 375 492 (61) (-1) (1),
  .fleet 2 373 492 (61) (-1) (1),
  .fleet 2 378 492 (61) (-1) (1),
  .fleet 2 374 492 (61) (-1) (1),
  .fleet 2 388 492 (61) (-1) (1),
  .fleet 2 375 492 (61) (-1) (1),
  .fleet 2 377 492 (61) (-1) (1),
  .fleet 2 376 492 (61) (-1) (1),
  .fleet 2 391 492 (61) (-1) (1),
  .fleet 2 377 492 (61) (-1) (1),
  .fleet 2 384 492 (61) (-1) (1),
  .fleet 2 382 492 (61) (-1) (1),
  .fleet 2 384 492 (61) (-1) (1),
  .fleet 2 380 492 (61) (-1) (1),
  .fleet 2 386 492 (61) (-1) (1),
  .fleet 2 386 492 (61) (-1) (1),
  .fleet 2 383 492 (61) (-1) (1),
  .fleet 2 381 492 (61) (-1) (1)
]

theorem ok_Finite10 : checkRange 726 certs_Finite10 = true := by native_decide

theorem range_Finite10 : ∀ n : Nat, 726 ≤ n → n ≤ 758 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 726 certs_Finite10 ok_Finite10 n h1 (by simp [certs_Finite10]; omega)

end LineDieout
