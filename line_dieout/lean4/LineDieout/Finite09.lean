import LineDieout.BatchCert

namespace LineDieout

def certs_Finite09 : List CertKind := [
  .fleet 2 354 492 (61) (-1) (1),
  .fleet 2 354 492 (61) (-1) (1),
  .fleet 2 351 492 (61) (-1) (1),
  .fleet 2 349 492 (61) (-1) (1),
  .fleet 2 354 492 (61) (-1) (1),
  .fleet 2 366 492 (61) (-1) (1),
  .fleet 2 363 492 (61) (-1) (1),
  .fleet 2 363 492 (61) (-1) (1),
  .fleet 2 353 492 (61) (-1) (1),
  .fleet 2 352 492 (61) (-1) (1),
  .fleet 2 355 492 (61) (-1) (1),
  .fleet 2 353 492 (61) (-1) (1),
  .fleet 2 371 492 (61) (-1) (1),
  .fleet 2 356 492 (61) (-1) (1),
  .fleet 2 355 492 (61) (-1) (1),
  .fleet 2 359 492 (61) (-1) (1),
  .fleet 2 357 492 (61) (-1) (1),
  .fleet 2 356 492 (61) (-1) (1),
  .fleet 2 373 492 (61) (-1) (1),
  .fleet 2 357 492 (61) (-1) (1),
  .fleet 2 362 492 (61) (-1) (1),
  .fleet 2 358 492 (61) (-1) (1),
  .fleet 2 372 492 (61) (-1) (1),
  .fleet 2 359 492 (61) (-1) (1),
  .fleet 2 361 492 (61) (-1) (1),
  .fleet 2 360 492 (61) (-1) (1),
  .fleet 2 375 492 (61) (-1) (1),
  .fleet 2 361 492 (61) (-1) (1),
  .fleet 2 368 492 (61) (-1) (1),
  .fleet 2 366 492 (61) (-1) (1),
  .fleet 2 368 492 (61) (-1) (1),
  .fleet 2 364 492 (61) (-1) (1),
  .fleet 2 370 492 (61) (-1) (1),
  .fleet 2 370 492 (61) (-1) (1),
  .fleet 2 367 492 (61) (-1) (1)
]

theorem ok_Finite09 : checkRange 691 certs_Finite09 = true := by native_decide

theorem range_Finite09 : ∀ n : Nat, 691 ≤ n → n ≤ 725 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 691 certs_Finite09 ok_Finite09 n h1 (by simp [certs_Finite09]; omega)

end LineDieout
