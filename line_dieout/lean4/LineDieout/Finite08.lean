import LineDieout.BatchCert

namespace LineDieout

def certs_Finite08 : List CertKind := [
  .fleet 2 343 492 (61) (-1) (1),
  .fleet 2 330 492 (61) (-1) (1),
  .fleet 2 336 492 (61) (-1) (1),
  .fleet 2 334 492 (61) (-1) (1),
  .fleet 2 336 492 (61) (-1) (1),
  .fleet 2 332 492 (61) (-1) (1),
  .fleet 2 338 492 (61) (-1) (1),
  .fleet 2 338 492 (61) (-1) (1),
  .fleet 2 335 492 (61) (-1) (1),
  .fleet 2 333 492 (61) (-1) (1),
  .fleet 2 349 492 (61) (-1) (1),
  .fleet 2 353 492 (61) (-1) (1),
  .fleet 2 338 492 (61) (-1) (1),
  .fleet 2 335 492 (61) (-1) (1),
  .fleet 2 337 492 (61) (-1) (1),
  .fleet 2 336 492 (61) (-1) (1),
  .fleet 2 339 492 (61) (-1) (1),
  .fleet 2 337 492 (61) (-1) (1),
  .fleet 2 342 492 (61) (-1) (1),
  .fleet 2 340 492 (61) (-1) (1),
  .fleet 2 339 492 (61) (-1) (1),
  .fleet 2 345 492 (61) (-1) (1),
  .fleet 2 341 492 (61) (-1) (1),
  .fleet 2 340 492 (61) (-1) (1),
  .fleet 2 343 492 (61) (-1) (1),
  .fleet 2 341 492 (61) (-1) (1),
  .fleet 2 346 492 (61) (-1) (1),
  .fleet 2 342 492 (61) (-1) (1),
  .fleet 2 356 492 (61) (-1) (1),
  .fleet 2 343 492 (61) (-1) (1),
  .fleet 2 345 492 (61) (-1) (1),
  .fleet 2 345 492 (61) (-1) (1),
  .fleet 2 359 492 (61) (-1) (1),
  .fleet 2 345 492 (61) (-1) (1),
  .fleet 2 352 492 (61) (-1) (1),
  .fleet 2 353 492 (61) (-1) (1),
  .fleet 2 352 492 (61) (-1) (1),
  .fleet 2 348 492 (61) (-1) (1)
]

theorem ok_Finite08 : checkRange 653 certs_Finite08 = true := by native_decide

theorem range_Finite08 : ∀ n : Nat, 653 ≤ n → n ≤ 690 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 653 certs_Finite08 ok_Finite08 n h1 (by simp [certs_Finite08]; omega)

end LineDieout
