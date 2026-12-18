import LineDieout.BatchCert

namespace LineDieout

def certs_Finite07 : List CertKind := [
  .fleet 2 309 492 (61) (-1) (1),
  .fleet 2 308 492 (61) (-1) (1),
  .fleet 2 311 492 (61) (-1) (1),
  .fleet 2 309 492 (61) (-1) (1),
  .fleet 2 314 492 (61) (-1) (1),
  .fleet 2 310 492 (61) (-1) (1),
  .fleet 2 324 492 (61) (-1) (1),
  .fleet 2 311 492 (61) (-1) (1),
  .fleet 2 313 492 (61) (-1) (1),
  .fleet 2 320 492 (61) (-1) (1),
  .fleet 2 327 492 (61) (-1) (1),
  .fleet 2 313 492 (61) (-1) (1),
  .fleet 2 320 492 (61) (-1) (1),
  .fleet 2 322 492 (61) (-1) (1),
  .fleet 2 320 492 (61) (-1) (1),
  .fleet 2 316 492 (61) (-1) (1),
  .fleet 2 322 492 (61) (-1) (1),
  .fleet 2 322 492 (61) (-1) (1),
  .fleet 2 319 492 (61) (-1) (1),
  .fleet 2 317 492 (61) (-1) (1),
  .fleet 2 322 492 (61) (-1) (1),
  .fleet 2 334 492 (61) (-1) (1),
  .fleet 2 341 492 (61) (-1) (1),
  .fleet 2 341 492 (61) (-1) (1),
  .fleet 2 321 492 (61) (-1) (1),
  .fleet 2 320 492 (61) (-1) (1),
  .fleet 2 325 492 (61) (-1) (1),
  .fleet 2 321 492 (61) (-1) (1),
  .fleet 2 353 492 (61) (-1) (1),
  .fleet 2 324 492 (61) (-1) (1),
  .fleet 2 323 492 (61) (-1) (1),
  .fleet 2 333 492 (61) (-1) (1),
  .fleet 2 325 492 (61) (-1) (1),
  .fleet 2 324 492 (61) (-1) (1),
  .fleet 2 352 492 (61) (-1) (1),
  .fleet 2 325 492 (61) (-1) (1),
  .fleet 2 330 492 (61) (-1) (1),
  .fleet 2 326 492 (61) (-1) (1),
  .fleet 2 340 492 (61) (-1) (1),
  .fleet 2 327 492 (61) (-1) (1),
  .fleet 2 329 492 (61) (-1) (1),
  .fleet 2 328 492 (61) (-1) (1)
]

theorem ok_Finite07 : checkRange 611 certs_Finite07 = true := by native_decide

theorem range_Finite07 : ∀ n : Nat, 611 ≤ n → n ≤ 652 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 611 certs_Finite07 ok_Finite07 n h1 (by simp [certs_Finite07]; omega)

end LineDieout
