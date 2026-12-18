import LineDieout.BatchCert

namespace LineDieout

def certs_Finite12 : List CertKind := [
  .fleet 2 397 492 (61) (-1) (1),
  .fleet 2 402 492 (61) (-1) (1),
  .fleet 2 410 492 (61) (-1) (1),
  .fleet 2 402 492 (61) (-1) (1),
  .fleet 2 399 492 (61) (-1) (1),
  .fleet 2 401 492 (61) (-1) (1),
  .fleet 2 400 492 (61) (-1) (1),
  .fleet 2 403 492 (61) (-1) (1),
  .fleet 2 401 492 (61) (-1) (1),
  .fleet 2 406 492 (61) (-1) (1),
  .fleet 2 404 492 (61) (-1) (1),
  .fleet 2 403 492 (61) (-1) (1),
  .fleet 2 405 492 (61) (-1) (1),
  .fleet 2 405 492 (61) (-1) (1),
  .fleet 2 404 492 (61) (-1) (1),
  .fleet 2 407 492 (61) (-1) (1),
  .fleet 2 405 492 (61) (-1) (1),
  .fleet 2 410 492 (61) (-1) (1),
  .fleet 2 406 492 (61) (-1) (1),
  .fleet 2 420 492 (61) (-1) (1),
  .fleet 2 407 492 (61) (-1) (1),
  .fleet 2 409 492 (61) (-1) (1),
  .fleet 2 408 492 (61) (-1) (1),
  .fleet 2 413 492 (61) (-1) (1),
  .fleet 2 409 492 (61) (-1) (1),
  .fleet 2 416 492 (61) (-1) (1),
  .fleet 2 414 492 (61) (-1) (1),
  .fleet 2 416 492 (61) (-1) (1),
  .fleet 2 411 492 (61) (-1) (1)
]

theorem ok_Finite12 : checkRange 790 certs_Finite12 = true := by native_decide

theorem range_Finite12 : ∀ n : Nat, 790 ≤ n → n ≤ 818 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 790 certs_Finite12 ok_Finite12 n h1 (by simp [certs_Finite12]; omega)

end LineDieout
