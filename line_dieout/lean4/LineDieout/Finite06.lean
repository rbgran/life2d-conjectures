import LineDieout.BatchCert

namespace LineDieout

def certs_Finite06 : List CertKind := [
  .fleet 2 291 492 (61) (-1) (1),
  .fleet 2 287 492 (61) (-1) (1),
  .fleet 2 285 492 (61) (-1) (1),
  .fleet 2 299 492 (61) (-1) (1),
  .fleet 2 302 492 (61) (-1) (1),
  .fleet 2 311 492 (61) (-1) (1),
  .fleet 2 311 492 (61) (-1) (1),
  .fleet 2 289 492 (61) (-1) (1),
  .fleet 2 288 492 (61) (-1) (1),
  .fleet 2 293 492 (61) (-1) (1),
  .fleet 2 289 492 (61) (-1) (1),
  .fleet 2 333 492 (61) (-1) (1),
  .fleet 2 292 492 (61) (-1) (1),
  .fleet 2 291 492 (61) (-1) (1),
  .fleet 2 311 500 (61) (-1) (1),
  .fleet 2 293 492 (61) (-1) (1),
  .fleet 2 292 492 (61) (-1) (1),
  .fleet 2 324 492 (61) (-1) (1),
  .fleet 2 293 492 (61) (-1) (1),
  .fleet 2 298 492 (61) (-1) (1),
  .fleet 2 294 492 (61) (-1) (1),
  .fleet 2 308 492 (61) (-1) (1),
  .fleet 2 295 492 (61) (-1) (1),
  .fleet 2 301 492 (61) (-1) (1),
  .fleet 2 296 492 (61) (-1) (1),
  .fleet 2 311 492 (61) (-1) (1),
  .fleet 2 298 492 (61) (-1) (1),
  .fleet 2 304 492 (61) (-1) (1),
  .fleet 2 302 492 (61) (-1) (1),
  .fleet 2 304 492 (61) (-1) (1),
  .fleet 2 300 492 (61) (-1) (1),
  .fleet 2 306 492 (61) (-1) (1),
  .fleet 2 306 492 (61) (-1) (1),
  .fleet 2 303 492 (61) (-1) (1),
  .fleet 2 301 492 (61) (-1) (1),
  .fleet 2 320 492 (61) (-1) (1),
  .fleet 2 321 492 (61) (-1) (1),
  .fleet 2 306 492 (61) (-1) (1),
  .fleet 2 303 492 (61) (-1) (1),
  .fleet 2 316 492 (61) (-1) (1),
  .fleet 2 304 492 (61) (-1) (1),
  .fleet 2 307 492 (61) (-1) (1),
  .fleet 2 306 492 (61) (-1) (1),
  .fleet 2 310 492 (61) (-1) (1),
  .fleet 2 314 492 (61) (-1) (1),
  .fleet 2 307 492 (61) (-1) (1),
  .fleet 2 321 492 (61) (-1) (1)
]

theorem ok_Finite06 : checkRange 564 certs_Finite06 = true := by native_decide

theorem range_Finite06 : ∀ n : Nat, 564 ≤ n → n ≤ 610 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 564 certs_Finite06 ok_Finite06 n h1 (by simp [certs_Finite06]; omega)

end LineDieout
