import LineDieout.BatchCert

namespace LineDieout

def certs_Finite05 : List CertKind := [
  .fleet 2 257 492 (61) (-1) (1),
  .fleet 2 304 492 (61) (-1) (1),
  .fleet 2 260 492 (61) (-1) (1),
  .fleet 2 259 492 (61) (-1) (1),
  .fleet 2 279 468 (61) (-1) (1),
  .fleet 2 261 492 (61) (-1) (1),
  .fleet 2 260 492 (61) (-1) (1),
  .fleet 2 297 492 (61) (-1) (1),
  .fleet 2 261 492 (61) (-1) (1),
  .fleet 2 266 492 (61) (-1) (1),
  .fleet 2 262 492 (61) (-1) (1),
  .fleet 2 276 492 (61) (-1) (1),
  .fleet 2 263 492 (61) (-1) (1),
  .fleet 2 265 492 (61) (-1) (1),
  .fleet 2 264 492 (61) (-1) (1),
  .fleet 2 279 492 (61) (-1) (1),
  .fleet 2 266 492 (61) (-1) (1),
  .fleet 2 272 492 (61) (-1) (1),
  .fleet 2 270 492 (61) (-1) (1),
  .fleet 2 272 492 (61) (-1) (1),
  .fleet 2 268 492 (61) (-1) (1),
  .fleet 2 274 492 (61) (-1) (1),
  .fleet 2 274 492 (61) (-1) (1),
  .fleet 2 271 492 (61) (-1) (1),
  .fleet 2 269 492 (61) (-1) (1),
  .fleet 2 288 492 (61) (-1) (1),
  .fleet 2 289 492 (61) (-1) (1),
  .fleet 2 274 492 (61) (-1) (1),
  .fleet 2 271 492 (61) (-1) (1),
  .fleet 2 295 492 (61) (-1) (1),
  .fleet 2 272 492 (61) (-1) (1),
  .fleet 2 275 492 (61) (-1) (1),
  .fleet 2 274 492 (61) (-1) (1),
  .fleet 2 278 492 (61) (-1) (1),
  .fleet 2 282 492 (61) (-1) (1),
  .fleet 2 275 492 (61) (-1) (1),
  .fleet 2 297 492 (61) (-1) (1),
  .fleet 2 277 492 (61) (-1) (1),
  .fleet 2 276 492 (61) (-1) (1),
  .fleet 2 279 492 (61) (-1) (1),
  .fleet 2 280 492 (61) (-1) (1),
  .fleet 2 282 492 (61) (-1) (1),
  .fleet 2 278 492 (61) (-1) (1),
  .fleet 2 292 492 (61) (-1) (1),
  .fleet 2 281 492 (61) (-1) (1),
  .fleet 2 281 492 (61) (-1) (1),
  .fleet 2 296 492 (61) (-1) (1),
  .fleet 2 295 492 (61) (-1) (1),
  .fleet 2 281 492 (61) (-1) (1),
  .fleet 2 288 492 (61) (-1) (1),
  .fleet 2 291 492 (61) (-1) (1),
  .fleet 2 288 492 (61) (-1) (1),
  .fleet 2 285 492 (61) (-1) (1),
  .fleet 2 290 492 (61) (-1) (1)
]

theorem ok_Finite05 : checkRange 510 certs_Finite05 = true := by native_decide

theorem range_Finite05 : ∀ n : Nat, 510 ≤ n → n ≤ 563 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 510 certs_Finite05 ok_Finite05 n h1 (by simp [certs_Finite05]; omega)

end LineDieout
