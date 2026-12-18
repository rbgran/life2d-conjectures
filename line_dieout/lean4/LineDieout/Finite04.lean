import LineDieout.BatchCert

namespace LineDieout

def certs_Finite04 : List CertKind := [
  .fleet 2 225 492 (61) (-1) (1),
  .fleet 2 272 492 (61) (-1) (1),
  .fleet 2 230 492 (61) (-1) (1),
  .fleet 2 227 492 (61) (-1) (1),
  .fleet 2 248 440 (63) (-1) (1),
  .fleet 2 229 492 (61) (-1) (1),
  .fleet 2 228 492 (61) (-1) (1),
  .fleet 2 265 492 (61) (-1) (1),
  .fleet 2 229 492 (61) (-1) (1),
  .fleet 2 234 492 (61) (-1) (1),
  .fleet 2 230 492 (61) (-1) (1),
  .fleet 2 244 492 (61) (-1) (1),
  .fleet 2 231 492 (61) (-1) (1),
  .fleet 2 237 492 (61) (-1) (1),
  .fleet 2 234 492 (61) (-1) (1),
  .fleet 2 247 500 (65) (-1) (1),
  .fleet 2 235 492 (61) (-1) (1),
  .fleet 2 240 492 (61) (-1) (1),
  .fleet 2 238 492 (61) (-1) (1),
  .fleet 2 240 492 (61) (-1) (1),
  .fleet 2 236 492 (61) (-1) (1),
  .fleet 2 242 492 (61) (-1) (1),
  .fleet 2 242 492 (61) (-1) (1),
  .fleet 2 239 492 (61) (-1) (1),
  .fleet 2 237 492 (61) (-1) (1),
  .fleet 2 256 492 (61) (-1) (1),
  .fleet 2 257 492 (61) (-1) (1),
  .fleet 2 242 492 (61) (-1) (1),
  .fleet 2 239 492 (61) (-1) (1),
  .fleet 2 278 540 (85) (-1) (1),
  .fleet 2 240 492 (61) (-1) (1),
  .fleet 2 243 492 (61) (-1) (1),
  .fleet 2 242 492 (61) (-1) (1),
  .fleet 2 246 492 (61) (-1) (1),
  .fleet 2 250 492 (61) (-1) (1),
  .fleet 2 243 492 (61) (-1) (1),
  .fleet 2 263 452 (61) (-1) (1),
  .fleet 2 245 492 (61) (-1) (1),
  .fleet 2 244 492 (61) (-1) (1),
  .fleet 2 247 492 (61) (-1) (1),
  .fleet 2 254 492 (61) (-1) (1),
  .fleet 2 250 492 (61) (-1) (1),
  .fleet 2 246 492 (61) (-1) (1),
  .fleet 2 260 492 (61) (-1) (1),
  .fleet 2 249 492 (61) (-1) (1),
  .fleet 2 249 492 (61) (-1) (1),
  .fleet 2 272 492 (61) (-1) (1),
  .fleet 2 263 492 (61) (-1) (1),
  .fleet 2 249 492 (61) (-1) (1),
  .fleet 2 256 492 (61) (-1) (1),
  .fleet 2 259 492 (61) (-1) (1),
  .fleet 2 256 492 (61) (-1) (1),
  .fleet 2 253 492 (61) (-1) (1),
  .fleet 2 258 492 (61) (-1) (1),
  .fleet 2 259 492 (61) (-1) (1),
  .fleet 2 255 492 (61) (-1) (1),
  .fleet 2 253 492 (61) (-1) (1),
  .fleet 2 277 492 (61) (-1) (1),
  .fleet 2 270 492 (61) (-1) (1),
  .fleet 2 283 492 (61) (-1) (1),
  .fleet 2 283 492 (61) (-1) (1),
  .fleet 2 257 492 (61) (-1) (1),
  .fleet 2 256 492 (61) (-1) (1),
  .fleet 2 261 492 (61) (-1) (1)
]

theorem ok_Finite04 : checkRange 446 certs_Finite04 = true := by native_decide

theorem range_Finite04 : ∀ n : Nat, 446 ≤ n → n ≤ 509 →
    (diesOut (lineConfig n) ↔ isDieOutN n = true) := by
  intro n h1 h2
  exact checkRange_sound 446 certs_Finite04 ok_Finite04 n h1 (by simp [certs_Finite04]; omega)

end LineDieout
