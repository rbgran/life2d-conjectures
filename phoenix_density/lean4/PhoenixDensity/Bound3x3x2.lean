import PhoenixDensity.Life
set_option maxRecDepth 100000

/-!
# Formal Certification of the 3×3×2 Phoenix-Phase Density Bound (≤ 1/2)

The exact integer dual certificate `cert33_int.json` (denominator `D = 12`) for the local
`3×3×2` phoenix-window LP. For every `5×5` patch at time `t` whose inner `3×3` window `w0`
(at time `t`) and successor window `w1` (at time `t+1`) share no live cell, the score

  `12 · pop(w0) + 9 · [FX0(L0) − FX0(R0) + FY0(T0) − FY0(B0) + FX1(L1) − FX1(R1) + FY1(T1) − FY1(B1) + FT(w0) − FT(w1)]`

is at most `54 = 9 · 12 / 2`. Summing over the space-time torus, all potential differences
telescope to zero and `∑ pop(w0) = 9 · liveCount`, giving `2 · liveCount ≤ X · Y · T`.
-/

namespace PhoenixDensity

/-- Universal Bool quantifier over `0, 1, ..., n - 1`. -/
def allLt : (n : Nat) → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allLt n p && p n

theorem allLt_spec (n : Nat) (p : Nat → Bool) (h : allLt n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = n
    · subst heq; exact h.2
    · exact ih h.1 i (by omega)

private def FX0Arr : Array Int := #[1000, 999, 999, 998, 998, 998, 998, 998, 1000, 999, 1000, 997, 998, 998, 1000, 1000, 999, 999, 998, 998, 999, 998, 999, 997, 1000, 1000, 1000, 998, 998, 999, 1000, 1000, 998, 998, 999, 998, 998, 998, 1000, 999, 1000, 999, 1000, 996, 1000, 999, 1000, 1000, 998, 998, 999, 1000, 999, 998, 999, 998, 999, 998, 1000, 1000, 1000, 997, 998, 1000]
def fx0c (k : Nat) : Int := FX0Arr.getD k 0

private def FY0Arr : Array Int := #[999, 1000, 1000, 999, 1000, 999, 998, 999, 999, 1000, 1000, 1000, 1000, 1000, 1000, 999, 1000, 1000, 999, 1000, 999, 999, 997, 1000, 1000, 1000, 998, 999, 999, 1000, 1000, 997, 1000, 1000, 999, 1000, 1000, 1000, 999, 999, 1000, 1000, 998, 998, 1000, 999, 1000, 996, 999, 999, 1000, 999, 999, 1000, 999, 1000, 999, 1000, 997, 997, 1000, 1000, 999, 1000]
def fy0c (k : Nat) : Int := FY0Arr.getD k 0

private def FX1Arr : Array Int := #[999, 999, 1000, 1000, 999, 998, 999, 999, 999, 999, 1000, 1000, 999, 999, 998, 999, 999, 999, 1000, 999, 998, 999, 998, 1000, 1000, 998, 1000, 1000, 1000, 999, 1000, 999, 999, 999, 999, 1000, 1000, 1000, 999, 999, 999, 999, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 999, 1000, 1000, 999, 998, 998, 1000, 1000, 998]
def fx1c (k : Nat) : Int := FX1Arr.getD k 0

private def FY1Arr : Array Int := #[999, 999, 998, 998, 999, 1000, 999, 998, 999, 999, 998, 999, 1000, 1000, 999, 1000, 1000, 1000, 999, 999, 999, 1000, 1000, 998, 1000, 1000, 1000, 999, 999, 999, 998, 1000, 999, 999, 998, 997, 999, 1000, 997, 997, 1000, 999, 999, 1000, 1000, 1000, 997, 999, 1000, 1000, 997, 1000, 999, 1000, 999, 999, 1000, 999, 1000, 1000, 999, 1000, 999, 998]
def fy1c (k : Nat) : Int := FY1Arr.getD k 0

private def FTArr : Array Int := #[1000, 1000, 1000, 1000, 1000, 1000, 1000, 999, 1000, 999, 999, 1000, 1000, 1000, 999, 1000, 999, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 999, 1000, 1000, 1000, 1000, 1000, 1000, 999, 1000, 1000, 1000, 999, 999, 1000, 998, 1000, 1000, 998, 1000, 1000, 999, 1000, 996, 1000, 998, 1000, 1000, 1000, 1000, 1000, 1000, 998, 1000, 1000, 1000, 999, 1000, 1000, 999, 997, 1000, 1000, 1000, 999, 1000, 999, 1000, 1000, 1000, 1000, 998, 1000, 999, 1000, 999, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 999, 1000, 1000, 1000, 998, 1000, 998, 997, 998, 999, 999, 999, 1000, 1000, 1000, 999, 999, 999, 1000, 1000, 1000, 1000, 1000, 996, 1000, 1000, 1000, 1000, 1000, 1000, 999, 998, 1000, 1000, 997, 999, 998, 1000, 998, 998, -1000, 999, 999, 1000, 1000, 1000, 998, 999, 1000, 1000, 1000, 998, 999, 999, 1000, 998, 999, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 999, 1000, 1000, 1000, 998, 1000, 999, 996, 998, 1000, 999, 1000, 1000, 1000, 1000, 998, 999, 1000, 1000, 999, 1000, 1000, 1000, 996, 1000, 1000, 1000, 1000, 1000, 1000, 997, 997, 999, 1000, 998, 1000, 1000, 999, 999, 999, -1000, 1000, 1000, 999, 999, 999, 1000, 1000, 998, 1000, 1000, 999, 999, 998, 999, 998, 998, 1000, 1000, 1000, 995, 1000, 999, 997, 993, 1000, 1000, 999, 996, 998, 999, 996, -1000, 1000, 1000, 999, 998, 1000, 1000, 996, 996, 1000, 1000, 1000, 1000, 1000, 1000, 997, 1000, 1000, 1000, 996, 998, 1000, 1000, 999, -1000, 995, 996, 999, -1000, 995, -1000, -1000, -1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 999, 1000, 999, 999, 1000, 1000, 999, 1000, 1000, 998, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 998, 1000, 1000, 998, 1000, 1000, 1000, 1000, 999, 999, 1000, 998, 998, 1000, 1000, 1000, 1000, 1000, 998, 996, 999, 1000, 1000, 1000, 1000, 1000, 999, 999, 999, 1000, 999, 1000, 999, 1000, 999, 998, -1000, 999, 998, 999, 1000, 999, 1000, 1000, 998, 999, 1000, 998, 1000, 1000, 1000, 998, 1000, 1000, 1000, 1000, 997, 1000, 997, 999, 997, 1000, 996, 997, 995, 1000, 996, 995, -1000, 1000, 1000, 1000, 999, 1000, 999, 997, 997, 1000, 1000, 1000, 1000, 998, 998, 994, 998, 1000, 1000, 997, 1000, 1000, 998, 999, -1000, 998, 995, 996, -1000, 996, -1000, -1000, -1000, 999, 998, 997, 1000, 999, 1000, 1000, 999, 999, 999, 997, 997, 1000, 999, 998, 999, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 998, 998, 996, 998, 996, 995, -1000, 999, 999, 998, 998, 1000, 1000, 1000, 999, 1000, 999, 997, 998, 1000, 1000, 997, 1000, 1000, 1000, 995, 999, 996, 996, 998, -1000, 1000, 999, 998, -1000, 996, -1000, -1000, -1000, 999, 999, 997, 996, 1000, 999, 999, 997, 1000, 998, 998, 998, 999, 999, 999, 999, 1000, 997, 995, 993, 996, 996, 995, -1000, 995, 997, 997, -1000, 995, -1000, -1000, -1000, 1000, 998, 999, 996, 1000, 1000, 1000, 997, 999, 997, 999, 997, 999, 999, 997, 1000, 1000, 1000, 994, -1000, 997, -1000, -1000, -1000, 999, -1000, -1000, -1000, -1000, -1000, -1000, -1000]
def ftc (k : Nat) : Int := FTArr.getD k 0

@[inline] def bit (n b : Nat) : Bool := ((n >>> b) &&& 1) == 1
@[inline] def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Pack 3 Booleans into a 3-bit integer `0..7`. -/
@[inline] def pack3 (b0 b1 b2 : Bool) : Nat := b2n b0 + 2 * b2n b1 + 4 * b2n b2

/-- Pack 5 Booleans into a 5-bit integer `0..31`. -/
@[inline] def pack5 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4

theorem pack5_lt (b0 b1 b2 b3 b4 : Bool) : pack5 b0 b1 b2 b3 b4 < 32 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem pack3_lt (b0 b1 b2 : Bool) : pack3 b0 b1 b2 < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

theorem bit_pack5_0 (b0 b1 b2 b3 b4 : Bool) : bit (pack5 b0 b1 b2 b3 b4) 0 = b0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
theorem bit_pack5_1 (b0 b1 b2 b3 b4 : Bool) : bit (pack5 b0 b1 b2 b3 b4) 1 = b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
theorem bit_pack5_2 (b0 b1 b2 b3 b4 : Bool) : bit (pack5 b0 b1 b2 b3 b4) 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
theorem bit_pack5_3 (b0 b1 b2 b3 b4 : Bool) : bit (pack5 b0 b1 b2 b3 b4) 3 = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
theorem bit_pack5_4 (b0 b1 b2 b3 b4 : Bool) : bit (pack5 b0 b1 b2 b3 b4) 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem mid3_pack5 (b0 b1 b2 b3 b4 : Bool) :
    ((pack5 b0 b1 b2 b3 b4 >>> 1) &&& 7) = pack3 b1 b2 b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem bit_pack3_0 (b0 b1 b2 : Bool) : bit (pack3 b0 b1 b2) 0 = b0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide
private theorem bit_pack3_1 (b0 b1 b2 : Bool) : bit (pack3 b0 b1 b2) 1 = b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide
private theorem bit_pack3_2 (b0 b1 b2 : Bool) : bit (pack3 b0 b1 b2) 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Compute the 3 inner next-gen bits (cols 1, 2, 3) from three 5-bit rows `ra, rb, rc`. -/
def nextRow3 (ra rb rc : Nat) : Nat :=
  let c0 := b3s23 (bit rb 1) (bit ra 0) (bit ra 1) (bit ra 2) (bit rb 0) (bit rb 2) (bit rc 0) (bit rc 1) (bit rc 2)
  let c1 := b3s23 (bit rb 2) (bit ra 1) (bit ra 2) (bit ra 3) (bit rb 1) (bit rb 3) (bit rc 1) (bit rc 2) (bit rc 3)
  let c2 := b3s23 (bit rb 3) (bit ra 2) (bit ra 3) (bit ra 4) (bit rb 2) (bit rb 4) (bit rc 2) (bit rc 3) (bit rc 4)
  pack3 c0 c1 c2

theorem nextRow3_lt (ra rb rc : Nat) : nextRow3 ra rb rc < 8 := pack3_lt _ _ _

/-- `2×3` sub-window key: columns `x0, x0+1` of the three rows, bit `2y + x`. -/
@[inline] def key23 (c0 c1 c2 x0 : Nat) : Nat :=
  b2n (bit c0 x0) + 2 * b2n (bit c0 (x0 + 1)) + 4 * b2n (bit c1 x0) + 8 * b2n (bit c1 (x0 + 1)) +
  16 * b2n (bit c2 x0) + 32 * b2n (bit c2 (x0 + 1))

/-- `3×2` sub-window key of rows `ra, rb`, bit `3y + x`. -/
@[inline] def key32 (ra rb : Nat) : Nat :=
  b2n (bit ra 0) + 2 * b2n (bit ra 1) + 4 * b2n (bit ra 2) +
  8 * b2n (bit rb 0) + 16 * b2n (bit rb 1) + 32 * b2n (bit rb 2)

/-- `3×3` window key, bit `3y + x`. -/
@[inline] def key33 (c0 c1 c2 : Nat) : Nat := c0 + 8 * c1 + 64 * c2

@[inline] def pop3 (c : Nat) : Int := (b2n (bit c 0) + b2n (bit c 1) + b2n (bit c 2) : Nat)

/-- Phoenix condition on the window: no cell is live both at `t` and at `t+1`. -/
@[inline] def phxOK (c0 c1 c2 n0 n1 n2 : Nat) : Bool :=
  !((c0 &&& n0) != 0 || (c1 &&& n1) != 0 || (c2 &&& n2) != 0)

/-- Local dual score (in units of `1/9`) of a `3×3×2` window. -/
def scorePhx (c0 c1 c2 n0 n1 n2 : Nat) : Int :=
  12 * (pop3 c0 + pop3 c1 + pop3 c2) +
  9 * ((fx0c (key23 c0 c1 c2 0) - fx0c (key23 c0 c1 c2 1)) +
       (fy0c (key32 c0 c1) - fy0c (key32 c1 c2)) +
       (fx1c (key23 n0 n1 n2 0) - fx1c (key23 n0 n1 n2 1)) +
       (fy1c (key32 n0 n1) - fy1c (key32 n1 n2)) +
       (ftc (key33 c0 c1 c2) - ftc (key33 n0 n1 n2)))

/-- Reachability bitmask for `nextRow3 r0 r1 r2` over `r0 ∈ 0..31`. -/
private def mask3Arr : Array UInt8 := Id.run do
  let mut arr : Array UInt8 := Array.mkEmpty 1024
  for r1 in [:32] do
    for r2 in [:32] do
      let mut m : UInt8 := 0
      for r0 in [:32] do
        let n := nextRow3 r0 r1 r2
        m := m ||| (1 <<< n.toUInt8)
      arr := arr.push m
  return arr

theorem mask3_sound_top :
    allLt 32 (fun r0 => allLt 32 (fun r1 => allLt 32 (fun r2 =>
      ((mask3Arr.getD (r1 * 32 + r2) 0 >>> (nextRow3 r0 r1 r2).toUInt8) &&& 1) == 1))) = true := by
  native_decide

theorem mask3_sound_bot :
    allLt 32 (fun r2 => allLt 32 (fun r3 => allLt 32 (fun r4 =>
      ((mask3Arr.getD (r3 * 32 + r2) 0 >>> (nextRow3 r2 r3 r4).toUInt8) &&& 1) == 1))) = true := by
  native_decide

theorem all_phx_cert :
    allLt 32 (fun r1 => allLt 32 (fun r2 => allLt 32 (fun r3 =>
      allLt 8 (fun n0 =>
        (!(((mask3Arr.getD (r1 * 32 + r2) 0 >>> n0.toUInt8) &&& 1) == 1)) ||
        allLt 8 (fun n2 =>
          (!(((mask3Arr.getD (r3 * 32 + r2) 0 >>> n2.toUInt8) &&& 1) == 1)) ||
          ((!(phxOK ((r1 >>> 1) &&& 7) ((r2 >>> 1) &&& 7) ((r3 >>> 1) &&& 7)
                  n0 (nextRow3 r1 r2 r3) n2)) ||
           (decide (scorePhx ((r1 >>> 1) &&& 7) ((r2 >>> 1) &&& 7) ((r3 >>> 1) &&& 7)
                    n0 (nextRow3 r1 r2 r3) n2 ≤ 54)))))))) = true := by
  native_decide

/-- Universal pointwise inequality for EVERY `5×5` patch whose inner `3×3` window satisfies the
    phoenix condition between `t` and `t+1`. -/
theorem scorePhx_le_of_5x5 (r0 r1 r2 r3 r4 : Nat)
    (h0 : r0 < 32) (h1 : r1 < 32) (h2 : r2 < 32) (h3 : r3 < 32) (h4 : r4 < 32)
    (hpx : phxOK ((r1 >>> 1) &&& 7) ((r2 >>> 1) &&& 7) ((r3 >>> 1) &&& 7)
             (nextRow3 r0 r1 r2) (nextRow3 r1 r2 r3) (nextRow3 r2 r3 r4) = true) :
    scorePhx ((r1 >>> 1) &&& 7) ((r2 >>> 1) &&& 7) ((r3 >>> 1) &&& 7)
      (nextRow3 r0 r1 r2) (nextRow3 r1 r2 r3) (nextRow3 r2 r3 r4) ≤ 54 := by
  have hm0 := allLt_spec 32 _ (allLt_spec 32 _ (allLt_spec 32 _ mask3_sound_top r0 h0) r1 h1) r2 h2
  have hm2 := allLt_spec 32 _ (allLt_spec 32 _ (allLt_spec 32 _ mask3_sound_bot r2 h2) r3 h3) r4 h4
  have a1 := allLt_spec 32 _ all_phx_cert r1 h1
  have a2 := allLt_spec 32 _ a1 r2 h2
  have a3 := allLt_spec 32 _ a2 r3 h3
  have hcert := allLt_spec 8 _ a3 (nextRow3 r0 r1 r2) (nextRow3_lt r0 r1 r2)
  rw [hm0] at hcert
  simp only [Bool.not_true, Bool.false_or] at hcert
  have hcert2 := allLt_spec 8 _ hcert (nextRow3 r2 r3 r4) (nextRow3_lt r2 r3 r4)
  rw [hm2] at hcert2
  simp only [Bool.not_true, Bool.false_or, hpx, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at hcert2
  exact hcert2

-- =====================================================================
-- Connecting PeriodicAgar to scorePhx and telescoping on the torus
-- =====================================================================

section TorusProof
variable {X Y T : Nat} (agar : PeriodicAgar X Y T)

/-- A periodic agar is a *phoenix* if no cell is alive in two consecutive generations. -/
def PeriodicAgar.IsPhoenix : Prop :=
  ∀ (x : Fin X) (y : Fin Y) (t : Fin T),
    ¬(agar.cell x y t = true ∧ agar.cell x y (incMod agar.hT t) = true)

private def row5At (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  pack5
    (agar.cell (addMod agar.hX x 0) y t)
    (agar.cell (addMod agar.hX x 1) y t)
    (agar.cell (addMod agar.hX x 2) y t)
    (agar.cell (addMod agar.hX x 3) y t)
    (agar.cell (addMod agar.hX x 4) y t)

private def row3At (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  pack3
    (agar.cell (addMod agar.hX x 0) y t)
    (agar.cell (addMod agar.hX x 1) y t)
    (agar.cell (addMod agar.hX x 2) y t)

private theorem mid3_row5At (x : Fin X) (y : Fin Y) (t : Fin T) :
    ((row5At agar x y t >>> 1) &&& 7) = row3At agar (incMod agar.hX x) y t := by
  unfold row5At row3At
  rw [mid3_pack5]
  simp only [incMod_addMod]

private theorem nextRow3_row5At (x : Fin X) (y : Fin Y) (t : Fin T) :
    nextRow3 (row5At agar x (addMod agar.hY y 0) t)
             (row5At agar x (addMod agar.hY y 1) t)
             (row5At agar x (addMod agar.hY y 2) t) =
      row3At agar (incMod agar.hX x) (addMod agar.hY y 1) (incMod agar.hT t) := by
  unfold nextRow3 row5At row3At
  simp only [bit_pack5_0, bit_pack5_1, bit_pack5_2, bit_pack5_3, bit_pack5_4]
  have h0 := agar.valid_forward x y t
  have h1 := agar.valid_forward (incMod agar.hX x) y t
  have h2 := agar.valid_forward (incMod agar.hX (incMod agar.hX x)) y t
  simp only [incMod_addMod] at h1 h2 ⊢
  rw [← h0, ← h1, ← h2]

private theorem bit_row3At_0 (x : Fin X) (y : Fin Y) (t : Fin T) :
    bit (row3At agar x y t) 0 = agar.cell (addMod agar.hX x 0) y t := by
  unfold row3At; rw [bit_pack3_0]
private theorem bit_row3At_1 (x : Fin X) (y : Fin Y) (t : Fin T) :
    bit (row3At agar x y t) 1 = agar.cell (addMod agar.hX x 1) y t := by
  unfold row3At; rw [bit_pack3_1]
private theorem bit_row3At_2 (x : Fin X) (y : Fin Y) (t : Fin T) :
    bit (row3At agar x y t) 2 = agar.cell (addMod agar.hX x 2) y t := by
  unfold row3At; rw [bit_pack3_2]

/-- 2×3 key of the window at time t whose left column is x. -/
private def keyLX (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  key23 (row3At agar x y t) (row3At agar x (addMod agar.hY y 1) t)
    (row3At agar x (addMod agar.hY y 2) t) 0

/-- 3×2 key of the window at time t whose top row is y. -/
private def keyTY (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  key32 (row3At agar x y t) (row3At agar x (addMod agar.hY y 1) t)

/-- 3×3 key of the window starting at (x, y) at time t. -/
private def keyW (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  key33 (row3At agar x y t) (row3At agar x (addMod agar.hY y 1) t)
    (row3At agar x (addMod agar.hY y 2) t)

private def c3 (x : Fin X) (y : Fin Y) (t : Fin T) (i j : Nat) : Int :=
  if agar.cell (addMod agar.hX x i) (addMod agar.hY y j) t then 1 else 0

private theorem cast_ite_nat (b : Bool) :
    ((if b = true then 1 else 0 : Nat) : Int) = (if b = true then (1 : Int) else 0) := by
  cases b <;> rfl

private theorem scorePhx_eq_potentials (x : Fin X) (y : Fin Y) (t : Fin T) :
    scorePhx
      (row3At agar x y t)
      (row3At agar x (addMod agar.hY y 1) t)
      (row3At agar x (addMod agar.hY y 2) t)
      (row3At agar x y (incMod agar.hT t))
      (row3At agar x (addMod agar.hY y 1) (incMod agar.hT t))
      (row3At agar x (addMod agar.hY y 2) (incMod agar.hT t)) =
      12 * (c3 agar x y t 0 0 + c3 agar x y t 1 0 + c3 agar x y t 2 0 +
            c3 agar x y t 0 1 + c3 agar x y t 1 1 + c3 agar x y t 2 1 +
            c3 agar x y t 0 2 + c3 agar x y t 1 2 + c3 agar x y t 2 2) +
      9 * ((fx0c (keyLX agar x y t) - fx0c (keyLX agar (incMod agar.hX x) y t)) +
           (fy0c (keyTY agar x y t) - fy0c (keyTY agar x (incMod agar.hY y) t)) +
           (fx1c (keyLX agar x y (incMod agar.hT t)) -
              fx1c (keyLX agar (incMod agar.hX x) y (incMod agar.hT t))) +
           (fy1c (keyTY agar x y (incMod agar.hT t)) -
              fy1c (keyTY agar x (incMod agar.hY y) (incMod agar.hT t))) +
           (ftc (keyW agar x y t) - ftc (keyW agar x y (incMod agar.hT t)))) := by
  unfold scorePhx keyLX keyTY keyW
  dsimp only [key23, key32, key33, pop3, c3, b2n]
  simp only [Nat.zero_add, Nat.reduceAdd]
  simp only [bit_row3At_0, bit_row3At_1, bit_row3At_2]
  have hx1 : ∀ x : Fin X, addMod agar.hX x 1 = incMod agar.hX x := fun x => by
    rw [addMod_succ, addMod_zero]
  have hy1 : ∀ y : Fin Y, addMod agar.hY y 1 = incMod agar.hY y := fun y => by
    rw [addMod_succ, addMod_zero]
  have hx2 : ∀ x : Fin X, addMod agar.hX x 2 = incMod agar.hX (incMod agar.hX x) := fun x => by
    rw [show (2 : Nat) = 1 + 1 from rfl, addMod_succ, hx1]
  have hy2 : ∀ y : Fin Y, addMod agar.hY y 2 = incMod agar.hY (incMod agar.hY y) := fun y => by
    rw [show (2 : Nat) = 1 + 1 from rfl, addMod_succ, hy1]
  simp only [addMod_zero, hx1, hy1, hx2, hy2]
  simp only [Int.natCast_add, cast_ite_nat]
  ac_rfl

private theorem pack3_and_zero (a0 a1 a2 b0 b1 b2 : Bool)
    (h0 : ¬(a0 = true ∧ b0 = true)) (h1 : ¬(a1 = true ∧ b1 = true))
    (h2 : ¬(a2 = true ∧ b2 = true)) :
    pack3 a0 a1 a2 &&& pack3 b0 b1 b2 = 0 := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> simp_all [pack3, b2n]

private theorem row3At_and_zero (hpx : agar.IsPhoenix) (x : Fin X) (y : Fin Y) (t : Fin T) :
    row3At agar x y t &&& row3At agar x y (incMod agar.hT t) = 0 := by
  unfold row3At
  exact pack3_and_zero _ _ _ _ _ _ (hpx _ y t) (hpx _ y t) (hpx _ y t)

private theorem phxOK_of_isPhoenix (hpx : agar.IsPhoenix) (x : Fin X) (y : Fin Y) (t : Fin T) :
    phxOK (row3At agar x y t)
      (row3At agar x (addMod agar.hY y 1) t)
      (row3At agar x (addMod agar.hY y 2) t)
      (row3At agar x y (incMod agar.hT t))
      (row3At agar x (addMod agar.hY y 1) (incMod agar.hT t))
      (row3At agar x (addMod agar.hY y 2) (incMod agar.hT t)) = true := by
  unfold phxOK
  rw [row3At_and_zero agar hpx x y t, row3At_and_zero agar hpx x (addMod agar.hY y 1) t,
    row3At_and_zero agar hpx x (addMod agar.hY y 2) t]
  rfl

private theorem pointwise_potential_le (hpx : agar.IsPhoenix) (x : Fin X) (y : Fin Y) (t : Fin T) :
    12 * (c3 agar x y t 0 0 + c3 agar x y t 1 0 + c3 agar x y t 2 0 +
          c3 agar x y t 0 1 + c3 agar x y t 1 1 + c3 agar x y t 2 1 +
          c3 agar x y t 0 2 + c3 agar x y t 1 2 + c3 agar x y t 2 2) +
      9 * ((fx0c (keyLX agar x y t) - fx0c (keyLX agar (incMod agar.hX x) y t)) +
           (fy0c (keyTY agar x y t) - fy0c (keyTY agar x (incMod agar.hY y) t)) +
           (fx1c (keyLX agar x y (incMod agar.hT t)) -
              fx1c (keyLX agar (incMod agar.hX x) y (incMod agar.hT t))) +
           (fy1c (keyTY agar x y (incMod agar.hT t)) -
              fy1c (keyTY agar x (incMod agar.hY y) (incMod agar.hT t))) +
           (ftc (keyW agar x y t) - ftc (keyW agar x y (incMod agar.hT t)))) ≤ 54 := by
  let x' := decMod agar.hX x
  let y' := decMod agar.hY y
  have hx' : incMod agar.hX x' = x := incMod_decMod agar.hX x
  have hy' : incMod agar.hY y' = y := incMod_decMod agar.hY y
  let r0 := row5At agar x' (addMod agar.hY y' 0) t
  let r1 := row5At agar x' (addMod agar.hY y' 1) t
  let r2 := row5At agar x' (addMod agar.hY y' 2) t
  let r3 := row5At agar x' (addMod agar.hY y' 3) t
  let r4 := row5At agar x' (addMod agar.hY y' 4) t
  have hc0 : ((r1 >>> 1) &&& 7) = row3At agar x (addMod agar.hY y 0) t := by
    dsimp only [r1]; rw [mid3_row5At, hx', ← incMod_addMod, hy']
  have hc1 : ((r2 >>> 1) &&& 7) = row3At agar x (addMod agar.hY y 1) t := by
    dsimp only [r2]; rw [mid3_row5At, hx', ← incMod_addMod, hy']
  have hc2 : ((r3 >>> 1) &&& 7) = row3At agar x (addMod agar.hY y 2) t := by
    dsimp only [r3]; rw [mid3_row5At, hx', ← incMod_addMod, hy']
  have hn0 : nextRow3 r0 r1 r2 = row3At agar x (addMod agar.hY y 0) (incMod agar.hT t) := by
    dsimp only [r0, r1, r2]; rw [nextRow3_row5At, hx', ← incMod_addMod, hy']
  have hn1 : nextRow3 r1 r2 r3 = row3At agar x (addMod agar.hY y 1) (incMod agar.hT t) := by
    have h := nextRow3_row5At agar x' (incMod agar.hY y') t
    simp only [incMod_addMod] at h
    dsimp only [r1, r2, r3]
    rw [h, hx', ← incMod_addMod, hy']
  have hn2 : nextRow3 r2 r3 r4 = row3At agar x (addMod agar.hY y 2) (incMod agar.hT t) := by
    have h := nextRow3_row5At agar x' (incMod agar.hY (incMod agar.hY y')) t
    simp only [incMod_addMod] at h
    dsimp only [r2, r3, r4]
    rw [h, hx', show addMod agar.hY y' (1 + 1 + 1) = addMod agar.hY (incMod agar.hY y') 2 from by
      rw [incMod_addMod], hy']
  have hok := phxOK_of_isPhoenix agar hpx x y t
  have hbound := scorePhx_le_of_5x5 r0 r1 r2 r3 r4
    (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _) (pack5_lt _ _ _ _ _)
    (pack5_lt _ _ _ _ _) (by rw [hc0, hc1, hc2, hn0, hn1, hn2]; simpa only [addMod_zero] using hok)
  rw [hc0, hc1, hc2, hn0, hn1, hn2] at hbound
  simp only [addMod_zero] at hbound
  rw [scorePhx_eq_potentials] at hbound
  exact hbound

private theorem sum_c3_shift (i j : Nat) :
    sumTorus X Y T (fun x y t => c3 agar x y t i j) = agar.liveCount := by
  unfold c3 PeriodicAgar.liveCount
  induction i with
  | zero =>
    simp only [addMod_zero]
    induction j with
    | zero => simp only [addMod_zero]
    | succ j ih =>
      have h : ∀ y : Fin Y, addMod agar.hY y (j + 1) = addMod agar.hY (incMod agar.hY y) j :=
        fun y => (incMod_addMod agar.hY y j).symm
      simp only [h]
      rw [← ih]
      exact (sumTorus_shiftY agar.hY
        (fun x y t => if agar.cell x (addMod agar.hY y j) t then (1 : Int) else 0))
  | succ i ih =>
    have h : ∀ x : Fin X, addMod agar.hX x (i + 1) = addMod agar.hX (incMod agar.hX x) i :=
      fun x => (incMod_addMod agar.hX x i).symm
    simp only [h]
    rw [← ih]
    exact (sumTorus_shiftX agar.hX
      (fun x y t => if agar.cell (addMod agar.hX x i) (addMod agar.hY y j) t then (1 : Int) else 0))

/-- **Phoenix density bound (3×3×2 certificate).** Every doubly-periodic B3/S23 phoenix agar
(no cell alive in two consecutive generations) of any spatial periods X, Y ≥ 1 and temporal
period T ≥ 1 satisfies 2 · liveCount ≤ X · Y · T, i.e. its average density over one full
space-time period is at most 1/2. -/
theorem phoenix_density_bound_3x3x2 (hpx : agar.IsPhoenix) :
    2 * agar.liveCount ≤ (X : Int) * (Y : Int) * (T : Int) := by
  have hsum := sumTorus_le_const _ 54 (pointwise_potential_le agar hpx)
  have e1 := sumTorus_diff_shiftX agar.hX (fun x y t => fx0c (keyLX agar x y t))
  have e2 := sumTorus_diff_shiftY agar.hY (fun x y t => fy0c (keyTY agar x y t))
  have e3 := sumTorus_diff_shiftX agar.hX (fun x y t => fx1c (keyLX agar x y (incMod agar.hT t)))
  have e4 := sumTorus_diff_shiftY agar.hY (fun x y t => fy1c (keyTY agar x y (incMod agar.hT t)))
  have e5 := sumTorus_diff_shiftT agar.hT (fun x y t => ftc (keyW agar x y t))
  simp only [sumTorus_sub] at e1 e2 e3 e4 e5
  simp only [sumTorus_add, sumTorus_mul, sumTorus_sub] at hsum
  rw [sum_c3_shift agar 0 0, sum_c3_shift agar 1 0, sum_c3_shift agar 2 0,
      sum_c3_shift agar 0 1, sum_c3_shift agar 1 1, sum_c3_shift agar 2 1,
      sum_c3_shift agar 0 2, sum_c3_shift agar 1 2, sum_c3_shift agar 2 2] at hsum
  omega

end TorusProof

end PhoenixDensity
