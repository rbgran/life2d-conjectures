import AgarDensity.Cert4x4x2_0
import AgarDensity.Cert4x4x2_1
import AgarDensity.Cert4x4x2_2
import AgarDensity.Cert4x4x2_3
import AgarDensity.Cert4x4x2_4
import AgarDensity.Cert4x4x2_5
import AgarDensity.Cert4x4x2_6
import AgarDensity.Cert4x4x2_7

/-!
# Formal Certification of the 4×4×2 Oscillating-Agar Density World-Record Bound

Proves with ZERO sorry that for EVERY doubly-periodic B3/S23 oscillating agar
agar : PeriodicAgar X Y T (for all spatial periods X, Y ≥ 1 and all temporal periods T ≥ 1):
  100000000 * agar.liveCount ≤ 51034547 * ((X : Int) * (Y : Int) * (T : Int))
i.e., density ≤ 51034547 / 100000000 = 0.51034547,
strictly beating 16/31 ≈ 0.516129, 5146199/10000000 = 0.5146199, and 88/171 ≈ 0.514619883
by -0.0042744 (within 6.42e-7 of the exact 4×4×2 compact-dual LP optimum 74/145 ≈ 0.510344828).
-/

namespace AgarDensity

/-- Universal pointwise inequality for EVERY 6×6 patch r0..r5 < 64. -/
theorem score4x4x2_le_of_6x6 (r0 r1 r2 r3 r4 r5 : Nat)
    (h0 : r0 < 64) (h1 : r1 < 64) (h2 : r2 < 64) (h3 : r3 < 64) (h4 : r4 < 64) (h5 : r5 < 64) :
    score4x4x2 ((r1 >>> 1) &&& 15) ((r2 >>> 1) &&& 15) ((r3 >>> 1) &&& 15) ((r4 >>> 1) &&& 15)
      (nextRow4 r0 r1 r2) (nextRow4 r1 r2 r3) (nextRow4 r2 r3 r4) (nextRow4 r3 r4 r5) ≤ 51034547 := by
  have hc0 : ((r1 >>> 1) &&& 15) < 16 := by
    have : ((r1 >>> 1) &&& 15) = (r1 >>> 1) % 16 := Nat.and_two_pow_sub_one_eq_mod (r1 >>> 1) 4
    omega
  have hdiv : ((r1 >>> 1) &&& 15) / 2 = 0 ∨ ((r1 >>> 1) &&& 15) / 2 = 1 ∨
              ((r1 >>> 1) &&& 15) / 2 = 2 ∨ ((r1 >>> 1) &&& 15) / 2 = 3 ∨
              ((r1 >>> 1) &&& 15) / 2 = 4 ∨ ((r1 >>> 1) &&& 15) / 2 = 5 ∨
              ((r1 >>> 1) &&& 15) / 2 = 6 ∨ ((r1 >>> 1) &&& 15) / 2 = 7 := by omega
  rcases hdiv with hk | hk | hk | hk | hk | hk | hk | hk
  · exact chunk_sound 0 bs44_0 reach_chunk_0 score_chunk_0 r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5 hk
  · exact chunk_sound 1 bs44_1 reach_chunk_1 score_chunk_1 r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5 hk
  · exact chunk_sound 2 bs44_2 reach_chunk_2 score_chunk_2 r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5 hk
  · exact chunk_sound 3 bs44_3 reach_chunk_3 score_chunk_3 r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5 hk
  · exact chunk_sound 4 bs44_4 reach_chunk_4 score_chunk_4 r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5 hk
  · exact chunk_sound 5 bs44_5 reach_chunk_5 score_chunk_5 r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5 hk
  · exact chunk_sound 6 bs44_6 reach_chunk_6 score_chunk_6 r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5 hk
  · exact chunk_sound 7 bs44_7 reach_chunk_7 score_chunk_7 r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5 hk

-- =====================================================================
-- Bit-packing identities for sub33, sub24, sub42
-- =====================================================================

@[inline] private def pack2b (b0 b1 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0)

@[inline] private def pack3b (b0 b1 b2 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)

private theorem pack4_and7 (b0 b1 b2 b3 : Bool) : (pack4 b0 b1 b2 b3) &&& 7 = pack3b b0 b1 b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem pack4_shr1_and7 (b0 b1 b2 b3 : Bool) : ((pack4 b0 b1 b2 b3) >>> 1) &&& 7 = pack3b b1 b2 b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem pack4_and3 (b0 b1 b2 b3 : Bool) : (pack4 b0 b1 b2 b3) &&& 3 = pack2b b0 b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem pack4_shr1_and3 (b0 b1 b2 b3 : Bool) : ((pack4 b0 b1 b2 b3) >>> 1) &&& 3 = pack2b b1 b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem pack4_shr2_and3 (b0 b1 b2 b3 : Bool) : ((pack4 b0 b1 b2 b3) >>> 2) &&& 3 = pack2b b2 b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem sub_pack_ok :
    allLt 16 (fun c0 => allLt 16 (fun c1 => allLt 16 (fun c2 => allLt 16 (fun c3 =>
      let g := c0 ||| (c1 <<< 4) ||| (c2 <<< 8) ||| (c3 <<< 12)
      (sub33 g 0 0 == ((c0 &&& 7) ||| ((c1 &&& 7) <<< 3) ||| ((c2 &&& 7) <<< 6))) &&
      (sub33 g 0 1 == (((c0 >>> 1) &&& 7) ||| (((c1 >>> 1) &&& 7) <<< 3) ||| (((c2 >>> 1) &&& 7) <<< 6))) &&
      (sub33 g 1 0 == ((c1 &&& 7) ||| ((c2 &&& 7) <<< 3) ||| ((c3 &&& 7) <<< 6))) &&
      (sub33 g 1 1 == (((c1 >>> 1) &&& 7) ||| (((c2 >>> 1) &&& 7) <<< 3) ||| (((c3 >>> 1) &&& 7) <<< 6))) &&
      (sub24 g 0 == (c0 ||| (c1 <<< 4))) &&
      (sub24 g 1 == (c1 ||| (c2 <<< 4))) &&
      (sub24 g 2 == (c2 ||| (c3 <<< 4))) &&
      (sub42 g 0 == ((c0 &&& 3) ||| ((c1 &&& 3) <<< 2) ||| ((c2 &&& 3) <<< 4) ||| ((c3 &&& 3) <<< 6))) &&
      (sub42 g 1 == (((c0 >>> 1) &&& 3) ||| (((c1 >>> 1) &&& 3) <<< 2) ||| (((c2 >>> 1) &&& 3) <<< 4) ||| (((c3 >>> 1) &&& 3) <<< 6))) &&
      (sub42 g 2 == (((c0 >>> 2) &&& 3) ||| (((c1 >>> 2) &&& 3) <<< 2) ||| (((c2 >>> 2) &&& 3) <<< 4) ||| (((c3 >>> 2) &&& 3) <<< 6))))))) = true := by
  native_decide

private theorem sub_pack_spec (c0 c1 c2 c3 : Nat) (h0 : c0 < 16) (h1 : c1 < 16) (h2 : c2 < 16) (h3 : c3 < 16) :
    let g := c0 ||| (c1 <<< 4) ||| (c2 <<< 8) ||| (c3 <<< 12)
    sub33 g 0 0 = ((c0 &&& 7) ||| ((c1 &&& 7) <<< 3) ||| ((c2 &&& 7) <<< 6)) ∧
    sub33 g 0 1 = (((c0 >>> 1) &&& 7) ||| (((c1 >>> 1) &&& 7) <<< 3) ||| (((c2 >>> 1) &&& 7) <<< 6)) ∧
    sub33 g 1 0 = ((c1 &&& 7) ||| ((c2 &&& 7) <<< 3) ||| ((c3 &&& 7) <<< 6)) ∧
    sub33 g 1 1 = (((c1 >>> 1) &&& 7) ||| (((c2 >>> 1) &&& 7) <<< 3) ||| (((c3 >>> 1) &&& 7) <<< 6)) ∧
    sub24 g 0 = (c0 ||| (c1 <<< 4)) ∧
    sub24 g 1 = (c1 ||| (c2 <<< 4)) ∧
    sub24 g 2 = (c2 ||| (c3 <<< 4)) ∧
    sub42 g 0 = ((c0 &&& 3) ||| ((c1 &&& 3) <<< 2) ||| ((c2 &&& 3) <<< 4) ||| ((c3 &&& 3) <<< 6)) ∧
    sub42 g 1 = (((c0 >>> 1) &&& 3) ||| (((c1 >>> 1) &&& 3) <<< 2) ||| (((c2 >>> 1) &&& 3) <<< 4) ||| (((c3 >>> 1) &&& 3) <<< 6)) ∧
    sub42 g 2 = (((c0 >>> 2) &&& 3) ||| (((c1 >>> 2) &&& 3) <<< 2) ||| (((c2 >>> 2) &&& 3) <<< 4) ||| (((c3 >>> 2) &&& 3) <<< 6)) := by
  have h := allLt_spec 16 _ (allLt_spec 16 _ (allLt_spec 16 _ (allLt_spec 16 _ sub_pack_ok c0 h0) c1 h1) c2 h2) c3 h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
         h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

-- =====================================================================
-- Diagonal torus telescoping lemmas (reusing AgarDensity.Torus)
-- =====================================================================

private theorem sumTorus_diff_shiftDiag1 {X Y T : Nat} (hX : 0 < X) (hY : 0 < Y)
    (f : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => f x y t - f (incMod hX x) (incMod hY y) t) = 0 := by
  have h1 : sumTorus X Y T (fun x y t => f (incMod hX x) (incMod hY y) t) = sumTorus X Y T f := by
    rw [sumTorus_shiftX hX (fun x y t => f x (incMod hY y) t)]
    rw [sumTorus_shiftY hY f]
  have hsub : sumTorus X Y T (fun x y t => f x y t - f (incMod hX x) (incMod hY y) t) +
      sumTorus X Y T (fun x y t => f (incMod hX x) (incMod hY y) t) = sumTorus X Y T f := by
    rw [← sumTorus_add]
    congr 1; funext x y t; omega
  omega

private theorem sumTorus_diff_shiftDiag2 {X Y T : Nat} (hX : 0 < X) (hY : 0 < Y)
    (f : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => f (incMod hX x) y t - f x (incMod hY y) t) = 0 := by
  have h1 : sumTorus X Y T (fun x y t => f (incMod hX x) y t) = sumTorus X Y T f := sumTorus_shiftX hX f
  have h2 : sumTorus X Y T (fun x y t => f x (incMod hY y) t) = sumTorus X Y T f := sumTorus_shiftY hY f
  have hsub : sumTorus X Y T (fun x y t => f (incMod hX x) y t - f x (incMod hY y) t) +
      sumTorus X Y T (fun x y t => f x (incMod hY y) t) =
      sumTorus X Y T (fun x y t => f (incMod hX x) y t) := by
    rw [← sumTorus_add]
    congr 1; funext x y t; omega
  omega

-- =====================================================================
-- Connecting PeriodicAgar to score4x4x2 and telescoping on the torus
-- =====================================================================

section TorusProof44
variable {X Y T : Nat} (agar : PeriodicAgar X Y T)

private def row6At44 (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  pack6b
    (agar.cell (addMod agar.hX x 0) y t)
    (agar.cell (addMod agar.hX x 1) y t)
    (agar.cell (addMod agar.hX x 2) y t)
    (agar.cell (addMod agar.hX x 3) y t)
    (agar.cell (addMod agar.hX x 4) y t)
    (agar.cell (addMod agar.hX x 5) y t)

private def row4At44 (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  pack4
    (agar.cell (addMod agar.hX x 0) y t)
    (agar.cell (addMod agar.hX x 1) y t)
    (agar.cell (addMod agar.hX x 2) y t)
    (agar.cell (addMod agar.hX x 3) y t)

private def row3At44 (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  pack3b
    (agar.cell (addMod agar.hX x 0) y t)
    (agar.cell (addMod agar.hX x 1) y t)
    (agar.cell (addMod agar.hX x 2) y t)

private def row2At44 (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  pack2b
    (agar.cell (addMod agar.hX x 0) y t)
    (agar.cell (addMod agar.hX x 1) y t)

private theorem row4At44_lt (x : Fin X) (y : Fin Y) (t : Fin T) : row4At44 agar x y t < 16 :=
  pack4_lt _ _ _ _

private theorem mid4_row6At44 (x : Fin X) (y : Fin Y) (t : Fin T) :
    ((row6At44 agar x y t >>> 1) &&& 15) = row4At44 agar (incMod agar.hX x) y t := by
  unfold row6At44 row4At44
  rw [mid4_pack6b]
  simp only [incMod_addMod]

private theorem nextRow4_row6At44 (x : Fin X) (y : Fin Y) (t : Fin T) :
    nextRow4 (row6At44 agar x (addMod agar.hY y 0) t)
             (row6At44 agar x (addMod agar.hY y 1) t)
             (row6At44 agar x (addMod agar.hY y 2) t) =
      row4At44 agar (incMod agar.hX x) (addMod agar.hY y 1) (incMod agar.hT t) := by
  unfold nextRow4 row6At44 row4At44
  simp only [bit_pack6b_0, bit_pack6b_1, bit_pack6b_2, bit_pack6b_3, bit_pack6b_4, bit_pack6b_5]
  have h0 := agar.valid_forward x y t
  have h1 := agar.valid_forward (incMod agar.hX x) y t
  have h2 := agar.valid_forward (incMod agar.hX (incMod agar.hX x)) y t
  have h3 := agar.valid_forward (incMod agar.hX (incMod agar.hX (incMod agar.hX x))) y t
  simp only [incMod_addMod] at h1 h2 h3 ⊢
  rw [← h0, ← h1, ← h2, ← h3]

private def key33_44 (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  let t1 := incMod agar.hT t
  let g0 := row3At44 agar x (addMod agar.hY y 0) t |||
            (row3At44 agar x (addMod agar.hY y 1) t <<< 3) |||
            (row3At44 agar x (addMod agar.hY y 2) t <<< 6)
  let g1 := row3At44 agar x (addMod agar.hY y 0) t1 |||
            (row3At44 agar x (addMod agar.hY y 1) t1 <<< 3) |||
            (row3At44 agar x (addMod agar.hY y 2) t1 <<< 6)
  g0 ||| (g1 <<< 9)

private def key24_44 (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  let t1 := incMod agar.hT t
  let g0 := row4At44 agar x (addMod agar.hY y 0) t ||| (row4At44 agar x (addMod agar.hY y 1) t <<< 4)
  let g1 := row4At44 agar x (addMod agar.hY y 0) t1 ||| (row4At44 agar x (addMod agar.hY y 1) t1 <<< 4)
  g0 ||| (g1 <<< 8)

private def key42_44 (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  let t1 := incMod agar.hT t
  let g0 := row2At44 agar x (addMod agar.hY y 0) t |||
            (row2At44 agar x (addMod agar.hY y 1) t <<< 2) |||
            (row2At44 agar x (addMod agar.hY y 2) t <<< 4) |||
            (row2At44 agar x (addMod agar.hY y 3) t <<< 6)
  let g1 := row2At44 agar x (addMod agar.hY y 0) t1 |||
            (row2At44 agar x (addMod agar.hY y 1) t1 <<< 2) |||
            (row2At44 agar x (addMod agar.hY y 2) t1 <<< 4) |||
            (row2At44 agar x (addMod agar.hY y 3) t1 <<< 6)
  g0 ||| (g1 <<< 8)

private def keySlice44 (x : Fin X) (y : Fin Y) (t : Fin T) : Nat :=
  row4At44 agar x (addMod agar.hY y 0) t |||
  (row4At44 agar x (addMod agar.hY y 1) t <<< 4) |||
  (row4At44 agar x (addMod agar.hY y 2) t <<< 8) |||
  (row4At44 agar x (addMod agar.hY y 3) t <<< 12)

private theorem row4_and7 (x : Fin X) (y : Fin Y) (t : Fin T) :
    row4At44 agar x y t &&& 7 = row3At44 agar x y t :=
  pack4_and7 _ _ _ _

private theorem row4_shr1_and7 (x : Fin X) (y : Fin Y) (t : Fin T) :
    (row4At44 agar x y t >>> 1) &&& 7 = row3At44 agar (incMod agar.hX x) y t := by
  unfold row4At44 row3At44
  rw [pack4_shr1_and7]
  simp only [incMod_addMod]

private theorem row4_and3 (x : Fin X) (y : Fin Y) (t : Fin T) :
    row4At44 agar x y t &&& 3 = row2At44 agar x y t :=
  pack4_and3 _ _ _ _

private theorem row4_shr1_and3 (x : Fin X) (y : Fin Y) (t : Fin T) :
    (row4At44 agar x y t >>> 1) &&& 3 = row2At44 agar (incMod agar.hX x) y t := by
  unfold row4At44 row2At44
  rw [pack4_shr1_and3]
  simp only [incMod_addMod]

private theorem row4_shr2_and3 (x : Fin X) (y : Fin Y) (t : Fin T) :
    (row4At44 agar x y t >>> 2) &&& 3 = row2At44 agar (incMod agar.hX (incMod agar.hX x)) y t := by
  unfold row4At44 row2At44
  rw [pack4_shr2_and3]
  simp only [incMod_addMod]

private theorem score4x4x2_eq_potentials (x : Fin X) (y : Fin Y) (t : Fin T) :
    score4x4x2
      (row4At44 agar x (addMod agar.hY y 0) t)
      (row4At44 agar x (addMod agar.hY y 1) t)
      (row4At44 agar x (addMod agar.hY y 2) t)
      (row4At44 agar x (addMod agar.hY y 3) t)
      (row4At44 agar x (addMod agar.hY y 0) (incMod agar.hT t))
      (row4At44 agar x (addMod agar.hY y 1) (incMod agar.hT t))
      (row4At44 agar x (addMod agar.hY y 2) (incMod agar.hT t))
      (row4At44 agar x (addMod agar.hY y 3) (incMod agar.hT t)) =
      25000000 * (
        (if agar.cell (addMod agar.hX x 1) (addMod agar.hY y 1) t then 1 else 0) +
        (if agar.cell (addMod agar.hX x 2) (addMod agar.hY y 1) t then 1 else 0) +
        (if agar.cell (addMod agar.hX x 1) (addMod agar.hY y 2) t then 1 else 0) +
        (if agar.cell (addMod agar.hX x 2) (addMod agar.hY y 2) t then 1 else 0)) +
      (ft_44 (keySlice44 agar x y t) - ft_44 (keySlice44 agar x y (incMod agar.hT t))) +
      (fx1_44 (key33_44 agar x y t) - fx1_44 (key33_44 agar (incMod agar.hX x) y t)) +
      (fx2_44 (key33_44 agar x (incMod agar.hY y) t) - fx2_44 (key33_44 agar (incMod agar.hX x) (incMod agar.hY y) t)) +
      (fy1_44 (key33_44 agar x y t) - fy1_44 (key33_44 agar x (incMod agar.hY y) t)) +
      (fy2_44 (key33_44 agar (incMod agar.hX x) y t) - fy2_44 (key33_44 agar (incMod agar.hX x) (incMod agar.hY y) t)) +
      (fhy1_44 (key24_44 agar x y t) - fhy1_44 (key24_44 agar x (incMod agar.hY y) t)) +
      (fhy2_44 (key24_44 agar x (incMod agar.hY y) t) - fhy2_44 (key24_44 agar x (incMod agar.hY (incMod agar.hY y)) t)) +
      (fhx1_44 (key42_44 agar x y t) - fhx1_44 (key42_44 agar (incMod agar.hX x) y t)) +
      (fhx2_44 (key42_44 agar (incMod agar.hX x) y t) - fhx2_44 (key42_44 agar (incMod agar.hX (incMod agar.hX x)) y t)) +
      (fd1_44 (key33_44 agar x y t) - fd1_44 (key33_44 agar (incMod agar.hX x) (incMod agar.hY y) t)) +
      (fd2_44 (key33_44 agar (incMod agar.hX x) y t) - fd2_44 (key33_44 agar x (incMod agar.hY y) t)) := by
  have hs0 := sub_pack_spec _ _ _ _
    (row4At44_lt agar x (addMod agar.hY y 0) t)
    (row4At44_lt agar x (addMod agar.hY y 1) t)
    (row4At44_lt agar x (addMod agar.hY y 2) t)
    (row4At44_lt agar x (addMod agar.hY y 3) t)
  have hs1 := sub_pack_spec _ _ _ _
    (row4At44_lt agar x (addMod agar.hY y 0) (incMod agar.hT t))
    (row4At44_lt agar x (addMod agar.hY y 1) (incMod agar.hT t))
    (row4At44_lt agar x (addMod agar.hY y 2) (incMod agar.hT t))
    (row4At44_lt agar x (addMod agar.hY y 3) (incMod agar.hT t))
  unfold score4x4x2
  dsimp only
  rw [hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2.1, hs0.2.2.2.2.1, hs0.2.2.2.2.2.1, hs0.2.2.2.2.2.2.1,
      hs0.2.2.2.2.2.2.2.1, hs0.2.2.2.2.2.2.2.2.1, hs0.2.2.2.2.2.2.2.2.2]
  rw [hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1,
      hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2.2]
  simp only [row4_and7, row4_shr1_and7, row4_and3, row4_shr1_and3, row4_shr2_and3]
  unfold key33_44 key24_44 key42_44 keySlice44
  simp only [incMod_addMod]
  unfold row4At44
  simp only [bit_pack4_1, bit_pack4_2]

private theorem pointwise_potential_44_le (x : Fin X) (y : Fin Y) (t : Fin T) :
    25000000 * (
      (if agar.cell (addMod agar.hX x 1) (addMod agar.hY y 1) t then 1 else 0) +
      (if agar.cell (addMod agar.hX x 2) (addMod agar.hY y 1) t then 1 else 0) +
      (if agar.cell (addMod agar.hX x 1) (addMod agar.hY y 2) t then 1 else 0) +
      (if agar.cell (addMod agar.hX x 2) (addMod agar.hY y 2) t then 1 else 0)) +
    (ft_44 (keySlice44 agar x y t) - ft_44 (keySlice44 agar x y (incMod agar.hT t))) +
    (fx1_44 (key33_44 agar x y t) - fx1_44 (key33_44 agar (incMod agar.hX x) y t)) +
    (fx2_44 (key33_44 agar x (incMod agar.hY y) t) - fx2_44 (key33_44 agar (incMod agar.hX x) (incMod agar.hY y) t)) +
    (fy1_44 (key33_44 agar x y t) - fy1_44 (key33_44 agar x (incMod agar.hY y) t)) +
    (fy2_44 (key33_44 agar (incMod agar.hX x) y t) - fy2_44 (key33_44 agar (incMod agar.hX x) (incMod agar.hY y) t)) +
    (fhy1_44 (key24_44 agar x y t) - fhy1_44 (key24_44 agar x (incMod agar.hY y) t)) +
    (fhy2_44 (key24_44 agar x (incMod agar.hY y) t) - fhy2_44 (key24_44 agar x (incMod agar.hY (incMod agar.hY y)) t)) +
    (fhx1_44 (key42_44 agar x y t) - fhx1_44 (key42_44 agar (incMod agar.hX x) y t)) +
    (fhx2_44 (key42_44 agar (incMod agar.hX x) y t) - fhx2_44 (key42_44 agar (incMod agar.hX (incMod agar.hX x)) y t)) +
    (fd1_44 (key33_44 agar x y t) - fd1_44 (key33_44 agar (incMod agar.hX x) (incMod agar.hY y) t)) +
    (fd2_44 (key33_44 agar (incMod agar.hX x) y t) - fd2_44 (key33_44 agar x (incMod agar.hY y) t)) ≤ 51034547 := by
  let x' := decMod agar.hX x
  let y' := decMod agar.hY y
  have hx' : incMod agar.hX x' = x := incMod_decMod agar.hX x
  have hy' : incMod agar.hY y' = y := incMod_decMod agar.hY y
  have h := score4x4x2_le_of_6x6
    (row6At44 agar x' (addMod agar.hY y' 0) t)
    (row6At44 agar x' (addMod agar.hY y' 1) t)
    (row6At44 agar x' (addMod agar.hY y' 2) t)
    (row6At44 agar x' (addMod agar.hY y' 3) t)
    (row6At44 agar x' (addMod agar.hY y' 4) t)
    (row6At44 agar x' (addMod agar.hY y' 5) t)
    (pack6b_lt _ _ _ _ _ _) (pack6b_lt _ _ _ _ _ _) (pack6b_lt _ _ _ _ _ _)
    (pack6b_lt _ _ _ _ _ _) (pack6b_lt _ _ _ _ _ _) (pack6b_lt _ _ _ _ _ _)
  rw [mid4_row6At44, mid4_row6At44, mid4_row6At44, mid4_row6At44] at h
  have hn0 := nextRow4_row6At44 agar x' y' t
  have hn1 := nextRow4_row6At44 agar x' (incMod agar.hY y') t
  have hn2 := nextRow4_row6At44 agar x' (incMod agar.hY (incMod agar.hY y')) t
  have hn3 := nextRow4_row6At44 agar x' (incMod agar.hY (incMod agar.hY (incMod agar.hY y'))) t
  simp only [incMod_addMod] at hn1 hn2 hn3
  rw [hn0, hn1, hn2, hn3] at h
  have ha1 : addMod agar.hY y' 1 = addMod agar.hY y 0 := by rw [← hy', addMod_succ, addMod_zero, addMod_zero]
  have ha2 : addMod agar.hY y' 2 = addMod agar.hY y 1 := by rw [← hy', incMod_addMod]
  have ha3 : addMod agar.hY y' 3 = addMod agar.hY y 2 := by rw [← hy', incMod_addMod]
  have ha4 : addMod agar.hY y' 4 = addMod agar.hY y 3 := by rw [← hy', incMod_addMod]
  rw [hx', ha1, ha2, ha3, ha4] at h
  rw [score4x4x2_eq_potentials] at h
  exact h

/-- Main Certified 4×4×2 Theorem (World Record):
    Every doubly-periodic B3/S23 oscillating agar (for ALL spatial periods X, Y ≥ 1
    and ALL temporal periods T ≥ 1) has average live-cell density
    ≤ 51034547 / 100000000 = 0.51034547,
    strictly beating both 16/31 ≈ 0.516129 and 88/171 ≈ 0.514620 by -0.0042744. -/
theorem agar_density_bound_4x4x2 :
    100000000 * agar.liveCount ≤ 51034547 * ((X : Int) * (Y : Int) * (T : Int)) := by
  have hsum := sumTorus_le_const _ 51034547 (pointwise_potential_44_le agar)
  simp only [sumTorus_add] at hsum
  rw [sumTorus_diff_shiftT agar.hT (fun x y t => ft_44 (keySlice44 agar x y t)),
      sumTorus_diff_shiftX agar.hX (fun x y t => fx1_44 (key33_44 agar x y t)),
      sumTorus_diff_shiftX agar.hX (fun x y t => fx2_44 (key33_44 agar x (incMod agar.hY y) t)),
      sumTorus_diff_shiftY agar.hY (fun x y t => fy1_44 (key33_44 agar x y t)),
      sumTorus_diff_shiftY agar.hY (fun x y t => fy2_44 (key33_44 agar (incMod agar.hX x) y t)),
      sumTorus_diff_shiftY agar.hY (fun x y t => fhy1_44 (key24_44 agar x y t)),
      sumTorus_diff_shiftY agar.hY (fun x y t => fhy2_44 (key24_44 agar x (incMod agar.hY y) t)),
      sumTorus_diff_shiftX agar.hX (fun x y t => fhx1_44 (key42_44 agar x y t)),
      sumTorus_diff_shiftX agar.hX (fun x y t => fhx2_44 (key42_44 agar (incMod agar.hX x) y t)),
      sumTorus_diff_shiftDiag1 agar.hX agar.hY (fun x y t => fd1_44 (key33_44 agar x y t)),
      sumTorus_diff_shiftDiag2 agar.hX agar.hY (fun x y t => fd2_44 (key33_44 agar x y t))] at hsum
  simp only [Int.add_zero] at hsum
  rw [sumTorus_mul, sumTorus_add, sumTorus_add, sumTorus_add] at hsum
  have hx1 : ∀ (x : Fin X), addMod agar.hX x 1 = incMod agar.hX x := fun x => by rw [addMod_succ, addMod_zero]
  have hx2 : ∀ (x : Fin X), addMod agar.hX x 2 = incMod agar.hX (incMod agar.hX x) := fun x => by
    rw [addMod_succ, addMod_succ, addMod_zero]
  have hy1 : ∀ (y : Fin Y), addMod agar.hY y 1 = incMod agar.hY y := fun y => by rw [addMod_succ, addMod_zero]
  have hy2 : ∀ (y : Fin Y), addMod agar.hY y 2 = incMod agar.hY (incMod agar.hY y) := fun y => by
    rw [addMod_succ, addMod_succ, addMod_zero]
  have hs11 :
      sumTorus X Y T (fun x y t => if agar.cell (addMod agar.hX x 1) (addMod agar.hY y 1) t then (1 : Int) else 0) =
      agar.liveCount := by
    unfold PeriodicAgar.liveCount; simp only [hx1, hy1]
    rw [sumTorus_shiftX agar.hX (fun x y t => if agar.cell x (incMod agar.hY y) t then (1 : Int) else 0)]
    rw [sumTorus_shiftY agar.hY (fun x y t => if agar.cell x y t then (1 : Int) else 0)]
  have hs21 :
      sumTorus X Y T (fun x y t => if agar.cell (addMod agar.hX x 2) (addMod agar.hY y 1) t then (1 : Int) else 0) =
      agar.liveCount := by
    unfold PeriodicAgar.liveCount; simp only [hx2, hy1]
    rw [sumTorus_shiftX agar.hX (fun x y t => if agar.cell (incMod agar.hX x) (incMod agar.hY y) t then (1 : Int) else 0)]
    rw [sumTorus_shiftX agar.hX (fun x y t => if agar.cell x (incMod agar.hY y) t then (1 : Int) else 0)]
    rw [sumTorus_shiftY agar.hY (fun x y t => if agar.cell x y t then (1 : Int) else 0)]
  have hs12 :
      sumTorus X Y T (fun x y t => if agar.cell (addMod agar.hX x 1) (addMod agar.hY y 2) t then (1 : Int) else 0) =
      agar.liveCount := by
    unfold PeriodicAgar.liveCount; simp only [hx1, hy2]
    rw [sumTorus_shiftX agar.hX (fun x y t => if agar.cell x (incMod agar.hY (incMod agar.hY y)) t then (1 : Int) else 0)]
    rw [sumTorus_shiftY agar.hY (fun x y t => if agar.cell x (incMod agar.hY y) t then (1 : Int) else 0)]
    rw [sumTorus_shiftY agar.hY (fun x y t => if agar.cell x y t then (1 : Int) else 0)]
  have hs22 :
      sumTorus X Y T (fun x y t => if agar.cell (addMod agar.hX x 2) (addMod agar.hY y 2) t then (1 : Int) else 0) =
      agar.liveCount := by
    unfold PeriodicAgar.liveCount; simp only [hx2, hy2]
    rw [sumTorus_shiftX agar.hX (fun x y t => if agar.cell (incMod agar.hX x) (incMod agar.hY (incMod agar.hY y)) t then (1 : Int) else 0)]
    rw [sumTorus_shiftX agar.hX (fun x y t => if agar.cell x (incMod agar.hY (incMod agar.hY y)) t then (1 : Int) else 0)]
    rw [sumTorus_shiftY agar.hY (fun x y t => if agar.cell x (incMod agar.hY y) t then (1 : Int) else 0)]
    rw [sumTorus_shiftY agar.hY (fun x y t => if agar.cell x y t then (1 : Int) else 0)]
  rw [hs11, hs21, hs12, hs22] at hsum
  omega

end TorusProof44

end AgarDensity
