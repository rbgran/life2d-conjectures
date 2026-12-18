/-
  Formally verified 64-bit bitboard B3/S23 simulator and certificate checkers.
  Zero sorry, zero native_decide — every soundness theorem is kernel-checked!
-/
import LineDieout.Theory

namespace LineDieout

/-! ### 64-bit bit-parallel Life step (lifeWord) and its bit-level soundness proof -/

@[inline] def lifeWord
    (tl tc tr ml mc mr bl bc br : UInt64) : UInt64 :=
  let a0 := (tc <<< 1) ||| (tl >>> 63)
  let a1 := tc
  let a2 := (tc >>> 1) ||| (tr <<< 63)
  let a3 := (mc <<< 1) ||| (ml >>> 63)
  let a4 := (mc >>> 1) ||| (mr <<< 63)
  let a5 := (bc <<< 1) ||| (bl >>> 63)
  let a6 := bc
  let a7 := (bc >>> 1) ||| (br <<< 63)
  let x0 := a0 ^^^ a1; let s0 := x0 ^^^ a2; let c0 := (a0 &&& a1) ||| (x0 &&& a2)
  let x1 := a3 ^^^ a4; let s1 := x1 ^^^ a5; let c1 := (a3 &&& a4) ||| (x1 &&& a5)
  let s2 := a6 ^^^ a7; let c2 := a6 &&& a7
  let xs := s0 ^^^ s1; let b0 := xs ^^^ s2; let c3 := (s0 &&& s1) ||| (xs &&& s2)
  let xc := c0 ^^^ c1; let d0 := xc ^^^ c2; let e0 := (c0 &&& c1) ||| (xc &&& c2)
  let b1 := d0 ^^^ c3
  let c4 := d0 &&& c3
  let b2 := e0 ||| c4
  (~~~b2) &&& b1 &&& (b0 ||| mc)

def lifeBit (a0 a1 a2 a3 a4 a5 a6 a7 mc : Bool) : Bool :=
  let x0 := xor a0 a1; let s0 := xor x0 a2; let c0 := (a0 && a1) || (x0 && a2)
  let x1 := xor a3 a4; let s1 := xor x1 a5; let c1 := (a3 && a4) || (x1 && a5)
  let s2 := xor a6 a7; let c2 := a6 && a7
  let xs := xor s0 s1; let b0 := xor xs s2; let c3 := (s0 && s1) || (xs && s2)
  let xc := xor c0 c1; let d0 := xor xc c2; let e0 := (c0 && c1) || (xc && c2)
  let b1 := xor d0 c3
  let c4 := d0 && c3
  let b2 := e0 || c4
  (!b2) && b1 && (b0 || mc)

theorem lifeBit_eq_ruleB3S23 (a0 a1 a2 a3 a4 a5 a6 a7 mc : Bool) :
    lifeBit a0 a1 a2 a3 a4 a5 a6 a7 mc =
    ruleB3S23 mc (b2n a0 + b2n a1 + b2n a2 + b2n a3 + b2n a4 + b2n a5 + b2n a6 + b2n a7) := by
  revert a0 a1 a2 a3 a4 a5 a6 a7 mc
  decide

@[inline] def getBit (w : UInt64) (i : Nat) : Bool :=
  w.toBitVec.getLsbD i

theorem getBit_and (a b : UInt64) (i : Nat) :
    getBit (a &&& b) i = (getBit a i && getBit b i) := by
  simp [getBit]

theorem getBit_or (a b : UInt64) (i : Nat) :
    getBit (a ||| b) i = (getBit a i || getBit b i) := by
  simp [getBit]

theorem getBit_xor (a b : UInt64) (i : Nat) :
    getBit (a ^^^ b) i = xor (getBit a i) (getBit b i) := by
  simp [getBit]

theorem getBit_not (a : UInt64) (i : Nat) (hi : i < 64) :
    getBit (~~~a) i = !getBit a i := by
  simp [getBit, hi]

theorem bitvec_getLsbD_ge {n : Nat} (v : BitVec n) {i : Nat} (h : n ≤ i) :
    v.getLsbD i = false := by
  have hlt : v.toNat < 2 ^ i := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) h)
  simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

theorem getBit_shl1_or_shr63 (c l : UInt64) (i : Nat) (hi : i < 64) :
    getBit ((c <<< 1) ||| (l >>> 63)) i = if i = 0 then getBit l 63 else getBit c (i - 1) := by
  simp only [getBit, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, UInt64.toBitVec_ofNat]
  by_cases hz : i = 0
  · subst hz; simp
  · have hnot : ¬ (i < 1) := by omega
    have h64 : 64 ≤ 63 + i := by omega
    simp [hz, hnot, hi, bitvec_getLsbD_ge _ h64]; rfl

theorem getBit_shr1_or_shl63 (c r : UInt64) (i : Nat) (hi : i < 64) :
    getBit ((c >>> 1) ||| (r <<< 63)) i = if i = 63 then getBit r 0 else getBit c (i + 1) := by
  simp only [getBit, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, UInt64.toBitVec_ofNat]
  by_cases h63 : i = 63
  · subst h63; simp
  · have hlt : i < 63 := by omega
    have h1 : 1 + i = i + 1 := by omega
    simp [h63, hlt, hi, h1]

theorem getBit_lifeWord (tl tc tr ml mc mr bl bc br : UInt64) (i : Nat) (hi : i < 64) :
    getBit (lifeWord tl tc tr ml mc mr bl bc br) i =
    ruleB3S23 (getBit mc i) (
      b2n (if i = 0 then getBit tl 63 else getBit tc (i - 1)) +
      b2n (getBit tc i) +
      b2n (if i = 63 then getBit tr 0 else getBit tc (i + 1)) +
      b2n (if i = 0 then getBit ml 63 else getBit mc (i - 1)) +
      b2n (if i = 63 then getBit mr 0 else getBit mc (i + 1)) +
      b2n (if i = 0 then getBit bl 63 else getBit bc (i - 1)) +
      b2n (getBit bc i) +
      b2n (if i = 63 then getBit br 0 else getBit bc (i + 1))) := by
  unfold lifeWord
  dsimp only
  simp only [getBit_and, getBit_xor, getBit_not _ _ hi,
    getBit_shl1_or_shr63 _ _ _ hi, getBit_shr1_or_shl63 _ _ _ hi, getBit_or]
  exact lifeBit_eq_ruleB3S23 _ _ _ _ _ _ _ _ _

theorem getBit_zero (i : Nat) : getBit 0 i = false := by
  simp [getBit]

/-! ### Helper for bounded Bool universal quantification -/

def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => p k && go k
  go n

theorem allLt_iff (n : Nat) (p : Nat → Bool) :
    allLt n p = true ↔ ∀ i, i < n → p i = true := by
  unfold allLt
  induction n with
  | zero => simp [allLt.go]
  | succ n ih =>
    simp only [allLt.go, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hn, hlt⟩ i hi
      by_cases heq : i = n
      · subst heq; exact hn
      · exact hlt i (by omega)
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-! ### y-Symmetric Bitboard Grid (SymGrid) -/

structure SymGrid where
  ww : Nat
  h  : Nat
  xOff : Int
  data : Array UInt64
  deriving Repr, BEq

@[inline] def SymGrid.wordAt (g : SymGrid) (y w : Nat) : UInt64 :=
  if y < g.h ∧ w < g.ww then
    let idx := y * g.ww + w
    if h : idx < g.data.size then g.data[idx] else 0
  else 0

def SymGrid.toConfig (g : SymGrid) (x y : Int) : Bool :=
  let ay := y.natAbs
  if ay < g.h ∧ g.xOff ≤ x then
    let dx := (x - g.xOff).toNat
    let w := dx / 64
    let b := dx % 64
    if w < g.ww then getBit (g.wordAt ay w) b else false
  else false

theorem SymGrid.toConfig_sym_y (g : SymGrid) (x y : Int) :
    g.toConfig x (-y) = g.toConfig x y := by
  simp [SymGrid.toConfig, Int.natAbs_neg]

def SymGrid.checkBorder (g : SymGrid) : Bool :=
  g.ww ≥ 2 && g.h ≥ 2 && g.data.size == g.h * g.ww &&
  allLt g.h (fun y => g.wordAt y 0 == 0 && g.wordAt y (g.ww - 1) == 0) &&
  allLt g.ww (fun w => g.wordAt (g.h - 1) w == 0)

def SymGrid.step (g : SymGrid) : SymGrid :=
  { g with
    data := Array.ofFn fun (idx : Fin (g.h * g.ww)) =>
      let y := idx.val / g.ww
      let w := idx.val % g.ww
      let ym := if y == 0 then 1 else y - 1
      let yp := y + 1
      let wl (row : Nat) := if w == 0 then 0 else g.wordAt row (w - 1)
      let wc (row : Nat) := g.wordAt row w
      let wr (row : Nat) := g.wordAt row (w + 1)
      lifeWord (wl ym) (wc ym) (wr ym) (wl y) (wc y) (wr y) (wl yp) (wc yp) (wr yp) }

theorem SymGrid.wordAt_step (g : SymGrid) (y w : Nat) (hy : y < g.h) (hw : w < g.ww) :
    g.step.wordAt y w =
      let ym := if y == 0 then 1 else y - 1
      let yp := y + 1
      let wl (row : Nat) := if w == 0 then 0 else g.wordAt row (w - 1)
      let wc (row : Nat) := g.wordAt row w
      let wr (row : Nat) := g.wordAt row (w + 1)
      lifeWord (wl ym) (wc ym) (wr ym) (wl y) (wc y) (wr y) (wl yp) (wc yp) (wr yp) := by
  change (if y < g.h ∧ w < g.ww then
    let idx := y * g.ww + w
    if h : idx < g.step.data.size then g.step.data[idx] else 0
  else 0) = _
  dsimp only [SymGrid.step]
  have hidx : y * g.ww + w < g.h * g.ww := by
    have : y * g.ww + w < (y + 1) * g.ww := by rw [Nat.succ_mul]; omega
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right g.ww hy)
  have hdiv : (y * g.ww + w) / g.ww = y := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, Nat.add_zero]
  have hmod : (y * g.ww + w) % g.ww = w := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  simp only [hy, hw, and_self, ↓reduceIte, Array.size_ofFn, hidx, ↓reduceDIte,
    Array.getElem_ofFn, hdiv, hmod]

theorem SymGrid.toConfig_false_of_border (g : SymGrid) (hb : g.checkBorder = true) :
    (∀ x y : Int, y.natAbs ≥ g.h - 1 → g.toConfig x y = false) ∧
    (∀ x y : Int, x < g.xOff + 64 → g.toConfig x y = false) ∧
    (∀ x y : Int, x ≥ g.xOff + ((g.ww - 1) * 64 : Nat) → g.toConfig x y = false) := by
  unfold SymGrid.checkBorder at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allLt_iff] at hb
  obtain ⟨⟨⟨⟨hww, hh⟩, _⟩, hlr⟩, htop⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · intro x y hy
    unfold SymGrid.toConfig; dsimp only
    split
    · rename_i hcond
      have heq : y.natAbs = g.h - 1 := by omega
      rw [heq]
      split
      · rename_i hw
        rw [htop _ hw]; exact getBit_zero _
      · rfl
    · rfl
  · intro x y hx
    unfold SymGrid.toConfig; dsimp only
    split
    · rename_i hcond
      have hw0 : (x - g.xOff).toNat / 64 = 0 := by omega
      rw [hw0]
      split
      · rw [(hlr _ hcond.1).1]; exact getBit_zero _
      · rfl
    · rfl
  · intro x y hx
    unfold SymGrid.toConfig; dsimp only
    split
    · rename_i hcond
      split
      · rename_i hw
        have hwlast : (x - g.xOff).toNat / 64 = g.ww - 1 := by omega
        rw [hwlast, (hlr _ hcond.1).2]; exact getBit_zero _
      · rfl
    · rfl

theorem SymGrid.step_sound (g : SymGrid) (hb : g.checkBorder = true) :
    g.step.toConfig = LineDieout.step g.toConfig := by
  have hb' := hb
  unfold SymGrid.checkBorder at hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allLt_iff] at hb'
  obtain ⟨⟨⟨⟨hww, hh⟩, _⟩, _⟩, _⟩ := hb'
  have ⟨hby, hbxL, hbxR⟩ := SymGrid.toConfig_false_of_border g hb
  funext x y
  suffices hpos : ∀ (x : Int) (yn : Nat), g.step.toConfig x (yn : Int) = LineDieout.step g.toConfig x (yn : Int) by
    cases Int.le_total 0 y with
    | inl hge =>
      have : y = (y.natAbs : Int) := by omega
      rw [this]; exact hpos x y.natAbs
    | inr hle =>
      have : y = -((y.natAbs : Int)) := by omega
      rw [this, SymGrid.toConfig_sym_y, step_sym_y (SymGrid.toConfig_sym_y g)]
      exact hpos x y.natAbs
  intro x yn
  by_cases hin : yn < g.h ∧ g.xOff ≤ x ∧ (x - g.xOff).toNat / 64 < g.ww
  · obtain ⟨hyn, hxge, hwlt⟩ := hin
    let dx := (x - g.xOff).toNat
    let w := dx / 64
    let b := dx % 64
    have hwlt' : w < g.ww := hwlt
    have hb64 : b < 64 := Nat.mod_lt _ (by omega)
    have hstep_cfg : g.step.toConfig x (yn : Int) = getBit (g.step.wordAt yn w) b := by
      unfold SymGrid.toConfig
      have h1 : (yn : Int).natAbs = yn := Int.natAbs_natCast yn
      have h2 : g.step.h = g.h := rfl
      have h3 : g.step.ww = g.ww := rfl
      have h4 : g.step.xOff = g.xOff := rfl
      rw [h1, h2, h3, h4]
      simp [hyn, hxge, hwlt, dx, w, b]
    rw [hstep_cfg, SymGrid.wordAt_step g yn w hyn hwlt]
    dsimp only
    rw [getBit_lifeWord _ _ _ _ _ _ _ _ _ b hb64]
    have hcell : ∀ (ox : Int) (oy : Int),
        -1 ≤ ox → ox ≤ 1 → -1 ≤ oy → oy ≤ 1 →
        let y' : Nat := if oy = -1 then (if yn = 0 then 1 else yn - 1) else if oy = 0 then yn else yn + 1
        g.toConfig (x + ox) ((yn : Int) + oy) =
          if ox = -1 then (if b = 0 then getBit (if w == 0 then 0 else g.wordAt y' (w - 1)) 63 else getBit (g.wordAt y' w) (b - 1))
          else if ox = 0 then getBit (g.wordAt y' w) b
          else (if b = 63 then getBit (g.wordAt y' (w + 1)) 0 else getBit (g.wordAt y' w) (b + 1)) := by
      intro ox oy hox1 hox2 hoy1 hoy2
      dsimp only
      have hyabs : ((yn : Int) + oy).natAbs =
          if oy = -1 then (if yn = 0 then 1 else yn - 1) else if oy = 0 then yn else yn + 1 := by
        by_cases h1 : oy = -1
        · subst h1; by_cases h2 : yn = 0 <;> simp [h2] <;> omega
        · by_cases h2 : oy = 0
          · subst h2; simp
          · have h3 : oy = 1 := by omega
            subst h3; simp [show ¬((1 : Int) = -1) by omega, show ¬((1 : Int) = 0) by omega]; omega
      unfold SymGrid.toConfig; dsimp only
      rw [hyabs]
      generalize (if oy = -1 then if yn = 0 then 1 else yn - 1 else if oy = 0 then yn else yn + 1) = y'
      by_cases hy' : y' < g.h
      · by_cases hoxm : ox = -1
        · subst hoxm; simp only [↓reduceIte]
          by_cases hbz : b = 0
          · by_cases hwz : w = 0
            · have hxlt : ¬ (g.xOff ≤ x + -1) := by omega
              simp [hy', hxlt, hbz, hwz, getBit_zero]
            · have hxge' : g.xOff ≤ x + -1 := by omega
              have hdiv : (x + -1 - g.xOff).toNat / 64 = w - 1 := by omega
              have hmod : (x + -1 - g.xOff).toNat % 64 = 63 := by omega
              have hw' : w - 1 < g.ww := by omega
              have hne : (w == 0) = false := beq_false_of_ne hwz
              simp [hy', hxge', hdiv, hmod, hw', hbz, hne]
          · have hxge' : g.xOff ≤ x + -1 := by omega
            have hdiv : (x + -1 - g.xOff).toNat / 64 = w := by omega
            have hmod : (x + -1 - g.xOff).toNat % 64 = b - 1 := by omega
            simp [hy', hxge', hdiv, hmod, hwlt', hbz]
        · by_cases hox0 : ox = 0
          · subst hox0
            simp [hy', hxge, hwlt, dx, w, b]
          · have hoxp : ox = 1 := by omega
            subst hoxp
            have hxge' : g.xOff ≤ x + 1 := by omega
            simp only [show ¬((1 : Int) = -1) by omega, show ¬((1 : Int) = 0) by omega, ↓reduceIte]
            by_cases hb63 : b = 63
            · have hdiv : (x + 1 - g.xOff).toNat / 64 = w + 1 := by omega
              have hmod : (x + 1 - g.xOff).toNat % 64 = 0 := by omega
              by_cases hw1 : w + 1 < g.ww
              · simp [hy', hxge', hdiv, hmod, hw1, hb63]
              · simp [hy', hxge', hdiv, hw1, hb63, SymGrid.wordAt, getBit_zero]
            · have hdiv : (x + 1 - g.xOff).toNat / 64 = w := by omega
              have hmod : (x + 1 - g.xOff).toNat % 64 = b + 1 := by omega
              simp [hy', hxge', hdiv, hmod, hwlt', hb63]
      · have hw0 : ∀ w', g.wordAt y' w' = 0 := by intro w'; simp [SymGrid.wordAt, hy']
        simp only [hy', false_and, ↓reduceIte]
        by_cases hoxm : ox = -1
        · by_cases hbz : b = 0
          · by_cases hwz : w = 0 <;> simp [hoxm, hbz, hwz, hw0, getBit_zero]
          · simp [hoxm, hbz, hw0, getBit_zero]
        · by_cases hox0 : ox = 0
          · simp [hox0, hw0, getBit_zero]
          · by_cases hb63 : b = 63 <;> simp [hoxm, hox0, hb63, hw0, getBit_zero]
    unfold LineDieout.step nCount
    have e00 := hcell 0 0 (by omega) (by omega) (by omega) (by omega)
    have emm := hcell (-1) (-1) (by omega) (by omega) (by omega) (by omega)
    have e0m := hcell 0 (-1) (by omega) (by omega) (by omega) (by omega)
    have epm := hcell 1 (-1) (by omega) (by omega) (by omega) (by omega)
    have em0 := hcell (-1) 0 (by omega) (by omega) (by omega) (by omega)
    have ep0 := hcell 1 0 (by omega) (by omega) (by omega) (by omega)
    have emp := hcell (-1) 1 (by omega) (by omega) (by omega) (by omega)
    have e0p := hcell 0 1 (by omega) (by omega) (by omega) (by omega)
    have epp := hcell 1 1 (by omega) (by omega) (by omega) (by omega)
    simp only [Int.add_zero, ← Int.sub_eq_add_neg, ↓reduceIte,
      show ¬((1 : Int) = -1) by omega,
      show ¬((1 : Int) = 0) by omega, show ¬((0 : Int) = -1) by omega] at e00 emm e0m epm em0 ep0 emp e0p epp
    rw [e00, emm, e0m, epm, em0, ep0, emp, e0p, epp]
    by_cases hynz : yn = 0 <;> simp [hynz]
  · have hlhs : g.step.toConfig x (yn : Int) = false := by
      unfold SymGrid.toConfig; dsimp only
      have h1 : (yn : Int).natAbs = yn := Int.natAbs_natCast yn
      rw [h1]
      split
      · rename_i hcond
        split
        · rename_i hw; exfalso; exact hin ⟨hcond.1, hcond.2, hw⟩
        · rfl
      · rfl
    have hrhs : LineDieout.step g.toConfig x (yn : Int) = false := by
      apply step_false_of_nbhd_false
      intro ox oy hox1 hox2 hoy1 hoy2
      by_cases hyn : yn ≥ g.h
      · exact hby (x + ox) ((yn : Int) + oy) (by omega)
      · by_cases hxL : x < g.xOff
        · exact hbxL (x + ox) ((yn : Int) + oy) (by omega)
        · have hxR : x ≥ g.xOff + (g.ww * 64 : Nat) := by omega
          exact hbxR (x + ox) ((yn : Int) + oy) (by omega)
    rw [hlhs, hrhs]

end LineDieout
