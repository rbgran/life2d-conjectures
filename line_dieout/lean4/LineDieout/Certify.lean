/-
  Formally verified certificate checkers for die-out, periodicity, and escaping diagonal fleets.
  Zero sorry, zero native_decide in this module!
-/
import LineDieout.FastSim

namespace LineDieout

/-! ### Iterated SymGrid simulation -/

def simSym : SymGrid → Nat → Option SymGrid
  | g, 0 => some g
  | g, k + 1 => if g.checkBorder then simSym g.step k else none

theorem simSym_sound (g : SymGrid) (t : Nat) (g' : SymGrid) :
    simSym g t = some g' → g'.toConfig = steps t g.toConfig := by
  induction t generalizing g with
  | zero => intro h; simp [simSym] at h; subst h; rfl
  | succ t ih =>
    intro h; unfold simSym at h
    cases hb : g.checkBorder with
    | false => simp [hb] at h
    | true =>
      simp [hb] at h
      rw [steps_succ, ← SymGrid.step_sound g hb]
      exact ih g.step h

/-! ### Initial 1×n line grid -/

theorem getBit_one_shl (k i : Nat) (hk : k < 64) (hi : i < 64) :
    getBit ((1 : UInt64) <<< UInt64.ofNat k) i = decide (i = k) := by
  simp only [getBit, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat]
  by_cases hik : i = k
  · subst hik; simp [hi]; omega
  · simp [hik]; omega

def lineWord (n : Nat) (xOff : Int) (w : Nat) : UInt64 :=
  let rec go (b : Nat) (acc : UInt64) : UInt64 :=
    match b with
    | 0 => acc
    | b' + 1 =>
      let x : Int := xOff + ((w * 64 + b' : Nat) : Int)
      let acc' := if 0 ≤ x ∧ x < (n : Int) then acc ||| ((1 : UInt64) <<< UInt64.ofNat b') else acc
      go b' acc'
  go 64 0

theorem getBit_lineWord_go (n : Nat) (xOff : Int) (w : Nat) (k : Nat) (hk : k ≤ 64) (acc : UInt64) (i : Nat) (hi : i < 64) :
    getBit (lineWord.go n xOff w k acc) i =
    (getBit acc i || (decide (i < k) && decide (0 ≤ xOff + ((w * 64 + i : Nat) : Int) ∧ xOff + ((w * 64 + i : Nat) : Int) < (n : Int)))) := by
  induction k generalizing acc with
  | zero => simp [lineWord.go]
  | succ k ih =>
    unfold lineWord.go; dsimp only
    rw [ih (by omega)]
    have hk64 : k < 64 := by omega
    by_cases hcond : 0 ≤ xOff + ((w * 64 + k : Nat) : Int) ∧ xOff + ((w * 64 + k : Nat) : Int) < (n : Int)
    · simp only [hcond, and_self, ↓reduceIte, getBit_or, getBit_one_shl k i hk64 hi]
      by_cases hik : i = k
      · subst hik
        have h1 : decide (i < i) = false := decide_eq_false (by omega)
        have h2 : decide (i < i + 1) = true := decide_eq_true (by omega)
        have h3 : decide (0 ≤ xOff + ((w * 64 + i : Nat) : Int) ∧ xOff + ((w * 64 + i : Nat) : Int) < (n : Int)) = true := decide_eq_true hcond
        rw [decide_eq_true rfl, Bool.or_true, h1, h2, h3]; simp
      · have hne : decide (i = k) = false := decide_eq_false hik
        have hiff : decide (i < k) = decide (i < k + 1) := by
          by_cases hlt : i < k <;> simp [hlt, show i < k + 1 ↔ i < k by omega]
        rw [hne, Bool.or_false, hiff]
    · simp only [hcond, ↓reduceIte]
      by_cases hik : i = k
      · subst hik
        have h1 : decide (i < i) = false := decide_eq_false (by omega)
        have h3 : decide (0 ≤ xOff + ((w * 64 + i : Nat) : Int) ∧ xOff + ((w * 64 + i : Nat) : Int) < (n : Int)) = false := decide_eq_false hcond
        rw [h1, h3]; simp
      · have hiff : decide (i < k) = decide (i < k + 1) := by
          by_cases hlt : i < k <;> simp [hlt, show i < k + 1 ↔ i < k by omega]
        rw [hiff]

theorem getBit_lineWord (n : Nat) (xOff : Int) (w i : Nat) (hi : i < 64) :
    getBit (lineWord n xOff w) i =
    decide (0 ≤ xOff + ((w * 64 + i : Nat) : Int) ∧ xOff + ((w * 64 + i : Nat) : Int) < (n : Int)) := by
  unfold lineWord
  rw [getBit_lineWord_go n xOff w 64 (by omega) 0 i hi, getBit_zero, Bool.false_or, decide_eq_true hi, Bool.true_and]

def initLineGrid (n padW h : Nat) : SymGrid :=
  let ww := 2 * padW + (n + 63) / 64 + 2
  let xOff : Int := -((padW * 64 : Nat) : Int)
  { ww := ww, h := h, xOff := xOff,
    data := Array.ofFn fun (idx : Fin (h * ww)) =>
      if idx.val / ww == 0 then lineWord n xOff (idx.val % ww) else 0 }

theorem initLineGrid_sound (n padW h : Nat) (hh : h ≥ 1) :
    (initLineGrid n padW h).toConfig = lineConfig n := by
  funext x y
  unfold SymGrid.toConfig initLineGrid lineConfig; dsimp only
  by_cases hy : y = 0
  · subst hy
    have h0 : (0 : Int).natAbs = 0 := rfl
    rw [h0]
    by_cases hxge : -((padW * 64 : Nat) : Int) ≤ x
    · by_cases hw : (x - -((padW * 64 : Nat) : Int)).toNat / 64 < 2 * padW + (n + 63) / 64 + 2
      · have h0h : 0 < h := by omega
        simp only [h0h, hxge, and_self, ↓reduceIte, hw, true_and]
        unfold SymGrid.wordAt; dsimp only
        have hidx : 0 * (2 * padW + (n + 63) / 64 + 2) + (x - -((padW * 64 : Nat) : Int)).toNat / 64 < h * (2 * padW + (n + 63) / 64 + 2) := by
          have h1 : 0 * (2 * padW + (n + 63) / 64 + 2) + (x - -((padW * 64 : Nat) : Int)).toNat / 64 < 1 * (2 * padW + (n + 63) / 64 + 2) := by omega
          exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hh)
        have hdiv : (0 * (2 * padW + (n + 63) / 64 + 2) + (x - -((padW * 64 : Nat) : Int)).toNat / 64) / (2 * padW + (n + 63) / 64 + 2) = 0 := by
          rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hw]
        have hmod : (0 * (2 * padW + (n + 63) / 64 + 2) + (x - -((padW * 64 : Nat) : Int)).toNat / 64) % (2 * padW + (n + 63) / 64 + 2) = (x - -((padW * 64 : Nat) : Int)).toNat / 64 := by
          rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hw]
        simp only [h0h, hw, and_self, ↓reduceIte, Array.size_ofFn, hidx, ↓reduceDIte, Array.getElem_ofFn, hdiv, hmod, beq_self_eq_true]
        rw [getBit_lineWord _ _ _ _ (Nat.mod_lt _ (by omega))]
        have hxid : -((padW * 64 : Nat) : Int) + (((x - -((padW * 64 : Nat) : Int)).toNat / 64 * 64 + (x - -((padW * 64 : Nat) : Int)).toNat % 64 : Nat) : Int) = x := by omega
        rw [hxid]
      · have hnot : ¬ (0 ≤ x ∧ x < (n : Int)) := by omega
        simp only [hw, hnot, ↓reduceIte, true_and, decide_false, ite_self]
    · have hnot : ¬ (0 ≤ x ∧ x < (n : Int)) := by omega
      simp only [hxge, hnot, and_false, ↓reduceIte, decide_false]
  · simp only [hy, false_and, decide_false]
    split
    · rename_i hcond
      split
      · rename_i hw
        unfold SymGrid.wordAt; dsimp only
        have hpos : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
        have hidx : y.natAbs * (2 * padW + (n + 63) / 64 + 2) + (x - -((padW * 64 : Nat) : Int)).toNat / 64 < h * (2 * padW + (n + 63) / 64 + 2) := by
          have h1 : y.natAbs * (2 * padW + (n + 63) / 64 + 2) + (x - -((padW * 64 : Nat) : Int)).toNat / 64 < (y.natAbs + 1) * (2 * padW + (n + 63) / 64 + 2) := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hw _
          exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hcond.1)
        have hdiv : (y.natAbs * (2 * padW + (n + 63) / 64 + 2) + (x - -((padW * 64 : Nat) : Int)).toNat / 64) / (2 * padW + (n + 63) / 64 + 2) = y.natAbs := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, Nat.add_zero]
        simp only [hcond.1, hw, and_self, ↓reduceIte, Array.size_ofFn, hidx, ↓reduceDIte, Array.getElem_ofFn, hdiv, beq_false_of_ne hpos]
        exact getBit_zero _
      · rfl
    · rfl

/-! ### Certificate 1: Die-out & Certificate 2: Periodicity -/

def SymGrid.isEmpty (g : SymGrid) : Bool :=
  allLt g.h fun y => allLt g.ww fun w => g.wordAt y w == 0

theorem SymGrid.isEmpty_sound (g : SymGrid) (h : g.isEmpty = true) :
    ∀ x y, g.toConfig x y = false := by
  unfold SymGrid.isEmpty at h
  simp only [allLt_iff, beq_iff_eq] at h
  intro x y
  unfold SymGrid.toConfig; dsimp only
  split
  · rename_i hcond
    split
    · rename_i hw; rw [h _ hcond.1 _ hw]; exact getBit_zero _
    · rfl
  · rfl

theorem SymGrid.not_isEmpty_sound (g : SymGrid) (h : g.isEmpty = false) :
    ∃ x y, g.toConfig x y = true := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x y, g.toConfig x y = false := by
    intro x y
    cases hv : g.toConfig x y with
    | false => rfl
    | true => exact False.elim (hno ⟨x, y, hv⟩)
  have hempty : g.isEmpty = true := by
    unfold SymGrid.isEmpty
    rw [allLt_iff]; intro y hy
    rw [allLt_iff]; intro w hw
    rw [beq_iff_eq]
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hcfg := hall (g.xOff + ((w * 64 + i : Nat) : Int)) (y : Int)
    unfold SymGrid.toConfig at hcfg; dsimp only at hcfg
    have hy' : (y : Int).natAbs = y := Int.natAbs_natCast y
    have hxge : g.xOff ≤ g.xOff + ((w * 64 + i : Nat) : Int) := by omega
    have hdiv : (g.xOff + ((w * 64 + i : Nat) : Int) - g.xOff).toNat / 64 = w := by omega
    have hmod : (g.xOff + ((w * 64 + i : Nat) : Int) - g.xOff).toNat % 64 = i := by omega
    simp only [hy', hy, hxge, and_self, ↓reduceIte, hdiv, hw, hmod] at hcfg
    simpa [getBit] using hcfg
  rw [hempty] at h; exact Bool.noConfusion h

def SymGrid.sameWords (g₁ g₂ : SymGrid) : Bool :=
  g₁.ww == g₂.ww && g₁.h == g₂.h && g₁.xOff == g₂.xOff &&
  allLt g₁.h fun y => allLt g₁.ww fun w => g₁.wordAt y w == g₂.wordAt y w

theorem SymGrid.sameWords_sound (g₁ g₂ : SymGrid) (h : g₁.sameWords g₂ = true) :
    g₁.toConfig = g₂.toConfig := by
  unfold SymGrid.sameWords at h
  simp only [Bool.and_eq_true, beq_iff_eq, allLt_iff] at h
  obtain ⟨⟨⟨hww, hh⟩, hxOff⟩, hwords⟩ := h
  funext x y
  unfold SymGrid.toConfig; dsimp only
  rw [← hww, ← hh, ← hxOff]
  split
  · rename_i hcond
    split
    · rename_i hw; rw [hwords _ hcond.1 _ hw]
    · rfl
  · rfl

def checkDiesOut (n padW h t : Nat) : Bool :=
  if h ≥ 1 then
    match simSym (initLineGrid n padW h) t with
    | some g' => g'.isEmpty
    | none => false
  else false

theorem checkDiesOut_sound (n padW h t : Nat) (hok : checkDiesOut n padW h t = true) :
    diesOut (lineConfig n) := by
  unfold checkDiesOut at hok
  split at hok
  · rename_i hh
    cases hsim : simSym (initLineGrid n padW h) t with
    | none => simp [hsim] at hok
    | some g' =>
      simp [hsim] at hok
      refine ⟨t, ?_⟩
      have hcfg := simSym_sound _ t g' hsim
      rw [initLineGrid_sound n padW h hh] at hcfg
      rw [← hcfg]
      exact g'.isEmpty_sound hok
  · exact Bool.noConfusion hok

def checkPeriodic (n padW h t₀ p : Nat) : Bool :=
  if h ≥ 1 ∧ p > 0 then
    match simSym (initLineGrid n padW h) t₀ with
    | none => false
    | some g₀ =>
      if g₀.isEmpty then false
      else match simSym g₀ p with
        | none => false
        | some g₁ => g₀.sameWords g₁
  else false

theorem checkPeriodic_sound (n padW h t₀ p : Nat) (hok : checkPeriodic n padW h t₀ p = true) :
    survives (lineConfig n) := by
  unfold checkPeriodic at hok
  split at hok
  · rename_i hcond
    cases hsim0 : simSym (initLineGrid n padW h) t₀ with
    | none => simp [hsim0] at hok
    | some g₀ =>
      simp only [hsim0] at hok
      cases hemp : g₀.isEmpty with
      | true => simp [hemp] at hok
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hok
        cases hsim1 : simSym g₀ p with
        | none => simp [hsim1] at hok
        | some g₁ =>
          simp only [hsim1] at hok
          have hc0 := simSym_sound _ t₀ g₀ hsim0
          rw [initLineGrid_sound n padW h hcond.1] at hc0
          have hc1 := simSym_sound g₀ p g₁ hsim1
          have hsame := SymGrid.sameWords_sound g₀ g₁ hok
          apply survives_of_steps t₀
          rw [← hc0]
          exact periodic_survives hcond.2 (g₀.not_isEmpty_sound hemp) (by rw [← hc1, hsame])
  · exact Bool.noConfusion hok

/-! ### Certificate 3: Small BoxGrid & Escaping Diagonal Fleet Checker -/

structure BoxGrid where
  x0 : Int
  y0 : Int
  w  : Nat
  h  : Nat
  data : Array Bool
  deriving Repr, BEq

@[inline] def BoxGrid.cellAt (b : BoxGrid) (ix iy : Nat) : Bool :=
  if ix < b.w ∧ iy < b.h then (b.data[iy * b.w + ix]?).getD false else false

def BoxGrid.toConfig (b : BoxGrid) (x y : Int) : Bool :=
  if b.x0 ≤ x ∧ b.y0 ≤ y then
    let ix := (x - b.x0).toNat
    let iy := (y - b.y0).toNat
    b.cellAt ix iy
  else false

def BoxGrid.checkBorder (b : BoxGrid) : Bool :=
  b.w ≥ 2 && b.h ≥ 2 &&
  allLt b.w (fun ix => !b.cellAt ix 0 && !b.cellAt ix (b.h - 1)) &&
  allLt b.h (fun iy => !b.cellAt 0 iy && !b.cellAt (b.w - 1) iy)

def BoxGrid.step (b : BoxGrid) : BoxGrid :=
  { b with
    data := Array.ofFn fun (idx : Fin (b.h * b.w)) =>
      let iy := idx.val / b.w
      let ix := idx.val % b.w
      let g (dx dy : Int) : Bool :=
        let x' : Int := (ix : Int) + dx
        let y' : Int := (iy : Int) + dy
        if 0 ≤ x' ∧ 0 ≤ y' then b.cellAt x'.toNat y'.toNat else false
      let n := b2n (g (-1) (-1)) + b2n (g 0 (-1)) + b2n (g 1 (-1)) +
               b2n (g (-1) 0)                     + b2n (g 1 0) +
               b2n (g (-1) 1)    + b2n (g 0 1)    + b2n (g 1 1)
      ruleB3S23 (b.cellAt ix iy) n }

theorem BoxGrid.cellAt_step (b : BoxGrid) (ix iy : Nat) (hx : ix < b.w) (hy : iy < b.h) :
    b.step.cellAt ix iy =
      let g (dx dy : Int) : Bool :=
        let x' : Int := (ix : Int) + dx
        let y' : Int := (iy : Int) + dy
        if 0 ≤ x' ∧ 0 ≤ y' then b.cellAt x'.toNat y'.toNat else false
      let n := b2n (g (-1) (-1)) + b2n (g 0 (-1)) + b2n (g 1 (-1)) +
               b2n (g (-1) 0)                     + b2n (g 1 0) +
               b2n (g (-1) 1)    + b2n (g 0 1)    + b2n (g 1 1)
      ruleB3S23 (b.cellAt ix iy) n := by
  change (if ix < b.w ∧ iy < b.h then (b.step.data[iy * b.w + ix]?).getD false else false) = _
  dsimp only [BoxGrid.step]
  have hidx : iy * b.w + ix < b.h * b.w := by
    have : iy * b.w + ix < (iy + 1) * b.w := by rw [Nat.succ_mul]; omega
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right b.w hy)
  have hdiv : (iy * b.w + ix) / b.w = iy := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
  have hmod : (iy * b.w + ix) % b.w = ix := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  simp only [hx, hy, and_self, ↓reduceIte, Array.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some, hdiv, hmod]

theorem BoxGrid.step_sound (b : BoxGrid) (hb : b.checkBorder = true) :
    b.step.toConfig = LineDieout.step b.toConfig := by
  unfold BoxGrid.checkBorder at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', allLt_iff] at hb
  obtain ⟨⟨⟨hw2, hh2⟩, htb⟩, hlr⟩ := hb
  funext x y
  by_cases hin : b.x0 ≤ x ∧ b.y0 ≤ y ∧ (x - b.x0).toNat < b.w ∧ (y - b.y0).toNat < b.h
  · obtain ⟨hx0, hy0, hxw, hyh⟩ := hin
    have hlhs : b.step.toConfig x y = b.step.cellAt (x - b.x0).toNat (y - b.y0).toNat := by
      simp [BoxGrid.toConfig, BoxGrid.step, hx0, hy0]
    rw [hlhs, BoxGrid.cellAt_step b _ _ hxw hyh]
    dsimp only
    have hnb : ∀ (dx dy : Int),
        (if 0 ≤ ((x - b.x0).toNat : Int) + dx ∧ 0 ≤ ((y - b.y0).toNat : Int) + dy
         then b.cellAt (((x - b.x0).toNat : Int) + dx).toNat (((y - b.y0).toNat : Int) + dy).toNat
         else false) = b.toConfig (x + dx) (y + dy) := by
      intro dx dy
      unfold BoxGrid.toConfig
      have hiff : (0 ≤ ((x - b.x0).toNat : Int) + dx ∧ 0 ≤ ((y - b.y0).toNat : Int) + dy) ↔ (b.x0 ≤ x + dx ∧ b.y0 ≤ y + dy) := by omega
      by_cases hcond : b.x0 ≤ x + dx ∧ b.y0 ≤ y + dy
      · have hcond' := hiff.mpr hcond
        simp only [hcond', hcond]
        have ex : (((x - b.x0).toNat : Int) + dx).toNat = (x + dx - b.x0).toNat := by omega
        have ey : (((y - b.y0).toNat : Int) + dy).toNat = (y + dy - b.y0).toNat := by omega
        rw [ex, ey]
      · have hcond' : ¬ (0 ≤ ((x - b.x0).toNat : Int) + dx ∧ 0 ≤ ((y - b.y0).toNat : Int) + dy) := mt hiff.mp hcond
        simp only [hcond', hcond, ↓reduceIte]
    have hc : b.cellAt (x - b.x0).toNat (y - b.y0).toNat = b.toConfig x y := by
      simp [BoxGrid.toConfig, hx0, hy0]
    rw [hnb (-1) (-1), hnb 0 (-1), hnb 1 (-1), hnb (-1) 0, hnb 1 0, hnb (-1) 1, hnb 0 1, hnb 1 1, hc]
    simp only [LineDieout.step, nCount, Int.add_zero, ← Int.sub_eq_add_neg]
  · have hlhs : b.step.toConfig x y = false := by
      unfold BoxGrid.toConfig BoxGrid.cellAt
      by_cases h1 : b.step.x0 ≤ x ∧ b.step.y0 ≤ y
      · have h2 : ¬ ((x - b.step.x0).toNat < b.step.w ∧ (y - b.step.y0).toNat < b.step.h) :=
          fun h2 => hin ⟨h1.1, h1.2, h2.1, h2.2⟩
        simp only [h1, h2, ↓reduceIte, ite_self]
      · simp only [h1, ↓reduceIte]
    have hrhs : LineDieout.step b.toConfig x y = false := by
      apply step_false_of_nbhd_false
      intro dx dy hdx1 hdx2 hdy1 hdy2
      unfold BoxGrid.toConfig
      split
      · rename_i h1
        dsimp only
        by_cases h2 : (x + dx - b.x0).toNat < b.w ∧ (y + dy - b.y0).toNat < b.h
        · have hborder : (x + dx - b.x0).toNat = 0 ∨ (x + dx - b.x0).toNat = b.w - 1 ∨
                         (y + dy - b.y0).toNat = 0 ∨ (y + dy - b.y0).toNat = b.h - 1 := by omega
          rcases hborder with h0 | h1' | h2' | h3'
          · rw [h0]; exact (hlr _ h2.2).1
          · rw [h1']; exact (hlr _ h2.2).2
          · rw [h2']; exact (htb _ h2.1).1
          · rw [h3']; exact (htb _ h2.1).2
        · unfold BoxGrid.cellAt; simp [h2]
      · rfl
    rw [hlhs, hrhs]

/-! ### Helper for SymGrid live-cell iteration and Fleet checking -/

def SymGrid.allLive (g : SymGrid) (p : Int → Int → Bool) : Bool :=
  allLt g.h fun y => allLt g.ww fun w =>
    let wd := g.wordAt y w
    if wd == 0 then true
    else allLt 64 fun b =>
      if getBit wd b then
        let x := g.xOff + ((w * 64 + b : Nat) : Int)
        p x (y : Int) && p x (-(y : Int))
      else true

theorem SymGrid.allLive_sound (g : SymGrid) (p : Int → Int → Bool) (h : g.allLive p = true) :
    ∀ x y : Int, g.toConfig x y = true → p x y = true := by
  unfold SymGrid.allLive at h
  simp only [allLt_iff] at h
  intro x y hlive
  unfold SymGrid.toConfig at hlive; dsimp only at hlive
  split at hlive
  · rename_i hcond
    split at hlive
    · rename_i hw
      have hrow := h y.natAbs hcond.1 ((x - g.xOff).toNat / 64) hw
      by_cases hwd0 : g.wordAt y.natAbs ((x - g.xOff).toNat / 64) == 0
      · have h0 : g.wordAt y.natAbs ((x - g.xOff).toNat / 64) = 0 := eq_of_beq hwd0
        rw [h0, getBit_zero] at hlive; exact Bool.noConfusion hlive
      · simp only [hwd0, Bool.false_eq_true, ↓reduceIte, allLt_iff] at hrow
        have hbit := hrow ((x - g.xOff).toNat % 64) (Nat.mod_lt _ (by omega))
        simp only [hlive, ↓reduceIte, Bool.and_eq_true] at hbit
        have hxid : g.xOff + (((x - g.xOff).toNat / 64 * 64 + (x - g.xOff).toNat % 64 : Nat) : Int) = x := by omega
        rw [hxid] at hbit
        cases Int.le_total 0 y with
        | inl hge =>
          have hy : (y.natAbs : Int) = y := by omega
          rw [hy] at hbit; exact hbit.1
        | inr hle =>
          have hy : -(y.natAbs : Int) = y := by omega
          rw [hy] at hbit; exact hbit.2
    · exact Bool.noConfusion hlive
  · exact Bool.noConfusion hlive

def BoxGrid.allLive (b : BoxGrid) (p : Int → Int → Bool) : Bool :=
  allLt b.h fun iy => allLt b.w fun ix =>
    if b.cellAt ix iy then p (b.x0 + (ix : Int)) (b.y0 + (iy : Int)) else true

theorem BoxGrid.allLive_sound (b : BoxGrid) (p : Int → Int → Bool) (h : b.allLive p = true) :
    ∀ x y : Int, b.toConfig x y = true → p x y = true := by
  unfold BoxGrid.allLive at h
  simp only [allLt_iff] at h
  intro x y hlive
  unfold BoxGrid.toConfig at hlive
  split at hlive
  · rename_i hge
    dsimp only at hlive
    unfold BoxGrid.cellAt at hlive
    split at hlive
    · rename_i hlt
      have hc := h (y - b.y0).toNat hlt.2 (x - b.x0).toNat hlt.1
      have hcell : b.cellAt (x - b.x0).toNat (y - b.y0).toNat = true := by
        unfold BoxGrid.cellAt; simp [hlt, hlive]
      simp only [hcell, ↓reduceIte] at hc
      have ex : b.x0 + ((x - b.x0).toNat : Int) = x := by omega
      have ey : b.y0 + ((y - b.y0).toNat : Int) = y := by omega
      rwa [ex, ey] at hc
    · exact Bool.noConfusion hlive
  · exact Bool.noConfusion hlive

def BoxGrid.isNonEmpty (b : BoxGrid) : Bool :=
  !allLt b.h (fun iy => allLt b.w (fun ix => !b.cellAt ix iy))

theorem BoxGrid.isNonEmpty_sound (b : BoxGrid) (h : b.isNonEmpty = true) :
    ∃ x y, b.toConfig x y = true := by
  apply Classical.byContradiction
  intro hno
  have hall : allLt b.h (fun iy => allLt b.w (fun ix => !b.cellAt ix iy)) = true := by
    rw [allLt_iff]; intro iy hiy
    rw [allLt_iff]; intro ix hix
    cases hv : b.cellAt ix iy with
    | false => rfl
    | true =>
      apply False.elim (hno ⟨b.x0 + (ix : Int), b.y0 + (iy : Int), ?_⟩)
      unfold BoxGrid.toConfig
      have hge : b.x0 ≤ b.x0 + (ix : Int) ∧ b.y0 ≤ b.y0 + (iy : Int) := by omega
      have ex : (b.x0 + (ix : Int) - b.x0).toNat = ix := by omega
      have ey : (b.y0 + (iy : Int) - b.y0).toNat = iy := by omega
      simp [hge, ex, ey, hv]
  unfold BoxGrid.isNonEmpty at h; rw [hall] at h; exact Bool.noConfusion h

def BoxGrid.equalsShift (f4 f0 : BoxGrid) (dx dy : Int) : Bool :=
  allLt f4.h (fun iy => allLt f4.w fun ix =>
    let x := f4.x0 + (ix : Int); let y := f4.y0 + (iy : Int)
    f4.cellAt ix iy == f0.toConfig (x - dx) (y - dy)) &&
  allLt f0.h (fun iy => allLt f0.w fun ix =>
    let x := f0.x0 + (ix : Int); let y := f0.y0 + (iy : Int)
    f0.cellAt ix iy == f4.toConfig (x + dx) (y + dy))

theorem BoxGrid.equalsShift_sound (f4 f0 : BoxGrid) (dx dy : Int)
    (h : f4.equalsShift f0 dx dy = true) :
    ∀ x y : Int, f4.toConfig x y = f0.toConfig (x - dx) (y - dy) := by
  unfold BoxGrid.equalsShift at h
  simp only [Bool.and_eq_true, allLt_iff, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  intro x y
  by_cases hin4 : f4.x0 ≤ x ∧ f4.y0 ≤ y ∧ (x - f4.x0).toNat < f4.w ∧ (y - f4.y0).toNat < f4.h
  · obtain ⟨hx0, hy0, hxw, hyh⟩ := hin4
    have hc := h1 (y - f4.y0).toNat hyh (x - f4.x0).toNat hxw
    have ex : f4.x0 + ((x - f4.x0).toNat : Int) = x := by omega
    have ey : f4.y0 + ((y - f4.y0).toNat : Int) = y := by omega
    rw [ex, ey] at hc
    simpa [BoxGrid.toConfig, hx0, hy0] using hc
  · have h4f : f4.toConfig x y = false := by
      unfold BoxGrid.toConfig BoxGrid.cellAt
      split
      · rename_i ha; dsimp only; split; (rename_i hb; exfalso; exact hin4 ⟨ha.1, ha.2, hb.1, hb.2⟩); rfl
      · rfl
    rw [h4f]
    by_cases hin0 : f0.x0 ≤ x - dx ∧ f0.y0 ≤ y - dy ∧ (x - dx - f0.x0).toNat < f0.w ∧ (y - dy - f0.y0).toNat < f0.h
    · obtain ⟨hx0, hy0, hxw, hyh⟩ := hin0
      have hc := h2 (y - dy - f0.y0).toNat hyh (x - dx - f0.x0).toNat hxw
      have ex : f0.x0 + ((x - dx - f0.x0).toNat : Int) = x - dx := by omega
      have ey : f0.y0 + ((y - dy - f0.y0).toNat : Int) = y - dy := by omega
      rw [ex, ey] at hc
      have ex2 : x - dx + dx = x := by omega
      have ey2 : y - dy + dy = y := by omega
      rw [ex2, ey2, h4f] at hc
      have h0f : f0.toConfig (x - dx) (y - dy) = false := by
        simpa [BoxGrid.toConfig, hx0, hy0] using hc
      rw [h0f]
    · have h0f : f0.toConfig (x - dx) (y - dy) = false := by
        unfold BoxGrid.toConfig BoxGrid.cellAt
        split
        · rename_i ha; dsimp only; split; (rename_i hb; exfalso; exact hin0 ⟨ha.1, ha.2, hb.1, hb.2⟩); rfl
        · rfl
      rw [h0f]

def extractFleetBox (g : SymGrid) (M : Int) : Option BoxGrid :=
  Id.run do
    let mut found := false
    let mut minX : Int := 0
    let mut maxX : Int := 0
    let mut minY : Int := 0
    let mut maxY : Int := 0
    for y in [0 : g.h] do
      for w in [0 : g.ww] do
        let wd := g.wordAt y w
        if wd != 0 then
          for b in [0 : 64] do
            if getBit wd b then
              let x : Int := g.xOff + ((w * 64 + b : Nat) : Int)
              let yi : Int := (y : Int)
              if yi - x ≥ M + 5 then
                if !found then found := true; minX := x; maxX := x; minY := yi; maxY := yi
                else
                  if x < minX then minX := x
                  if x > maxX then maxX := x
                  if yi < minY then minY := yi
                  if yi > maxY then maxY := yi
              if y > 0 && (-yi) - x ≥ M + 5 then
                let nyi := -yi
                if !found then found := true; minX := x; maxX := x; minY := nyi; maxY := nyi
                else
                  if x < minX then minX := x
                  if x > maxX then maxX := x
                  if nyi < minY then minY := nyi
                  if nyi > maxY then maxY := nyi
    if !found then return none
    let x0 := minX - 5
    let y0 := minY - 5
    let bw := (maxX - minX).toNat + 11
    let bh := (maxY - minY).toNat + 11
    let data := Array.ofFn fun (idx : Fin (bh * bw)) =>
      let iy := idx.val / bw
      let ix := idx.val % bw
      let x := x0 + (ix : Int)
      let y := y0 + (iy : Int)
      decide (y - x ≥ M + 5) && g.toConfig x y
    return some { x0 := x0, y0 := y0, w := bw, h := bh, data := data }

def checkFleetOnGrid (g : SymGrid) (M dx dy : Int) : Bool :=
  if dy - dx != 2 then false
  else if !g.allLive (fun x y => !(decide (M < y - x) && decide (y - x < M + 5))) then false
  else match extractFleetBox g M with
  | none => false
  | some f0 =>
    -- Verify f0.toConfig matches (decide (y - x ≥ M + 5) && g.toConfig x y) everywhere:
    let hmatch := g.allLive (fun x y =>
      if y - x ≥ M + 5 then
        f0.x0 ≤ x && f0.y0 ≤ y && (x - f0.x0).toNat < f0.w && (y - f0.y0).toNat < f0.h &&
        f0.cellAt (x - f0.x0).toNat (y - f0.y0).toNat
      else true) &&
      allLt f0.h (fun iy => allLt f0.w fun ix =>
        let x := f0.x0 + (ix : Int); let y := f0.y0 + (iy : Int)
        f0.cellAt ix iy == (decide (y - x ≥ M + 5) && g.toConfig x y))
    if !hmatch || !f0.isNonEmpty || !f0.checkBorder then false
    else
      let f1 := f0.step
      if !f1.checkBorder || !f1.allLive (fun x y => decide (y - x ≥ M + 6)) then false
      else
        let f2 := f1.step
        if !f2.checkBorder || !f2.allLive (fun x y => decide (y - x ≥ M + 6)) then false
        else
          let f3 := f2.step
          if !f3.checkBorder || !f3.allLive (fun x y => decide (y - x ≥ M + 7)) then false
          else
            let f4 := f3.step
            f4.equalsShift f0 dx dy

theorem checkFleetOnGrid_sound (g : SymGrid) (M dx dy : Int)
    (hok : checkFleetOnGrid g M dx dy = true) :
    HasEscapingFleet g.toConfig M dx dy := by
  unfold checkFleetOnGrid at hok
  split at hok; · exact Bool.noConfusion hok
  rename_i hsp'
  have hsp : dy - dx = 2 := by simp at hsp'; exact hsp'
  split at hok; · exact Bool.noConfusion hok
  rename_i hgap'
  have hgap_b : g.allLive (fun x y => !(decide (M < y - x) && decide (y - x < M + 5))) = true := by
    cases hv : g.allLive (fun x y => !(decide (M < y - x) && decide (y - x < M + 5))) <;> simp_all
  cases hex : extractFleetBox g M with
  | none => simp [hex] at hok
  | some f0 =>
    simp only [hex] at hok
    split at hok; · exact Bool.noConfusion hok
    rename_i hpre
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hpre
    obtain ⟨⟨hmatch, hne⟩, hb0⟩ := hpre
    simp only [Bool.and_eq_true] at hmatch
    obtain ⟨hm1, hm2⟩ := hmatch
    -- Prove f0.toConfig = (fun x y => decide (y - x ≥ M + 5) && g.toConfig x y)!
    have hf0_eq : f0.toConfig = (fun x y => decide (y - x ≥ M + 5) && g.toConfig x y) := by
      funext x y
      by_cases hin : f0.x0 ≤ x ∧ f0.y0 ≤ y ∧ (x - f0.x0).toNat < f0.w ∧ (y - f0.y0).toNat < f0.h
      · obtain ⟨hx0, hy0, hxw, hyh⟩ := hin
        simp only [allLt_iff, beq_iff_eq] at hm2
        have hc := hm2 (y - f0.y0).toNat hyh (x - f0.x0).toNat hxw
        have ex : f0.x0 + ((x - f0.x0).toNat : Int) = x := by omega
        have ey : f0.y0 + ((y - f0.y0).toNat : Int) = y := by omega
        rw [ex, ey] at hc
        simpa [BoxGrid.toConfig, hx0, hy0] using hc
      · have h0f : f0.toConfig x y = false := by
          unfold BoxGrid.toConfig BoxGrid.cellAt
          split
          · rename_i ha; dsimp only; split; (rename_i hb; exfalso; exact hin ⟨ha.1, ha.2, hb.1, hb.2⟩); rfl
          · rfl
        rw [h0f]
        cases hg : g.toConfig x y with
        | false => simp
        | true =>
          by_cases hd : y - x ≥ M + 5
          · have hlive := g.allLive_sound _ hm1 x y hg
            simp only [hd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hlive
            exfalso; exact hin ⟨hlive.1.1.1.1, hlive.1.1.1.2, hlive.1.1.2, hlive.1.2⟩
          · simp [hd]
    split at hok; · exact Bool.noConfusion hok
    rename_i hstep1
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hstep1
    obtain ⟨hb1, ha1⟩ := hstep1
    split at hok; · exact Bool.noConfusion hok
    rename_i hstep2
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hstep2
    obtain ⟨hb2, ha2⟩ := hstep2
    split at hok; · exact Bool.noConfusion hok
    rename_i hstep3
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hstep3
    obtain ⟨hb3, ha3⟩ := hstep3
    -- Now link f1, f2, f3, f4 to steps 1, 2, 3, 4 of f0.toConfig!
    have hs1 : f0.step.toConfig = step f0.toConfig := BoxGrid.step_sound f0 hb0
    have hs2 : f0.step.step.toConfig = steps 2 f0.toConfig := by
      rw [BoxGrid.step_sound _ hb1, hs1]; rfl
    have hs3 : f0.step.step.step.toConfig = steps 3 f0.toConfig := by
      rw [BoxGrid.step_sound _ hb2, hs2, steps_succ' 2]
    have hs4 : f0.step.step.step.step.toConfig = steps 4 f0.toConfig := by
      rw [BoxGrid.step_sound _ hb3, hs3, steps_succ' 3]
    refine ⟨hsp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y h1 h2
      cases hv : g.toConfig x y with
      | false => rfl
      | true =>
        have := g.allLive_sound _ hgap_b x y hv
        simp [h1, h2] at this
    · obtain ⟨x₀, y₀, hf⟩ := f0.isNonEmpty_sound hne
      rw [hf0_eq] at hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      exact ⟨x₀, y₀, hf.1, hf.2⟩
    · intro x y hv; rw [← hf0_eq, ← hs1] at hv
      have := f0.step.allLive_sound _ ha1 x y hv; simpa using this
    · intro x y hv; rw [← hf0_eq, ← hs2] at hv
      have := f0.step.step.allLive_sound _ ha2 x y hv; simpa using this
    · intro x y hv; rw [← hf0_eq, ← hs3] at hv
      have := f0.step.step.step.allLive_sound _ ha3 x y hv; simpa using this
    · intro x y; rw [← hf0_eq, ← hs4]
      have heq := BoxGrid.equalsShift_sound _ f0 dx dy hok x y
      rw [heq, hf0_eq]

def checkFleet (n padW h t₀ : Nat) (M dx dy : Int) : Bool :=
  if h ≥ 1 then
    match simSym (initLineGrid n padW h) t₀ with
    | none => false
    | some g => checkFleetOnGrid g M dx dy
  else false

theorem checkFleet_sound (n padW h t₀ : Nat) (M dx dy : Int)
    (hok : checkFleet n padW h t₀ M dx dy = true) :
    survives (lineConfig n) := by
  unfold checkFleet at hok
  split at hok
  · rename_i hh
    cases hsim : simSym (initLineGrid n padW h) t₀ with
    | none => simp [hsim] at hok
    | some g =>
      simp only [hsim] at hok
      have hc := simSym_sound _ t₀ g hsim
      rw [initLineGrid_sound n padW h hh] at hc
      apply survives_of_steps t₀
      rw [← hc]
      exact fleet_escapes (checkFleetOnGrid_sound g M dx dy hok)
  · exact Bool.noConfusion hok

end LineDieout
