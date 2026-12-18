import GoeConj.Symmetry
import GoeConj.FiniteCerts

/-!
# Complete Proof of dvgrn's #4 Finite-Pattern 3×3 Garden-of-Eden Conjecture

Proves that for every `3×3` pattern `p < 512` and all `m ≥ 1, n ≥ 1`, the finite
`3m × 3n` rectangular repetition `finiteRect p m n` (surrounded by infinite dead cells)
has a finite-support predecessor in Conway's Game of Life (`B3/S23`).
-/

namespace GoeConj

/-! ### Core local congruence and modular helpers -/

def pick2 {α : Type} (b : Bool) (a0 a1 : α) : α := if b then a1 else a0

def pick4 {α : Type} (by_ bx : Bool) (a00 a01 a10 a11 : α) : α :=
  pick2 by_ (pick2 bx a00 a01) (pick2 bx a10 a11)

def maskBit (rows : List Nat) (r c : Nat) : Bool :=
  ((rows.getD r 0) >>> c) &&& 1 == 1

def allRange (lo hi : Int) (f : Int → Bool) : Bool :=
  if lo < hi then
    (List.range (hi - lo).toNat).all fun k => f (lo + (k : Int))
  else true

theorem allRange_spec {lo hi : Int} {f : Int → Bool}
    (h : allRange lo hi f = true) (x : Int) (hlo : lo ≤ x) (hhi : x < hi) :
    f x = true := by
  unfold allRange at h
  have hlt : lo < hi := by omega
  rw [ite_eq_left hlt] at h
  have hk : (x - lo).toNat < (hi - lo).toNat := by omega
  have heq : lo + ((x - lo).toNat : Int) = x := by omega
  have hmem := List.all_eq_true.mp h (x - lo).toNat (List.mem_range.mpr hk)
  rw [heq] at hmem
  exact hmem

theorem step_shift (X Y : Cfg) (x y x' y' : Int)
    (h : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      X (x + dx) (y + dy) = Y (x' + dx) (y' + dy)) :
    step X x y = step Y x' y' := by
  have e00 := h 0 0 (by omega) (by omega) (by omega) (by omega)
  have emm := h (-1) (-1) (by omega) (by omega) (by omega) (by omega)
  have e0m := h 0 (-1) (by omega) (by omega) (by omega) (by omega)
  have epm := h 1 (-1) (by omega) (by omega) (by omega) (by omega)
  have em0 := h (-1) 0 (by omega) (by omega) (by omega) (by omega)
  have ep0 := h 1 0 (by omega) (by omega) (by omega) (by omega)
  have emp := h (-1) 1 (by omega) (by omega) (by omega) (by omega)
  have e0p := h 0 1 (by omega) (by omega) (by omega) (by omega)
  have epp := h 1 1 (by omega) (by omega) (by omega) (by omega)
  simp only [Int.add_zero] at e00 e0m em0 ep0 e0p
  simp only [step, nbrCount, Int.sub_eq_add_neg]
  rw [e00, emm, e0m, epm, em0, ep0, emp, e0p, epp]

theorem step_dead_outside (X : Cfg) (x y : Int)
    (h : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 → X (x + dx) (y + dy) = false) :
    step X x y = false := by
  have hs := step_shift X (fun _ _ => false) x y 0 0 h
  rw [hs]; rfl

theorem res_shift_eq (x x' d : Int) (m : Nat) (hm : 0 < m) (h : res x m = res x' m) :
    res (x + d) m = res (x' + d) m := by
  rw [res_shift x d m hm, res_shift x' d m hm, h]

theorem res_mod6_of_res6 (x d : Int) : res (x + d) 6 = res ((res x 6 : Int) + d) 6 := by
  apply res_shift_eq x (res x 6 : Int) d 6 (by omega)
  unfold res
  have hlt : res x 6 < 6 := res_lt x 6 (by omega)
  unfold res at hlt
  have e : (((x % 6).toNat : Int) % 6) = ((x % 6).toNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  change (x % 6).toNat = ((((x % 6).toNat : Int) % 6)).toNat
  rw [e, Int.toNat_natCast]

theorem res_sub_mul3_mod6 (k : Nat) (D u : Int) :
    res ((3 * (k : Int) - D) + u) 6 = res (pick2 (k % 2 == 1) (0 : Int) 3 - D + u) 6 := by
  unfold res pick2
  congr 1
  change ((3 * (k : Int) - D) + u) % 6 = ((if k % 2 == 1 then (3 : Int) else 0) - D + u) % 6
  have hk : (3 * (k : Int)) % 6 = (if k % 2 == 1 then (3 : Int) else 0) % 6 := by
    have h2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega
  have e1 : (3 * (k : Int) - D + u) = 3 * (k : Int) + (u - D) := by omega
  have e2 : ((if k % 2 == 1 then (3 : Int) else 0) - D + u) = (if k % 2 == 1 then (3 : Int) else 0) + (u - D) := by omega
  rw [e1, e2, Int.add_emod, hk, ← Int.add_emod]

theorem res_sub_mul3_mod3 (k : Nat) (D u : Int) :
    res ((3 * (k : Int) - D) + u) 3 = res (pick2 (k % 2 == 1) (0 : Int) 3 - D + u) 3 := by
  unfold res pick2
  congr 1
  change ((3 * (k : Int) - D) + u) % 3 = ((if k % 2 == 1 then (3 : Int) else 0) - D + u) % 3
  have hk : (3 * (k : Int)) % 3 = (if k % 2 == 1 then (3 : Int) else 0) % 3 := by
    cases h : (k % 2 == 1) <;> simp <;> omega
  have e1 : (3 * (k : Int) - D + u) = 3 * (k : Int) + (u - D) := by omega
  have e2 : ((if k % 2 == 1 then (3 : Int) else 0) - D + u) = (if k % 2 == 1 then (3 : Int) else 0) + (u - D) := by omega
  rw [e1, e2, Int.add_emod, hk, ← Int.add_emod]

theorem res6_mod3 (x : Int) : res (res x 6 : Int) 3 = res x 3 := by
  have h1 : ((res x 6 : Nat) : Int) = x % 6 := res_cast x 6 (by omega)
  have h3 : (3 : Int) ∣ (6 : Int) := by decide
  unfold res
  change (((res x 6 : Int) % 3)).toNat = (x % 3).toNat
  rw [h1, Int.emod_emod_of_dvd x h3]

theorem res_sub_eq6 (k : Nat) (D x : Int) :
    res x 6 = res (pick2 (k % 2 == 1) (0 : Int) 3 - D + (x - (3 * (k : Int) - D))) 6 := by
  have e : x = (3 * (k : Int) - D) + (x - (3 * (k : Int) - D)) := by omega
  conv => lhs; rw [e]
  exact res_sub_mul3_mod6 k D (x - (3 * (k : Int) - D))

theorem res_sub_eq3 (k : Nat) (D x : Int) :
    res (pick2 (k % 2 == 1) (0 : Int) 3 - D + (x - (3 * (k : Int) - D))) 3 = res x 3 := by
  have e : x = (3 * (k : Int) - D) + (x - (3 * (k : Int) - D)) := by omega
  conv => rhs; rw [e]
  exact (res_sub_mul3_mod3 k D (x - (3 * (k : Int) - D))).symm

/-! ### 1. Finite Box Certificates (`m, n ∈ {1, 2}`) -/

def boxCfg (c : BoxCert) (m n : Nat) : Cfg := fun x y =>
  let pad : Int := c.pad
  if -pad ≤ x ∧ x < (3 * n : Int) + pad ∧ -pad ≤ y ∧ y < (3 * m : Int) + pad then
    maskBit c.rows (y + pad).toNat (x + pad).toNat
  else false

def checkBox (p m n : Nat) (c : BoxCert) : Bool :=
  let pad : Int := c.pad
  allRange (-pad - 1) ((3 * m : Int) + pad + 1) fun y =>
    allRange (-pad - 1) ((3 * n : Int) + pad + 1) fun x =>
      step (boxCfg c m n) x y == finiteRect p m n x y

theorem checkBox_sound (p m n : Nat) (c : BoxCert) (h : checkBox p m n c = true) :
    HasFiniteParent (finiteRect p m n) := by
  refine ⟨boxCfg c m n, ?_, ?_⟩
  · refine ⟨(max (3 * n) (3 * m) : Int) + (c.pad : Int) + 1, fun x y hxy => ?_⟩
    unfold boxCfg; dsimp only; split <;> first | omega | rfl
  · intro x y
    let pad : Int := c.pad
    by_cases hin : -pad - 1 ≤ y ∧ y < (3 * m : Int) + pad + 1 ∧ -pad - 1 ≤ x ∧ x < (3 * n : Int) + pad + 1
    · unfold checkBox at h
      have hy := allRange_spec h y hin.1 hin.2.1
      have hx := allRange_spec hy x hin.2.2.1 hin.2.2.2
      exact beq_iff_eq.mp hx
    · have hdead : step (boxCfg c m n) x y = false := by
        apply step_dead_outside; intro dx dy hdx1 hdx2 hdy1 hdy2
        unfold boxCfg; dsimp only; split <;> first | omega | rfl
      rw [hdead]; unfold finiteRect; split <;> first | omega | rfl

/-! ### 2. Thin Horizontal Strip Certificates (`m ∈ {1, 2}, n ≥ 3`) -/

def thinHorizCfg (c : ThinHorizCert) (m n : Nat) : Cfg := fun x y =>
  let H : Int := 3 * m
  let W : Int := 3 * n
  let D : Int := c.D
  let pad : Int := c.pad
  if -pad ≤ y ∧ y < H + pad ∧ -pad ≤ x ∧ x < W + pad then
    let r := (y + pad).toNat
    if x < D then maskBit c.L r (x + pad).toNat
    else if W - D ≤ x then
      maskBit (pick2 (n % 2 == 1) c.R0 c.R3) r (x - (W - D)).toNat
    else maskBit c.M r (res x 6)
  else false

def thinMidCfg (c : ThinHorizCert) (m : Nat) : Cfg := fun x y =>
  let H : Int := 3 * m
  let pad : Int := c.pad
  if -pad ≤ y ∧ y < H + pad then maskBit c.M (y + pad).toNat (res x 6) else false

def thinLeftCfg (c : ThinHorizCert) (m : Nat) : Cfg := fun x y =>
  let H : Int := 3 * m
  let D : Int := c.D
  let pad : Int := c.pad
  if -pad ≤ y ∧ y < H + pad ∧ -pad ≤ x then
    let r := (y + pad).toNat
    if x < D then maskBit c.L r (x + pad).toNat else maskBit c.M r (res x 6)
  else false

def thinRightCfg (c : ThinHorizCert) (m : Nat) (isOdd : Bool) : Cfg := fun v y =>
  let H : Int := 3 * m
  let D : Int := c.D
  let pad : Int := c.pad
  let rx : Int := pick2 isOdd 0 3
  if -pad ≤ y ∧ y < H + pad ∧ v < D + pad then
    let r := (y + pad).toNat
    if 0 ≤ v then maskBit (pick2 isOdd c.R0 c.R3) r v.toNat
    else maskBit c.M r (res (rx - D + v) 6)
  else false

def checkThinHoriz (p m : Nat) (c : ThinHorizCert) : Bool :=
  let H : Int := 3 * m
  let D : Int := c.D
  let pad : Int := c.pad
  decide (c.D ≤ 3) &&
  (allRange (-pad - 1) (H + pad + 1) fun y =>
    allRange 0 6 fun x =>
      let tgt := if 0 ≤ y ∧ y < H then tiling p x y else false
      step (thinMidCfg c m) x y == tgt) &&
  (allRange (-pad - 1) (H + pad + 1) fun y =>
    allRange (-pad - 1) (D + 1) fun x =>
      let tgt := if 0 ≤ y ∧ y < H ∧ 0 ≤ x then tiling p x y else false
      step (thinLeftCfg c m) x y == tgt) &&
  ([false, true].all fun isOdd =>
    let rx : Int := pick2 isOdd 0 3
    allRange (-pad - 1) (H + pad + 1) fun y =>
      allRange (-1) (D + pad + 1) fun v =>
        let tgt := if 0 ≤ y ∧ y < H ∧ v < D then tiling p (rx - D + v) y else false
        step (thinRightCfg c m isOdd) v y == tgt)

theorem checkThinHoriz_sound (p m n : Nat) (hn : 3 ≤ n) (c : ThinHorizCert)
    (h : checkThinHoriz p m c = true) : HasFiniteParent (finiteRect p m n) := by
  unfold checkThinHoriz at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hD3, hMid⟩, hLeft⟩, hRight⟩ := h
  let H : Int := 3 * m; let W : Int := 3 * n; let D : Int := c.D; let pad : Int := c.pad
  have hWD : 2 * D + 2 ≤ W := by omega
  refine ⟨thinHorizCfg c m n, ?_, ?_⟩
  · refine ⟨max W H + pad + 1, fun x y hxy => ?_⟩
    unfold thinHorizCfg; dsimp only; split <;> first | omega | rfl
  · intro x y
    by_cases hin : -pad - 1 ≤ y ∧ y < H + pad + 1 ∧ -pad - 1 ≤ x ∧ x < W + pad + 1
    · by_cases hxL : x ≤ D
      · have hst : step (thinHorizCfg c m n) x y = step (thinLeftCfg c m) x y := by
          apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
          unfold thinHorizCfg thinLeftCfg; dsimp only
          repeat' (first | rfl | omega | split)
        rw [hst]
        have hchk := beq_iff_eq.mp (allRange_spec (allRange_spec hLeft y hin.1 hin.2.1) x hin.2.2.1 (by omega))
        rw [hchk]; unfold finiteRect; repeat' (first | rfl | omega | split)
      · by_cases hxR : W - D - 1 ≤ x
        · have hst : step (thinHorizCfg c m n) x y = step (thinRightCfg c m (n % 2 == 1)) (x - (W - D)) y := by
            apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
            unfold thinHorizCfg thinRightCfg; dsimp only
            have ev : x - (3 * (n : Int) - (c.D : Int)) + dx = (x + dx) - (3 * (n : Int) - (c.D : Int)) := by omega
            rw [ev]
            repeat' (first | rfl | omega | split)
            all_goals (congr 1; exact res_sub_eq6 n c.D (x + dx))
          rw [hst]
          have hmem : (n % 2 == 1) ∈ [false, true] := by cases (n % 2 == 1) <;> simp
          have hr1 := List.all_eq_true.mp hRight (n % 2 == 1) hmem
          have hr2 := allRange_spec (allRange_spec hr1 y hin.1 hin.2.1) (x - (W - D)) (by omega) (by omega)
          rw [beq_iff_eq.mp hr2]; unfold finiteRect tiling
          repeat' (first | rfl | omega | split)
          all_goals (congr 1; exact res_sub_eq3 n c.D x)
        · have hst : step (thinHorizCfg c m n) x y = step (thinMidCfg c m) (res x 6 : Int) y := by
            apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
            unfold thinHorizCfg thinMidCfg; dsimp only
            repeat' (first | rfl | omega | split)
            all_goals (congr 1; exact res_mod6_of_res6 x dx)
          rw [hst]
          have hm2 := allRange_spec (allRange_spec hMid y hin.1 hin.2.1) (res x 6 : Int) (by omega) (by have := res_lt x 6 (by omega); omega)
          rw [beq_iff_eq.mp hm2]; unfold finiteRect tiling
          repeat' (first | rfl | omega | split)
          all_goals (congr 1; exact res6_mod3 x)
    · have hdead : step (thinHorizCfg c m n) x y = false := by
        apply step_dead_outside; intro dx dy hdx1 hdx2 hdy1 hdy2
        unfold thinHorizCfg; dsimp only; split <;> first | omega | rfl
      rw [hdead]; unfold finiteRect; split <;> first | omega | rfl

/-! ### 3. Nine-Slice Periodic Framing Certificates (`m ≥ 3, n ≥ 3`) -/

def nineSliceCfg (c : NineSliceCert) (m n : Nat) : Cfg := fun x y =>
  let H : Int := 3 * m; let W : Int := 3 * n; let D : Int := c.D; let pad : Int := c.pad
  let oddY : Bool := m % 2 == 1; let oddX : Bool := n % 2 == 1
  if -pad ≤ y ∧ y < H + pad ∧ -pad ≤ x ∧ x < W + pad then
    if y < D then
      if x < D then maskBit c.NW (y + pad).toNat (x + pad).toNat
      else if W - D ≤ x then maskBit (pick2 oddX c.NE0 c.NE3) (y + pad).toNat (x - (W - D)).toNat
      else maskBit c.Top (y + pad).toNat (res x 6)
    else if H - D ≤ y then
      let u := (y - (H - D)).toNat
      if x < D then maskBit (pick2 oddY c.SW0 c.SW3) u (x + pad).toNat
      else if W - D ≤ x then
        maskBit (pick4 oddY oddX c.SE00 c.SE03 c.SE30 c.SE33) u (x - (W - D)).toNat
      else maskBit (pick2 oddY c.Bot0 c.Bot3) u (res x 6)
    else
      if x < D then maskBit c.Left (res y 6) (x + pad).toNat
      else if W - D ≤ x then maskBit (pick2 oddX c.Right0 c.Right3) (res y 6) (x - (W - D)).toNat
      else maskBit c.A (res y 6) (res x 6)
  else false

def nsACfg (c : NineSliceCert) : Cfg := fun x y =>
  maskBit c.A (res y 6) (res x 6)

def nsTopCfg (c : NineSliceCert) : Cfg := fun x y =>
  let D : Int := c.D; let pad : Int := c.pad
  if y < -pad then false
  else if y < D then maskBit c.Top (y + pad).toNat (res x 6)
  else maskBit c.A (res y 6) (res x 6)

def nsBotCfg (c : NineSliceCert) (oddY : Bool) : Cfg := fun x u =>
  let D : Int := c.D; let pad : Int := c.pad; let ry : Int := pick2 oddY 0 3
  if D + pad ≤ u then false
  else if 0 ≤ u then maskBit (pick2 oddY c.Bot0 c.Bot3) u.toNat (res x 6)
  else maskBit c.A (res (ry - D + u) 6) (res x 6)

def nsLeftCfg (c : NineSliceCert) : Cfg := fun x y =>
  let D : Int := c.D; let pad : Int := c.pad
  if x < -pad then false
  else if x < D then maskBit c.Left (res y 6) (x + pad).toNat
  else maskBit c.A (res y 6) (res x 6)

def nsRightCfg (c : NineSliceCert) (oddX : Bool) : Cfg := fun v y =>
  let D : Int := c.D; let pad : Int := c.pad; let rx : Int := pick2 oddX 0 3
  if D + pad ≤ v then false
  else if 0 ≤ v then maskBit (pick2 oddX c.Right0 c.Right3) (res y 6) v.toNat
  else maskBit c.A (res y 6) (res (rx - D + v) 6)

def nsNWCfg (c : NineSliceCert) : Cfg := fun x y =>
  let D : Int := c.D; let pad : Int := c.pad
  if y < -pad ∨ x < -pad then false
  else if y < D then
    if x < D then maskBit c.NW (y + pad).toNat (x + pad).toNat
    else maskBit c.Top (y + pad).toNat (res x 6)
  else
    if x < D then maskBit c.Left (res y 6) (x + pad).toNat
    else maskBit c.A (res y 6) (res x 6)

def nsNECfg (c : NineSliceCert) (oddX : Bool) : Cfg := fun v y =>
  let D : Int := c.D; let pad : Int := c.pad; let rx : Int := pick2 oddX 0 3
  if y < -pad ∨ D + pad ≤ v then false
  else if y < D then
    if 0 ≤ v then maskBit (pick2 oddX c.NE0 c.NE3) (y + pad).toNat v.toNat
    else maskBit c.Top (y + pad).toNat (res (rx - D + v) 6)
  else
    if 0 ≤ v then maskBit (pick2 oddX c.Right0 c.Right3) (res y 6) v.toNat
    else maskBit c.A (res y 6) (res (rx - D + v) 6)

def nsSWCfg (c : NineSliceCert) (oddY : Bool) : Cfg := fun x u =>
  let D : Int := c.D; let pad : Int := c.pad; let ry : Int := pick2 oddY 0 3
  if D + pad ≤ u ∨ x < -pad then false
  else if 0 ≤ u then
    if x < D then maskBit (pick2 oddY c.SW0 c.SW3) u.toNat (x + pad).toNat
    else maskBit (pick2 oddY c.Bot0 c.Bot3) u.toNat (res x 6)
  else
    if x < D then maskBit c.Left (res (ry - D + u) 6) (x + pad).toNat
    else maskBit c.A (res (ry - D + u) 6) (res x 6)

def nsSECfg (c : NineSliceCert) (oddY oddX : Bool) : Cfg := fun v u =>
  let D : Int := c.D; let pad : Int := c.pad
  let ry : Int := pick2 oddY 0 3; let rx : Int := pick2 oddX 0 3
  if D + pad ≤ u ∨ D + pad ≤ v then false
  else if 0 ≤ u then
    if 0 ≤ v then maskBit (pick4 oddY oddX c.SE00 c.SE03 c.SE30 c.SE33) u.toNat v.toNat
    else maskBit (pick2 oddY c.Bot0 c.Bot3) u.toNat (res (rx - D + v) 6)
  else
    if 0 ≤ v then maskBit (pick2 oddX c.Right0 c.Right3) (res (ry - D + u) 6) v.toNat
    else maskBit c.A (res (ry - D + u) 6) (res (rx - D + v) 6)

def checkNineSlice (p : Nat) (c : NineSliceCert) : Bool :=
  let D : Int := c.D; let pad : Int := c.pad
  decide (c.D ≤ 3) &&
  (allRange 0 6 fun y => allRange 0 6 fun x => step (nsACfg c) x y == tiling p x y) &&
  (allRange (-pad - 1) (D + 1) fun y => allRange 0 6 fun x =>
    step (nsTopCfg c) x y == (if 0 ≤ y then tiling p x y else false)) &&
  ([false, true].all fun oddY =>
    let ry : Int := pick2 oddY 0 3
    allRange (-1) (D + pad + 1) fun u => allRange 0 6 fun x =>
      step (nsBotCfg c oddY) x u == (if u < D then tiling p x (ry - D + u) else false)) &&
  (allRange 0 6 fun y => allRange (-pad - 1) (D + 1) fun x =>
    step (nsLeftCfg c) x y == (if 0 ≤ x then tiling p x y else false)) &&
  ([false, true].all fun oddX =>
    let rx : Int := pick2 oddX 0 3
    allRange 0 6 fun y => allRange (-1) (D + pad + 1) fun v =>
      step (nsRightCfg c oddX) v y == (if v < D then tiling p (rx - D + v) y else false)) &&
  (allRange (-pad - 1) (D + 1) fun y => allRange (-pad - 1) (D + 1) fun x =>
    step (nsNWCfg c) x y == (if 0 ≤ y ∧ 0 ≤ x then tiling p x y else false)) &&
  ([false, true].all fun oddX =>
    let rx : Int := pick2 oddX 0 3
    allRange (-pad - 1) (D + 1) fun y => allRange (-1) (D + pad + 1) fun v =>
      step (nsNECfg c oddX) v y == (if 0 ≤ y ∧ v < D then tiling p (rx - D + v) y else false)) &&
  ([false, true].all fun oddY =>
    let ry : Int := pick2 oddY 0 3
    allRange (-1) (D + pad + 1) fun u => allRange (-pad - 1) (D + 1) fun x =>
      step (nsSWCfg c oddY) x u == (if u < D ∧ 0 ≤ x then tiling p x (ry - D + u) else false)) &&
  ([false, true].all fun oddY => [false, true].all fun oddX =>
    let ry : Int := pick2 oddY 0 3; let rx : Int := pick2 oddX 0 3
    allRange (-1) (D + pad + 1) fun u => allRange (-1) (D + pad + 1) fun v =>
      step (nsSECfg c oddY oddX) v u == (if u < D ∧ v < D then tiling p (rx - D + v) (ry - D + u) else false))

theorem checkNineSlice_sound (p m n : Nat) (hm : 3 ≤ m) (hn : 3 ≤ n) (c : NineSliceCert)
    (h : checkNineSlice p c = true) : HasFiniteParent (finiteRect p m n) := by
  unfold checkNineSlice at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hD3, hA⟩, hTop⟩, hBot⟩, hLeft⟩, hRight⟩, hNW⟩, hNE⟩, hSW⟩, hSE⟩ := h
  let H : Int := 3 * m; let W : Int := 3 * n; let D : Int := c.D; let pad : Int := c.pad
  have hHD : 2 * D + 2 ≤ H := by omega
  have hWD : 2 * D + 2 ≤ W := by omega
  have hmemY : (m % 2 == 1) ∈ [false, true] := by cases (m % 2 == 1) <;> simp
  have hmemX : (n % 2 == 1) ∈ [false, true] := by cases (n % 2 == 1) <;> simp
  refine ⟨nineSliceCfg c m n, ?_, ?_⟩
  · refine ⟨max W H + pad + 1, fun x y hxy => ?_⟩
    unfold nineSliceCfg; dsimp only; split <;> first | omega | rfl
  · intro x y
    by_cases hin : -pad - 1 ≤ y ∧ y < H + pad + 1 ∧ -pad - 1 ≤ x ∧ x < W + pad + 1
    · by_cases hyT : y ≤ D
      · by_cases hxL : x ≤ D
        · -- 6. NW
          have hst : step (nineSliceCfg c m n) x y = step (nsNWCfg c) x y := by
            apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
            unfold nineSliceCfg nsNWCfg; dsimp only
            repeat' (first | rfl | omega | split)
          rw [hst]
          have hc := beq_iff_eq.mp (allRange_spec (allRange_spec hNW y hin.1 (by omega)) x hin.2.2.1 (by omega))
          rw [hc]; unfold finiteRect; repeat' (first | rfl | omega | split)
        · by_cases hxR : W - D - 1 ≤ x
          · -- 7. NE
            have hst : step (nineSliceCfg c m n) x y = step (nsNECfg c (n % 2 == 1)) (x - (W - D)) y := by
              apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
              unfold nineSliceCfg nsNECfg; dsimp only
              have ev : x - (3 * (n : Int) - (c.D : Int)) + dx = (x + dx) - (3 * (n : Int) - (c.D : Int)) := by omega
              rw [ev]
              repeat' (first | rfl | omega | split)
              all_goals (congr 1; exact res_sub_eq6 n c.D (x + dx))
            rw [hst]
            have hc := beq_iff_eq.mp (allRange_spec (allRange_spec (List.all_eq_true.mp hNE _ hmemX) y hin.1 (by omega)) (x - (W - D)) (by omega) (by omega))
            rw [hc]; unfold finiteRect tiling; repeat' (first | rfl | omega | split)
            all_goals (congr 1; exact res_sub_eq3 n c.D x)
          · -- 2. Top
            have hst : step (nineSliceCfg c m n) x y = step (nsTopCfg c) (res x 6 : Int) y := by
              apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
              unfold nineSliceCfg nsTopCfg; dsimp only
              repeat' (first | rfl | omega | split)
              all_goals (congr 1; exact res_mod6_of_res6 x dx)
            rw [hst]
            have hc := beq_iff_eq.mp (allRange_spec (allRange_spec hTop y hin.1 (by omega)) (res x 6 : Int) (by omega) (by have := res_lt x 6 (by omega); omega))
            rw [hc]; unfold finiteRect tiling; repeat' (first | rfl | omega | split)
            all_goals (congr 1; exact res6_mod3 x)
      · by_cases hyB : H - D - 1 ≤ y
        · by_cases hxL : x ≤ D
          · -- 8. SW
            have hst : step (nineSliceCfg c m n) x y = step (nsSWCfg c (m % 2 == 1)) x (y - (H - D)) := by
              apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
              unfold nineSliceCfg nsSWCfg; dsimp only
              have eu : y - (3 * (m : Int) - (c.D : Int)) + dy = (y + dy) - (3 * (m : Int) - (c.D : Int)) := by omega
              rw [eu]
              repeat' (first | rfl | omega | split)
              all_goals (congr 1; exact res_sub_eq6 m c.D (y + dy))
            rw [hst]
            have hc := beq_iff_eq.mp (allRange_spec (allRange_spec (List.all_eq_true.mp hSW _ hmemY) (y - (H - D)) (by omega) (by omega)) x hin.2.2.1 (by omega))
            rw [hc]; unfold finiteRect tiling; repeat' (first | rfl | omega | split)
            all_goals (congr 1; exact res_sub_eq3 m c.D y)
          · by_cases hxR : W - D - 1 ≤ x
            · -- 9. SE
              have hst : step (nineSliceCfg c m n) x y = step (nsSECfg c (m % 2 == 1) (n % 2 == 1)) (x - (W - D)) (y - (H - D)) := by
                apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
                unfold nineSliceCfg nsSECfg; dsimp only
                have eu : y - (3 * (m : Int) - (c.D : Int)) + dy = (y + dy) - (3 * (m : Int) - (c.D : Int)) := by omega
                have ev : x - (3 * (n : Int) - (c.D : Int)) + dx = (x + dx) - (3 * (n : Int) - (c.D : Int)) := by omega
                rw [eu, ev]
                repeat' (first | rfl | omega | split)
                all_goals (congr 1 <;> first | exact res_sub_eq6 m c.D (y + dy) | exact res_sub_eq6 n c.D (x + dx))
              rw [hst]
              have hse1 := List.all_eq_true.mp (List.all_eq_true.mp hSE _ hmemY) _ hmemX
              have hc := beq_iff_eq.mp (allRange_spec (allRange_spec hse1 (y - (H - D)) (by omega) (by omega)) (x - (W - D)) (by omega) (by omega))
              rw [hc]; unfold finiteRect tiling; repeat' (first | rfl | omega | split)
              all_goals (congr 1 <;> first | exact res_sub_eq3 m c.D y | exact res_sub_eq3 n c.D x)
            · -- 3. Bot
              have hst : step (nineSliceCfg c m n) x y = step (nsBotCfg c (m % 2 == 1)) (res x 6 : Int) (y - (H - D)) := by
                apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
                unfold nineSliceCfg nsBotCfg; dsimp only
                have eu : y - (3 * (m : Int) - (c.D : Int)) + dy = (y + dy) - (3 * (m : Int) - (c.D : Int)) := by omega
                rw [eu]
                repeat' (first | rfl | omega | split)
                all_goals (congr 1 <;> first | exact res_sub_eq6 m c.D (y + dy) | exact res_mod6_of_res6 x dx)
              rw [hst]
              have hc := beq_iff_eq.mp (allRange_spec (allRange_spec (List.all_eq_true.mp hBot _ hmemY) (y - (H - D)) (by omega) (by omega)) (res x 6 : Int) (by omega) (by have := res_lt x 6 (by omega); omega))
              rw [hc]; unfold finiteRect tiling; repeat' (first | rfl | omega | split)
              all_goals (congr 1 <;> first | exact res_sub_eq3 m c.D y | exact res6_mod3 x)
        · by_cases hxL : x ≤ D
          · -- 4. Left
            have hst : step (nineSliceCfg c m n) x y = step (nsLeftCfg c) x (res y 6 : Int) := by
              apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
              unfold nineSliceCfg nsLeftCfg; dsimp only
              repeat' (first | rfl | omega | split)
              all_goals (congr 1; exact res_mod6_of_res6 y dy)
            rw [hst]
            have hc := beq_iff_eq.mp (allRange_spec (allRange_spec hLeft (res y 6 : Int) (by omega) (by have := res_lt y 6 (by omega); omega)) x hin.2.2.1 (by omega))
            rw [hc]; unfold finiteRect tiling; repeat' (first | rfl | omega | split)
            all_goals (congr 1; exact res6_mod3 y)
          · by_cases hxR : W - D - 1 ≤ x
            · -- 5. Right
              have hst : step (nineSliceCfg c m n) x y = step (nsRightCfg c (n % 2 == 1)) (x - (W - D)) (res y 6 : Int) := by
                apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
                unfold nineSliceCfg nsRightCfg; dsimp only
                have ev : x - (3 * (n : Int) - (c.D : Int)) + dx = (x + dx) - (3 * (n : Int) - (c.D : Int)) := by omega
                rw [ev]
                repeat' (first | rfl | omega | split)
                all_goals (congr 1 <;> first | exact res_mod6_of_res6 y dy | exact res_sub_eq6 n c.D (x + dx))
              rw [hst]
              have hc := beq_iff_eq.mp (allRange_spec (allRange_spec (List.all_eq_true.mp hRight _ hmemX) (res y 6 : Int) (by omega) (by have := res_lt y 6 (by omega); omega)) (x - (W - D)) (by omega) (by omega))
              rw [hc]; unfold finiteRect tiling; repeat' (first | rfl | omega | split)
              all_goals (congr 1 <;> first | exact res6_mod3 y | exact res_sub_eq3 n c.D x)
            · -- 1. Interior A
              have hst : step (nineSliceCfg c m n) x y = step (nsACfg c) (res x 6 : Int) (res y 6 : Int) := by
                apply step_shift; intro dx dy hdx1 hdx2 hdy1 hdy2
                unfold nineSliceCfg nsACfg; dsimp only
                repeat' (first | rfl | omega | split)
                all_goals (congr 1 <;> first | exact res_mod6_of_res6 y dy | exact res_mod6_of_res6 x dx)
              rw [hst]
              have hc := beq_iff_eq.mp (allRange_spec (allRange_spec hA (res y 6 : Int) (by omega) (by have := res_lt y 6 (by omega); omega)) (res x 6 : Int) (by omega) (by have := res_lt x 6 (by omega); omega))
              rw [hc]; unfold finiteRect tiling; repeat' (first | rfl | omega | split)
              all_goals (congr 1 <;> first | exact res6_mod3 y | exact res6_mod3 x)
    · have hdead : step (nineSliceCfg c m n) x y = false := by
        apply step_dead_outside; intro dx dy hdx1 hdx2 hdy1 hdy2
        unfold nineSliceCfg; dsimp only; split <;> first | omega | rfl
      rw [hdead]; unfold finiteRect; split <;> first | omega | rfl

/-! ### 4. Complete Verification of all 102 Canonical Certificates and all 512 Patterns -/

def checkCanonCert (c : CanonCert) : Bool :=
  decide (c.p < 512) &&
  checkNineSlice c.p c.ns &&
  checkThinHoriz c.p 1 c.th1 &&
  checkThinHoriz c.p 2 c.th2 &&
  checkThinHoriz (transposePat c.p) 1 c.tv1 &&
  checkThinHoriz (transposePat c.p) 2 c.tv2 &&
  checkBox c.p 1 1 c.b11 &&
  checkBox c.p 1 2 c.b12 &&
  checkBox c.p 2 1 c.b21 &&
  checkBox c.p 2 2 c.b22

theorem canonCerts_checked : canonCerts.all checkCanonCert = true := by native_decide

def defaultCanon : CanonCert :=
  let ns : NineSliceCert := ⟨0, 0, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩
  let th : ThinHorizCert := ⟨0, 0, [], [], [], []⟩
  let bx : BoxCert := ⟨0, []⟩
  ⟨0, ns, th, th, th, th, bx, bx, bx, bx⟩

def checkD4Entry (p : Nat) : Bool :=
  let e := d4Table.getD p (0, [])
  decide (e.1 < canonCerts.size) && (applyD4 e.2 p == (canonCerts.getD e.1 defaultCanon).p)

theorem d4Table_checked : ((List.range 512).all checkD4Entry) = true := by native_decide

theorem canonCert_sound (c : CanonCert) (hc : checkCanonCert c = true)
    (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) : HasFiniteParent (finiteRect c.p m n) := by
  unfold checkCanonCert at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hns⟩, hth1⟩, hth2⟩, htv1⟩, htv2⟩, hb11⟩, hb12⟩, hb21⟩, hb22⟩ := hc
  by_cases hm3 : 3 ≤ m
  · by_cases hn3 : 3 ≤ n
    · exact checkNineSlice_sound c.p m n hm3 hn3 c.ns hns
    · have hn12 : n = 1 ∨ n = 2 := by omega
      rcases hn12 with rfl | rfl
      · exact hasFiniteParent_of_transpose c.p m 1 hp (checkThinHoriz_sound (transposePat c.p) 1 m hm3 c.tv1 htv1)
      · exact hasFiniteParent_of_transpose c.p m 2 hp (checkThinHoriz_sound (transposePat c.p) 2 m hm3 c.tv2 htv2)
  · have hm12 : m = 1 ∨ m = 2 := by omega
    by_cases hn3 : 3 ≤ n
    · rcases hm12 with rfl | rfl
      · exact checkThinHoriz_sound c.p 1 n hn3 c.th1 hth1
      · exact checkThinHoriz_sound c.p 2 n hn3 c.th2 hth2
    · have hn12 : n = 1 ∨ n = 2 := by omega
      rcases hm12 with rfl | rfl <;> rcases hn12 with rfl | rfl
      · exact checkBox_sound c.p 1 1 c.b11 hb11
      · exact checkBox_sound c.p 1 2 c.b12 hb12
      · exact checkBox_sound c.p 2 1 c.b21 hb21
      · exact checkBox_sound c.p 2 2 c.b22 hb22

theorem array_all_getD {α : Type} (A : Array α) (f : α → Bool) (i : Nat) (d : α)
    (hi : i < A.size) (hall : A.all f = true) : f (A.getD i d) = true := by
  have heq : A.getD i d = A[i]'hi := by simp [Array.getD, hi]
  rw [heq]
  exact Array.all_eq_true.mp hall i hi

/-- **Main Theorem (dvgrn #4, finite-pattern version)**:
For every `3×3` pattern `p < 512` and all `m ≥ 1, n ≥ 1`, the finite `3m × 3n` rectangular
repetition `finiteRect p m n` (surrounded by infinite dead cells) has a finite-support
predecessor in Conway's Game of Life (`B3/S23`). -/
theorem finiteRect_hasFiniteParent (p m n : Nat) (hp : p < 512) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HasFiniteParent (finiteRect p m n) := by
  have hd4 : checkD4Entry p = true := List.all_eq_true.mp d4Table_checked p (List.mem_range.mpr hp)
  unfold checkD4Entry at hd4
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd4
  obtain ⟨hidx, happ⟩ := hd4
  have hcanon : checkCanonCert (canonCerts.getD (d4Table.getD p (0, [])).1 defaultCanon) = true :=
    array_all_getD canonCerts checkCanonCert (d4Table.getD p (0, [])).1 defaultCanon hidx canonCerts_checked
  exact hasFiniteParent_of_applyD4 (d4Table.getD p (0, [])).2 p hp
    (fun m' n' hm' hn' => by rw [happ]; exact canonCert_sound _ hcanon m' n' hm' hn') m n hm hn

/-- Immediate corollary: no finite rectangular repetition of any `3×3` pattern is a Garden of Eden. -/
theorem finiteRect_not_garden_of_eden (p m n : Nat) (hp : p < 512) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HasParent (finiteRect p m n) := by
  obtain ⟨X, _, hstep⟩ := finiteRect_hasFiniteParent p m n hp hm hn
  exact ⟨X, hstep⟩

#print axioms GoeConj.checkBox_sound
#print axioms GoeConj.checkThinHoriz_sound
#print axioms GoeConj.checkNineSlice_sound
#print axioms GoeConj.canonCert_sound
#print axioms GoeConj.finiteRect_hasFiniteParent
#print axioms GoeConj.finiteRect_not_garden_of_eden

end GoeConj
