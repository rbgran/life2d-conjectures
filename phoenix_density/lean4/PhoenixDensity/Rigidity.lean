import PhoenixDensity.Bound3x4x2P2
import PhoenixDensity.Counterexample

set_option maxRecDepth 250000

/-!
# Period-2 Toroidal Phase-Population Equality & 3×4×2 Venetian-Blinds Rigidity

Closes the remaining structural links for period-2 B3/S23 phoenix agars on any
space-time torus `X × Y × 2` (`X, Y ≥ 1`):

1. **Constant Phase Population (`PeriodicAgar.p2_phoenix_phasePop_eq`):**
   In every doubly-periodic period-2 phoenix `agar : PeriodicAgar X Y 2`, every live cell at
   generation `t + 1` was dead at generation `t` and therefore born from `3` live neighbors
   at generation `t`. Pairing opposite Moore neighbor offsets across the 2D torus yields
   `3 * agar.phasePop 0 = 3 * agar.phasePop 1`, hence `agar.phasePop 0 = agar.phasePop 1`
   and `agar.liveCount = 2 * agar.phasePop t` (using standard Lean core axioms only).

2. **Local-to-Global 3×4×2 Venetian-Blinds Rigidity (`PeriodicAgar.noVB34ST_of_not_isGlobalVB`):**
   Using a self-contained verified RUP/LRAT proof checker on `8 × 9 × 2` torus patches, we prove
   that any occurrence of one of the 8 exact `3 × 4 × 2` Venetian-Blinds space-time motifs
   propagates deterministically across the entire `X × Y` torus, forcing `4 ∣ X` (or `4 ∣ Y`)
   and forcing the entire agar to be a global Venetian-Blinds stripe oscillator (`IsGlobalVB`).

3. **Unconditional Non-VB Single-Phase Density Bound (`p2_phoenix_phase_density_bound_of_not_vb`):**
   Combining rigidity and phase-population equality with `p2_phoenix_density_bound_3x4x2_novb`,
   every non-Venetian-Blinds period-2 phoenix agar of arbitrary spatial periods `X, Y ≥ 1`
   satisfies `10000000 * agar.phasePop t ≤ 2857143 * (X * Y)` in *each* generation `t : Fin 2`.
-/

namespace PhoenixDensity

/-! ## 1. Constant Phase Population on Any Period-2 Phoenix Torus -/

theorem sumFin_decMod {n : Nat} (hn : 0 < n) (f : Fin n → Int) :
    sumFin n (fun x => f (decMod hn x)) = sumFin n f := by
  rw [← sumFin_incMod hn (fun x => f (decMod hn x))]
  simp only [decMod_incMod]

private def indBool (b : Bool) : Int := if b then 1 else 0

private theorem b2n_cast_indBool (b : Bool) :
    ((b2n b : Nat) : Int) = indBool b := by
  cases b <;> rfl

private def sum2D (X Y : Nat) (F : Fin X → Fin Y → Int) : Int :=
  sumFin X (fun x => sumFin Y (fun y => F x y))

private theorem sum2D_add {X Y : Nat} (F G : Fin X → Fin Y → Int) :
    sum2D X Y (fun x y => F x y + G x y) = sum2D X Y F + sum2D X Y G := by
  simp only [sum2D, sumFin_add]

private theorem sum2D_mul {X Y : Nat} (c : Int) (F : Fin X → Fin Y → Int) :
    sum2D X Y (fun x y => c * F x y) = c * sum2D X Y F := by
  simp only [sum2D, sumFin_mul]

private theorem pair_dec_dec {X Y : Nat} (hX : 0 < X) (hY : 0 < Y)
    (A B : Fin X → Fin Y → Int) :
    sum2D X Y (fun x y => A x y * B (decMod hX x) (decMod hY y)) =
    sum2D X Y (fun x y => B x y * A (incMod hX x) (incMod hY y)) := by
  unfold sum2D
  rw [← sumFin_incMod hX (fun x => sumFin Y (fun y => A x y * B (decMod hX x) (decMod hY y)))]
  congr 1; funext x
  rw [← sumFin_incMod hY (fun y => A (incMod hX x) y * B (decMod hX (incMod hX x)) (decMod hY y))]
  congr 1; funext y
  rw [decMod_incMod, decMod_incMod, Int.mul_comm]

private theorem pair_id_dec {X Y : Nat} (hY : 0 < Y)
    (A B : Fin X → Fin Y → Int) :
    sum2D X Y (fun x y => A x y * B x (decMod hY y)) =
    sum2D X Y (fun x y => B x y * A x (incMod hY y)) := by
  unfold sum2D
  congr 1; funext x
  rw [← sumFin_incMod hY (fun y => A x y * B x (decMod hY y))]
  congr 1; funext y
  rw [decMod_incMod, Int.mul_comm]

private theorem pair_inc_dec {X Y : Nat} (hX : 0 < X) (hY : 0 < Y)
    (A B : Fin X → Fin Y → Int) :
    sum2D X Y (fun x y => A x y * B (incMod hX x) (decMod hY y)) =
    sum2D X Y (fun x y => B x y * A (decMod hX x) (incMod hY y)) := by
  unfold sum2D
  rw [← sumFin_decMod hX (fun x => sumFin Y (fun y => A x y * B (incMod hX x) (decMod hY y)))]
  congr 1; funext x
  rw [← sumFin_incMod hY (fun y => A (decMod hX x) y * B (incMod hX (decMod hX x)) (decMod hY y))]
  congr 1; funext y
  rw [incMod_decMod, decMod_incMod, Int.mul_comm]

private theorem pair_dec_id {X Y : Nat} (hX : 0 < X)
    (A B : Fin X → Fin Y → Int) :
    sum2D X Y (fun x y => A x y * B (decMod hX x) y) =
    sum2D X Y (fun x y => B x y * A (incMod hX x) y) := by
  unfold sum2D
  rw [← sumFin_incMod hX (fun x => sumFin Y (fun y => A x y * B (decMod hX x) y))]
  congr 1; funext x; congr 1; funext y
  rw [decMod_incMod, Int.mul_comm]

private def nbrSumField {X Y : Nat} (hX : 0 < X) (hY : 0 < Y)
    (F : Fin X → Fin Y → Int) (x : Fin X) (y : Fin Y) : Int :=
  F (decMod hX x) (decMod hY y) +
  F x             (decMod hY y) +
  F (incMod hX x) (decMod hY y) +
  F (decMod hX x) y             +
  F (incMod hX x) y             +
  F (decMod hX x) (incMod hY y) +
  F x             (incMod hY y) +
  F (incMod hX x) (incMod hY y)

private theorem sum2D_nbrSum_adj {X Y : Nat} (hX : 0 < X) (hY : 0 < Y)
    (A B : Fin X → Fin Y → Int) :
    sum2D X Y (fun x y => A x y * nbrSumField hX hY B x y) =
    sum2D X Y (fun x y => B x y * nbrSumField hX hY A x y) := by
  have hexp : ∀ (P Q : Fin X → Fin Y → Int),
      sum2D X Y (fun x y => P x y * nbrSumField hX hY Q x y) =
      sum2D X Y (fun x y => P x y * Q (decMod hX x) (decMod hY y)) +
      sum2D X Y (fun x y => P x y * Q x (decMod hY y)) +
      sum2D X Y (fun x y => P x y * Q (incMod hX x) (decMod hY y)) +
      sum2D X Y (fun x y => P x y * Q (decMod hX x) y) +
      sum2D X Y (fun x y => P x y * Q (incMod hX x) y) +
      sum2D X Y (fun x y => P x y * Q (decMod hX x) (incMod hY y)) +
      sum2D X Y (fun x y => P x y * Q x (incMod hY y)) +
      sum2D X Y (fun x y => P x y * Q (incMod hX x) (incMod hY y)) := by
    intro P Q
    unfold nbrSumField
    simp only [Int.mul_add, sum2D_add]
  rw [hexp A B, hexp B A]
  have e1 := pair_dec_dec hX hY A B
  have e2 := pair_id_dec hY A B
  have e3 := pair_inc_dec hX hY A B
  have e4 := pair_dec_id hX A B
  have e5 := (pair_dec_id hX B A).symm
  have e6 := (pair_inc_dec hX hY B A).symm
  have e7 := (pair_id_dec hY B A).symm
  have e8 := (pair_dec_dec hX hY B A).symm
  omega

private theorem p2_phoenix_birth_nbrSum {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (hpx : agar.IsPhoenix) (x : Fin X) (y : Fin Y) (t : Fin 2) :
    indBool (agar.cell x y (incMod agar.hT t)) *
      nbrSumField agar.hX agar.hY (fun u v => indBool (agar.cell u v t)) x y =
    3 * indBool (agar.cell x y (incMod agar.hT t)) := by
  cases hnext : agar.cell x y (incMod agar.hT t)
  · simp [indBool]
  · have hcur : agar.cell x y t = false := by
      cases hc : agar.cell x y t
      · rfl
      · exfalso; exact hpx x y t ⟨hc, hnext⟩
    have hv := agar.valid x y t
    rw [hnext, hcur] at hv
    unfold b3s23 at hv
    dsimp only at hv
    simp only [Bool.false_and, Bool.or_false] at hv
    have hv3 := beq_iff_eq.mp hv.symm
    change b2n _ + b2n _ + b2n _ + b2n _ + b2n _ + b2n _ + b2n _ + b2n _ = 3 at hv3
    have hvInt : (((b2n (agar.cell (decMod agar.hX x) (decMod agar.hY y) t) +
        b2n (agar.cell x (decMod agar.hY y) t) +
        b2n (agar.cell (incMod agar.hX x) (decMod agar.hY y) t) +
        b2n (agar.cell (decMod agar.hX x) y t) +
        b2n (agar.cell (incMod agar.hX x) y t) +
        b2n (agar.cell (decMod agar.hX x) (incMod agar.hY y) t) +
        b2n (agar.cell x (incMod agar.hY y) t) +
        b2n (agar.cell (incMod agar.hX x) (incMod agar.hY y) t)) : Nat) : Int) = 3 := by
      rw [hv3]; rfl
    simp only [Int.natCast_add, b2n_cast_indBool] at hvInt
    unfold nbrSumField
    dsimp only
    rw [show indBool true = 1 from rfl, Int.one_mul, Int.mul_one]
    exact hvInt

/-- Every doubly-periodic period-2 B3/S23 phoenix agar has equal live population in both phases. -/
theorem PeriodicAgar.p2_phoenix_phasePop_eq {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (hpx : agar.IsPhoenix) :
    agar.phasePop ⟨0, by decide⟩ = agar.phasePop ⟨1, by decide⟩ := by
  have ht01 : incMod agar.hT ⟨0, by decide⟩ = ⟨1, by decide⟩ := Fin.ext rfl
  have ht10 : incMod agar.hT ⟨1, by decide⟩ = ⟨0, by decide⟩ := Fin.ext rfl
  let F0 : Fin X → Fin Y → Int := fun x y => indBool (agar.cell x y ⟨0, by decide⟩)
  let F1 : Fin X → Fin Y → Int := fun x y => indBool (agar.cell x y ⟨1, by decide⟩)
  have hadj := sum2D_nbrSum_adj agar.hX agar.hY F1 F0
  have hL : sum2D X Y (fun x y => F1 x y * nbrSumField agar.hX agar.hY F0 x y) =
      3 * agar.phasePop ⟨1, by decide⟩ := by
    have hpt : (fun x y => F1 x y * nbrSumField agar.hX agar.hY F0 x y) =
        (fun x y => 3 * F1 x y) := by
      funext x y
      have hb := p2_phoenix_birth_nbrSum agar hpx x y ⟨0, by decide⟩
      rw [ht01] at hb
      exact hb
    rw [hpt, sum2D_mul]
    rfl
  have hR : sum2D X Y (fun x y => F0 x y * nbrSumField agar.hX agar.hY F1 x y) =
      3 * agar.phasePop ⟨0, by decide⟩ := by
    have hpt : (fun x y => F0 x y * nbrSumField agar.hX agar.hY F1 x y) =
        (fun x y => 3 * F0 x y) := by
      funext x y
      have hb := p2_phoenix_birth_nbrSum agar hpx x y ⟨1, by decide⟩
      rw [ht10] at hb
      exact hb
    rw [hpt, sum2D_mul]
    rfl
  rw [hL, hR] at hadj
  omega

private theorem sumFin_two (g : Fin 2 → Int) :
    sumFin 2 g = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := by
  unfold sumFin
  dsimp only [sumPrefix]
  omega

/-- Total space-time live count of a period-2 phoenix equals twice the population of either phase. -/
theorem PeriodicAgar.p2_phoenix_liveCount_eq {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (hpx : agar.IsPhoenix) (t : Fin 2) :
    agar.liveCount = 2 * agar.phasePop t := by
  have hsum : agar.liveCount = agar.phasePop ⟨0, by decide⟩ + agar.phasePop ⟨1, by decide⟩ := by
    unfold PeriodicAgar.liveCount sumTorus PeriodicAgar.phasePop
    have hinner : (fun x => sumFin Y (fun y => sumFin 2 (fun s => if agar.cell x y s then (1 : Int) else 0))) =
        (fun x => sumFin Y (fun y => if agar.cell x y ⟨0, by decide⟩ then (1 : Int) else 0) +
                  sumFin Y (fun y => if agar.cell x y ⟨1, by decide⟩ then (1 : Int) else 0)) := by
      funext x
      rw [← sumFin_add]
      congr 1; funext y
      exact sumFin_two (fun s => if agar.cell x y s then (1 : Int) else 0)
    rw [hinner, sumFin_add]
  have heq := agar.p2_phoenix_phasePop_eq hpx
  have ht : t = ⟨0, by decide⟩ ∨ t = ⟨1, by decide⟩ := by
    rcases t with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ht with rfl | rfl <;> omega

/-! ## 2. Self-Contained Verified RUP/LRAT Checker for 8×9×2 Phoenix Patches -/

namespace RigidityLRAT

abbrev Lit := Nat
abbrev Clause := List Lit

@[inline] def negLit (l : Lit) : Lit :=
  if l % 2 == 0 then l + 1 else l - 1

@[inline] def evalLit (assign : Nat → Bool) (l : Lit) : Bool :=
  assign (l / 2) == (l % 2 == 0)

def evalClause (assign : Nat → Bool) (cl : Clause) : Bool :=
  cl.any (evalLit assign)

theorem negLit_eval (assign : Nat → Bool) (l : Nat) :
    evalLit assign (negLit l) = !evalLit assign l := by
  unfold evalLit negLit
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    simp [h, h1, h2]
  · have h0 : l % 2 = 1 := by omega
    have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    simp [h0, h1, h2]

theorem evalClause_true_iff (assign : Nat → Bool) (cl : Clause) :
    evalClause assign cl = true ↔ ∃ l ∈ cl, evalLit assign l = true :=
  List.any_eq_true

def remaining (trues : List Lit) (cl : Clause) : List Lit :=
  cl.filter (fun l => !trues.contains (negLit l))

def checkHints (db : Array Clause) (trues : List Lit) : List Nat → Bool
  | [] => false
  | h :: hs =>
    if hh : h < db.size then
      match remaining trues db[h] with
      | [] => true
      | [u] => checkHints db (u :: trues) hs
      | _ => false
    else false

theorem checkHints_sound (assign : Nat → Bool) (db : Array Clause)
    (hdb : ∀ i (hi : i < db.size), evalClause assign db[i] = true)
    (hints : List Nat) (trues : List Lit)
    (ht : ∀ t ∈ trues, evalLit assign t = true)
    (hok : checkHints db trues hints = true) : False := by
  induction hints generalizing trues with
  | nil => simp [checkHints] at hok
  | cons h hs ih =>
    unfold checkHints at hok
    split at hok
    · next hh =>
      have hcl : evalClause assign db[h] = true := hdb h hh
      obtain ⟨l, hl_mem, hl_true⟩ := (evalClause_true_iff assign db[h]).mp hcl
      have hl_rem : l ∈ remaining trues db[h] := by
        unfold remaining
        rw [List.mem_filter]
        refine ⟨hl_mem, ?_⟩
        cases hc : trues.contains (negLit l)
        · rfl
        · exfalso
          have hmem : negLit l ∈ trues := by simpa using hc
          have h1 := ht (negLit l) hmem
          rw [negLit_eval, hl_true] at h1
          simp at h1
      cases hrem : remaining trues db[h] with
      | nil => rw [hrem] at hl_rem; simp at hl_rem
      | cons u rest =>
        cases rest with
        | nil =>
          rw [hrem] at hok hl_rem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl_rem
          subst hl_rem
          apply ih (l :: trues) _ hok
          intro t htmem
          simp only [List.mem_cons] at htmem
          rcases htmem with rfl | htmem
          · exact hl_true
          · exact ht t htmem
        | cons _ _ =>
          rw [hrem] at hok; simp at hok
    · simp at hok

theorem rup_step_sound (assign : Nat → Bool) (db : Array Clause)
    (hdb : ∀ i (hi : i < db.size), evalClause assign db[i] = true)
    (cl : Clause) (hints : List Nat)
    (hok : checkHints db (cl.map negLit) hints = true) :
    evalClause assign cl = true := by
  cases h : evalClause assign cl
  · exfalso
    apply checkHints_sound assign db hdb hints (cl.map negLit) _ hok
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨l, hl, rfl⟩ := ht
    rw [negLit_eval]
    cases hl_val : evalLit assign l
    · rfl
    · exfalso
      have : evalClause assign cl = true := (evalClause_true_iff assign cl).mpr ⟨l, hl, hl_val⟩
      rw [h] at this; simp at this
  · rfl

def checkSteps (db : Array Clause) : List (Clause × List Nat) → Bool
  | [] => false
  | (cl, hints) :: rest =>
    if checkHints db (cl.map negLit) hints then
      match cl, rest with
      | [], [] => true
      | _, _ => checkSteps (db.push cl) rest
    else false

theorem checkSteps_sound (assign : Nat → Bool) (steps : List (Clause × List Nat))
    (db : Array Clause)
    (hdb : ∀ i (hi : i < db.size), evalClause assign db[i] = true)
    (hok : checkSteps db steps = true) : False := by
  induction steps generalizing db with
  | nil => simp [checkSteps] at hok
  | cons step rest ih =>
    obtain ⟨cl, hints⟩ := step
    unfold checkSteps at hok
    split at hok
    · next hchk =>
      have hcl : evalClause assign cl = true := rup_step_sound assign db hdb cl hints hchk
      cases cl with
      | nil => simp [evalClause] at hcl
      | cons l ls =>
        apply ih (db.push (l :: ls)) _ hok
        intro i hi
        rw [Array.size_push] at hi
        by_cases hlt : i < db.size
        · rw [Array.getElem_push_lt hlt]; exact hdb i hlt
        · have heq : i = db.size := by omega
          subst heq; rw [Array.getElem_push_eq]; exact hcl
    · simp at hok

end RigidityLRAT

open RigidityLRAT

private def tZero : Fin 2 := ⟨0, by decide⟩
private def tOne : Fin 2 := ⟨1, by decide⟩

private def patchTime (rt : Nat) : Fin 2 :=
  if rt == 0 then tZero else tOne

@[inline] private def varIdx (px py rt : Nat) : Nat :=
  2 * (py * 8 + px) + rt

private def patchAssign {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (x0 : Fin X) (y0 : Fin Y) (v : Nat) : Bool :=
  let rt := v % 2
  let cellId := v / 2
  let px := cellId % 8
  let py := cellId / 8
  agar.cell (addMod agar.hX x0 px) (addMod agar.hY y0 py) (patchTime rt)

private theorem patchAssign_varIdx {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (x0 : Fin X) (y0 : Fin Y) (px py rt : Nat) (hpx8 : px < 8) (hrt2 : rt < 2) :
    patchAssign agar x0 y0 (varIdx px py rt) =
      agar.cell (addMod agar.hX x0 px) (addMod agar.hY y0 py) (patchTime rt) := by
  unfold patchAssign varIdx
  dsimp only
  have h1 : (2 * (py * 8 + px) + rt) % 2 = rt := by omega
  have h2 : ((2 * (py * 8 + px) + rt) / 2) % 8 = px := by omega
  have h3 : ((2 * (py * 8 + px) + rt) / 2) / 8 = py := by omega
  rw [h1, h2, h3]

private inductive InitTag where
  | phx (px py : Nat)
  | rule (ix iy rt : Nat)
  | hyp (rx ry rt : Nat)
  | goal
  deriving DecidableEq, Repr

private def isForcedLive (cl : Clause) (v : Nat) : Bool :=
  cl.contains (2 * v + 1)

private def isForcedDead (cl : Clause) (v : Nat) : Bool :=
  cl.contains (2 * v)

private theorem isForcedLive_sound {assign : Nat → Bool} {cl : Clause} {v : Nat}
    (hcl : evalClause assign cl = false) (hf : isForcedLive cl v = true) :
    assign v = true := by
  unfold isForcedLive at hf
  have hmem : 2 * v + 1 ∈ cl := by simpa using hf
  have hl_false : evalLit assign (2 * v + 1) = false := by
    cases hv : evalLit assign (2 * v + 1)
    · rfl
    · exfalso
      have := (evalClause_true_iff assign cl).mpr ⟨2 * v + 1, hmem, hv⟩
      rw [hcl] at this; simp at this
  unfold evalLit at hl_false
  have hd : (2 * v + 1) / 2 = v := by omega
  have hm : (2 * v + 1) % 2 = 1 := by omega
  rw [hd, hm] at hl_false
  cases ha : assign v <;> simp [ha] at hl_false ⊢

private theorem isForcedDead_sound {assign : Nat → Bool} {cl : Clause} {v : Nat}
    (hcl : evalClause assign cl = false) (hf : isForcedDead cl v = true) :
    assign v = false := by
  unfold isForcedDead at hf
  have hmem : 2 * v ∈ cl := by simpa using hf
  have hl_false : evalLit assign (2 * v) = false := by
    cases hv : evalLit assign (2 * v)
    · rfl
    · exfalso
      have := (evalClause_true_iff assign cl).mpr ⟨2 * v, hmem, hv⟩
      rw [hcl] at this; simp at this
  unfold evalLit at hl_false
  have hd : (2 * v) / 2 = v := by omega
  have hm : (2 * v) % 2 = 0 := by omega
  rw [hd, hm] at hl_false
  cases ha : assign v <;> simp [ha] at hl_false ⊢

private def nbVars (ix iy rt : Nat) : List Nat :=
  [varIdx ix iy rt, varIdx (ix + 1) iy rt, varIdx (ix + 2) iy rt,
   varIdx ix (iy + 1) rt, varIdx (ix + 2) (iy + 1) rt,
   varIdx ix (iy + 2) rt, varIdx (ix + 1) (iy + 2) rt, varIdx (ix + 2) (iy + 2) rt]

private def validInitClause (w0 w1 dx dy tw0 tw1 : Nat) (cl : Clause) (tag : InitTag) : Bool :=
  match tag with
  | .phx px py =>
    decide (px < 8) && decide (py < 9) &&
    isForcedLive cl (varIdx px py 0) && isForcedLive cl (varIdx px py 1)
  | .rule ix iy rt =>
    decide (ix < 6) && decide (iy < 7) && decide (rt < 2) &&
    let c := varIdx (ix + 1) (iy + 1) rt
    let nxt := varIdx (ix + 1) (iy + 1) (1 - rt)
    let nbs := nbVars ix iy rt
    let liveCnt := (nbs.filter (isForcedLive cl)).length
    let deadCnt := (nbs.filter (isForcedDead cl)).length
    ((isForcedLive cl nxt && (decide (4 ≤ liveCnt) || decide (6 ≤ deadCnt))) ||
     (isForcedDead cl nxt && decide (3 ≤ liveCnt) && decide (5 ≤ deadCnt)) ||
     (isForcedLive cl c && decide (2 ≤ liveCnt) && decide (5 ≤ deadCnt)))
  | .hyp rx ry rt =>
    decide (rx < 3) && decide (ry < 4) && decide (rt < 2) &&
    let w := if rt == 0 then w0 else w1
    let v := varIdx (2 + rx) (2 + ry) rt
    if bit w (3 * ry + rx) then isForcedDead cl v else isForcedLive cl v
  | .goal =>
    allLt 4 (fun ry =>
      allLt 3 (fun rx =>
        allLt 2 (fun rt =>
          let tw := if rt == 0 then tw0 else tw1
          let v := varIdx (2 + dx + rx) (2 + dy + ry) rt
          if bit tw (3 * ry + rx) then isForcedLive cl v else isForcedDead cl v)))

private def checkRigidityCert (w0 w1 dx dy tw0 tw1 : Nat)
    (inits : List (Clause × InitTag)) (steps : List (Clause × List Nat)) : Bool :=
  inits.all (fun p => validInitClause w0 w1 dx dy tw0 tw1 p.1 p.2) &&
  checkSteps (inits.map Prod.fst).toArray steps

private theorem filter_len_le_of_imp (L : List Nat) (p q : Nat → Bool)
    (h : ∀ v ∈ L, p v = true → q v = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem filter_disjoint_len_le (L : List Nat) (p q : Nat → Bool)
    (h : ∀ v ∈ L, !(p v && q v) = true) :
    (L.filter p).length + (L.filter q).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem filter_cons_len (f : Nat → Bool) (v : Nat) (vs : List Nat) :
    ((v :: vs).filter f).length = b2n (f v) + (vs.filter f).length := by
  cases hv : f v <;> simp [List.filter, b2n, hv, Nat.add_comm]

private theorem addMod_add {n : Nat} (hn : 0 < n) (z : Fin n) (a b : Nat) :
    addMod hn z (a + b) = addMod hn (addMod hn z a) b := by
  induction b with
  | zero => simp [addMod_zero]
  | succ b ih => rw [← Nat.add_assoc, addMod_succ, ih, ← addMod_succ]

private theorem incMod_patchTime {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (rt : Nat) (hrt : rt < 2) :
    incMod agar.hT (patchTime rt) = patchTime (1 - rt) := by
  have hcases : rt = 0 ∨ rt = 1 := by omega
  rcases hcases with rfl | rfl <;> exact Fin.ext rfl

private theorem validInitClause_sound {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (hpx : agar.IsPhoenix) (x0 : Fin X) (y0 : Fin Y)
    (w0 w1 dx dy tw0 tw1 : Nat) (_hdx : dx ≤ 1) (_hdy : dy ≤ 1)
    (hhyp : ∀ rx ry rt, rx < 3 → ry < 4 → rt < 2 →
      patchAssign agar x0 y0 (varIdx (2 + rx) (2 + ry) rt) =
        bit (if rt == 0 then w0 else w1) (3 * ry + rx))
    (hnotGoal : ¬ (∀ rx ry rt, rx < 3 → ry < 4 → rt < 2 →
      patchAssign agar x0 y0 (varIdx (2 + dx + rx) (2 + dy + ry) rt) =
        bit (if rt == 0 then tw0 else tw1) (3 * ry + rx)))
    (cl : Clause) (tag : InitTag)
    (hv : validInitClause w0 w1 dx dy tw0 tw1 cl tag = true) :
    evalClause (patchAssign agar x0 y0) cl = true := by
  let assign := patchAssign agar x0 y0
  cases hcl : evalClause assign cl
  · exfalso
    cases tag with
    | phx px py =>
      unfold validInitClause at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨hpx8, _⟩, hf0⟩, hf1⟩
      have ha0 := isForcedLive_sound hcl hf0
      have ha1 := isForcedLive_sound hcl hf1
      dsimp only [assign] at ha0 ha1
      rw [patchAssign_varIdx agar x0 y0 px py 0 hpx8 (by omega)] at ha0
      rw [patchAssign_varIdx agar x0 y0 px py 1 hpx8 (by omega)] at ha1
      have hinc : incMod agar.hT (patchTime 0) = patchTime 1 := incMod_patchTime agar 0 (by omega)
      rw [← hinc] at ha1
      exact hpx _ _ (patchTime 0) ⟨ha0, ha1⟩
    | rule ix iy rt =>
      unfold validInitClause at hv
      dsimp only at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨hix6, _⟩, hrt2⟩, hcases⟩
      let cnt := ((nbVars ix iy rt).filter assign).length
      have hge : ((nbVars ix iy rt).filter (isForcedLive cl)).length ≤ cnt :=
        filter_len_le_of_imp (nbVars ix iy rt) _ _ (fun _ _ h => isForcedLive_sound hcl h)
      have hle : cnt + ((nbVars ix iy rt).filter (isForcedDead cl)).length ≤ 8 := by
        have hlen : (nbVars ix iy rt).length = 8 := rfl
        rw [← hlen, Nat.add_comm]
        apply filter_disjoint_len_le
        intro q _
        cases hd : isForcedDead cl q
        · simp
        · have hq0 := isForcedDead_sound hcl hd
          simp [hq0]
      have hcnt_eq : cnt =
          (if agar.cell (addMod agar.hX (addMod agar.hX x0 ix) 0) (addMod agar.hY (addMod agar.hY y0 iy) 0) (patchTime rt) then 1 else 0) +
          (if agar.cell (addMod agar.hX (addMod agar.hX x0 ix) 1) (addMod agar.hY (addMod agar.hY y0 iy) 0) (patchTime rt) then 1 else 0) +
          (if agar.cell (addMod agar.hX (addMod agar.hX x0 ix) 2) (addMod agar.hY (addMod agar.hY y0 iy) 0) (patchTime rt) then 1 else 0) +
          (if agar.cell (addMod agar.hX (addMod agar.hX x0 ix) 0) (addMod agar.hY (addMod agar.hY y0 iy) 1) (patchTime rt) then 1 else 0) +
          (if agar.cell (addMod agar.hX (addMod agar.hX x0 ix) 2) (addMod agar.hY (addMod agar.hY y0 iy) 1) (patchTime rt) then 1 else 0) +
          (if agar.cell (addMod agar.hX (addMod agar.hX x0 ix) 0) (addMod agar.hY (addMod agar.hY y0 iy) 2) (patchTime rt) then 1 else 0) +
          (if agar.cell (addMod agar.hX (addMod agar.hX x0 ix) 1) (addMod agar.hY (addMod agar.hY y0 iy) 2) (patchTime rt) then 1 else 0) +
          (if agar.cell (addMod agar.hX (addMod agar.hX x0 ix) 2) (addMod agar.hY (addMod agar.hY y0 iy) 2) (patchTime rt) then 1 else 0) := by
        change ((nbVars ix iy rt).filter assign).length = _
        unfold nbVars
        rw [filter_cons_len, filter_cons_len, filter_cons_len, filter_cons_len,
            filter_cons_len, filter_cons_len, filter_cons_len, filter_cons_len]
        have hnil : (([] : List Nat).filter assign).length = 0 := rfl
        rw [hnil, Nat.add_zero]
        dsimp only [assign]
        rw [patchAssign_varIdx agar x0 y0 ix iy rt (by omega) hrt2,
            patchAssign_varIdx agar x0 y0 (ix + 1) iy rt (by omega) hrt2,
            patchAssign_varIdx agar x0 y0 (ix + 2) iy rt (by omega) hrt2,
            patchAssign_varIdx agar x0 y0 ix (iy + 1) rt (by omega) hrt2,
            patchAssign_varIdx agar x0 y0 (ix + 2) (iy + 1) rt (by omega) hrt2,
            patchAssign_varIdx agar x0 y0 ix (iy + 2) rt (by omega) hrt2,
            patchAssign_varIdx agar x0 y0 (ix + 1) (iy + 2) rt (by omega) hrt2,
            patchAssign_varIdx agar x0 y0 (ix + 2) (iy + 2) rt (by omega) hrt2]
        simp only [← addMod_add, Nat.add_zero]
        dsimp only [b2n]
        omega
      have hvf := agar.valid_forward (addMod agar.hX x0 ix) (addMod agar.hY y0 iy) (patchTime rt)
      unfold b3s23 at hvf
      dsimp only at hvf
      rw [← hcnt_eq, incMod_patchTime agar rt hrt2] at hvf
      have hc_eq : assign (varIdx (ix + 1) (iy + 1) rt) =
          agar.cell (addMod agar.hX (addMod agar.hX x0 ix) 1) (addMod agar.hY (addMod agar.hY y0 iy) 1) (patchTime rt) := by
        dsimp only [assign]
        rw [patchAssign_varIdx agar x0 y0 (ix + 1) (iy + 1) rt (by omega) hrt2, ← addMod_add, ← addMod_add]
      have hnxt_eq : assign (varIdx (ix + 1) (iy + 1) (1 - rt)) =
          agar.cell (addMod agar.hX (addMod agar.hX x0 ix) 1) (addMod agar.hY (addMod agar.hY y0 iy) 1) (patchTime (1 - rt)) := by
        dsimp only [assign]
        rw [patchAssign_varIdx agar x0 y0 (ix + 1) (iy + 1) (1 - rt) (by omega) (by omega), ← addMod_add, ← addMod_add]
      have hdisj : ¬ (assign (varIdx (ix + 1) (iy + 1) rt) = true ∧
                      assign (varIdx (ix + 1) (iy + 1) (1 - rt)) = true) := by
        rw [hc_eq, hnxt_eq, ← incMod_patchTime agar rt hrt2]
        exact hpx _ _ (patchTime rt)
      rw [← hc_eq, ← hnxt_eq] at hvf
      dsimp only [cnt] at hge hle hvf
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcases
      rcases hcases with (⟨hfnL, h4 | h6⟩ | ⟨⟨hfnD, h3⟩, h5⟩) | ⟨⟨hfcL, h2⟩, h5⟩
      · have hnxt1 := isForcedLive_sound hcl hfnL
        have hc0 : assign (varIdx (ix + 1) (iy + 1) rt) = false := by
          cases hcv : assign (varIdx (ix + 1) (iy + 1) rt)
          · rfl
          · exfalso; exact hdisj ⟨hcv, hnxt1⟩
        rw [hnxt1, hc0] at hvf
        simp only [Bool.false_and, Bool.or_false] at hvf
        have heq3 := beq_iff_eq.mp hvf.symm
        omega
      · have hnxt1 := isForcedLive_sound hcl hfnL
        have hc0 : assign (varIdx (ix + 1) (iy + 1) rt) = false := by
          cases hcv : assign (varIdx (ix + 1) (iy + 1) rt)
          · rfl
          · exfalso; exact hdisj ⟨hcv, hnxt1⟩
        rw [hnxt1, hc0] at hvf
        simp only [Bool.false_and, Bool.or_false] at hvf
        have heq3 := beq_iff_eq.mp hvf.symm
        omega
      · have hnxt0 := isForcedDead_sound hcl hfnD
        rw [hnxt0] at hvf
        have hne3 : ((nbVars ix iy rt).filter assign).length ≠ 3 := by
          intro he3; rw [he3] at hvf; simp at hvf
        omega
      · have hc1 := isForcedLive_sound hcl hfcL
        have hnxt0 : assign (varIdx (ix + 1) (iy + 1) (1 - rt)) = false := by
          cases hnv : assign (varIdx (ix + 1) (iy + 1) (1 - rt))
          · rfl
          · exfalso; exact hdisj ⟨hc1, hnv⟩
        rw [hc1, hnxt0] at hvf
        have hne23 : ((nbVars ix iy rt).filter assign).length ≠ 2 ∧
                     ((nbVars ix iy rt).filter assign).length ≠ 3 := by
          refine ⟨fun he2 => ?_, fun he3 => ?_⟩
          · rw [he2] at hvf; simp at hvf
          · rw [he3] at hvf; simp at hvf
        omega
    | hyp rx ry rt =>
      unfold validInitClause at hv
      dsimp only at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨hrx3, hry4⟩, hrt2⟩, hbit⟩
      have hexp := hhyp rx ry rt hrx3 hry4 hrt2
      cases hb : bit (if rt == 0 then w0 else w1) (3 * ry + rx)
      · rw [hb] at hbit hexp
        have h1 := isForcedLive_sound hcl hbit
        dsimp only [assign] at h1
        rw [hexp] at h1; simp at h1
      · rw [hb] at hbit hexp
        have h0 := isForcedDead_sound hcl hbit
        dsimp only [assign] at h0
        rw [hexp] at h0; simp at h0
    | goal =>
      unfold validInitClause at hv
      apply hnotGoal
      intro rx ry rt hrx3 hry4 hrt2
      have h1 := allLt_spec 4 _ hv ry hry4
      have h2 := allLt_spec 3 _ h1 rx hrx3
      have h3 := allLt_spec 2 _ h2 rt hrt2
      dsimp only at h3
      cases hb : bit (if rt == 0 then tw0 else tw1) (3 * ry + rx)
      · rw [hb] at h3
        exact isForcedDead_sound hcl h3
      · rw [hb] at h3
        exact isForcedLive_sound hcl h3
  · rfl

private theorem pack3_of_bits_fin8 (c : Fin 8) :
    pack3 (bit c.val 0) (bit c.val 1) (bit c.val 2) = c.val := by
  revert c; decide

private theorem pack3_of_bits_lt8 (c : Nat) (hc : c < 8) :
    pack3 (bit c 0) (bit c 1) (bit c 2) = c :=
  pack3_of_bits_fin8 ⟨c, hc⟩

private def sel4 (c0 c1 c2 c3 ry : Nat) : Nat :=
  if ry == 0 then c0 else if ry == 1 then c1 else if ry == 2 then c2 else c3

private theorem bit_key34_sub (c0 c1 c2 c3 rx ry : Nat)
    (h0 : c0 < 8) (h1 : c1 < 8) (h2 : c2 < 8) (_h3 : c3 < 8)
    (hrx : rx < 3) (hry : ry < 4) :
    bit (key34 c0 c1 c2 c3) (3 * ry + rx) =
      bit (sel4 c0 c1 c2 c3 ry) rx := by
  unfold key34 bit sel4
  have hry_c : ry = 0 ∨ ry = 1 ∨ ry = 2 ∨ ry = 3 := by omega
  have hrx_c : rx = 0 ∨ rx = 1 ∨ rx = 2 := by omega
  rcases hry_c with rfl | rfl | rfl | rfl <;> rcases hrx_c with rfl | rfl | rfl
  all_goals
    dsimp
    simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    congr 1; omega

private theorem keyW34_eq_iff_bits {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (z : Fin X) (w : Fin Y) (t : Fin 2) (m : Nat) (hm : m < 4096) :
    keyW34 agar z w t = m ↔
      ∀ rx ry, rx < 3 → ry < 4 →
        agar.cell (addMod agar.hX z rx) (addMod agar.hY w ry) t = bit m (3 * ry + rx) := by
  let c0 := row3P2 agar z w t
  let c1 := row3P2 agar z (addMod agar.hY w 1) t
  let c2 := row3P2 agar z (addMod agar.hY w 2) t
  let c3 := row3P2 agar z (addMod agar.hY w 3) t
  have hc0 : c0 < 8 := pack3_lt _ _ _
  have hc1 : c1 < 8 := pack3_lt _ _ _
  have hc2 : c2 < 8 := pack3_lt _ _ _
  have hc3 : c3 < 8 := pack3_lt _ _ _
  have hcell_bit : ∀ rx ry, rx < 3 → ry < 4 →
      agar.cell (addMod agar.hX z rx) (addMod agar.hY w ry) t =
        bit (sel4 c0 c1 c2 c3 ry) rx := by
    intro rx ry hrx hry
    have hry_c : ry = 0 ∨ ry = 1 ∨ ry = 2 ∨ ry = 3 := by omega
    have hrx_c : rx = 0 ∨ rx = 1 ∨ rx = 2 := by omega
    rcases hry_c with rfl | rfl | rfl | rfl <;> rcases hrx_c with rfl | rfl | rfl
    · rw [addMod_zero agar.hY]; exact (bit_row3P2_0 agar z w t).symm
    · rw [addMod_zero agar.hY]; exact (bit_row3P2_1 agar z w t).symm
    · rw [addMod_zero agar.hY]; exact (bit_row3P2_2 agar z w t).symm
    · exact (bit_row3P2_0 agar z (addMod agar.hY w 1) t).symm
    · exact (bit_row3P2_1 agar z (addMod agar.hY w 1) t).symm
    · exact (bit_row3P2_2 agar z (addMod agar.hY w 1) t).symm
    · exact (bit_row3P2_0 agar z (addMod agar.hY w 2) t).symm
    · exact (bit_row3P2_1 agar z (addMod agar.hY w 2) t).symm
    · exact (bit_row3P2_2 agar z (addMod agar.hY w 2) t).symm
    · exact (bit_row3P2_0 agar z (addMod agar.hY w 3) t).symm
    · exact (bit_row3P2_1 agar z (addMod agar.hY w 3) t).symm
    · exact (bit_row3P2_2 agar z (addMod agar.hY w 3) t).symm
  constructor
  · intro heq rx ry hrx hry
    rw [hcell_bit rx ry hrx hry, ← bit_key34_sub c0 c1 c2 c3 rx ry hc0 hc1 hc2 hc3 hrx hry]
    dsimp only [c0, c1, c2, c3]
    rw [show key34 (row3P2 agar z w t) (row3P2 agar z (addMod agar.hY w 1) t)
          (row3P2 agar z (addMod agar.hY w 2) t) (row3P2 agar z (addMod agar.hY w 3) t) =
        keyW34 agar z w t from rfl, heq]
  · intro hbits
    let m0 := m % 8
    let m1 := (m / 8) % 8
    let m2 := (m / 64) % 8
    let m3 := (m / 512) % 8
    have hm_decomp : m = key34 m0 m1 m2 m3 := by
      unfold key34; dsimp only [m0, m1, m2, m3]; omega
    have hrow_eq : ∀ ry, ry < 4 →
        sel4 c0 c1 c2 c3 ry = sel4 m0 m1 m2 m3 ry := by
      intro ry hry
      have hl8 : sel4 c0 c1 c2 c3 ry < 8 := by
        have : ry = 0 ∨ ry = 1 ∨ ry = 2 ∨ ry = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact hc0
        · exact hc1
        · exact hc2
        · exact hc3
      have hr8 : sel4 m0 m1 m2 m3 ry < 8 := by
        have : ry = 0 ∨ ry = 1 ∨ ry = 2 ∨ ry = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> (dsimp [sel4, m0, m1, m2, m3]; omega)
      rw [← pack3_of_bits_lt8 (sel4 c0 c1 c2 c3 ry) hl8,
          ← pack3_of_bits_lt8 (sel4 m0 m1 m2 m3 ry) hr8]
      have hb : ∀ rx, rx < 3 → bit (sel4 c0 c1 c2 c3 ry) rx = bit (sel4 m0 m1 m2 m3 ry) rx := by
        intro rx hrx
        have h1 := hbits rx ry hrx hry
        rw [hcell_bit rx ry hrx hry] at h1
        rw [h1, hm_decomp]
        exact bit_key34_sub m0 m1 m2 m3 rx ry (by omega) (by omega) (by omega) (by omega) hrx hry
      rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega)]
    have e0 : c0 = m0 := hrow_eq 0 (by omega)
    have e1 : c1 = m1 := hrow_eq 1 (by omega)
    have e2 : c2 = m2 := hrow_eq 2 (by omega)
    have e3 : c3 = m3 := hrow_eq 3 (by omega)
    unfold keyW34
    change key34 c0 c1 c2 c3 = m
    rw [e0, e1, e2, e3, ← hm_decomp]

private theorem rigidityCert_sound {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (hpx : agar.IsPhoenix)
    (w0 w1 dx dy tw0 tw1 : Nat)
    (hdx : dx ≤ 1) (hdy : dy ≤ 1) (htw0 : tw0 < 4096) (htw1 : tw1 < 4096)
    (inits : List (Clause × InitTag)) (steps : List (Clause × List Nat))
    (hcert : checkRigidityCert w0 w1 dx dy tw0 tw1 inits steps = true)
    (x : Fin X) (y : Fin Y)
    (hw0 : keyW34 agar x y tZero = w0) (hw1 : keyW34 agar x y tOne = w1) :
    keyW34 agar (addMod agar.hX x dx) (addMod agar.hY y dy) tZero = tw0 ∧
    keyW34 agar (addMod agar.hX x dx) (addMod agar.hY y dy) tOne = tw1 := by
  let x0 := decMod agar.hX (decMod agar.hX x)
  let y0 := decMod agar.hY (decMod agar.hY y)
  have hx02 : addMod agar.hX x0 2 = x := by
    rw [addMod_succ, addMod_succ, addMod_zero, incMod_decMod, incMod_decMod]
  have hy02 : addMod agar.hY y0 2 = y := by
    rw [addMod_succ, addMod_succ, addMod_zero, incMod_decMod, incMod_decMod]
  have hw0_lt : w0 < 4096 := by
    rw [← hw0]; unfold keyW34 key34
    have := pack3_lt (agar.cell (addMod agar.hX x 0) y tZero) (agar.cell (addMod agar.hX x 1) y tZero) (agar.cell (addMod agar.hX x 2) y tZero)
    have := pack3_lt (agar.cell (addMod agar.hX x 0) (addMod agar.hY y 1) tZero) (agar.cell (addMod agar.hX x 1) (addMod agar.hY y 1) tZero) (agar.cell (addMod agar.hX x 2) (addMod agar.hY y 1) tZero)
    have := pack3_lt (agar.cell (addMod agar.hX x 0) (addMod agar.hY y 2) tZero) (agar.cell (addMod agar.hX x 1) (addMod agar.hY y 2) tZero) (agar.cell (addMod agar.hX x 2) (addMod agar.hY y 2) tZero)
    have := pack3_lt (agar.cell (addMod agar.hX x 0) (addMod agar.hY y 3) tZero) (agar.cell (addMod agar.hX x 1) (addMod agar.hY y 3) tZero) (agar.cell (addMod agar.hX x 2) (addMod agar.hY y 3) tZero)
    unfold row3P2; omega
  have hw1_lt : w1 < 4096 := by
    rw [← hw1]; unfold keyW34 key34
    have := pack3_lt (agar.cell (addMod agar.hX x 0) y tOne) (agar.cell (addMod agar.hX x 1) y tOne) (agar.cell (addMod agar.hX x 2) y tOne)
    have := pack3_lt (agar.cell (addMod agar.hX x 0) (addMod agar.hY y 1) tOne) (agar.cell (addMod agar.hX x 1) (addMod agar.hY y 1) tOne) (agar.cell (addMod agar.hX x 2) (addMod agar.hY y 1) tOne)
    have := pack3_lt (agar.cell (addMod agar.hX x 0) (addMod agar.hY y 2) tOne) (agar.cell (addMod agar.hX x 1) (addMod agar.hY y 2) tOne) (agar.cell (addMod agar.hX x 2) (addMod agar.hY y 2) tOne)
    have := pack3_lt (agar.cell (addMod agar.hX x 0) (addMod agar.hY y 3) tOne) (agar.cell (addMod agar.hX x 1) (addMod agar.hY y 3) tOne) (agar.cell (addMod agar.hX x 2) (addMod agar.hY y 3) tOne)
    unfold row3P2; omega
  have hbits0 := (keyW34_eq_iff_bits agar x y tZero w0 hw0_lt).mp hw0
  have hbits1 := (keyW34_eq_iff_bits agar x y tOne w1 hw1_lt).mp hw1
  have hhyp : ∀ rx ry rt, rx < 3 → ry < 4 → rt < 2 →
      patchAssign agar x0 y0 (varIdx (2 + rx) (2 + ry) rt) =
        bit (if rt == 0 then w0 else w1) (3 * ry + rx) := by
    intro rx ry rt hrx hry hrt
    rw [patchAssign_varIdx agar x0 y0 (2 + rx) (2 + ry) rt (by omega) hrt,
        addMod_add agar.hX x0 2 rx, hx02, addMod_add agar.hY y0 2 ry, hy02]
    have hrtc : rt = 0 ∨ rt = 1 := by omega
    rcases hrtc with rfl | rfl
    · exact hbits0 rx ry hrx hry
    · exact hbits1 rx ry hrx hry
  unfold checkRigidityCert at hcert
  simp only [Bool.and_eq_true, List.all_eq_true] at hcert
  rcases hcert with ⟨hinits, hsteps⟩
  have hgoalBits : ∀ rx ry rt, rx < 3 → ry < 4 → rt < 2 →
      patchAssign agar x0 y0 (varIdx (2 + dx + rx) (2 + dy + ry) rt) =
        bit (if rt == 0 then tw0 else tw1) (3 * ry + rx) := by
    apply Classical.byContradiction
    intro hnot
    let db := (inits.map Prod.fst).toArray
    have hdb : ∀ i (hi : i < db.size), evalClause (patchAssign agar x0 y0) db[i] = true := by
      intro i hi
      have hsz : db.size = inits.length := by simp [db]
      have hi_len : i < inits.length := by omega
      have hget : db[i] = (inits[i]'hi_len).1 := by simp [db]
      rw [hget]
      have hmem : inits[i]'hi_len ∈ inits := List.getElem_mem hi_len
      exact validInitClause_sound agar hpx x0 y0 w0 w1 dx dy tw0 tw1 hdx hdy hhyp hnot
        (inits[i]'hi_len).1 (inits[i]'hi_len).2 (hinits _ hmem)
    exact checkSteps_sound (patchAssign agar x0 y0) steps db hdb hsteps
  refine ⟨(keyW34_eq_iff_bits agar _ _ tZero tw0 htw0).mpr ?_,
          (keyW34_eq_iff_bits agar _ _ tOne tw1 htw1).mpr ?_⟩
  · intro rx ry hrx hry
    have hg := hgoalBits rx ry 0 hrx hry (by omega)
    rw [patchAssign_varIdx agar x0 y0 (2 + dx + rx) (2 + dy + ry) 0 (by omega) (by omega),
        addMod_add agar.hX x0 (2 + dx) rx, addMod_add agar.hX x0 2 dx, hx02,
        addMod_add agar.hY y0 (2 + dy) ry, addMod_add agar.hY y0 2 dy, hy02] at hg
    exact hg
  · intro rx ry hrx hry
    have hg := hgoalBits rx ry 1 hrx hry (by omega)
    rw [patchAssign_varIdx agar x0 y0 (2 + dx + rx) (2 + dy + ry) 1 (by omega) (by omega),
        addMod_add agar.hX x0 (2 + dx) rx, addMod_add agar.hX x0 2 dx, hx02,
        addMod_add agar.hY y0 (2 + dy) ry, addMod_add agar.hY y0 2 dy, hy02] at hg
    exact hg

/-! ### Pruned LRAT Certificates for the 8 Base Implications -/

private def cert_V0_R_init : List (List Nat × InitTag) := [([17, 19], .phx 4 0), ([21, 23], .phx 5 0), ([25, 27], .phx 6 0), ([45, 47], .phx 3 1), ([49, 51], .phx 4 1), ([53, 55], .phx 5 1), ([89, 91], .phx 6 2), ([153, 155], .phx 6 4), ([157, 159], .phx 7 4), ([185, 187], .phx 6 5), ([189, 191], .phx 7 5), ([209, 211], .phx 4 6), ([213, 215], .phx 5 6), ([5, 8, 32, 37, 40, 64, 68, 73], .rule 0 0 0), ([4, 8, 12, 37, 42, 44, 68, 73, 77], .rule 1 0 0), ([9, 47, 49, 73, 77], .rule 2 0 0), ([41, 47, 49, 73, 77], .rule 2 0 0), ([13, 17, 45, 51, 77], .rule 3 0 0), ([13, 21, 45, 51, 77], .rule 3 0 0), ([13, 45, 51, 77, 85], .rule 3 0 0), ([17, 21, 45, 51, 77], .rule 3 0 0), ([12, 16, 20, 51, 52, 80, 84], .rule 3 0 0), ([13, 16, 20, 44, 49, 52, 77, 80], .rule 3 0 0), ([47, 49, 55, 83, 87], .rule 3 0 1), ([18, 22, 46, 51, 55, 78, 83, 86], .rule 3 0 1), ([17, 49, 55, 57, 89], .rule 4 0 0), ([21, 49, 55, 57, 89], .rule 4 0 0), ([16, 20, 48, 55, 56, 80, 84], .rule 4 0 0), ([16, 24, 48, 55, 56, 80, 84], .rule 4 0 0), ([16, 48, 55, 56, 80, 84, 88], .rule 4 0 0), ([20, 24, 48, 55, 56, 80, 84], .rule 4 0 0), ([20, 48, 55, 56, 80, 84, 88], .rule 4 0 0), ([19, 22, 26, 51, 52, 58, 83, 86, 90], .rule 4 0 1), ([18, 23, 26, 51, 52, 58, 83, 86, 90], .rule 4 0 1), ([21, 59, 61, 89, 93], .rule 5 0 0), ([25, 59, 61, 89, 93], .rule 5 0 0), ([33, 37, 71, 73, 105], .rule 0 1 0), ([36, 40, 44, 68, 74, 77, 100, 105, 109], .rule 1 1 0), ([43, 47, 71, 73, 103], .rule 1 1 1), ([47, 51, 77, 83, 115], .rule 2 1 1), ([45, 49, 77, 83, 109], .rule 3 1 0), ([44, 48, 52, 83, 84, 112, 116], .rule 3 1 0), ([46, 50, 55, 78, 80, 87, 110, 115, 118], .rule 3 1 1), ([46, 50, 55, 78, 80, 86, 110, 115, 119], .rule 3 1 1), ([46, 54, 78, 83, 87, 110, 115, 118], .rule 3 1 1), ([50, 54, 78, 83, 87, 110, 115, 118], .rule 3 1 1), ([46, 54, 78, 83, 86, 110, 115, 119], .rule 3 1 1), ([50, 54, 78, 83, 86, 110, 115, 119], .rule 3 1 1), ([48, 52, 80, 87, 88, 112, 116], .rule 4 1 0), ([49, 52, 56, 80, 86, 89, 112, 116, 121], .rule 4 1 0), ([48, 52, 57, 80, 86, 89, 112, 116, 121], .rule 4 1 0), ([51, 55, 83, 85, 115], .rule 4 1 1), ([55, 83, 85, 115, 119], .rule 4 1 1), ([52, 56, 60, 84, 90, 93, 116, 121, 125], .rule 5 1 0), ([55, 59, 89, 95, 119], .rule 5 1 1), ([55, 59, 89, 119, 127], .rule 5 1 1), ([65, 73, 103, 105, 137], .rule 0 2 0), ([69, 73, 103, 105, 137], .rule 0 2 0), ([73, 97, 103, 105, 137], .rule 0 2 0), ([73, 103, 105, 129, 137], .rule 0 2 0), ([73, 103, 105, 133, 137], .rule 0 2 0), ([64, 68, 73, 96, 101, 105, 128, 132], .rule 0 2 0), ([70, 74, 78, 105, 110, 138, 142], .rule 1 2 1), ([74, 78, 102, 105, 110, 138, 142], .rule 1 2 1), ([74, 78, 105, 110, 134, 138, 142], .rule 1 2 1), ([77, 85, 109, 115, 141], .rule 3 2 0), ([77, 109, 115, 117, 141], .rule 3 2 0), ([77, 109, 115, 141, 149], .rule 3 2 0), ([78, 83, 86, 110, 115, 118, 142, 147], .rule 3 2 1), ([78, 83, 110, 115, 118, 142, 147, 150], .rule 3 2 1), ([80, 84, 88, 112, 119, 144, 148], .rule 4 2 0), ([80, 84, 112, 119, 120, 144, 148], .rule 4 2 0), ([80, 84, 112, 119, 144, 148, 152], .rule 4 2 0), ([80, 84, 89, 112, 118, 121, 144, 148, 153], .rule 4 2 0), ([84, 89, 92, 116, 121, 148, 153, 156], .rule 5 2 0), ([84, 89, 116, 121, 124, 148, 153, 156], .rule 5 2 0), ([87, 91, 119, 121, 151], .rule 5 2 1), ([87, 95, 119, 121, 151], .rule 5 2 1), ([87, 119, 121, 127, 151], .rule 5 2 1), ([87, 119, 121, 151, 155], .rule 5 2 1), ([87, 119, 121, 151, 159], .rule 5 2 1), ([86, 90, 94, 121, 126, 154, 158], .rule 5 2 1), ([87, 90, 94, 119, 123, 126, 154, 158], .rule 5 2 1), ([105, 135, 137, 161, 169], .rule 0 3 0), ([105, 135, 137, 165, 169], .rule 0 3 0), ([106, 110, 137, 142, 166, 170, 174], .rule 1 3 1), ([109, 141, 147, 173, 181], .rule 3 3 0), ([110, 115, 119, 142, 144, 150, 174, 179, 182], .rule 3 3 1), ([112, 116, 120, 144, 151, 176, 180], .rule 4 3 0), ([112, 116, 144, 151, 152, 176, 180], .rule 4 3 0), ([112, 116, 144, 151, 176, 180, 184], .rule 4 3 0), ([112, 116, 121, 144, 150, 153, 176, 180, 185], .rule 4 3 0), ([116, 121, 148, 153, 156, 180, 185, 188], .rule 5 3 0), ([122, 126, 153, 158, 182, 186, 190], .rule 5 3 1), ([137, 167, 169, 193, 197], .rule 0 4 0), ([132, 137, 141, 164, 170, 173, 196, 200, 204], .rule 1 4 0), ([135, 167, 169, 203, 207], .rule 1 4 1), ([147, 173, 179, 207, 211], .rule 2 4 1), ([141, 173, 179, 205, 209], .rule 3 4 0), ([144, 148, 179, 180, 204, 208, 212], .rule 3 4 0), ([142, 147, 151, 174, 176, 182, 206, 210, 215], .rule 3 4 1), ([142, 147, 150, 174, 176, 183, 206, 210, 215], .rule 3 4 1), ([142, 147, 151, 174, 179, 182, 206, 214], .rule 3 4 1), ([142, 147, 151, 174, 179, 182, 210, 214], .rule 3 4 1), ([142, 147, 150, 174, 179, 183, 206, 214], .rule 3 4 1), ([142, 147, 150, 174, 179, 183, 210, 214], .rule 3 4 1), ([144, 148, 176, 183, 184, 208, 212], .rule 4 4 0), ([144, 148, 153, 176, 182, 185, 209, 212, 216], .rule 4 4 0), ([144, 148, 153, 176, 182, 185, 208, 212, 217], .rule 4 4 0), ([147, 151, 179, 181, 215], .rule 4 4 1), ([148, 153, 157, 180, 185, 188, 212, 216], .rule 5 4 0), ([160, 164, 169, 192, 197, 200, 225, 232], .rule 0 5 0), ([160, 164, 169, 192, 197, 200, 224, 229], .rule 0 5 0), ([164, 169, 173, 197, 202, 204, 228, 232, 236], .rule 1 5 0), ([169, 173, 201, 207, 209], .rule 2 5 0), ([169, 173, 207, 209, 233], .rule 2 5 0), ([173, 176, 180, 204, 209, 212, 237, 240], .rule 3 5 0), ([179, 183, 207, 209, 215], .rule 3 5 1), ([185, 209, 215, 217, 241], .rule 4 5 0), ([72], .hyp 0 0 0), ([75], .hyp 0 0 1), ([76], .hyp 1 0 0), ([79], .hyp 1 0 1), ([81], .hyp 2 0 0), ([82], .hyp 2 0 1), ([104], .hyp 0 1 0), ([107], .hyp 0 1 1), ([108], .hyp 1 1 0), ([111], .hyp 1 1 1), ([113], .hyp 2 1 0), ([114], .hyp 2 1 1), ([136], .hyp 0 2 0), ([139], .hyp 0 2 1), ([140], .hyp 1 2 0), ([143], .hyp 1 2 1), ([145], .hyp 2 2 0), ([146], .hyp 2 2 1), ([168], .hyp 0 3 0), ([171], .hyp 0 3 1), ([172], .hyp 1 3 0), ([175], .hyp 1 3 1), ([177], .hyp 2 3 0), ([178], .hyp 2 3 1), ([77, 78, 80, 83, 84, 87, 109, 110, 112, 115, 116, 119, 141, 142, 144, 147, 148, 151, 173, 174, 176, 179, 180, 183], .goal)]
private def cert_V0_R_steps : List (List Nat × List Nat) := [([54, 87, 118], [121, 122, 124, 128, 130, 44, 45, 39]), ([118], [121, 122, 123, 124, 127, 128, 129, 130, 133, 134, 135, 136, 139, 141, 68, 69, 144, 65, 66, 67, 86, 88, 89, 73, 5, 48, 4, 23, 42]), ([214, 150, 183], [134, 136, 139, 140, 142, 104, 105, 97]), ([150], [121, 123, 127, 128, 129, 130, 133, 134, 135, 136, 139, 140, 141, 142, 145, 87, 146, 65, 66, 67, 71, 72, 86, 91, 12, 106, 11, 117, 101]), ([54, 86], [121, 122, 124, 128, 130, 145, 46, 47, 39]), ([44, 55, 86, 52], [119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 145, 52, 62, 63, 66, 67, 70, 71, 41, 56, 57, 58, 59, 60, 61, 49, 25, 26, 4, 22, 43, 15, 16, 38, 37, 14, 13, 36]), ([214, 182], [134, 136, 139, 140, 142, 147, 102, 103, 97]), ([204, 212, 182, 215], [119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 145, 147, 109, 63, 64, 65, 66, 67, 72, 60, 83, 84, 85, 90, 99, 107, 118, 11, 116, 100, 96, 114, 115, 95, 113, 94, 111, 112]), ([13, 48, 55, 56, 45, 51], [121, 123, 17, 18, 19, 27]), ([16, 51, 52, 58, 86, 46, 55, 48, 56, 12], [122, 123, 124, 130, 51, 21, 28, 29, 1, 2, 6, 24, 32]), ([58, 48, 55, 56, 51, 52, 86, 46, 45, 12], [121, 122, 123, 124, 130, 153, 51, 20, 30, 31, 0, 2, 6, 24, 33]), ([86], [121, 122, 123, 124, 127, 128, 129, 130, 133, 135, 145, 148, 65, 66, 67, 70, 71, 72, 5, 149, 6, 7, 3, 40, 43, 50, 152, 154, 54, 55, 81, 8, 74, 75, 53, 34, 35, 30]), ([], [121, 122, 123, 124, 127, 128, 129, 130, 133, 134, 135, 136, 139, 140, 141, 142, 145, 147, 155, 65, 66, 67, 71, 72, 86, 143, 90, 76, 77, 78, 79, 80, 82, 150, 9, 93, 12, 151, 10, 98, 92, 110, 108])]

private def cert_V0_D_init : List (List Nat × InitTag) := [([149, 151], .phx 5 4), ([181, 183], .phx 5 5), ([185, 187], .phx 6 5), ([193, 195], .phx 0 6), ([197, 199], .phx 1 6), ([201, 203], .phx 2 6), ([205, 207], .phx 3 6), ([209, 211], .phx 4 6), ([213, 215], .phx 5 6), ([233, 235], .phx 2 7), ([73, 103, 105, 129, 137], .rule 0 2 0), ([73, 103, 105, 133, 137], .rule 0 2 0), ([74, 78, 102, 105, 110, 138, 142], .rule 1 2 1), ([74, 78, 105, 110, 134, 138, 142], .rule 1 2 1), ([77, 85, 109, 115, 141], .rule 3 2 0), ([77, 109, 115, 117, 141], .rule 3 2 0), ([77, 109, 115, 141, 149], .rule 3 2 0), ([78, 83, 110, 115, 118, 142, 147, 150], .rule 3 2 1), ([80, 84, 112, 119, 120, 144, 148], .rule 4 2 0), ([80, 84, 112, 119, 144, 148, 152], .rule 4 2 0), ([105, 135, 137, 161, 169], .rule 0 3 0), ([105, 135, 137, 165, 169], .rule 0 3 0), ([106, 110, 137, 142, 166, 170, 174], .rule 1 3 1), ([109, 141, 147, 173, 181], .rule 3 3 0), ([110, 115, 119, 142, 144, 150, 174, 179, 182], .rule 3 3 1), ([112, 116, 144, 151, 176, 180, 184], .rule 4 3 0), ([112, 116, 121, 144, 150, 153, 176, 180, 185], .rule 4 3 0), ([115, 119, 147, 149, 183], .rule 4 3 1), ([137, 167, 169, 193, 197], .rule 0 4 0), ([137, 167, 169, 197, 201], .rule 0 4 0), ([128, 132, 160, 167, 192, 196, 200], .rule 0 4 0), ([135, 138, 162, 167, 170, 194, 199, 202], .rule 0 4 1), ([132, 137, 141, 164, 170, 173, 196, 200, 204], .rule 1 4 0), ([135, 167, 169, 199, 207], .rule 1 4 1), ([135, 167, 169, 203, 207], .rule 1 4 1), ([138, 142, 169, 174, 198, 202, 206], .rule 1 4 1), ([137, 141, 144, 169, 174, 176, 200, 204, 208], .rule 2 4 0), ([147, 173, 179, 207, 211], .rule 2 4 1), ([138, 142, 170, 173, 202, 206, 210], .rule 2 4 1), ([141, 173, 179, 205, 209], .rule 3 4 0), ([144, 148, 179, 180, 204, 208, 212], .rule 3 4 0), ([142, 147, 151, 174, 176, 182, 206, 211, 214], .rule 3 4 1), ([142, 147, 150, 174, 176, 183, 207, 210, 214], .rule 3 4 1), ([142, 147, 151, 174, 179, 182, 206, 210], .rule 3 4 1), ([142, 147, 151, 174, 179, 206, 210, 214], .rule 3 4 1), ([142, 147, 150, 174, 179, 183, 206, 210], .rule 3 4 1), ([142, 147, 150, 174, 179, 183, 206, 214], .rule 3 4 1), ([144, 148, 176, 183, 184, 208, 212], .rule 4 4 0), ([151, 183, 185, 215, 219], .rule 5 4 1), ([169, 193, 199, 229, 233], .rule 0 5 0), ([160, 164, 169, 192, 197, 200, 225, 232], .rule 0 5 0), ([160, 164, 169, 192, 197, 200, 224, 229], .rule 0 5 0), ([163, 167, 170, 194, 199, 202, 226, 234], .rule 0 5 1), ([163, 167, 170, 194, 199, 202, 230, 234], .rule 0 5 1), ([169, 173, 203, 205, 233], .rule 1 5 0), ([169, 173, 203, 205, 237], .rule 1 5 0), ([164, 169, 173, 197, 202, 204, 228, 232, 236], .rule 1 5 0), ([164, 169, 173, 196, 202, 204, 229, 232, 236], .rule 1 5 0), ([164, 169, 173, 196, 201, 204, 228, 232], .rule 1 5 0), ([167, 170, 174, 199, 200, 206, 231, 234, 238], .rule 1 5 1), ([169, 173, 201, 207, 233], .rule 2 5 0), ([169, 173, 201, 207, 237], .rule 2 5 0), ([169, 173, 207, 209, 233], .rule 2 5 0), ([169, 173, 207, 209, 237], .rule 2 5 0), ([169, 173, 176, 200, 205, 208, 232, 236], .rule 2 5 0), ([169, 173, 176, 200, 205, 208, 232, 240], .rule 2 5 0), ([173, 205, 211, 237, 241], .rule 3 5 0), ([179, 183, 207, 209, 215], .rule 3 5 1), ([179, 183, 209, 215, 243], .rule 3 5 1), ([179, 183, 209, 215, 247], .rule 3 5 1), ([174, 179, 183, 206, 208, 214, 239, 242, 246], .rule 3 5 1), ([174, 179, 183, 206, 211, 214, 238, 242], .rule 3 5 1), ([179, 183, 211, 213, 243], .rule 4 5 1), ([179, 183, 211, 213, 247], .rule 4 5 1), ([179, 183, 186, 210, 215, 218, 242, 246], .rule 4 5 1), ([194, 199, 202, 227, 228, 234, 259, 262, 266], .rule 0 6 1), ([194, 199, 202, 227, 231, 234, 258, 262], .rule 0 6 1), ([199, 231, 233, 239, 263], .rule 1 6 1), ([199, 231, 233, 239, 267], .rule 1 6 1), ([72], .hyp 0 0 0), ([75], .hyp 0 0 1), ([76], .hyp 1 0 0), ([79], .hyp 1 0 1), ([81], .hyp 2 0 0), ([82], .hyp 2 0 1), ([104], .hyp 0 1 0), ([107], .hyp 0 1 1), ([108], .hyp 1 1 0), ([111], .hyp 1 1 1), ([113], .hyp 2 1 0), ([114], .hyp 2 1 1), ([136], .hyp 0 2 0), ([139], .hyp 0 2 1), ([140], .hyp 1 2 0), ([143], .hyp 1 2 1), ([145], .hyp 2 2 0), ([146], .hyp 2 2 1), ([168], .hyp 0 3 0), ([171], .hyp 0 3 1), ([172], .hyp 1 3 0), ([175], .hyp 1 3 1), ([177], .hyp 2 3 0), ([178], .hyp 2 3 1), ([105, 106, 109, 110, 112, 115, 137, 138, 141, 142, 144, 147, 169, 170, 173, 174, 176, 179, 201, 202, 205, 206, 208, 211], .goal)]
private def cert_V0_D_steps : List (List Nat × List Nat) := [([206, 204, 150, 183], [1, 82, 84, 88, 90, 94, 95, 96, 100, 102, 45, 46, 17, 27, 7, 8, 40]), ([150, 204], [81, 82, 83, 84, 87, 88, 89, 90, 93, 94, 95, 96, 99, 100, 101, 102, 17, 24, 104, 14, 15, 16, 18, 19, 23, 26, 37, 42, 67, 47, 8]), ([209, 186, 151, 185, 206], [7, 94, 96, 100, 102, 43, 44, 48, 68, 69, 74]), ([206, 151, 204, 186, 185], [0, 87, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 106, 36, 23, 40, 5, 8, 38, 41, 72, 73, 70, 71]), ([200, 202, 204, 207], [79, 80, 82, 85, 86, 88, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 36, 62, 63, 12, 13, 11, 20, 21, 22, 32, 28, 50, 51, 56]), ([204], [80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 105, 13, 15, 21, 22, 23, 25, 2, 107, 34, 108, 29, 60, 61, 57, 58]), ([233, 194, 199, 202, 200, 163, 193], [9, 80, 82, 85, 86, 88, 91, 92, 94, 97, 98, 100, 49, 13, 22, 33, 52, 53, 59, 77, 78, 75, 76]), ([202, 200], [79, 80, 82, 85, 86, 88, 91, 92, 93, 94, 97, 98, 99, 100, 101, 102, 109, 12, 13, 10, 11, 20, 22, 39, 6, 35, 38, 4, 30, 3, 31, 110, 64, 65, 66]), ([200], [93, 97, 99, 101, 102, 109, 111, 39, 54, 55, 64]), ([], [85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 109, 112, 39, 6, 5, 103, 38])]

private def cert_V1_R_init : List (List Nat × InitTag) := [([76, 80, 84, 108, 115, 140, 144], .rule 3 2 0), ([76, 80, 108, 115, 116, 140, 144], .rule 3 2 0), ([76, 80, 108, 115, 140, 144, 148], .rule 3 2 0), ([83, 87, 115, 117, 147], .rule 4 2 1), ([83, 91, 115, 117, 147], .rule 4 2 1), ([83, 115, 117, 123, 147], .rule 4 2 1), ([83, 115, 117, 147, 151], .rule 4 2 1), ([83, 115, 117, 147, 155], .rule 4 2 1), ([83, 86, 90, 115, 119, 122, 150, 154], .rule 4 2 1), ([108, 112, 140, 147, 172, 176, 180], .rule 3 3 0), ([115, 147, 149, 179, 183], .rule 4 3 1), ([77], .hyp 1 0 0), ([78], .hyp 1 0 1), ([81], .hyp 2 0 0), ([82], .hyp 2 0 1), ([109], .hyp 1 1 0), ([110], .hyp 1 1 1), ([113], .hyp 2 1 0), ([114], .hyp 2 1 1), ([141], .hyp 1 2 0), ([142], .hyp 1 2 1), ([145], .hyp 2 2 0), ([146], .hyp 2 2 1), ([173], .hyp 1 3 0), ([174], .hyp 1 3 1), ([177], .hyp 2 3 0), ([178], .hyp 2 3 1), ([76, 79, 80, 83, 85, 86, 108, 111, 112, 115, 117, 118, 140, 143, 144, 147, 149, 150, 172, 175, 176, 179, 181, 182], .goal)]
private def cert_V1_R_steps : List (List Nat × List Nat) := [([], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 27, 10])]

private def cert_V1_D_init : List (List Nat × InitTag) := [([165, 167], .phx 1 5), ([197, 199], .phx 1 6), ([201, 203], .phx 2 6), ([205, 207], .phx 3 6), ([209, 211], .phx 4 6), ([213, 215], .phx 5 6), ([217, 219], .phx 6 6), ([69, 73, 103, 105, 137], .rule 0 2 0), ([70, 74, 98, 101, 106, 134, 138], .rule 0 2 1), ([70, 74, 101, 106, 130, 134, 138], .rule 0 2 1), ([68, 73, 76, 105, 108, 132, 137, 140], .rule 1 2 0), ([73, 76, 100, 105, 108, 132, 137, 140], .rule 1 2 0), ([71, 79, 105, 111, 143], .rule 1 2 1), ([79, 105, 111, 135, 143], .rule 1 2 1), ([76, 80, 108, 115, 116, 140, 144], .rule 3 2 0), ([76, 80, 108, 115, 140, 144, 148], .rule 3 2 0), ([83, 115, 117, 147, 151], .rule 4 2 1), ([83, 115, 117, 147, 155], .rule 4 2 1), ([105, 135, 137, 165, 169], .rule 0 3 0), ([99, 102, 106, 131, 132, 138, 163, 166, 170], .rule 0 3 1), ([101, 105, 108, 132, 138, 140, 164, 169, 172], .rule 1 3 0), ([111, 137, 143, 167, 175], .rule 1 3 1), ([108, 112, 140, 147, 172, 176, 180], .rule 3 3 0), ([115, 147, 149, 179, 183], .rule 4 3 1), ([115, 147, 149, 179, 187], .rule 4 3 1), ([134, 138, 162, 165, 170, 198, 202], .rule 0 4 1), ([133, 137, 140, 165, 170, 172, 196, 200, 204], .rule 1 4 0), ([132, 137, 140, 165, 170, 172, 196, 200, 205], .rule 1 4 0), ([133, 137, 140, 164, 169, 172, 196, 204], .rule 1 4 0), ([133, 137, 140, 164, 169, 172, 200, 204], .rule 1 4 0), ([132, 137, 140, 165, 169, 172, 196, 204], .rule 1 4 0), ([132, 137, 140, 165, 169, 172, 200, 204], .rule 1 4 0), ([143, 169, 175, 203, 207], .rule 1 4 1), ([134, 138, 166, 169, 198, 202, 206], .rule 1 4 1), ([137, 169, 175, 201, 205], .rule 2 4 0), ([137, 169, 175, 205, 209], .rule 2 4 0), ([140, 144, 175, 176, 200, 204, 208], .rule 2 4 0), ([138, 143, 147, 170, 172, 179, 202, 206, 210], .rule 2 4 1), ([140, 144, 172, 179, 204, 208, 212], .rule 3 4 0), ([143, 147, 150, 175, 176, 182, 206, 210, 214], .rule 3 4 1), ([144, 149, 176, 181, 184, 208, 213, 216], .rule 4 4 0), ([147, 179, 181, 211, 215], .rule 4 4 1), ([147, 179, 181, 215, 219], .rule 4 4 1), ([150, 154, 181, 186, 210, 214, 218], .rule 4 4 1), ([165, 169, 199, 201, 229], .rule 0 5 0), ([165, 169, 199, 201, 233], .rule 0 5 0), ([165, 169, 197, 203, 205], .rule 1 5 0), ([165, 169, 172, 196, 201, 204, 228, 232], .rule 1 5 0), ([166, 170, 175, 198, 203, 206, 235, 238], .rule 1 5 1), ([175, 179, 203, 205, 211], .rule 2 5 1), ([175, 179, 203, 205, 239], .rule 2 5 1), ([175, 179, 203, 205, 243], .rule 2 5 1), ([175, 179, 205, 211, 235], .rule 2 5 1), ([175, 179, 205, 211, 239], .rule 2 5 1), ([175, 179, 205, 211, 243], .rule 2 5 1), ([170, 175, 179, 203, 204, 210, 234, 238, 242], .rule 2 5 1), ([170, 175, 179, 202, 204, 210, 235, 238, 242], .rule 2 5 1), ([170, 175, 179, 202, 207, 210, 234, 238], .rule 2 5 1), ([170, 175, 202, 207, 211, 234, 238, 242], .rule 2 5 1), ([175, 179, 207, 209, 239], .rule 3 5 1), ([175, 179, 207, 209, 243], .rule 3 5 1), ([175, 179, 209, 215, 239], .rule 3 5 1), ([175, 179, 209, 215, 243], .rule 3 5 1), ([175, 179, 182, 206, 208, 215, 238, 242, 246], .rule 3 5 1), ([175, 179, 182, 206, 211, 214, 238, 242], .rule 3 5 1), ([176, 181, 185, 208, 214, 216, 241, 244, 248], .rule 4 5 0), ([176, 181, 185, 208, 213, 216, 240, 244], .rule 4 5 0), ([179, 182, 186, 210, 215, 218, 242, 247], .rule 4 5 1), ([181, 185, 213, 219, 245], .rule 5 5 0), ([181, 185, 213, 219, 249], .rule 5 5 0), ([72], .hyp 0 0 0), ([75], .hyp 0 0 1), ([77], .hyp 1 0 0), ([78], .hyp 1 0 1), ([81], .hyp 2 0 0), ([82], .hyp 2 0 1), ([104], .hyp 0 1 0), ([107], .hyp 0 1 1), ([109], .hyp 1 1 0), ([110], .hyp 1 1 1), ([113], .hyp 2 1 0), ([114], .hyp 2 1 1), ([136], .hyp 0 2 0), ([139], .hyp 0 2 1), ([141], .hyp 1 2 0), ([142], .hyp 1 2 1), ([145], .hyp 2 2 0), ([146], .hyp 2 2 1), ([168], .hyp 0 3 0), ([171], .hyp 0 3 1), ([173], .hyp 1 3 0), ([174], .hyp 1 3 1), ([177], .hyp 2 3 0), ([178], .hyp 2 3 1), ([105, 106, 108, 111, 112, 115, 137, 138, 140, 143, 144, 147, 169, 170, 172, 175, 176, 179, 201, 202, 204, 207, 208, 211], .goal)]
private def cert_V1_D_steps : List (List Nat × List Nat) := [([204, 162, 165, 132], [76, 82, 83, 84, 88, 89, 90, 30, 31, 18, 1, 2, 25]), ([132, 76], [70, 71, 73, 76, 77, 78, 79, 82, 83, 84, 85, 88, 89, 90, 91, 10, 11, 20, 7, 12, 13, 8, 9, 21, 19, 95, 34, 27, 1, 46, 25]), ([200, 204, 206, 165], [0, 72, 74, 75, 76, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 26, 36, 18, 14, 15, 16, 23, 1, 4, 33, 39, 61, 62, 48, 55]), ([165, 204, 206], [0, 76, 82, 83, 88, 90, 97, 18, 2, 33, 1, 44, 45, 47]), ([206, 204], [72, 73, 76, 79, 82, 83, 84, 85, 88, 90, 91, 96, 98, 28, 29, 13, 21, 1, 2, 33]), ([209, 202, 207, 204], [4, 89, 91, 93, 59, 60, 56, 57]), ([204], [72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 99, 14, 15, 16, 17, 22, 24, 32, 100, 36, 38, 94, 5, 43, 6, 40, 68, 69, 65, 66]), ([211], [72, 74, 78, 80, 81, 84, 86, 87, 89, 90, 91, 92, 93, 101, 49, 52, 53, 54, 58, 15, 22, 23, 41, 64]), ([], [72, 74, 75, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 101, 102, 14, 15, 16, 22, 23, 24, 35, 3, 37, 39, 42, 50, 51, 63, 67])]

private def cert_H0_R_init : List (List Nat × InitTag) := [([21, 23], .phx 5 0), ([53, 55], .phx 5 1), ([85, 87], .phx 5 2), ([89, 91], .phx 6 2), ([117, 119], .phx 5 3), ([149, 151], .phx 5 4), ([181, 183], .phx 5 5), ([213, 215], .phx 5 6), ([245, 247], .phx 5 7), ([9, 47, 73, 77, 81], .rule 2 0 0), ([13, 47, 73, 77, 81], .rule 2 0 0), ([17, 47, 73, 77, 81], .rule 2 0 0), ([41, 47, 73, 77, 81], .rule 2 0 0), ([47, 49, 73, 77, 81], .rule 2 0 0), ([8, 12, 16, 40, 45, 48, 73, 77], .rule 2 0 0), ([21, 51, 53, 77, 81], .rule 3 0 0), ([51, 53, 77, 81, 85], .rule 3 0 0), ([12, 16, 20, 44, 51, 52, 84], .rule 3 0 0), ([18, 22, 47, 51, 55, 78, 82, 86], .rule 3 0 1), ([21, 55, 57, 81, 89], .rule 4 0 0), ([16, 20, 25, 48, 53, 57, 84, 88], .rule 4 0 0), ([16, 20, 24, 48, 53, 57, 81, 84], .rule 4 0 0), ([19, 22, 26, 51, 55, 82, 86, 90], .rule 4 0 1), ([19, 22, 51, 55, 58, 82, 86, 90], .rule 4 0 1), ([22, 27, 31, 55, 56, 62, 86, 90, 94], .rule 5 0 1), ([22, 27, 30, 55, 59, 62, 86, 90], .rule 5 0 1), ([46, 74, 77, 82, 106, 110, 114], .rule 2 1 1), ([50, 74, 77, 82, 106, 110, 114], .rule 2 1 1), ([44, 48, 52, 77, 82, 84, 109, 113, 116], .rule 3 1 0), ([47, 51, 55, 81, 87], .rule 3 1 1), ([47, 51, 81, 87, 119], .rule 3 1 1), ([54, 78, 81, 86, 110, 114, 118], .rule 3 1 1), ([53, 81, 87, 89, 113], .rule 4 1 0), ([53, 81, 87, 113, 121], .rule 4 1 0), ([81, 87, 89, 113, 117], .rule 4 1 0), ([81, 87, 113, 117, 121], .rule 4 1 0), ([48, 53, 56, 81, 86, 88, 113, 116, 120], .rule 4 1 0), ([48, 52, 57, 81, 86, 88, 113, 116, 120], .rule 4 1 0), ([48, 52, 56, 81, 85, 88, 113, 116], .rule 4 1 0), ([54, 82, 85, 90, 114, 118, 122], .rule 4 1 1), ([51, 55, 59, 82, 84, 90, 114, 118, 122], .rule 4 1 1), ([55, 59, 63, 89, 123], .rule 5 1 1), ([55, 59, 89, 95, 123], .rule 5 1 1), ([77, 81, 84, 109, 114, 116, 140, 144, 148], .rule 3 2 0), ([78, 82, 86, 110, 113, 118, 150], .rule 3 2 1), ([81, 85, 89, 113, 119], .rule 4 2 0), ([81, 85, 113, 119, 121], .rule 4 2 0), ([81, 85, 113, 119, 149], .rule 4 2 0), ([81, 89, 113, 119, 149], .rule 4 2 0), ([81, 113, 119, 121, 149], .rule 4 2 0), ([81, 84, 88, 113, 118, 120, 144, 149, 152], .rule 4 2 0), ([81, 84, 88, 113, 117, 120, 144, 148], .rule 4 2 0), ([81, 84, 88, 113, 117, 144, 148, 152], .rule 4 2 0), ([82, 87, 91, 114, 116, 122, 147, 150, 154], .rule 4 2 1), ([109, 113, 117, 147, 149], .rule 3 3 0), ([109, 113, 117, 147, 181], .rule 3 3 0), ([109, 113, 147, 149, 181], .rule 3 3 0), ([116, 140, 147, 148, 172, 176, 180], .rule 3 3 0), ([110, 114, 118, 143, 144, 150, 175, 179, 182], .rule 3 3 1), ([113, 117, 121, 151, 153], .rule 4 3 0), ([113, 116, 120, 144, 149, 153, 176, 180], .rule 4 3 0), ([123, 147, 149, 179, 183], .rule 4 3 1), ([147, 149, 155, 179, 183], .rule 4 3 1), ([114, 118, 123, 147, 148, 154, 179, 182, 186], .rule 4 3 1), ([114, 118, 122, 147, 151, 154, 179, 182], .rule 4 3 1), ([136, 140, 144, 168, 175, 176, 204], .rule 2 4 0), ([136, 140, 144, 168, 175, 176, 208], .rule 2 4 0), ([140, 144, 148, 172, 179, 180, 212], .rule 3 4 0), ([147, 151, 155, 179, 181], .rule 4 4 1), ([147, 151, 179, 181, 187], .rule 4 4 1), ([171, 175, 179, 203, 205], .rule 2 5 1), ([171, 175, 179, 205, 211], .rule 2 5 1), ([171, 175, 179, 205, 235], .rule 2 5 1), ([171, 175, 179, 205, 239], .rule 2 5 1), ([171, 175, 179, 205, 243], .rule 2 5 1), ([171, 175, 202, 207, 210, 234, 238, 242], .rule 2 5 1), ([172, 176, 180, 205, 209, 213, 240, 244], .rule 3 5 0), ([182, 206, 209, 214, 238, 242, 246], .rule 3 5 1), ([176, 180, 185, 209, 213, 216, 244, 248], .rule 4 5 0), ([176, 180, 184, 209, 213, 216, 241, 244], .rule 4 5 0), ([209, 213, 217, 241, 247], .rule 4 6 0), ([209, 213, 241, 247, 249], .rule 4 6 0), ([72], .hyp 0 0 0), ([75], .hyp 0 0 1), ([76], .hyp 1 0 0), ([79], .hyp 1 0 1), ([80], .hyp 2 0 0), ([83], .hyp 2 0 1), ([107], .hyp 0 1 1), ([108], .hyp 1 1 0), ([111], .hyp 1 1 1), ([112], .hyp 2 1 0), ([115], .hyp 2 1 1), ([137], .hyp 0 2 0), ([141], .hyp 1 2 0), ([142], .hyp 1 2 1), ([145], .hyp 2 2 0), ([146], .hyp 2 2 1), ([169], .hyp 0 3 0), ([170], .hyp 0 3 1), ([173], .hyp 1 3 0), ([174], .hyp 1 3 1), ([177], .hyp 2 3 0), ([178], .hyp 2 3 1), ([77, 78, 81, 82, 85, 86, 109, 110, 113, 114, 117, 118, 140, 143, 144, 147, 148, 151, 172, 175, 176, 179, 180, 183], .goal)]
private def cert_H0_R_steps : List (List Nat × List Nat) := [([118, 182, 148, 181, 86], [85, 87, 90, 91, 92, 97, 103, 44, 68, 69, 63, 64]), ([148, 116], [82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 100, 102, 43, 57, 26, 27, 13, 16, 2, 6, 105, 45, 46, 37, 38]), ([118, 116, 149, 180, 150], [82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 101, 102, 103, 44, 58, 61, 62, 53, 26, 27, 9, 10, 11, 12, 13, 14, 29, 39, 28, 32, 33, 50, 60]), ([116], [82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 97, 106, 26, 27, 9, 10, 11, 12, 13, 14, 56, 5, 107, 30, 47, 48, 49, 28, 36, 15, 20, 21]), ([87], [2, 86, 89, 91, 96, 97, 108, 34, 35, 51, 54]), ([247], [8, 89, 91, 93, 94, 96, 97, 98, 100, 101, 102, 103, 108, 54, 55, 65, 66, 67, 76, 80, 81, 78, 79]), ([89], [3, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 108, 109, 110, 26, 27, 9, 10, 11, 12, 13, 14, 54, 55, 65, 66, 67, 70, 71, 72, 73, 74, 75, 4, 31, 44, 7, 77, 104, 1, 17, 0, 19, 18, 22, 23, 40, 41, 42, 24, 25]), ([], [84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 108, 109, 110, 111, 54, 55, 65, 66, 67, 70, 71, 72, 73, 74, 75, 4, 44, 7, 77, 104, 51, 52, 59])]

private def cert_H0_D_init : List (List Nat × InitTag) := [([136, 140, 144, 168, 175, 176, 200], .rule 2 4 0), ([136, 140, 144, 168, 175, 176, 204], .rule 2 4 0), ([136, 140, 144, 168, 175, 176, 208], .rule 2 4 0), ([171, 175, 179, 203, 205], .rule 2 5 1), ([171, 175, 179, 205, 211], .rule 2 5 1), ([171, 175, 179, 205, 235], .rule 2 5 1), ([171, 175, 179, 205, 239], .rule 2 5 1), ([171, 175, 179, 205, 243], .rule 2 5 1), ([171, 175, 202, 207, 210, 234, 238, 242], .rule 2 5 1), ([104], .hyp 0 1 0), ([107], .hyp 0 1 1), ([108], .hyp 1 1 0), ([111], .hyp 1 1 1), ([112], .hyp 2 1 0), ([115], .hyp 2 1 1), ([137], .hyp 0 2 0), ([138], .hyp 0 2 1), ([141], .hyp 1 2 0), ([142], .hyp 1 2 1), ([145], .hyp 2 2 0), ([146], .hyp 2 2 1), ([169], .hyp 0 3 0), ([170], .hyp 0 3 1), ([173], .hyp 1 3 0), ([174], .hyp 1 3 1), ([177], .hyp 2 3 0), ([178], .hyp 2 3 1), ([105, 106, 109, 110, 113, 114, 136, 139, 140, 143, 144, 147, 168, 171, 172, 175, 176, 179, 201, 202, 205, 206, 209, 210], .goal)]
private def cert_H0_D_steps : List (List Nat × List Nat) := [([], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 0, 1, 2, 3, 4, 5, 6, 7, 8, 27])]

private def cert_H1_R_init : List (List Nat × InitTag) := [([53, 55], .phx 5 1), ([85, 87], .phx 5 2), ([117, 119], .phx 5 3), ([149, 151], .phx 5 4), ([181, 183], .phx 5 5), ([213, 215], .phx 5 6), ([49, 55, 57, 81, 85], .rule 4 0 0), ([49, 55, 81, 85, 89], .rule 4 0 0), ([47, 77, 107, 111, 115], .rule 2 1 1), ([51, 77, 107, 111, 115], .rule 2 1 1), ([48, 52, 77, 81, 85, 108, 112, 116], .rule 3 1 0), ([55, 81, 87, 111, 115], .rule 3 1 1), ([81, 87, 111, 115, 119], .rule 3 1 1), ([46, 50, 54, 78, 81, 86, 118], .rule 3 1 1), ([49, 52, 56, 81, 85, 88, 112, 116], .rule 4 1 0), ([50, 54, 59, 82, 87, 115, 118, 122], .rule 4 1 1), ([50, 54, 58, 82, 87, 91, 115, 118], .rule 4 1 1), ([77, 81, 115, 117, 149], .rule 3 2 0), ([84, 108, 115, 116, 140, 144, 148], .rule 3 2 0), ([78, 82, 86, 111, 112, 118, 143, 147, 150], .rule 3 2 1), ([87, 115, 117, 123, 147], .rule 4 2 1), ([87, 115, 117, 147, 151], .rule 4 2 1), ([87, 115, 117, 147, 155], .rule 4 2 1), ([91, 115, 117, 147, 151], .rule 4 2 1), ([115, 117, 123, 147, 151], .rule 4 2 1), ([115, 117, 147, 151, 155], .rule 4 2 1), ([82, 87, 90, 115, 116, 122, 147, 150, 154], .rule 4 2 1), ([82, 86, 91, 115, 116, 122, 147, 150, 154], .rule 4 2 1), ([82, 86, 90, 115, 119, 122, 147, 150], .rule 4 2 1), ([82, 86, 90, 115, 119, 122, 147, 154], .rule 4 2 1), ([108, 112, 116, 140, 147, 148, 180], .rule 3 3 0), ([111, 115, 118, 143, 144, 150, 174, 178, 182], .rule 3 3 1), ([115, 119, 123, 147, 149], .rule 4 3 1), ([115, 119, 147, 149, 155], .rule 4 3 1), ([115, 123, 147, 149, 183], .rule 4 3 1), ([115, 147, 149, 155, 183], .rule 4 3 1), ([115, 118, 122, 147, 148, 154, 178, 183, 186], .rule 4 3 1), ([115, 118, 122, 147, 151, 154, 178, 182], .rule 4 3 1), ([139, 143, 147, 173, 207], .rule 2 4 1), ([139, 143, 147, 173, 211], .rule 2 4 1), ([140, 144, 148, 173, 177, 181, 208, 212], .rule 3 4 0), ([143, 147, 151, 177, 183], .rule 3 4 1), ([143, 147, 177, 183, 215], .rule 3 4 1), ([150, 174, 177, 182, 206, 210, 214], .rule 3 4 1), ([144, 148, 153, 177, 182, 184, 209, 212, 216], .rule 4 4 0), ([144, 148, 152, 177, 181, 184, 209, 212], .rule 4 4 0), ([147, 150, 154, 178, 183, 187, 210, 214], .rule 4 4 1), ([177, 181, 185, 209, 215], .rule 4 5 0), ([177, 181, 209, 215, 217], .rule 4 5 0), ([76], .hyp 1 0 0), ([79], .hyp 1 0 1), ([80], .hyp 2 0 0), ([83], .hyp 2 0 1), ([106], .hyp 0 1 1), ([109], .hyp 1 1 0), ([110], .hyp 1 1 1), ([113], .hyp 2 1 0), ([114], .hyp 2 1 1), ([138], .hyp 0 2 1), ([141], .hyp 1 2 0), ([142], .hyp 1 2 1), ([145], .hyp 2 2 0), ([146], .hyp 2 2 1), ([172], .hyp 1 3 0), ([175], .hyp 1 3 1), ([176], .hyp 2 3 0), ([179], .hyp 2 3 1), ([77, 78, 81, 82, 85, 86, 108, 111, 112, 115, 116, 119, 140, 143, 144, 147, 148, 151, 173, 174, 177, 178, 181, 182], .goal)]
private def cert_H1_R_steps : List (List Nat × List Nat) := [([55, 85, 116], [0, 49, 51, 54, 56, 10, 6, 7, 14]), ([148, 116], [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 18, 30, 68, 8, 9, 38, 39, 1, 4, 13, 67, 43, 5, 40, 47, 48, 44, 45]), ([118, 116, 150, 149], [49, 50, 51, 52, 53, 55, 56, 57, 60, 61, 62, 64, 66, 19, 31, 34, 35, 9, 11, 15, 16, 26]), ([116], [51, 52, 55, 57, 62, 69, 3, 70, 12, 32, 33, 27, 28]), ([150], [49, 50, 51, 52, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 71, 17, 39, 2, 19, 31, 20, 22, 36, 42, 46]), ([], [52, 57, 60, 62, 65, 66, 71, 72, 21, 23, 24, 25, 29, 37, 41])]

private def cert_H1_D_init : List (List Nat × InitTag) := [([133, 135], .phx 1 4), ([149, 151], .phx 5 4), ([161, 163], .phx 0 5), ([165, 167], .phx 1 5), ([181, 183], .phx 5 5), ([185, 187], .phx 6 5), ([193, 195], .phx 0 6), ([197, 199], .phx 1 6), ([205, 207], .phx 3 6), ([213, 215], .phx 5 6), ([217, 219], .phx 6 6), ([225, 227], .phx 0 7), ([233, 235], .phx 2 7), ([38, 42, 67, 71, 74, 98, 102, 107], .rule 0 1 1), ([39, 71, 73, 107, 111], .rule 1 1 1), ([43, 77, 107, 111, 115], .rule 2 1 1), ([51, 77, 107, 111, 115], .rule 2 1 1), ([55, 81, 87, 111, 115], .rule 3 1 1), ([81, 87, 111, 115, 119], .rule 3 1 1), ([50, 54, 59, 82, 84, 91, 115, 118, 122], .rule 4 1 1), ([50, 54, 58, 82, 87, 91, 115, 118], .rule 4 1 1), ([66, 71, 74, 98, 100, 107, 130, 134, 139], .rule 0 2 1), ([73, 77, 101, 107, 133], .rule 1 2 0), ([70, 74, 78, 102, 104, 111, 134, 139, 143], .rule 1 2 1), ([77, 81, 85, 115, 149], .rule 3 2 0), ([77, 81, 115, 117, 149], .rule 3 2 0), ([78, 82, 86, 111, 112, 118, 143, 147, 150], .rule 3 2 1), ([82, 87, 90, 115, 116, 122, 147, 150, 154], .rule 4 2 1), ([82, 86, 91, 115, 116, 122, 147, 150, 154], .rule 4 2 1), ([82, 86, 90, 115, 119, 122, 147, 150], .rule 4 2 1), ([129, 135, 161, 165, 169], .rule 0 3 0), ([99, 107, 133, 139, 167], .rule 0 3 1), ([103, 107, 133, 139, 167], .rule 0 3 1), ([107, 131, 133, 139, 167], .rule 0 3 1), ([133, 139, 165, 169, 173], .rule 1 3 0), ([111, 115, 118, 143, 144, 150, 174, 178, 182], .rule 3 3 1), ([151, 153, 177, 181, 185], .rule 4 3 0), ([115, 119, 123, 147, 149], .rule 4 3 1), ([115, 119, 147, 149, 155], .rule 4 3 1), ([115, 119, 147, 149, 183], .rule 4 3 1), ([115, 123, 147, 149, 183], .rule 4 3 1), ([115, 147, 149, 155, 183], .rule 4 3 1), ([133, 167, 169, 197, 201], .rule 0 4 0), ([161, 167, 169, 197, 201], .rule 0 4 0), ([167, 169, 193, 197, 201], .rule 0 4 0), ([129, 132, 136, 160, 166, 169, 192, 196, 201], .rule 0 4 0), ([129, 132, 136, 160, 165, 169, 192, 200], .rule 0 4 0), ([128, 132, 136, 160, 165, 169, 197, 200], .rule 0 4 0), ([128, 132, 136, 165, 169, 192, 197, 200], .rule 0 4 0), ([128, 132, 136, 160, 165, 169, 192, 201], .rule 0 4 0), ([133, 136, 140, 164, 170, 173, 196, 201, 204], .rule 1 4 0), ([133, 136, 140, 164, 170, 173, 196, 200, 205], .rule 1 4 0), ([132, 136, 140, 165, 170, 173, 196, 200, 205], .rule 1 4 0), ([132, 136, 140, 164, 169, 173, 201, 204], .rule 1 4 0), ([132, 136, 140, 169, 173, 196, 201, 204], .rule 1 4 0), ([132, 136, 140, 164, 169, 173, 196, 205], .rule 1 4 0), ([132, 136, 140, 164, 169, 173, 200, 205], .rule 1 4 0), ([135, 139, 143, 167, 169], .rule 1 4 1), ([135, 139, 143, 169, 199], .rule 1 4 1), ([135, 139, 143, 169, 203], .rule 1 4 1), ([135, 139, 143, 169, 207], .rule 1 4 1), ([134, 166, 169, 174, 198, 202, 206], .rule 1 4 1), ([136, 140, 144, 169, 173, 177, 200, 204], .rule 2 4 0), ([136, 140, 144, 169, 173, 177, 204, 208], .rule 2 4 0), ([139, 143, 147, 173, 203], .rule 2 4 1), ([139, 143, 147, 173, 207], .rule 2 4 1), ([139, 143, 147, 173, 211], .rule 2 4 1), ([140, 144, 148, 173, 178, 181, 205, 208, 212], .rule 3 4 0), ([140, 144, 148, 173, 177, 180, 205, 208], .rule 3 4 0), ([140, 144, 148, 173, 177, 180, 205, 212], .rule 3 4 0), ([140, 144, 148, 173, 177, 205, 208, 212], .rule 3 4 0), ([140, 144, 148, 173, 177, 180, 204, 209], .rule 3 4 0), ([140, 144, 148, 173, 177, 204, 209, 212], .rule 3 4 0), ([143, 147, 151, 177, 183], .rule 3 4 1), ([143, 147, 151, 177, 215], .rule 3 4 1), ([150, 174, 177, 182, 206, 210, 214], .rule 3 4 1), ([177, 183, 185, 209, 213], .rule 4 4 0), ([177, 183, 209, 213, 217], .rule 4 4 0), ([144, 148, 153, 177, 182, 184, 209, 212, 216], .rule 4 4 0), ([144, 148, 153, 177, 182, 184, 208, 213, 216], .rule 4 4 0), ([144, 148, 152, 177, 181, 184, 209, 212], .rule 4 4 0), ([144, 148, 152, 177, 181, 184, 208, 213], .rule 4 4 0), ([144, 148, 152, 177, 181, 208, 213, 216], .rule 4 4 0), ([153, 181, 187, 213, 217], .rule 5 4 0), ([161, 165, 169, 199, 201], .rule 0 5 0), ([165, 169, 193, 199, 201], .rule 0 5 0), ([160, 165, 169, 193, 198, 200, 224, 228, 232], .rule 0 5 0), ([160, 164, 169, 192, 198, 201, 225, 228, 232], .rule 0 5 0), ([160, 164, 169, 192, 197, 201, 224, 228], .rule 0 5 0), ([162, 166, 170, 194, 197, 202, 230], .rule 0 5 1), ([166, 170, 194, 197, 202, 226, 230], .rule 0 5 1), ([165, 169, 173, 197, 203], .rule 1 5 0), ([165, 169, 173, 203, 205], .rule 1 5 0), ([169, 173, 197, 203, 205], .rule 1 5 0), ([166, 170, 174, 198, 201, 206, 234], .rule 1 5 1), ([166, 170, 174, 198, 201, 206, 238], .rule 1 5 1), ([166, 170, 174, 198, 200, 206, 231, 235, 239], .rule 1 5 1), ([170, 174, 178, 202, 205, 210, 234], .rule 2 5 1), ([170, 174, 178, 202, 205, 210, 238], .rule 2 5 1), ([170, 174, 178, 202, 205, 210, 242], .rule 2 5 1), ([170, 174, 178, 202, 204, 210, 235, 239, 243], .rule 2 5 1), ([173, 177, 181, 205, 211], .rule 3 5 0), ([173, 177, 181, 211, 213], .rule 3 5 0), ([173, 177, 205, 211, 213], .rule 3 5 0), ([174, 178, 182, 206, 209, 214, 242], .rule 3 5 1), ([174, 178, 182, 206, 208, 214, 239, 243, 247], .rule 3 5 1), ([174, 178, 182, 206, 211, 214, 239, 243], .rule 3 5 1), ([177, 181, 185, 209, 215], .rule 4 5 0), ([177, 181, 209, 215, 217], .rule 4 5 0), ([177, 180, 184, 209, 213, 216, 240, 244], .rule 4 5 0), ([178, 182, 186, 210, 213, 218, 246], .rule 4 5 1), ([193, 197, 200, 224, 230, 232, 257, 260, 264], .rule 0 6 0), ([193, 197, 200, 224, 229, 232, 256, 260], .rule 0 6 0), ([197, 201, 205, 229, 235], .rule 1 6 0), ([197, 201, 205, 235, 237], .rule 1 6 0), ([197, 201, 205, 235, 261], .rule 1 6 0), ([197, 201, 205, 235, 265], .rule 1 6 0), ([197, 201, 205, 235, 269], .rule 1 6 0), ([197, 205, 229, 235, 261], .rule 1 6 0), ([197, 205, 229, 235, 265], .rule 1 6 0), ([197, 201, 228, 233, 236, 260, 264, 268], .rule 1 6 0), ([205, 209, 213, 237, 243], .rule 3 6 0), ([205, 209, 213, 243, 245], .rule 3 6 0), ([205, 209, 213, 243, 269], .rule 3 6 0), ([205, 209, 213, 243, 273], .rule 3 6 0), ([205, 209, 213, 243, 277], .rule 3 6 0), ([205, 209, 236, 241, 244, 268, 272, 276], .rule 3 6 0), ([72], .hyp 0 0 0), ([75], .hyp 0 0 1), ([76], .hyp 1 0 0), ([79], .hyp 1 0 1), ([80], .hyp 2 0 0), ([83], .hyp 2 0 1), ([105], .hyp 0 1 0), ([106], .hyp 0 1 1), ([109], .hyp 1 1 0), ([110], .hyp 1 1 1), ([113], .hyp 2 1 0), ([114], .hyp 2 1 1), ([137], .hyp 0 2 0), ([138], .hyp 0 2 1), ([141], .hyp 1 2 0), ([142], .hyp 1 2 1), ([145], .hyp 2 2 0), ([146], .hyp 2 2 1), ([168], .hyp 0 3 0), ([171], .hyp 0 3 1), ([172], .hyp 1 3 0), ([175], .hyp 1 3 1), ([176], .hyp 2 3 0), ([179], .hyp 2 3 1), ([104, 107, 108, 111, 112, 115, 136, 139, 140, 143, 144, 147, 169, 170, 173, 174, 177, 178, 201, 202, 205, 206, 209, 210], .goal)]
private def cert_H1_D_steps : List (List Nat × List Nat) := [([204, 132, 148], [139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 62, 63, 71, 72, 53, 54, 64, 65, 66, 4, 9, 3, 7, 94, 95, 104, 100]), ([165, 132, 205, 134], [3, 8, 139, 141, 145, 146, 147, 148, 92, 61, 7, 52, 84, 85, 45, 49]), ([134, 132, 205], [8, 139, 140, 141, 142, 144, 145, 146, 147, 148, 150, 153, 55, 56, 93, 66, 97, 7, 113, 114, 115, 116, 117, 120, 61, 43, 44, 87, 88]), ([181, 148, 205, 150], [4, 8, 141, 143, 147, 148, 149, 150, 101, 75, 9, 67, 107, 108, 78, 80]), ([150, 148, 205], [8, 140, 141, 142, 143, 144, 146, 147, 148, 149, 150, 155, 68, 69, 103, 64, 99, 121, 122, 123, 124, 125, 126, 9, 75, 76, 77, 109]), ([128, 166, 197, 230, 132, 165, 200], [139, 145, 146, 147, 47, 48, 91, 2, 6, 89]), ([200, 232, 205, 235, 165, 198, 166, 132, 135, 239], [8, 139, 141, 145, 146, 147, 148, 52, 96, 157, 92, 30, 46, 6, 90, 11, 86, 118, 119, 111, 112]), ([152, 182, 213, 246, 148, 181, 208], [143, 147, 149, 150, 81, 82, 102, 5, 10, 110]), ([208, 214, 148, 182, 151, 239, 243, 205], [8, 141, 143, 147, 148, 149, 150, 68, 70, 105, 159, 106, 36, 79, 83, 110, 10]), ([148, 132], [133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 152, 154, 156, 57, 58, 59, 60, 66, 73, 74, 97, 98, 99, 160, 151, 12, 158, 56]), ([183, 116, 150, 149], [129, 130, 131, 132, 134, 136, 137, 138, 142, 144, 39, 40, 41, 26, 27, 24, 16, 17, 19, 20]), ([149], [1, 129, 131, 132, 136, 138, 142, 143, 144, 148, 150, 25, 162, 35, 18, 37, 38, 28, 29]), ([204], [139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 163, 62, 152, 34, 64, 65, 50, 42, 0, 61, 7]), ([], [127, 128, 129, 130, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 163, 164, 15, 64, 65, 66, 98, 99, 156, 161, 73, 74, 160, 0, 22, 34, 151, 51, 7, 61, 31, 32, 33, 23, 21, 13, 14])]

private theorem cert_V0_R_ok : checkRigidityCert 1755 2340 1 0 585 3510 cert_V0_R_init cert_V0_R_steps = true := by decide
private theorem cert_V0_D_ok : checkRigidityCert 1755 2340 0 1 1755 2340 cert_V0_D_init cert_V0_D_steps = true := by decide
private theorem cert_V1_R_ok : checkRigidityCert 585 3510 1 0 2340 1755 cert_V1_R_init cert_V1_R_steps = true := by decide
private theorem cert_V1_D_ok : checkRigidityCert 585 3510 0 1 585 3510 cert_V1_D_init cert_V1_D_steps = true := by decide
private theorem cert_H0_R_ok : checkRigidityCert 63 4032 1 0 63 4032 cert_H0_R_init cert_H0_R_steps = true := by decide
private theorem cert_H0_D_ok : checkRigidityCert 63 4032 0 1 3591 504 cert_H0_D_init cert_H0_D_steps = true := by decide
private theorem cert_H1_R_ok : checkRigidityCert 3591 504 1 0 3591 504 cert_H1_R_init cert_H1_R_steps = true := by decide
private theorem cert_H1_D_ok : checkRigidityCert 3591 504 0 1 4032 63 cert_H1_D_init cert_H1_D_steps = true := by decide

/-- Temporal phase swap of a period-2 agar (`t ↦ t + 1 mod 2`). -/
private def swapPhaseAgar {X Y : Nat} (agar : PeriodicAgar X Y 2) : PeriodicAgar X Y 2 where
  hX := agar.hX
  hY := agar.hY
  hT := agar.hT
  cell := fun x y t => agar.cell x y (incMod agar.hT t)
  valid := fun x y t => agar.valid x y (incMod agar.hT t)

private theorem swapPhaseAgar_isPhoenix {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (hpx : agar.IsPhoenix) : (swapPhaseAgar agar).IsPhoenix :=
  fun x y t => hpx x y (incMod agar.hT t)

private theorem keyW34_swap_tZero {X Y : Nat} (agar : PeriodicAgar X Y 2) (x : Fin X) (y : Fin Y) :
    keyW34 (swapPhaseAgar agar) x y tZero = keyW34 agar x y tOne := by
  have ht : incMod agar.hT tZero = tOne := Fin.ext rfl
  unfold keyW34 row3P2 swapPhaseAgar
  dsimp only
  rw [ht]

private theorem keyW34_swap_tOne {X Y : Nat} (agar : PeriodicAgar X Y 2) (x : Fin X) (y : Fin Y) :
    keyW34 (swapPhaseAgar agar) x y tOne = keyW34 agar x y tZero := by
  have ht : incMod agar.hT tOne = tZero := Fin.ext rfl
  unfold keyW34 row3P2 swapPhaseAgar
  dsimp only
  rw [ht]

/-! ## 3. Global Venetian-Blinds Propagation & Unconditional Non-VB Density Bound -/

/-- A period-2 agar on `X × Y` is a global Venetian-Blinds stripe oscillator if either
    `4 ∣ X` and its phases are vertical period-4 `OO..` / `..OO` stripes, or
    `4 ∣ Y` and its phases are horizontal period-4 `OO..` / `..OO` stripes. -/
def PeriodicAgar.IsGlobalVB {X Y : Nat} (agar : PeriodicAgar X Y 2) : Prop :=
  (X % 4 = 0 ∧ ∃ s < 4, ∀ (x : Fin X) (y : Fin Y),
    agar.cell x y ⟨0, by decide⟩ = stripe s x.val ∧
    agar.cell x y ⟨1, by decide⟩ = !stripe s x.val) ∨
  (Y % 4 = 0 ∧ ∃ s < 4, ∀ (x : Fin X) (y : Fin Y),
    agar.cell x y ⟨0, by decide⟩ = stripe s y.val ∧
    agar.cell x y ⟨1, by decide⟩ = !stripe s y.val)

private def vertMotif (i : Nat) : Nat × Nat :=
  match i % 4 with
  | 0 => (1755, 2340)
  | 1 => (585, 3510)
  | 2 => (2340, 1755)
  | _ => (3510, 585)

private def horizMotif (i : Nat) : Nat × Nat :=
  match i % 4 with
  | 0 => (63, 4032)
  | 1 => (3591, 504)
  | 2 => (4032, 63)
  | _ => (504, 3591)

private theorem vert_step_RD {X Y : Nat} (agar : PeriodicAgar X Y 2) (hpx : agar.IsPhoenix)
    (x : Fin X) (y : Fin Y) (i : Nat)
    (hi : keyW34 agar x y tZero = (vertMotif i).1 ∧ keyW34 agar x y tOne = (vertMotif i).2) :
    (keyW34 agar (incMod agar.hX x) y tZero = (vertMotif (i + 1)).1 ∧
     keyW34 agar (incMod agar.hX x) y tOne = (vertMotif (i + 1)).2) ∧
    (keyW34 agar x (incMod agar.hY y) tZero = (vertMotif i).1 ∧
     keyW34 agar x (incMod agar.hY y) tOne = (vertMotif i).2) := by
  have hx1 : addMod agar.hX x 1 = incMod agar.hX x := by rw [addMod_succ, addMod_zero]
  have hy1 : addMod agar.hY y 1 = incMod agar.hY y := by rw [addMod_succ, addMod_zero]
  have hx0 : addMod agar.hX x 0 = x := addMod_zero agar.hX x
  have hy0 : addMod agar.hY y 0 = y := addMod_zero agar.hY y
  have himod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases himod with hm | hm | hm | hm
  · have hni : (i + 1) % 4 = 1 := by omega
    unfold vertMotif at hi ⊢; rw [hm] at hi ⊢; rw [hni]
    have hR := rigidityCert_sound agar hpx 1755 2340 1 0 585 3510 (by omega) (by omega) (by omega) (by omega) _ _ cert_V0_R_ok x y hi.1 hi.2
    have hD := rigidityCert_sound agar hpx 1755 2340 0 1 1755 2340 (by omega) (by omega) (by omega) (by omega) _ _ cert_V0_D_ok x y hi.1 hi.2
    rw [hx1, hy0] at hR; rw [hx0, hy1] at hD; exact ⟨hR, hD⟩
  · have hni : (i + 1) % 4 = 2 := by omega
    unfold vertMotif at hi ⊢; rw [hm] at hi ⊢; rw [hni]
    have hR := rigidityCert_sound agar hpx 585 3510 1 0 2340 1755 (by omega) (by omega) (by omega) (by omega) _ _ cert_V1_R_ok x y hi.1 hi.2
    have hD := rigidityCert_sound agar hpx 585 3510 0 1 585 3510 (by omega) (by omega) (by omega) (by omega) _ _ cert_V1_D_ok x y hi.1 hi.2
    rw [hx1, hy0] at hR; rw [hx0, hy1] at hD; exact ⟨hR, hD⟩
  · have hni : (i + 1) % 4 = 3 := by omega
    unfold vertMotif at hi ⊢; rw [hm] at hi ⊢; rw [hni]
    let sa := swapPhaseAgar agar
    have hsa := swapPhaseAgar_isPhoenix agar hpx
    have hs0 : keyW34 sa x y tZero = 1755 := by rw [keyW34_swap_tZero]; exact hi.2
    have hs1 : keyW34 sa x y tOne = 2340 := by rw [keyW34_swap_tOne]; exact hi.1
    have hR := rigidityCert_sound sa hsa 1755 2340 1 0 585 3510 (by omega) (by omega) (by omega) (by omega) _ _ cert_V0_R_ok x y hs0 hs1
    have hD := rigidityCert_sound sa hsa 1755 2340 0 1 1755 2340 (by omega) (by omega) (by omega) (by omega) _ _ cert_V0_D_ok x y hs0 hs1
    rw [keyW34_swap_tZero, keyW34_swap_tOne] at hR hD
    change (keyW34 agar (addMod agar.hX x 1) (addMod agar.hY y 0) tOne = 585 ∧
            keyW34 agar (addMod agar.hX x 1) (addMod agar.hY y 0) tZero = 3510) at hR
    change (keyW34 agar (addMod agar.hX x 0) (addMod agar.hY y 1) tOne = 1755 ∧
            keyW34 agar (addMod agar.hX x 0) (addMod agar.hY y 1) tZero = 2340) at hD
    rw [hx1, hy0] at hR; rw [hx0, hy1] at hD
    exact ⟨⟨hR.2, hR.1⟩, ⟨hD.2, hD.1⟩⟩
  · have hni : (i + 1) % 4 = 0 := by omega
    unfold vertMotif at hi ⊢; rw [hm] at hi ⊢; rw [hni]
    let sa := swapPhaseAgar agar
    have hsa := swapPhaseAgar_isPhoenix agar hpx
    have hs0 : keyW34 sa x y tZero = 585 := by rw [keyW34_swap_tZero]; exact hi.2
    have hs1 : keyW34 sa x y tOne = 3510 := by rw [keyW34_swap_tOne]; exact hi.1
    have hR := rigidityCert_sound sa hsa 585 3510 1 0 2340 1755 (by omega) (by omega) (by omega) (by omega) _ _ cert_V1_R_ok x y hs0 hs1
    have hD := rigidityCert_sound sa hsa 585 3510 0 1 585 3510 (by omega) (by omega) (by omega) (by omega) _ _ cert_V1_D_ok x y hs0 hs1
    rw [keyW34_swap_tZero, keyW34_swap_tOne] at hR hD
    change (keyW34 agar (addMod agar.hX x 1) (addMod agar.hY y 0) tOne = 2340 ∧
            keyW34 agar (addMod agar.hX x 1) (addMod agar.hY y 0) tZero = 1755) at hR
    change (keyW34 agar (addMod agar.hX x 0) (addMod agar.hY y 1) tOne = 585 ∧
            keyW34 agar (addMod agar.hX x 0) (addMod agar.hY y 1) tZero = 3510) at hD
    rw [hx1, hy0] at hR; rw [hx0, hy1] at hD
    exact ⟨⟨hR.2, hR.1⟩, ⟨hD.2, hD.1⟩⟩

private theorem horiz_step_RD {X Y : Nat} (agar : PeriodicAgar X Y 2) (hpx : agar.IsPhoenix)
    (x : Fin X) (y : Fin Y) (i : Nat)
    (hi : keyW34 agar x y tZero = (horizMotif i).1 ∧ keyW34 agar x y tOne = (horizMotif i).2) :
    (keyW34 agar (incMod agar.hX x) y tZero = (horizMotif i).1 ∧
     keyW34 agar (incMod agar.hX x) y tOne = (horizMotif i).2) ∧
    (keyW34 agar x (incMod agar.hY y) tZero = (horizMotif (i + 1)).1 ∧
     keyW34 agar x (incMod agar.hY y) tOne = (horizMotif (i + 1)).2) := by
  have hx1 : addMod agar.hX x 1 = incMod agar.hX x := by rw [addMod_succ, addMod_zero]
  have hy1 : addMod agar.hY y 1 = incMod agar.hY y := by rw [addMod_succ, addMod_zero]
  have hx0 : addMod agar.hX x 0 = x := addMod_zero agar.hX x
  have hy0 : addMod agar.hY y 0 = y := addMod_zero agar.hY y
  have himod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases himod with hm | hm | hm | hm
  · have hni : (i + 1) % 4 = 1 := by omega
    unfold horizMotif at hi ⊢; rw [hm] at hi ⊢; rw [hni]
    have hR := rigidityCert_sound agar hpx 63 4032 1 0 63 4032 (by omega) (by omega) (by omega) (by omega) _ _ cert_H0_R_ok x y hi.1 hi.2
    have hD := rigidityCert_sound agar hpx 63 4032 0 1 3591 504 (by omega) (by omega) (by omega) (by omega) _ _ cert_H0_D_ok x y hi.1 hi.2
    rw [hx1, hy0] at hR; rw [hx0, hy1] at hD; exact ⟨hR, hD⟩
  · have hni : (i + 1) % 4 = 2 := by omega
    unfold horizMotif at hi ⊢; rw [hm] at hi ⊢; rw [hni]
    have hR := rigidityCert_sound agar hpx 3591 504 1 0 3591 504 (by omega) (by omega) (by omega) (by omega) _ _ cert_H1_R_ok x y hi.1 hi.2
    have hD := rigidityCert_sound agar hpx 3591 504 0 1 4032 63 (by omega) (by omega) (by omega) (by omega) _ _ cert_H1_D_ok x y hi.1 hi.2
    rw [hx1, hy0] at hR; rw [hx0, hy1] at hD; exact ⟨hR, hD⟩
  · have hni : (i + 1) % 4 = 3 := by omega
    unfold horizMotif at hi ⊢; rw [hm] at hi ⊢; rw [hni]
    let sa := swapPhaseAgar agar
    have hsa := swapPhaseAgar_isPhoenix agar hpx
    have hs0 : keyW34 sa x y tZero = 63 := by rw [keyW34_swap_tZero]; exact hi.2
    have hs1 : keyW34 sa x y tOne = 4032 := by rw [keyW34_swap_tOne]; exact hi.1
    have hR := rigidityCert_sound sa hsa 63 4032 1 0 63 4032 (by omega) (by omega) (by omega) (by omega) _ _ cert_H0_R_ok x y hs0 hs1
    have hD := rigidityCert_sound sa hsa 63 4032 0 1 3591 504 (by omega) (by omega) (by omega) (by omega) _ _ cert_H0_D_ok x y hs0 hs1
    rw [keyW34_swap_tZero, keyW34_swap_tOne] at hR hD
    change (keyW34 agar (addMod agar.hX x 1) (addMod agar.hY y 0) tOne = 63 ∧
            keyW34 agar (addMod agar.hX x 1) (addMod agar.hY y 0) tZero = 4032) at hR
    change (keyW34 agar (addMod agar.hX x 0) (addMod agar.hY y 1) tOne = 3591 ∧
            keyW34 agar (addMod agar.hX x 0) (addMod agar.hY y 1) tZero = 504) at hD
    rw [hx1, hy0] at hR; rw [hx0, hy1] at hD
    exact ⟨⟨hR.2, hR.1⟩, ⟨hD.2, hD.1⟩⟩
  · have hni : (i + 1) % 4 = 0 := by omega
    unfold horizMotif at hi ⊢; rw [hm] at hi ⊢; rw [hni]
    let sa := swapPhaseAgar agar
    have hsa := swapPhaseAgar_isPhoenix agar hpx
    have hs0 : keyW34 sa x y tZero = 3591 := by rw [keyW34_swap_tZero]; exact hi.2
    have hs1 : keyW34 sa x y tOne = 504 := by rw [keyW34_swap_tOne]; exact hi.1
    have hR := rigidityCert_sound sa hsa 3591 504 1 0 3591 504 (by omega) (by omega) (by omega) (by omega) _ _ cert_H1_R_ok x y hs0 hs1
    have hD := rigidityCert_sound sa hsa 3591 504 0 1 4032 63 (by omega) (by omega) (by omega) (by omega) _ _ cert_H1_D_ok x y hs0 hs1
    rw [keyW34_swap_tZero, keyW34_swap_tOne] at hR hD
    change (keyW34 agar (addMod agar.hX x 1) (addMod agar.hY y 0) tOne = 3591 ∧
            keyW34 agar (addMod agar.hX x 1) (addMod agar.hY y 0) tZero = 504) at hR
    change (keyW34 agar (addMod agar.hX x 0) (addMod agar.hY y 1) tOne = 4032 ∧
            keyW34 agar (addMod agar.hX x 0) (addMod agar.hY y 1) tZero = 63) at hD
    rw [hx1, hy0] at hR; rw [hx0, hy1] at hD
    exact ⟨⟨hR.2, hR.1⟩, ⟨hD.2, hD.1⟩⟩

private theorem vert_propagate {X Y : Nat} (agar : PeriodicAgar X Y 2) (hpx : agar.IsPhoenix)
    (x0 : Fin X) (y0 : Fin Y) (i : Nat)
    (hi : keyW34 agar x0 y0 tZero = (vertMotif i).1 ∧ keyW34 agar x0 y0 tOne = (vertMotif i).2) :
    ∀ dx dy : Nat,
      keyW34 agar (addMod agar.hX x0 dx) (addMod agar.hY y0 dy) tZero = (vertMotif (i + dx)).1 ∧
      keyW34 agar (addMod agar.hX x0 dx) (addMod agar.hY y0 dy) tOne = (vertMotif (i + dx)).2 := by
  intro dx
  have hx_ind :
      keyW34 agar (addMod agar.hX x0 dx) y0 tZero = (vertMotif (i + dx)).1 ∧
      keyW34 agar (addMod agar.hX x0 dx) y0 tOne = (vertMotif (i + dx)).2 := by
    induction dx with
    | zero => simpa [addMod_zero] using hi
    | succ d ih =>
      rw [addMod_succ, ← Nat.add_assoc]
      exact (vert_step_RD agar hpx (addMod agar.hX x0 d) y0 (i + d) ih).1
  intro dy
  induction dy with
  | zero => simpa [addMod_zero] using hx_ind
  | succ d ih =>
    rw [addMod_succ]
    exact (vert_step_RD agar hpx (addMod agar.hX x0 dx) (addMod agar.hY y0 d) (i + dx) ih).2

private theorem horiz_propagate {X Y : Nat} (agar : PeriodicAgar X Y 2) (hpx : agar.IsPhoenix)
    (x0 : Fin X) (y0 : Fin Y) (i : Nat)
    (hi : keyW34 agar x0 y0 tZero = (horizMotif i).1 ∧ keyW34 agar x0 y0 tOne = (horizMotif i).2) :
    ∀ dx dy : Nat,
      keyW34 agar (addMod agar.hX x0 dx) (addMod agar.hY y0 dy) tZero = (horizMotif (i + dy)).1 ∧
      keyW34 agar (addMod agar.hX x0 dx) (addMod agar.hY y0 dy) tOne = (horizMotif (i + dy)).2 := by
  intro dx
  have hx_ind :
      keyW34 agar (addMod agar.hX x0 dx) y0 tZero = (horizMotif i).1 ∧
      keyW34 agar (addMod agar.hX x0 dx) y0 tOne = (horizMotif i).2 := by
    induction dx with
    | zero => simpa [addMod_zero] using hi
    | succ d ih =>
      rw [addMod_succ]
      exact (horiz_step_RD agar hpx (addMod agar.hX x0 d) y0 i ih).1
  intro dy
  induction dy with
  | zero => simpa [addMod_zero] using hx_ind
  | succ d ih =>
    rw [addMod_succ, ← Nat.add_assoc]
    exact (horiz_step_RD agar hpx (addMod agar.hX x0 dx) (addMod agar.hY y0 d) (i + d) ih).2

private theorem cell_of_keyW34_bit0 {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (x : Fin X) (y : Fin Y) (t : Fin 2) (m : Nat) (hm : m < 4096)
    (hk : keyW34 agar x y t = m) :
    agar.cell x y t = bit m 0 := by
  have hb := (keyW34_eq_iff_bits agar x y t m hm).mp hk 0 0 (by omega) (by omega)
  simpa [addMod_zero] using hb

private theorem addMod_self_period {n : Nat} (hn : 0 < n) (z : Fin n) :
    addMod hn z n = z := by
  apply Fin.ext
  simp [addMod, Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]

private theorem addMod_reach {n : Nat} (hn : 0 < n) (z target : Fin n) :
    addMod hn z (target.val + n - z.val) = target := by
  apply Fin.ext
  simp only [addMod]
  have hz : z.val < n := z.isLt
  have ht : target.val < n := target.isLt
  have hsum : z.val + (target.val + n - z.val) = target.val + n := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

/-- Any period-2 phoenix containing a single `3 × 4 × 2` Venetian-Blinds window anywhere in
    space-time is globally a Venetian-Blinds stripe oscillator (`IsGlobalVB`). -/
theorem PeriodicAgar.isGlobalVB_of_hasVB34ST {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (hpx : agar.IsPhoenix) (x0 : Fin X) (y0 : Fin Y) (t0 : Fin 2)
    (hvb : isVB34ST (keyW34 agar x0 y0 t0) (keyW34 agar x0 y0 (incMod agar.hT t0)) = true) :
    agar.IsGlobalVB := by
  have hvb01 : isVB34ST (keyW34 agar x0 y0 tZero) (keyW34 agar x0 y0 tOne) = true := by
    have htc : t0 = tZero ∨ t0 = tOne := by
      rcases t0 with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases htc with rfl | rfl
    · have ht : incMod agar.hT tZero = tOne := Fin.ext rfl
      rwa [ht] at hvb
    · have ht : incMod agar.hT tOne = tZero := Fin.ext rfl
      rw [ht] at hvb
      unfold isVB34ST at hvb ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hvb ⊢
      rcases hvb with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> simp [h]
  unfold isVB34ST at hvb01
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hvb01
  have hsplit :
      (∃ i < 4, keyW34 agar x0 y0 tZero = (vertMotif i).1 ∧ keyW34 agar x0 y0 tOne = (vertMotif i).2) ∨
      (∃ i < 4, keyW34 agar x0 y0 tZero = (horizMotif i).1 ∧ keyW34 agar x0 y0 tOne = (horizMotif i).2) := by
    rcases hvb01 with (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact Or.inl ⟨0, by omega, h⟩
    · exact Or.inl ⟨1, by omega, h⟩
    · exact Or.inl ⟨2, by omega, h⟩
    · exact Or.inl ⟨3, by omega, h⟩
    · exact Or.inr ⟨0, by omega, h⟩
    · exact Or.inr ⟨1, by omega, h⟩
    · exact Or.inr ⟨2, by omega, h⟩
    · exact Or.inr ⟨3, by omega, h⟩
  rcases hsplit with ⟨i, hi4, hvi⟩ | ⟨i, hi4, hhi⟩
  · left
    have hprop := vert_propagate agar hpx x0 y0 i hvi
    have hwrap := (hprop X 0).1
    rw [addMod_self_period agar.hX x0, addMod_zero agar.hY y0, hvi.1] at hwrap
    have hX4 : X % 4 = 0 := by
      by_cases hdiag : i % 4 = (i + X) % 4
      · omega
      · exfalso
        have him : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
        have hXm : (i + X) % 4 = 0 ∨ (i + X) % 4 = 1 ∨ (i + X) % 4 = 2 ∨ (i + X) % 4 = 3 := by omega
        unfold vertMotif at hwrap
        rcases him with h1 | h1 | h1 | h1 <;>
          rcases hXm with h2 | h2 | h2 | h2 <;>
          (rw [h1, h2] at hdiag hwrap; first | exact hdiag rfl | cases hwrap)
    refine ⟨hX4, (x0.val + 4 - i) % 4, by omega, ?_⟩
    intro x y
    let dx := x.val + X - x0.val
    let dy := y.val + Y - y0.val
    have hxy := hprop dx dy
    rw [addMod_reach agar.hX x0 x, addMod_reach agar.hY y0 y] at hxy
    have hm_lt0 : (vertMotif (i + dx)).1 < 4096 := by
      unfold vertMotif
      have : (i + dx) % 4 = 0 ∨ (i + dx) % 4 = 1 ∨ (i + dx) % 4 = 2 ∨ (i + dx) % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    have hm_lt1 : (vertMotif (i + dx)).2 < 4096 := by
      unfold vertMotif
      have : (i + dx) % 4 = 0 ∨ (i + dx) % 4 = 1 ∨ (i + dx) % 4 = 2 ∨ (i + dx) % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    have hc0 := cell_of_keyW34_bit0 agar x y tZero _ hm_lt0 hxy.1
    have hc1 := cell_of_keyW34_bit0 agar x y tOne _ hm_lt1 hxy.2
    have hstripe_eq : (x.val + 4 - ((x0.val + 4 - i) % 4) % 4) % 4 = (i + dx) % 4 := by
      have hx0_lt : x0.val < X := x0.isLt
      dsimp only [dx]; omega
    change agar.cell x y tZero = stripe ((x0.val + 4 - i) % 4) x.val ∧
           agar.cell x y tOne = !stripe ((x0.val + 4 - i) % 4) x.val
    rw [hc0, hc1]
    unfold stripe
    rw [hstripe_eq]
    unfold vertMotif
    have hm4 : (i + dx) % 4 = 0 ∨ (i + dx) % 4 = 1 ∨ (i + dx) % 4 = 2 ∨ (i + dx) % 4 = 3 := by omega
    rcases hm4 with hm | hm | hm | hm <;> simp [hm, bit]
  · right
    have hprop := horiz_propagate agar hpx x0 y0 i hhi
    have hwrap := (hprop 0 Y).1
    rw [addMod_zero agar.hX x0, addMod_self_period agar.hY y0, hhi.1] at hwrap
    have hY4 : Y % 4 = 0 := by
      by_cases hdiag : i % 4 = (i + Y) % 4
      · omega
      · exfalso
        have him : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
        have hYm : (i + Y) % 4 = 0 ∨ (i + Y) % 4 = 1 ∨ (i + Y) % 4 = 2 ∨ (i + Y) % 4 = 3 := by omega
        unfold horizMotif at hwrap
        rcases him with h1 | h1 | h1 | h1 <;>
          rcases hYm with h2 | h2 | h2 | h2 <;>
          (rw [h1, h2] at hdiag hwrap; first | exact hdiag rfl | cases hwrap)
    refine ⟨hY4, (y0.val + 4 - i) % 4, by omega, ?_⟩
    intro x y
    let dx := x.val + X - x0.val
    let dy := y.val + Y - y0.val
    have hxy := hprop dx dy
    rw [addMod_reach agar.hX x0 x, addMod_reach agar.hY y0 y] at hxy
    have hm_lt0 : (horizMotif (i + dy)).1 < 4096 := by
      unfold horizMotif
      have : (i + dy) % 4 = 0 ∨ (i + dy) % 4 = 1 ∨ (i + dy) % 4 = 2 ∨ (i + dy) % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    have hm_lt1 : (horizMotif (i + dy)).2 < 4096 := by
      unfold horizMotif
      have : (i + dy) % 4 = 0 ∨ (i + dy) % 4 = 1 ∨ (i + dy) % 4 = 2 ∨ (i + dy) % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    have hc0 := cell_of_keyW34_bit0 agar x y tZero _ hm_lt0 hxy.1
    have hc1 := cell_of_keyW34_bit0 agar x y tOne _ hm_lt1 hxy.2
    have hstripe_eq : (y.val + 4 - ((y0.val + 4 - i) % 4) % 4) % 4 = (i + dy) % 4 := by
      have hy0_lt : y0.val < Y := y0.isLt
      dsimp only [dy]; omega
    change agar.cell x y tZero = stripe ((y0.val + 4 - i) % 4) y.val ∧
           agar.cell x y tOne = !stripe ((y0.val + 4 - i) % 4) y.val
    rw [hc0, hc1]
    unfold stripe
    rw [hstripe_eq]
    unfold horizMotif
    have hm4 : (i + dy) % 4 = 0 ∨ (i + dy) % 4 = 1 ∨ (i + dy) % 4 = 2 ∨ (i + dy) % 4 = 3 := by omega
    rcases hm4 with hm | hm | hm | hm <;> simp [hm, bit]

/-- Contrapositive local-to-global rigidity: every non-Venetian-Blinds period-2 phoenix agar
    automatically avoids all 8 local `3 × 4 × 2` Venetian-Blinds space-time motifs. -/
theorem PeriodicAgar.noVB34ST_of_not_isGlobalVB {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (hpx : agar.IsPhoenix) (hnvb : ¬ agar.IsGlobalVB) :
    agar.NoVB34ST := by
  intro x y t
  cases hv : isVB34ST (keyW34 agar x y t) (keyW34 agar x y (incMod agar.hT t))
  · rfl
  · exfalso; exact hnvb (agar.isGlobalVB_of_hasVB34ST hpx x y t hv)

/-- **Unconditional Non-Venetian-Blinds Period-2 Phoenix Space-Time Density Bound:**
    Every doubly-periodic period-2 B3/S23 phoenix agar (`X, Y ≥ 1`) that is not globally
    Venetian Blinds satisfies `10000000 * agar.liveCount ≤ 2857143 * (X * Y * 2)`. -/
theorem p2_phoenix_density_bound_of_not_vb {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (hpx : agar.IsPhoenix) (hnvb : ¬ agar.IsGlobalVB) :
    10000000 * agar.liveCount ≤ 2857143 * ((X : Int) * (Y : Int) * (2 : Nat)) :=
  p2_phoenix_density_bound_3x4x2_novb agar hpx (agar.noVB34ST_of_not_isGlobalVB hpx hnvb)

/-- **Unconditional Non-Venetian-Blinds Period-2 Phoenix Single-Phase Density Bound:**
    In every doubly-periodic period-2 B3/S23 phoenix agar (`X, Y ≥ 1`) that is not globally
    Venetian Blinds, *each* individual generation `t : Fin 2` has density at most
    `2857143 / 10000000` (within `1.43 × 10⁻⁸` of `2/7`). -/
theorem p2_phoenix_phase_density_bound_of_not_vb {X Y : Nat} (agar : PeriodicAgar X Y 2)
    (hpx : agar.IsPhoenix) (hnvb : ¬ agar.IsGlobalVB) (t : Fin 2) :
    10000000 * agar.phasePop t ≤ 2857143 * ((X : Int) * (Y : Int)) := by
  have hst := p2_phoenix_density_bound_of_not_vb agar hpx hnvb
  have hlc := agar.p2_phoenix_liveCount_eq hpx t
  omega

/-- Neither `7 × 14` counterexample agar (`agar1`, `agar2`) is globally Venetian Blinds. -/
theorem agar1_model_not_globalVB :
    ¬ (mkAgar agar1A agar1B agar1_model_valid).IsGlobalVB := by
  rintro (⟨h7, _⟩ | ⟨h14, _⟩) <;> omega

theorem agar2_model_not_globalVB :
    ¬ (mkAgar agar2A agar2B agar2_model_valid).IsGlobalVB := by
  rintro (⟨h7, _⟩ | ⟨h14, _⟩) <;> omega

end PhoenixDensity
