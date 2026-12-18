import PhoenixDensity.Bound3x3x2

/-!
# Counterexamples to the 1/4 non-venetian-blinds phoenix density conjecture

Two inequivalent 7×14 (columns × rows) period-2 phoenix agars of density 28/98 = 2/7 > 1/4,
neither of whose phases is a venetian-blinds pattern.
Rows are stored as 7-bit masks, bit x = column x.
-/

set_option maxRecDepth 100000

namespace PhoenixDensity

@[inline] def bitOf (m x : Nat) : Bool := ((m >>> x) &&& 1) == 1

/-- Agar 1, phase A (row masks, top to bottom). -/
def agar1A : List Nat := [0, 108, 0, 77, 0, 89, 0, 27, 0, 51, 0, 54, 0, 102]
/-- Agar 1, phase B. -/
def agar1B : List Nat := [27, 0, 51, 0, 54, 0, 102, 0, 108, 0, 77, 0, 89, 0]
/-- Agar 2, phase A. -/
def agar2A : List Nat := [0, 90, 0, 43, 0, 53, 0, 86, 0, 106, 0, 45, 0, 85]
/-- Agar 2, phase B. -/
def agar2B : List Nat := [86, 0, 106, 0, 45, 0, 85, 0, 90, 0, 43, 0, 53, 0]

def rowAt (g : List Nat) (y : Nat) : Nat := g.getD (y % 14) 0
def cellAt (g : List Nat) (x y : Nat) : Bool := bitOf (rowAt g y) (x % 7)

/-- B3/S23 successor cell on the 7×14 torus. -/
def nextCell (g : List Nat) (x y : Nat) : Bool :=
  let n : Nat :=
    b2n (cellAt g (x + 6) (y + 13)) + b2n (cellAt g x (y + 13)) + b2n (cellAt g (x + 1) (y + 13)) +
    b2n (cellAt g (x + 6) y)                                   + b2n (cellAt g (x + 1) y) +
    b2n (cellAt g (x + 6) (y + 1))  + b2n (cellAt g x (y + 1))  + b2n (cellAt g (x + 1) (y + 1))
  (n == 3) || (cellAt g x y && (n == 2))

/-- Population of a phase. -/
def popOf (g : List Nat) : Nat :=
  ((List.range 14).map (fun y => ((List.range 7).map (fun x => b2n (cellAt g x y))).sum)).sum

/-- Boolean check: every cell of h equals the B3/S23 update of g. -/
def isSucc (g h : List Nat) : Bool :=
  allLt 14 (fun y => allLt 7 (fun x => cellAt h x y == nextCell g x y))

/-- Boolean phoenix check: no cell is live in both phases. -/
def disjoint (g h : List Nat) : Bool :=
  allLt 14 (fun y => allLt 7 (fun x => !(cellAt g x y && cellAt h x y)))

/-- A 7×14 torus pattern with phases A, B as a doubly-periodic B3/S23 agar on periods 7, 14, 2. -/
def mkAgar (A B : List Nat)
    (hv : ∀ (x : Fin 7) (y : Fin 14) (t : Fin 2),
      (if (incMod (by decide : 0 < 2) t).val == 0 then cellAt A x.val y.val else cellAt B x.val y.val) =
      b3s23 (if t.val == 0 then cellAt A x.val y.val else cellAt B x.val y.val)
        (if t.val == 0 then cellAt A (decMod (by decide) x).val (decMod (by decide) y).val else cellAt B (decMod (by decide) x).val (decMod (by decide) y).val)
        (if t.val == 0 then cellAt A x.val (decMod (by decide) y).val else cellAt B x.val (decMod (by decide) y).val)
        (if t.val == 0 then cellAt A (incMod (by decide) x).val (decMod (by decide) y).val else cellAt B (incMod (by decide) x).val (decMod (by decide) y).val)
        (if t.val == 0 then cellAt A (decMod (by decide) x).val y.val else cellAt B (decMod (by decide) x).val y.val)
        (if t.val == 0 then cellAt A (incMod (by decide) x).val y.val else cellAt B (incMod (by decide) x).val y.val)
        (if t.val == 0 then cellAt A (decMod (by decide) x).val (incMod (by decide) y).val else cellAt B (decMod (by decide) x).val (incMod (by decide) y).val)
        (if t.val == 0 then cellAt A x.val (incMod (by decide) y).val else cellAt B x.val (incMod (by decide) y).val)
        (if t.val == 0 then cellAt A (incMod (by decide) x).val (incMod (by decide) y).val else cellAt B (incMod (by decide) x).val (incMod (by decide) y).val)) :
    PeriodicAgar 7 14 2 where
  hX := by decide
  hY := by decide
  hT := by decide
  cell := fun x y t => if t.val == 0 then cellAt A x.val y.val else cellAt B x.val y.val
  valid := hv

theorem agar1_model_valid : ∀ (x : Fin 7) (y : Fin 14) (t : Fin 2),
      (if (incMod (by decide : 0 < 2) t).val == 0 then cellAt agar1A x.val y.val else cellAt agar1B x.val y.val) =
      b3s23 (if t.val == 0 then cellAt agar1A x.val y.val else cellAt agar1B x.val y.val)
        (if t.val == 0 then cellAt agar1A (decMod (by decide) x).val (decMod (by decide) y).val else cellAt agar1B (decMod (by decide) x).val (decMod (by decide) y).val)
        (if t.val == 0 then cellAt agar1A x.val (decMod (by decide) y).val else cellAt agar1B x.val (decMod (by decide) y).val)
        (if t.val == 0 then cellAt agar1A (incMod (by decide) x).val (decMod (by decide) y).val else cellAt agar1B (incMod (by decide) x).val (decMod (by decide) y).val)
        (if t.val == 0 then cellAt agar1A (decMod (by decide) x).val y.val else cellAt agar1B (decMod (by decide) x).val y.val)
        (if t.val == 0 then cellAt agar1A (incMod (by decide) x).val y.val else cellAt agar1B (incMod (by decide) x).val y.val)
        (if t.val == 0 then cellAt agar1A (decMod (by decide) x).val (incMod (by decide) y).val else cellAt agar1B (decMod (by decide) x).val (incMod (by decide) y).val)
        (if t.val == 0 then cellAt agar1A x.val (incMod (by decide) y).val else cellAt agar1B x.val (incMod (by decide) y).val)
        (if t.val == 0 then cellAt agar1A (incMod (by decide) x).val (incMod (by decide) y).val else cellAt agar1B (incMod (by decide) x).val (incMod (by decide) y).val) := by
  native_decide

theorem agar2_model_valid : ∀ (x : Fin 7) (y : Fin 14) (t : Fin 2),
      (if (incMod (by decide : 0 < 2) t).val == 0 then cellAt agar2A x.val y.val else cellAt agar2B x.val y.val) =
      b3s23 (if t.val == 0 then cellAt agar2A x.val y.val else cellAt agar2B x.val y.val)
        (if t.val == 0 then cellAt agar2A (decMod (by decide) x).val (decMod (by decide) y).val else cellAt agar2B (decMod (by decide) x).val (decMod (by decide) y).val)
        (if t.val == 0 then cellAt agar2A x.val (decMod (by decide) y).val else cellAt agar2B x.val (decMod (by decide) y).val)
        (if t.val == 0 then cellAt agar2A (incMod (by decide) x).val (decMod (by decide) y).val else cellAt agar2B (incMod (by decide) x).val (decMod (by decide) y).val)
        (if t.val == 0 then cellAt agar2A (decMod (by decide) x).val y.val else cellAt agar2B (decMod (by decide) x).val y.val)
        (if t.val == 0 then cellAt agar2A (incMod (by decide) x).val y.val else cellAt agar2B (incMod (by decide) x).val y.val)
        (if t.val == 0 then cellAt agar2A (decMod (by decide) x).val (incMod (by decide) y).val else cellAt agar2B (decMod (by decide) x).val (incMod (by decide) y).val)
        (if t.val == 0 then cellAt agar2A x.val (incMod (by decide) y).val else cellAt agar2B x.val (incMod (by decide) y).val)
        (if t.val == 0 then cellAt agar2A (incMod (by decide) x).val (incMod (by decide) y).val else cellAt agar2B (incMod (by decide) x).val (incMod (by decide) y).val) := by
  native_decide

def phasesEq (g h : List Nat) : Bool :=
  allLt 14 (fun y => allLt 7 (fun x => cellAt g x y == cellAt h x y))

/-! ## Venetian blinds -/

/-- The period-4 stripe pattern OO..OO.. shifted by s, at position k. -/
def stripe (s k : Nat) : Bool := (k + 4 - s % 4) % 4 < 2

/-- Venetian blinds in horizontal orientation: all rows identical and equal to a period-4
    OO.. stripe (requires width divisible by 4). -/
def vbHorizontal (g : List Nat) : Bool :=
  (7 % 4 == 0) && allLt 14 (fun y => rowAt g y == rowAt g 0) &&
    ((List.range 4).any (fun s => allLt 7 (fun x => cellAt g x 0 == stripe s x)))

/-- Venetian blinds in vertical orientation: all columns identical and equal to a period-4
    OO.. stripe (requires height divisible by 4). -/
def vbVertical (g : List Nat) : Bool :=
  (14 % 4 == 0) && allLt 7 (fun x => allLt 14 (fun y => cellAt g x y == cellAt g 0 y)) &&
    ((List.range 4).any (fun s => allLt 14 (fun y => cellAt g 0 y == stripe s y)))

/-- A phase is venetian blinds if it is a horizontal or vertical blinds pattern. -/
def isVB (g : List Nat) : Bool := vbHorizontal g || vbVertical g

/-! ## Checks (evaluated by native_decide) -/

theorem agar1_succ : isSucc agar1A agar1B = true ∧ isSucc agar1B agar1A = true := by native_decide
theorem agar2_succ : isSucc agar2A agar2B = true ∧ isSucc agar2B agar2A = true := by native_decide
theorem agar1_phoenix : disjoint agar1A agar1B = true := by native_decide
theorem agar2_phoenix : disjoint agar2A agar2B = true := by native_decide
theorem agar1_period2 : phasesEq agar1A agar1B = false := by native_decide
theorem agar2_period2 : phasesEq agar2A agar2B = false := by native_decide
theorem agar1_pop : popOf agar1A = 28 ∧ popOf agar1B = 28 := by native_decide
theorem agar2_pop : popOf agar2A = 28 ∧ popOf agar2B = 28 := by native_decide
theorem agar1_not_vb : isVB agar1A = false ∧ isVB agar1B = false := by native_decide
theorem agar2_not_vb : isVB agar2A = false ∧ isVB agar2B = false := by native_decide

/-- The two agars are inequivalent: neither phase of agar 2 equals either phase of agar 1. -/
theorem agars_distinct :
    phasesEq agar1A agar2A = false ∧ phasesEq agar1A agar2B = false ∧
    phasesEq agar1B agar2A = false ∧ phasesEq agar1B agar2B = false := by native_decide

/-- Density comparison: 28/98 = 2/7 > 1/4. -/
theorem density_gt_quarter : 4 * 28 > 1 * 98 := by decide


/-- Live-cell count of one generation t of a periodic agar. -/
def PeriodicAgar.phasePop {X Y T : Nat} (agar : PeriodicAgar X Y T) (t : Fin T) : Int :=
  sumFin X (fun x => sumFin Y (fun y => if agar.cell x y t then 1 else 0))

instance {X Y T : Nat} (agar : PeriodicAgar X Y T) : Decidable agar.IsPhoenix := by
  unfold PeriodicAgar.IsPhoenix
  infer_instance

theorem agar1_model_phoenix : (mkAgar agar1A agar1B agar1_model_valid).IsPhoenix := by native_decide
theorem agar2_model_phoenix : (mkAgar agar2A agar2B agar2_model_valid).IsPhoenix := by native_decide
theorem agar1_model_pop :
    (mkAgar agar1A agar1B agar1_model_valid).phasePop ⟨0, by decide⟩ = 28 ∧
    (mkAgar agar1A agar1B agar1_model_valid).phasePop ⟨1, by decide⟩ = 28 := by native_decide
theorem agar2_model_pop :
    (mkAgar agar2A agar2B agar2_model_valid).phasePop ⟨0, by decide⟩ = 28 ∧
    (mkAgar agar2A agar2B agar2_model_valid).phasePop ⟨1, by decide⟩ = 28 := by native_decide


end PhoenixDensity
