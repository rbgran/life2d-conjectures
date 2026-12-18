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

/-! ## Full Euclidean D4 + ℤ²-Translation + Phase-Swap Inequivalence -/

/-- Infinite-plane ℤ² configuration tiled by a 7×14 torus phase `g`. -/
def planeCell (g : List Nat) (x y : Int) : Bool :=
  cellAt g (x % 7).toNat (y % 14).toNat

/-- Action of all 8 symmetries of the square lattice ℤ² (dihedral group D4). -/
def actD4 (sym : Fin 8) (x y : Int) : Int × Int :=
  match sym.val with
  | 0 => (x, y)
  | 1 => (-y, x)
  | 2 => (-x, -y)
  | 3 => (y, -x)
  | 4 => (-x, y)
  | 5 => (x, -y)
  | 6 => (y, x)
  | _ => (-y, -x)

private def anyLt : (n : Nat) → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyLt n p || p n

private theorem anyLt_spec (n : Nat) (p : Nat → Bool) (h : anyLt n p = true) :
    ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [anyLt] at h
  | succ n ih =>
    simp only [anyLt, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rcases ih h1 with ⟨i, hi, hp⟩
      exact ⟨i, by omega, hp⟩
    · exact ⟨n, by omega, h2⟩

private theorem planeCell_shift_mod14 (g : List Nat) (u v dx dy : Int) :
    planeCell g (u + dx) (v + dy) = planeCell g (u + (dx % 14)) (v + (dy % 14)) := by
  unfold planeCell cellAt rowAt
  have hx : ((u + dx) % 7).toNat % 7 = ((u + (dx % 14)) % 7).toNat % 7 := by omega
  have hy : ((v + dy) % 14).toNat % 14 = ((v + (dy % 14)) % 14).toNat % 14 := by omega
  rw [hx, hy]

def phasesInequivMod14 (p1 p2 : List Nat) : Bool :=
  allLt 8 (fun s =>
    allLt 14 (fun rx =>
      allLt 14 (fun ry =>
        anyLt 14 (fun x =>
          anyLt 14 (fun y =>
            let sym : Fin 8 := ⟨s % 8, Nat.mod_lt _ (by decide)⟩
            let pt := actD4 sym (x : Int) (y : Int)
            planeCell p1 (x : Int) (y : Int) != planeCell p2 (pt.1 + (rx : Int)) (pt.2 + (ry : Int)))))))

private theorem phasesInequivMod14_sound {p1 p2 : List Nat}
    (hok : phasesInequivMod14 p1 p2 = true) (sym : Fin 8) (dx dy : Int) :
    ∃ x y : Int, planeCell p1 x y ≠ planeCell p2 ((actD4 sym x y).1 + dx) ((actD4 sym x y).2 + dy) := by
  let rx : Nat := (dx % 14).toNat
  let ry : Nat := (dy % 14).toNat
  have hrx : rx < 14 := by omega
  have hry : ry < 14 := by omega
  have h1 := allLt_spec 8 _ hok sym.val sym.isLt
  have h2 := allLt_spec 14 _ h1 rx hrx
  have h3 := allLt_spec 14 _ h2 ry hry
  rcases anyLt_spec 14 _ h3 with ⟨x, _, hx⟩
  rcases anyLt_spec 14 _ hx with ⟨y, _, hy⟩
  dsimp only at hy
  have hsym : (⟨sym.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = sym := by
    apply Fin.ext; exact Nat.mod_eq_of_lt sym.isLt
  rw [hsym] at hy
  have hne : planeCell p1 (x : Int) (y : Int) ≠
      planeCell p2 ((actD4 sym (x : Int) (y : Int)).1 + (rx : Int))
                   ((actD4 sym (x : Int) (y : Int)).2 + (ry : Int)) := by
    simpa [bne_iff_ne] using hy
  refine ⟨(x : Int), (y : Int), ?_⟩
  rw [planeCell_shift_mod14 p2 (actD4 sym (x : Int) (y : Int)).1 (actD4 sym (x : Int) (y : Int)).2 dx dy]
  have hrx_eq : (rx : Int) = dx % 14 := by dsimp only [rx]; omega
  have hry_eq : (ry : Int) = dy % 14 := by dsimp only [ry]; omega
  rwa [← hrx_eq, ← hry_eq]

theorem agar12_inequiv_certs :
    phasesInequivMod14 agar1A agar2A = true ∧
    phasesInequivMod14 agar1A agar2B = true ∧
    phasesInequivMod14 agar1B agar2A = true ∧
    phasesInequivMod14 agar1B agar2B = true := by native_decide

/-- `agar1` and `agar2` are genuinely inequivalent doubly-periodic patterns on ℤ²:
    under EVERY dihedral symmetry `sym ∈ D4`, EVERY translation `(dx, dy) ∈ ℤ²`,
    and ALL four phase pairings `{A, B} × {A, B}`, the two tilings differ at some cell. -/
theorem agars_inequivalent_d4_shift (sym : Fin 8) (dx dy : Int) :
    (∃ x y : Int, planeCell agar1A x y ≠ planeCell agar2A ((actD4 sym x y).1 + dx) ((actD4 sym x y).2 + dy)) ∧
    (∃ x y : Int, planeCell agar1A x y ≠ planeCell agar2B ((actD4 sym x y).1 + dx) ((actD4 sym x y).2 + dy)) ∧
    (∃ x y : Int, planeCell agar1B x y ≠ planeCell agar2A ((actD4 sym x y).1 + dx) ((actD4 sym x y).2 + dy)) ∧
    (∃ x y : Int, planeCell agar1B x y ≠ planeCell agar2B ((actD4 sym x y).1 + dx) ((actD4 sym x y).2 + dy)) := by
  rcases agar12_inequiv_certs with ⟨cAA, cAB, cBA, cBB⟩
  exact ⟨phasesInequivMod14_sound cAA sym dx dy,
         phasesInequivMod14_sound cAB sym dx dy,
         phasesInequivMod14_sound cBA sym dx dy,
         phasesInequivMod14_sound cBB sym dx dy⟩

end PhoenixDensity
