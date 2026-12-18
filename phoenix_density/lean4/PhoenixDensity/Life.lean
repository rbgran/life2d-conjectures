import PhoenixDensity.Torus

/-!
# Conway's Game of Life (B3/S23) on a Finite Space-Time Torus

Defines the B3/S23 local transition rule and doubly-periodic oscillating agars of
arbitrary spatial periods `X, Y ≥ 1` and arbitrary temporal period `T ≥ 1`.
-/

namespace PhoenixDensity

/-- Conway's Game of Life (B3/S23) transition rule for a cell and its 8 Moore neighbors. -/
def b3s23 (c : Bool) (n0 n1 n2 n3 n4 n5 n6 n7 : Bool) : Bool :=
  let cnt : Nat :=
    (if n0 then 1 else 0) + (if n1 then 1 else 0) + (if n2 then 1 else 0) +
    (if n3 then 1 else 0) + (if n4 then 1 else 0) + (if n5 then 1 else 0) +
    (if n6 then 1 else 0) + (if n7 then 1 else 0)
  (cnt == 3) || (c && (cnt == 2))

/-- A doubly-periodic oscillating agar in B3/S23 of spatial periods `X, Y ≥ 1` and
    temporal period `T ≥ 1`. Every cell at time `t + 1 (mod T)` equals the B3/S23
    update of its 3×3 Moore neighborhood at time `t`. -/
structure PeriodicAgar (X Y T : Nat) where
  hX : 0 < X
  hY : 0 < Y
  hT : 0 < T
  cell : Fin X → Fin Y → Fin T → Bool
  valid : ∀ (x : Fin X) (y : Fin Y) (t : Fin T),
    cell x y (incMod hT t) =
      b3s23 (cell x y t)
        (cell (decMod hX x) (decMod hY y) t)
        (cell x             (decMod hY y) t)
        (cell (incMod hX x) (decMod hY y) t)
        (cell (decMod hX x) y             t)
        (cell (incMod hX x) y             t)
        (cell (decMod hX x) (incMod hY y) t)
        (cell x             (incMod hY y) t)
        (cell (incMod hX x) (incMod hY y) t)

/-- Total number of live cell-moments across one full space-time period `X × Y × T`. -/
def PeriodicAgar.liveCount {X Y T : Nat} (agar : PeriodicAgar X Y T) : Int :=
  sumTorus X Y T (fun x y t => if agar.cell x y t then 1 else 0)

/-- Equivalent form of `valid` using only forward offsets `addMod`, avoiding `decMod`.
    At center `(x + 1, y + 1)`, the 3×3 neighborhood is `(x + 0..2, y + 0..2)`. -/
theorem PeriodicAgar.valid_forward {X Y T : Nat} (agar : PeriodicAgar X Y T)
    (x : Fin X) (y : Fin Y) (t : Fin T) :
    agar.cell (addMod agar.hX x 1) (addMod agar.hY y 1) (incMod agar.hT t) =
      b3s23 (agar.cell (addMod agar.hX x 1) (addMod agar.hY y 1) t)
        (agar.cell (addMod agar.hX x 0) (addMod agar.hY y 0) t)
        (agar.cell (addMod agar.hX x 1) (addMod agar.hY y 0) t)
        (agar.cell (addMod agar.hX x 2) (addMod agar.hY y 0) t)
        (agar.cell (addMod agar.hX x 0) (addMod agar.hY y 1) t)
        (agar.cell (addMod agar.hX x 2) (addMod agar.hY y 1) t)
        (agar.cell (addMod agar.hX x 0) (addMod agar.hY y 2) t)
        (agar.cell (addMod agar.hX x 1) (addMod agar.hY y 2) t)
        (agar.cell (addMod agar.hX x 2) (addMod agar.hY y 2) t) := by
  have h := agar.valid (addMod agar.hX x 1) (addMod agar.hY y 1) t
  have hx0 : decMod agar.hX (addMod agar.hX x 1) = addMod agar.hX x 0 := by
    rw [addMod_succ, addMod_zero, decMod_incMod]
  have hy0 : decMod agar.hY (addMod agar.hY y 1) = addMod agar.hY y 0 := by
    rw [addMod_succ, addMod_zero, decMod_incMod]
  have hx2 : incMod agar.hX (addMod agar.hX x 1) = addMod agar.hX x 2 := by
    rw [← addMod_succ]
  have hy2 : incMod agar.hY (addMod agar.hY y 1) = addMod agar.hY y 2 := by
    rw [← addMod_succ]
  rw [hx0, hy0, hx2, hy2] at h
  exact h

end PhoenixDensity
