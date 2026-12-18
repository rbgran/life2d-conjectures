/-!
# Conway's Game of Life (B3/S23) on the infinite plane, doubly periodic tilings,
# Gardens of Eden and orphans.
-/

namespace GoeConj

/-- A configuration of the infinite square grid. -/
abbrev Cfg := Int → Int → Bool

/-- B3/S23 update of a cell with `c` itself and neighbour count `n`. -/
def rule (c : Bool) (n : Nat) : Bool := (n == 3) || (c && (n == 2))

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Number of live Moore neighbours of `(x, y)` in `X`. -/
def nbrCount (X : Cfg) (x y : Int) : Nat :=
  b2n (X (x - 1) (y - 1)) + b2n (X x (y - 1)) + b2n (X (x + 1) (y - 1)) +
  b2n (X (x - 1) y) + b2n (X (x + 1) y) +
  b2n (X (x - 1) (y + 1)) + b2n (X x (y + 1)) + b2n (X (x + 1) (y + 1))

/-- One generation of B3/S23. -/
def step (X : Cfg) : Cfg := fun x y => rule (X x y) (nbrCount X x y)

/-- A finite pattern (finite set of live cells, everything else dead) is a *Garden of Eden*
if no configuration of the plane maps to it. We phrase it for an arbitrary target
configuration `T`: `T` has a parent if some `X` has `step X = T`. -/
def HasParent (T : Cfg) : Prop := ∃ X : Cfg, ∀ x y, step X x y = T x y

/-- A finite fully specified patch, given as a list of `(x, y, value)` entries. -/
abbrev Patch := List (Int × Int × Bool)

/-- The patch occurs in the configuration `T`. -/
def OccursIn (P : Patch) (T : Cfg) : Prop := ∀ e, e ∈ P → T e.1 e.2.1 = e.2.2

/-- A patch is an *orphan* if it occurs in no successor configuration. -/
def IsOrphan (P : Patch) : Prop := ∀ X : Cfg, ¬ OccursIn P (step X)

/-- Nonnegative residue of `x` modulo `m`. -/
def res (x : Int) (m : Nat) : Nat := (x % (m : Int)).toNat

/-- A `3 × 3` pattern, encoded by an index `p < 512`: bit `3 * i + j` is row `i`, column `j`. -/
def tileBit (p i j : Nat) : Bool := (p >>> (3 * i + j)) &&& 1 == 1

/-- The doubly periodic tiling of the plane by the `3 × 3` pattern `p`. -/
def tiling (p : Nat) : Cfg := fun x y => tileBit p (res y 3) (res x 3)

/-- A stored predecessor certificate: torus size `A × B` and row bitmasks. -/
structure Cert where
  A : Nat
  B : Nat
  rows : List Nat
  deriving Repr

/-- The plane configuration given by repeating the certificate's torus. -/
def certCfg (c : Cert) : Cfg := fun x y =>
  ((c.rows.getD (res y c.A) 0) >>> (res x c.B)) &&& 1 == 1

/-- Periodicities. -/
def Periodic (X : Cfg) (a b : Int) : Prop := ∀ x y, X (x + a) (y + b) = X x y ∧ X (x + b) (y + a) = X x y

theorem res_lt (x : Int) (m : Nat) (hm : 0 < m) : res x m < m := by
  unfold res
  have := Int.emod_lt_of_pos x (show (0 : Int) < m by omega)
  have h1 : 0 ≤ x % (m : Int) := Int.emod_nonneg _ (by omega)
  omega

theorem res_add_mul (x : Int) (m k : Nat) : res (x + (m : Int) * k) m = res x m := by
  unfold res
  rw [Int.add_mul_emod_self_left]

theorem res_cast (x : Int) (m : Nat) (hm : 0 < m) : ((res x m : Nat) : Int) = x % (m : Int) := by
  unfold res
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- `(res (x + d) m)` for `d ∈ {-1, 0, 1}` computed from `res x m`. -/
def shiftIdx (r m : Nat) (d : Int) : Nat := ((r : Int) + d) % (m : Int) |>.toNat

theorem res_shift (x d : Int) (m : Nat) (hm : 0 < m) : res (x + d) m = shiftIdx (res x m) m d := by
  have e : ((res x m : Nat) : Int) = x % (m : Int) := res_cast x m hm
  simp only [res, shiftIdx]
  have e' : (((x % (m : Int)).toNat : Nat) : Int) = x % (m : Int) := e
  rw [e']
  congr 1
  have h : (x % (m : Int) + d) % (m : Int) = (x + d) % (m : Int) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  exact h.symm

end GoeConj
