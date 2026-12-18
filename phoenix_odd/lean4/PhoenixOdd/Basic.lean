namespace PhoenixOdd

/-- A configuration of Conway's Game of Life (B3/S23) on the infinite plane ℤ². -/
abbrev Config := Int → Int → Bool

/-- The 8 Moore neighborhood offsets. -/
def nbrOffsets : List (Int × Int) :=
  [(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)]

/-- Number of live Moore neighbors of (x, y) in S. -/
def nbrCount (S : Config) (x y : Int) : Nat :=
  (nbrOffsets.filter fun (dx, dy) => S (x + dx) (y + dy)).length

/-- One generation of Conway's Game of Life (B3/S23). -/
def step (S : Config) : Config := fun x y =>
  let c := nbrCount S x y
  c == 3 || (S x y && c == 2)

/-- Iterate step n times. -/
def steps : Nat → Config → Config
  | 0, S => S
  | n + 1, S => step (steps n S)

/-- A phoenix orbit: every live cell dies in the very next generation. -/
def IsPhoenixOrbit (S : Config) : Prop :=
  ∀ t x y, steps t S x y = true → steps (t + 1) S x y = false

/-- Period-p periodicity (includes divisors of p). -/
def IsPeriodic (p : Nat) (S : Config) : Prop :=
  steps p S = S

/-- Nonempty configuration. -/
def Nonempty (S : Config) : Prop :=
  ∃ x y, S x y = true

/-- A heavy 2×2 square: at least 3 of the 4 cells in [x, x+1] × [y, y+1] are alive. -/
def IsHeavy2x2 (S : Config) (x y : Int) : Prop :=
  (if S x y then 1 else 0) + (if S (x + 1) y then 1 else 0) +
  (if S x (y + 1) then 1 else 0) + (if S (x + 1) (y + 1) then 1 else 0) ≥ 3

/-- Translation of a configuration. -/
def shift (dx dy : Int) (S : Config) : Config :=
  fun x y => S (x + dx) (y + dy)

theorem nbrCount_shift (dx dy : Int) (S : Config) (x y : Int) :
    nbrCount (shift dx dy S) x y = nbrCount S (x + dx) (y + dy) := by
  unfold nbrCount shift
  congr 1
  apply List.filter_congr
  intro ⟨ox, oy⟩ _
  dsimp only
  have hx : x + ox + dx = x + dx + ox := by omega
  have hy : y + oy + dy = y + dy + oy := by omega
  rw [hx, hy]

theorem step_shift (dx dy : Int) (S : Config) :
    step (shift dx dy S) = shift dx dy (step S) := by
  funext x y
  simp [step, shift, nbrCount_shift]

theorem steps_shift (dx dy : Int) (n : Nat) (S : Config) :
    steps n (shift dx dy S) = shift dx dy (steps n S) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [steps, ih, step_shift]

theorem phoenix_shift (dx dy : Int) (S : Config) (h : IsPhoenixOrbit S) :
    IsPhoenixOrbit (shift dx dy S) := by
  intro t x y hlive
  rw [steps_shift] at hlive ⊢
  exact h t (x + dx) (y + dy) hlive

theorem periodic_shift (dx dy : Int) (p : Nat) (S : Config) (h : IsPeriodic p S) :
    IsPeriodic p (shift dx dy S) := by
  unfold IsPeriodic at *
  rw [steps_shift, h]

/-- Dihedral group D4 acting on ℤ². -/
inductive D4 where
  | id | r90 | r180 | r270 | fx | fy | fd1 | fd2
  deriving DecidableEq, Repr

def D4.apply : D4 → Int × Int → Int × Int
  | .id,   (x, y) => (x, y)
  | .r90,  (x, y) => (-y, x)
  | .r180, (x, y) => (-x, -y)
  | .r270, (x, y) => (y, -x)
  | .fx,   (x, y) => (-x, y)
  | .fy,   (x, y) => (x, -y)
  | .fd1,  (x, y) => (y, x)
  | .fd2,  (x, y) => (-y, -x)

def actD4 (g : D4) (S : Config) : Config :=
  fun x y => let p := g.apply (x, y); S p.1 p.2

def count8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
  (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0)

theorem nbrCount_eq_count8 (S : Config) (x y : Int) :
    nbrCount S x y =
      count8 (S (x - 1) (y - 1)) (S x (y - 1)) (S (x + 1) (y - 1))
             (S (x - 1) y)                      (S (x + 1) y)
             (S (x - 1) (y + 1)) (S x (y + 1)) (S (x + 1) (y + 1)) := by
  unfold nbrCount nbrOffsets count8
  have h1 : x + -1 = x - 1 := by omega
  have h2 : y + -1 = y - 1 := by omega
  have h3 : x + 0 = x := by omega
  have h4 : y + 0 = y := by omega
  simp only [List.filter_cons, List.filter_nil, h1, h2, h3, h4]
  cases S (x - 1) (y - 1) <;> cases S x (y - 1) <;> cases S (x + 1) (y - 1) <;>
  cases S (x - 1) y <;> cases S (x + 1) y <;>
  cases S (x - 1) (y + 1) <;> cases S x (y + 1) <;> cases S (x + 1) (y + 1) <;> rfl

theorem nbrCount_actD4 (g : D4) (S : Config) (x y : Int) :
    nbrCount (actD4 g S) x y = nbrCount S (g.apply (x, y)).1 (g.apply (x, y)).2 := by
  rw [nbrCount_eq_count8, nbrCount_eq_count8]
  cases g <;> simp only [actD4, D4.apply, count8]
  · rfl
  · have e1 : -(y - 1) = -y + 1 := by omega
    have e2 : -(y + 1) = -y - 1 := by omega
    simp only [e1, e2]; ac_rfl
  · have e1 : -(x - 1) = -x + 1 := by omega
    have e2 : -(x + 1) = -x - 1 := by omega
    have e3 : -(y - 1) = -y + 1 := by omega
    have e4 : -(y + 1) = -y - 1 := by omega
    simp only [e1, e2, e3, e4]; ac_rfl
  · have e1 : -(x - 1) = -x + 1 := by omega
    have e2 : -(x + 1) = -x - 1 := by omega
    simp only [e1, e2]; ac_rfl
  · have e1 : -(x - 1) = -x + 1 := by omega
    have e2 : -(x + 1) = -x - 1 := by omega
    simp only [e1, e2]; ac_rfl
  · have e1 : -(y - 1) = -y + 1 := by omega
    have e2 : -(y + 1) = -y - 1 := by omega
    simp only [e1, e2]; ac_rfl
  · ac_rfl
  · have e1 : -(x - 1) = -x + 1 := by omega
    have e2 : -(x + 1) = -x - 1 := by omega
    have e3 : -(y - 1) = -y + 1 := by omega
    have e4 : -(y + 1) = -y - 1 := by omega
    simp only [e1, e2, e3, e4]; ac_rfl

theorem step_actD4 (g : D4) (S : Config) :
    step (actD4 g S) = actD4 g (step S) := by
  funext x y
  simp [step, actD4, nbrCount_actD4]

theorem steps_actD4 (g : D4) (n : Nat) (S : Config) :
    steps n (actD4 g S) = actD4 g (steps n S) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [steps, ih, step_actD4]

theorem phoenix_actD4 (g : D4) (S : Config) (h : IsPhoenixOrbit S) :
    IsPhoenixOrbit (actD4 g S) := by
  intro t x y hlive
  rw [steps_actD4] at hlive ⊢
  exact h t (g.apply (x, y)).1 (g.apply (x, y)).2 hlive

theorem periodic_actD4 (g : D4) (p : Nat) (S : Config) (h : IsPeriodic p S) :
    IsPeriodic p (actD4 g S) := by
  unfold IsPeriodic at *
  rw [steps_actD4, h]

theorem steps_add (m n : Nat) (S : Config) :
    steps (m + n) S = steps n (steps m S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    simp [steps, ih]

theorem steps_mul_periodic {p : Nat} {S : Config} (hper : IsPeriodic p S) (k : Nat) :
    steps (k * p) S = S := by
  induction k with
  | zero => simp [steps]
  | succ k ih =>
    rw [Nat.succ_mul, steps_add, ih]
    exact hper

theorem steps_mod_periodic {p : Nat} {S : Config} (hper : IsPeriodic p S) (t : Nat) :
    steps t S = steps (t % p) S := by
  have hdiv : t = (t / p) * p + t % p := by
    have h := Nat.div_add_mod t p
    rw [Nat.mul_comm] at h
    exact h.symm
  have h := congrArg (fun k => steps k S) hdiv
  rw [steps_add, steps_mul_periodic hper] at h
  exact h

theorem step_steps_mod {p : Nat} {S : Config} (hper : IsPeriodic p S) (t : Nat) :
    step (steps (t % p) S) = steps ((t + 1) % p) S := by
  rw [← steps_mod_periodic hper t, ← steps_mod_periodic hper (t + 1)]
  rfl

/-- Theorem 1: No period-1 phoenix exists (finite or infinite). -/
theorem no_p1_phoenix (S : Config) (hne : Nonempty S) (hph : IsPhoenixOrbit S) :
    ¬ IsPeriodic 1 S := by
  intro hper
  obtain ⟨x, y, hxy⟩ := hne
  have h0 : steps 0 S x y = true := hxy
  have h1 : steps 1 S x y = false := hph 0 x y h0
  rw [hper] at h1
  rw [hxy] at h1
  cases h1

end PhoenixOdd
