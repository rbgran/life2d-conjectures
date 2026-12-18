/-!
# Finite 3D Space-Time Torus Summation & Shift-Invariance

Pure Lean 4 (zero external dependencies) formalization of sums over `Fin X × Fin Y × Fin T`
and exact telescoping under cyclic shifts in `x`, `y`, and `t`.
-/

namespace PhoenixDensity

/-- Cyclic increment on `Fin n`: `(x + 1) % n`. -/
def incMod {n : Nat} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Cyclic decrement on `Fin n`: `(x + n - 1) % n`. -/
def decMod {n : Nat} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(x.val + n - 1) % n, Nat.mod_lt _ hn⟩

/-- Iterated cyclic increment: `(x + k) % n`. -/
def addMod {n : Nat} (hn : 0 < n) (x : Fin n) (k : Nat) : Fin n :=
  ⟨(x.val + k) % n, Nat.mod_lt _ hn⟩

theorem incMod_decMod {n : Nat} (hn : 0 < n) (x : Fin n) :
    incMod hn (decMod hn x) = x := by
  apply Fin.ext
  simp only [incMod, decMod]
  have hx : x.val < n := x.isLt
  by_cases h0 : x.val = 0
  · simp [h0, Nat.sub_add_cancel hn]
  · have h1 : x.val + n - 1 = n + (x.val - 1) := by omega
    rw [h1, Nat.add_mod_left]
    have h2 : x.val - 1 < n := by omega
    rw [Nat.mod_eq_of_lt h2]
    have h3 : x.val - 1 + 1 = x.val := by omega
    rw [h3, Nat.mod_eq_of_lt hx]

theorem decMod_incMod {n : Nat} (hn : 0 < n) (x : Fin n) :
    decMod hn (incMod hn x) = x := by
  apply Fin.ext
  simp only [incMod, decMod]
  have hx : x.val < n := x.isLt
  by_cases hlast : x.val + 1 = n
  · simp [hlast]
    omega
  · have hlt : x.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : x.val + 1 + n - 1 = n + x.val := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hx]

theorem addMod_zero {n : Nat} (hn : 0 < n) (x : Fin n) :
    addMod hn x 0 = x := by
  apply Fin.ext
  simp [addMod, Nat.mod_eq_of_lt x.isLt]

theorem addMod_succ {n : Nat} (hn : 0 < n) (x : Fin n) (k : Nat) :
    addMod hn x (k + 1) = incMod hn (addMod hn x k) := by
  apply Fin.ext
  simp only [addMod, incMod]
  rw [← Nat.add_assoc, Nat.mod_add_mod]

theorem incMod_addMod {n : Nat} (hn : 0 < n) (x : Fin n) (k : Nat) :
    addMod hn (incMod hn x) k = addMod hn x (k + 1) := by
  apply Fin.ext
  simp only [addMod, incMod]
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- Sum of `f 0 + f 1 + ... + f (k - 1)` for `k ≤ n`. -/
def sumPrefix {n : Nat} (f : Fin n → Int) : (k : Nat) → k ≤ n → Int
  | 0, _ => 0
  | k + 1, hk => sumPrefix f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

/-- Sum over all `x : Fin n`. -/
def sumFin (n : Nat) (f : Fin n → Int) : Int :=
  sumPrefix f n (Nat.le_refl n)

theorem sumPrefix_add {n : Nat} (f g : Fin n → Int) (k : Nat) (hk : k ≤ n) :
    sumPrefix (fun x => f x + g x) k hk = sumPrefix f k hk + sumPrefix g k hk := by
  induction k with
  | zero => simp [sumPrefix]
  | succ k ih =>
    simp only [sumPrefix, ih (Nat.le_of_succ_le hk)]
    omega

theorem sumPrefix_sub {n : Nat} (f g : Fin n → Int) (k : Nat) (hk : k ≤ n) :
    sumPrefix (fun x => f x - g x) k hk = sumPrefix f k hk - sumPrefix g k hk := by
  induction k with
  | zero => simp [sumPrefix]
  | succ k ih =>
    simp only [sumPrefix, ih (Nat.le_of_succ_le hk)]
    omega

theorem sumPrefix_mul {n : Nat} (c : Int) (f : Fin n → Int) (k : Nat) (hk : k ≤ n) :
    sumPrefix (fun x => c * f x) k hk = c * sumPrefix f k hk := by
  induction k with
  | zero => simp [sumPrefix]
  | succ k ih =>
    simp only [sumPrefix, ih (Nat.le_of_succ_le hk), Int.mul_add]

theorem sumPrefix_const {n : Nat} (c : Int) (k : Nat) (hk : k ≤ n) :
    sumPrefix (n := n) (fun _ => c) k hk = (k : Int) * c := by
  induction k with
  | zero => simp [sumPrefix]
  | succ k ih =>
    simp only [sumPrefix, ih (Nat.le_of_succ_le hk), Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

theorem sumPrefix_le {n : Nat} (f g : Fin n → Int) (h : ∀ x, f x ≤ g x) (k : Nat) (hk : k ≤ n) :
    sumPrefix f k hk ≤ sumPrefix g k hk := by
  induction k with
  | zero => simp [sumPrefix]
  | succ k ih =>
    simp only [sumPrefix]
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 := h ⟨k, hk⟩
    omega

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun x => f x + g x) = sumFin n f + sumFin n g :=
  sumPrefix_add f g n (Nat.le_refl n)

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun x => f x - g x) = sumFin n f - sumFin n g :=
  sumPrefix_sub f g n (Nat.le_refl n)

theorem sumFin_mul {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin n (fun x => c * f x) = c * sumFin n f :=
  sumPrefix_mul c f n (Nat.le_refl n)

theorem sumFin_const {n : Nat} (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c :=
  sumPrefix_const c n (Nat.le_refl n)

theorem sumFin_le {n : Nat} (f g : Fin n → Int) (h : ∀ x, f x ≤ g x) :
    sumFin n f ≤ sumFin n g :=
  sumPrefix_le f g h n (Nat.le_refl n)

/-- Key telescoping lemma: for `k < n`, `sumPrefix (f ∘ incMod) k + f 0 = sumPrefix f (k + 1)`. -/
theorem sumPrefix_incMod_aux {n : Nat} (hn : 0 < n) (f : Fin n → Int) (k : Nat) (hk : k < n) :
    sumPrefix (fun x => f (incMod hn x)) k (Nat.le_of_lt hk) + f ⟨0, hn⟩ =
      sumPrefix f (k + 1) hk := by
  induction k with
  | zero =>
    simp [sumPrefix]
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    simp only [sumPrefix]
    have hinc : incMod hn ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
      apply Fin.ext
      simp [incMod, Nat.mod_eq_of_lt hk]
    rw [hinc]
    have hprev := ih hk'
    simp only [sumPrefix] at hprev
    omega

/-- Cyclic shift invariance of `sumFin`: `∑ x, f (incMod x) = ∑ x, f x`. -/
theorem sumFin_incMod {n : Nat} (hn : 0 < n) (f : Fin n → Int) :
    sumFin n (fun x => f (incMod hn x)) = sumFin n f := by
  unfold sumFin
  cases n with
  | zero => omega
  | succ m =>
    simp only [sumPrefix]
    have hlast : incMod hn ⟨m, Nat.lt_succ_self m⟩ = ⟨0, hn⟩ := by
      apply Fin.ext
      simp [incMod]
    rw [hlast]
    exact sumPrefix_incMod_aux hn f m (Nat.lt_succ_self m)

/-- Triple sum over the 3D space-time torus `Fin X × Fin Y × Fin T`. -/
def sumTorus (X Y T : Nat) (f : Fin X → Fin Y → Fin T → Int) : Int :=
  sumFin X (fun x => sumFin Y (fun y => sumFin T (fun t => f x y t)))

theorem sumTorus_add {X Y T : Nat} (f g : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => f x y t + g x y t) = sumTorus X Y T f + sumTorus X Y T g := by
  simp only [sumTorus, sumFin_add]

theorem sumTorus_sub {X Y T : Nat} (f g : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => f x y t - g x y t) = sumTorus X Y T f - sumTorus X Y T g := by
  simp only [sumTorus, sumFin_sub]

theorem sumTorus_mul {X Y T : Nat} (c : Int) (f : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => c * f x y t) = c * sumTorus X Y T f := by
  simp only [sumTorus, sumFin_mul]

theorem sumTorus_const {X Y T : Nat} (c : Int) :
    sumTorus X Y T (fun _ _ _ => c) = c * ((X : Int) * (Y : Int) * (T : Int)) := by
  simp only [sumTorus, sumFin_const]
  have h1 : (X : Int) * ((Y : Int) * ((T : Int) * c)) = c * ((X : Int) * (Y : Int) * (T : Int)) := by
    rw [Int.mul_comm ((T : Int)) c, ← Int.mul_assoc (Y : Int) c (T : Int),
        Int.mul_comm (Y : Int) c, Int.mul_assoc c (Y : Int) (T : Int),
        ← Int.mul_assoc (X : Int) c ((Y : Int) * (T : Int)), Int.mul_comm (X : Int) c,
        Int.mul_assoc c (X : Int) ((Y : Int) * (T : Int)), Int.mul_assoc (X : Int) (Y : Int) (T : Int)]
  exact h1

theorem sumTorus_le {X Y T : Nat} (f g : Fin X → Fin Y → Fin T → Int)
    (h : ∀ x y t, f x y t ≤ g x y t) :
    sumTorus X Y T f ≤ sumTorus X Y T g := by
  apply sumFin_le; intro x
  apply sumFin_le; intro y
  apply sumFin_le; intro t
  exact h x y t

theorem sumTorus_le_const {X Y T : Nat} (f : Fin X → Fin Y → Fin T → Int) (M : Int)
    (h : ∀ x y t, f x y t ≤ M) :
    sumTorus X Y T f ≤ M * ((X : Int) * (Y : Int) * (T : Int)) := by
  calc sumTorus X Y T f ≤ sumTorus X Y T (fun _ _ _ => M) := sumTorus_le f _ h
    _ = M * ((X : Int) * (Y : Int) * (T : Int)) := sumTorus_const M

theorem sumTorus_shiftX {X Y T : Nat} (hX : 0 < X) (f : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => f (incMod hX x) y t) = sumTorus X Y T f := by
  unfold sumTorus
  exact sumFin_incMod hX (fun x => sumFin Y (fun y => sumFin T (fun t => f x y t)))

theorem sumTorus_shiftY {X Y T : Nat} (hY : 0 < Y) (f : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => f x (incMod hY y) t) = sumTorus X Y T f := by
  unfold sumTorus
  congr 1; funext x
  exact sumFin_incMod hY (fun y => sumFin T (fun t => f x y t))

theorem sumTorus_shiftT {X Y T : Nat} (hT : 0 < T) (f : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => f x y (incMod hT t)) = sumTorus X Y T f := by
  unfold sumTorus
  congr 1; funext x; congr 1; funext y
  exact sumFin_incMod hT (fun t => f x y t)

theorem sumTorus_diff_shiftX {X Y T : Nat} (hX : 0 < X) (f : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => f x y t - f (incMod hX x) y t) = 0 := by
  rw [sumTorus_sub, sumTorus_shiftX hX, Int.sub_self]

theorem sumTorus_diff_shiftY {X Y T : Nat} (hY : 0 < Y) (f : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => f x y t - f x (incMod hY y) t) = 0 := by
  rw [sumTorus_sub, sumTorus_shiftY hY, Int.sub_self]

theorem sumTorus_diff_shiftT {X Y T : Nat} (hT : 0 < T) (f : Fin X → Fin Y → Fin T → Int) :
    sumTorus X Y T (fun x y t => f x y t - f x y (incMod hT t)) = 0 := by
  rw [sumTorus_sub, sumTorus_shiftT hT, Int.sub_self]

end PhoenixDensity
