import GoeConj.Certs

namespace GoeConj

/-- Bit `(i, j)` of the certificate torus (row `i`, column `j`, modular reduction). -/
def certBit (c : Cert) (i j : Nat) : Bool := ((c.rows.getD (i % c.A) 0) >>> (j % c.B)) &&& 1 == 1

def cnt8 (a b c d e f g h : Bool) : Nat :=
  b2n a + b2n b + b2n c + b2n d + b2n e + b2n f + b2n g + b2n h

/-- The B3/S23 successor of the certificate torus at torus cell `(i, j)`. -/
def certStep (c : Cert) (i j : Nat) : Bool :=
  let A := c.A; let B := c.B
  rule (certBit c i j)
    (cnt8 (certBit c (shiftIdx i A (-1)) (shiftIdx j B (-1)))
          (certBit c (shiftIdx i A (-1)) j)
          (certBit c (shiftIdx i A (-1)) (shiftIdx j B 1))
          (certBit c i (shiftIdx j B (-1)))
          (certBit c i (shiftIdx j B 1))
          (certBit c (shiftIdx i A 1) (shiftIdx j B (-1)))
          (certBit c (shiftIdx i A 1) j)
          (certBit c (shiftIdx i A 1) (shiftIdx j B 1)))

/-- Boolean checker: the certificate is a `3 × 3` or `6 × 6`-type torus whose successor is the
tiling by pattern `p`. -/
def checkCert (p : Nat) (c : Cert) : Bool :=
  ((c.A == 3) || (c.A == 6)) && ((c.B == 3) || (c.B == 6)) &&
  (List.range c.A).all fun i => (List.range c.B).all fun j =>
    certStep c i j == tileBit p (i % 3) (j % 3)

/-- All 512 certificates pass the checker. -/
theorem certs_checked : ((List.range 512).all fun p => checkCert p (certs.getD p ⟨0, 0, []⟩)) = true := by
  native_decide

theorem certs_length : certs.length = 512 := by native_decide

/-! ### Soundness of the checker on the infinite plane -/

theorem certCfg_eq (c : Cert) (x y : Int) (hA : 0 < c.A) (hB : 0 < c.B) :
    certCfg c x y = certBit c (res y c.A) (res x c.B) := by
  unfold certCfg
  unfold certBit
  rw [Nat.mod_eq_of_lt (res_lt y c.A hA), Nat.mod_eq_of_lt (res_lt x c.B hB)]

theorem shiftIdx_zero (r m : Nat) (hr : r < m) : shiftIdx r m 0 = r := by
  unfold shiftIdx
  simp only [Int.add_zero]
  have h1 : (0 : Int) ≤ (r : Int) := by omega
  have h2 : (r : Int) < m := by omega
  rw [Int.emod_eq_of_lt h1 h2, Int.toNat_natCast]

theorem cert_nbr (c : Cert) (hA : 0 < c.A) (hB : 0 < c.B) (x y : Int) (dx dy : Int) :
    certCfg c (x + dx) (y + dy) = certBit c (shiftIdx (res y c.A) c.A dy) (shiftIdx (res x c.B) c.B dx) := by
  rw [certCfg_eq c _ _ hA hB, res_shift y dy c.A hA, res_shift x dx c.B hB]

theorem step_certCfg (c : Cert) (hA : 0 < c.A) (hB : 0 < c.B) (x y : Int) :
    step (certCfg c) x y = certStep c (res y c.A) (res x c.B) := by
  have hx : res x c.B < c.B := res_lt x c.B hB
  have hy : res y c.A < c.A := res_lt y c.A hA
  have e00 : certCfg c x y = certBit c (res y c.A) (res x c.B) := certCfg_eq c x y hA hB
  have em0 := cert_nbr c hA hB x y (-1) (-1)
  have em1 := cert_nbr c hA hB x y 0 (-1)
  have em2 := cert_nbr c hA hB x y 1 (-1)
  have e10 := cert_nbr c hA hB x y (-1) 0
  have e12 := cert_nbr c hA hB x y 1 0
  have e20 := cert_nbr c hA hB x y (-1) 1
  have e21 := cert_nbr c hA hB x y 0 1
  have e22 := cert_nbr c hA hB x y 1 1
  simp only [Int.add_zero] at em1 e10 e12 e21
  simp only [Int.sub_eq_add_neg, step, nbrCount]
  rw [shiftIdx_zero _ _ hx] at em1 e21
  rw [shiftIdx_zero _ _ hy] at e10 e12
  simp only [certStep]
  rw [e00, em0, em1, em2, e10, e12, e20, e21, e22]
  rfl

theorem res_mod3 (y : Int) (A : Nat) (hA : 0 < A) (h : 3 ∣ A) : res y A % 3 = res y 3 := by
  have h' : (3 : Int) ∣ (A : Int) := Int.natCast_dvd_natCast.mpr h
  have e1 : ((res y A : Nat) : Int) = y % (A : Int) := res_cast y A hA
  have e2 : ((res y 3 : Nat) : Int) = y % 3 := res_cast y 3 (by omega)
  have key : ((res y A % 3 : Nat) : Int) = ((res y 3 : Nat) : Int) := by
    rw [Int.natCast_emod, e1, e2]
    exact Int.emod_emod_of_dvd y h'
  exact_mod_cast key

theorem certs_checked' : ∀ p, p < 512 → checkCert p (certs.getD p ⟨0, 0, []⟩) = true := by
  have h := certs_checked
  intro p hp
  have := List.all_eq_true.mp h p (List.mem_range.mpr hp)
  exact this

/-- **Soundness**: if the checker accepts `c` for pattern `p`, then the periodic configuration
encoded by `c` is a predecessor of the doubly periodic tiling by `p`. -/
theorem checkCert_sound (p : Nat) (c : Cert) (h : checkCert p c = true) :
    ∀ x y, step (certCfg c) x y = tiling p x y := by
  unfold checkCert at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hA36, hB36⟩, hall⟩ := h
  have hA : 0 < c.A := by rcases hA36 with h | h <;> omega
  have hB : 0 < c.B := by rcases hB36 with h | h <;> omega
  have hA3 : 3 ∣ c.A := by rcases hA36 with h | h <;> rw [h] <;> decide
  have hB3 : 3 ∣ c.B := by rcases hB36 with h | h <;> rw [h] <;> decide
  intro x y
  rw [step_certCfg c hA hB x y]
  have hc := List.all_eq_true.mp hall (res y c.A) (List.mem_range.mpr (res_lt y c.A hA))
  have hc2 := List.all_eq_true.mp hc (res x c.B) (List.mem_range.mpr (res_lt x c.B hB))
  rw [beq_iff_eq] at hc2
  rw [hc2]
  unfold tiling
  rw [res_mod3 y c.A hA hA3, res_mod3 x c.B hB hB3]

/-- Every doubly periodic tiling by a `3 × 3` pattern has a predecessor on the infinite plane. -/
theorem tiling_hasParent (p : Nat) (hp : p < 512) : HasParent (tiling p) := by
  refine ⟨certCfg (certs.getD p ⟨0, 0, []⟩), ?_⟩
  exact checkCert_sound p _ (certs_checked' p hp)

/-- Consequently no `3 × 3` doubly periodic tiling is a Garden of Eden. -/
theorem tiling_not_garden_of_eden (p : Nat) (hp : p < 512) : ¬ ¬ HasParent (tiling p) :=
  fun h => h (tiling_hasParent p hp)

/-- The fully specified `3m × 3n` rectangular repetition of the `3 × 3` pattern `p`,
as a patch listing every cell of the rectangle `[0, 3n) × [0, 3m)` with its value. -/
def rectPatch (p m n : Nat) : Patch :=
  (List.range (3 * m)).flatMap fun y : Nat =>
    (List.range (3 * n)).map fun x : Nat => ((x : Int), (y : Int), tiling p (x : Int) (y : Int))

/-- Every fully specified finite rectangular repetition of any `3 × 3` pattern occurs in a
successor configuration, hence is not an orphan. -/
theorem rectPatch_not_orphan (p m n : Nat) (hp : p < 512) : ¬ IsOrphan (rectPatch p m n) := by
  intro hor
  obtain ⟨X, hX⟩ := tiling_hasParent p hp
  apply hor X
  intro e _
  rw [hX]
  -- e is of the form (x, y, tiling p x y)
  simp only [rectPatch, List.mem_flatMap, List.mem_map, List.mem_range] at *
  rename_i he
  obtain ⟨y, _, x, _, rfl⟩ := he
  rfl

end GoeConj

#print axioms GoeConj.certs_checked
#print axioms GoeConj.checkCert_sound
#print axioms GoeConj.tiling_hasParent
#print axioms GoeConj.rectPatch_not_orphan
