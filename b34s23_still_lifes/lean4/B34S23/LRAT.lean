/-!
# Sound RUP/LRAT Proof Checker (Pure Lean 4, zero Mathlib)

Literals are encoded as `Nat`:
* variable index: `l / 2`
* polarity: `l % 2 == 0` means positive, `l % 2 == 1` means negative
* negation: `negLit l = if l % 2 == 0 then l + 1 else l - 1`
-/

namespace B34S23.LRAT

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
    evalClause assign cl = true ↔ ∃ l ∈ cl, evalLit assign l = true := by
  unfold evalClause
  exact List.any_eq_true

/-- Filter out literals whose negation is already known to be true in `trues`. -/
def remaining (trues : List Lit) (cl : Clause) : List Lit :=
  cl.filter (fun l => !trues.contains (negLit l))

/-- Verify a sequence of unit-propagation hints ending in a conflict (empty remainder). -/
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
          rw [hrem] at hok
          simp at hok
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
      rw [h] at this
      simp at this
  · rfl

/-- Check an entire LRAT proof starting from `db`, returning `true` iff all steps are valid
    and the final derived clause is the empty clause `[]`. -/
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
      | nil =>
        simp [evalClause] at hcl
      | cons l ls =>
        apply ih (db.push (l :: ls)) _ hok
        intro i hi
        rw [Array.size_push] at hi
        by_cases hlt : i < db.size
        · rw [Array.getElem_push_lt hlt]
          exact hdb i hlt
        · have heq : i = db.size := by omega
          subst heq
          rw [Array.getElem_push_eq]
          exact hcl
    · simp at hok

end B34S23.LRAT
