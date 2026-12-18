import B34S23.Basic
import B34S23.LRAT

/-!
# Soundness of Direct B34/S23 Cell Clauses

Given an array of grid cells `cells : Array Cell`, a half-plane predicate `H : Cell → Bool`,
and any B34/S23 still life `S` contained in `H`, we define the canonical truth assignment
`assignOf cells S i := match cells[i]? with | some p => decide (p ∈ S) | none => false`.

We give an `O(9)` decidable validity check `validCellClause cells H c cl` and prove that
every valid cell clause evaluates to `true` under `assignOf cells S`.
-/

namespace B34S23

open LRAT

def assignOf (cells : Array Cell) (S : List Cell) (i : Nat) : Bool :=
  match cells[i]? with
  | some p => decide (p ∈ S)
  | none => false

def isForcedLive (cells : Array Cell) (cl : Clause) (q : Cell) : Bool :=
  cl.any (fun l => (l % 2 == 1) && (cells[l / 2]? == some q))

def isForcedDead (cells : Array Cell) (H : Cell → Bool) (cl : Clause) (q : Cell) : Bool :=
  !H q || cl.any (fun l => (l % 2 == 0) && (cells[l / 2]? == some q))

def validCellClause (cells : Array Cell) (H : Cell → Bool) (c : Cell) (cl : Clause) : Bool :=
  let liveCnt := ((nbhd8 c).filter (isForcedLive cells cl)).length
  let deadCnt := ((nbhd8 c).filter (isForcedDead cells H cl)).length
  (isForcedLive cells cl c && (decide (4 ≤ liveCnt) || decide (7 ≤ deadCnt))) ||
  (isForcedDead cells H cl c && decide (3 ≤ liveCnt) && decide (4 ≤ deadCnt))

theorem isForcedLive_sound {cells : Array Cell} {S : List Cell} {cl : Clause} {q : Cell}
    (hcl : evalClause (assignOf cells S) cl = false)
    (hf : isForcedLive cells cl q = true) : q ∈ S := by
  unfold isForcedLive at hf
  rw [List.any_eq_true] at hf
  obtain ⟨l, hl_mem, hl_cond⟩ := hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hl_cond
  obtain ⟨hodd, hcell⟩ := hl_cond
  have hl_false : evalLit (assignOf cells S) l = false := by
    cases hv : evalLit (assignOf cells S) l
    · rfl
    · exfalso
      have := (evalClause_true_iff (assignOf cells S) cl).mpr ⟨l, hl_mem, hv⟩
      rw [hcl] at this; simp at this
  unfold evalLit assignOf at hl_false
  rw [hcell, hodd] at hl_false
  simp at hl_false
  exact hl_false

theorem isForcedDead_sound {cells : Array Cell} {H : Cell → Bool} {S : List Cell}
    {cl : Clause} {q : Cell}
    (hH : ∀ p ∈ S, H p = true)
    (hcl : evalClause (assignOf cells S) cl = false)
    (hf : isForcedDead cells H cl q = true) : q ∉ S := by
  unfold isForcedDead at hf
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hf
  rcases hf with hHq | hany
  · intro hqS
    have := hH q hqS
    rw [hHq] at this; simp at this
  · rw [List.any_eq_true] at hany
    obtain ⟨l, hl_mem, hl_cond⟩ := hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hl_cond
    obtain ⟨heven, hcell⟩ := hl_cond
    have hl_false : evalLit (assignOf cells S) l = false := by
      cases hv : evalLit (assignOf cells S) l
      · rfl
      · exfalso
        have := (evalClause_true_iff (assignOf cells S) cl).mpr ⟨l, hl_mem, hv⟩
        rw [hcl] at this; simp at this
    unfold evalLit assignOf at hl_false
    rw [hcell, heven] at hl_false
    simp at hl_false
    exact hl_false

theorem filter_length_le_of_imp {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem filter_disjoint_length_le {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, !(p x && q x) = true) :
    (L.filter p).length + (L.filter q).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem dead_count_of_still {S : List Cell} (hS : IsStillLife S) {c : Cell} (hc : c ∉ S) :
    count8 S c ≤ 2 ∨ 5 ≤ count8 S c := by
  by_cases hh : c ∈ halo S
  · exact hS.2.2.2 c hh hc
  · have := dead_outside_halo S c hh
    omega

theorem validCellClause_sound {cells : Array Cell} {H : Cell → Bool} {S : List Cell}
    (hS : IsStillLife S) (hH : ∀ p ∈ S, H p = true)
    (c : Cell) (cl : Clause)
    (hvalid : validCellClause cells H c cl = true) :
    evalClause (assignOf cells S) cl = true := by
  cases hcl : evalClause (assignOf cells S) cl
  · exfalso
    have hge : ((nbhd8 c).filter (isForcedLive cells cl)).length ≤ count8 S c := by
      unfold count8
      apply filter_length_le_of_imp
      intro q _ hq
      exact decide_eq_true (isForcedLive_sound hcl hq)
    have hle : count8 S c + ((nbhd8 c).filter (isForcedDead cells H cl)).length ≤ 8 := by
      unfold count8
      have hlen : (nbhd8 c).length = 8 := by simp [nbhd8]
      rw [← hlen]
      apply filter_disjoint_length_le
      intro q _
      cases hqS : decide (q ∈ S)
      · simp
      · cases hd : isForcedDead cells H cl q
        · simp
        · exfalso
          exact isForcedDead_sound hH hcl hd (of_decide_eq_true hqS)
    unfold validCellClause at hvalid
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨hcL, h1 | h2⟩ | ⟨⟨hcD, h1⟩, h2⟩
    · have hcS : c ∈ S := isForcedLive_sound hcl hcL
      have := hS.2.2.1 c hcS
      omega
    · have hcS : c ∈ S := isForcedLive_sound hcl hcL
      have := hS.2.2.1 c hcS
      omega
    · have hcS : c ∉ S := isForcedDead_sound hH hcl hcD
      have := dead_count_of_still hS hcS
      omega
  · rfl


/-- Check that `cl` forbids `(∀ p ∈ neg, p ∈ S) ∧ (∀ p ∈ pos, p ∉ S)`. -/
def matchesHypClause (cells : Array Cell) (pos neg : List Cell) (cl : Clause) : Bool :=
  pos.all (fun p => isForcedDead cells (fun _ => true) cl p) &&
  neg.all (fun p => isForcedLive cells cl p)

theorem matchesHypClause_sound {cells : Array Cell} {S : List Cell}
    {pos neg : List Cell} {cl : Clause}
    (hm : matchesHypClause cells pos neg cl = true)
    (hnot : ¬ ((∀ p ∈ neg, p ∈ S) ∧ (∀ p ∈ pos, p ∉ S))) :
    evalClause (assignOf cells S) cl = true := by
  cases hcl : evalClause (assignOf cells S) cl
  · exfalso
    unfold matchesHypClause at hm
    simp only [Bool.and_eq_true, List.all_eq_true] at hm
    apply hnot
    refine ⟨?_, ?_⟩
    · intro p hp
      exact isForcedLive_sound hcl (hm.2 p hp)
    · intro p hp
      exact isForcedDead_sound (H := fun _ => true) (fun _ _ => rfl) hcl (hm.1 p hp)
  · rfl

end B34S23
