/-!
# B34/S23 still lifes: definitions, the five known still lifes, and separation

Rule B34/S23: a dead cell is born iff it has 3 or 4 live Moore neighbours;
a live cell survives iff it has 2 or 3 live Moore neighbours.

A finite configuration `S` (a duplicate-free list of cells) is a still life iff
* every live cell has 2 or 3 live neighbours, and
* every dead cell has a number of live neighbours outside {3, 4}.
It suffices to check dead cells in the Moore halo of `S`, since every other dead
cell has 0 live neighbours.
-/

namespace B34S23

abbrev Cell := Int × Int

def nbhd8 (p : Cell) : List Cell :=
  [(p.1 - 1, p.2 - 1), (p.1, p.2 - 1), (p.1 + 1, p.2 - 1),
   (p.1 - 1, p.2),                     (p.1 + 1, p.2),
   (p.1 - 1, p.2 + 1), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)]

def count8 (S : List Cell) (p : Cell) : Nat :=
  ((nbhd8 p).filter (fun q => decide (q ∈ S))).length

/-- Closed Moore neighbourhood (including the cell itself). -/
def closeN (p : Cell) : List Cell := p :: nbhd8 p

def halo (S : List Cell) : List Cell := S.flatMap closeN

/-- King-adjacency, spelled out with linear inequalities. -/
def Near (p q : Cell) : Prop :=
  -1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ 1 ∧ -1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ 1 ∧ q ≠ p

theorem mem_nbhd8 {p q : Cell} : q ∈ nbhd8 p ↔ Near p q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨a, b⟩ := q
  simp only [nbhd8, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Near]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by omega, by omega, by omega, by omega, by simp <;> omega⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hx : a = x - 1 ∨ a = x ∨ a = x + 1 := by omega
    have hy : b = y - 1 ∨ b = y ∨ b = y + 1 := by omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · exact absurd rfl h5
    · simp
    · simp
    · simp
    · simp

theorem nbhd8_symm {p q : Cell} (h : q ∈ nbhd8 p) : p ∈ nbhd8 q := by
  rw [mem_nbhd8] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by omega, by omega, by omega, by omega, fun e => h5 e.symm⟩

/-- The B34/S23 still-life condition, checked on `S` and its halo. -/
def IsStillLife (S : List Cell) : Prop :=
  S ≠ [] ∧ S.Nodup ∧
  (∀ p ∈ S, count8 S p = 2 ∨ count8 S p = 3) ∧
  (∀ p ∈ halo S, p ∉ S → count8 S p ≤ 2 ∨ 5 ≤ count8 S p)

instance (S : List Cell) : Decidable (IsStillLife S) := by
  unfold IsStillLife; infer_instance

/-- Every dead cell (not just those in the halo) satisfies the dead-cell condition. -/
theorem dead_outside_halo (S : List Cell) (p : Cell) (hp : p ∉ halo S) : count8 S p = 0 := by
  unfold count8
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq]
  intro hqS
  apply hp
  unfold halo
  rw [List.mem_flatMap]
  refine ⟨q, hqS, ?_⟩
  unfold closeN
  rw [List.mem_cons]
  right
  exact nbhd8_symm hq

/-! ### The five known still lifes -/

def block : List Cell := [(0, 0), (1, 0), (0, 1), (1, 1)]

def boat : List Cell := [(0, 0), (1, 0), (0, 1), (2, 1), (1, 2)]

def ship : List Cell := [(0, 0), (1, 0), (0, 1), (2, 1), (1, 2), (2, 2)]

def beehive : List Cell := [(1, 0), (2, 0), (0, 1), (3, 1), (1, 2), (2, 2)]

def longship : List Cell :=
  [(0, 0), (1, 0), (0, 1), (2, 1), (1, 2), (3, 2), (2, 3), (3, 3)]

theorem block_still : IsStillLife block := by decide
theorem boat_still : IsStillLife boat := by decide
theorem ship_still : IsStillLife ship := by decide
theorem beehive_still : IsStillLife beehive := by decide
theorem longship_still : IsStillLife longship := by decide

/-! ### Some Life still lifes that are not still lifes in B34/S23 -/

def tub : List Cell := [(1, 0), (0, 1), (2, 1), (1, 2)]
def loaf : List Cell := [(1, 0), (2, 0), (0, 1), (3, 1), (1, 2), (3, 2), (2, 3)]
def pond : List Cell := [(1, 0), (2, 0), (0, 1), (3, 1), (0, 2), (3, 2), (1, 3), (2, 3)]
def longboat : List Cell := [(0, 0), (1, 0), (0, 1), (2, 1), (1, 2), (3, 2), (2, 3)]

theorem tub_not_still : ¬ IsStillLife tub := by decide
theorem loaf_not_still : ¬ IsStillLife loaf := by decide
theorem pond_not_still : ¬ IsStillLife pond := by decide
theorem longboat_not_still : ¬ IsStillLife longboat := by decide

/-! ### Well-separated unions of still lifes are still lifes -/

/-- Two cells are `Far` if their Chebyshev distance is at least 3. -/
def Far (a b : Cell) : Prop :=
  3 ≤ b.1 - a.1 ∨ 3 ≤ a.1 - b.1 ∨ 3 ≤ b.2 - a.2 ∨ 3 ≤ a.2 - b.2

instance (a b : Cell) : Decidable (Far a b) := by unfold Far; infer_instance

/-- `S` and `T` are well separated if every cell of `S` is `Far` from every cell of `T`. -/
def Separated (S T : List Cell) : Prop := ∀ a ∈ S, ∀ b ∈ T, Far a b

instance (S T : List Cell) : Decidable (Separated S T) := by unfold Separated; infer_instance

theorem far_symm {a b : Cell} (h : Far a b) : Far b a := by
  unfold Far at *; omega

/-- A cell king-adjacent to (or equal to) `a` and to `b` forces `a` and `b` to be close. -/
theorem not_far_of_close {p a b : Cell} (ha : a = p ∨ a ∈ nbhd8 p) (hb : b = p ∨ b ∈ nbhd8 p) :
    ¬ Far a b := by
  intro hf
  have key : ∀ c : Cell, c = p ∨ c ∈ nbhd8 p →
      -1 ≤ c.1 - p.1 ∧ c.1 - p.1 ≤ 1 ∧ -1 ≤ c.2 - p.2 ∧ c.2 - p.2 ≤ 1 := by
    intro c hc
    rcases hc with rfl | hc
    · exact ⟨by omega, by omega, by omega, by omega⟩
    · have := (mem_nbhd8).mp hc
      unfold Near at this
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  have h1 := key a ha
  have h2 := key b hb
  unfold Far at hf
  omega

theorem count8_append (S T : List Cell) (p : Cell) :
    count8 (S ++ T) p =
      ((nbhd8 p).filter (fun q => decide (q ∈ S ∨ q ∈ T))).length := by
  unfold count8
  congr 2
  funext q
  simp [List.mem_append]

theorem filter_or_split (L S T : List Cell) (h : ∀ q ∈ L, ¬ (q ∈ S ∧ q ∈ T)) :
    (L.filter (fun q => decide (q ∈ S ∨ q ∈ T))).length =
      (L.filter (fun q => decide (q ∈ S))).length + (L.filter (fun q => decide (q ∈ T))).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have ha := h a List.mem_cons_self
    by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp_all <;> omega

/-- If `S` and `T` are well separated, no cell sees live cells of both. -/
theorem nbhd_disjoint {S T : List Cell} (hsep : Separated S T) (p : Cell) :
    ∀ q ∈ nbhd8 p, ¬ (q ∈ S ∧ q ∈ T) := by
  intro q hq ⟨hqS, hqT⟩
  exact not_far_of_close (p := q) (a := q) (b := q) (Or.inl rfl) (Or.inl rfl)
    (hsep q hqS q hqT)

theorem count8_append_of_separated {S T : List Cell} (hsep : Separated S T) (p : Cell) :
    count8 (S ++ T) p = count8 S p + count8 T p := by
  rw [count8_append]
  exact filter_or_split _ _ _ (nbhd_disjoint hsep p)

/-- A live cell of `S` sees no live cell of a well-separated `T`. -/
theorem count8_zero_of_mem_left {S T : List Cell} (hsep : Separated S T) {p : Cell} (hp : p ∈ S) :
    count8 T p = 0 := by
  unfold count8
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq]
  intro hqT
  exact not_far_of_close (p := p) (a := p) (b := q) (Or.inl rfl) (Or.inr hq)
    (hsep p hp q hqT)

theorem count8_zero_of_mem_right {S T : List Cell} (hsep : Separated S T) {p : Cell} (hp : p ∈ T) :
    count8 S p = 0 := by
  apply count8_zero_of_mem_left (S := T) (T := S) ?_ hp
  intro a ha b hb
  exact far_symm (hsep b hb a ha)

/-- If a cell sees a live cell of `S`, it sees no live cell of a well-separated `T`. -/
theorem count8_zero_of_sees_left {S T : List Cell} (hsep : Separated S T) {p : Cell}
    (h : 1 ≤ count8 S p) : count8 T p = 0 := by
  unfold count8 at h ⊢
  obtain ⟨q, hq⟩ : ∃ q, q ∈ (nbhd8 p).filter (fun q => decide (q ∈ S)) := by
    cases hf : (nbhd8 p).filter (fun q => decide (q ∈ S)) with
    | nil => rw [hf] at h; simp at h
    | cons q t => exact ⟨q, List.mem_cons_self⟩
  rw [List.mem_filter] at hq
  have hqn : q ∈ nbhd8 p := hq.1
  have hqS : q ∈ S := of_decide_eq_true hq.2
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro r hr
  simp only [decide_eq_true_eq]
  intro hrT
  exact not_far_of_close (p := p) (a := q) (b := r) (Or.inr hqn) (Or.inr hr)
    (hsep q hqS r hrT)

theorem nodup_append_of_separated {S T : List Cell} (hS : S.Nodup) (hT : T.Nodup)
    (hsep : Separated S T) : (S ++ T).Nodup := by
  rw [List.nodup_append]
  refine ⟨hS, hT, ?_⟩
  intro a ha b hb he
  subst he
  exact not_far_of_close (p := a) (a := a) (b := a) (Or.inl rfl) (Or.inl rfl) (hsep a ha a hb)

/-- **Separation theorem.** The union of two well-separated B34/S23 still lifes is a still life.
Consequently there are infinitely many finite B34/S23 still lifes (e.g. arbitrarily many
well-separated blocks), so "only 5 still lifes" must mean 5 *strict* (here: 8-connected)
still lifes up to symmetry. -/
theorem still_append_of_separated {S T : List Cell} (hS : IsStillLife S) (hT : IsStillLife T)
    (hsep : Separated S T) : IsStillLife (S ++ T) := by
  obtain ⟨hSne, hSnd, hSlive, hSdead⟩ := hS
  obtain ⟨hTne, hTnd, hTlive, hTdead⟩ := hT
  refine ⟨?_, nodup_append_of_separated hSnd hTnd hsep, ?_, ?_⟩
  · intro h; cases S with
    | nil => exact hSne rfl
    | cons a t => simp at h
  · intro p hp
    rw [List.mem_append] at hp
    rw [count8_append_of_separated hsep]
    rcases hp with hp | hp
    · have := hSlive p hp; rw [count8_zero_of_mem_left hsep hp]; omega
    · have hsep' : Separated T S := fun a ha b hb => far_symm (hsep b hb a ha)
      have := hTlive p hp; rw [count8_zero_of_mem_right hsep hp]; omega
  · intro p hp hpn
    rw [List.mem_append] at hpn
    obtain ⟨hpn1, hpn2⟩ := not_or.mp hpn
    -- p is in the halo of S ++ T, hence in halo of S or halo of T
    unfold halo at hp
    rw [List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    rw [List.mem_append] at hq
    rw [count8_append_of_separated hsep]
    have hclose : p = q ∨ p ∈ nbhd8 q := by
      unfold closeN at hpq; rwa [List.mem_cons] at hpq
    rcases hq with hq | hq
    · -- q ∈ S: p sees q, so count8 S p ≥ 1 and count8 T p = 0
      have hpos : 1 ≤ count8 S p := by
        by_cases hpS : p ∈ S
        · exact absurd hpS hpn1
        · -- p ≠ q? if p = q then p ∈ S
          have hpq' : p ∈ nbhd8 q := by
            rcases hclose with rfl | h
            · exact absurd hq hpS
            · exact h
          have hqp : q ∈ nbhd8 p := nbhd8_symm hpq'
          unfold count8
          cases hf : (nbhd8 p).filter (fun r => decide (r ∈ S)) with
          | nil =>
            exfalso
            have := List.filter_eq_nil_iff.mp hf q hqp
            simp [hq] at this
          | cons _ _ => simp
      have hz := count8_zero_of_sees_left hsep hpos
      rw [hz]
      have hdead := hSdead p (by
        unfold halo; rw [List.mem_flatMap]; exact ⟨q, hq, hpq⟩) hpn1
      omega
    · have hsep' : Separated T S := fun a ha b hb => far_symm (hsep b hb a ha)
      have hpos : 1 ≤ count8 T p := by
        by_cases hpT : p ∈ T
        · exact absurd hpT hpn2
        · have hpq' : p ∈ nbhd8 q := by
            rcases hclose with rfl | h
            · exact absurd hq hpT
            · exact h
          have hqp : q ∈ nbhd8 p := nbhd8_symm hpq'
          unfold count8
          cases hf : (nbhd8 p).filter (fun r => decide (r ∈ T)) with
          | nil =>
            exfalso
            have := List.filter_eq_nil_iff.mp hf q hqp
            simp [hq] at this
          | cons _ _ => simp
      have hz := count8_zero_of_sees_left hsep' hpos
      rw [hz]
      have hdead := hTdead p (by
        unfold halo; rw [List.mem_flatMap]; exact ⟨q, hq, hpq⟩) hpn2
      omega


/-! ### Boundary lemma: no three consecutive live cells on an extremal row -/

theorem nodup_nbhd8 (p : Cell) : (nbhd8 p).Nodup := by
  obtain ⟨x, y⟩ := p
  simp [nbhd8, Prod.mk.injEq]
  omega

theorem count8_ge_three_of_three {S : List Cell} {p a b c : Cell}
    (ha : a ∈ nbhd8 p) (hb : b ∈ nbhd8 p) (hc : c ∈ nbhd8 p)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) : 3 ≤ count8 S p := by
  unfold count8
  have hsub : ∀ q ∈ [a, b, c], q ∈ (nbhd8 p).filter (fun q => decide (q ∈ S)) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [List.mem_filter]
    rcases hq with rfl | rfl | rfl
    · exact ⟨ha, by simpa using haS⟩
    · exact ⟨hb, by simpa using hbS⟩
    · exact ⟨hc, by simpa using hcS⟩
  have hnd : [a, b, c].Nodup := by simp [hab, hac, hbc]
  have := hnd.length_le_of_subset hsub
  simpa using this

theorem below_mem (x y : Int) :
    (x - 1, y) ∈ nbhd8 (x, y + 1) ∧ (x, y) ∈ nbhd8 (x, y + 1) ∧
      (x + 1, y) ∈ nbhd8 (x, y + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [mem_nbhd8] <;> exact ⟨by simp <;> omega, by simp <;> omega, by simp <;> omega, by simp <;> omega, by simp <;> omega⟩

/-- **Top-row lemma.** If no live cell of the still life `S` lies strictly above row `y`,
then no three horizontally consecutive cells of row `y` are all live. -/
theorem no_three_on_top_row {S : List Cell} (hS : IsStillLife S) (y : Int)
    (htop : ∀ q ∈ S, q.2 ≤ y) (x : Int)
    (h1 : (x - 1, y) ∈ S) (h2 : (x, y) ∈ S) (h3 : (x + 1, y) ∈ S) : False := by
  obtain ⟨-, -, -, hdead⟩ := hS
  let p : Cell := (x, y + 1)
  have hpS : p ∉ S := by
    intro h
    have := htop p h
    simp [p] at this
    omega
  obtain ⟨ea, eb, ec⟩ := below_mem x y
  have hge : 3 ≤ count8 S p :=
    count8_ge_three_of_three (p := p) ea eb ec (by simp; omega) (by simp; omega) (by simp; omega)
      h1 h2 h3
  have hle : count8 S p ≤ 3 := by
    unfold count8
    have hsub : ∀ q ∈ (nbhd8 p).filter (fun q => decide (q ∈ S)),
        q ∈ [(x - 1, y), (x, y), (x + 1, y)] := by
      intro q hq
      rw [List.mem_filter] at hq
      have hqS : q ∈ S := of_decide_eq_true hq.2
      have hn := (mem_nbhd8).mp hq.1
      unfold Near at hn
      have hy := htop q hqS
      simp only [p] at hn
      obtain ⟨qx, qy⟩ := q
      simp only at hn hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      omega
    have hnd : ((nbhd8 p).filter (fun q => decide (q ∈ S))).Nodup :=
      (nodup_nbhd8 p).filter _
    have := hnd.length_le_of_subset hsub
    simpa using this
  have hph : p ∈ halo S := by
    unfold halo; rw [List.mem_flatMap]
    refine ⟨(x, y), h2, ?_⟩
    unfold closeN; rw [List.mem_cons]
    right
    exact nbhd8_symm eb
  have := hdead p hph hpS
  omega

end B34S23
