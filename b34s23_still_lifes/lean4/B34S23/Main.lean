import B34S23.CertCorner

/-!
# Arbitrary-Size Classification of Finite 8-Connected B34/S23 Still Lifes

We prove that every finite 8-connected still life in Life-like rule B34/S23
is a translate and D4-symmetry of one of the five known still lifes:
`block`, `boat`, `ship`, `beehive`, or `longship`.
-/

namespace B34S23
open CertWave CertCorner

/-! ### Translations, D4 symmetries, and set equality -/

def shiftCell (v p : Cell) : Cell := (p.1 + v.1, p.2 + v.2)

def shift (v : Cell) (S : List Cell) : List Cell := S.map (shiftCell v)

/-- The 8 symmetries of the square (D4): 4 rotations followed by 4 reflections. -/
def sym (f : Fin 8) (p : Cell) : Cell :=
  match f.1 with
  | 0 => (p.1, p.2)
  | 1 => (-p.2, p.1)
  | 2 => (-p.1, -p.2)
  | 3 => (p.2, -p.1)
  | 4 => (-p.1, p.2)
  | 5 => (p.2, p.1)
  | 6 => (p.1, -p.2)
  | _ => (-p.2, -p.1)

def SameSet (S T : List Cell) : Prop := ∀ p, p ∈ S ↔ p ∈ T

/-- The five canonical B34/S23 still lifes. -/
def known5 : List (List Cell) := [block, boat, ship, beehive, longship]

/-- `S` is a translate and D4-symmetry of one of the five known still lifes. -/
def IsKnownStillLife (S : List Cell) : Prop :=
  ∃ base ∈ known5, ∃ (f : Fin 8) (v : Cell), SameSet S (shift v (base.map (sym f)))

/-! ### 8-connectivity (Moore / king-graph connectivity) -/

inductive Reach8 (S : List Cell) : Cell → Cell → Prop where
  | refl {p} : p ∈ S → Reach8 S p p
  | step {p q r} : Reach8 S p q → r ∈ S → r ∈ nbhd8 q → Reach8 S p r

/-- `S` is 8-connected if any two live cells are joined by a path of king-moves inside `S`. -/
def Connected8 (S : List Cell) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Reach8 S p q

theorem reach8_isolated {S C : List Cell}
    (hiso : ∀ c ∈ C, ∀ q ∈ nbhd8 c, q ∈ S → q ∈ C)
    {p q : Cell} (hr : Reach8 S p q) (hp : p ∈ C) : q ∈ C := by
  induction hr with
  | refl _ => exact hp
  | step _ hrS hrn ih => exact hiso _ ih _ hrn hrS

theorem connected8_eq_of_isolated {S C : List Cell}
    (hconn : Connected8 S) (hsub : ∀ p ∈ C, p ∈ S)
    (hne : C ≠ [])
    (hiso : ∀ c ∈ C, ∀ q ∈ nbhd8 c, q ∈ S → q ∈ C) :
    SameSet S C := by
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 ∈ C := by
    cases C with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨a, List.mem_cons_self⟩
  intro p
  constructor
  · intro hpS
    exact reach8_isolated hiso (hconn c0 (hsub c0 hc0) p hpS) hc0
  · exact hsub p

/-! ### Translation invariance of `IsStillLife` -/

theorem shiftCell_neg (v p : Cell) : shiftCell (-v.1, -v.2) (shiftCell v p) = p := by
  unfold shiftCell; ext <;> dsimp <;> omega

theorem shiftCell_add (u v p : Cell) : shiftCell u (shiftCell v p) = shiftCell (u.1 + v.1, u.2 + v.2) p := by
  unfold shiftCell; ext <;> dsimp <;> omega

theorem shiftCell_inj (v : Cell) : Function.Injective (shiftCell v) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold shiftCell at h1 h2
  dsimp at h1 h2
  ext <;> omega

theorem mem_shift {v p : Cell} {S : List Cell} :
    p ∈ shift v S ↔ shiftCell (-v.1, -v.2) p ∈ S := by
  unfold shift
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [shiftCell_neg]
    exact hq
  · intro h
    exact ⟨shiftCell (-v.1, -v.2) p, h, by unfold shiftCell; ext <;> dsimp <;> omega⟩

theorem mem_shift_self {v p : Cell} {S : List Cell} :
    shiftCell v p ∈ shift v S ↔ p ∈ S := by
  rw [mem_shift, shiftCell_neg]

theorem nbhd8_shift (v p : Cell) :
    nbhd8 (shiftCell v p) = (nbhd8 p).map (shiftCell v) := by
  obtain ⟨vx, vy⟩ := v
  obtain ⟨x, y⟩ := p
  simp only [nbhd8, shiftCell, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
  refine ⟨⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
          by omega, by omega,
          ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩⟩

theorem count8_shift (v : Cell) (S : List Cell) (p : Cell) :
    count8 (shift v S) (shiftCell v p) = count8 S p := by
  unfold count8
  rw [nbhd8_shift, List.filter_map, List.length_map]
  congr 2
  funext q
  simp only [Function.comp_apply, mem_shift_self]

theorem closeN_shift (v p : Cell) :
    closeN (shiftCell v p) = (closeN p).map (shiftCell v) := by
  unfold closeN
  rw [List.map_cons, nbhd8_shift]

theorem mem_halo_shift {v p : Cell} {S : List Cell} :
    p ∈ halo (shift v S) ↔ shiftCell (-v.1, -v.2) p ∈ halo S := by
  unfold halo shift
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨q, hqS, rfl⟩, hp⟩
    rw [closeN_shift, List.mem_map] at hp
    rcases hp with ⟨r, hr, rfl⟩
    rw [shiftCell_neg]
    exact ⟨q, hqS, hr⟩
  · rintro ⟨q, hqS, hr⟩
    refine ⟨shiftCell v q, ⟨q, hqS, rfl⟩, ?_⟩
    rw [closeN_shift, List.mem_map]
    exact ⟨shiftCell (-v.1, -v.2) p, hr, by unfold shiftCell; ext <;> dsimp <;> omega⟩

theorem isStillLife_shift (v : Cell) {S : List Cell} (hS : IsStillLife S) :
    IsStillLife (shift v S) := by
  obtain ⟨hne, hnd, hlive, hdead⟩ := hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply hne
    unfold shift at h
    exact List.map_eq_nil_iff.mp h
  · exact List.pairwise_map.mpr (hnd.imp (fun hne heq => hne (shiftCell_inj v heq)))
  · intro p hp
    rw [mem_shift] at hp
    have heq : p = shiftCell v (shiftCell (-v.1, -v.2) p) := by
      unfold shiftCell; ext <;> dsimp <;> omega
    rw [heq, count8_shift]
    exact hlive _ hp
  · intro p hph hpnot
    rw [mem_halo_shift] at hph
    rw [mem_shift] at hpnot
    have heq : p = shiftCell v (shiftCell (-v.1, -v.2) p) := by
      unfold shiftCell; ext <;> dsimp <;> omega
    rw [heq, count8_shift]
    exact hdead _ hph hpnot

/-! ### Topmost-leftmost cell and maximum x-coordinate of a finite list -/

def LexLe (a b : Cell) : Prop := a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)

theorem lexLe_refl (a : Cell) : LexLe a a := Or.inr ⟨rfl, Int.le_refl _⟩

theorem lexLe_trans {a b c : Cell} (hab : LexLe a b) (hbc : LexLe b c) : LexLe a c := by
  unfold LexLe at *; omega

theorem lexLe_total (a b : Cell) : LexLe a b ∨ LexLe b a := by
  unfold LexLe; omega

theorem exists_min_lex : ∀ {S : List Cell}, S ≠ [] → ∃ c ∈ S, ∀ p ∈ S, LexLe c p
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun p hp => by
      simp only [List.mem_singleton] at hp; rw [hp]; exact lexLe_refl a⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_lex (S := b :: t) (List.cons_ne_nil _ _)
    rcases lexLe_total a m with ham | hma
    · refine ⟨a, List.mem_cons_self, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact lexLe_refl p
      · exact lexLe_trans ham (hmin p hp')
    · refine ⟨m, List.mem_cons_of_mem a hm, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hma
      · exact hmin p hp'

def maxX : List Cell → Int
  | [] => 0
  | p :: t => max p.1 (maxX t)

theorem le_maxX : ∀ {S : List Cell} {p : Cell}, p ∈ S → p.1 ≤ maxX S
  | [], _, h => nomatch h
  | a :: t, p, h => by
    simp only [maxX]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Int.le_max_left _ _
    · exact Int.le_trans (le_maxX ht) (Int.le_max_right _ _)

/-! ### Wave propagation contradicts finiteness -/

theorem mem_shift_horiz (S : List Cell) (k x y : Int) :
    (x, y) ∈ shift (-k, 0) S ↔ (x + k, y) ∈ S := by
  rw [mem_shift]
  have heq : shiftCell (-(-k), -(0 : Int)) (x, y) = (x + k, y) := by
    unfold shiftCell; ext <;> dsimp <;> omega
  rw [heq]

theorem wave_step {S : List Cell} (hS : IsStillLife S)
    (hy : ∀ p ∈ S, 0 ≤ p.2) (k : Int) (hw : Wave S k) : Wave S (k + 5) := by
  have hS' : IsStillLife (shift (-k, 0) S) := isStillLife_shift (-k, 0) hS
  have hy' : ∀ p ∈ shift (-k, 0) S, 0 ≤ p.2 := by
    intro p hp
    rw [mem_shift] at hp
    have := hy _ hp
    unfold shiftCell at this
    dsimp at this
    omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hw
  have hw0 : Wave (shift (-k, 0) S) 0 := by
    unfold Wave
    simp only [mem_shift_horiz]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · have : (0 + 1 + k, (4 : Int)) = (k + 1, 4) := by ext <;> dsimp <;> omega
      rw [this]; exact h4
    · have : (0 + 1 + k, (5 : Int)) = (k + 1, 5) := by ext <;> dsimp <;> omega
      rw [this]; exact h5
    · have : (0 + 3 + k, (6 : Int)) = (k + 3, 6) := by ext <;> dsimp <;> omega
      rw [this]; exact h6
  have hw5 := wave_step_zero hS' hy' hw0
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := hw5
  simp only [mem_shift_horiz] at g0 g1 g2 g3 g4 g5 g6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (k + 5, (0 : Int)) = (5 + k, 0) := by ext <;> dsimp <;> omega
    rw [this]; exact g0
  · have : (k + 5, (1 : Int)) = (5 + k, 1) := by ext <;> dsimp <;> omega
    rw [this]; exact g1
  · have : (k + 5, (2 : Int)) = (5 + k, 2) := by ext <;> dsimp <;> omega
    rw [this]; exact g2
  · have : (k + 5, (3 : Int)) = (5 + k, 3) := by ext <;> dsimp <;> omega
    rw [this]; exact g3
  · have : (k + 5 + 1, (4 : Int)) = (5 + 1 + k, 4) := by ext <;> dsimp <;> omega
    rw [this]; exact g4
  · have : (k + 5 + 1, (5 : Int)) = (5 + 1 + k, 5) := by ext <;> dsimp <;> omega
    rw [this]; exact g5
  · have : (k + 5 + 3, (6 : Int)) = (5 + 3 + k, 6) := by ext <;> dsimp <;> omega
    rw [this]; exact g6

theorem wave_iter {S : List Cell} (hS : IsStillLife S)
    (hy : ∀ p ∈ S, 0 ≤ p.2) (hw0 : Wave S 0) :
    ∀ n : Nat, Wave S (5 * (n : Int))
  | 0 => by simpa using hw0
  | n + 1 => by
    have ih := wave_iter hS hy hw0 n
    have hstep := wave_step hS hy (5 * (n : Int)) ih
    have heq : (5 : Int) * ((n + 1 : Nat) : Int) = 5 * (n : Int) + 5 := by omega
    rw [heq]
    exact hstep

theorem not_wave_zero {S : List Cell} (hS : IsStillLife S)
    (hy : ∀ p ∈ S, 0 ≤ p.2) : ¬ Wave S 0 := by
  intro hw0
  let n : Nat := (maxX S).toNat + 1
  have hmem : (5 * (n : Int), 0) ∈ S := (wave_iter hS hy hw0 n).1
  have hle : 5 * (n : Int) ≤ maxX S := le_maxX hmem
  omega

/-! ### Verification of the 11 known corner placements (pure kernel `decide`) -/

def known11HaloClosed : Bool :=
  known11.all fun (comp, h) =>
    !comp.isEmpty &&
    comp.all fun c =>
      (nbhd8 c).all fun q =>
        decide (q ∈ comp) || decide (q ∈ h) || !hpCorner q

theorem known11HaloClosed_true : known11HaloClosed = true := by decide

/-- Explicit `(base, f, v)` witness for each of the 11 entries of `known11`. -/
def known11Witnesses : List (List Cell × Fin 8 × Cell) := [
  (block,    ⟨0, by decide⟩, (0, 0)),
  (boat,     ⟨0, by decide⟩, (0, 0)),
  (boat,     ⟨1, by decide⟩, (1, 0)),
  (boat,     ⟨3, by decide⟩, (-1, 2)),
  (boat,     ⟨2, by decide⟩, (1, 2)),
  (ship,     ⟨0, by decide⟩, (0, 0)),
  (ship,     ⟨1, by decide⟩, (1, 0)),
  (beehive,  ⟨0, by decide⟩, (-1, 0)),
  (beehive,  ⟨1, by decide⟩, (1, 0)),
  (longship, ⟨0, by decide⟩, (0, 0)),
  (longship, ⟨1, by decide⟩, (1, 0))
]

def sameSetBool (A B : List Cell) : Bool :=
  A.all (fun p => decide (p ∈ B)) && B.all (fun p => decide (p ∈ A))

theorem sameSet_of_bool {A B : List Cell} (h : sameSetBool A B = true) : SameSet A B := by
  unfold sameSetBool at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  intro p
  constructor
  · intro hp; exact of_decide_eq_true (h.1 p hp)
  · intro hp; exact of_decide_eq_true (h.2 p hp)

def known11MatchesWitnesses : Bool :=
  (known11.zip known11Witnesses).all fun ((comp, _), (base, f, v)) =>
    decide (base ∈ known5) && sameSetBool comp (shift v (base.map (sym f)))

theorem known11MatchesWitnesses_true : known11MatchesWitnesses = true := by decide

theorem known11_is_known {comp h : List Cell} (hmem : (comp, h) ∈ known11) :
    IsKnownStillLife comp := by
  have hall := List.all_eq_true.mp known11MatchesWitnesses_true
  have hlen : known11.length = known11Witnesses.length := rfl
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hi' : i < (known11.zip known11Witnesses).length := by
    rw [List.length_zip, hlen, Nat.min_self]; exact hi
  have hi2 : i < known11Witnesses.length := by omega
  have hmemz : ((comp, h), known11Witnesses[i]'hi2) ∈ known11.zip known11Witnesses := by
    have hz : (known11.zip known11Witnesses)[i]'hi' = (known11[i]'hi, known11Witnesses[i]'hi2) := List.getElem_zip
    rw [heq] at hz
    rw [← hz]
    exact List.getElem_mem hi'
  have hok := hall _ hmemz
  rcases hwt : known11Witnesses[i]'hi2 with ⟨base, f, v⟩
  rw [hwt] at hok
  dsimp at hok
  rw [Bool.and_eq_true] at hok
  exact ⟨base, of_decide_eq_true hok.1, f, v, sameSet_of_bool hok.2⟩

theorem known11_isolated {S comp h : List Cell}
    (hmem : (comp, h) ∈ known11)
    (hm : MatchesKnown S comp h)
    (hH : ∀ p ∈ S, 0 < p.2 ∨ (p.2 = 0 ∧ 0 ≤ p.1)) :
    comp ≠ [] ∧ (∀ c ∈ comp, ∀ q ∈ nbhd8 c, q ∈ S → q ∈ comp) := by
  have hall := List.all_eq_true.mp known11HaloClosed_true _ hmem
  dsimp at hall
  rw [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hall
  refine ⟨?_, ?_⟩
  · intro hemp; subst hemp; simp at hall
  · intro c hc q hqn hqS
    have hq := List.all_eq_true.mp (hall.2 c hc) q hqn
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hq
    rcases hq with (hqc | hqh) | hqout
    · exact hqc
    · exact absurd hqS (hm.2 q hqh)
    · have htr : hpCorner q = true := decide_eq_true (hH q hqS)
      rw [htr] at hqout
      exact nomatch hqout

/-! ### Main Arbitrary-Size Classification Theorems -/

/-- Every finite B34/S23 still life contains a nonempty 8-isolated component
    which is a translate and D4-symmetry of one of `{block, boat, ship, beehive, longship}`. -/
theorem exists_isolated_known_component {S : List Cell} (hS : IsStillLife S) :
    ∃ C : List Cell, C ≠ [] ∧ (∀ p ∈ C, p ∈ S) ∧
      (∀ c ∈ C, ∀ q ∈ nbhd8 c, q ∈ S → q ∈ C) ∧
      IsKnownStillLife C := by
  obtain ⟨c0, hc0, hmin⟩ := exists_min_lex hS.1
  let v : Cell := (-c0.1, -c0.2)
  let T : List Cell := shift v S
  have hT : IsStillLife T := isStillLife_shift v hS
  have h0 : (0, 0) ∈ T := by
    rw [mem_shift]
    have heq : shiftCell (-v.1, -v.2) (0, 0) = c0 := by
      unfold v shiftCell; ext <;> dsimp <;> omega
    rw [heq]
    exact hc0
  have hH : ∀ p ∈ T, 0 < p.2 ∨ (p.2 = 0 ∧ 0 ≤ p.1) := by
    intro p hp
    rw [mem_shift] at hp
    have := hmin _ hp
    unfold LexLe v shiftCell at this
    dsimp at this
    omega
  have hy : ∀ p ∈ T, 0 ≤ p.2 := fun p hp => by
    rcases hH p hp with h | ⟨h, _⟩ <;> omega
  have hdic := top_corner_dichotomy hT h0 hH
  have hkn : ∃ entry ∈ known11, MatchesKnown T entry.1 entry.2 := by
    rcases hdic with h | hw
    · exact h
    · exact absurd hw (not_wave_zero hT hy)
  obtain ⟨⟨comp, h⟩, hmem, hm⟩ := hkn
  obtain ⟨hne, hiso⟩ := known11_isolated hmem hm hH
  obtain ⟨base, hb, f, u, hsame⟩ := known11_is_known hmem
  let C : List Cell := shift c0 comp
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro hemp
    apply hne
    unfold C shift at hemp
    exact List.map_eq_nil_iff.mp hemp
  · intro p hp
    unfold C at hp
    rw [mem_shift] at hp
    have hpT : shiftCell (-c0.1, -c0.2) p ∈ T := hm.1 _ hp
    rw [mem_shift] at hpT
    have heq : shiftCell (-v.1, -v.2) (shiftCell (-c0.1, -c0.2) p) = p := by
      unfold v shiftCell; ext <;> dsimp <;> omega
    rw [heq] at hpT
    exact hpT
  · intro c hc q hqn hqS
    unfold C at hc ⊢
    rw [mem_shift] at hc ⊢
    have hqn' : shiftCell (-c0.1, -c0.2) q ∈ nbhd8 (shiftCell (-c0.1, -c0.2) c) := by
      rw [nbhd8_shift, List.mem_map]
      exact ⟨q, hqn, rfl⟩
    have hqT : shiftCell (-c0.1, -c0.2) q ∈ T := by
      rw [mem_shift]
      have heq : shiftCell (-v.1, -v.2) (shiftCell (-c0.1, -c0.2) q) = q := by
        unfold v shiftCell; ext <;> dsimp <;> omega
      rw [heq]
      exact hqS
    exact hiso _ hc _ hqn' hqT
  · refine ⟨base, hb, f, (c0.1 + u.1, c0.2 + u.2), ?_⟩
    intro p
    unfold C
    rw [mem_shift, hsame, mem_shift, mem_shift]
    have heq : shiftCell (-u.1, -u.2) (shiftCell (-c0.1, -c0.2) p) =
        shiftCell (-(c0.1 + u.1), -(c0.2 + u.2)) p := by
      unfold shiftCell; ext <;> dsimp <;> omega
    rw [heq]

/-- **Main Theorem (Arbitrary-Size B34/S23 Still-Life Classification):**
    Every finite 8-connected B34/S23 still life is a translate and D4-symmetry
    of one of the five known still lifes: `block`, `boat`, `ship`, `beehive`,
    or `longship`. -/
theorem b34s23_still_life_classification {S : List Cell}
    (hS : IsStillLife S) (hconn : Connected8 S) :
    IsKnownStillLife S := by
  obtain ⟨C, hne, hsub, hiso, base, hb, f, v, hsame⟩ := exists_isolated_known_component hS
  have hSC : SameSet S C := connected8_eq_of_isolated hconn hsub hne hiso
  exact ⟨base, hb, f, v, fun p => (hSC p).trans (hsame p)⟩

end B34S23
