namespace PopGrowth

abbrev Cell := Int × Int

def nbhd3 (p : Cell) : List Cell :=
  [(p.1 - 1, p.2 - 1), (p.1, p.2 - 1), (p.1 + 1, p.2 - 1),
   (p.1 - 1, p.2),     (p.1, p.2),     (p.1 + 1, p.2),
   (p.1 - 1, p.2 + 1), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)]

def nbhd8 (p : Cell) : List Cell :=
  [(p.1 - 1, p.2 - 1), (p.1, p.2 - 1), (p.1 + 1, p.2 - 1),
   (p.1 - 1, p.2),                     (p.1 + 1, p.2),
   (p.1 - 1, p.2 + 1), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)]

def count3 (S : List Cell) (p : Cell) : Nat :=
  ((nbhd3 p).filter (fun q => decide (q ∈ S))).length

def count8 (S : List Cell) (p : Cell) : Nat :=
  ((nbhd8 p).filter (fun q => decide (q ∈ S))).length

def aliveNext (S : List Cell) (p : Cell) : Bool :=
  let n := count8 S p
  n == 3 || (decide (p ∈ S) && n == 2)

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ t then dedup t else a :: dedup t

theorem mem_dedup {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    simp only [dedup]
    split
    · next h =>
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact h
        · exact hx
    · simp only [List.mem_cons, ih]

theorem dedup_nodup {α : Type} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    simp only [dedup]
    split
    · exact ih
    · next h =>
      rw [List.nodup_cons]
      exact ⟨fun hmem => h ((mem_dedup t a).mp hmem), ih⟩

def step (S : List Cell) : List Cell :=
  (dedup (S.flatMap nbhd3)).filter (aliveNext S)

-- General Nodup / List helpers (no Mathlib needed)
theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p h

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (by simp)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have hlen : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem nodup_length_eq_of_iff {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length := by
  have hle1 := nodup_length_le_of_subset h1 (fun x hx => (hiff x).mp hx)
  have hle2 := nodup_length_le_of_subset h2 (fun x hx => (hiff x).mpr hx)
  omega

theorem mem_nbhd3_iff (p q : Cell) :
    q ∈ nbhd3 p ↔ (p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1) ∧ (p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1) := by
  simp only [nbhd3, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hx : q.1 = p.1 - 1 ∨ q.1 = p.1 ∨ q.1 = p.1 + 1 := by omega
    have hy : q.2 = p.2 - 1 ∨ q.2 = p.2 ∨ q.2 = p.2 + 1 := by omega
    rcases p with ⟨px, py⟩
    rcases q with ⟨qx, qy⟩
    simp only at hx hy
    rcases hy with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> simp

theorem mem_nbhd3_symm (p q : Cell) : q ∈ nbhd3 p ↔ p ∈ nbhd3 q := by
  rw [mem_nbhd3_iff, mem_nbhd3_iff]
  omega

theorem mem_nbhd3_self (p : Cell) : p ∈ nbhd3 p := by
  rw [mem_nbhd3_iff]; omega

theorem nbhd3_nodup (p : Cell) : (nbhd3 p).Nodup := by
  have h0 : ([(-1, -1), (0, -1), (1, -1), (-1, 0), (0, 0), (1, 0), (-1, 1), (0, 1), (1, 1)] : List Cell).Nodup := by
    decide
  have hmap : nbhd3 p = ([(-1, -1), (0, -1), (1, -1), (-1, 0), (0, 0), (1, 0), (-1, 1), (0, 1), (1, 1)] : List Cell).map
      (fun d => (p.1 + d.1, p.2 + d.2)) := by
    simp [nbhd3, Int.sub_eq_add_neg]
  rw [hmap]
  apply List.Pairwise.map _ _ h0
  intro a b hab heq
  apply hab
  have h1 := (Prod.mk.inj heq).1
  have h2 := (Prod.mk.inj heq).2
  ext <;> omega

theorem nbhd8_nodup (p : Cell) : (nbhd8 p).Nodup := by
  have h0 : ([(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)] : List Cell).Nodup := by
    decide
  have hmap : nbhd8 p = ([(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)] : List Cell).map
      (fun d => (p.1 + d.1, p.2 + d.2)) := by
    simp [nbhd8, Int.sub_eq_add_neg]
  rw [hmap]
  apply List.Pairwise.map _ _ h0
  intro a b hab heq
  apply hab
  have h1 := (Prod.mk.inj heq).1
  have h2 := (Prod.mk.inj heq).2
  ext <;> omega

theorem nbhd3_length (p : Cell) : (nbhd3 p).length = 9 := rfl

theorem count3_eq_count8_add (S : List Cell) (p : Cell) :
    count3 S p = count8 S p + if p ∈ S then 1 else 0 := by
  rcases p with ⟨x, y⟩
  unfold count3 count8 nbhd3 nbhd8
  have hlen : ∀ (a : Cell) (l : List Cell),
      ((a :: l).filter (fun q => decide (q ∈ S))).length =
      (if a ∈ S then 1 else 0) + (l.filter (fun q => decide (q ∈ S))).length := by
    intro a l
    by_cases ha : a ∈ S <;> simp [ha, Nat.add_comm]
  repeat rw [hlen]
  simp only [List.filter_nil, List.length_nil]
  omega

theorem aliveNext_iff_count3 (S : List Cell) (p : Cell) :
    aliveNext S p = true ↔ count3 S p = 3 ∨ (p ∈ S ∧ count3 S p = 4) := by
  simp only [aliveNext, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  have h := count3_eq_count8_add S p
  by_cases hp : p ∈ S
  · simp only [hp, ite_true, true_and] at h ⊢
    omega
  · simp only [hp, ite_false, Nat.add_zero, false_and, or_false] at h ⊢
    omega

theorem count3_ge_3_of_aliveNext {S : List Cell} {p : Cell} (h : aliveNext S p = true) :
    3 ≤ count3 S p := by
  rw [aliveNext_iff_count3] at h
  omega

theorem count3_le_4_of_aliveNext {S : List Cell} {p : Cell} (h : aliveNext S p = true) :
    count3 S p ≤ 4 := by
  rw [aliveNext_iff_count3] at h
  omega

theorem count3_pos_iff (S : List Cell) (p : Cell) :
    0 < count3 S p ↔ ∃ q ∈ S, q ∈ nbhd3 p := by
  simp only [count3, List.length_pos_iff_exists_mem, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq1, hq2⟩; exact ⟨q, hq2, hq1⟩
  · rintro ⟨q, hq1, hq2⟩; exact ⟨q, hq2, hq1⟩

theorem step_nodup (S : List Cell) : (step S).Nodup := by
  unfold step
  exact nodup_filter _ (dedup_nodup _)

theorem mem_step_iff (S : List Cell) (q : Cell) :
    q ∈ step S ↔ aliveNext S q = true := by
  unfold step
  simp only [List.mem_filter, mem_dedup, List.mem_flatMap]
  constructor
  · exact fun ⟨_, h⟩ => h
  · intro h
    refine ⟨?_, h⟩
    have h3 := count3_ge_3_of_aliveNext h
    have hpos : 0 < count3 S q := by omega
    rw [count3_pos_iff] at hpos
    rcases hpos with ⟨p, hpS, hpN⟩
    exact ⟨p, hpS, (mem_nbhd3_symm p q).mpr hpN⟩

theorem count3_le_length {S : List Cell} (p : Cell) :
    count3 S p ≤ S.length := by
  unfold count3
  have hsub : ∀ x ∈ (nbhd3 p).filter (fun q => decide (q ∈ S)), x ∈ S := by
    intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  exact nodup_length_le_of_subset (nodup_filter _ (nbhd3_nodup p)) hsub

theorem pop_growth_le_two {S : List Cell} (h : S.length ≤ 2) :
    (step S).length = 0 := by
  rw [List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  rw [mem_step_iff] at hq
  have h3 := count3_ge_3_of_aliveNext hq
  have hle := count3_le_length (S := S) q
  omega

-- D4 symmetries
def flipX (p : Cell) : Cell := (-p.1, p.2)
def flipY (p : Cell) : Cell := (p.1, -p.2)
def swapXY (p : Cell) : Cell := (p.2, p.1)

theorem flipX_invol (p : Cell) : flipX (flipX p) = p := by
  rcases p with ⟨x, y⟩; simp [flipX]

theorem flipY_invol (p : Cell) : flipY (flipY p) = p := by
  rcases p with ⟨x, y⟩; simp [flipY]

theorem swapXY_invol (p : Cell) : swapXY (swapXY p) = p := by
  rcases p with ⟨x, y⟩; simp [swapXY]

theorem map_invol_nodup {f : Cell → Cell} (hf : ∀ p, f (f p) = p) {S : List Cell} (hnd : S.Nodup) :
    (S.map f).Nodup := by
  apply List.Pairwise.map f _ hnd
  intro a b hab hfeq
  apply hab
  have := congrArg f hfeq
  rw [hf, hf] at this
  exact this

theorem mem_map_invol {f : Cell → Cell} (hf : ∀ p, f (f p) = p) (S : List Cell) (p : Cell) :
    f p ∈ S.map f ↔ p ∈ S := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨q, hq, hfq⟩
    have : q = p := by have := congrArg f hfq; rw [hf, hf] at this; exact this
    subst this; exact hq
  · intro h; exact List.mem_map.mpr ⟨p, h, rfl⟩

theorem count3_map_invol {f : Cell → Cell} (hf : ∀ p, f (f p) = p)
    (hnb : ∀ p q, q ∈ nbhd3 p ↔ f q ∈ nbhd3 (f p))
    (S : List Cell) (p : Cell) :
    count3 (S.map f) (f p) = count3 S p := by
  unfold count3
  have h1 : (((nbhd3 p).filter (fun q => decide (q ∈ S))).map f).length =
      ((nbhd3 p).filter (fun q => decide (q ∈ S))).length := List.length_map ..
  rw [← h1]
  apply nodup_length_eq_of_iff
  · exact nodup_filter _ (nbhd3_nodup (f p))
  · exact map_invol_nodup hf (nodup_filter _ (nbhd3_nodup p))
  · intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hx1, hx2⟩
      apply List.mem_map.mpr
      refine ⟨f x, ?_, hf x⟩
      simp only [List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rw [hnb, hf]; exact hx1
      · rw [← mem_map_invol hf, hf]; exact hx2
    · intro hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hy
      exact ⟨(hnb p y).mp hy.1, (mem_map_invol hf S y).mpr hy.2⟩

theorem aliveNext_map_invol {f : Cell → Cell} (hf : ∀ p, f (f p) = p)
    (hnb : ∀ p q, q ∈ nbhd3 p ↔ f q ∈ nbhd3 (f p))
    (S : List Cell) (p : Cell) :
    aliveNext (S.map f) (f p) = aliveNext S p := by
  apply Bool.eq_iff_iff.mpr
  rw [aliveNext_iff_count3, aliveNext_iff_count3, count3_map_invol hf hnb, mem_map_invol hf]

theorem step_length_map_invol {f : Cell → Cell} (hf : ∀ p, f (f p) = p)
    (hnb : ∀ p q, q ∈ nbhd3 p ↔ f q ∈ nbhd3 (f p))
    (S : List Cell) :
    (step (S.map f)).length = (step S).length := by
  have hmap : ((step S).map f).length = (step S).length := List.length_map ..
  rw [← hmap]
  apply nodup_length_eq_of_iff (step_nodup _) (map_invol_nodup hf (step_nodup _))
  intro x
  rw [mem_step_iff]
  constructor
  · intro hx
    apply List.mem_map.mpr
    refine ⟨f x, ?_, hf x⟩
    rw [mem_step_iff, ← aliveNext_map_invol hf hnb, hf]
    exact hx
  · intro hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rw [mem_step_iff] at hy
    rw [aliveNext_map_invol hf hnb]
    exact hy

theorem flipX_nbhd3 (p q : Cell) : q ∈ nbhd3 p ↔ flipX q ∈ nbhd3 (flipX p) := by
  simp only [mem_nbhd3_iff, flipX]; omega

theorem flipY_nbhd3 (p q : Cell) : q ∈ nbhd3 p ↔ flipY q ∈ nbhd3 (flipY p) := by
  simp only [mem_nbhd3_iff, flipY]; omega

theorem swapXY_nbhd3 (p q : Cell) : q ∈ nbhd3 p ↔ swapXY q ∈ nbhd3 (swapXY p) := by
  simp only [mem_nbhd3_iff, swapXY]; omega

theorem step_length_flipX (S : List Cell) : (step (S.map flipX)).length = (step S).length :=
  step_length_map_invol flipX_invol flipX_nbhd3 S

theorem step_length_flipY (S : List Cell) : (step (S.map flipY)).length = (step S).length :=
  step_length_map_invol flipY_invol flipY_nbhd3 S

theorem step_length_swapXY (S : List Cell) : (step (S.map swapXY)).length = (step S).length :=
  step_length_map_invol swapXY_invol swapXY_nbhd3 S

end PopGrowth
