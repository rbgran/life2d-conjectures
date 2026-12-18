import PopGrowth.Basic

namespace PopGrowth

def deadPairs (S : List Cell) : List (Cell × Cell) :=
  S.flatMap (fun p => ((nbhd3 p).filter (fun q => !aliveNext S q)).map (fun q => (p, q)))

def livePairsS (S : List Cell) : List (Cell × Cell) :=
  S.flatMap (fun p => ((nbhd3 p).filter (fun q => aliveNext S q)).map (fun q => (p, q)))

def livePairsStep (S : List Cell) : List (Cell × Cell) :=
  (step S).flatMap (fun q => ((nbhd3 q).filter (fun p => decide (p ∈ S))).map (fun p => (p, q)))

def excess (S : List Cell) (q : Cell) : Nat :=
  count3 S q - 3

def totalExcess (S : List Cell) : Nat :=
  ((step S).map (excess S)).sum

def Phi (S : List Cell) : Nat :=
  (deadPairs S).length + totalExcess S

theorem mem_deadPairs_iff (S : List Cell) (pq : Cell × Cell) :
    pq ∈ deadPairs S ↔ pq.1 ∈ S ∧ pq.2 ∈ nbhd3 pq.1 ∧ aliveNext S pq.2 = false := by
  unfold deadPairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨p, hp, q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨hp, hq1, hq2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨pq.1, h1, pq.2, ⟨h2, h3⟩, rfl⟩

theorem mem_livePairsS_iff (S : List Cell) (pq : Cell × Cell) :
    pq ∈ livePairsS S ↔ pq.1 ∈ S ∧ pq.2 ∈ nbhd3 pq.1 ∧ aliveNext S pq.2 = true := by
  unfold livePairsS
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨p, hp, q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨hp, hq1, hq2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨pq.1, h1, pq.2, ⟨h2, h3⟩, rfl⟩

theorem mem_livePairsStep_iff (S : List Cell) (pq : Cell × Cell) :
    pq ∈ livePairsStep S ↔ pq.1 ∈ S ∧ pq.2 ∈ nbhd3 pq.1 ∧ aliveNext S pq.2 = true := by
  unfold livePairsStep
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_step_iff]
  constructor
  · rintro ⟨q, hq, p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨hp2, (mem_nbhd3_symm p q).mpr hp1, hq⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨pq.2, h3, pq.1, ⟨(mem_nbhd3_symm pq.1 pq.2).mp h2, h1⟩, rfl⟩

theorem nodup_flatMap_prod_fst {α β : Type} {l : List α} (hl : l.Nodup)
    (f : α → List β) (hf : ∀ a ∈ l, (f a).Nodup) :
    (l.flatMap (fun a => (f a).map (fun b => (a, b)))).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hl.2 (fun x hx => hf x (by simp [hx])), ?_⟩
    · apply List.Pairwise.map (fun b => (a, b)) _ (hf a (by simp))
      intro b1 b2 hne heq
      exact hne (Prod.mk.inj heq).2
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨a', ha', hmem⟩
      rcases List.mem_map.mp hmem with ⟨b', _, heq⟩
      have haeq : a' = a := (Prod.mk.inj heq).1
      exact hl.1 (haeq ▸ ha')

theorem nodup_flatMap_prod_snd {α β : Type} {l : List β} (hl : l.Nodup)
    (f : β → List α) (hf : ∀ b ∈ l, (f b).Nodup) :
    (l.flatMap (fun b => (f b).map (fun a => (a, b)))).Nodup := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hl.2 (fun x hx => hf x (by simp [hx])), ?_⟩
    · apply List.Pairwise.map (fun a => (a, b)) _ (hf b (by simp))
      intro a1 a2 hne heq
      exact hne (Prod.mk.inj heq).1
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨b', hb', hmem⟩
      rcases List.mem_map.mp hmem with ⟨a', _, heq⟩
      have hbeq : b' = b := (Prod.mk.inj heq).2
      exact hl.1 (hbeq ▸ hb')

theorem deadPairs_nodup {S : List Cell} (hnd : S.Nodup) : (deadPairs S).Nodup :=
  nodup_flatMap_prod_fst hnd _ (fun p _ => nodup_filter _ (nbhd3_nodup p))

theorem livePairsS_nodup {S : List Cell} (hnd : S.Nodup) : (livePairsS S).Nodup :=
  nodup_flatMap_prod_fst hnd _ (fun p _ => nodup_filter _ (nbhd3_nodup p))

theorem livePairsStep_nodup (S : List Cell) : (livePairsStep S).Nodup :=
  nodup_flatMap_prod_snd (step_nodup S) _ (fun q _ => nodup_filter _ (nbhd3_nodup q))

theorem livePairsS_length_eq_livePairsStep {S : List Cell} (hnd : S.Nodup) :
    (livePairsS S).length = (livePairsStep S).length := by
  apply nodup_length_eq_of_iff (livePairsS_nodup hnd) (livePairsStep_nodup S)
  intro pq
  rw [mem_livePairsS_iff, mem_livePairsStep_iff]

theorem filter_add_filter_not_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp [h] <;> omega

theorem flatMap_nbhd3_split (P : Cell → Bool) (L : List Cell) :
    (L.flatMap (fun p => ((nbhd3 p).filter (fun q => !P q)).map (fun q => (p, q)))).length +
    (L.flatMap (fun p => ((nbhd3 p).filter (fun q => P q)).map (fun q => (p, q)))).length =
    9 * L.length := by
  induction L with
  | nil => simp
  | cons p t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    have hsplit := filter_add_filter_not_length (fun q => P q) (nbhd3 p)
    have h9 : (nbhd3 p).length = 9 := rfl
    omega

theorem deadPairs_add_livePairsS (S : List Cell) :
    (deadPairs S).length + (livePairsS S).length = 9 * S.length :=
  flatMap_nbhd3_split (aliveNext S) S

theorem livePairsStep_length_aux (S : List Cell) (L : List Cell)
    (hL : ∀ q ∈ L, 3 ≤ count3 S q) :
    (L.flatMap (fun q => ((nbhd3 q).filter (fun p => decide (p ∈ S))).map (fun p => (p, q)))).length =
    3 * L.length + (L.map (excess S)).sum := by
  induction L with
  | nil => simp
  | cons q t ih =>
    have hq : 3 ≤ count3 S q := hL q (by simp)
    have iht := ih (fun x hx => hL x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      List.map_cons, List.sum_cons, excess]
    change count3 S q + _ = _
    omega

theorem livePairsStep_length (S : List Cell) :
    (livePairsStep S).length = 3 * (step S).length + totalExcess S :=
  livePairsStep_length_aux S (step S) (fun q hq =>
    count3_ge_3_of_aliveNext ((mem_step_iff S q).mp hq))

theorem accounting_identity {S : List Cell} (hnd : S.Nodup) :
    3 * (step S).length + Phi S = 9 * S.length := by
  unfold Phi
  have h1 := deadPairs_add_livePairsS S
  have h2 := livePairsS_length_eq_livePairsStep hnd
  have h3 := livePairsStep_length S
  omega

theorem step_le_3n_sub_6_of_phi_ge_16 {S : List Cell} (hnd : S.Nodup) (hphi : 16 ≤ Phi S) :
    (step S).length ≤ 3 * S.length - 6 := by
  have h := accounting_identity hnd
  omega

theorem step_le_3n_sub_5_of_phi_ge_13 {S : List Cell} (hnd : S.Nodup) (hphi : 13 ≤ Phi S) :
    (step S).length ≤ 3 * S.length - 5 := by
  have h := accounting_identity hnd
  omega

-- Disjoint filter summation helper
theorem filter_disjoint_add_le {α : Type} (p1 p2 : α → Bool) (l : List α)
    (hdisj : ∀ x ∈ l, ¬(p1 x = true ∧ p2 x = true)) :
    (l.filter p1).length + (l.filter p2).length ≤ (l.filter (fun x => p1 x || p2 x)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hdisj a (by simp)
    have iht := ih (fun x hx => hdisj x (by simp [hx]))
    cases h1 : p1 a <;> cases h2 : p2 a <;> simp_all <;> omega

theorem filter_length_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length :=
  List.length_filter_le p l

-- Lower bound on totalExcess from a nodup list of cells in S with count3 >= 4 (or dead in step S)
theorem dead_or_excess_ge_one {S : List Cell} {p : Cell} (hp : p ∈ S) (h4 : 4 ≤ count3 S p) :
    ((p, p) ∈ deadPairs S) ∨ (p ∈ step S ∧ 1 ≤ excess S p) := by
  cases hal : aliveNext S p
  · left
    rw [mem_deadPairs_iff]
    exact ⟨hp, mem_nbhd3_self p, hal⟩
  · right
    refine ⟨(mem_step_iff S p).mpr hal, ?_⟩
    unfold excess
    omega

theorem sum_map_ge_length_of_subset {α : Type} [DecidableEq α] (f : α → Nat)
    {L1 L2 : List α} (hnd1 : L1.Nodup) (hsub : ∀ x ∈ L1, x ∈ L2)
    (hge : ∀ x ∈ L1, 1 ≤ f x) :
    L1.length ≤ (L2.map f).sum := by
  induction L1 generalizing L2 with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd1
    have ha : a ∈ L2 := hsub a (by simp)
    have hfa : 1 ≤ f a := hge a (by simp)
    have hsub' : ∀ x ∈ t, x ∈ L2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd1.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have iht := ih hnd1.2 hsub' (fun x hx => hge x (by simp [hx]))
    -- Need: ((L2.erase a).map f).sum + f a = (L2.map f).sum
    have hsum : ((L2.erase a).map f).sum + f a = (L2.map f).sum := by
      clear ih iht hsub' hsub hnd1 hge hfa
      induction L2 with
      | nil => simp at ha
      | cons b t2 ih2 =>
        cases hba : (b == a)
        · have hne : b ≠ a := fun h => by subst h; simp at hba
          have ha' : a ∈ t2 := by
            rcases List.mem_cons.mp ha with rfl | ht2
            · exact absurd rfl hne
            · exact ht2
          simp only [List.erase_cons, hba, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have := ih2 ha'
          omega
        · have heq : b = a := beq_iff_eq.mp hba
          subst heq
          simp only [List.erase_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          omega
    simp only [List.length_cons]
    omega

end PopGrowth
