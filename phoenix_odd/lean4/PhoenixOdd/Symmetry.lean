import PhoenixOdd.Basic

namespace PhoenixOdd

/-- Finite configuration defined by a list of live cells. -/
def ofList (pts : List (Int × Int)) : Config :=
  fun x y => pts.contains (x, y)

/-- Two cells are Moore-adjacent iff their difference is in nbrOffsets. -/
def isAdj (a b : Int × Int) : Bool :=
  a != b && Int.natAbs (a.1 - b.1) ≤ 1 && Int.natAbs (a.2 - b.2) ≤ 1

theorem isAdj_symm (a b : Int × Int) : isAdj a b = isAdj b a := by
  unfold isAdj
  have h1 : Int.natAbs (a.1 - b.1) = Int.natAbs (b.1 - a.1) := by
    rw [show a.1 - b.1 = -(b.1 - a.1) by omega, Int.natAbs_neg]
  have h2 : Int.natAbs (a.2 - b.2) = Int.natAbs (b.2 - a.2) := by
    rw [show a.2 - b.2 = -(b.2 - a.2) by omega, Int.natAbs_neg]
  have h3 : (a != b) = (b != a) := by
    by_cases h : a = b
    · subst h; rfl
    · simp [bne, beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 (Ne.symm h)]
  rw [h1, h2, h3]

/-- Helper lemma: if L1 is Nodup and every element of L1 is in L2, then L1.length ≤ L2.length. -/
private theorem nodup_length_le {α : Type} [DecidableEq α] {L1 L2 : List α}
    (h1 : L1.Nodup) (hsub : ∀ x, x ∈ L1 → x ∈ L2) : L1.length ≤ L2.length := by
  induction L1 generalizing L2 with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    have ha : a ∈ L2 := hsub a (by simp)
    let L2' := L2.erase a
    have hpos : 0 < L2.length := List.length_pos_of_mem ha
    have hlen : L2'.length = L2.length - 1 := List.length_erase_of_mem ha
    have hsub' : ∀ x, x ∈ t → x ∈ L2' := by
      intro x hx
      have hne : x ≠ a := fun heq => h1.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (by simp [hx]))
    have hih := ih h1.2 hsub'
    simp only [List.length_cons]
    omega

/-- Helper: count of elements in a duplicate-free list B adjacent to (x, y) equals nbrCount (ofList B) x y. -/
private theorem filter_isAdj_eq_nbrCount (B : List (Int × Int)) (hB : B.Nodup) (x y : Int) :
    (B.filter fun b => isAdj (x, y) b).length = nbrCount (ofList B) x y := by
  unfold nbrCount ofList
  let N : List (Int × Int) := nbrOffsets.map fun (dx, dy) => (x + dx, y + dy)
  have hN_nodup : N.Nodup := by
    dsimp only [N, nbrOffsets]
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq, not_or, not_and, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> repeat (first | constructor | omega | (intro h; exact h))
  have hN_mem : ∀ p : Int × Int, p ∈ N ↔ isAdj (x, y) p = true := by
    intro ⟨px, py⟩
    dsimp only [N, nbrOffsets, isAdj]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨⟨hne, hdx⟩, hdy⟩
      have hx : px = x - 1 ∨ px = x ∨ px = x + 1 := by omega
      have hy : py = y - 1 ∨ py = y ∨ py = y + 1 := by omega
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · left; constructor <;> omega
      · right; right; right; left; constructor <;> omega
      · right; right; right; right; right; left; constructor <;> omega
      · right; left; constructor <;> omega
      · exact absurd ⟨rfl, rfl⟩ hne
      · right; right; right; right; right; right; left; constructor <;> omega
      · right; right; left; constructor <;> omega
      · right; right; right; right; left; constructor <;> omega
      · right; right; right; right; right; right; right; constructor <;> omega
  have h1 : (nbrOffsets.filter fun (dx, dy) => B.contains (x + dx, y + dy)).length =
      (N.filter fun p => B.contains p).length := by
    dsimp only [N]
    rw [List.filter_map, List.length_map]
    rfl
  rw [h1]
  have hnodup1 : (B.filter fun b => isAdj (x, y) b).Nodup := hB.filter _
  have hnodup2 : (N.filter fun p => B.contains p).Nodup := hN_nodup.filter _
  have hsub1 : ∀ p, p ∈ B.filter (fun b => isAdj (x, y) b) → p ∈ N.filter (fun p => B.contains p) := by
    intro p hp
    rw [List.mem_filter] at hp ⊢
    exact ⟨(hN_mem p).2 hp.2, List.contains_iff_mem.2 hp.1⟩
  have hsub2 : ∀ p, p ∈ N.filter (fun p => B.contains p) → p ∈ B.filter (fun b => isAdj (x, y) b) := by
    intro p hp
    rw [List.mem_filter] at hp ⊢
    exact ⟨List.contains_iff_mem.1 hp.2, (hN_mem p).1 hp.1⟩
  exact Nat.le_antisymm (nodup_length_le hnodup1 hsub1) (nodup_length_le hnodup2 hsub2)

/-- In a period-2 phoenix, every cell in A has exactly 3 neighbors in B. -/
theorem p2_phoenix_deg3 {S : Config} (hph : IsPhoenixOrbit S) (hper : IsPeriodic 2 S)
    (x y : Int) (hA : S x y = true) :
    nbrCount (step S) x y = 3 := by
  have hB : step S x y = false := hph 0 x y hA
  have h2 : step (step S) x y = true := by
    have : steps 2 S = S := hper
    simpa [steps] using (congrFun (congrFun this x) y).trans hA
  change (let c := nbrCount (step S) x y; c == 3 || (step S x y && c == 2)) = true at h2
  rw [hB] at h2
  simpa using h2

/-- Sum of a constant k over a list equals k * length. -/
private theorem sum_const {α : Type} (L : List α) (k : Nat) :
    (L.map fun _ => k).sum = k * L.length := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_succ, Nat.add_comm]

private theorem sum_filter_cons {α β : Type} (a : α) (as : List α) (B : List β) (P : α → β → Bool) :
    (B.map fun b => ((a :: as).filter fun x => P x b).length).sum =
    (B.filter fun b => P a b).length + (B.map fun b => (as.filter fun x => P x b).length).sum := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    simp only [List.filter_cons]
    cases P a b <;> simp <;> omega

/-- Double counting over A × B. -/
private theorem sum_filter_comm {α β : Type} (A : List α) (B : List β) (P : α → β → Bool) :
    (A.map fun a => (B.filter fun b => P a b).length).sum =
    (B.map fun b => (A.filter fun a => P a b).length).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction B with
    | nil => rfl
    | cons b bs ih => rw [List.map_cons, List.sum_cons, ih]; simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih, sum_filter_cons]

/-- Theorem (Constant population of finite p2 phoenices): |A| = |B|. -/
theorem p2_phoenix_constant_pop (A B : List (Int × Int))
    (hA_nd : A.Nodup) (hB_nd : B.Nodup)
    (hstep : step (ofList A) = ofList B)
    (hph : IsPhoenixOrbit (ofList A)) (hper : IsPeriodic 2 (ofList A)) :
    A.length = B.length := by
  have hdegA : ∀ a ∈ A, (B.filter fun b => isAdj a b).length = 3 := by
    intro ⟨x, y⟩ ha
    have hlive : ofList A x y = true := List.contains_iff_mem.2 ha
    have h3 : nbrCount (step (ofList A)) x y = 3 := p2_phoenix_deg3 hph hper x y hlive
    rw [hstep] at h3
    rw [filter_isAdj_eq_nbrCount B hB_nd x y]
    exact h3
  have hdegB : ∀ b ∈ B, (A.filter fun a => isAdj a b).length = 3 := by
    intro ⟨x, y⟩ hb
    have hliveB : ofList B x y = true := List.contains_iff_mem.2 hb
    have hlive1 : steps 1 (ofList A) x y = true := by simpa [steps, hstep] using hliveB
    have hdeadA : ofList A x y = false := by
      have h2 := hph 1 x y hlive1
      have : steps 2 (ofList A) = ofList A := hper
      rw [this] at h2
      exact h2
    have hbirth : step (ofList A) x y = true := by rw [hstep]; exact hliveB
    change (let c := nbrCount (ofList A) x y; c == 3 || (ofList A x y && c == 2)) = true at hbirth
    rw [hdeadA] at hbirth
    have h3 : nbrCount (ofList A) x y = 3 := by simpa using hbirth
    have hsym : (A.filter fun a => isAdj a (x, y)) = (A.filter fun a => isAdj (x, y) a) := by
      apply List.filter_congr
      intro a _; exact isAdj_symm a (x, y)
    rw [hsym, filter_isAdj_eq_nbrCount A hA_nd x y]
    exact h3
  have hsumA : (A.map fun a => (B.filter fun b => isAdj a b).length).sum = 3 * A.length := by
    rw [List.map_congr_left hdegA, sum_const]
  have hsumB : (B.map fun b => (A.filter fun a => isAdj a b).length).sum = 3 * B.length := by
    rw [List.map_congr_left hdegB, sum_const]
  have heq := sum_filter_comm A B isAdj
  rw [hsumA, hsumB] at heq
  omega

/-- A fixed-point-free involution on a duplicate-free list forces even length. -/
private theorem even_length_of_fpf_involution {α : Type} [DecidableEq α]
    (L : List α) (f : α → α)
    (hnd : L.Nodup)
    (hinv : ∀ x, f (f x) = x)
    (hclosed : ∀ x, x ∈ L → f x ∈ L)
    (hfpf : ∀ x, x ∈ L → f x ≠ x) :
    L.length % 2 = 0 := by
  suffices h : ∀ n (L : List α), L.length = n → L.Nodup →
      (∀ x, x ∈ L → f x ∈ L) → (∀ x, x ∈ L → f x ≠ x) → L.length % 2 = 0 from
    h L.length L rfl hnd hclosed hfpf
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ (L : List α), L.length = n → L.Nodup →
      (∀ x, x ∈ L → f x ∈ L) → (∀ x, x ∈ L → f x ≠ x) → L.length % 2 = 0) n ?_
  intro n ih L hn hnd hclosed hfpf
  cases L with
  | nil => simp
  | cons a t =>
    have ha_mem : a ∈ a :: t := by simp
    have hfa_mem : f a ∈ a :: t := hclosed a ha_mem
    have hfa_ne : f a ≠ a := hfpf a ha_mem
    have hfa_t : f a ∈ t := by
      rcases List.mem_cons.1 hfa_mem with h | h
      · exact absurd h hfa_ne
      · exact h
    let L' := t.erase (f a)
    have hnd_t : t.Nodup := (List.nodup_cons.1 hnd).2
    have ha_not_t : a ∉ t := (List.nodup_cons.1 hnd).1
    have hnd' : L'.Nodup := hnd_t.erase (f a)
    have hpos_t : 0 < t.length := List.length_pos_of_mem hfa_t
    have hlen_t : L'.length = t.length - 1 := List.length_erase_of_mem hfa_t
    have hlen' : L'.length < n := by
      simp only [List.length_cons] at hn
      omega
    have hclosed' : ∀ x, x ∈ L' → f x ∈ L' := by
      intro x hx
      have hx_t : x ∈ t := List.mem_of_mem_erase hx
      have hx_ne_fa : x ≠ f a := by
        intro heq
        have : f a ∉ L' := List.Nodup.not_mem_erase hnd_t
        exact this (heq ▸ hx)
      have hfx_mem : f x ∈ a :: t := hclosed x (by simp [hx_t])
      have hfx_ne_a : f x ≠ a := by
        intro heq
        have : x = f a := by rw [← hinv x, heq]
        exact hx_ne_fa this
      have hfx_ne_fa : f x ≠ f a := by
        intro heq
        have : x = a := by rw [← hinv x, heq, hinv a]
        exact ha_not_t (this ▸ hx_t)
      have hfx_t : f x ∈ t := by
        rcases List.mem_cons.1 hfx_mem with h | h
        · exact absurd h hfx_ne_a
        · exact h
      exact (List.mem_erase_of_ne hfx_ne_fa).2 hfx_t
    have hfpf' : ∀ x, x ∈ L' → f x ≠ x := by
      intro x hx
      exact hfpf x (by simp [List.mem_of_mem_erase hx])
    have heven' := ih L'.length hlen' L' rfl hnd' hclosed' hfpf'
    simp only [List.length_cons] at hn ⊢
    omega

/-- Theorem (C2 symmetry obstruction): Any finite p2 phoenix invariant under 180° rotation
    (x, y) ↦ (kx - x, ky - y) — about either a cell center (kx, ky even) or a midpoint/edge
    (kx or ky odd) — MUST have even population!
    (This also covers C4 and D4 symmetries, explaining why almost all known phoenices have
    even population and why any odd-population phoenix must break C2 symmetry.) -/
theorem p2_phoenix_c2_even_pop (A : List (Int × Int)) (kx ky : Int)
    (hA_nd : A.Nodup)
    (hc2 : ∀ x y, ofList A (kx - x) (ky - y) = ofList A x y)
    (hph : IsPhoenixOrbit (ofList A)) (hper : IsPeriodic 2 (ofList A)) :
    A.length % 2 = 0 := by
  let inv : Int × Int → Int × Int := fun (x, y) => (kx - x, ky - y)
  have hinv : ∀ p, inv (inv p) = p := by
    intro ⟨x, y⟩; dsimp only [inv]; ext <;> omega
  have hclosed : ∀ p, p ∈ A → inv p ∈ A := by
    intro ⟨x, y⟩ hp
    have h1 : ofList A x y = true := List.contains_iff_mem.2 hp
    have h2 : ofList A (kx - x) (ky - y) = true := (hc2 x y).trans h1
    exact List.contains_iff_mem.1 h2
  have hc2_step : ∀ x y, step (ofList A) (kx - x) (ky - y) = step (ofList A) x y := by
    intro x y
    unfold step
    have hnbr : nbrCount (ofList A) (kx - x) (ky - y) = nbrCount (ofList A) x y := by
      rw [nbrCount_eq_count8, nbrCount_eq_count8]
      have e1 : kx - x - 1 = kx - (x + 1) := by omega
      have e2 : kx - x + 1 = kx - (x - 1) := by omega
      have e3 : ky - y - 1 = ky - (y + 1) := by omega
      have e4 : ky - y + 1 = ky - (y - 1) := by omega
      simp only [e1, e2, e3, e4, hc2, count8]
      ac_rfl
    rw [hnbr, hc2 x y]
  have hfpf : ∀ p, p ∈ A → inv p ≠ p := by
    intro ⟨x, y⟩ hp hfix
    dsimp only [inv] at hfix
    have hkx : kx - x = x := congrArg Prod.fst hfix
    have hky : ky - y = y := congrArg Prod.snd hfix
    have hlive : ofList A x y = true := List.contains_iff_mem.2 hp
    have h3 : nbrCount (step (ofList A)) x y = 3 := p2_phoenix_deg3 hph hper x y hlive
    have p1 : step (ofList A) (x + 1) (y + 1) = step (ofList A) (x - 1) (y - 1) := by
      have ex : kx - (x - 1) = x + 1 := by omega
      have ey : ky - (y - 1) = y + 1 := by omega
      rw [← ex, ← ey, hc2_step]
    have p2 : step (ofList A) x (y + 1) = step (ofList A) x (y - 1) := by
      have ey : ky - (y - 1) = y + 1 := by omega
      rw [← hkx, ← ey, hc2_step, hkx]
    have p3 : step (ofList A) (x - 1) (y + 1) = step (ofList A) (x + 1) (y - 1) := by
      have ex : kx - (x + 1) = x - 1 := by omega
      have ey : ky - (y - 1) = y + 1 := by omega
      rw [← ex, ← ey, hc2_step]
    have p4 : step (ofList A) (x + 1) y = step (ofList A) (x - 1) y := by
      have ex : kx - (x - 1) = x + 1 := by omega
      rw [← ex, ← hky, hc2_step, hky]
    rw [nbrCount_eq_count8, p1, p2, p3, p4] at h3
    unfold count8 at h3
    omega
  exact even_length_of_fpf_involution A inv hA_nd hinv hclosed hfpf

end PhoenixOdd
