import Std.Tactic.BVDecide.LRAT
import PhoenixOdd.Basic

namespace PhoenixOdd

open Std.Sat Std.Tactic.BVDecide.LRAT

/-- Build a CNF.Clause from a list of (var, polarity) pairs. -/
def mkClause (lits : List (Nat × Bool)) : CNF.Clause Nat :=
  lits.foldl (init := CNF.Clause.empty) fun cl (v, b) => cl.add v b

/-- Append a list of literal-lists to a CNF. -/
def addClauses (cnf : CNF Nat) (cls : List (List (Nat × Bool))) : CNF Nat :=
  cls.foldl (init := cnf) fun acc lits => acc.add (mkClause lits)

/-- Evaluation of a literal list under assignment a. -/
def evalLits (a : Nat → Bool) (lits : List (Nat × Bool)) : Bool :=
  lits.any fun (v, b) => a v == b

private theorem eval_mkClause_aux (a : Nat → Bool) (cl : CNF.Clause Nat) (lits : List (Nat × Bool)) :
    (lits.foldl (init := cl) fun c (v, b) => c.add v b).eval a = (cl.eval a || evalLits a lits) := by
  induction lits generalizing cl with
  | nil => simp [evalLits]
  | cons lb rest ih =>
    rcases lb with ⟨v, b⟩
    simp only [List.foldl_cons, evalLits, List.any_cons]
    rw [ih, CNF.Clause.eval_add]
    cases cl.eval a <;> cases (a v == b) <;> simp [evalLits]

theorem eval_mkClause (a : Nat → Bool) (lits : List (Nat × Bool)) :
    (mkClause lits).eval a = evalLits a lits := by
  unfold mkClause
  rw [eval_mkClause_aux]
  simp [CNF.Clause.eval_empty]

theorem eval_addClauses (a : Nat → Bool) (cnf : CNF Nat) (cls : List (List (Nat × Bool))) :
    (addClauses cnf cls).eval a = (cnf.eval a && cls.all (evalLits a)) := by
  unfold addClauses
  induction cls generalizing cnf with
  | nil => simp
  | cons cl rest ih =>
    simp only [List.foldl_cons, List.all_cons]
    rw [ih, CNF.eval_add, eval_mkClause]
    cases cnf.eval a <;> cases evalLits a cl <;> simp

/-- All k-element combinations of a list in lexicographic order (matching Python itertools.combinations). -/
def choose : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

private theorem mem_choose_props {α : Type} :
    ∀ (k : Nat) (xs comb : List α), comb ∈ choose k xs →
      comb.length = k ∧ comb.Sublist xs := by
  intro k xs
  induction k generalizing xs with
  | zero =>
    intro comb h
    simp only [choose, List.mem_singleton] at h
    subst h
    exact ⟨rfl, List.nil_sublist _⟩
  | succ k ih =>
    induction xs with
    | nil =>
      intro comb h
      simp [choose] at h
    | cons x xs ihxs =>
      intro comb h
      simp only [choose, List.mem_append, List.mem_map] at h
      rcases h with ⟨c', hc', rfl⟩ | h
      · obtain ⟨hlen, hsub⟩ := ih xs c' hc'
        exact ⟨by simp [hlen], List.Sublist.cons_cons x hsub⟩
      · obtain ⟨hlen, hsub⟩ := ihxs comb h
        exact ⟨hlen, List.Sublist.cons x hsub⟩

/-- Indices of 8 neighbors in [0..7] for each k-subset, matching Python's add_phoenix_transition. -/
def idx8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The 239 transition clauses for one cell-tick (c, nbrs, nxt), parameterized by 10 variables. -/
def phoenixTransitionClauses (c nxt : Nat) (nbrs : Fin 8 → Nat) : List (List (Nat × Bool)) :=
  let c1 : List (List (Nat × Bool)) := [[(c, false), (nxt, false)]]
  let c2 : List (List (Nat × Bool)) :=
    (choose 4 idx8).map fun comb => (nxt, false) :: comb.map fun i => (nbrs i, false)
  let c3 : List (List (Nat × Bool)) :=
    (choose 6 idx8).map fun comb => (nxt, false) :: comb.map fun i => (nbrs i, true)
  let c45 : List (List (Nat × Bool)) :=
    (choose 3 idx8).flatMap fun comb =>
      let rest := idx8.filter fun i => !comb.contains i
      let base := comb.map (fun i => (nbrs i, false)) ++ rest.map (fun i => (nbrs i, true))
      [base ++ [(c, false)], base ++ [(nxt, true)]]
  let c6 : List (List (Nat × Bool)) :=
    (choose 2 idx8).map fun comb =>
      let rest := idx8.filter fun i => !comb.contains i
      (c, false) :: (comb.map (fun i => (nbrs i, false)) ++ rest.map (fun i => (nbrs i, true)))
  c1 ++ c2 ++ c3 ++ c45 ++ c6

private theorem evalLits_map {α : Type} (a : Nat → Bool) (f : α → Nat × Bool) (xs : List α) :
    evalLits a (xs.map f) = xs.any (fun x => a (f x).1 == (f x).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, evalLits, List.any_cons]
    exact congrArg (fun b => (a (f x).1 == (f x).2) || b) ih

private theorem evalLits_append (a : Nat → Bool) (l1 l2 : List (Nat × Bool)) :
    evalLits a (l1 ++ l2) = (evalLits a l1 || evalLits a l2) := by
  induction l1 with
  | nil => simp [evalLits]
  | cons x xs ih =>
    change (a x.1 == x.2 || evalLits a (xs ++ l2)) = ((a x.1 == x.2 || evalLits a xs) || evalLits a l2)
    rw [ih, Bool.or_assoc]

private theorem filter_length_add_not {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

private theorem filter_length_le_of_sublist {α : Type} {l1 l2 : List α} (h : l1.Sublist l2) (p : α → Bool) :
    (l1.filter p).length ≤ (l2.filter p).length :=
  (h.filter p).length_le

private theorem filter_eq_self_of_all {α : Type} (xs : List α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, h x (by simp), ↓reduceIte]
    rw [ih (fun y hy => h y (by simp [hy]))]

private theorem count_idx8_eq_count8 (nb : Fin 8 → Bool) :
    (idx8.filter nb).length =
      count8 (nb 0) (nb 1) (nb 2) (nb 3) (nb 4) (nb 5) (nb 6) (nb 7) := by
  unfold idx8 count8
  simp only [List.filter_cons, List.filter_nil]
  cases nb 0 <;> cases nb 1 <;> cases nb 2 <;> cases nb 3 <;>
  cases nb 4 <;> cases nb 5 <;> cases nb 6 <;> cases nb 7 <;> rfl

private theorem nodup_length_le_aux {α : Type} [DecidableEq α] {L1 L2 : List α}
    (h1 : L1.Nodup) (hsub : ∀ x, x ∈ L1 → x ∈ L2) : L1.length ≤ L2.length := by
  induction L1 generalizing L2 with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    have ha : a ∈ L2 := hsub a (by simp)
    have hpos : 0 < L2.length := List.length_pos_of_mem ha
    have her : (L2.erase a).length = L2.length - 1 := List.length_erase_of_mem ha
    have hih := ih h1.2 (L2 := L2.erase a) (fun x hx =>
      (List.mem_erase_of_ne (fun heq : x = a => h1.1 (heq ▸ hx))).2 (hsub x (by simp [hx])))
    simp only [List.length_cons]; omega

/-- Direct structural soundness proof for all 239 phoenix transition clauses (compiles in < 1s!). -/
theorem phoenixTransitionClauses_eval_true
    (a : Nat → Bool) (c nxt : Nat) (nbrs : Fin 8 → Nat)
    (hph : a c = true → a nxt = false)
    (hstep : a nxt = (count8 (a (nbrs 0)) (a (nbrs 1)) (a (nbrs 2)) (a (nbrs 3))
                             (a (nbrs 4)) (a (nbrs 5)) (a (nbrs 6)) (a (nbrs 7)) == 3 ||
                      (a c && count8 (a (nbrs 0)) (a (nbrs 1)) (a (nbrs 2)) (a (nbrs 3))
                                     (a (nbrs 4)) (a (nbrs 5)) (a (nbrs 6)) (a (nbrs 7)) == 2))) :
    (phoenixTransitionClauses c nxt nbrs).all (evalLits a) = true := by
  let nb : Fin 8 → Bool := fun i => a (nbrs i)
  have hk : (idx8.filter nb).length =
      count8 (nb 0) (nb 1) (nb 2) (nb 3) (nb 4) (nb 5) (nb 6) (nb 7) :=
    count_idx8_eq_count8 nb
  have hstep' : a nxt = ((idx8.filter nb).length == 3 || (a c && (idx8.filter nb).length == 2)) := by
    rw [hk]; exact hstep
  have hnxt_imp_k3 : a nxt = true → (idx8.filter nb).length = 3 := by
    intro hnt
    cases hc : a c
    · rw [hc] at hstep'; simp [hnt] at hstep'; exact hstep'
    · exact absurd (hph hc) (by rw [hnt]; decide)
  have hk3_imp : (idx8.filter nb).length = 3 → a nxt = true ∧ a c = false := by
    intro h3
    have hnt : a nxt = true := by rw [hstep', h3]; simp
    have hcf : a c = false := by
      cases hc : a c
      · rfl
      · exact absurd (hph hc) (by rw [hnt]; decide)
    exact ⟨hnt, hcf⟩
  have hk2_imp : (idx8.filter nb).length = 2 → a c = false := by
    intro h2
    cases hc : a c
    · rfl
    · have hnt : a nxt = true := by rw [hstep', h2, hc]; simp
      exact absurd (hph hc) (by rw [hnt]; decide)
  unfold phoenixTransitionClauses
  simp only [List.all_append, List.all_map, List.all_flatMap, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- c1: ¬c ∨ ¬nxt
    unfold evalLits
    cases hc : a c
    · simp [hc]
    · simp [hph hc]
  · -- c2: nxt → at most 3 neighbors true
    rw [List.all_eq_true]
    intro comb hcomb
    obtain ⟨hlen, hsub⟩ := mem_choose_props 4 idx8 comb hcomb
    simp only [Function.comp, evalLits, List.any_cons, List.any_map]
    cases hnt : a nxt
    · rfl
    · simp only [Bool.or_eq_true]; right
      cases hnone : comb.any (fun x => a (nbrs x) == false)
      · exfalso
        have hnone' := List.any_eq_false.1 hnone
        have hall : ∀ i ∈ comb, nb i = true := by
          intro i hi
          have h := hnone' i hi
          cases hni : nb i
          · exfalso; apply h; dsimp only [nb] at hni; simp [hni]
          · rfl
        have h3 := hnxt_imp_k3 hnt
        have hle := filter_length_le_of_sublist hsub nb
        rw [filter_eq_self_of_all comb nb hall, hlen, h3] at hle
        omega
      · exact hnone
  · -- c3: nxt → at least 3 neighbors true (not 6 false)
    rw [List.all_eq_true]
    intro comb hcomb
    obtain ⟨hlen, hsub⟩ := mem_choose_props 6 idx8 comb hcomb
    simp only [Function.comp, evalLits, List.any_cons, List.any_map]
    cases hnt : a nxt
    · rfl
    · simp only [Bool.or_eq_true]; right
      cases hnone : comb.any (fun x => a (nbrs x) == true)
      · exfalso
        have hnone' := List.any_eq_false.1 hnone
        have hall : ∀ i ∈ comb, (!nb i) = true := by
          intro i hi
          have h := hnone' i hi
          cases hni : nb i
          · rfl
          · exfalso; apply h; dsimp only [nb] at hni; simp [hni]
        have h3 := hnxt_imp_k3 hnt
        have hle := filter_length_le_of_sublist hsub (fun i => !nb i)
        rw [filter_eq_self_of_all comb (fun i => !nb i) hall, hlen] at hle
        have htot := filter_length_add_not nb idx8
        have h8 : idx8.length = 8 := rfl
        omega
      · exact hnone
  · -- c45: count == 3 → ¬c ∧ nxt
    rw [List.all_eq_true]
    intro comb hcomb
    obtain ⟨hlen, hsub⟩ := mem_choose_props 3 idx8 comb hcomb
    simp only [Bool.and_eq_true]
    simp only [evalLits_append, evalLits_map]
    simp only [evalLits, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
    by_cases hbase : comb.any (fun i => a (nbrs i) == false) = true ∨
        (idx8.filter fun i => !comb.contains i).any (fun i => a (nbrs i) == true) = true
    · rcases hbase with h1 | h2
      · exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inl h1)⟩
      · exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inr h2)⟩
    · have hb1 : comb.any (fun i => a (nbrs i) == false) = false :=
        Bool.eq_false_iff.2 (fun h => hbase (Or.inl h))
      have hb2 : (idx8.filter fun i => !comb.contains i).any (fun i => a (nbrs i) == true) = false :=
        Bool.eq_false_iff.2 (fun h => hbase (Or.inr h))
      have hall1 : ∀ i ∈ comb, nb i = true := by
        intro i hi
        have h := List.any_eq_false.1 hb1 i hi
        cases hni : nb i
        · exfalso; apply h; dsimp only [nb] at hni; simp [hni]
        · rfl
      have hall2 : ∀ i ∈ idx8, !comb.contains i = true → nb i = false := by
        intro i hi hnc
        have h := List.any_eq_false.1 hb2 i (List.mem_filter.2 ⟨hi, hnc⟩)
        cases hni : nb i
        · rfl
        · exfalso; apply h; dsimp only [nb] at hni; simp [hni]
      have hfilt_eq : idx8.filter nb = idx8.filter (fun i => comb.contains i) := by
        apply List.filter_congr
        intro i hi
        cases hc : comb.contains i
        · exact hall2 i hi (by rw [hc]; rfl)
        · exact hall1 i (List.contains_iff_mem.1 hc)
      have hsub_len : (idx8.filter fun i => comb.contains i).length = comb.length := by
        have hnodup_idx : idx8.Nodup := by decide
        have hle1 : comb.length ≤ (idx8.filter fun i => comb.contains i).length := by
          have := filter_length_le_of_sublist hsub (fun i => comb.contains i)
          rw [filter_eq_self_of_all comb (fun i => comb.contains i) (fun i hi => List.contains_iff_mem.2 hi)] at this
          exact this
        have hle2 : (idx8.filter fun i => comb.contains i).length ≤ comb.length :=
          nodup_length_le_aux (hnodup_idx.filter _) (fun x hx => List.contains_iff_mem.1 (List.mem_filter.1 hx).2)
        omega
      have h3 : (idx8.filter nb).length = 3 := by rw [hfilt_eq, hsub_len, hlen]
      obtain ⟨hnt, hcf⟩ := hk3_imp h3
      exact ⟨Or.inr (by simp [hcf]), Or.inr (by simp [hnt])⟩
  · -- c6: count == 2 → ¬c
    rw [List.all_eq_true]
    intro comb hcomb
    obtain ⟨hlen, hsub⟩ := mem_choose_props 2 idx8 comb hcomb
    change evalLits a ((c, false) :: (comb.map (fun i => (nbrs i, false)) ++ (idx8.filter fun i => !comb.contains i).map (fun i => (nbrs i, true)))) = true
    unfold evalLits
    rw [List.any_cons]
    change ((a c == false) || evalLits a (comb.map (fun i => (nbrs i, false)) ++ (idx8.filter fun i => !comb.contains i).map (fun i => (nbrs i, true)))) = true
    rw [evalLits_append, evalLits_map, evalLits_map]
    simp only [Bool.or_eq_true]
    by_cases hbase : comb.any (fun i => a (nbrs i) == false) = true ∨
        (idx8.filter fun i => !comb.contains i).any (fun i => a (nbrs i) == true) = true
    · rcases hbase with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · have hb1 : comb.any (fun i => a (nbrs i) == false) = false :=
        Bool.eq_false_iff.2 (fun h => hbase (Or.inl h))
      have hb2 : (idx8.filter fun i => !comb.contains i).any (fun i => a (nbrs i) == true) = false :=
        Bool.eq_false_iff.2 (fun h => hbase (Or.inr h))
      have hall1 : ∀ i ∈ comb, nb i = true := by
        intro i hi
        have h := List.any_eq_false.1 hb1 i hi
        cases hni : nb i
        · exfalso; apply h; dsimp only [nb] at hni; simp [hni]
        · rfl
      have hall2 : ∀ i ∈ idx8, !comb.contains i = true → nb i = false := by
        intro i hi hnc
        have h := List.any_eq_false.1 hb2 i (List.mem_filter.2 ⟨hi, hnc⟩)
        cases hni : nb i
        · rfl
        · exfalso; apply h; dsimp only [nb] at hni; simp [hni]
      have hfilt_eq : idx8.filter nb = idx8.filter (fun i => comb.contains i) := by
        apply List.filter_congr
        intro i hi
        cases hc : comb.contains i
        · exact hall2 i hi (by rw [hc]; rfl)
        · exact hall1 i (List.contains_iff_mem.1 hc)
      have hsub_len : (idx8.filter fun i => comb.contains i).length = comb.length := by
        have hnodup_idx : idx8.Nodup := by decide
        have hle1 : comb.length ≤ (idx8.filter fun i => comb.contains i).length := by
          have := filter_length_le_of_sublist hsub (fun i => comb.contains i)
          rw [filter_eq_self_of_all comb (fun i => comb.contains i) (fun i hi => List.contains_iff_mem.2 hi)] at this
          exact this
        have hle2 : (idx8.filter fun i => comb.contains i).length ≤ comb.length :=
          nodup_length_le_aux (hnodup_idx.filter _) (fun x hx => List.contains_iff_mem.1 (List.mem_filter.1 hx).2)
        omega
      have h2 : (idx8.filter nb).length = 2 := by rw [hfilt_eq, hsub_len, hlen]
      have hcf := hk2_imp h2
      exact Or.inl (by simp [hcf])

/-- Variable ID mapping (0-indexed for Std.Sat.CNF Nat, matching Python's vid - 1). -/
def vid (p R : Nat) (x y : Int) (t : Nat) : Nat :=
  let side := 2 * R + 1
  ((t % p) * side + (y + (R : Int)).toNat) * side + (x + (R : Int)).toNat

/-- Neighbor offsets in Python's loop order: dx in [-1,0,1], dy in [-1,0,1], (dx,dy) ≠ (0,0). -/
def nbrOffsetCol : Fin 8 → Int × Int
  | ⟨0, _⟩ => (-1, -1)
  | ⟨1, _⟩ => (-1, 0)
  | ⟨2, _⟩ => (-1, 1)
  | ⟨3, _⟩ => (0, -1)
  | ⟨4, _⟩ => (0, 1)
  | ⟨5, _⟩ => (1, -1)
  | ⟨6, _⟩ => (1, 0)
  | ⟨7, _⟩ => (1, 1)

/-- Assignment induced by a configuration S on the box [-R, R]^2 × [0, p). -/
def cfgAssign (_p R : Nat) (S : Config) : Nat → Bool := fun v =>
  let side := 2 * R + 1
  let t := v / (side * side)
  let rem := v % (side * side)
  let iy := rem / side
  let ix := rem % side
  steps t S ((ix : Int) - (R : Int)) ((iy : Int) - (R : Int))

theorem cfgAssign_vid (p R : Nat) (S : Config) (x y : Int) (t : Nat)
    (hx : -(R : Int) ≤ x ∧ x ≤ (R : Int)) (hy : -(R : Int) ≤ y ∧ y ≤ (R : Int)) :
    cfgAssign p R S (vid p R x y t) = steps (t % p) S x y := by
  unfold cfgAssign vid
  dsimp only
  let side := 2 * R + 1
  let ix := (x + (R : Int)).toNat
  let iy := (y + (R : Int)).toNat
  have hside : side > 0 := by omega
  have hix : ix < side := by omega
  have hiy : iy < side := by omega
  have hrem_lt : iy * side + ix < side * side := by
    have h2 : (iy + 1) * side ≤ side * side := Nat.mul_le_mul_right side (by omega)
    rw [Nat.succ_mul] at h2
    omega
  have hmul : ((t % p) * side + iy) * side + ix = (t % p) * (side * side) + (iy * side + ix) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hdiv : ((t % p) * (side * side) + (iy * side + ix)) / (side * side) = t % p := by
    rw [Nat.mul_comm (t % p), Nat.mul_add_div (Nat.mul_pos hside hside), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hmod : ((t % p) * (side * side) + (iy * side + ix)) % (side * side) = iy * side + ix := by
    rw [Nat.mul_comm (t % p), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hiy_eq : (iy * side + ix) / side = iy := by
    rw [Nat.mul_comm iy side, Nat.mul_add_div hside, Nat.div_eq_of_lt hix, Nat.add_zero]
  have hix_eq : (iy * side + ix) % side = ix := by
    rw [Nat.mul_comm iy side, Nat.mul_add_mod, Nat.mod_eq_of_lt hix]
  have ex : (ix : Int) - (R : Int) = x := by omega
  have ey : (iy : Int) - (R : Int) = y := by omega
  change steps (((t % p * side + iy) * side + ix) / (side * side)) S
    ((((t % p * side + iy) * side + ix) % (side * side) % side : Nat) - (R : Int))
    ((((t % p * side + iy) * side + ix) % (side * side) / side : Nat) - (R : Int)) =
    steps (t % p) S x y
  rw [hmul, hdiv, hmod, hiy_eq, hix_eq, ex, ey]

/-- Integer range [lo, lo + count) as a list of Int. -/
def intRange (lo : Int) (count : Nat) : List Int :=
  (List.range count).map (fun i : Nat => lo + (i : Int))

/-- Add all phoenix transition clauses for all interior cells [-R+1, R-1]^2 and t in 0..p-1. -/
def addInteriorTransitions (p R : Nat) (cnf : CNF Nat) : CNF Nat :=
  let ys := intRange (-(R : Int) + 1) (2 * R - 1)
  let xs := intRange (-(R : Int) + 1) (2 * R - 1)
  (List.range p).foldl (init := cnf) fun acc t =>
    ys.foldl (init := acc) fun acc y =>
      xs.foldl (init := acc) fun acc x =>
        let c := vid p R x y t
        let nxt := vid p R x y ((t + 1) % p)
        let nbrs : Fin 8 → Nat := fun i =>
          let (dx, dy) := nbrOffsetCol i
          vid p R (x + dx) (y + dy) t
        addClauses acc (phoenixTransitionClauses c nxt nbrs)

/-- Soundness of one cell's transition clauses under cfgAssign. -/
theorem phoenixTransitionClauses_sat (p R : Nat) (S : Config)
    (hph : IsPhoenixOrbit S) (hper : IsPeriodic p S)
    (t : Nat) (x y : Int)
    (hx : -(R : Int) + 1 ≤ x ∧ x ≤ (R : Int) - 1)
    (hy : -(R : Int) + 1 ≤ y ∧ y ≤ (R : Int) - 1) :
    (phoenixTransitionClauses (vid p R x y t) (vid p R x y ((t + 1) % p))
      (fun i => let (dx, dy) := nbrOffsetCol i; vid p R (x + dx) (y + dy) t)).all
      (evalLits (cfgAssign p R S)) = true := by
  apply phoenixTransitionClauses_eval_true
  · intro hlive
    rw [cfgAssign_vid p R S x y t (by omega) (by omega)] at hlive
    rw [cfgAssign_vid p R S x y ((t + 1) % p) (by omega) (by omega), Nat.mod_mod]
    have h1 := hph (t % p) x y hlive
    have h2 : steps (t % p + 1) S = steps ((t + 1) % p) S := by
      rw [steps_mod_periodic hper (t % p + 1)]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [← h2]; exact h1
  · rw [cfgAssign_vid p R S x y t (by omega) (by omega),
        cfgAssign_vid p R S x y ((t + 1) % p) (by omega) (by omega), Nat.mod_mod]
    simp only [nbrOffsetCol]
    have e1 : x + -1 = x - 1 := by omega
    have e2 : y + -1 = y - 1 := by omega
    have e3 : x + 0 = x := by omega
    have e4 : y + 0 = y := by omega
    simp only [e1, e2, e3, e4]
    rw [cfgAssign_vid p R S (x - 1) (y - 1) t (by omega) (by omega),
        cfgAssign_vid p R S (x - 1) y t (by omega) (by omega),
        cfgAssign_vid p R S (x - 1) (y + 1) t (by omega) (by omega),
        cfgAssign_vid p R S x (y - 1) t (by omega) (by omega),
        cfgAssign_vid p R S x (y + 1) t (by omega) (by omega),
        cfgAssign_vid p R S (x + 1) (y - 1) t (by omega) (by omega),
        cfgAssign_vid p R S (x + 1) y t (by omega) (by omega),
        cfgAssign_vid p R S (x + 1) (y + 1) t (by omega) (by omega)]
    have hst := step_steps_mod hper t
    have hcell := congrFun (congrFun hst x) y
    rw [← hcell]
    unfold step
    rw [nbrCount_eq_count8]
    have hc8 : count8 (steps (t % p) S (x - 1) (y - 1)) (steps (t % p) S x (y - 1))
        (steps (t % p) S (x + 1) (y - 1)) (steps (t % p) S (x - 1) y)
        (steps (t % p) S (x + 1) y) (steps (t % p) S (x - 1) (y + 1))
        (steps (t % p) S x (y + 1)) (steps (t % p) S (x + 1) (y + 1)) =
      count8 (steps (t % p) S (x - 1) (y - 1)) (steps (t % p) S (x - 1) y)
        (steps (t % p) S (x - 1) (y + 1)) (steps (t % p) S x (y - 1))
        (steps (t % p) S x (y + 1)) (steps (t % p) S (x + 1) (y - 1))
        (steps (t % p) S (x + 1) y) (steps (t % p) S (x + 1) (y + 1)) := by
      unfold count8; ac_rfl
    rw [hc8]

/-- Helper for foldl preservation of CNF.eval = true. -/
theorem foldl_eval_true {α : Type} (a : Nat → Bool) (xs : List α) (f : CNF Nat → α → CNF Nat)
    (init : CNF Nat) (hinit : init.eval a = true)
    (hstep : ∀ acc x, x ∈ xs → acc.eval a = true → (f acc x).eval a = true) :
    (xs.foldl f init).eval a = true := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih (f init x) (hstep init x (by simp) hinit)
    intro acc y hy hacc
    exact hstep acc y (by simp [hy]) hacc

/-- Soundness of addInteriorTransitions. -/
theorem addInteriorTransitions_sat (p R : Nat) (S : Config)
    (hph : IsPhoenixOrbit S) (hper : IsPeriodic p S)
    (cnf : CNF Nat) (hcnf : cnf.eval (cfgAssign p R S) = true) :
    (addInteriorTransitions p R cnf).eval (cfgAssign p R S) = true := by
  unfold addInteriorTransitions
  apply foldl_eval_true _ _ _ _ hcnf
  intro acc t _ hacc
  apply foldl_eval_true _ _ _ _ hacc
  intro acc y hy hacc
  apply foldl_eval_true _ _ _ _ hacc
  intro acc x hx hacc
  rw [eval_addClauses, hacc, Bool.true_and]
  have hyb : -(R : Int) + 1 ≤ y ∧ y ≤ (R : Int) - 1 := by
    unfold intRange at hy
    rcases List.mem_map.1 hy with ⟨i, hi, rfl⟩
    have := List.mem_range.1 hi; omega
  have hxb : -(R : Int) + 1 ≤ x ∧ x ≤ (R : Int) - 1 := by
    unfold intRange at hx
    rcases List.mem_map.1 hx with ⟨i, hi, rfl⟩
    have := List.mem_range.1 hi; omega
  exact phoenixTransitionClauses_sat p R S hph hper t x y hxb hyb

/-- Add no-heavy-2x2 clauses for all 2×2 squares in [-R, R]^2 and transitions for each tick t,
    matching Python's exact loop order in solve_p5_orbit. -/
def addNoHeavyAndTransitions (p R : Nat) (cnf : CNF Nat) : CNF Nat :=
  let sqCoords := intRange (-(R : Int)) (2 * R)
  let intCoords := intRange (-(R : Int) + 1) (2 * R - 1)
  (List.range p).foldl (init := cnf) fun acc t =>
    let acc1 := sqCoords.foldl (init := acc) fun acc y =>
      sqCoords.foldl (init := acc) fun acc x =>
        let sq := [vid p R x y t, vid p R (x + 1) y t, vid p R x (y + 1) t, vid p R (x + 1) (y + 1) t]
        let cls := (choose 3 sq).map fun comb => comb.map fun v => (v, false)
        addClauses acc cls
    intCoords.foldl (init := acc1) fun acc y =>
      intCoords.foldl (init := acc) fun acc x =>
        let c := vid p R x y t
        let nxt := vid p R x y ((t + 1) % p)
        let nbrs : Fin 8 → Nat := fun i =>
          let (dx, dy) := nbrOffsetCol i
          vid p R (x + dx) (y + dy) t
        addClauses acc (phoenixTransitionClauses c nxt nbrs)

private theorem noHeavy_clauses_sat (a : Nat → Bool) (v0 v1 v2 v3 : Nat)
    (hnh : (if a v0 then 1 else 0) + (if a v1 then 1 else 0) +
           (if a v2 then 1 else 0) + (if a v3 then 1 else 0) < 3) :
    ((choose 3 [v0, v1, v2, v3]).map fun comb => comb.map fun v => (v, false)).all (evalLits a) = true := by
  cases h0 : a v0 <;> cases h1 : a v1 <;> cases h2 : a v2 <;> cases h3 : a v3 <;>
    simp_all [choose, evalLits]

theorem addNoHeavyAndTransitions_sat (p R : Nat) (S : Config)
    (hph : IsPhoenixOrbit S) (hper : IsPeriodic p S)
    (hnh : ∀ t x y, ¬ IsHeavy2x2 (steps t S) x y)
    (cnf : CNF Nat) (hcnf : cnf.eval (cfgAssign p R S) = true) :
    (addNoHeavyAndTransitions p R cnf).eval (cfgAssign p R S) = true := by
  unfold addNoHeavyAndTransitions
  apply foldl_eval_true _ _ _ _ hcnf
  intro acc t _ hacc
  have hacc1 : ((intRange (-(R : Int)) (2 * R)).foldl (init := acc) fun acc y =>
      (intRange (-(R : Int)) (2 * R)).foldl (init := acc) fun acc x =>
        let sq := [vid p R x y t, vid p R (x + 1) y t, vid p R x (y + 1) t, vid p R (x + 1) (y + 1) t]
        let cls := (choose 3 sq).map fun comb => comb.map fun v => (v, false)
        addClauses acc cls).eval (cfgAssign p R S) = true := by
    apply foldl_eval_true _ _ _ _ hacc
    intro acc y hy hacc
    apply foldl_eval_true _ _ _ _ hacc
    intro acc x hx hacc
    rw [eval_addClauses, hacc, Bool.true_and]
    have hyb : -(R : Int) ≤ y ∧ y + 1 ≤ (R : Int) := by
      unfold intRange at hy
      rcases List.mem_map.1 hy with ⟨i, hi, rfl⟩
      have := List.mem_range.1 hi; omega
    have hxb : -(R : Int) ≤ x ∧ x + 1 ≤ (R : Int) := by
      unfold intRange at hx
      rcases List.mem_map.1 hx with ⟨i, hi, rfl⟩
      have := List.mem_range.1 hi; omega
    apply noHeavy_clauses_sat
    rw [cfgAssign_vid p R S x y t (by omega) (by omega),
        cfgAssign_vid p R S (x + 1) y t (by omega) (by omega),
        cfgAssign_vid p R S x (y + 1) t (by omega) (by omega),
        cfgAssign_vid p R S (x + 1) (y + 1) t (by omega) (by omega)]
    have := hnh (t % p) x y
    unfold IsHeavy2x2 at this
    omega
  apply foldl_eval_true _ _ _ _ hacc1
  intro acc y hy hacc
  apply foldl_eval_true _ _ _ _ hacc
  intro acc x hx hacc
  rw [eval_addClauses, hacc, Bool.true_and]
  have hyb : -(R : Int) + 1 ≤ y ∧ y ≤ (R : Int) - 1 := by
    unfold intRange at hy
    rcases List.mem_map.1 hy with ⟨i, hi, rfl⟩
    have := List.mem_range.1 hi; omega
  have hxb : -(R : Int) + 1 ≤ x ∧ x ≤ (R : Int) - 1 := by
    unfold intRange at hx
    rcases List.mem_map.1 hx with ⟨i, hi, rfl⟩
    have := List.mem_range.1 hi; omega
  exact phoenixTransitionClauses_sat p R S hph hper t x y hxb hyb

/-- Sound wrapper: if parseLRATProof succeeds and LRAT.check returns true, then cnf.Unsat. -/
def verifyLRATStr (lratStr : String) (cnf : CNF Nat) : Bool :=
  match parseLRATProof lratStr.toUTF8 with
  | .ok proof => check proof cnf
  | .error _ => false

theorem verifyLRATStr_sound (lratStr : String) (cnf : CNF Nat)
    (h : verifyLRATStr lratStr cnf = true) : cnf.Unsat := by
  unfold verifyLRATStr at h
  cases hp : parseLRATProof lratStr.toUTF8 with
  | error e => rw [hp] at h; cases h
  | ok proof =>
    rw [hp] at h
    exact check_sound proof cnf h

end PhoenixOdd
