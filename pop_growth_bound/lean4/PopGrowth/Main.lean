import PopGrowth.Corners

namespace PopGrowth

private theorem mem_of_eq {S : List Cell} {p q : Cell} (h : p ∈ S) (h1 : p.1 = q.1) (h2 : p.2 = q.2) : q ∈ S := by
  have : p = q := Prod.ext h1 h2; rwa [← this]


-- Helper lemmas for D_oct and totalExcess
theorem inOct_of_mem {S : List Cell} (H : Hull S) {p : Cell} (hp : p ∈ S) :
    inOct H p = true := by
  simp only [inOct, inBox, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨H.hxmin p hp, H.hxmax p hp, H.hymin p hp, H.hymax p hp⟩,
         ⟨H.hsmin p hp, H.hsmax p hp, H.hdmin p hp, H.hdmax p hp⟩⟩

theorem oct_ge_one_of_dead {S : List Cell} (H : Hull S) {p : Cell}
    (hp : p ∈ S) (hdead : aliveNext S p = false) :
    1 ≤ ((deadPairs S).filter (fun pq => inOct H pq.2)).length := by
  have hdp : (p, p) ∈ deadPairs S := by
    rw [mem_deadPairs_iff]; exact ⟨hp, mem_nbhd3_self p, hdead⟩
  exact filter_length_ge_one_of_mem hdp (inOct_of_mem H hp)

theorem oct_ge_two_of_dead_with_nbr {S : List Cell} (H : Hull S) {p q : Cell}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) (hnb : p ∈ nbhd3 q)
    (hdead : aliveNext S p = false) :
    2 ≤ ((deadPairs S).filter (fun pq => inOct H pq.2)).length := by
  have hdp1 : (p, p) ∈ deadPairs S := by
    rw [mem_deadPairs_iff]; exact ⟨hp, mem_nbhd3_self p, hdead⟩
  have hdp2 : (q, p) ∈ deadPairs S := by
    rw [mem_deadPairs_iff]; exact ⟨hq, hnb, hdead⟩
  exact filter_length_ge_two_of_mem (by intro h; exact hne (Prod.mk.inj h).1)
    hdp1 (inOct_of_mem H hp) hdp2 (inOct_of_mem H hp)

theorem oct_ge_two_of_two_dead {S : List Cell} (H : Hull S) {p1 p2 : Cell}
    (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (hne : p1 ≠ p2)
    (hd1 : aliveNext S p1 = false) (hd2 : aliveNext S p2 = false) :
    2 ≤ ((deadPairs S).filter (fun pq => inOct H pq.2)).length := by
  have hdp1 : (p1, p1) ∈ deadPairs S := by
    rw [mem_deadPairs_iff]; exact ⟨hp1, mem_nbhd3_self p1, hd1⟩
  have hdp2 : (p2, p2) ∈ deadPairs S := by
    rw [mem_deadPairs_iff]; exact ⟨hp2, mem_nbhd3_self p2, hd2⟩
  exact filter_length_ge_two_of_mem (by intro h; exact hne (Prod.mk.inj h).1)
    hdp1 (inOct_of_mem H hp1) hdp2 (inOct_of_mem H hp2)

theorem oct_ge_three_of_dead_with_nbr_and_other {S : List Cell} (H : Hull S) {p q r : Cell}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hpr : p ≠ r)
    (hnb : p ∈ nbhd3 q) (hdp : aliveNext S p = false) (hdr : aliveNext S r = false) :
    3 ≤ ((deadPairs S).filter (fun pq => inOct H pq.2)).length := by
  have h1 : (p, p) ∈ (deadPairs S).filter (fun pq => inOct H pq.2) :=
    List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hp, mem_nbhd3_self p, hdp⟩, inOct_of_mem H hp⟩
  have h2 : (q, p) ∈ (deadPairs S).filter (fun pq => inOct H pq.2) :=
    List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hq, hnb, hdp⟩, inOct_of_mem H hp⟩
  have h3 : (r, r) ∈ (deadPairs S).filter (fun pq => inOct H pq.2) :=
    List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hr, mem_nbhd3_self r, hdr⟩, inOct_of_mem H hr⟩
  have hnd : ([(p, p), (q, p), (r, r)] : List (Cell × Cell)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.nodup_nil, and_true, not_or]
    simp [hpq, hpr]
  have hsub : ∀ x ∈ [(p, p), (q, p), (r, r)], x ∈ (deadPairs S).filter (fun pq => inOct H pq.2) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact nodup_length_le_of_subset hnd hsub

theorem oct_ge_four_of_two_dead_pairs {S : List Cell} (H : Hull S) {p1 q1 p2 q2 : Cell}
    (hp1 : p1 ∈ S) (hq1 : q1 ∈ S) (hp2 : p2 ∈ S) (hq2 : q2 ∈ S)
    (h12 : p1 ≠ p2) (hpq1 : p1 ≠ q1) (hpq2 : p2 ≠ q2)
    (hnb1 : p1 ∈ nbhd3 q1) (hnb2 : p2 ∈ nbhd3 q2)
    (hd1 : aliveNext S p1 = false) (hd2 : aliveNext S p2 = false) :
    4 ≤ ((deadPairs S).filter (fun pq => inOct H pq.2)).length := by
  have m1 : (p1, p1) ∈ (deadPairs S).filter (fun pq => inOct H pq.2) :=
    List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hp1, mem_nbhd3_self p1, hd1⟩, inOct_of_mem H hp1⟩
  have m2 : (q1, p1) ∈ (deadPairs S).filter (fun pq => inOct H pq.2) :=
    List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hq1, hnb1, hd1⟩, inOct_of_mem H hp1⟩
  have m3 : (p2, p2) ∈ (deadPairs S).filter (fun pq => inOct H pq.2) :=
    List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hp2, mem_nbhd3_self p2, hd2⟩, inOct_of_mem H hp2⟩
  have m4 : (q2, p2) ∈ (deadPairs S).filter (fun pq => inOct H pq.2) :=
    List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hq2, hnb2, hd2⟩, inOct_of_mem H hp2⟩
  have hnd : ([(p1, p1), (q1, p1), (p2, p2), (q2, p2)] : List (Cell × Cell)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.nodup_nil, and_true, not_or]
    simp [h12, hpq1, hpq2]
  have hsub : ∀ x ∈ [(p1, p1), (q1, p1), (p2, p2), (q2, p2)],
      x ∈ (deadPairs S).filter (fun pq => inOct H pq.2) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  exact nodup_length_le_of_subset hnd hsub

theorem oct_add_exc_ge_one {S : List Cell} (H : Hull S) {p : Cell}
    (hp : p ∈ S) (h4 : 4 ≤ count3 S p) :
    1 ≤ ((deadPairs S).filter (fun pq => inOct H pq.2)).length + totalExcess S := by
  cases hal : aliveNext S p
  · have := oct_ge_one_of_dead H hp hal; omega
  · have hmem : p ∈ step S := (mem_step_iff S p).mpr hal
    have hexc : 1 ≤ excess S p := by unfold excess; omega
    have hsum := sum_map_ge_length_of_subset (excess S) (L1 := [p]) (L2 := step S)
      (by simp) (by intro x hx; simp at hx; subst hx; exact hmem)
      (by intro x hx; simp at hx; subst hx; exact hexc)
    simp only [List.length_singleton] at hsum
    change 1 ≤ totalExcess S at hsum
    omega

theorem oct_add_exc_ge_two {S : List Cell} (H : Hull S) {p1 p2 : Cell}
    (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (hne : p1 ≠ p2)
    (h41 : 4 ≤ count3 S p1) (h42 : 4 ≤ count3 S p2) :
    2 ≤ ((deadPairs S).filter (fun pq => inOct H pq.2)).length + totalExcess S := by
  cases hal1 : aliveNext S p1 <;> cases hal2 : aliveNext S p2
  · have := oct_ge_two_of_two_dead H hp1 hp2 hne hal1 hal2; omega
  · have h1 := oct_ge_one_of_dead H hp1 hal1
    have h2 : 1 ≤ totalExcess S := by
      have hm := (mem_step_iff S p2).mpr hal2
      have := sum_map_ge_length_of_subset (excess S) (L1 := [p2]) (L2 := step S)
        (by simp) (by intro x hx; simp at hx; subst hx; exact hm)
        (by intro x hx; simp at hx; subst hx; unfold excess; omega)
      unfold totalExcess; simpa using this
    omega
  · have h1 := oct_ge_one_of_dead H hp2 hal2
    have h2 : 1 ≤ totalExcess S := by
      have hm := (mem_step_iff S p1).mpr hal1
      have := sum_map_ge_length_of_subset (excess S) (L1 := [p1]) (L2 := step S)
        (by simp) (by intro x hx; simp at hx; subst hx; exact hm)
        (by intro x hx; simp at hx; subst hx; unfold excess; omega)
      unfold totalExcess; simpa using this
    omega
  · have hm1 := (mem_step_iff S p1).mpr hal1
    have hm2 := (mem_step_iff S p2).mpr hal2
    have h2 : 2 ≤ totalExcess S := by
      have := sum_map_ge_length_of_subset (excess S) (L1 := [p1, p2]) (L2 := step S)
        (by simp [hne])
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> (unfold excess; omega))
      unfold totalExcess; simpa using this
    omega

-- Helper: if (S.filter P).length < 2, then P is satisfied by at most one element of S
theorem unique_of_filter_lt_two {S : List Cell} {P : Cell → Bool}
    (hlt : (S.filter P).length < 2) :
    ∀ p ∈ S, ∀ q ∈ S, P p = true → P q = true → p = q := by
  intro p hp q hq hPp hPq
  apply Classical.byContradiction; intro hne
  have hge := filter_length_ge_two_of_mem hne hp hPp hq hPq
  omega

-- Helper: a TL corner with k_T = 1 and k_L = 1 is ALWAYS dead in step S!
theorem TL_corner_dead {S : List Cell} (H : Hull S)
    (hcTL : (H.xmin, H.ymax) ∈ S)
    (hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q)
    (hkL : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmin → q.1 = H.xmin → p = q) :
    aliveNext S (H.xmin, H.ymax) = false := by
  apply aliveNext_false_of_count3_le_two
  apply Nat.le_trans (count3_le_of_subset (cand := [(H.xmin, H.ymax), (H.xmin + 1, H.ymax - 1)]) _) (by simp)
  intro x hxN hxS
  rw [mem_nbhd3_iff] at hxN
  have := H.hxmin x hxS; have := H.hymax x hxS
  by_cases h1 : x.1 = H.xmin
  · simp [hkL x hxS (H.xmin, H.ymax) hcTL h1 rfl]
  · by_cases h2 : x.2 = H.ymax
    · simp [hkT x hxS (H.xmin, H.ymax) hcTL h2 rfl]
    · have : x = (H.xmin + 1, H.ymax - 1) := Prod.ext (by omega) (by omega)
      simp [this]

-- Helper: a BR corner with k_B = 1 and k_R = 1 is ALWAYS dead in step S!
theorem BR_corner_dead {S : List Cell} (H : Hull S)
    (hcBR : (H.xmax, H.ymin) ∈ S)
    (hkB : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymin → q.2 = H.ymin → p = q)
    (hkR : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmax → q.1 = H.xmax → p = q) :
    aliveNext S (H.xmax, H.ymin) = false := by
  apply aliveNext_false_of_count3_le_two
  apply Nat.le_trans (count3_le_of_subset (cand := [(H.xmax, H.ymin), (H.xmax - 1, H.ymin + 1)]) _) (by simp)
  intro x hxN hxS
  rw [mem_nbhd3_iff] at hxN
  have := H.hxmax x hxS; have := H.hymin x hxS
  by_cases h1 : x.1 = H.xmax
  · simp [hkR x hxS (H.xmax, H.ymin) hcBR h1 rfl]
  · by_cases h2 : x.2 = H.ymin
    · simp [hkB x hxS (H.xmax, H.ymin) hcBR h2 rfl]
    · have : x = (H.xmax - 1, H.ymin + 1) := Prod.ext (by omega) (by omega)
      simp [this]

-- Helper: if xmax = xmin + 1 and ymax = ymin + 1 (2x2 box), then S.length ≤ 4
private theorem filter_map_map_length {α β γ : Type} (f : α → β) (g : β → γ)
    (P : γ → Bool) (Q : α → Bool) (S : List α) (h : ∀ x, P (g (f x)) = Q x) :
    (((S.map f).map g).filter P).length = (S.filter Q).length := by
  rw [List.filter_map, List.length_map, List.filter_map, List.length_map]
  congr 1; apply List.filter_congr; intro x _; exact h x

private theorem side_unique_y {S : List Cell} {y : Int}
    (hlt : (S.filter (fun p => decide (p.2 = y))).length < 2) :
    ∀ p ∈ S, ∀ q ∈ S, p.2 = y → q.2 = y → p = q :=
  fun p hp q hq h1 h2 => unique_of_filter_lt_two hlt p hp q hq (by simp [h1]) (by simp [h2])

private theorem side_unique_x {S : List Cell} {x : Int}
    (hlt : (S.filter (fun p => decide (p.1 = x))).length < 2) :
    ∀ p ∈ S, ∀ q ∈ S, p.1 = x → q.1 = x → p = q :=
  fun p hp q hq h1 h2 => unique_of_filter_lt_two hlt p hp q hq (by simp [h1]) (by simp [h2])

theorem box_2x2_length_le_4 {S : List Cell} (hnd : S.Nodup) (H : Hull S)
    (hW : H.xmax = H.xmin + 1) (hH : H.ymax = H.ymin + 1) :
    S.length ≤ 4 := by
  have hsub : ∀ p ∈ S, p ∈ [(H.xmin, H.ymin), (H.xmax, H.ymin), (H.xmin, H.ymax), (H.xmax, H.ymax)] := by
    intro p hp
    have := H.hxmin p hp; have := H.hxmax p hp
    have := H.hymin p hp; have := H.hymax p hp
    rcases p with ⟨px, py⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *
    omega
  exact nodup_length_le_of_subset hnd hsub

-- Helper: 3x3 center (xmin+1, ymin+1) with all 4 orthogonal neighbors in S has count3 ≥ 5 -> dead, giving D_oct ≥ 2!
theorem center_dead_of_plus {S : List Cell} (_H : Hull S) (x y : Int)
    (h0 : (x, y) ∈ S) (h1 : (x - 1, y) ∈ S) (h2 : (x + 1, y) ∈ S)
    (h3 : (x, y - 1) ∈ S) (h4 : (x, y + 1) ∈ S) :
    aliveNext S (x, y) = false := by
  apply aliveNext_false_of_count3_ge_five
  have hsub5 : ([(x, y), (x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)] : List Cell).length ≤ count3 S (x, y) := by
    apply count3_ge_of_subset
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, and_true, not_or]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
              ⟨by omega, by omega⟩, by omega, by simp⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> (rw [mem_nbhd3_iff]; omega)
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  simpa using hsub5

-- Helper: 4 distinct cells in nbhd3 p ∩ S gives 4 ≤ count3 S p
theorem count3_ge_4_of_four {S : List Cell} {p a b c d : Cell}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (haN : a ∈ nbhd3 p) (hbN : b ∈ nbhd3 p) (hcN : c ∈ nbhd3 p) (hdN : d ∈ nbhd3 p)
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hdS : d ∈ S) :
    4 ≤ count3 S p := by
  have hnd : ([a, b, c, d] : List Cell).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
    exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, by simp⟩
  have h := count3_ge_of_subset (S := S) (q := p) (sub := [a, b, c, d]) hnd
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  simpa using h

-- ============================================================================
-- THEOREM 1: |step S| ≤ 3|S| - 5 for ALL finite S with |S| ≥ 2!
-- ============================================================================
theorem pop_growth_3n_minus_5 {S : List Cell} (hnd : S.Nodup) (hlen : 2 ≤ S.length) :
    (step S).length ≤ 3 * S.length - 5 := by
  have hne : S ≠ [] := by intro h; subst h; simp at hlen
  let H := mkHull S hne
  by_cases hW : H.xmin = H.xmax
  · have := pop_growth_1d_vert hnd hlen H.xmin (fun p hp => by
      have := H.hxmin p hp; have := H.hxmax p hp; omega)
    omega
  by_cases hH : H.ymin = H.ymax
  · have := pop_growth_1d_horiz hnd hlen H.ymin (fun p hp => by
      have := H.hymin p hp; have := H.hymax p hp; omega)
    omega
  have hWlt : H.xmin < H.xmax := by
    rcases H.ex_xmin with ⟨p, hp, hpx⟩; have := H.hxmax p hp; omega
  have hHlt : H.ymin < H.ymax := by
    rcases H.ex_ymin with ⟨p, hp, hpy⟩; have := H.hymax p hp; omega
  -- Get strip defects and outside-box identity
  have ⟨hDT3, hDT6⟩ := top_strip_dead_ge hnd H
  have ⟨hDB3, hDB6⟩ := bot_strip_dead_ge hnd H
  have ⟨hDL3, hDL6⟩ := left_strip_dead_ge hnd H
  have ⟨hDR3, hDR6⟩ := right_strip_dead_ge hnd H
  have hDout := D_out_add_corners hnd H hWlt hHlt
  have h6reg := six_regions_sum_le H
  -- Short aliases
  let S_T := S.filter (fun p => decide (p.2 = H.ymax))
  let S_B := S.filter (fun p => decide (p.2 = H.ymin))
  let S_L := S.filter (fun p => decide (p.1 = H.xmin))
  let S_R := S.filter (fun p => decide (p.1 = H.xmax))
  let D_T := ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymax + 1))).length
  let D_B := ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymin - 1))).length
  let D_L := ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmin - 1))).length
  let D_R := ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmax + 1))).length
  let D_out := ((deadPairs S).filter (fun pq => !inBox H pq.2)).length
  let D_TR := ((deadPairs S).filter (fun pq => inTR H pq.2)).length
  let D_TL := ((deadPairs S).filter (fun pq => inTL H pq.2)).length
  let D_BR := ((deadPairs S).filter (fun pq => inBR H pq.2)).length
  let D_BL := ((deadPairs S).filter (fun pq => inBL H pq.2)).length
  let D_oct := ((deadPairs S).filter (fun pq => inOct H pq.2)).length
  let cTL := if (H.xmin, H.ymax) ∈ S then 1 else 0
  let cTR := if (H.xmax, H.ymax) ∈ S then 1 else 0
  let cBL := if (H.xmin, H.ymin) ∈ S then 1 else 0
  let cBR := if (H.xmax, H.ymin) ∈ S then 1 else 0
  have hPhi_ge : D_out + D_TR + D_TL + D_BR + D_BL + D_oct + totalExcess S ≤ Phi S := by
    unfold Phi; omega
  -- Helper: if S_T.length < 2 then cTL + cTR ≤ 1 (and similarly for B, L, R)
  have hcT : S_T.length < 2 → cTL + cTR ≤ 1 := by
    intro hlt
    by_cases h1 : (H.xmin, H.ymax) ∈ S <;> by_cases h2 : (H.xmax, H.ymax) ∈ S
    · have hu := unique_of_filter_lt_two hlt (H.xmin, H.ymax) h1 (H.xmax, H.ymax) h2 (by simp) (by simp)
      have := (Prod.mk.inj hu).1; omega
    · simp [cTL, cTR, h1, h2]
    · simp [cTL, cTR, h1, h2]
    · simp [cTL, cTR, h1, h2]
  have hcB : S_B.length < 2 → cBL + cBR ≤ 1 := by
    intro hlt
    by_cases h1 : (H.xmin, H.ymin) ∈ S <;> by_cases h2 : (H.xmax, H.ymin) ∈ S
    · have hu := unique_of_filter_lt_two hlt (H.xmin, H.ymin) h1 (H.xmax, H.ymin) h2 (by simp) (by simp)
      have := (Prod.mk.inj hu).1; omega
    · simp [cBL, cBR, h1, h2]
    · simp [cBL, cBR, h1, h2]
    · simp [cBL, cBR, h1, h2]
  have hcL : S_L.length < 2 → cTL + cBL ≤ 1 := by
    intro hlt
    by_cases h1 : (H.xmin, H.ymax) ∈ S <;> by_cases h2 : (H.xmin, H.ymin) ∈ S
    · have hu := unique_of_filter_lt_two hlt (H.xmin, H.ymax) h1 (H.xmin, H.ymin) h2 (by simp) (by simp)
      have := (Prod.mk.inj hu).2; omega
    · simp [cTL, cBL, h1, h2]
    · simp [cTL, cBL, h1, h2]
    · simp [cTL, cBL, h1, h2]
  have hcR : S_R.length < 2 → cTR + cBR ≤ 1 := by
    intro hlt
    by_cases h1 : (H.xmax, H.ymax) ∈ S <;> by_cases h2 : (H.xmax, H.ymin) ∈ S
    · have hu := unique_of_filter_lt_two hlt (H.xmax, H.ymax) h1 (H.xmax, H.ymin) h2 (by simp) (by simp)
      have := (Prod.mk.inj hu).2; omega
    · simp [cTR, cBR, h1, h2]
    · simp [cTR, cBR, h1, h2]
    · simp [cTR, cBR, h1, h2]
  have hcBound : cTL ≤ 1 ∧ cTR ≤ 1 ∧ cBL ≤ 1 ∧ cBR ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp [cTL, cTR, cBL, cBR]; split <;> omega)
  -- If ANY side has ≥ 2 cells: D_T + D_B + D_L + D_R ≥ 15 and C ≤ 4 (and if only 1 side ≥ 2, C ≤ 2 -> D_out ≥ 13!)
  by_cases h2 : 2 ≤ S_T.length ∨ 2 ≤ S_B.length ∨ 2 ≤ S_L.length ∨ 2 ≤ S_R.length
  · apply step_le_3n_sub_5_of_phi_ge_13 hnd
    by_cases hT : 2 ≤ S_T.length <;> by_cases hB : 2 ≤ S_B.length <;>
    by_cases hL : 2 ≤ S_L.length <;> by_cases hR : 2 ≤ S_R.length
    · have := hDT6 hT; have := hDB6 hB; have := hDL6 hL; have := hDR6 hR; omega
    · have := hDT6 hT; have := hDB6 hB; have := hDL6 hL; have := hcR (by omega); omega
    · have := hDT6 hT; have := hDB6 hB; have := hcL (by omega); have := hDR6 hR; omega
    · have := hDT6 hT; have := hDB6 hB; have := hcL (by omega); have := hcR (by omega); omega
    · have := hDT6 hT; have := hcB (by omega); have := hDL6 hL; have := hDR6 hR; omega
    · have := hDT6 hT; have := hcB (by omega); have := hDL6 hL; have := hcR (by omega); omega
    · have := hDT6 hT; have := hcB (by omega); have := hcL (by omega); have := hDR6 hR; omega
    · have := hDT6 hT; have := hcB (by omega); have := hcL (by omega); have := hcR (by omega); omega
    · have := hcT (by omega); have := hDB6 hB; have := hDL6 hL; have := hDR6 hR; omega
    · have := hcT (by omega); have := hDB6 hB; have := hDL6 hL; have := hcR (by omega); omega
    · have := hcT (by omega); have := hDB6 hB; have := hcL (by omega); have := hDR6 hR; omega
    · have := hcT (by omega); have := hDB6 hB; have := hcL (by omega); have := hcR (by omega); omega
    · have := hcT (by omega); have := hcB (by omega); have := hDL6 hL; have := hDR6 hR; omega
    · have := hcT (by omega); have := hcB (by omega); have := hDL6 hL; have := hcR (by omega); omega
    · have := hcT (by omega); have := hcB (by omega); have := hcL (by omega); have := hDR6 hR; omega
    · exfalso; rcases h2 with h | h | h | h <;> omega
  · -- All 4 sides have length < 2 (Case C)!
    have hT1 : S_T.length < 2 := by omega
    have hB1 : S_B.length < 2 := by omega
    have hL1 : S_L.length < 2 := by omega
    have hR1 : S_R.length < 2 := by omega
    have hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q :=
      fun p hp q hq h1 h2 => unique_of_filter_lt_two hT1 p hp q hq (by simp [h1]) (by simp [h2])
    have hkB : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymin → q.2 = H.ymin → p = q :=
      fun p hp q hq h1 h2 => unique_of_filter_lt_two hB1 p hp q hq (by simp [h1]) (by simp [h2])
    have hkL : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmin → q.1 = H.xmin → p = q :=
      fun p hp q hq h1 h2 => unique_of_filter_lt_two hL1 p hp q hq (by simp [h1]) (by simp [h2])
    have hkR : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmax → q.1 = H.xmax → p = q :=
      fun p hp q hq h1 h2 => unique_of_filter_lt_two hR1 p hp q hq (by simp [h1]) (by simp [h2])
    have hC_T := hcT hT1; have hC_B := hcB hB1; have hC_L := hcL hL1; have hC_R := hcR hR1
    -- Split on whether any corner is in S:
    by_cases hTL : (H.xmin, H.ymax) ∈ S
    · have hcTR0 : (H.xmax, H.ymax) ∉ S := fun hm => by
        have := hkT _ hTL _ hm rfl rfl; have := (Prod.mk.inj this).1; omega
      have hcBL0 : (H.xmin, H.ymin) ∉ S := fun hm => by
        have := hkL _ hTL _ hm rfl rfl; have := (Prod.mk.inj this).2; omega
      have hnotLTR : ¬ L_TR S H := fun ⟨h1, h2, _⟩ => by
        have h1' := hkT _ hTL _ h1 rfl rfl
        have hx : H.xmin = H.xmax - 1 := (Prod.mk.inj h1').1
        have h2' : (H.xmin, H.ymax - 1) ∈ S := by rwa [← hx] at h2
        have := hkL _ hTL _ h2' rfl rfl; have := (Prod.mk.inj this).2; omega
      have hnotLBL : ¬ L_BL S H := fun ⟨_, h2, h3⟩ => by
        have h3' := hkL _ hTL _ h3 rfl rfl
        have hy : H.ymax = H.ymin + 1 := (Prod.mk.inj h3').2
        have h2' : (H.xmin + 1, H.ymax) ∈ S := by rwa [← hy] at h2
        have := hkT _ hTL _ h2' rfl rfl; have := (Prod.mk.inj this).1; omega
      have hTR1 := corner_TR_ge_one H hWlt hHlt hcTR0 hnotLTR
      have hBL1 := corner_BL_ge_one hnd H hWlt hHlt hcBL0 hnotLBL
      have hdeadTL := TL_corner_dead H hTL hkT hkL
      have hoct1 := oct_ge_one_of_dead H hTL hdeadTL
      by_cases hBR : (H.xmax, H.ymin) ∈ S
      · have hdeadBR := BR_corner_dead H hBR hkB hkR
        have hne : (H.xmin, H.ymax) ≠ (H.xmax, H.ymin) := by intro h; have := (Prod.mk.inj h).1; omega
        have hoct2 := oct_ge_two_of_two_dead H hTL hBR hne hdeadTL hdeadBR
        apply step_le_3n_sub_5_of_phi_ge_13 hnd; omega
      · have hcBR0 : cBR = 0 := by simp [cBR, hBR]
        apply step_le_3n_sub_5_of_phi_ge_13 hnd; omega
    · by_cases hTR : (H.xmax, H.ymax) ∈ S
      · -- Symmetric to hTL via flipX!
        rw [← step_length_flipX]
        -- Just prove directly: D_TL ≥ 1, D_BR ≥ 1, pTR dead (+1), and if cBL=1 then pBL dead (+2)!
        have hcTL0 : (H.xmin, H.ymax) ∉ S := hTL
        have hcBR0 : (H.xmax, H.ymin) ∉ S := fun hm => by
          have := hkR _ hTR _ hm rfl rfl; have := (Prod.mk.inj this).2; omega
        have hnotLTL : ¬ L_TL S H := fun ⟨h1, h2, _⟩ => by
          have h1' := hkT _ hTR _ h1 rfl rfl
          have hx : H.xmax = H.xmin + 1 := (Prod.mk.inj h1').1
          have h2' : (H.xmax, H.ymax - 1) ∈ S := by rwa [← hx] at h2
          have := hkR _ hTR _ h2' rfl rfl; have := (Prod.mk.inj this).2; omega
        have hnotLBR : ¬ L_BR S H := fun ⟨_, h2, h3⟩ => by
          have h3' := hkR _ hTR _ h3 rfl rfl
          have hy : H.ymax = H.ymin + 1 := (Prod.mk.inj h3').2
          have h2' : (H.xmax - 1, H.ymax) ∈ S := by rwa [← hy] at h2
          have := hkT _ hTR _ h2' rfl rfl; have := (Prod.mk.inj this).1; omega
        have hTL1 := corner_TL_ge_one hnd H hWlt hHlt hcTL0 hnotLTL
        have hBR1 := corner_BR_ge_one hnd H hWlt hHlt hcBR0 hnotLBR
        have hdeadTR : aliveNext S (H.xmax, H.ymax) = false := by
          apply aliveNext_false_of_count3_le_two
          apply Nat.le_trans (count3_le_of_subset (cand := [(H.xmax, H.ymax), (H.xmax - 1, H.ymax - 1)]) _) (by simp)
          intro x hxN hxS; rw [mem_nbhd3_iff] at hxN
          have := H.hxmax x hxS; have := H.hymax x hxS
          by_cases h1 : x.1 = H.xmax
          · simp [hkR x hxS (H.xmax, H.ymax) hTR h1 rfl]
          · by_cases h2 : x.2 = H.ymax
            · simp [hkT x hxS (H.xmax, H.ymax) hTR h2 rfl]
            · have : x = (H.xmax - 1, H.ymax - 1) := Prod.ext (by omega) (by omega); simp [this]
        have hoct1 := oct_ge_one_of_dead H hTR hdeadTR
        rw [step_length_flipX]
        by_cases hBL : (H.xmin, H.ymin) ∈ S
        · have hdeadBL : aliveNext S (H.xmin, H.ymin) = false := by
            apply aliveNext_false_of_count3_le_two
            apply Nat.le_trans (count3_le_of_subset (cand := [(H.xmin, H.ymin), (H.xmin + 1, H.ymin + 1)]) _) (by simp)
            intro x hxN hxS; rw [mem_nbhd3_iff] at hxN
            have := H.hxmin x hxS; have := H.hymin x hxS
            by_cases h1 : x.1 = H.xmin
            · simp [hkL x hxS (H.xmin, H.ymin) hBL h1 rfl]
            · by_cases h2 : x.2 = H.ymin
              · simp [hkB x hxS (H.xmin, H.ymin) hBL h2 rfl]
              · have : x = (H.xmin + 1, H.ymin + 1) := Prod.ext (by omega) (by omega); simp [this]
          have hne : (H.xmax, H.ymax) ≠ (H.xmin, H.ymin) := by intro h; have := (Prod.mk.inj h).1; omega
          have hoct2 := oct_ge_two_of_two_dead H hTR hBL hne hdeadTR hdeadBL
          apply step_le_3n_sub_5_of_phi_ge_13 hnd; omega
        · have hcBL0 : cBL = 0 := by simp [cBL, hBL]
          apply step_le_3n_sub_5_of_phi_ge_13 hnd; omega
      · -- Neither TL nor TR is in S!
        have hcTL0 : cTL = 0 := by simp [cTL, hTL]
        have hcTR0 : cTR = 0 := by simp [cTR, hTR]
        by_cases hBL : (H.xmin, H.ymin) ∈ S
        · have hcBR0 : cBR = 0 := by
            have : (H.xmax, H.ymin) ∉ S := fun hm => by
              have := hkB _ hBL _ hm rfl rfl; have := (Prod.mk.inj this).1; omega
            simp [cBR, this]
          have hnotLTL : ¬ L_TL S H := fun ⟨_, h2, h3⟩ => by
            have h3' := hkL _ hBL _ h3 rfl rfl
            have hy : H.ymin = H.ymax - 1 := (Prod.mk.inj h3').2
            have h2' : (H.xmin + 1, H.ymin) ∈ S := by rwa [← hy] at h2
            have := hkB _ hBL _ h2' rfl rfl; have := (Prod.mk.inj this).1; omega
          have hnotLBR : ¬ L_BR S H := fun ⟨h1, h2, _⟩ => by
            have h1' := hkB _ hBL _ h1 rfl rfl
            have hx : H.xmin = H.xmax - 1 := (Prod.mk.inj h1').1
            have h2' : (H.xmin, H.ymin + 1) ∈ S := by rwa [← hx] at h2
            have := hkL _ hBL _ h2' rfl rfl; have := (Prod.mk.inj this).2; omega
          have hTL1 := corner_TL_ge_one hnd H hWlt hHlt hTL hnotLTL
          have hBR1 := corner_BR_ge_one hnd H hWlt hHlt (by
            intro hm; have := hkB _ hBL _ hm rfl rfl; have := (Prod.mk.inj this).1; omega) hnotLBR
          apply step_le_3n_sub_5_of_phi_ge_13 hnd; omega
        · have hcBL0 : cBL = 0 := by simp [cBL, hBL]
          by_cases hBR : (H.xmax, H.ymin) ∈ S
          · have hnotLTR : ¬ L_TR S H := fun ⟨_, h2, h3⟩ => by
              have h3' := hkR _ hBR _ h3 rfl rfl
              have hy : H.ymin = H.ymax - 1 := (Prod.mk.inj h3').2
              have h2' : (H.xmax - 1, H.ymin) ∈ S := by rwa [← hy] at h2
              have := hkB _ hBR _ h2' rfl rfl; have := (Prod.mk.inj this).1; omega
            have hnotLBL : ¬ L_BL S H := fun ⟨h1, h2, _⟩ => by
              have h1' := hkB _ hBR _ h1 rfl rfl
              have hx : H.xmax = H.xmin + 1 := (Prod.mk.inj h1').1
              have h2' : (H.xmax, H.ymin + 1) ∈ S := by rwa [← hx] at h2
              have := hkR _ hBR _ h2' rfl rfl; have := (Prod.mk.inj this).2; omega
            have hTR1 := corner_TR_ge_one H hWlt hHlt hTR hnotLTR
            have hBL1 := corner_BL_ge_one hnd H hWlt hHlt hBL hnotLBL
            apply step_le_3n_sub_5_of_phi_ge_13 hnd; omega
          · -- C = 0!
            have hcBR0 : cBR = 0 := by simp [cBR, hBR]
            by_cases hLTR : L_TR S H
            · by_cases hLTL : L_TL S H
              · -- Both L_TR and L_TL: xmax - 1 = xmin + 1 (W = 3), (xmin+1, ymax) has 4 in nbhd3!
                have hx : H.xmax - 1 = H.xmin + 1 :=
                  (Prod.mk.inj (hkT _ hLTR.1 _ hLTL.1 rfl rfl)).1
                have h4 : 4 ≤ count3 S (H.xmin + 1, H.ymax) := by
                  have hR' : (H.xmin + 2, H.ymax - 1) ∈ S := by
                    have e : H.xmin + 2 = H.xmax := by omega
                    rw [e]; exact hLTR.2.2
                  exact count3_ge_4_of_four
                    (a := (H.xmin + 1, H.ymax)) (b := (H.xmin, H.ymax - 1))
                    (c := (H.xmin + 1, H.ymax - 1)) (d := (H.xmin + 2, H.ymax - 1))
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).2; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                    (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                    hLTL.1 hLTL.2.2 hLTL.2.1 hR'
                have h1 := oct_add_exc_ge_one H hLTL.1 h4
                apply step_le_3n_sub_5_of_phi_ge_13 hnd; omega
              · have hTL1 := corner_TL_ge_one hnd H hWlt hHlt hTL hLTL
                apply step_le_3n_sub_5_of_phi_ge_13 hnd; omega
            · have hTR1 := corner_TR_ge_one H hWlt hHlt hTR hLTR
              apply step_le_3n_sub_5_of_phi_ge_13 hnd; omega

theorem pop_growth_n3 {S : List Cell} (hnd : S.Nodup) (hlen : S.length = 3) :
    (step S).length ≤ 4 := by
  have := pop_growth_3n_minus_5 hnd (by omega); omega

theorem pop_growth_n4 {S : List Cell} (hnd : S.Nodup) (hlen : S.length = 4) :
    (step S).length ≤ 7 := by
  have := pop_growth_3n_minus_5 hnd (by omega); omega

-- ============================================================================
-- CASE A: k_B ≥ 2, k_R ≥ 2, k_T = 1, k_L = 1, W ≥ 2, H ≥ 2, |S| ≥ 5
-- ============================================================================
theorem caseA_3n_minus_6 {S : List Cell} (hnd : S.Nodup) (hlen : 5 ≤ S.length)
    (H : Hull S) (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hB : 2 ≤ (S.filter (fun p => decide (p.2 = H.ymin))).length)
    (hR : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmax))).length)
    (hT : (S.filter (fun p => decide (p.2 = H.ymax))).length < 2)
    (hL : (S.filter (fun p => decide (p.1 = H.xmin))).length < 2) :
    (step S).length ≤ 3 * S.length - 6 := by
  apply step_le_3n_sub_6_of_phi_ge_16 hnd
  have ⟨hDT3, _⟩ := top_strip_dead_ge hnd H
  have ⟨_, hDB6⟩ := bot_strip_dead_ge hnd H
  have ⟨hDL3, _⟩ := left_strip_dead_ge hnd H
  have ⟨_, hDR6⟩ := right_strip_dead_ge hnd H
  have hDB := hDB6 hB; have hDR := hDR6 hR
  have hDout := D_out_add_corners hnd H hW hH
  have h6reg := six_regions_sum_le H
  have hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q :=
    fun p hp q hq h1 h2 => unique_of_filter_lt_two hT p hp q hq (by simp [h1]) (by simp [h2])
  have hkL : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmin → q.1 = H.xmin → p = q :=
    fun p hp q hq h1 h2 => unique_of_filter_lt_two hL p hp q hq (by simp [h1]) (by simp [h2])
  -- Check if cTR = cBL = cBR = 1 (otherwise C ≤ 2, so D_out ≥ 16!)
  by_cases hTR : (H.xmax, H.ymax) ∈ S
  · by_cases hBL : (H.xmin, H.ymin) ∈ S
    · by_cases hBR : (H.xmax, H.ymin) ∈ S
      · have hTL0 : (H.xmin, H.ymax) ∉ S := fun hm => by
          have := hkT _ hTR _ hm rfl rfl; have := (Prod.mk.inj this).1; omega
        -- Need D_oct + totalExcess ≥ 1 (or D_R ≥ 9 or D_B ≥ 9)!
        cases halTR : aliveNext S (H.xmax, H.ymax)
        · have hoct := oct_ge_one_of_dead H hTR halTR
          unfold Phi; dsimp only at hDout; simp [hTL0, hTR, hBL, hBR] at hDout; omega
        · -- (xmax, ymax) is alive -> count3 ≥ 3 -> BOTH (xmax-1, ymax-1) and (xmax, ymax-1) ∈ S!
          have h3 := count3_ge_3_of_aliveNext halTR
          have hsub : ∀ p ∈ nbhd3 (H.xmax, H.ymax), p ∈ S →
              p ∈ [(H.xmax, H.ymax), (H.xmax - 1, H.ymax - 1), (H.xmax, H.ymax - 1)] := by
            intro p hpN hpS; rw [mem_nbhd3_iff] at hpN
            have := H.hxmax p hpS; have := H.hymax p hpS
            by_cases hpy : p.2 = H.ymax
            · simp [hkT p hpS (H.xmax, H.ymax) hTR hpy rfl]
            · have hy : p.2 = H.ymax - 1 := by omega
              rcases p with ⟨px, py⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *; omega
          have hm1 : (H.xmax - 1, H.ymax - 1) ∈ S := by
            apply Classical.byContradiction; intro hna
            have hle := count3_le_of_subset (S := S) (q := (H.xmax, H.ymax))
              (cand := [(H.xmax, H.ymax), (H.xmax, H.ymax - 1)]) (fun p hpN hpS => by
                have := hsub p hpN hpS; simp at this ⊢
                rcases this with rfl | rfl | rfl
                · left; rfl
                · exact absurd hpS hna
                · right; rfl)
            simp at hle; omega
          have hm2 : (H.xmax, H.ymax - 1) ∈ S := by
            apply Classical.byContradiction; intro hna
            have hle := count3_le_of_subset (S := S) (q := (H.xmax, H.ymax))
              (cand := [(H.xmax, H.ymax), (H.xmax - 1, H.ymax - 1)]) (fun p hpN hpS => by
                have := hsub p hpN hpS; simp at this ⊢
                rcases this with rfl | rfl | rfl
                · left; rfl
                · right; rfl
                · exact absurd hpS hna)
            simp at hle; omega
          by_cases hH3 : H.ymin + 1 < H.ymax
          · -- H ≥ 3! Check if (xmax, ymax - 2) ∈ S
            by_cases hm3 : (H.xmax, H.ymax - 2) ∈ S
            · have h4 : 4 ≤ count3 S (H.xmax, H.ymax - 1) := count3_ge_4_of_four
                (a := (H.xmax, H.ymax - 1)) (b := (H.xmax, H.ymax))
                (c := (H.xmax - 1, H.ymax - 1)) (d := (H.xmax, H.ymax - 2))
                (by intro h; have := (Prod.mk.inj h).2; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).2; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).2; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                hm2 hTR hm1 hm3
              have h1 := oct_add_exc_ge_one H hm2 h4
              unfold Phi; dsimp only at hDout; simp [hTL0, hTR, hBL, hBR] at hDout; omega
            · -- (xmax, ymax - 2) ∉ S: then (xmax, ymax), (xmax, ymax-1), (xmax, ymin) give D_R ≥ 9!
              have hDR9 : 9 ≤ ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmax + 1))).length :=
                right_strip_dead_ge_9 hnd H
                  (H.xmax, H.ymax) (H.xmax, H.ymax - 1) (H.xmax, H.ymin)
                  (by intro h; have := (Prod.mk.inj h).2; omega)
                  (by intro h; have := (Prod.mk.inj h).2; omega)
                  (by intro h; have := (Prod.mk.inj h).2; omega)
                  ⟨hTR, rfl⟩ ⟨hm2, rfl⟩ ⟨hBR, rfl⟩
                  (Or.inr (fun hm => by have := H.hymax _ hm; simp at this; omega))
                  (Or.inl (fun hm => hm3 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                  (Or.inl (fun hm => by have := H.hymin _ hm; simp at this; omega))
              unfold Phi; dsimp only at hDout; simp [hTL0, hTR, hBL, hBR] at hDout; omega
          · -- H = 2 (ymax = ymin + 1)!
            have hHeq : H.ymax = H.ymin + 1 := by omega
            by_cases hW3 : H.xmin + 1 < H.xmax
            · -- W ≥ 3! Note (xmax-1, ymin) = (xmax-1, ymax-1) ∈ S!
              have hm1' : (H.xmax - 1, H.ymin) ∈ S := by
                have e : H.ymax - 1 = H.ymin := by omega
                rwa [e] at hm1
              by_cases hm3 : (H.xmax - 2, H.ymin) ∈ S
              · have h4 : 4 ≤ count3 S (H.xmax - 1, H.ymin) := count3_ge_4_of_four
                  (a := (H.xmax - 1, H.ymin)) (b := (H.xmax, H.ymin))
                  (c := (H.xmax, H.ymax)) (d := (H.xmax - 2, H.ymin))
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).2; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                  (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                  hm1' hBR hTR hm3
                have h1 := oct_add_exc_ge_one H hm1' h4
                unfold Phi; dsimp only at hDout; simp [hTL0, hTR, hBL, hBR] at hDout; omega
              · -- (xmax - 2, ymin) ∉ S! Since hBL = (xmin, ymin) ∈ S, we have xmin < xmax - 2!
                have hxmin_lt : H.xmin < H.xmax - 2 := by
                  have hne : H.xmin ≠ H.xmax - 2 := fun h => hm3 (h ▸ hBL)
                  omega
                have hDB9 : 9 ≤ ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymin - 1))).length :=
                  bot_strip_dead_ge_9 hnd H
                    (H.xmin, H.ymin) (H.xmax - 1, H.ymin) (H.xmax, H.ymin)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    ⟨hBL, rfl⟩ ⟨hm1', rfl⟩ ⟨hBR, rfl⟩
                    (Or.inl (fun hm => by have := H.hxmin _ hm; simp at this; omega))
                    (Or.inl (fun hm => hm3 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                    (Or.inr (fun hm => by have := H.hxmax _ hm; simp at this; omega))
                unfold Phi; dsimp only at hDout; simp [hTL0, hTR, hBL, hBR] at hDout; omega
            · -- W = 2, H = 2 -> S.length ≤ 4, contradicts hlen ≥ 5!
              have := box_2x2_length_le_4 hnd H (by omega) hHeq; omega
      · -- cBR = 0 -> C ≤ 2 (since cTL + cTR ≤ 1 and cTL + cBL ≤ 1)
        have hTL0 : (H.xmin, H.ymax) ∉ S := fun hm => by
          have := hkT _ hTR _ hm rfl rfl; have := (Prod.mk.inj this).1; omega
        unfold Phi; dsimp only at hDout; simp [hTL0, hTR, hBL, hBR] at hDout; omega
    · -- cBL = 0 -> C ≤ 2
      have hTL0 : (H.xmin, H.ymax) ∉ S := fun hm => by
        have := hkT _ hTR _ hm rfl rfl; have := (Prod.mk.inj this).1; omega
      have hcBR : (if (H.xmax, H.ymin) ∈ S then 1 else 0) ≤ 1 := by split <;> omega
      unfold Phi; dsimp only at hDout; simp [hTL0, hTR, hBL] at hDout; omega
  · -- cTR = 0 -> C ≤ 2 (since cTL + cBL ≤ 1 and cBR ≤ 1)
    by_cases hTL : (H.xmin, H.ymax) ∈ S
    · have hBL0 : (H.xmin, H.ymin) ∉ S := fun hm => by
        have := hkL _ hTL _ hm rfl rfl; have := (Prod.mk.inj this).2; omega
      have hcBR : (if (H.xmax, H.ymin) ∈ S then 1 else 0) ≤ 1 := by split <;> omega
      unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL0] at hDout; omega
    · have hcBL : (if (H.xmin, H.ymin) ∈ S then 1 else 0) ≤ 1 := by split <;> omega
      have hcBR : (if (H.xmax, H.ymin) ∈ S then 1 else 0) ≤ 1 := by split <;> omega
      unfold Phi; dsimp only at hDout; simp [hTL, hTR] at hDout; omega

-- ============================================================================
-- CASE B: k_B ≥ 2, k_T = 1, k_L = 1, k_R = 1, W ≥ 2, H ≥ 2, |S| ≥ 5
-- ============================================================================
theorem caseB_3n_minus_6 {S : List Cell} (hnd : S.Nodup) (hlen : 5 ≤ S.length)
    (H : Hull S) (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hB : 2 ≤ (S.filter (fun p => decide (p.2 = H.ymin))).length)
    (hT : (S.filter (fun p => decide (p.2 = H.ymax))).length < 2)
    (hL : (S.filter (fun p => decide (p.1 = H.xmin))).length < 2)
    (hR : (S.filter (fun p => decide (p.1 = H.xmax))).length < 2) :
    (step S).length ≤ 3 * S.length - 6 := by
  have ⟨hDT3, _⟩ := top_strip_dead_ge hnd H
  have ⟨_, hDB6⟩ := bot_strip_dead_ge hnd H
  have ⟨hDL3, _⟩ := left_strip_dead_ge hnd H
  have ⟨hDR3, _⟩ := right_strip_dead_ge hnd H
  have hDB := hDB6 hB
  have hDout := D_out_add_corners hnd H hW hH
  have h6reg := six_regions_sum_le H
  have hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q :=
    fun p hp q hq h1 h2 => unique_of_filter_lt_two hT p hp q hq (by simp [h1]) (by simp [h2])
  have hkL : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmin → q.1 = H.xmin → p = q :=
    fun p hp q hq h1 h2 => unique_of_filter_lt_two hL p hp q hq (by simp [h1]) (by simp [h2])
  have hkR : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmax → q.1 = H.xmax → p = q :=
    fun p hp q hq h1 h2 => unique_of_filter_lt_two hR p hp q hq (by simp [h1]) (by simp [h2])
  -- Subcase 1: cTL = 1
  by_cases hTL : (H.xmin, H.ymax) ∈ S
  · have hTR0 : (H.xmax, H.ymax) ∉ S := fun hm => by
      have := hkT _ hTL _ hm rfl rfl; have := (Prod.mk.inj this).1; omega
    have hBL0 : (H.xmin, H.ymin) ∉ S := fun hm => by
      have := hkL _ hTL _ hm rfl rfl; have := (Prod.mk.inj this).2; omega
    by_cases hiso : (H.xmin + 1, H.ymax - 1) ∈ S
    · have hdeadTL := TL_corner_dead H hTL hkT hkL
      have hoct2 := oct_ge_two_of_dead_with_nbr H hTL hiso
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by rw [mem_nbhd3_iff]; dsimp; omega) hdeadTL
      by_cases hBR : (H.xmax, H.ymin) ∈ S
      · by_cases hW3 : H.xmin + 1 < H.xmax
        · have hnotLTR : ¬ L_TR S H := fun ⟨h1, _, _⟩ => by
            have := hkT _ hTL _ h1 rfl rfl; have := (Prod.mk.inj this).1; omega
          have hTR1 := corner_TR_ge_one H hW hH hTR0 hnotLTR
          apply step_le_3n_sub_6_of_phi_ge_16 hnd
          unfold Phi; dsimp only at hDout; simp [hTL, hTR0, hBL0, hBR] at hDout; omega
        · -- W = 2: hiso = (xmax, ymax - 1) ∈ S and hBR = (xmax, ymin) ∈ S -> ymax - 1 = ymin -> 2x2 box!
          have hWeq : H.xmax = H.xmin + 1 := by omega
          have hiso' : (H.xmax, H.ymax - 1) ∈ S := by rwa [← hWeq] at hiso
          have hy := (Prod.mk.inj (hkR _ hiso' _ hBR rfl rfl)).2
          have := box_2x2_length_le_4 hnd H hWeq (by omega); omega
      · apply step_le_3n_sub_6_of_phi_ge_16 hnd
        unfold Phi; dsimp only at hDout; simp [hTL, hTR0, hBL0, hBR] at hDout; omega
    · -- Isolated TL corner! |step S| ≤ |step (S.erase pTL)| + 1 ≤ 3(|S|-1) - 5 + 1 = 3|S| - 7!
      have h1 := isolated_TL_step_le hnd H hTL hiso hkT hkL
      have hlen' : (S.erase (H.xmin, H.ymax)).length = S.length - 1 := by
        rw [List.length_erase_of_mem hTL]
      have hnd' : (S.erase (H.xmin, H.ymax)).Nodup := hnd.erase _
      have h2 := pop_growth_3n_minus_5 hnd' (by omega)
      omega
  -- Subcase 2: cTR = 1 (symmetric to Subcase 1 via flipX!)
  by_cases hTR : (H.xmax, H.ymax) ∈ S
  · rw [← step_length_flipX]
    have hndX := map_invol_nodup flipX_invol hnd
    have hTLX : ((hullFlipX H).xmin, (hullFlipX H).ymax) ∈ S.map flipX := by
      have e : flipX (H.xmax, H.ymax) = ((hullFlipX H).xmin, (hullFlipX H).ymax) := rfl
      exact e ▸ (mem_map_invol flipX_invol S _).mpr hTR
    have hkTX : ∀ p ∈ S.map flipX, ∀ q ∈ S.map flipX, p.2 = (hullFlipX H).ymax → q.2 = (hullFlipX H).ymax → p = q := by
      intro a ha b hb h1 h2
      rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩; rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
      simp [hkT a0 ha0 b0 hb0 h1 h2]
    have hkLX : ∀ p ∈ S.map flipX, ∀ q ∈ S.map flipX, p.1 = (hullFlipX H).xmin → q.1 = (hullFlipX H).xmin → p = q := by
      intro a ha b hb h1 h2
      rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩; rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
      simp only [flipX, hullFlipX] at h1 h2; simp [hkR a0 ha0 b0 hb0 (by omega) (by omega)]
    have hkRX : ∀ p ∈ S.map flipX, ∀ q ∈ S.map flipX, p.1 = (hullFlipX H).xmax → q.1 = (hullFlipX H).xmax → p = q := by
      intro a ha b hb h1 h2
      rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩; rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
      simp only [flipX, hullFlipX] at h1 h2; simp [hkL a0 ha0 b0 hb0 (by omega) (by omega)]
    by_cases hiso : ((hullFlipX H).xmin + 1, (hullFlipX H).ymax - 1) ∈ S.map flipX
    · have hdeadTL := TL_corner_dead (hullFlipX H) hTLX hkTX hkLX
      have hoct2 := oct_ge_two_of_dead_with_nbr (hullFlipX H) hTLX hiso
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by rw [mem_nbhd3_iff]; dsimp; omega) hdeadTL
      have hWX : (hullFlipX H).xmin < (hullFlipX H).xmax := by simp [hullFlipX]; omega
      have hDoutX := D_out_add_corners hndX (hullFlipX H) hWX hH
      have h6X := six_regions_sum_le (hullFlipX H)
      have ⟨hDTX, _⟩ := top_strip_dead_ge hndX (hullFlipX H)
      have ⟨_, hDBX6⟩ := bot_strip_dead_ge hndX (hullFlipX H)
      have ⟨hDLX, _⟩ := left_strip_dead_ge hndX (hullFlipX H)
      have ⟨hDRX, _⟩ := right_strip_dead_ge hndX (hullFlipX H)
      have hBX : 2 ≤ ((S.map flipX).filter (fun p => decide (p.2 = (hullFlipX H).ymin))).length := by
        rw [List.filter_map, List.length_map]; exact hB
      have hDBX := hDBX6 hBX
      have hTR0X : ((hullFlipX H).xmax, (hullFlipX H).ymax) ∉ S.map flipX := fun hm => by
        have := hkTX _ hTLX _ hm rfl rfl; have := (Prod.mk.inj this).1; omega
      have hBL0X : ((hullFlipX H).xmin, (hullFlipX H).ymin) ∉ S.map flipX := fun hm => by
        have := hkLX _ hTLX _ hm rfl rfl; have := (Prod.mk.inj this).2; simp [hullFlipX] at this; omega
      by_cases hBRX : ((hullFlipX H).xmax, (hullFlipX H).ymin) ∈ S.map flipX
      · by_cases hW3 : (hullFlipX H).xmin + 1 < (hullFlipX H).xmax
        · have hnotLTR : ¬ L_TR (S.map flipX) (hullFlipX H) := fun ⟨h1, _, _⟩ => by
            have := hkTX _ hTLX _ h1 rfl rfl; have := (Prod.mk.inj this).1; omega
          have hTR1 := corner_TR_ge_one (hullFlipX H) hWX hH hTR0X hnotLTR
          have hres := step_le_3n_sub_6_of_phi_ge_16 hndX (by
            unfold Phi; dsimp only at h6X hDoutX; simp only [hTLX, hTR0X, hBL0X, hBRX, ↓reduceIte] at hDoutX; omega)
          simpa using hres
        · have hWeq : (hullFlipX H).xmax = (hullFlipX H).xmin + 1 := by omega
          have hiso' : ((hullFlipX H).xmax, (hullFlipX H).ymax - 1) ∈ S.map flipX := by rwa [← hWeq] at hiso
          have hy := (Prod.mk.inj (hkRX _ hiso' _ hBRX rfl rfl)).2
          have := box_2x2_length_le_4 hndX (hullFlipX H) hWeq (by omega)
          simp at this; omega
      · have hres := step_le_3n_sub_6_of_phi_ge_16 hndX (by
          unfold Phi; dsimp only at h6X hDoutX; simp only [hTLX, hTR0X, hBL0X, hBRX, ↓reduceIte] at hDoutX; omega)
        simpa using hres
    · have h1 := isolated_TL_step_le hndX (hullFlipX H) hTLX hiso hkTX hkLX
      have hlen' : ((S.map flipX).erase ((hullFlipX H).xmin, (hullFlipX H).ymax)).length = S.length - 1 := by
        rw [List.length_erase_of_mem hTLX, List.length_map]
      have h2 := pop_growth_3n_minus_5 (hndX.erase ((hullFlipX H).xmin, (hullFlipX H).ymax)) (by omega)
      omega
  -- Now cTL = 0 AND cTR = 0!
  apply step_le_3n_sub_6_of_phi_ge_16 hnd
  -- Subcase 3: cBL = 0 and cBR = 0 (C = 0!)
  by_cases hBL : (H.xmin, H.ymin) ∈ S
  · by_cases hBR : (H.xmax, H.ymin) ∈ S
    · -- Subcase 3b: cBL = 1, cBR = 1 (C = 2, need D_TL + D_TR + D_oct + E ≥ 3, or D_B ≥ 9!)
      -- Check if W = 2 (impossible since k_L = k_R = 1 -> only 2 cells in S!)
      by_cases hW2 : H.xmax = H.xmin + 1
      · exfalso
        have hsub2 : ∀ p ∈ S, p ∈ [(H.xmin, H.ymin), (H.xmax, H.ymin)] := by
          intro p hp
          have := H.hxmin p hp; have := H.hxmax p hp
          by_cases h1 : p.1 = H.xmin
          · simp [hkL p hp _ hBL h1 rfl]
          · have h2 : p.1 = H.xmax := by omega
            simp [hkR p hp _ hBR h2 rfl]
        have := nodup_length_le_of_subset hnd hsub2; simp at this; omega
      have hW3 : H.xmin + 1 < H.xmax := by omega
      by_cases hLTL : L_TL S H
      · -- L_TL puts (xmin, ymax - 1) ∈ S; since k_L = 1 and (xmin, ymin) ∈ S, ymax - 1 = ymin (H = 2)!
        have hHeq : H.ymax - 1 = H.ymin := (Prod.mk.inj (hkL _ hLTL.2.2 _ hBL rfl rfl)).2
        by_cases hLTR : L_TR S H
        · -- Both L_TL and L_TR -> W = 3, H = 2, S.length ≤ 4 (T-tetromino!), contradicts hlen ≥ 5!
          exfalso
          have hx : H.xmin + 1 = H.xmax - 1 := (Prod.mk.inj (hkT _ hLTL.1 _ hLTR.1 rfl rfl)).1
          have hsub4 : ∀ p ∈ S, p ∈ [(H.xmin, H.ymin), (H.xmin + 1, H.ymin), (H.xmax, H.ymin), (H.xmin + 1, H.ymax)] := by
            intro p hp
            have := H.hxmin p hp; have := H.hxmax p hp
            have := H.hymin p hp; have := H.hymax p hp
            by_cases hpy : p.2 = H.ymax
            · simp [hkT p hp _ hLTL.1 hpy rfl]
            · have hy : p.2 = H.ymin := by omega
              rcases p with ⟨px, py⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *; omega
          have := nodup_length_le_of_subset hnd hsub4; simp at this; omega
        · -- L_TL and ¬L_TR (so D_TR ≥ 1 and W ≥ 4!):
          have hTR1 := corner_TR_ge_one H hW hH hTR hLTR
          have hdone : 3 ≤ ((deadPairs S).filter (fun pq => inTR H pq.2)).length +
              ((deadPairs S).filter (fun pq => inOct H pq.2)).length + totalExcess S ∨
              9 ≤ ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymin - 1))).length := by
            by_cases hm2 : (H.xmin + 2, H.ymin) ∈ S
            · left
              have h4a : 4 ≤ count3 S (H.xmin + 1, H.ymax) := count3_ge_4_of_four
                (a := (H.xmin + 1, H.ymax)) (b := (H.xmin, H.ymin))
                (c := (H.xmin + 1, H.ymin)) (d := (H.xmin + 2, H.ymin))
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).2; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                hLTL.1 hBL (hHeq ▸ hLTL.2.1) hm2
              have h4b : 4 ≤ count3 S (H.xmin + 1, H.ymin) := count3_ge_4_of_four
                (a := (H.xmin + 1, H.ymin)) (b := (H.xmin, H.ymin))
                (c := (H.xmin + 1, H.ymax)) (d := (H.xmin + 2, H.ymin))
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).2; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                (hHeq ▸ hLTL.2.1) hBL hLTL.1 hm2
              have h2 := oct_add_exc_ge_two H hLTL.1 (hHeq ▸ hLTL.2.1)
                (by intro h; have := (Prod.mk.inj h).2; omega) h4a h4b
              omega
            · right
              have hne_x : H.xmin + 1 < H.xmax := by omega
              have hne2 : H.xmin + 2 ≠ H.xmax := fun h => hm2 (h ▸ hBR)
              exact bot_strip_dead_ge_9 hnd H
                (H.xmin, H.ymin) (H.xmin + 1, H.ymin) (H.xmax, H.ymin)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                ⟨hBL, rfl⟩ ⟨hHeq ▸ hLTL.2.1, rfl⟩ ⟨hBR, rfl⟩
                (Or.inl (fun hm => by have := H.hxmin _ hm; simp at this; omega))
                (Or.inr (fun hm => hm2 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                (Or.inr (fun hm => by have := H.hxmax _ hm; simp at this; omega))
          unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout
          rcases hdone with h1 | h2 <;> omega
      · -- ¬L_TL (so D_TL ≥ 1)! Check L_TR:
        have hTL1 := corner_TL_ge_one hnd H hW hH hTL hLTL
        by_cases hLTR : L_TR S H
        · -- Symmetric to L_TL & ¬L_TR!
          have hHeq : H.ymax - 1 = H.ymin := (Prod.mk.inj (hkR _ hLTR.2.2 _ hBR rfl rfl)).2
          have hdone : 3 ≤ ((deadPairs S).filter (fun pq => inTL H pq.2)).length +
              ((deadPairs S).filter (fun pq => inOct H pq.2)).length + totalExcess S ∨
              9 ≤ ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymin - 1))).length := by
            by_cases hm2 : (H.xmax - 2, H.ymin) ∈ S
            · left
              have h4a : 4 ≤ count3 S (H.xmax - 1, H.ymax) := count3_ge_4_of_four
                (a := (H.xmax - 1, H.ymax)) (b := (H.xmax, H.ymin))
                (c := (H.xmax - 1, H.ymin)) (d := (H.xmax - 2, H.ymin))
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).2; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                hLTR.1 hBR (hHeq ▸ hLTR.2.1) hm2
              have h4b : 4 ≤ count3 S (H.xmax - 1, H.ymin) := count3_ge_4_of_four
                (a := (H.xmax - 1, H.ymin)) (b := (H.xmax, H.ymin))
                (c := (H.xmax - 1, H.ymax)) (d := (H.xmax - 2, H.ymin))
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).2; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                (hHeq ▸ hLTR.2.1) hBR hLTR.1 hm2
              have h2 := oct_add_exc_ge_two H hLTR.1 (hHeq ▸ hLTR.2.1)
                (by intro h; have := (Prod.mk.inj h).2; omega) h4a h4b
              omega
            · right
              have hne2 : H.xmin ≠ H.xmax - 2 := fun h => hm2 (h ▸ hBL)
              exact bot_strip_dead_ge_9 hnd H
                (H.xmin, H.ymin) (H.xmax - 1, H.ymin) (H.xmax, H.ymin)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                ⟨hBL, rfl⟩ ⟨hHeq ▸ hLTR.2.1, rfl⟩ ⟨hBR, rfl⟩
                (Or.inl (fun hm => by have := H.hxmin _ hm; simp at this; omega))
                (Or.inl (fun hm => hm2 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                (Or.inr (fun hm => by have := H.hxmax _ hm; simp at this; omega))
          unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout
          rcases hdone with h1 | h2 <;> omega
        · -- Both ¬L_TL and ¬L_TR: D_TL ≥ 1 and D_TR ≥ 1! Need just +1 in D_oct + E (or D_B ≥ 9)!
          have hTR1 := corner_TR_ge_one H hW hH hTR hLTR
          cases halBL : aliveNext S (H.xmin, H.ymin)
          · have hoct := oct_ge_one_of_dead H hBL halBL
            unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
          · -- (xmin, ymin) is alive -> since k_L = 1, BOTH (xmin+1, ymin) and (xmin+1, ymin+1) ∈ S!
            have h3 := count3_ge_3_of_aliveNext halBL
            have hsub : ∀ p ∈ nbhd3 (H.xmin, H.ymin), p ∈ S →
                p ∈ [(H.xmin, H.ymin), (H.xmin + 1, H.ymin), (H.xmin + 1, H.ymin + 1)] := by
              intro p hpN hpS; rw [mem_nbhd3_iff] at hpN
              have := H.hxmin p hpS; have := H.hymin p hpS
              by_cases hpx : p.1 = H.xmin
              · simp [hkL p hpS (H.xmin, H.ymin) hBL hpx rfl]
              · rcases p with ⟨px, py⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *; omega
            have hm1 : (H.xmin + 1, H.ymin) ∈ S := by
              apply Classical.byContradiction; intro hna
              have hle := count3_le_of_subset (S := S) (q := (H.xmin, H.ymin))
                (cand := [(H.xmin, H.ymin), (H.xmin + 1, H.ymin + 1)]) (fun p hpN hpS => by
                  have := hsub p hpN hpS; simp at this ⊢
                  rcases this with rfl | rfl | rfl
                  · left; rfl
                  · exact absurd hpS hna
                  · right; rfl)
              simp at hle; omega
            have hm2 : (H.xmin + 1, H.ymin + 1) ∈ S := by
              apply Classical.byContradiction; intro hna
              have hle := count3_le_of_subset (S := S) (q := (H.xmin, H.ymin))
                (cand := [(H.xmin, H.ymin), (H.xmin + 1, H.ymin)]) (fun p hpN hpS => by
                  have := hsub p hpN hpS; simp at this ⊢
                  rcases this with rfl | rfl | rfl
                  · left; rfl
                  · right; rfl
                  · exact absurd hpS hna)
              simp at hle; omega
            by_cases hm3 : (H.xmin + 2, H.ymin) ∈ S
            · have h4 : 4 ≤ count3 S (H.xmin + 1, H.ymin) := count3_ge_4_of_four
                (a := (H.xmin + 1, H.ymin)) (b := (H.xmin, H.ymin))
                (c := (H.xmin + 1, H.ymin + 1)) (d := (H.xmin + 2, H.ymin))
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).2; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                hm1 hBL hm2 hm3
              have h1 := oct_add_exc_ge_one H hm1 h4
              unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
            · have hne2 : H.xmin + 2 ≠ H.xmax := fun h => hm3 (h ▸ hBR)
              have hDB9 := bot_strip_dead_ge_9 hnd H
                (H.xmin, H.ymin) (H.xmin + 1, H.ymin) (H.xmax, H.ymin)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                ⟨hBL, rfl⟩ ⟨hm1, rfl⟩ ⟨hBR, rfl⟩
                (Or.inl (fun hm => by have := H.hxmin _ hm; simp at this; omega))
                (Or.inr (fun hm => hm3 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                (Or.inr (fun hm => by have := H.hxmax _ hm; simp at this; omega))
              unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
    · -- Subcase 2b: cBL = 1, cBR = 0 (C = 1, need D_TL + D_TR + D_BR + D_oct + E ≥ 2, or D_B ≥ 9!)
      by_cases hLTL : L_TL S H
      · by_cases hLTR : L_TR S H
        · -- Both L_TL and L_TR -> W = 3, (xmin+1, ymax) and (xmin+1, ymax-1) both have count3 ≥ 4 -> +2!
          have hx : H.xmin + 1 = H.xmax - 1 := (Prod.mk.inj (hkT _ hLTL.1 _ hLTR.1 rfl rfl)).1
          have hR' : (H.xmin + 2, H.ymax - 1) ∈ S := by
            have e : H.xmin + 2 = H.xmax := by omega
            rw [e]; exact hLTR.2.2
          have h4a : 4 ≤ count3 S (H.xmin + 1, H.ymax) := count3_ge_4_of_four
            (a := (H.xmin + 1, H.ymax)) (b := (H.xmin, H.ymax - 1))
            (c := (H.xmin + 1, H.ymax - 1)) (d := (H.xmin + 2, H.ymax - 1))
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).2; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
            (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
            hLTL.1 hLTL.2.2 hLTL.2.1 hR'
          have h4b : 4 ≤ count3 S (H.xmin + 1, H.ymax - 1) := count3_ge_4_of_four
            (a := (H.xmin + 1, H.ymax - 1)) (b := (H.xmin, H.ymax - 1))
            (c := (H.xmin + 1, H.ymax)) (d := (H.xmin + 2, H.ymax - 1))
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).2; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
            (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
            hLTL.2.1 hLTL.2.2 hLTL.1 hR'
          have h2 := oct_add_exc_ge_two H hLTL.1 hLTL.2.1
            (by intro h; have := (Prod.mk.inj h).2; omega) h4a h4b
          unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
        · have hTR1 := corner_TR_ge_one H hW hH hTR hLTR
          by_cases hLBR : L_BR S H
          · by_cases hW2 : H.xmax = H.xmin + 1
            · exfalso
              have h1 : (H.xmin, H.ymin + 1) ∈ S := by
                have e : H.xmax - 1 = H.xmin := by omega
                have h0 := hLBR.2.1; rwa [e] at h0
              have := (Prod.mk.inj (hkL _ hBL _ h1 rfl rfl)).2; omega
            · by_cases hm2 : (H.xmax - 2, H.ymin) ∈ S
              · have h4 : 4 ≤ count3 S (H.xmax - 1, H.ymin) := count3_ge_4_of_four
                  (a := (H.xmax - 1, H.ymin)) (b := (H.xmax - 2, H.ymin))
                  (c := (H.xmax - 1, H.ymin + 1)) (d := (H.xmax, H.ymin + 1))
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).2; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                  (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                  hLBR.1 hm2 hLBR.2.1 hLBR.2.2
                have h1 := oct_add_exc_ge_one H hLBR.1 h4
                unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
              · -- (xmax - 2, ymin) ∉ S: look at p_L = (xmin, ymin) — if (xmin+1, ymin) ∉ S then p_L dead!
                -- Even simpler: if (xmin+1, ymin) ∈ S then (xmin, ymin), (xmin+1, ymin), (xmax-1, ymin) give D_B ≥ 9? Wait: what if xmin+1 = xmax-2? That's ¬hm2!
                -- So (xmin+1, ymin) ∈ S -> xmin+1 < xmax-2 (since xmin+1 ≠ xmax-2 and xmin+1 ≤ xmax-1; if xmin+1 = xmax-1 then W=3 -> xmin = xmax-2 -> hBL gives hm2!).
                have hHeq : H.ymax - 1 = H.ymin := (Prod.mk.inj (hkL _ hLTL.2.2 _ hBL rfl rfl)).2
                have hxp1 : (H.xmin + 1, H.ymin) ∈ S := hHeq ▸ hLTL.2.1
                by_cases hxp2 : (H.xmin + 2, H.ymin) ∈ S
                · have h4 : 4 ≤ count3 S (H.xmin + 1, H.ymin) := count3_ge_4_of_four
                    (a := (H.xmin + 1, H.ymin)) (b := (H.xmin, H.ymin))
                    (c := (H.xmin + 1, H.ymax)) (d := (H.xmin + 2, H.ymin))
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).2; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                    (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                    hxp1 hBL hLTL.1 hxp2
                  have h1 := oct_add_exc_ge_one H hxp1 h4
                  unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
                · have hne1 : H.xmin + 1 ≠ H.xmax - 1 := fun h => by
                    have e : H.xmax - 2 = H.xmin := by omega
                    exact hm2 (e ▸ hBL)
                  have hDB9 := bot_strip_dead_ge_9 hnd H
                    (H.xmin, H.ymin) (H.xmin + 1, H.ymin) (H.xmax - 1, H.ymin)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    ⟨hBL, rfl⟩ ⟨hxp1, rfl⟩ ⟨hLBR.1, rfl⟩
                    (Or.inl (fun hm => by have := H.hxmin _ hm; simp at this; omega))
                    (Or.inr (fun hm => hxp2 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                    (Or.inl (fun hm => hm2 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                  unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
          · have hBR1 := corner_BR_ge_one hnd H hW hH hBR hLBR
            unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
      · have hTL1 := corner_TL_ge_one hnd H hW hH hTL hLTL
        by_cases hLBR : L_BR S H
        · -- Same clean argument as above: either (xmax-2, ymin) ∈ S (+1), or (xmin+1, ymin) ∉ S (p_BL dead, +1),
          -- or (xmin+1, ymin) ∈ S and we split on (xmin+2, ymin) ∈ S? Wait: if (xmin+1, ymin) ∈ S and (xmin+1, ymin+1) ∉ S -> p_BL dead!
          -- And if (xmin+1, ymin) ∈ S and (xmin+1, ymin+1) ∈ S and (xmin+2, ymin) ∈ S -> count3(xmin+1, ymin) ≥ 4 (+1)!
          -- And if (xmin+1, ymin) ∈ S and (xmin+2, ymin) ∉ S -> D_B ≥ 9 (from (xmin,ymin), (xmin+1,ymin), (xmax-1,ymin))!
          by_cases hW2 : H.xmax = H.xmin + 1
          · exfalso
            have h1 : (H.xmin, H.ymin + 1) ∈ S := by
              have e : H.xmax - 1 = H.xmin := by omega
              have h0 := hLBR.2.1; rwa [e] at h0
            have := (Prod.mk.inj (hkL _ hBL _ h1 rfl rfl)).2; omega
          · by_cases hm2 : (H.xmax - 2, H.ymin) ∈ S
            · have h4 : 4 ≤ count3 S (H.xmax - 1, H.ymin) := count3_ge_4_of_four
                (a := (H.xmax - 1, H.ymin)) (b := (H.xmax - 2, H.ymin))
                (c := (H.xmax - 1, H.ymin + 1)) (d := (H.xmax, H.ymin + 1))
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).2; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                hLBR.1 hm2 hLBR.2.1 hLBR.2.2
              have h1 := oct_add_exc_ge_one H hLBR.1 h4
              unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
            · cases halBL : aliveNext S (H.xmin, H.ymin)
              · have hoct := oct_ge_one_of_dead H hBL halBL
                unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
              · -- (xmin, ymin) alive -> BOTH (xmin+1, ymin) and (xmin+1, ymin+1) ∈ S!
                have h3 := count3_ge_3_of_aliveNext halBL
                have hsub : ∀ p ∈ nbhd3 (H.xmin, H.ymin), p ∈ S →
                    p ∈ [(H.xmin, H.ymin), (H.xmin + 1, H.ymin), (H.xmin + 1, H.ymin + 1)] := by
                  intro p hpN hpS; rw [mem_nbhd3_iff] at hpN
                  have := H.hxmin p hpS; have := H.hymin p hpS
                  by_cases hpx : p.1 = H.xmin
                  · simp [hkL p hpS (H.xmin, H.ymin) hBL hpx rfl]
                  · rcases p with ⟨px, py⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *; omega
                have hxp1 : (H.xmin + 1, H.ymin) ∈ S := by
                  apply Classical.byContradiction; intro hna
                  have hle := count3_le_of_subset (S := S) (q := (H.xmin, H.ymin))
                    (cand := [(H.xmin, H.ymin), (H.xmin + 1, H.ymin + 1)]) (fun p hpN hpS => by
                      have := hsub p hpN hpS; simp at this ⊢
                      rcases this with rfl | rfl | rfl
                      · left; rfl
                      · exact absurd hpS hna
                      · right; rfl)
                  simp at hle; omega
                have hxp1y1 : (H.xmin + 1, H.ymin + 1) ∈ S := by
                  apply Classical.byContradiction; intro hna
                  have hle := count3_le_of_subset (S := S) (q := (H.xmin, H.ymin))
                    (cand := [(H.xmin, H.ymin), (H.xmin + 1, H.ymin)]) (fun p hpN hpS => by
                      have := hsub p hpN hpS; simp at this ⊢
                      rcases this with rfl | rfl | rfl
                      · left; rfl
                      · right; rfl
                      · exact absurd hpS hna)
                  simp at hle; omega
                by_cases hxp2 : (H.xmin + 2, H.ymin) ∈ S
                · have h4 : 4 ≤ count3 S (H.xmin + 1, H.ymin) := count3_ge_4_of_four
                    (a := (H.xmin + 1, H.ymin)) (b := (H.xmin, H.ymin))
                    (c := (H.xmin + 1, H.ymin + 1)) (d := (H.xmin + 2, H.ymin))
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).2; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                    (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                    hxp1 hBL hxp1y1 hxp2
                  have h1 := oct_add_exc_ge_one H hxp1 h4
                  unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
                · have hne1 : H.xmin + 1 ≠ H.xmax - 1 := fun h => by
                    have e : H.xmax - 2 = H.xmin := by omega
                    exact hm2 (e ▸ hBL)
                  have hDB9 := bot_strip_dead_ge_9 hnd H
                    (H.xmin, H.ymin) (H.xmin + 1, H.ymin) (H.xmax - 1, H.ymin)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    ⟨hBL, rfl⟩ ⟨hxp1, rfl⟩ ⟨hLBR.1, rfl⟩
                    (Or.inl (fun hm => by have := H.hxmin _ hm; simp at this; omega))
                    (Or.inr (fun hm => hxp2 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                    (Or.inl (fun hm => hm2 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                  unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
        · have hBR1 := corner_BR_ge_one hnd H hW hH hBR hLBR
          unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
  · -- cBL = 0!
    by_cases hBR : (H.xmax, H.ymin) ∈ S
    · -- Symmetric to (cBL = 1, cBR = 0) via flipX!
      -- Just apply the exact same proof after flipping X? Wait: we already applied step_le_3n_sub_6_of_phi_ge_16!
      -- Actually, even simpler: prove directly with ¬L_TR / ¬L_TL / L_BL!
      by_cases hLTR : L_TR S H
      · by_cases hLTL : L_TL S H
        · have hx : H.xmin + 1 = H.xmax - 1 := (Prod.mk.inj (hkT _ hLTL.1 _ hLTR.1 rfl rfl)).1
          have hR' : (H.xmin + 2, H.ymax - 1) ∈ S := by
            have e : H.xmin + 2 = H.xmax := by omega
            rw [e]; exact hLTR.2.2
          have h4a : 4 ≤ count3 S (H.xmin + 1, H.ymax) := count3_ge_4_of_four
            (a := (H.xmin + 1, H.ymax)) (b := (H.xmin, H.ymax - 1))
            (c := (H.xmin + 1, H.ymax - 1)) (d := (H.xmin + 2, H.ymax - 1))
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).2; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
            (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
            hLTL.1 hLTL.2.2 hLTL.2.1 hR'
          have h4b : 4 ≤ count3 S (H.xmin + 1, H.ymax - 1) := count3_ge_4_of_four
            (a := (H.xmin + 1, H.ymax - 1)) (b := (H.xmin, H.ymax - 1))
            (c := (H.xmin + 1, H.ymax)) (d := (H.xmin + 2, H.ymax - 1))
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).2; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
            (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
            hLTL.2.1 hLTL.2.2 hLTL.1 hR'
          have h2 := oct_add_exc_ge_two H hLTL.1 hLTL.2.1
            (by intro h; have := (Prod.mk.inj h).2; omega) h4a h4b
          unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
        · have hTL1 := corner_TL_ge_one hnd H hW hH hTL hLTL
          by_cases hLBL : L_BL S H
          · by_cases hW2 : H.xmax = H.xmin + 1
            · exfalso
              have h1 : (H.xmax, H.ymin + 1) ∈ S := by
                have e : H.xmin + 1 = H.xmax := by omega
                have h0 := hLBL.2.1; rwa [e] at h0
              have := (Prod.mk.inj (hkR _ hBR _ h1 rfl rfl)).2; omega
            · by_cases hm2 : (H.xmin + 2, H.ymin) ∈ S
              · have h4 : 4 ≤ count3 S (H.xmin + 1, H.ymin) := count3_ge_4_of_four
                  (a := (H.xmin + 1, H.ymin)) (b := (H.xmin + 2, H.ymin))
                  (c := (H.xmin + 1, H.ymin + 1)) (d := (H.xmin, H.ymin + 1))
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).2; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (by intro h; have := (Prod.mk.inj h).1; omega)
                  (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                  (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                  hLBL.1 hm2 hLBL.2.1 hLBL.2.2
                have h1 := oct_add_exc_ge_one H hLBL.1 h4
                unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
              · cases halBR : aliveNext S (H.xmax, H.ymin)
                · have hoct := oct_ge_one_of_dead H hBR halBR
                  unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
                · have h3 := count3_ge_3_of_aliveNext halBR
                  have hsub : ∀ p ∈ nbhd3 (H.xmax, H.ymin), p ∈ S →
                      p ∈ [(H.xmax, H.ymin), (H.xmax - 1, H.ymin), (H.xmax - 1, H.ymin + 1)] := by
                    intro p hpN hpS; rw [mem_nbhd3_iff] at hpN
                    have := H.hxmax p hpS; have := H.hymin p hpS
                    by_cases hpx : p.1 = H.xmax
                    · simp [hkR p hpS (H.xmax, H.ymin) hBR hpx rfl]
                    · rcases p with ⟨px, py⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *; omega
                  have hxm1 : (H.xmax - 1, H.ymin) ∈ S := by
                    apply Classical.byContradiction; intro hna
                    have hle := count3_le_of_subset (S := S) (q := (H.xmax, H.ymin))
                      (cand := [(H.xmax, H.ymin), (H.xmax - 1, H.ymin + 1)]) (fun p hpN hpS => by
                        have := hsub p hpN hpS; simp at this ⊢
                        rcases this with rfl | rfl | rfl
                        · left; rfl
                        · exact absurd hpS hna
                        · right; rfl)
                    simp at hle; omega
                  have hxm1y1 : (H.xmax - 1, H.ymin + 1) ∈ S := by
                    apply Classical.byContradiction; intro hna
                    have hle := count3_le_of_subset (S := S) (q := (H.xmax, H.ymin))
                      (cand := [(H.xmax, H.ymin), (H.xmax - 1, H.ymin)]) (fun p hpN hpS => by
                        have := hsub p hpN hpS; simp at this ⊢
                        rcases this with rfl | rfl | rfl
                        · left; rfl
                        · right; rfl
                        · exact absurd hpS hna)
                    simp at hle; omega
                  by_cases hxm2 : (H.xmax - 2, H.ymin) ∈ S
                  · have h4 : 4 ≤ count3 S (H.xmax - 1, H.ymin) := count3_ge_4_of_four
                      (a := (H.xmax - 1, H.ymin)) (b := (H.xmax, H.ymin))
                      (c := (H.xmax - 1, H.ymin + 1)) (d := (H.xmax - 2, H.ymin))
                      (by intro h; have := (Prod.mk.inj h).1; omega)
                      (by intro h; have := (Prod.mk.inj h).2; omega)
                      (by intro h; have := (Prod.mk.inj h).1; omega)
                      (by intro h; have := (Prod.mk.inj h).1; omega)
                      (by intro h; have := (Prod.mk.inj h).1; omega)
                      (by intro h; have := (Prod.mk.inj h).1; omega)
                      (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                      (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                      hxm1 hBR hxm1y1 hxm2
                    have h1 := oct_add_exc_ge_one H hxm1 h4
                    unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
                  · have hne1 : H.xmin + 1 ≠ H.xmax - 1 := fun h => by
                      have e : H.xmin + 2 = H.xmax := by omega
                      exact hm2 (e ▸ hBR)
                    have hDB9 := bot_strip_dead_ge_9 hnd H
                      (H.xmin + 1, H.ymin) (H.xmax - 1, H.ymin) (H.xmax, H.ymin)
                      (by intro h; have := (Prod.mk.inj h).1; omega)
                      (by intro h; have := (Prod.mk.inj h).1; omega)
                      (by intro h; have := (Prod.mk.inj h).1; omega)
                      ⟨hLBL.1, rfl⟩ ⟨hxm1, rfl⟩ ⟨hBR, rfl⟩
                      (Or.inr (fun hm => hm2 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                      (Or.inl (fun hm => hxm2 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                      (Or.inr (fun hm => by have := H.hxmax _ hm; simp at this; omega))
                    unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
          · have hBL1 := corner_BL_ge_one hnd H hW hH hBL hLBL
            unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
      · have hTR1 := corner_TR_ge_one H hW hH hTR hLTR
        by_cases hLBL : L_BL S H
        · by_cases hW2 : H.xmax = H.xmin + 1
          · exfalso
            have h1 : (H.xmax, H.ymin + 1) ∈ S := by
              have e : H.xmin + 1 = H.xmax := by omega
              have h0 := hLBL.2.1; rwa [e] at h0
            have := (Prod.mk.inj (hkR _ hBR _ h1 rfl rfl)).2; omega
          · by_cases hm2 : (H.xmin + 2, H.ymin) ∈ S
            · have h4 : 4 ≤ count3 S (H.xmin + 1, H.ymin) := count3_ge_4_of_four
                (a := (H.xmin + 1, H.ymin)) (b := (H.xmin + 2, H.ymin))
                (c := (H.xmin + 1, H.ymin + 1)) (d := (H.xmin, H.ymin + 1))
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).2; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (by intro h; have := (Prod.mk.inj h).1; omega)
                (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                hLBL.1 hm2 hLBL.2.1 hLBL.2.2
              have h1 := oct_add_exc_ge_one H hLBL.1 h4
              unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
            · cases halBR : aliveNext S (H.xmax, H.ymin)
              · have hoct := oct_ge_one_of_dead H hBR halBR
                unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
              · have h3 := count3_ge_3_of_aliveNext halBR
                have hsub : ∀ p ∈ nbhd3 (H.xmax, H.ymin), p ∈ S →
                    p ∈ [(H.xmax, H.ymin), (H.xmax - 1, H.ymin), (H.xmax - 1, H.ymin + 1)] := by
                  intro p hpN hpS; rw [mem_nbhd3_iff] at hpN
                  have := H.hxmax p hpS; have := H.hymin p hpS
                  by_cases hpx : p.1 = H.xmax
                  · simp [hkR p hpS (H.xmax, H.ymin) hBR hpx rfl]
                  · rcases p with ⟨px, py⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *; omega
                have hxm1 : (H.xmax - 1, H.ymin) ∈ S := by
                  apply Classical.byContradiction; intro hna
                  have hle := count3_le_of_subset (S := S) (q := (H.xmax, H.ymin))
                    (cand := [(H.xmax, H.ymin), (H.xmax - 1, H.ymin + 1)]) (fun p hpN hpS => by
                      have := hsub p hpN hpS; simp at this ⊢
                      rcases this with rfl | rfl | rfl
                      · left; rfl
                      · exact absurd hpS hna
                      · right; rfl)
                  simp at hle; omega
                have hxm1y1 : (H.xmax - 1, H.ymin + 1) ∈ S := by
                  apply Classical.byContradiction; intro hna
                  have hle := count3_le_of_subset (S := S) (q := (H.xmax, H.ymin))
                    (cand := [(H.xmax, H.ymin), (H.xmax - 1, H.ymin)]) (fun p hpN hpS => by
                      have := hsub p hpN hpS; simp at this ⊢
                      rcases this with rfl | rfl | rfl
                      · left; rfl
                      · right; rfl
                      · exact absurd hpS hna)
                  simp at hle; omega
                by_cases hxm2 : (H.xmax - 2, H.ymin) ∈ S
                · have h4 : 4 ≤ count3 S (H.xmax - 1, H.ymin) := count3_ge_4_of_four
                    (a := (H.xmax - 1, H.ymin)) (b := (H.xmax, H.ymin))
                    (c := (H.xmax - 1, H.ymin + 1)) (d := (H.xmax - 2, H.ymin))
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).2; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
                    (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
                    hxm1 hBR hxm1y1 hxm2
                  have h1 := oct_add_exc_ge_one H hxm1 h4
                  unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
                · have hne1 : H.xmin + 1 ≠ H.xmax - 1 := fun h => by
                    have e : H.xmin + 2 = H.xmax := by omega
                    exact hm2 (e ▸ hBR)
                  have hDB9 := bot_strip_dead_ge_9 hnd H
                    (H.xmin + 1, H.ymin) (H.xmax - 1, H.ymin) (H.xmax, H.ymin)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    (by intro h; have := (Prod.mk.inj h).1; omega)
                    ⟨hLBL.1, rfl⟩ ⟨hxm1, rfl⟩ ⟨hBR, rfl⟩
                    (Or.inr (fun hm => hm2 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                    (Or.inl (fun hm => hxm2 (mem_of_eq hm (by simp; try omega) (by simp; try omega))))
                    (Or.inr (fun hm => by have := H.hxmax _ hm; simp at this; omega))
                  unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
        · have hBL1 := corner_BL_ge_one hnd H hW hH hBL hLBL
          unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
    · -- C = 0! Need just +1 from D_TL + D_TR + D_oct + E!
      by_cases hLTL : L_TL S H
      · by_cases hLTR : L_TR S H
        · have hx : H.xmin + 1 = H.xmax - 1 := (Prod.mk.inj (hkT _ hLTL.1 _ hLTR.1 rfl rfl)).1
          have hR' : (H.xmin + 2, H.ymax - 1) ∈ S := by
            have e : H.xmin + 2 = H.xmax := by omega
            rw [e]; exact hLTR.2.2
          have h4a : 4 ≤ count3 S (H.xmin + 1, H.ymax) := count3_ge_4_of_four
            (a := (H.xmin + 1, H.ymax)) (b := (H.xmin, H.ymax - 1))
            (c := (H.xmin + 1, H.ymax - 1)) (d := (H.xmin + 2, H.ymax - 1))
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).2; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)
            (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
            (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
            hLTL.1 hLTL.2.2 hLTL.2.1 hR'
          have h1 := oct_add_exc_ge_one H hLTL.1 h4a
          unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
        · have hTR1 := corner_TR_ge_one H hW hH hTR hLTR
          unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega
      · have hTL1 := corner_TL_ge_one hnd H hW hH hTL hLTL
        unfold Phi; dsimp only at hDout; simp [hTL, hTR, hBL, hBR] at hDout; omega


-- ============================================================
-- Case C: k_T = k_B = k_L = k_R = 1 (all 4 sides have 1 cell)
-- ============================================================

-- Helper for Case C with C = 2: opposite corners TL and BR present
private theorem caseC_two_corners_TL_BR {S : List Cell} (hnd : S.Nodup) (hlen : 5 ≤ S.length)
    (H : Hull S) (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q)
    (hkB : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymin → q.2 = H.ymin → p = q)
    (hkL : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmin → q.1 = H.xmin → p = q)
    (hkR : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmax → q.1 = H.xmax → p = q)
    (hTL : (H.xmin, H.ymax) ∈ S) (hBR : (H.xmax, H.ymin) ∈ S) :
    (step S).length ≤ 3 * S.length - 6 := by
  by_cases hisoTL : (H.xmin + 1, H.ymax - 1) ∈ S
  · by_cases hisoBR : (H.xmax - 1, H.ymin + 1) ∈ S
    · -- Both corners have their diagonal neighbor in S!
      -- Both corners are dead (count3 ≤ 2), giving D_oct ≥ 4!
      have halTL : aliveNext S (H.xmin, H.ymax) = false := by
        apply aliveNext_false_of_count3_le_two
        have hsub : ∀ p ∈ nbhd3 (H.xmin, H.ymax), p ∈ S → p ∈ [(H.xmin, H.ymax), (H.xmin + 1, H.ymax - 1)] := by
          intro p hpn hpS; rw [mem_nbhd3_iff] at hpn
          have hpx := H.hxmin p hpS; have hpy := H.hymax p hpS
          by_cases h1 : p.1 = H.xmin
          · have := hkL p hpS _ hTL h1 rfl; simp [this]
          · by_cases h2 : p.2 = H.ymax
            · have := hkT p hpS _ hTL h2 rfl; simp [this]
            · have : p = (H.xmin + 1, H.ymax - 1) := Prod.ext (by omega) (by omega)
              simp [this]
        have hle := count3_le_of_subset hsub
        simp at hle; omega
      have halBR : aliveNext S (H.xmax, H.ymin) = false := by
        apply aliveNext_false_of_count3_le_two
        have hsub : ∀ p ∈ nbhd3 (H.xmax, H.ymin), p ∈ S → p ∈ [(H.xmax, H.ymin), (H.xmax - 1, H.ymin + 1)] := by
          intro p hpn hpS; rw [mem_nbhd3_iff] at hpn
          have hpx := H.hxmax p hpS; have hpy := H.hymin p hpS
          by_cases h1 : p.1 = H.xmax
          · have := hkR p hpS _ hBR h1 rfl; simp [this]
          · by_cases h2 : p.2 = H.ymin
            · have := hkB p hpS _ hBR h2 rfl; simp [this]
            · have : p = (H.xmax - 1, H.ymin + 1) := Prod.ext (by omega) (by omega)
              simp [this]
        have hle := count3_le_of_subset hsub
        simp at hle; omega
      have hoct4 := oct_ge_four_of_two_dead_pairs H hTL hisoTL hBR hisoBR
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega) halTL halBR
      have hTR0 : (H.xmax, H.ymax) ∉ S := fun hm => by
        have := (Prod.mk.inj (hkT _ hTL _ hm rfl rfl)).1; omega
      have hBL0 : (H.xmin, H.ymin) ∉ S := fun hm => by
        have := (Prod.mk.inj (hkL _ hTL _ hm rfl rfl)).2; omega
      have hnotLTR : ¬ L_TR S H := fun ⟨h1, h2, _⟩ => by
        have hx := (Prod.mk.inj (hkT _ hTL _ h1 rfl rfl)).1
        have h2' : (H.xmin, H.ymax - 1) ∈ S := mem_of_eq h2 (by simp; omega) (by simp)
        have hy := (Prod.mk.inj (hkL _ hTL _ h2' rfl rfl)).2; omega
      have hnotLBL : ¬ L_BL S H := fun ⟨h1, h2, _⟩ => by
        have hx := (Prod.mk.inj (hkB _ hBR _ h1 rfl rfl)).1
        have h2' : (H.xmax, H.ymin + 1) ∈ S := mem_of_eq h2 (by simp; omega) (by simp)
        have hy := (Prod.mk.inj (hkR _ hBR _ h2' rfl rfl)).2; omega
      have hTR1 := corner_TR_ge_one H hW hH hTR0 hnotLTR
      have hBL1 := corner_BL_ge_one hnd H hW hH hBL0 hnotLBL
      have hDout := D_out_add_corners hnd H hW hH
      have h6 := six_regions_sum_le H
      have ⟨hDT, _⟩ := top_strip_dead_ge hnd H
      have ⟨hDB, _⟩ := bot_strip_dead_ge hnd H
      have ⟨hDL, _⟩ := left_strip_dead_ge hnd H
      have ⟨hDR, _⟩ := right_strip_dead_ge hnd H
      apply step_le_3n_sub_6_of_phi_ge_16 hnd
      unfold Phi; dsimp only at hDout h6; simp [hTL, hTR0, hBL0, hBR] at hDout; omega
    · -- BR is isolated! Apply flipX ∘ flipY so BR becomes TL!
      let SXY := (S.map flipX).map flipY
      have hndX : (S.map flipX).Nodup := map_invol_nodup flipX_invol hnd
      have hndXY : SXY.Nodup := map_invol_nodup flipY_invol hndX
      let HXY := hullFlipY (hullFlipX H)
      have hstep_eq : (step SXY).length = (step S).length := by
        show (step ((S.map flipX).map flipY)).length = (step S).length
        rw [step_length_flipY (S.map flipX), step_length_flipX S]
      have hTLXY : (HXY.xmin, HXY.ymax) ∈ SXY := by
        show (-H.xmax, -H.ymin) ∈ (S.map flipX).map flipY
        exact List.mem_map.mpr ⟨(-H.xmax, H.ymin), List.mem_map.mpr ⟨(H.xmax, H.ymin), hBR, rfl⟩, rfl⟩
      have hisoXY : (HXY.xmin + 1, HXY.ymax - 1) ∉ SXY := fun hm => by
        rcases List.mem_map.mp hm with ⟨q, hq, hqe⟩
        rcases List.mem_map.mp hq with ⟨p, hp, hpe⟩
        have hpx : p.1 = H.xmax - 1 := by
          have := (Prod.mk.inj hqe).1; have := (Prod.mk.inj hpe).1
          simp [HXY, hullFlipY, hullFlipX, flipY, flipX] at *; omega
        have hpy : p.2 = H.ymin + 1 := by
          have := (Prod.mk.inj hqe).2; have := (Prod.mk.inj hpe).2
          simp [HXY, hullFlipY, hullFlipX, flipY, flipX] at *; omega
        exact hisoBR (mem_of_eq hp hpx hpy)
      have hkTXY : ∀ p ∈ SXY, ∀ q ∈ SXY, p.2 = HXY.ymax → q.2 = HXY.ymax → p = q := by
        intro p hp q hq hp2 hq2
        rcases List.mem_map.mp hp with ⟨p1, hp1, rfl⟩; rcases List.mem_map.mp hp1 with ⟨p0, hp0, rfl⟩
        rcases List.mem_map.mp hq with ⟨q1, hq1, rfl⟩; rcases List.mem_map.mp hq1 with ⟨q0, hq0, rfl⟩
        simp [HXY, hullFlipY, hullFlipX, flipY, flipX] at hp2 hq2
        have := hkB p0 hp0 q0 hq0 (by omega) (by omega); subst this; rfl
      have hkLXY : ∀ p ∈ SXY, ∀ q ∈ SXY, p.1 = HXY.xmin → q.1 = HXY.xmin → p = q := by
        intro p hp q hq hp1 hq1
        rcases List.mem_map.mp hp with ⟨p1, hp1', rfl⟩; rcases List.mem_map.mp hp1' with ⟨p0, hp0, rfl⟩
        rcases List.mem_map.mp hq with ⟨q1, hq1', rfl⟩; rcases List.mem_map.mp hq1' with ⟨q0, hq0, rfl⟩
        simp [HXY, hullFlipY, hullFlipX, flipY, flipX] at hp1 hq1
        have := hkR p0 hp0 q0 hq0 (by omega) (by omega); subst this; rfl
      have h1 := isolated_TL_step_le hndXY HXY hTLXY hisoXY hkTXY hkLXY
      have hlen' : (SXY.erase (HXY.xmin, HXY.ymax)).length = S.length - 1 := by
        rw [List.length_erase_of_mem hTLXY]; simp [SXY]
      have h2 := pop_growth_3n_minus_5 (hndXY.erase (HXY.xmin, HXY.ymax)) (by omega)
      omega
  · have h1 := isolated_TL_step_le hnd H hTL hisoTL hkT hkL
    have hlen' : (S.erase (H.xmin, H.ymax)).length = S.length - 1 := List.length_erase_of_mem hTL
    have h2 := pop_growth_3n_minus_5 (hnd.erase (H.xmin, H.ymax)) (by omega)
    omega

-- Helper for Case C with C = 1: only TL corner present
private theorem caseC_one_corner_TL {S : List Cell} (hnd : S.Nodup) (hlen : 5 ≤ S.length)
    (H : Hull S) (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q)
    (_hkB : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymin → q.2 = H.ymin → p = q)
    (hkL : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmin → q.1 = H.xmin → p = q)
    (hkR : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmax → q.1 = H.xmax → p = q)
    (hTL : (H.xmin, H.ymax) ∈ S) (hBR0 : (H.xmax, H.ymin) ∉ S) :
    (step S).length ≤ 3 * S.length - 6 := by
  have hTR0 : (H.xmax, H.ymax) ∉ S := fun hm => by
    have := (Prod.mk.inj (hkT _ hTL _ hm rfl rfl)).1; omega
  have hBL0 : (H.xmin, H.ymin) ∉ S := fun hm => by
    have := (Prod.mk.inj (hkL _ hTL _ hm rfl rfl)).2; omega
  by_cases hiso : (H.xmin + 1, H.ymax - 1) ∈ S
  · have halTL : aliveNext S (H.xmin, H.ymax) = false := by
      apply aliveNext_false_of_count3_le_two
      have hsub : ∀ p ∈ nbhd3 (H.xmin, H.ymax), p ∈ S → p ∈ [(H.xmin, H.ymax), (H.xmin + 1, H.ymax - 1)] := by
        intro p hpn hpS; rw [mem_nbhd3_iff] at hpn
        have hpx := H.hxmin p hpS; have hpy := H.hymax p hpS
        by_cases h1 : p.1 = H.xmin
        · have := hkL p hpS _ hTL h1 rfl; simp [this]
        · by_cases h2 : p.2 = H.ymax
          · have := hkT p hpS _ hTL h2 rfl; simp [this]
          · have : p = (H.xmin + 1, H.ymax - 1) := Prod.ext (by omega) (by omega)
            simp [this]
      have hle := count3_le_of_subset hsub
      simp at hle; omega
    have hoct2 := oct_ge_two_of_dead_with_nbr H hTL hiso
      (by intro h; have := (Prod.mk.inj h).1; omega) (by rw [mem_nbhd3_iff]; dsimp; omega) halTL
    have hnotLTR : ¬ L_TR S H := fun ⟨h1, h2, _⟩ => by
      have hx := (Prod.mk.inj (hkT _ hTL _ h1 rfl rfl)).1
      have h2' : (H.xmin, H.ymax - 1) ∈ S := mem_of_eq h2 (by simp; omega) (by simp)
      have hy := (Prod.mk.inj (hkL _ hTL _ h2' rfl rfl)).2; omega
    have hnotLBL : ¬ L_BL S H := fun ⟨_, h2, h3⟩ => by
      have hy := (Prod.mk.inj (hkL _ hTL _ h3 rfl rfl)).2
      have h2' : (H.xmin + 1, H.ymax) ∈ S := mem_of_eq h2 (by simp) (by simp; omega)
      have hx := (Prod.mk.inj (hkT _ hTL _ h2' rfl rfl)).1; omega
    have hTR1 := corner_TR_ge_one H hW hH hTR0 hnotLTR
    have hBL1 := corner_BL_ge_one hnd H hW hH hBL0 hnotLBL
    have hDout := D_out_add_corners hnd H hW hH
    have h6 := six_regions_sum_le H
    have ⟨hDT, _⟩ := top_strip_dead_ge hnd H
    have ⟨hDB, _⟩ := bot_strip_dead_ge hnd H
    have ⟨hDL, _⟩ := left_strip_dead_ge hnd H
    have ⟨hDR, _⟩ := right_strip_dead_ge hnd H
    apply step_le_3n_sub_6_of_phi_ge_16 hnd
    by_cases hLBR : L_BR S H
    · -- L_BR holds! Use corner_TR_strong!
      by_cases hsmax : H.xmin + H.ymax = H.smax
      · -- (xmin, ymax) AND (xmin+1, ymax-1) are BOTH on x+y = smax!
        -- Then (xmin+1, ymax) ∈ R_TR has count3 ≤ 2 (since any neighbor with x+y > smax is ∉ S, and on x+y ≤ smax the only cells in nbhd3(xmin+1, ymax) ∩ B are (xmin, ymax), (xmin+1, ymax-1), and (xmin, ymax-1) ∉ S)!
        have halq : aliveNext S (H.xmin + 1, H.ymax) = false := by
          apply aliveNext_false_of_count3_le_two
          have hsub : ∀ p ∈ nbhd3 (H.xmin + 1, H.ymax), p ∈ S → p ∈ [(H.xmin, H.ymax), (H.xmin + 1, H.ymax - 1)] := by
            intro p hpn hpS; rw [mem_nbhd3_iff] at hpn
            have hs := H.hsmax p hpS; have hpy := H.hymax p hpS
            by_cases h1 : p.1 = H.xmin
            · have := hkL p hpS _ hTL h1 rfl; simp [this]
            · by_cases h2 : p.2 = H.ymax
              · have := hkT p hpS _ hTL h2 rfl; simp [this]
              · have : p = (H.xmin + 1, H.ymax - 1) := Prod.ext (by omega) (by omega)
                simp [this]
          have hle := count3_le_of_subset hsub
          simp at hle; omega
        have hinTR : inTR H (H.xmin + 1, H.ymax) = true := by
          unfold inTR inBox; simp; omega
        have hTR2 : 2 ≤ ((deadPairs S).filter (fun pq => inTR H pq.2)).length := by
          have hsub : ∀ x ∈ [((H.xmin, H.ymax), (H.xmin + 1, H.ymax)),
                             ((H.xmin + 1, H.ymax - 1), (H.xmin + 1, H.ymax))],
              x ∈ (deadPairs S).filter (fun pq => inTR H pq.2) := by
            intro x hx; simp at hx; rcases hx with rfl | rfl
            · exact List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hTL, by rw [mem_nbhd3_iff]; dsimp; omega, halq⟩, hinTR⟩
            · exact List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hiso, by rw [mem_nbhd3_iff]; dsimp; omega, halq⟩, hinTR⟩
          have hnd2 : ([((H.xmin, H.ymax), (H.xmin + 1, H.ymax)),
                        ((H.xmin + 1, H.ymax - 1), (H.xmin + 1, H.ymax))] : List (Cell × Cell)).Nodup := by
            simp; omega
          have := nodup_length_le_of_subset hnd2 hsub; simpa using this
        unfold Phi; dsimp only at hDout h6; simp [hTL, hTR0, hBL0, hBR0] at hDout; omega
      · -- xmin + ymax < smax! Apply corner_TR_strong!
        have hstrong := corner_TR_strong H hW hH hTR0 hnotLTR hkT hkR
        rcases hstrong with hTR2 | ⟨hTR1', p1, hp1S, hp1s, halp1⟩
        · unfold Phi; dsimp only at hDout h6; simp [hTL, hTR0, hBL0, hBR0] at hDout; omega
        · have hne : (H.xmin, H.ymax) ≠ p1 := fun he => by subst he; exact hsmax hp1s
          have hoct3 := oct_ge_three_of_dead_with_nbr_and_other H hTL hiso hp1S
            (by intro h; have := (Prod.mk.inj h).1; omega) hne
            (by rw [mem_nbhd3_iff]; dsimp; omega) halTL halp1
          unfold Phi; dsimp only at hDout h6; simp [hTL, hTR0, hBL0, hBR0] at hDout; omega
    · have hBR1 := corner_BR_ge_one hnd H hW hH hBR0 hLBR
      unfold Phi; dsimp only at hDout h6; simp [hTL, hTR0, hBL0, hBR0] at hDout; omega
  · have h1 := isolated_TL_step_le hnd H hTL hiso hkT hkL
    have hlen' : (S.erase (H.xmin, H.ymax)).length = S.length - 1 := List.length_erase_of_mem hTL
    have h2 := pop_growth_3n_minus_5 (hnd.erase (H.xmin, H.ymax)) (by omega)
    omega

-- Helper for Case C with C = 0 and two adjacent L's on top (L_TL and L_TR)
private theorem caseC_zero_adj_top {S : List Cell} (hnd : S.Nodup)
    (H : Hull S) (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q)
    (hkL : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmin → q.1 = H.xmin → p = q)
    (hkR : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmax → q.1 = H.xmax → p = q)
    (hTL0 : (H.xmin, H.ymax) ∉ S) (hTR0 : (H.xmax, H.ymax) ∉ S)
    (hBL0 : (H.xmin, H.ymin) ∉ S) (hBR0 : (H.xmax, H.ymin) ∉ S)
    (hLTL : L_TL S H) (hLTR : L_TR S H) :
    (step S).length ≤ 3 * S.length - 6 := by
  have hDout := D_out_add_corners hnd H hW hH
  have h6 := six_regions_sum_le H
  have ⟨hDT, _⟩ := top_strip_dead_ge hnd H
  have ⟨hDB, _⟩ := bot_strip_dead_ge hnd H
  have ⟨hDL, _⟩ := left_strip_dead_ge hnd H
  have ⟨hDR, _⟩ := right_strip_dead_ge hnd H
  apply step_le_3n_sub_6_of_phi_ge_16 hnd
  rcases hLTL with ⟨hTL1, hTL2, hTL3⟩
  rcases hLTR with ⟨hTR1, hTR2, hTR3⟩
  have hWeq : H.xmax = H.xmin + 2 := by
    have := (Prod.mk.inj (hkT _ hTL1 _ hTR1 rfl rfl)).1; omega
  have hTR3' : (H.xmin + 2, H.ymax - 1) ∈ S := mem_of_eq hTR3 (by simp; omega) (by simp)
  -- Helper when (H.xmin + 1, H.ymin) ∈ S and H.ymax = H.ymin + 2 (3x3 plus!)
  have hplus : (H.xmin + 1, H.ymin) ∈ S → H.ymax = H.ymin + 2 → 16 ≤ Phi S := by
    intro hbot hHeq
    have h0 : (H.xmin + 1, H.ymin + 1) ∈ S := mem_of_eq hTL2 (by simp) (by simp; omega)
    have h1 : (H.xmin, H.ymin + 1) ∈ S := mem_of_eq hTL3 (by simp) (by simp; omega)
    have h2 : (H.xmin + 2, H.ymin + 1) ∈ S := mem_of_eq hTR3' (by simp) (by simp; omega)
    have h4 : (H.xmin + 1, H.ymin + 2) ∈ S := mem_of_eq hTL1 (by simp) (by simp; omega)
    have halc : aliveNext S (H.xmin + 1, H.ymin + 1) = false :=
      center_dead_of_plus H (H.xmin + 1) (H.ymin + 1) h0
        (mem_of_eq h1 (by dsimp; omega) (by dsimp)) (mem_of_eq h2 (by dsimp; omega) (by dsimp))
        (mem_of_eq hbot (by dsimp) (by dsimp; omega)) (mem_of_eq h4 (by dsimp) (by dsimp; omega))
    have hoct4 : 4 ≤ ((deadPairs S).filter (fun pq => inOct H pq.2)).length := by
      have hin := inOct_of_mem H h0
      have hsub : ∀ x ∈ [((H.xmin + 1, H.ymin + 1), (H.xmin + 1, H.ymin + 1)),
                         ((H.xmin, H.ymin + 1), (H.xmin + 1, H.ymin + 1)),
                         ((H.xmin + 2, H.ymin + 1), (H.xmin + 1, H.ymin + 1)),
                         ((H.xmin + 1, H.ymin), (H.xmin + 1, H.ymin + 1))],
          x ∈ (deadPairs S).filter (fun pq => inOct H pq.2) := by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
        · exact List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨h0, mem_nbhd3_self _, halc⟩, hin⟩
        · exact List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨h1, by rw [mem_nbhd3_iff]; dsimp; omega, halc⟩, hin⟩
        · exact List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨h2, by rw [mem_nbhd3_iff]; dsimp; omega, halc⟩, hin⟩
        · exact List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hbot, by rw [mem_nbhd3_iff]; dsimp; omega, halc⟩, hin⟩
      have hnd4 : ([((H.xmin + 1, H.ymin + 1), (H.xmin + 1, H.ymin + 1)),
                    ((H.xmin, H.ymin + 1), (H.xmin + 1, H.ymin + 1)),
                    ((H.xmin + 2, H.ymin + 1), (H.xmin + 1, H.ymin + 1)),
                    ((H.xmin + 1, H.ymin), (H.xmin + 1, H.ymin + 1))] : List (Cell × Cell)).Nodup := by
        simp; omega
      have := nodup_length_le_of_subset hnd4 hsub; simpa using this
    unfold Phi; dsimp only at hDout h6; simp [hTL0, hTR0, hBL0, hBR0] at hDout; omega
  by_cases hLBL : L_BL S H
  · rcases hLBL with ⟨hBL1, _, hBL3⟩
    have hy := (Prod.mk.inj (hkL _ hTL3 _ hBL3 rfl rfl)).2
    exact hplus hBL1 (by omega)
  · by_cases hLBR : L_BR S H
    · rcases hLBR with ⟨hBR1, _, hBR3⟩
      have hy := (Prod.mk.inj (hkR _ hTR3 _ hBR3 rfl rfl)).2
      exact hplus (mem_of_eq hBR1 (by simp; omega) (by simp)) (by omega)
    · -- Neither L_BL nor L_BR holds: D_BL ≥ 1, D_BR ≥ 1, and (xmin+1, ymax), (xmin+1, ymax-1) have count3 ≥ 4!
      have hBL1 := corner_BL_ge_one hnd H hW hH hBL0 hLBL
      have hBR1 := corner_BR_ge_one hnd H hW hH hBR0 hLBR
      have hc1 : 4 ≤ count3 S (H.xmin + 1, H.ymax) := count3_ge_4_of_four
        (a := (H.xmin + 1, H.ymax)) (b := (H.xmin + 1, H.ymax - 1))
        (c := (H.xmin, H.ymax - 1)) (d := (H.xmin + 2, H.ymax - 1))
        (by intro h; have := (Prod.mk.inj h).2; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (mem_nbhd3_self _) (by rw [mem_nbhd3_iff]; dsimp; omega)
        (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
        hTL1 hTL2 hTL3 hTR3'
      have hc2 : 4 ≤ count3 S (H.xmin + 1, H.ymax - 1) := count3_ge_4_of_four
        (a := (H.xmin + 1, H.ymax)) (b := (H.xmin + 1, H.ymax - 1))
        (c := (H.xmin, H.ymax - 1)) (d := (H.xmin + 2, H.ymax - 1))
        (by intro h; have := (Prod.mk.inj h).2; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by intro h; have := (Prod.mk.inj h).1; omega)
        (by rw [mem_nbhd3_iff]; dsimp; omega) (mem_nbhd3_self _)
        (by rw [mem_nbhd3_iff]; dsimp; omega) (by rw [mem_nbhd3_iff]; dsimp; omega)
        hTL1 hTL2 hTL3 hTR3'
      have h2 := oct_add_exc_ge_two H hTL1 hTL2
        (by intro h; have := (Prod.mk.inj h).2; omega) hc1 hc2
      unfold Phi; dsimp only at hDout h6; simp [hTL0, hTR0, hBL0, hBR0] at hDout; omega

-- Helper for Case C with C = 0 and opposite L's (L_TR and L_BL, ¬L_TL, ¬L_BR)
private theorem caseC_zero_opp_TR_BL {S : List Cell} (hnd : S.Nodup)
    (H : Hull S) (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q)
    (hkB : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymin → q.2 = H.ymin → p = q)
    (hkL : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmin → q.1 = H.xmin → p = q)
    (hkR : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmax → q.1 = H.xmax → p = q)
    (hTL0 : (H.xmin, H.ymax) ∉ S) (hTR0 : (H.xmax, H.ymax) ∉ S)
    (hBL0 : (H.xmin, H.ymin) ∉ S) (hBR0 : (H.xmax, H.ymin) ∉ S)
    (hLTR : L_TR S H) (hnotLTL : ¬ L_TL S H) (hnotLBR : ¬ L_BR S H) :
    (step S).length ≤ 3 * S.length - 6 := by
  have hDout := D_out_add_corners hnd H hW hH
  have h6 := six_regions_sum_le H
  have ⟨hDT, _⟩ := top_strip_dead_ge hnd H
  have ⟨hDB, _⟩ := bot_strip_dead_ge hnd H
  have ⟨hDL, _⟩ := left_strip_dead_ge hnd H
  have ⟨hDR, _⟩ := right_strip_dead_ge hnd H
  apply step_le_3n_sub_6_of_phi_ge_16 hnd
  rcases hLTR with ⟨hTR1, _, hTR3⟩
  have hd_lt : H.dmin < H.dmax := by
    have h1 := H.hdmin _ hTR1; have h2 := H.hdmax _ hTR3; simp at h1 h2; omega
  have hsTL := corner_TL_strong hnd H hW hH hTL0 hnotLTL hkT hkL
  have hsBR := corner_BR_strong hnd H hW hH hBR0 hnotLBR hkB hkR
  rcases hsTL with hTL2 | ⟨hTL1, p1, hp1S, hp1d, hal1⟩
  · rcases hsBR with hBR2 | ⟨hBR1, p2, hp2S, _, hal2⟩
    · unfold Phi; dsimp only at hDout h6; simp [hTL0, hTR0, hBL0, hBR0] at hDout; omega
    · have hoct1 := oct_ge_one_of_dead H hp2S hal2
      unfold Phi; dsimp only at hDout h6; simp [hTL0, hTR0, hBL0, hBR0] at hDout; omega
  · rcases hsBR with hBR2 | ⟨hBR1, p2, hp2S, hp2d, hal2⟩
    · have hoct1 := oct_ge_one_of_dead H hp1S hal1
      unfold Phi; dsimp only at hDout h6; simp [hTL0, hTR0, hBL0, hBR0] at hDout; omega
    · have hne : p1 ≠ p2 := fun he => by subst he; omega
      have hoct2 : 2 ≤ ((deadPairs S).filter (fun pq => inOct H pq.2)).length := by
        have hsub : ∀ x ∈ [(p1, p1), (p2, p2)], x ∈ (deadPairs S).filter (fun pq => inOct H pq.2) := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hp1S, mem_nbhd3_self _, hal1⟩, inOct_of_mem H hp1S⟩
          · exact List.mem_filter.mpr ⟨(mem_deadPairs_iff S _).mpr ⟨hp2S, mem_nbhd3_self _, hal2⟩, inOct_of_mem H hp2S⟩
        have hnd2 : ([(p1, p1), (p2, p2)] : List (Cell × Cell)).Nodup := by simp [hne]
        have := nodup_length_le_of_subset hnd2 hsub; simpa using this
      unfold Phi; dsimp only at hDout h6; simp [hTL0, hTR0, hBL0, hBR0] at hDout; omega

-- Full Case C: all 4 sides have length < 2!
theorem caseC_3n_minus_6 {S : List Cell} (hnd : S.Nodup) (hlen : 5 ≤ S.length)
    (H : Hull S) (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hT : (S.filter (fun p => decide (p.2 = H.ymax))).length < 2)
    (hB : (S.filter (fun p => decide (p.2 = H.ymin))).length < 2)
    (hL : (S.filter (fun p => decide (p.1 = H.xmin))).length < 2)
    (hR : (S.filter (fun p => decide (p.1 = H.xmax))).length < 2) :
    (step S).length ≤ 3 * S.length - 6 := by
  have hkT := side_unique_y hT
  have hkB := side_unique_y hB
  have hkL := side_unique_x hL
  have hkR := side_unique_x hR
  -- Helper: reduce via flipX
  have hflipX : (∀ p ∈ S.map flipX, ∀ q ∈ S.map flipX, p.2 = (hullFlipX H).ymax → q.2 = (hullFlipX H).ymax → p = q) ∧
                (∀ p ∈ S.map flipX, ∀ q ∈ S.map flipX, p.2 = (hullFlipX H).ymin → q.2 = (hullFlipX H).ymin → p = q) ∧
                (∀ p ∈ S.map flipX, ∀ q ∈ S.map flipX, p.1 = (hullFlipX H).xmin → q.1 = (hullFlipX H).xmin → p = q) ∧
                (∀ p ∈ S.map flipX, ∀ q ∈ S.map flipX, p.1 = (hullFlipX H).xmax → q.1 = (hullFlipX H).xmax → p = q) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp q hq hp2 hq2
      rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      simp [hullFlipX, flipX] at hp2 hq2; rw [hkT p0 hp0 q0 hq0 hp2 hq2]
    · intro p hp q hq hp2 hq2
      rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      simp [hullFlipX, flipX] at hp2 hq2; rw [hkB p0 hp0 q0 hq0 hp2 hq2]
    · intro p hp q hq hp1 hq1
      rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      simp [hullFlipX, flipX] at hp1 hq1; rw [hkR p0 hp0 q0 hq0 (by omega) (by omega)]
    · intro p hp q hq hp1 hq1
      rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      simp [hullFlipX, flipX] at hp1 hq1; rw [hkL p0 hp0 q0 hq0 (by omega) (by omega)]
  -- Helper: reduce via flipY
  have hflipY : (∀ p ∈ S.map flipY, ∀ q ∈ S.map flipY, p.2 = (hullFlipY H).ymax → q.2 = (hullFlipY H).ymax → p = q) ∧
                (∀ p ∈ S.map flipY, ∀ q ∈ S.map flipY, p.2 = (hullFlipY H).ymin → q.2 = (hullFlipY H).ymin → p = q) ∧
                (∀ p ∈ S.map flipY, ∀ q ∈ S.map flipY, p.1 = (hullFlipY H).xmin → q.1 = (hullFlipY H).xmin → p = q) ∧
                (∀ p ∈ S.map flipY, ∀ q ∈ S.map flipY, p.1 = (hullFlipY H).xmax → q.1 = (hullFlipY H).xmax → p = q) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp q hq hp2 hq2
      rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      simp [hullFlipY, flipY] at hp2 hq2; rw [hkB p0 hp0 q0 hq0 (by omega) (by omega)]
    · intro p hp q hq hp2 hq2
      rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      simp [hullFlipY, flipY] at hp2 hq2; rw [hkT p0 hp0 q0 hq0 (by omega) (by omega)]
    · intro p hp q hq hp1 hq1
      rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      simp [hullFlipY, flipY] at hp1 hq1; rw [hkL p0 hp0 q0 hq0 hp1 hq1]
    · intro p hp q hq hp1 hq1
      rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      simp [hullFlipY, flipY] at hp1 hq1; rw [hkR p0 hp0 q0 hq0 hp1 hq1]
  have hndX : (S.map flipX).Nodup := map_invol_nodup flipX_invol hnd
  have hndY : (S.map flipY).Nodup := map_invol_nodup flipY_invol hnd
  have hWX : (hullFlipX H).xmin < (hullFlipX H).xmax := by simp [hullFlipX]; omega
  have hHY : (hullFlipY H).ymin < (hullFlipY H).ymax := by simp [hullFlipY]; omega
  -- Case split on the 4 corners!
  by_cases hTL : (H.xmin, H.ymax) ∈ S
  · by_cases hBR : (H.xmax, H.ymin) ∈ S
    · exact caseC_two_corners_TL_BR hnd hlen H hW hH hkT hkB hkL hkR hTL hBR
    · exact caseC_one_corner_TL hnd hlen H hW hH hkT hkB hkL hkR hTL hBR
  · by_cases hTR : (H.xmax, H.ymax) ∈ S
    · -- FlipX sends TR to TL!
      have hTLX : ((hullFlipX H).xmin, (hullFlipX H).ymax) ∈ S.map flipX := by
        show (-H.xmax, H.ymax) ∈ S.map flipX; exact List.mem_map.mpr ⟨(H.xmax, H.ymax), hTR, rfl⟩
      by_cases hBL : (H.xmin, H.ymin) ∈ S
      · have hBRX : ((hullFlipX H).xmax, (hullFlipX H).ymin) ∈ S.map flipX := by
          show (-H.xmin, H.ymin) ∈ S.map flipX; exact List.mem_map.mpr ⟨(H.xmin, H.ymin), hBL, rfl⟩
        have hres := caseC_two_corners_TL_BR hndX (by simpa using hlen) (hullFlipX H) hWX hH
          hflipX.1 hflipX.2.1 hflipX.2.2.1 hflipX.2.2.2 hTLX hBRX
        rw [step_length_flipX S, List.length_map] at hres; exact hres
      · have hBR0X : ((hullFlipX H).xmax, (hullFlipX H).ymin) ∉ S.map flipX := fun hm => by
          rcases List.mem_map.mp hm with ⟨p, hp, hpe⟩
          have hpx : p.1 = H.xmin := by have := (Prod.mk.inj hpe).1; simp [hullFlipX, flipX] at *; omega
          have hpy : p.2 = H.ymin := by have := (Prod.mk.inj hpe).2; simp [hullFlipX, flipX] at *; omega
          exact hBL (mem_of_eq hp hpx hpy)
        have hres := caseC_one_corner_TL hndX (by simpa using hlen) (hullFlipX H) hWX hH
          hflipX.1 hflipX.2.1 hflipX.2.2.1 hflipX.2.2.2 hTLX hBR0X
        rw [step_length_flipX S, List.length_map] at hres; exact hres
    · by_cases hBL : (H.xmin, H.ymin) ∈ S
      · -- FlipY sends BL to TL!
        have hTLY : ((hullFlipY H).xmin, (hullFlipY H).ymax) ∈ S.map flipY := by
          show (H.xmin, -H.ymin) ∈ S.map flipY; exact List.mem_map.mpr ⟨(H.xmin, H.ymin), hBL, rfl⟩
        have hBR0Y : ((hullFlipY H).xmax, (hullFlipY H).ymin) ∉ S.map flipY := fun hm => by
          rcases List.mem_map.mp hm with ⟨p, hp, hpe⟩
          have hpx : p.1 = H.xmax := by have := (Prod.mk.inj hpe).1; simp [hullFlipY, flipY] at *; omega
          have hpy : p.2 = H.ymax := by have := (Prod.mk.inj hpe).2; simp [hullFlipY, flipY] at *; omega
          exact hTR (mem_of_eq hp hpx hpy)
        have hres := caseC_one_corner_TL hndY (by simpa using hlen) (hullFlipY H) hW hHY
          hflipY.1 hflipY.2.1 hflipY.2.2.1 hflipY.2.2.2 hTLY hBR0Y
        rw [step_length_flipY S, List.length_map] at hres; exact hres
      · by_cases hBR : (H.xmax, H.ymin) ∈ S
        · -- FlipX ∘ FlipY sends BR to TL!
          let SXY := (S.map flipX).map flipY
          have hndXY : SXY.Nodup := map_invol_nodup flipY_invol hndX
          let HXY := hullFlipY (hullFlipX H)
          have hTLXY : (HXY.xmin, HXY.ymax) ∈ SXY := by
            show (-H.xmax, -H.ymin) ∈ (S.map flipX).map flipY
            exact List.mem_map.mpr ⟨(-H.xmax, H.ymin), List.mem_map.mpr ⟨(H.xmax, H.ymin), hBR, rfl⟩, rfl⟩
          have hBR0XY : (HXY.xmax, HXY.ymin) ∉ SXY := fun hm => by
            rcases List.mem_map.mp hm with ⟨q, hq, hqe⟩; rcases List.mem_map.mp hq with ⟨p, hp, hpe⟩
            have hpx : p.1 = H.xmin := by have := (Prod.mk.inj hqe).1; have := (Prod.mk.inj hpe).1; simp [HXY, hullFlipY, hullFlipX, flipY, flipX] at *; omega
            have hpy : p.2 = H.ymax := by have := (Prod.mk.inj hqe).2; have := (Prod.mk.inj hpe).2; simp [HXY, hullFlipY, hullFlipX, flipY, flipX] at *; omega
            exact hTL (mem_of_eq hp hpx hpy)
          have hkTXY : ∀ p ∈ SXY, ∀ q ∈ SXY, p.2 = HXY.ymax → q.2 = HXY.ymax → p = q := by
            intro p hp q hq hp2 hq2
            rcases List.mem_map.mp hp with ⟨p1, hp1, rfl⟩; rcases List.mem_map.mp hp1 with ⟨p0, hp0, rfl⟩
            rcases List.mem_map.mp hq with ⟨q1, hq1, rfl⟩; rcases List.mem_map.mp hq1 with ⟨q0, hq0, rfl⟩
            simp [HXY, hullFlipY, hullFlipX, flipY, flipX] at hp2 hq2; rw [hkB p0 hp0 q0 hq0 (by omega) (by omega)]
          have hkBXY : ∀ p ∈ SXY, ∀ q ∈ SXY, p.2 = HXY.ymin → q.2 = HXY.ymin → p = q := by
            intro p hp q hq hp2 hq2
            rcases List.mem_map.mp hp with ⟨p1, hp1, rfl⟩; rcases List.mem_map.mp hp1 with ⟨p0, hp0, rfl⟩
            rcases List.mem_map.mp hq with ⟨q1, hq1, rfl⟩; rcases List.mem_map.mp hq1 with ⟨q0, hq0, rfl⟩
            simp [HXY, hullFlipY, hullFlipX, flipY, flipX] at hp2 hq2; rw [hkT p0 hp0 q0 hq0 (by omega) (by omega)]
          have hkLXY : ∀ p ∈ SXY, ∀ q ∈ SXY, p.1 = HXY.xmin → q.1 = HXY.xmin → p = q := by
            intro p hp q hq hp1 hq1
            rcases List.mem_map.mp hp with ⟨p1, hp1', rfl⟩; rcases List.mem_map.mp hp1' with ⟨p0, hp0, rfl⟩
            rcases List.mem_map.mp hq with ⟨q1, hq1', rfl⟩; rcases List.mem_map.mp hq1' with ⟨q0, hq0, rfl⟩
            simp [HXY, hullFlipY, hullFlipX, flipY, flipX] at hp1 hq1; rw [hkR p0 hp0 q0 hq0 (by omega) (by omega)]
          have hkRXY : ∀ p ∈ SXY, ∀ q ∈ SXY, p.1 = HXY.xmax → q.1 = HXY.xmax → p = q := by
            intro p hp q hq hp1 hq1
            rcases List.mem_map.mp hp with ⟨p1, hp1', rfl⟩; rcases List.mem_map.mp hp1' with ⟨p0, hp0, rfl⟩
            rcases List.mem_map.mp hq with ⟨q1, hq1', rfl⟩; rcases List.mem_map.mp hq1' with ⟨q0, hq0, rfl⟩
            simp [HXY, hullFlipY, hullFlipX, flipY, flipX] at hp1 hq1; rw [hkL p0 hp0 q0 hq0 (by omega) (by omega)]
          have hres := caseC_one_corner_TL hndXY (by simpa [SXY] using hlen) HXY
            (by simp [HXY, hullFlipY, hullFlipX]; omega) (by simp [HXY, hullFlipY, hullFlipX]; omega)
            hkTXY hkBXY hkLXY hkRXY hTLXY hBR0XY
          have hse : (step SXY).length = (step S).length := by
            show (step ((S.map flipX).map flipY)).length = (step S).length
            rw [step_length_flipY (S.map flipX), step_length_flipX S]
          have hle : SXY.length = S.length := by simp [SXY]
          rw [hse, hle] at hres; exact hres
        · -- C = 0! All 4 corners missing!
          by_cases hLTL : L_TL S H
          · by_cases hLTR : L_TR S H
            · exact caseC_zero_adj_top hnd H hW hH hkT hkL hkR hTL hTR hBL hBR hLTL hLTR
            · by_cases hLBL : L_BL S H
              · -- Adjacent L_TL and L_BL on left! Apply swapXY ∘ flipY? Simpler: swapXY maps x=xmin to y=ymin, then flipY maps y=ymin to y=ymax!
                -- Even simpler: (S.map flipX).map swapXY maps x=xmin -> x'=xmax -> y''=ymax!
                let SX := S.map flipX
                let SXS := SX.map swapXY
                have hndSXS : SXS.Nodup := map_invol_nodup swapXY_invol hndX
                let HXS := hullSwapXY (hullFlipX H)
                have hmap_mem : ∀ c ∈ S, (-c.2, -c.1) ∈ SXS ∨ (c.2, -c.1) ∈ SXS := fun c hc =>
                  Or.inr (List.mem_map.mpr ⟨(-c.1, c.2), List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩)
                have hm : ∀ c ∈ S, (c.2, -c.1) ∈ SXS := fun c hc =>
                  List.mem_map.mpr ⟨(-c.1, c.2), List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩
                have hnm : ∀ a b : Int, (-b, a) ∉ S → (a, b) ∉ SXS := fun a b hna hmem => by
                  rcases List.mem_map.mp hmem with ⟨q, hq, hqe⟩; rcases List.mem_map.mp hq with ⟨p, hp, hpe⟩
                  have hpx : p.1 = -b := by have := (Prod.mk.inj hqe).2; have := (Prod.mk.inj hpe).1; simp [swapXY, flipX] at *; omega
                  have hpy : p.2 = a := by have := (Prod.mk.inj hqe).1; have := (Prod.mk.inj hpe).2; simp [swapXY, flipX] at *; omega
                  exact hna (mem_of_eq hp hpx hpy)
                have hLTL' : L_TL SXS HXS := by
                  rcases hLBL with ⟨h1, h2, h3⟩
                  exact ⟨mem_of_eq (hm _ h3) (by simp [HXS, hullSwapXY, hullFlipX]) (by simp [HXS, hullSwapXY, hullFlipX]),
                         mem_of_eq (hm _ h2) (by simp [HXS, hullSwapXY, hullFlipX]) (by simp [HXS, hullSwapXY, hullFlipX]; omega),
                         mem_of_eq (hm _ h1) (by simp [HXS, hullSwapXY, hullFlipX]) (by simp [HXS, hullSwapXY, hullFlipX]; omega)⟩
                have hLTR' : L_TR SXS HXS := by
                  rcases hLTL with ⟨h1, h2, h3⟩
                  exact ⟨mem_of_eq (hm _ h3) (by simp [HXS, hullSwapXY, hullFlipX]) (by simp [HXS, hullSwapXY, hullFlipX]),
                         mem_of_eq (hm _ h2) (by simp [HXS, hullSwapXY, hullFlipX]) (by simp [HXS, hullSwapXY, hullFlipX]; omega),
                         mem_of_eq (hm _ h1) (by simp [HXS, hullSwapXY, hullFlipX]) (by simp [HXS, hullSwapXY, hullFlipX]; omega)⟩
                have hkT' : ∀ p ∈ SXS, ∀ q ∈ SXS, p.2 = HXS.ymax → q.2 = HXS.ymax → p = q := by
                  intro p hp q hq hp2 hq2
                  rcases List.mem_map.mp hp with ⟨p1, hp1, rfl⟩; rcases List.mem_map.mp hp1 with ⟨p0, hp0, rfl⟩
                  rcases List.mem_map.mp hq with ⟨q1, hq1, rfl⟩; rcases List.mem_map.mp hq1 with ⟨q0, hq0, rfl⟩
                  simp [HXS, hullSwapXY, hullFlipX, swapXY, flipX] at hp2 hq2; rw [hkL p0 hp0 q0 hq0 (by omega) (by omega)]
                have hkL' : ∀ p ∈ SXS, ∀ q ∈ SXS, p.1 = HXS.xmin → q.1 = HXS.xmin → p = q := by
                  intro p hp q hq hp1 hq1
                  rcases List.mem_map.mp hp with ⟨p1, hp1', rfl⟩; rcases List.mem_map.mp hp1' with ⟨p0, hp0, rfl⟩
                  rcases List.mem_map.mp hq with ⟨q1, hq1', rfl⟩; rcases List.mem_map.mp hq1' with ⟨q0, hq0, rfl⟩
                  simp [HXS, hullSwapXY, hullFlipX, swapXY, flipX] at hp1 hq1; rw [hkB p0 hp0 q0 hq0 hp1 hq1]
                have hkR' : ∀ p ∈ SXS, ∀ q ∈ SXS, p.1 = HXS.xmax → q.1 = HXS.xmax → p = q := by
                  intro p hp q hq hp1 hq1
                  rcases List.mem_map.mp hp with ⟨p1, hp1', rfl⟩; rcases List.mem_map.mp hp1' with ⟨p0, hp0, rfl⟩
                  rcases List.mem_map.mp hq with ⟨q1, hq1', rfl⟩; rcases List.mem_map.mp hq1' with ⟨q0, hq0, rfl⟩
                  simp [HXS, hullSwapXY, hullFlipX, swapXY, flipX] at hp1 hq1; rw [hkT p0 hp0 q0 hq0 hp1 hq1]
                have hres := caseC_zero_adj_top hndSXS HXS
                  (by simp [HXS, hullSwapXY, hullFlipX]; omega) (by simp [HXS, hullSwapXY, hullFlipX]; omega)
                  hkT' hkL' hkR'
                  (hnm _ _ (by simp [HXS, hullSwapXY, hullFlipX]; exact hBL))
                  (hnm _ _ (by simp [HXS, hullSwapXY, hullFlipX]; exact hTL))
                  (hnm _ _ (by simp [HXS, hullSwapXY, hullFlipX]; exact hBR))
                  (hnm _ _ (by simp [HXS, hullSwapXY, hullFlipX]; exact hTR))
                  hLTL' hLTR'
                have hse : (step SXS).length = (step S).length := by
                  show (step ((S.map flipX).map swapXY)).length = (step S).length
                  rw [step_length_swapXY (S.map flipX), step_length_flipX S]
                have hle : SXS.length = S.length := by simp [SXS, SX]
                rw [hse, hle] at hres; exact hres
              · by_cases hLBR : L_BR S H
                · -- Opposite pair L_TL and L_BR! Apply flipX -> L_TR and L_BL!
                  have hmX : ∀ c ∈ S, (-c.1, c.2) ∈ S.map flipX := fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩
                  have hnmX : ∀ a b : Int, (-a, b) ∉ S → (a, b) ∉ S.map flipX := fun a b hna hmem => by
                    rcases List.mem_map.mp hmem with ⟨p, hp, hpe⟩
                    exact hna (mem_of_eq hp (by have := (Prod.mk.inj hpe).1; simp [flipX] at *; omega)
                                           (by have := (Prod.mk.inj hpe).2; simp [flipX] at *; omega))
                  have hLTRX : L_TR (S.map flipX) (hullFlipX H) := by
                    rcases hLTL with ⟨h1, h2, h3⟩
                    exact ⟨mem_of_eq (hmX _ h1) (by simp [hullFlipX]; omega) (by simp [hullFlipX]),
                           mem_of_eq (hmX _ h2) (by simp [hullFlipX]; omega) (by simp [hullFlipX]),
                           mem_of_eq (hmX _ h3) (by simp [hullFlipX]) (by simp [hullFlipX])⟩
                  have hinv : ∀ a b, (a, b) ∈ S.map flipX → (-a, b) ∈ S := fun a b hm => by
                    rcases List.mem_map.mp hm with ⟨p, hp, hpe⟩
                    exact mem_of_eq hp (by have := (Prod.mk.inj hpe).1; dsimp [flipX] at *; omega)
                                       (by have := (Prod.mk.inj hpe).2; dsimp [flipX] at *; omega)
                  have hnotLTLX : ¬ L_TL (S.map flipX) (hullFlipX H) := fun ⟨h1, h2, h3⟩ =>
                    hLTR ⟨mem_of_eq (hinv _ _ h1) (by dsimp [hullFlipX]; omega) rfl,
                          mem_of_eq (hinv _ _ h2) (by dsimp [hullFlipX]; omega) rfl,
                          mem_of_eq (hinv _ _ h3) (by dsimp [hullFlipX]; omega) rfl⟩
                  have hnotLBRX : ¬ L_BR (S.map flipX) (hullFlipX H) := fun ⟨h1, h2, h3⟩ =>
                    hLBL ⟨mem_of_eq (hinv _ _ h1) (by dsimp [hullFlipX]; omega) rfl,
                          mem_of_eq (hinv _ _ h2) (by dsimp [hullFlipX]; omega) rfl,
                          mem_of_eq (hinv _ _ h3) (by dsimp [hullFlipX]; omega) rfl⟩
                  have hres := caseC_zero_opp_TR_BL hndX (hullFlipX H) hWX hH
                    hflipX.1 hflipX.2.1 hflipX.2.2.1 hflipX.2.2.2
                    (hnmX _ _ (by simp [hullFlipX]; exact hTR))
                    (hnmX _ _ (by simp [hullFlipX]; exact hTL))
                    (hnmX _ _ (by simp [hullFlipX]; exact hBR))
                    (hnmX _ _ (by simp [hullFlipX]; exact hBL))
                    hLTRX hnotLTLX hnotLBRX
                  rw [step_length_flipX S, List.length_map] at hres; exact hres
                · -- Only L_TL holds! D_TR ≥ 1, D_BL ≥ 1, D_BR ≥ 1, plus corner_BR_strong gives +1!
                  have hDout := D_out_add_corners hnd H hW hH
                  have h6 := six_regions_sum_le H
                  have ⟨hDT, _⟩ := top_strip_dead_ge hnd H
                  have ⟨hDB, _⟩ := bot_strip_dead_ge hnd H
                  have ⟨hDL, _⟩ := left_strip_dead_ge hnd H
                  have ⟨hDR, _⟩ := right_strip_dead_ge hnd H
                  have hTR1 := corner_TR_ge_one H hW hH hTR hLTR
                  have hBL1 := corner_BL_ge_one hnd H hW hH hBL hLBL
                  have hsBR := corner_BR_strong hnd H hW hH hBR hLBR hkB hkR
                  apply step_le_3n_sub_6_of_phi_ge_16 hnd
                  rcases hsBR with hBR2 | ⟨hBR1, p, hpS, _, halp⟩
                  · unfold Phi; dsimp only at hDout h6; simp [hTL, hTR, hBL, hBR] at hDout; omega
                  · have hoct1 := oct_ge_one_of_dead H hpS halp
                    unfold Phi; dsimp only at hDout h6; simp [hTL, hTR, hBL, hBR] at hDout; omega
          · -- ¬ L_TL holds!
            by_cases hLTR : L_TR S H
            · by_cases hLBR : L_BR S H
              · -- Adjacent L_TR and L_BR on right! Apply swapXY -> L_TR and L_TL on top!
                let SS := S.map swapXY
                have hndS : SS.Nodup := map_invol_nodup swapXY_invol hnd
                let HS := hullSwapXY H
                have hm : ∀ c ∈ S, (c.2, c.1) ∈ SS := fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩
                have hnm : ∀ a b : Int, (b, a) ∉ S → (a, b) ∉ SS := fun a b hna hmem => by
                  rcases List.mem_map.mp hmem with ⟨p, hp, hpe⟩
                  exact hna (mem_of_eq hp (by have := (Prod.mk.inj hpe).2; simp [swapXY] at *; omega)
                                         (by have := (Prod.mk.inj hpe).1; simp [swapXY] at *; omega))
                have hLTL' : L_TL SS HS := by
                  rcases hLBR with ⟨h1, h2, h3⟩
                  exact ⟨mem_of_eq (hm _ h3) (by simp [HS, hullSwapXY]) (by simp [HS, hullSwapXY]),
                         mem_of_eq (hm _ h2) (by simp [HS, hullSwapXY]) (by simp [HS, hullSwapXY]),
                         mem_of_eq (hm _ h1) (by simp [HS, hullSwapXY]) (by simp [HS, hullSwapXY])⟩
                have hLTR' : L_TR SS HS := by
                  rcases hLTR with ⟨h1, h2, h3⟩
                  exact ⟨mem_of_eq (hm _ h3) (by simp [HS, hullSwapXY]) (by simp [HS, hullSwapXY]),
                         mem_of_eq (hm _ h2) (by simp [HS, hullSwapXY]) (by simp [HS, hullSwapXY]),
                         mem_of_eq (hm _ h1) (by simp [HS, hullSwapXY]) (by simp [HS, hullSwapXY])⟩
                have hkT' : ∀ p ∈ SS, ∀ q ∈ SS, p.2 = HS.ymax → q.2 = HS.ymax → p = q := by
                  intro p hp q hq hp2 hq2
                  rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
                  simp [HS, hullSwapXY, swapXY] at hp2 hq2; rw [hkR p0 hp0 q0 hq0 hp2 hq2]
                have hkL' : ∀ p ∈ SS, ∀ q ∈ SS, p.1 = HS.xmin → q.1 = HS.xmin → p = q := by
                  intro p hp q hq hp1 hq1
                  rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
                  simp [HS, hullSwapXY, swapXY] at hp1 hq1; rw [hkB p0 hp0 q0 hq0 hp1 hq1]
                have hkR' : ∀ p ∈ SS, ∀ q ∈ SS, p.1 = HS.xmax → q.1 = HS.xmax → p = q := by
                  intro p hp q hq hp1 hq1
                  rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
                  simp [HS, hullSwapXY, swapXY] at hp1 hq1; rw [hkT p0 hp0 q0 hq0 hp1 hq1]
                have hres := caseC_zero_adj_top hndS HS
                  (by simp [HS, hullSwapXY]; omega) (by simp [HS, hullSwapXY]; omega)
                  hkT' hkL' hkR'
                  (hnm _ _ (by simp [HS, hullSwapXY]; exact hBR))
                  (hnm _ _ (by simp [HS, hullSwapXY]; exact hTR))
                  (hnm _ _ (by simp [HS, hullSwapXY]; exact hBL))
                  (hnm _ _ (by simp [HS, hullSwapXY]; exact hTL))
                  hLTL' hLTR'
                rw [step_length_swapXY S, List.length_map] at hres; exact hres
              · -- L_TR holds, ¬L_TL, ¬L_BR!
                exact caseC_zero_opp_TR_BL hnd H hW hH hkT hkB hkL hkR hTL hTR hBL hBR hLTR hLTL hLBR
            · -- ¬L_TL AND ¬L_TR!
              by_cases hLBL : L_BL S H
              · by_cases hLBR : L_BR S H
                · -- Adjacent L_BL and L_BR on bottom! Apply flipY -> L_TL and L_TR on top!
                  have hmY : ∀ c ∈ S, (c.1, -c.2) ∈ S.map flipY := fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩
                  have hnmY : ∀ a b : Int, (a, -b) ∉ S → (a, b) ∉ S.map flipY := fun a b hna hmem => by
                    rcases List.mem_map.mp hmem with ⟨p, hp, hpe⟩
                    exact hna (mem_of_eq hp (by have := (Prod.mk.inj hpe).1; simp [flipY] at *; omega)
                                           (by have := (Prod.mk.inj hpe).2; simp [flipY] at *; omega))
                  have hLTLY : L_TL (S.map flipY) (hullFlipY H) := by
                    rcases hLBL with ⟨h1, h2, h3⟩
                    exact ⟨mem_of_eq (hmY _ h1) (by simp [hullFlipY]) (by simp [hullFlipY]),
                           mem_of_eq (hmY _ h2) (by simp [hullFlipY]) (by simp [hullFlipY]; omega),
                           mem_of_eq (hmY _ h3) (by simp [hullFlipY]) (by simp [hullFlipY]; omega)⟩
                  have hLTRY : L_TR (S.map flipY) (hullFlipY H) := by
                    rcases hLBR with ⟨h1, h2, h3⟩
                    exact ⟨mem_of_eq (hmY _ h1) (by simp [hullFlipY]) (by simp [hullFlipY]),
                           mem_of_eq (hmY _ h2) (by simp [hullFlipY]) (by simp [hullFlipY]; omega),
                           mem_of_eq (hmY _ h3) (by simp [hullFlipY]) (by simp [hullFlipY]; omega)⟩
                  have hres := caseC_zero_adj_top hndY (hullFlipY H) hW hHY
                    hflipY.1 hflipY.2.2.1 hflipY.2.2.2
                    (hnmY _ _ (by simp [hullFlipY]; exact hBL))
                    (hnmY _ _ (by simp [hullFlipY]; exact hBR))
                    (hnmY _ _ (by simp [hullFlipY]; exact hTL))
                    (hnmY _ _ (by simp [hullFlipY]; exact hTR))
                    hLTLY hLTRY
                  rw [step_length_flipY S, List.length_map] at hres; exact hres
                · -- Only L_BL holds! D_TR ≥ 1, D_BR ≥ 1, plus corner_TL_strong!
                  have hDout := D_out_add_corners hnd H hW hH
                  have h6 := six_regions_sum_le H
                  have ⟨hDT, _⟩ := top_strip_dead_ge hnd H
                  have ⟨hDB, _⟩ := bot_strip_dead_ge hnd H
                  have ⟨hDL, _⟩ := left_strip_dead_ge hnd H
                  have ⟨hDR, _⟩ := right_strip_dead_ge hnd H
                  have hTR1 := corner_TR_ge_one H hW hH hTR hLTR
                  have hBR1 := corner_BR_ge_one hnd H hW hH hBR hLBR
                  have hsTL := corner_TL_strong hnd H hW hH hTL hLTL hkT hkL
                  apply step_le_3n_sub_6_of_phi_ge_16 hnd
                  rcases hsTL with hTL2 | ⟨hTL1, p, hpS, _, halp⟩
                  · unfold Phi; dsimp only at hDout h6; simp [hTL, hTR, hBL, hBR] at hDout; omega
                  · have hoct1 := oct_ge_one_of_dead H hpS halp
                    unfold Phi; dsimp only at hDout h6; simp [hTL, hTR, hBL, hBR] at hDout; omega
              · -- ¬L_TL, ¬L_TR, ¬L_BL! At most L_BR holds!
                have hDout := D_out_add_corners hnd H hW hH
                have h6 := six_regions_sum_le H
                have ⟨hDT, _⟩ := top_strip_dead_ge hnd H
                have ⟨hDB, _⟩ := bot_strip_dead_ge hnd H
                have ⟨hDL, _⟩ := left_strip_dead_ge hnd H
                have ⟨hDR, _⟩ := right_strip_dead_ge hnd H
                have hTR1 := corner_TR_ge_one H hW hH hTR hLTR
                have hBL1 := corner_BL_ge_one hnd H hW hH hBL hLBL
                have hsTL := corner_TL_strong hnd H hW hH hTL hLTL hkT hkL
                apply step_le_3n_sub_6_of_phi_ge_16 hnd
                rcases hsTL with hTL2 | ⟨hTL1, p, hpS, _, halp⟩
                · unfold Phi; dsimp only at hDout h6; simp [hTL, hTR, hBL, hBR] at hDout; omega
                · have hoct1 := oct_ge_one_of_dead H hpS halp
                  unfold Phi; dsimp only at hDout h6; simp [hTL, hTR, hBL, hBR] at hDout; omega

-- ============================================================
-- MASTER THEOREM: |step(S)| ≤ 3|S| - 6 for ALL |S| ≥ 5!
-- ============================================================

theorem pop_growth_3n_minus_6 {S : List Cell} (hnd : S.Nodup) (hlen : 5 ≤ S.length) :
    (step S).length ≤ 3 * S.length - 6 := by
  have hne : S ≠ [] := by intro h; subst h; simp at hlen
  let H := mkHull S hne
  by_cases hW : H.xmin < H.xmax
  · by_cases hH : H.ymin < H.ymax
    · -- 2D case!
      have hDout := D_out_add_corners hnd H hW hH
      have h6 := six_regions_sum_le H
      have ⟨hDT3, hDT6⟩ := top_strip_dead_ge hnd H
      have ⟨hDB3, hDB6⟩ := bot_strip_dead_ge hnd H
      have ⟨hDL3, hDL6⟩ := left_strip_dead_ge hnd H
      have ⟨hDR3, hDR6⟩ := right_strip_dead_ge hnd H
      have hndX : (S.map flipX).Nodup := map_invol_nodup flipX_invol hnd
      have hndY : (S.map flipY).Nodup := map_invol_nodup flipY_invol hnd
      have hndS : (S.map swapXY).Nodup := map_invol_nodup swapXY_invol hnd
      have hWX : (hullFlipX H).xmin < (hullFlipX H).xmax := by simp [hullFlipX]; omega
      have hHY : (hullFlipY H).ymin < (hullFlipY H).ymax := by simp [hullFlipY]; omega
      -- Filter length transport lemmas
      have hT_X : ((S.map flipX).filter (fun p => decide (p.2 = (hullFlipX H).ymax))).length =
                  (S.filter (fun p => decide (p.2 = H.ymax))).length := by
        rw [List.filter_map, List.length_map]; rfl
      have hB_X : ((S.map flipX).filter (fun p => decide (p.2 = (hullFlipX H).ymin))).length =
                  (S.filter (fun p => decide (p.2 = H.ymin))).length := by
        rw [List.filter_map, List.length_map]; rfl
      have hL_X : ((S.map flipX).filter (fun p => decide (p.1 = (hullFlipX H).xmin))).length =
                  (S.filter (fun p => decide (p.1 = H.xmax))).length := by
        rw [List.filter_map, List.length_map]; congr 1; apply List.filter_congr
        intro p _; simp [hullFlipX, flipX]
      have hR_X : ((S.map flipX).filter (fun p => decide (p.1 = (hullFlipX H).xmax))).length =
                  (S.filter (fun p => decide (p.1 = H.xmin))).length := by
        rw [List.filter_map, List.length_map]; congr 1; apply List.filter_congr
        intro p _; simp [hullFlipX, flipX]
      have hT_Y : ((S.map flipY).filter (fun p => decide (p.2 = (hullFlipY H).ymax))).length =
                  (S.filter (fun p => decide (p.2 = H.ymin))).length := by
        rw [List.filter_map, List.length_map]; congr 1; apply List.filter_congr
        intro p _; simp [hullFlipY, flipY]
      have hB_Y : ((S.map flipY).filter (fun p => decide (p.2 = (hullFlipY H).ymin))).length =
                  (S.filter (fun p => decide (p.2 = H.ymax))).length := by
        rw [List.filter_map, List.length_map]; congr 1; apply List.filter_congr
        intro p _; simp [hullFlipY, flipY]
      have hL_Y : ((S.map flipY).filter (fun p => decide (p.1 = (hullFlipY H).xmin))).length =
                  (S.filter (fun p => decide (p.1 = H.xmin))).length := by
        rw [List.filter_map, List.length_map]; rfl
      have hR_Y : ((S.map flipY).filter (fun p => decide (p.1 = (hullFlipY H).xmax))).length =
                  (S.filter (fun p => decide (p.1 = H.xmax))).length := by
        rw [List.filter_map, List.length_map]; rfl
      have hT_S : ((S.map swapXY).filter (fun p => decide (p.2 = (hullSwapXY H).ymax))).length =
                  (S.filter (fun p => decide (p.1 = H.xmax))).length := by
        rw [List.filter_map, List.length_map]; rfl
      have hB_S : ((S.map swapXY).filter (fun p => decide (p.2 = (hullSwapXY H).ymin))).length =
                  (S.filter (fun p => decide (p.1 = H.xmin))).length := by
        rw [List.filter_map, List.length_map]; rfl
      have hL_S : ((S.map swapXY).filter (fun p => decide (p.1 = (hullSwapXY H).xmin))).length =
                  (S.filter (fun p => decide (p.2 = H.ymin))).length := by
        rw [List.filter_map, List.length_map]; rfl
      have hR_S : ((S.map swapXY).filter (fun p => decide (p.1 = (hullSwapXY H).xmax))).length =
                  (S.filter (fun p => decide (p.2 = H.ymax))).length := by
        rw [List.filter_map, List.length_map]; rfl
      by_cases hT : 2 ≤ (S.filter (fun p => decide (p.2 = H.ymax))).length
      · by_cases hB : 2 ≤ (S.filter (fun p => decide (p.2 = H.ymin))).length
        · -- Both T and B ≥ 2!
          by_cases hL : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmin))).length
          · -- 3+ sides ≥ 2! D_out ≥ 21 - 4 = 17 ≥ 16!
            have := hDT6 hT; have := hDB6 hB; have := hDL6 hL
            apply step_le_3n_sub_6_of_phi_ge_16 hnd
            unfold Phi; dsimp only at hDout h6
            split at hDout <;> split at hDout <;> split at hDout <;> split at hDout <;> omega
          · by_cases hR : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmax))).length
            · have := hDT6 hT; have := hDB6 hB; have := hDR6 hR
              apply step_le_3n_sub_6_of_phi_ge_16 hnd
              unfold Phi; dsimp only at hDout h6
              split at hDout <;> split at hDout <;> split at hDout <;> split at hDout <;> omega
            · -- Opposite sides T, B ≥ 2 and L, R < 2 -> C ≤ 2 -> D_out ≥ 18 - 2 = 16!
              have hkL := side_unique_x (by omega : (S.filter (fun p => decide (p.1 = H.xmin))).length < 2)
              have hkR := side_unique_x (by omega : (S.filter (fun p => decide (p.1 = H.xmax))).length < 2)
              have hnotbothL : ¬((H.xmin, H.ymax) ∈ S ∧ (H.xmin, H.ymin) ∈ S) := fun ⟨h1, h2⟩ => by
                have := (Prod.mk.inj (hkL _ h1 _ h2 rfl rfl)).2; omega
              have hnotbothR : ¬((H.xmax, H.ymax) ∈ S ∧ (H.xmax, H.ymin) ∈ S) := fun ⟨h1, h2⟩ => by
                have := (Prod.mk.inj (hkR _ h1 _ h2 rfl rfl)).2; omega
              have := hDT6 hT; have := hDB6 hB
              apply step_le_3n_sub_6_of_phi_ge_16 hnd
              unfold Phi; dsimp only at hDout h6
              have hcL : (if (H.xmin, H.ymax) ∈ S then 1 else 0) + (if (H.xmin, H.ymin) ∈ S then 1 else 0) ≤ 1 := by
                by_cases h1 : (H.xmin, H.ymax) ∈ S <;> by_cases h3 : (H.xmin, H.ymin) ∈ S <;> simp [h1, h3]
                exact hnotbothL ⟨h1, h3⟩
              have hcR : (if (H.xmax, H.ymax) ∈ S then 1 else 0) + (if (H.xmax, H.ymin) ∈ S then 1 else 0) ≤ 1 := by
                by_cases h2 : (H.xmax, H.ymax) ∈ S <;> by_cases h4 : (H.xmax, H.ymin) ∈ S <;> simp [h2, h4]
                exact hnotbothR ⟨h2, h4⟩
              omega
        · -- T ≥ 2, B < 2
          by_cases hL : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmin))).length
          · by_cases hR : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmax))).length
            · have := hDT6 hT; have := hDL6 hL; have := hDR6 hR
              apply step_le_3n_sub_6_of_phi_ge_16 hnd
              unfold Phi; dsimp only at hDout h6
              split at hDout <;> split at hDout <;> split at hDout <;> split at hDout <;> omega
            · -- Adjacent T, L ≥ 2 -> flipX ∘ flipY maps T, L to B, R -> Case A!
              let SXY := (S.map flipX).map flipY
              have hndXY : SXY.Nodup := map_invol_nodup flipY_invol hndX
              let HXY := hullFlipY (hullFlipX H)
              have hres := caseA_3n_minus_6 hndXY (by simpa [SXY] using hlen) HXY
                (by simp [HXY, hullFlipY, hullFlipX]; omega) (by simp [HXY, hullFlipY, hullFlipX]; omega)
                (by rw [filter_map_map_length flipX flipY _ (fun p => decide (p.2 = H.ymax)) S (fun p => by simp [HXY, hullFlipY, hullFlipX, flipY, flipX])]; exact hT)
                (by rw [filter_map_map_length flipX flipY _ (fun p => decide (p.1 = H.xmin)) S (fun p => by simp [HXY, hullFlipY, hullFlipX, flipY, flipX])]; exact hL)
                (by rw [filter_map_map_length flipX flipY _ (fun p => decide (p.2 = H.ymin)) S (fun p => by simp [HXY, hullFlipY, hullFlipX, flipY, flipX])]; omega)
                (by rw [filter_map_map_length flipX flipY _ (fun p => decide (p.1 = H.xmax)) S (fun p => by simp [HXY, hullFlipY, hullFlipX, flipY, flipX])]; omega)
              have hse : (step SXY).length = (step S).length := by
                show (step ((S.map flipX).map flipY)).length = (step S).length
                rw [step_length_flipY (S.map flipX), step_length_flipX S]
              have hle : SXY.length = S.length := by simp [SXY]
              rw [hse, hle] at hres; exact hres
          · by_cases hR : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmax))).length
            · -- Adjacent T, R ≥ 2 -> flipY maps T, R to B, R -> Case A!
              have hres := caseA_3n_minus_6 hndY (by simpa using hlen) (hullFlipY H) hW hHY
                (by rw [hB_Y]; exact hT) (by rw [hR_Y]; exact hR)
                (by rw [hT_Y]; omega) (by rw [hL_Y]; omega)
              rw [step_length_flipY S, List.length_map] at hres; exact hres
            · -- Only T ≥ 2 -> flipY maps T to B -> Case B!
              have hres := caseB_3n_minus_6 hndY (by simpa using hlen) (hullFlipY H) hW hHY
                (by rw [hB_Y]; exact hT) (by rw [hT_Y]; omega)
                (by rw [hL_Y]; omega) (by rw [hR_Y]; omega)
              rw [step_length_flipY S, List.length_map] at hres; exact hres
      · -- T < 2
        by_cases hB : 2 ≤ (S.filter (fun p => decide (p.2 = H.ymin))).length
        · by_cases hL : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmin))).length
          · by_cases hR : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmax))).length
            · have := hDB6 hB; have := hDL6 hL; have := hDR6 hR
              apply step_le_3n_sub_6_of_phi_ge_16 hnd
              unfold Phi; dsimp only at hDout h6
              split at hDout <;> split at hDout <;> split at hDout <;> split at hDout <;> omega
            · -- Adjacent B, L ≥ 2 -> flipX maps B, L to B, R -> Case A!
              have hres := caseA_3n_minus_6 hndX (by simpa using hlen) (hullFlipX H) hWX hH
                (by rw [hB_X]; exact hB) (by rw [hR_X]; exact hL)
                (by rw [hT_X]; omega) (by rw [hL_X]; omega)
              rw [step_length_flipX S, List.length_map] at hres; exact hres
          · by_cases hR : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmax))).length
            · -- Adjacent B, R ≥ 2 -> Case A directly!
              exact caseA_3n_minus_6 hnd hlen H hW hH hB hR (by omega) (by omega)
            · -- Only B ≥ 2 -> Case B directly!
              exact caseB_3n_minus_6 hnd hlen H hW hH hB (by omega) (by omega) (by omega)
        · -- T < 2 AND B < 2
          by_cases hL : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmin))).length
          · by_cases hR : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmax))).length
            · -- Opposite sides L, R ≥ 2 and T, B < 2 -> C ≤ 2 -> D_out ≥ 18 - 2 = 16!
              have hkT := side_unique_y (by omega : (S.filter (fun p => decide (p.2 = H.ymax))).length < 2)
              have hkB := side_unique_y (by omega : (S.filter (fun p => decide (p.2 = H.ymin))).length < 2)
              have hnotbothT : ¬((H.xmin, H.ymax) ∈ S ∧ (H.xmax, H.ymax) ∈ S) := fun ⟨h1, h2⟩ => by
                have := (Prod.mk.inj (hkT _ h1 _ h2 rfl rfl)).1; omega
              have hnotbothB : ¬((H.xmin, H.ymin) ∈ S ∧ (H.xmax, H.ymin) ∈ S) := fun ⟨h1, h2⟩ => by
                have := (Prod.mk.inj (hkB _ h1 _ h2 rfl rfl)).1; omega
              have := hDL6 hL; have := hDR6 hR
              apply step_le_3n_sub_6_of_phi_ge_16 hnd
              unfold Phi; dsimp only at hDout h6
              have hcT : (if (H.xmin, H.ymax) ∈ S then 1 else 0) + (if (H.xmax, H.ymax) ∈ S then 1 else 0) ≤ 1 := by
                by_cases h1 : (H.xmin, H.ymax) ∈ S <;> by_cases h2 : (H.xmax, H.ymax) ∈ S <;> simp [h1, h2]
                exact hnotbothT ⟨h1, h2⟩
              have hcB : (if (H.xmin, H.ymin) ∈ S then 1 else 0) + (if (H.xmax, H.ymin) ∈ S then 1 else 0) ≤ 1 := by
                by_cases h3 : (H.xmin, H.ymin) ∈ S <;> by_cases h4 : (H.xmax, H.ymin) ∈ S <;> simp [h3, h4]
                exact hnotbothB ⟨h3, h4⟩
              omega
            · -- Only L ≥ 2 -> swapXY maps L to B -> Case B!
              have hres := caseB_3n_minus_6 hndS (by simpa using hlen) (hullSwapXY H)
                (by simp [hullSwapXY]; omega) (by simp [hullSwapXY]; omega)
                (by rw [hB_S]; exact hL) (by rw [hT_S]; omega)
                (by rw [hL_S]; omega) (by rw [hR_S]; omega)
              rw [step_length_swapXY S, List.length_map] at hres; exact hres
          · by_cases hR : 2 ≤ (S.filter (fun p => decide (p.1 = H.xmax))).length
            · -- Only R ≥ 2 -> flipX maps R to L, swapXY maps L to B -> Case B!
              let SXS := (S.map flipX).map swapXY
              have hndSXS : SXS.Nodup := map_invol_nodup swapXY_invol hndX
              let HXS := hullSwapXY (hullFlipX H)
              have hres := caseB_3n_minus_6 hndSXS (by simpa [SXS] using hlen) HXS
                (by simp [HXS, hullSwapXY, hullFlipX]; omega) (by simp [HXS, hullSwapXY, hullFlipX]; omega)
                (by rw [filter_map_map_length flipX swapXY _ (fun p => decide (p.1 = H.xmax)) S (fun p => by simp [HXS, hullSwapXY, hullFlipX, swapXY, flipX])]; exact hR)
                (by rw [filter_map_map_length flipX swapXY _ (fun p => decide (p.1 = H.xmin)) S (fun p => by simp [HXS, hullSwapXY, hullFlipX, swapXY, flipX])]; omega)
                (by rw [filter_map_map_length flipX swapXY _ (fun p => decide (p.2 = H.ymin)) S (fun p => by simp [HXS, hullSwapXY, hullFlipX, swapXY, flipX])]; omega)
                (by rw [filter_map_map_length flipX swapXY _ (fun p => decide (p.2 = H.ymax)) S (fun p => by simp [HXS, hullSwapXY, hullFlipX, swapXY, flipX])]; omega)
              have hse : (step SXS).length = (step S).length := by
                show (step ((S.map flipX).map swapXY)).length = (step S).length
                rw [step_length_swapXY (S.map flipX), step_length_flipX S]
              have hle : SXS.length = S.length := by simp [SXS]
              rw [hse, hle] at hres; exact hres
            · -- All 4 sides < 2 -> Case C!
              exact caseC_3n_minus_6 hnd hlen H hW hH (by omega) (by omega) (by omega) (by omega)
    · -- 1D horizontal (ymin = ymax)
      have hyeq : ∀ p ∈ S, p.2 = H.ymin := fun p hp => by
        have h1 := H.hymin p hp; have h2 := H.hymax p hp; omega
      exact pop_growth_1d_horiz hnd (by omega) H.ymin hyeq
  · -- 1D vertical (xmin = xmax)
    have hxeq : ∀ p ∈ S, p.1 = H.xmin := fun p hp => by
      have h1 := H.hxmin p hp; have h2 := H.hxmax p hp; omega
    exact pop_growth_1d_vert hnd (by omega) H.xmin hxeq

-- ============================================================
-- COMPLETE EXACT CHARACTERIZATION & CONSTRUCTIVE TIGHTNESS
-- ============================================================

/-- Tightness for n = 3: the L-tromino has 3 cells and 4 cells in generation 1 (3n - 5 = 4). -/
theorem tight_n3 : ∃ S : List Cell, S.Nodup ∧ S.length = 3 ∧ (step S).length = 4 :=
  ⟨[(0, 0), (1, 0), (1, 1)], by simp, rfl, by decide⟩

/-- Tightness for n = 4: the T-tetromino has 4 cells and 7 cells in generation 1 (3n - 5 = 7). -/
theorem tight_n4 : ∃ S : List Cell, S.Nodup ∧ S.length = 4 ∧ (step S).length = 7 :=
  ⟨[(0, 0), (1, 0), (2, 0), (1, 1)], by simp, rfl, by decide⟩

/-- The 1×n horizontal line [(0, 0), (1, 0), ..., (n-1, 0)]. -/
def linePattern (n : Nat) : List Cell :=
  (List.range n).map (fun (i : Nat) => ((i : Int), (0 : Int)))

/-- The 3×(n-2) rectangle {(x, y) : 1 ≤ x ≤ n-2, y ∈ {-1, 0, 1}}. -/
def lineNext (n : Nat) : List Cell :=
  (List.range (n - 2)).flatMap (fun (i : Nat) =>
    [((i : Int) + 1, (-1 : Int)), ((i : Int) + 1, (0 : Int)), ((i : Int) + 1, (1 : Int))])

private theorem linePattern_nodup (n : Nat) : (linePattern n).Nodup := by
  unfold linePattern
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_range, List.mem_singleton] at ha hb
    rcases ha with ⟨i, hi, rfl⟩; rcases hb with ⟨_, rfl, rfl⟩
    intro h; have := congrArg Prod.fst h; dsimp at this; omega

private theorem linePattern_length (n : Nat) : (linePattern n).length = n := by
  simp [linePattern]

private theorem mem_linePattern {n : Nat} {c : Cell} :
    c ∈ linePattern n ↔ 0 ≤ c.1 ∧ c.1 < (n : Int) ∧ c.2 = 0 := by
  simp only [linePattern, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, by omega, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨c.1.toNat, by omega, ?_⟩
    cases c with | mk x y =>
      dsimp at h1 h2 h3
      exact Prod.ext (by omega) (by omega)

private theorem count3_linePattern {n : Nat} (c : Cell) :
    count3 (linePattern n) c =
      (if c.2 = -1 ∨ c.2 = 0 ∨ c.2 = 1 then
        (if 0 ≤ c.1 - 1 ∧ c.1 - 1 < (n : Int) then 1 else 0) +
        (if 0 ≤ c.1     ∧ c.1     < (n : Int) then 1 else 0) +
        (if 0 ≤ c.1 + 1 ∧ c.1 + 1 < (n : Int) then 1 else 0)
       else 0) := by
  unfold count3 nbhd3
  have hlen : ∀ (l : List Cell),
      (l.filter (fun q => decide (q ∈ linePattern n))).length =
      (l.map (fun q => if q ∈ linePattern n then 1 else 0)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases ha : a ∈ linePattern n <;> simp [ha, ih] <;> omega
  rw [hlen]
  simp only [List.map, List.sum_cons, List.sum_nil, mem_linePattern]
  by_cases hy : c.2 = -1 ∨ c.2 = 0 ∨ c.2 = 1
  · rcases hy with hy | hy | hy <;>
    · simp only [hy, true_or, or_true, ↓reduceIte]
      by_cases a : 0 ≤ c.1 - 1 ∧ c.1 - 1 < (n : Int) <;>
      by_cases b : 0 ≤ c.1 ∧ c.1 < (n : Int) <;>
      by_cases d : 0 ≤ c.1 + 1 ∧ c.1 + 1 < (n : Int) <;>
      simp [a, b, d]
  · have hy1 : c.2 - 1 ≠ 0 := by omega
    have hy2 : c.2 ≠ 0 := by omega
    have hy3 : c.2 + 1 ≠ 0 := by omega
    simp only [hy, ↓reduceIte]; simp [hy1, hy2, hy3]

private theorem mem_lineNext {n : Nat} {c : Cell} (hn : 3 ≤ n) :
    c ∈ lineNext n ↔ 1 ≤ c.1 ∧ c.1 ≤ (n : Int) - 2 ∧ (c.2 = -1 ∨ c.2 = 0 ∨ c.2 = 1) := by
  simp only [lineNext, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, hc⟩
    rcases hc with rfl | rfl | rfl <;> exact ⟨by dsimp; omega, by dsimp; omega, by simp⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(c.1 - 1).toNat, by omega, ?_⟩
    cases c with | mk x y =>
      dsimp at h1 h2 h3
      rcases h3 with rfl | rfl | rfl
      · left; exact Prod.ext (by omega) rfl
      · right; left; exact Prod.ext (by omega) rfl
      · right; right; exact Prod.ext (by omega) rfl

private theorem lineNext_nodup_aux (k : Nat) :
    ((List.range k).flatMap (fun (i : Nat) =>
      [((i : Int) + 1, (-1 : Int)), ((i : Int) + 1, (0 : Int)), ((i : Int) + 1, (1 : Int))])).Nodup := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with ⟨i, hi, rfl | rfl | rfl⟩ <;> rcases hb with ⟨j, rfl, rfl | rfl | rfl⟩ <;>
      (intro h; have := congrArg Prod.fst h; dsimp at this; omega)

private theorem lineNext_nodup (n : Nat) : (lineNext n).Nodup :=
  lineNext_nodup_aux (n - 2)

private theorem lineNext_length (n : Nat) : (lineNext n).length = 3 * (n - 2) := by
  unfold lineNext
  induction (n - 2) with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp; omega

/-- Tightness for all n ≥ 3: the 1×n straight line has exactly 3n - 6 live cells in generation 1. -/
theorem tight_line (n : Nat) (hn : 3 ≤ n) :
    (linePattern n).Nodup ∧ (linePattern n).length = n ∧ (step (linePattern n)).length = 3 * n - 6 := by
  refine ⟨linePattern_nodup n, linePattern_length n, ?_⟩
  have hsub1 : ∀ c ∈ step (linePattern n), c ∈ lineNext n := by
    intro c hc
    have hal : aliveNext (linePattern n) c = true := (mem_step_iff (linePattern n) c).mp hc
    have h3 : 3 ≤ count3 (linePattern n) c := count3_ge_3_of_aliveNext hal
    rw [mem_lineNext hn]
    have hcnt := count3_linePattern (n := n) c
    by_cases hy : c.2 = -1 ∨ c.2 = 0 ∨ c.2 = 1
    · simp only [hy, ↓reduceIte] at hcnt
      rw [hcnt] at h3
      split at h3 <;> split at h3 <;> split at h3 <;> first | omega | exact ⟨by omega, by omega, hy⟩
    · simp only [hy, ↓reduceIte] at hcnt; omega
  have hsub2 : ∀ c ∈ lineNext n, c ∈ step (linePattern n) := by
    intro c hc
    rw [mem_lineNext hn] at hc
    rcases hc with ⟨h1, h2, hy⟩
    rw [mem_step_iff, aliveNext_iff_count3]
    left
    have hcnt := count3_linePattern (n := n) c
    simp only [hy, ↓reduceIte] at hcnt
    split at hcnt <;> split at hcnt <;> split at hcnt <;> omega
  have hle1 := nodup_length_le_of_subset (step_nodup (linePattern n)) hsub1
  have hle2 := nodup_length_le_of_subset (lineNext_nodup n) hsub2
  rw [lineNext_length n] at hle1 hle2
  omega

/-- Combined exact sharp theorem for every finite B3/S23 pattern S of n live cells. -/
theorem pop_growth_exact {S : List Cell} (hnd : S.Nodup) :
    (S.length ≤ 2 → (step S).length = 0) ∧
    (S.length = 3 → (step S).length ≤ 4) ∧
    (S.length = 4 → (step S).length ≤ 7) ∧
    (5 ≤ S.length → (step S).length ≤ 3 * S.length - 6) :=
  ⟨pop_growth_le_two, pop_growth_n3 hnd, pop_growth_n4 hnd, pop_growth_3n_minus_6 hnd⟩

end PopGrowth
