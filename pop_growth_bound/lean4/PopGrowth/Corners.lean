import PopGrowth.Geometry

namespace PopGrowth

def hullFlipX {S : List Cell} (H : Hull S) : Hull (S.map flipX) where
  xmin := -H.xmax; xmax := -H.xmin
  ymin := H.ymin; ymax := H.ymax
  smin := -H.dmax; smax := -H.dmin
  dmin := -H.smax; dmax := -H.smin
  hxmin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hxmax q hq; simp [flipX]; omega
  hxmax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hxmin q hq; simp [flipX]; omega
  hymin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact H.hymin q hq
  hymax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact H.hymax q hq
  hsmin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hdmax q hq; simp [flipX]; omega
  hsmax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hdmin q hq; simp [flipX]; omega
  hdmin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hsmax q hq; simp [flipX]; omega
  hdmax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hsmin q hq; simp [flipX]; omega
  ex_xmin := by rcases H.ex_xmax with ⟨q, hq, h⟩; exact ⟨flipX q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipX, h]⟩
  ex_xmax := by rcases H.ex_xmin with ⟨q, hq, h⟩; exact ⟨flipX q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipX, h]⟩
  ex_ymin := by rcases H.ex_ymin with ⟨q, hq, h⟩; exact ⟨flipX q, List.mem_map.mpr ⟨q, hq, rfl⟩, h⟩
  ex_ymax := by rcases H.ex_ymax with ⟨q, hq, h⟩; exact ⟨flipX q, List.mem_map.mpr ⟨q, hq, rfl⟩, h⟩
  ex_smin := by rcases H.ex_dmax with ⟨q, hq, h⟩; exact ⟨flipX q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipX]; omega⟩
  ex_smax := by rcases H.ex_dmin with ⟨q, hq, h⟩; exact ⟨flipX q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipX]; omega⟩
  ex_dmin := by rcases H.ex_smax with ⟨q, hq, h⟩; exact ⟨flipX q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipX]; omega⟩
  ex_dmax := by rcases H.ex_smin with ⟨q, hq, h⟩; exact ⟨flipX q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipX]; omega⟩

-- The 3-cell L-shape at each corner
def L_TR (S : List Cell) (H : Hull S) : Prop :=
  (H.xmax - 1, H.ymax) ∈ S ∧ (H.xmax - 1, H.ymax - 1) ∈ S ∧ (H.xmax, H.ymax - 1) ∈ S

def L_TL (S : List Cell) (H : Hull S) : Prop :=
  (H.xmin + 1, H.ymax) ∈ S ∧ (H.xmin + 1, H.ymax - 1) ∈ S ∧ (H.xmin, H.ymax - 1) ∈ S

def L_BR (S : List Cell) (H : Hull S) : Prop :=
  (H.xmax - 1, H.ymin) ∈ S ∧ (H.xmax - 1, H.ymin + 1) ∈ S ∧ (H.xmax, H.ymin + 1) ∈ S

def L_BL (S : List Cell) (H : Hull S) : Prop :=
  (H.xmin + 1, H.ymin) ∈ S ∧ (H.xmin + 1, H.ymin + 1) ∈ S ∧ (H.xmin, H.ymin + 1) ∈ S

-- Helper: if 1 element is in L.filter P, then (L.filter P).length ≥ 1
theorem filter_length_ge_one_of_mem {α : Type} {l : List α} {P : α → Bool} {a : α}
    (ha : a ∈ l) (hP : P a = true) : 1 ≤ (l.filter P).length := by
  have hmem : a ∈ l.filter P := List.mem_filter.mpr ⟨ha, hP⟩
  exact List.length_pos_of_mem hmem

-- Helper: if 2 distinct elements are in L.filter P, then (L.filter P).length ≥ 2
theorem filter_length_ge_two_of_mem {α : Type} [DecidableEq α] {l : List α} {P : α → Bool}
    {a b : α} (hne : a ≠ b) (ha : a ∈ l) (hPa : P a = true) (hb : b ∈ l) (hPb : P b = true) :
    2 ≤ (l.filter P).length := by
  have hnd : ([a, b] : List α).Nodup := by simp [hne]
  have hsub : ∀ x ∈ [a, b], x ∈ l.filter P := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_filter.mpr ⟨ha, hPa⟩
    · exact List.mem_filter.mpr ⟨hb, hPb⟩
  exact nodup_length_le_of_subset hnd hsub

-- Helper: any cell q with q.1 + q.2 = smax + 2 has count3 S q ≤ 1, hence dead!
theorem dead_of_sum_eq_smax_add_2 {S : List Cell} (H : Hull S) {q : Cell}
    (hq : q.1 + q.2 = H.smax + 2) : aliveNext S q = false := by
  apply aliveNext_false_of_count3_le_two
  apply Nat.le_trans (count3_le_of_subset (cand := [(q.1 - 1, q.2 - 1)]) _) (by simp)
  intro p hpN hpS
  rw [mem_nbhd3_iff] at hpN
  have hs := H.hsmax p hpS
  rcases p with ⟨px, py⟩; simp only [List.mem_singleton, Prod.mk.injEq] at hs hpN ⊢
  omega

-- Helper: any cell q with q.1 + q.2 = smax + 1 is alive ONLY IF (q.1-1,q.2), (q.1,q.2-1), (q.1-1,q.2-1) ∈ S!
theorem alive_sum_eq_smax_add_1 {S : List Cell} (H : Hull S) {q : Cell}
    (hq : q.1 + q.2 = H.smax + 1) (hal : aliveNext S q = true) :
    (q.1 - 1, q.2) ∈ S ∧ (q.1, q.2 - 1) ∈ S ∧ (q.1 - 1, q.2 - 1) ∈ S := by
  have h3 := count3_ge_3_of_aliveNext hal
  have hsub : ∀ p ∈ nbhd3 q, p ∈ S →
      p ∈ [(q.1 - 1, q.2), (q.1, q.2 - 1), (q.1 - 1, q.2 - 1)] := by
    intro p hpN hpS
    rw [mem_nbhd3_iff] at hpN
    have hs := H.hsmax p hpS
    rcases p with ⟨px, py⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs hpN ⊢
    omega
  have hmem : ∀ a ∈ [(q.1 - 1, q.2), (q.1, q.2 - 1), (q.1 - 1, q.2 - 1)], a ∈ S := by
    intro a ha
    apply Classical.byContradiction; intro hna
    have hsub' : ∀ p ∈ nbhd3 q, p ∈ S →
        p ∈ ([(q.1 - 1, q.2), (q.1, q.2 - 1), (q.1 - 1, q.2 - 1)] : List Cell).erase a := by
      intro p hpN hpS
      exact (List.mem_erase_of_ne (by intro h; subst h; exact hna hpS)).mpr (hsub p hpN hpS)
    have hle := count3_le_of_subset hsub'
    rw [List.length_erase_of_mem ha] at hle
    simp at hle
    omega
  exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩

-- Basic Corner-Defect Lemma for TR:
-- If (xmax, ymax) ∉ S and ¬ L_TR S H, then D_TR ≥ 1!
theorem corner_TR_ge_one {S : List Cell} (H : Hull S)
    (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hc : (H.xmax, H.ymax) ∉ S) (hnotL : ¬ L_TR S H) :
    1 ≤ ((deadPairs S).filter (fun pq => inTR H pq.2)).length := by
  rcases H.ex_smax with ⟨p, hpS, hps⟩
  have hpx1 := H.hxmin p hpS; have hpx2 := H.hxmax p hpS
  have hpy1 := H.hymin p hpS; have hpy2 := H.hymax p hpS
  have hnotboth : ¬(p.1 = H.xmax ∧ p.2 = H.ymax) := by
    rintro ⟨hx, hy⟩
    have : p = (H.xmax, H.ymax) := Prod.ext hx hy
    exact hc (this ▸ hpS)
  by_cases hpx : p.1 < H.xmax
  · by_cases hpy : p.2 < H.ymax
    · -- Interior of S_TR: q = (p.1 + 1, p.2 + 1) is in R_TR and DEAD!
      let q : Cell := (p.1 + 1, p.2 + 1)
      have hdead : aliveNext S q = false := dead_of_sum_eq_smax_add_2 H (by simp [q]; omega)
      have hdp : (p, q) ∈ deadPairs S := by
        rw [mem_deadPairs_iff]; exact ⟨hpS, by rw [mem_nbhd3_iff]; simp [q]; omega, hdead⟩
      have hin : inTR H q = true := by
        simp only [inTR, inBox, q, Bool.and_eq_true, decide_eq_true_eq]; omega
      exact filter_length_ge_one_of_mem hdp hin
    · -- p.2 = ymax, p.1 < xmax: look at q = (p.1 + 1, ymax) ∈ R_TR
      have hpyeq : p.2 = H.ymax := by omega
      let q : Cell := (p.1 + 1, H.ymax)
      have hin : inTR H q = true := by
        simp only [inTR, inBox, q, Bool.and_eq_true, decide_eq_true_eq]; omega
      cases hal : aliveNext S q
      · have hdp : (p, q) ∈ deadPairs S := by
          rw [mem_deadPairs_iff]; exact ⟨hpS, by rw [mem_nbhd3_iff]; simp [q]; omega, hal⟩
        exact filter_length_ge_one_of_mem hdp hin
      · -- q is alive! So p' = (p.1 + 1, ymax - 1) ∈ S and (p.1, ymax - 1) ∈ S!
        have ⟨_, hp'S, hpmS⟩ := alive_sum_eq_smax_add_1 H (q := q) (by simp [q]; omega) hal
        simp only [q] at hp'S hpmS
        by_cases hp1 : p.1 + 1 < H.xmax
        · -- Then p' = (p.1 + 1, ymax - 1) has p'.1 < xmax, p'.2 < ymax, and p'.1 + p'.2 = smax!
          let q2 : Cell := (p.1 + 2, H.ymax)
          have hdead2 : aliveNext S q2 = false := dead_of_sum_eq_smax_add_2 H (by simp [q2]; omega)
          have hdp2 : ((p.1 + 1, H.ymax - 1), q2) ∈ deadPairs S := by
            rw [mem_deadPairs_iff]; exact ⟨hp'S, by rw [mem_nbhd3_iff]; simp [q2]; omega, hdead2⟩
          have hin2 : inTR H q2 = true := by
            simp only [inTR, inBox, q2, Bool.and_eq_true, decide_eq_true_eq]; omega
          exact filter_length_ge_one_of_mem hdp2 hin2
        · -- p.1 = xmax - 1, so L_TR holds! Contradiction!
          have hp1eq : p.1 = H.xmax - 1 := by omega
          exfalso; apply hnotL
          refine ⟨?_, ?_, ?_⟩
          · have : (H.xmax - 1, H.ymax) = p := Prod.ext hp1eq.symm hpyeq.symm
            exact this ▸ hpS
          · have h' : p.1 + 1 - 1 = H.xmax - 1 := by omega
            rwa [h'] at hpmS
          · have : p.1 + 1 = H.xmax := by omega
            rwa [this] at hp'S
  · -- p.1 = xmax, p.2 < ymax: look at q = (xmax, p.2 + 1) ∈ R_TR
    have hpxeq : p.1 = H.xmax := by omega
    have hpy : p.2 < H.ymax := by omega
    let q : Cell := (H.xmax, p.2 + 1)
    have hin : inTR H q = true := by
      simp only [inTR, inBox, q, Bool.and_eq_true, decide_eq_true_eq]; omega
    cases hal : aliveNext S q
    · have hdp : (p, q) ∈ deadPairs S := by
        rw [mem_deadPairs_iff]; exact ⟨hpS, by rw [mem_nbhd3_iff]; simp [q]; omega, hal⟩
      exact filter_length_ge_one_of_mem hdp hin
    · have ⟨hp'S, _, hpmS⟩ := alive_sum_eq_smax_add_1 H (q := q) (by simp [q]; omega) hal
      simp only [q] at hp'S hpmS
      by_cases hp2 : p.2 + 1 < H.ymax
      · let q2 : Cell := (H.xmax, p.2 + 2)
        have hdead2 : aliveNext S q2 = false := dead_of_sum_eq_smax_add_2 H (by simp [q2]; omega)
        have hdp2 : ((H.xmax - 1, p.2 + 1), q2) ∈ deadPairs S := by
          rw [mem_deadPairs_iff]; exact ⟨hp'S, by rw [mem_nbhd3_iff]; simp [q2]; omega, hdead2⟩
        have hin2 : inTR H q2 = true := by
          simp only [inTR, inBox, q2, Bool.and_eq_true, decide_eq_true_eq]; omega
        exact filter_length_ge_one_of_mem hdp2 hin2
      · have hp2eq : p.2 = H.ymax - 1 := by omega
        exfalso; apply hnotL
        refine ⟨?_, ?_, ?_⟩
        · have : p.2 + 1 = H.ymax := by omega
          rwa [this] at hp'S
        · have h' : p.2 + 1 - 1 = H.ymax - 1 := by omega
          rwa [h'] at hpmS
        · have : (H.xmax, H.ymax - 1) = p := Prod.ext hpxeq.symm hp2eq.symm
          exact this ▸ hpS

-- Strengthened Corner-Defect Lemma for TR (when k_T = 1 and k_R = 1):
-- Either D_TR ≥ 2, OR (D_TR ≥ 1 AND ∃ p ∈ S with p.1 + p.2 = smax and aliveNext S p = false)!
theorem corner_TR_strong {S : List Cell} (H : Hull S)
    (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hc : (H.xmax, H.ymax) ∉ S) (hnotL : ¬ L_TR S H)
    (hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q)
    (hkR : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmax → q.1 = H.xmax → p = q) :
    2 ≤ ((deadPairs S).filter (fun pq => inTR H pq.2)).length ∨
    (1 ≤ ((deadPairs S).filter (fun pq => inTR H pq.2)).length ∧
     ∃ p ∈ S, p.1 + p.2 = H.smax ∧ aliveNext S p = false) := by
  have hge1 := corner_TR_ge_one H hW hH hc hnotL
  rcases H.ex_smax with ⟨p, hpS, hps⟩
  have hpx1 := H.hxmin p hpS; have hpx2 := H.hxmax p hpS
  have hpy1 := H.hymin p hpS; have hpy2 := H.hymax p hpS
  have hnotboth : ¬(p.1 = H.xmax ∧ p.2 = H.ymax) := by
    rintro ⟨hx, hy⟩; have : p = (H.xmax, H.ymax) := Prod.ext hx hy; exact hc (this ▸ hpS)
  -- Helper: given an interior cell u ∈ S on smax (u.1 < xmax, u.2 < ymax), either D_TR ≥ 2 or u is dead!
  have hinterior : ∀ u ∈ S, u.1 + u.2 = H.smax → u.1 < H.xmax → u.2 < H.ymax →
      2 ≤ ((deadPairs S).filter (fun pq => inTR H pq.2)).length ∨
      aliveNext S u = false := by
    intro u huS hus hux huy
    let q0 : Cell := (u.1 + 1, u.2 + 1)
    have hdead0 : aliveNext S q0 = false := dead_of_sum_eq_smax_add_2 H (by simp [q0]; omega)
    have hdp0 : (u, q0) ∈ deadPairs S := by
      rw [mem_deadPairs_iff]; exact ⟨huS, by rw [mem_nbhd3_iff]; simp [q0]; omega, hdead0⟩
    have hin0 : inTR H q0 = true := by
      have := H.hxmin u huS; have := H.hymin u huS
      simp only [inTR, inBox, q0, Bool.and_eq_true, decide_eq_true_eq]; omega
    let q1 : Cell := (u.1 + 1, u.2)
    let q2 : Cell := (u.1, u.2 + 1)
    cases hal1 : aliveNext S q1
    · left
      have hdp1 : (u, q1) ∈ deadPairs S := by
        rw [mem_deadPairs_iff]; exact ⟨huS, by rw [mem_nbhd3_iff]; simp [q1]; omega, hal1⟩
      have hin1 : inTR H q1 = true := by
        have := H.hxmin u huS; have := H.hymin u huS
        simp only [inTR, inBox, q1, Bool.and_eq_true, decide_eq_true_eq]; omega
      exact filter_length_ge_two_of_mem (by intro h; have := (Prod.mk.inj (Prod.mk.inj h).2).2; change u.2 + 1 = u.2 at this; omega)
        hdp0 hin0 hdp1 hin1
    · cases hal2 : aliveNext S q2
      · left
        have hdp2 : (u, q2) ∈ deadPairs S := by
          rw [mem_deadPairs_iff]; exact ⟨huS, by rw [mem_nbhd3_iff]; simp [q2]; omega, hal2⟩
        have hin2 : inTR H q2 = true := by
          have := H.hxmin u huS; have := H.hymin u huS
          simp only [inTR, inBox, q2, Bool.and_eq_true, decide_eq_true_eq]; omega
        exact filter_length_ge_two_of_mem (by intro h; have := (Prod.mk.inj (Prod.mk.inj h).2).1; change u.1 + 1 = u.1 at this; omega)
          hdp0 hin0 hdp2 hin2
      · -- Both q1 and q2 are alive! So u has 4 neighbors + itself = 5 in nbhd3 u -> u is DEAD!
        right
        have ⟨_, ha1, ha2⟩ := alive_sum_eq_smax_add_1 H (q := q1) (by simp [q1]; omega) hal1
        have ⟨hb1, _, hb2⟩ := alive_sum_eq_smax_add_1 H (q := q2) (by simp [q2]; omega) hal2
        simp only [q1, q2] at ha1 ha2 hb1 hb2
        apply aliveNext_false_of_count3_ge_five
        have hsub5 : ([u, (u.1 + 1, u.2 - 1), (u.1, u.2 - 1), (u.1 - 1, u.2 + 1), (u.1 - 1, u.2)] : List Cell).length ≤ count3 S u := by
          apply count3_ge_of_subset
          · rcases u with ⟨ux, uy⟩
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              List.nodup_nil, and_true, not_or]
            refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
              ⟨by omega, by omega⟩, by omega, by simp⟩
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> (rw [mem_nbhd3_iff]; omega)
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact huS
            · exact ha1
            · have : u.1 + 1 - 1 = u.1 := by omega
              rwa [this] at ha2
            · exact hb1
            · have : u.2 + 1 - 1 = u.2 := by omega
              rwa [this] at hb2
        simpa using hsub5
  by_cases hpx : p.1 < H.xmax
  · by_cases hpy : p.2 < H.ymax
    · rcases hinterior p hpS hps hpx hpy with h2 | hdead
      · exact Or.inl h2
      · exact Or.inr ⟨hge1, p, hpS, hps, hdead⟩
    · have hpyeq : p.2 = H.ymax := by omega
      let q : Cell := (p.1 + 1, H.ymax)
      have hin : inTR H q = true := by
        simp only [inTR, inBox, q, Bool.and_eq_true, decide_eq_true_eq]; omega
      cases hal : aliveNext S q
      · -- q is dead! Check if (p.1, ymax-1) ∈ S or (p.1+1, ymax-1) ∈ S
        have hdp : (p, q) ∈ deadPairs S := by
          rw [mem_deadPairs_iff]; exact ⟨hpS, by rw [mem_nbhd3_iff]; simp [q]; omega, hal⟩
        by_cases hm1 : (p.1, H.ymax - 1) ∈ S
        · left
          have hdp2 : ((p.1, H.ymax - 1), q) ∈ deadPairs S := by
            rw [mem_deadPairs_iff]; exact ⟨hm1, by rw [mem_nbhd3_iff]; simp [q]; omega, hal⟩
          exact filter_length_ge_two_of_mem (by intro h; have := (Prod.mk.inj (Prod.mk.inj h).1).2; omega)
            hdp hin hdp2 hin
        · by_cases hm2 : (p.1 + 1, H.ymax - 1) ∈ S
          · left
            have hdp2 : ((p.1 + 1, H.ymax - 1), q) ∈ deadPairs S := by
              rw [mem_deadPairs_iff]; exact ⟨hm2, by rw [mem_nbhd3_iff]; simp [q]; omega, hal⟩
            exact filter_length_ge_two_of_mem (by intro h; have := (Prod.mk.inj (Prod.mk.inj h).1).2; omega)
              hdp hin hdp2 hin
          · -- Neither (p.1, ymax-1) nor (p.1+1, ymax-1) is in S!
            -- Since k_T = 1, p's ONLY possible cells in nbhd3 p ∩ S are p and (p.1 - 1, ymax - 1)!
            right
            refine ⟨hge1, p, hpS, hps, ?_⟩
            apply aliveNext_false_of_count3_le_two
            apply Nat.le_trans (count3_le_of_subset (cand := [p, (p.1 - 1, H.ymax - 1)]) _) (by simp)
            intro x hxN hxS
            rw [mem_nbhd3_iff] at hxN
            have hxy := H.hymax x hxS
            by_cases hxyeq : x.2 = H.ymax
            · have heq := hkT x hxS p hpS hxyeq hpyeq
              simp [heq]
            · have hxy2 : x.2 = H.ymax - 1 := by omega
              have hxx : x.1 = p.1 - 1 ∨ x.1 = p.1 ∨ x.1 = p.1 + 1 := by omega
              rcases hxx with hx1 | hx2 | hx3
              · have : x = (p.1 - 1, H.ymax - 1) := Prod.ext hx1 hxy2
                simp [this]
              · have h' : x = (p.1, H.ymax - 1) := Prod.ext hx2 hxy2; exact absurd (h' ▸ hxS) hm1
              · have h' : x = (p.1 + 1, H.ymax - 1) := Prod.ext hx3 hxy2; exact absurd (h' ▸ hxS) hm2
      · -- q is alive! So p' = (p.1 + 1, ymax - 1) ∈ S on smax!
        have ⟨_, hp'S, hpmS⟩ := alive_sum_eq_smax_add_1 H (q := q) (by simp [q]; omega) hal
        simp only [q] at hp'S hpmS
        by_cases hp1 : p.1 + 1 < H.xmax
        · rcases hinterior (p.1 + 1, H.ymax - 1) hp'S (by simp; omega) hp1 (by omega) with h2 | hdead
          · exact Or.inl h2
          · exact Or.inr ⟨hge1, (p.1 + 1, H.ymax - 1), hp'S, by simp; omega, hdead⟩
        · have hp1eq : p.1 = H.xmax - 1 := by omega
          exfalso; apply hnotL
          refine ⟨?_, ?_, ?_⟩
          · have h' : (H.xmax - 1, H.ymax) = p := Prod.ext hp1eq.symm hpyeq.symm; exact h' ▸ hpS
          · have h' : p.1 + 1 - 1 = H.xmax - 1 := by omega
            rwa [h'] at hpmS
          · have : p.1 + 1 = H.xmax := by omega
            rwa [this] at hp'S
  · -- p.1 = xmax, p.2 < ymax (symmetric!)
    have hpxeq : p.1 = H.xmax := by omega
    have hpy : p.2 < H.ymax := by omega
    let q : Cell := (H.xmax, p.2 + 1)
    have hin : inTR H q = true := by
      simp only [inTR, inBox, q, Bool.and_eq_true, decide_eq_true_eq]; omega
    cases hal : aliveNext S q
    · have hdp : (p, q) ∈ deadPairs S := by
        rw [mem_deadPairs_iff]; exact ⟨hpS, by rw [mem_nbhd3_iff]; simp [q]; omega, hal⟩
      by_cases hm1 : (H.xmax - 1, p.2) ∈ S
      · left
        have hdp2 : ((H.xmax - 1, p.2), q) ∈ deadPairs S := by
          rw [mem_deadPairs_iff]; exact ⟨hm1, by rw [mem_nbhd3_iff]; simp [q]; omega, hal⟩
        exact filter_length_ge_two_of_mem (by intro h; have := (Prod.mk.inj (Prod.mk.inj h).1).1; omega)
          hdp hin hdp2 hin
      · by_cases hm2 : (H.xmax - 1, p.2 + 1) ∈ S
        · left
          have hdp2 : ((H.xmax - 1, p.2 + 1), q) ∈ deadPairs S := by
            rw [mem_deadPairs_iff]; exact ⟨hm2, by rw [mem_nbhd3_iff]; simp [q]; omega, hal⟩
          exact filter_length_ge_two_of_mem (by intro h; have := (Prod.mk.inj (Prod.mk.inj h).1).1; omega)
            hdp hin hdp2 hin
        · right
          refine ⟨hge1, p, hpS, hps, ?_⟩
          apply aliveNext_false_of_count3_le_two
          apply Nat.le_trans (count3_le_of_subset (cand := [p, (H.xmax - 1, p.2 - 1)]) _) (by simp)
          intro x hxN hxS
          rw [mem_nbhd3_iff] at hxN
          have hxx := H.hxmax x hxS
          by_cases hxxeq : x.1 = H.xmax
          · have heq := hkR x hxS p hpS hxxeq hpxeq
            simp [heq]
          · have hxx2 : x.1 = H.xmax - 1 := by omega
            have hxy : x.2 = p.2 - 1 ∨ x.2 = p.2 ∨ x.2 = p.2 + 1 := by omega
            rcases hxy with hy1 | hy2 | hy3
            · have : x = (H.xmax - 1, p.2 - 1) := Prod.ext hxx2 hy1
              simp [this]
            · have h' : x = (H.xmax - 1, p.2) := Prod.ext hxx2 hy2; exact absurd (h' ▸ hxS) hm1
            · have h' : x = (H.xmax - 1, p.2 + 1) := Prod.ext hxx2 hy3; exact absurd (h' ▸ hxS) hm2
    · have ⟨hp'S, _, hpmS⟩ := alive_sum_eq_smax_add_1 H (q := q) (by simp [q]; omega) hal
      simp only [q] at hp'S hpmS
      by_cases hp2 : p.2 + 1 < H.ymax
      · rcases hinterior (H.xmax - 1, p.2 + 1) hp'S (by simp; omega) (by omega) hp2 with h2 | hdead
        · exact Or.inl h2
        · exact Or.inr ⟨hge1, (H.xmax - 1, p.2 + 1), hp'S, by simp; omega, hdead⟩
      · have hp2eq : p.2 = H.ymax - 1 := by omega
        exfalso; apply hnotL
        refine ⟨?_, ?_, ?_⟩
        · have : p.2 + 1 = H.ymax := by omega
          rwa [this] at hp'S
        · have h' : p.2 + 1 - 1 = H.ymax - 1 := by omega
          rwa [h'] at hpmS
        · have h' : (H.xmax, H.ymax - 1) = p := Prod.ext hpxeq.symm hp2eq.symm; exact h' ▸ hpS

-- Transfer corner lemmas to TL (via flipX), BR (via flipY), BL (via flipX then flipY)
theorem inTR_hullFlipX {S : List Cell} (H : Hull S) (q : Cell) :
    inTR (hullFlipX H) (flipX q) = inTL H q := by
  rcases q with ⟨qx, qy⟩
  apply Bool.eq_iff_iff.mpr
  simp only [inTR, inTL, inBox, Bool.and_eq_true, decide_eq_true_eq]
  simp only [hullFlipX, flipX]
  constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩ <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

theorem inTR_hullFlipY {S : List Cell} (H : Hull S) (q : Cell) :
    inTR (hullFlipY H) (flipY q) = inBR H q := by
  rcases q with ⟨qx, qy⟩
  apply Bool.eq_iff_iff.mpr
  simp only [inTR, inBR, inBox, Bool.and_eq_true, decide_eq_true_eq]
  simp only [hullFlipY, flipY]
  constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩ <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

theorem inTL_hullFlipY {S : List Cell} (H : Hull S) (q : Cell) :
    inTL (hullFlipY H) (flipY q) = inBL H q := by
  rcases q with ⟨qx, qy⟩
  apply Bool.eq_iff_iff.mpr
  simp only [inTL, inBL, inBox, Bool.and_eq_true, decide_eq_true_eq]
  simp only [hullFlipY, flipY]
  constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩ <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

theorem corner_TL_ge_one {S : List Cell} (hnd : S.Nodup) (H : Hull S)
    (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hc : (H.xmin, H.ymax) ∉ S) (hnotL : ¬ L_TL S H) :
    1 ≤ ((deadPairs S).filter (fun pq => inTL H pq.2)).length := by
  have hD : ((deadPairs (S.map flipX)).filter (fun pq => inTR (hullFlipX H) pq.2)).length =
      ((deadPairs S).filter (fun pq => inTL H pq.2)).length :=
    deadPairs_filter_map_invol flipX_invol flipX_nbhd3 hnd _ _ (fun _ q => inTR_hullFlipX H q)
  rw [← hD]
  apply corner_TR_ge_one (hullFlipX H) (by simp [hullFlipX]; omega) hH
  · intro hm; apply hc
    have h1 : flipX (H.xmin, H.ymax) = ((hullFlipX H).xmax, (hullFlipX H).ymax) := by simp [flipX, hullFlipX]
    exact (mem_map_invol flipX_invol S (H.xmin, H.ymax)).mp (h1 ▸ hm)
  · intro ⟨h1, h2, h3⟩; apply hnotL
    have e1 : flipX (H.xmin + 1, H.ymax) = ((hullFlipX H).xmax - 1, (hullFlipX H).ymax) := by simp [flipX, hullFlipX]; omega
    have e2 : flipX (H.xmin + 1, H.ymax - 1) = ((hullFlipX H).xmax - 1, (hullFlipX H).ymax - 1) := by simp [flipX, hullFlipX]; omega
    have e3 : flipX (H.xmin, H.ymax - 1) = ((hullFlipX H).xmax, (hullFlipX H).ymax - 1) := by simp [flipX, hullFlipX]
    exact ⟨(mem_map_invol flipX_invol S _).mp (e1 ▸ h1),
           (mem_map_invol flipX_invol S _).mp (e2 ▸ h2),
           (mem_map_invol flipX_invol S _).mp (e3 ▸ h3)⟩

theorem corner_BR_ge_one {S : List Cell} (hnd : S.Nodup) (H : Hull S)
    (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hc : (H.xmax, H.ymin) ∉ S) (hnotL : ¬ L_BR S H) :
    1 ≤ ((deadPairs S).filter (fun pq => inBR H pq.2)).length := by
  have hD : ((deadPairs (S.map flipY)).filter (fun pq => inTR (hullFlipY H) pq.2)).length =
      ((deadPairs S).filter (fun pq => inBR H pq.2)).length :=
    deadPairs_filter_map_invol flipY_invol flipY_nbhd3 hnd _ _ (fun _ q => inTR_hullFlipY H q)
  rw [← hD]
  apply corner_TR_ge_one (hullFlipY H) hW (by simp [hullFlipY]; omega)
  · intro hm; apply hc
    have h1 : flipY (H.xmax, H.ymin) = ((hullFlipY H).xmax, (hullFlipY H).ymax) := by simp [flipY, hullFlipY]
    exact (mem_map_invol flipY_invol S (H.xmax, H.ymin)).mp (h1 ▸ hm)
  · intro ⟨h1, h2, h3⟩; apply hnotL
    have e1 : flipY (H.xmax - 1, H.ymin) = ((hullFlipY H).xmax - 1, (hullFlipY H).ymax) := by simp [flipY, hullFlipY]
    have e2 : flipY (H.xmax - 1, H.ymin + 1) = ((hullFlipY H).xmax - 1, (hullFlipY H).ymax - 1) := by simp [flipY, hullFlipY]; omega
    have e3 : flipY (H.xmax, H.ymin + 1) = ((hullFlipY H).xmax, (hullFlipY H).ymax - 1) := by simp [flipY, hullFlipY]; omega
    exact ⟨(mem_map_invol flipY_invol S _).mp (e1 ▸ h1),
           (mem_map_invol flipY_invol S _).mp (e2 ▸ h2),
           (mem_map_invol flipY_invol S _).mp (e3 ▸ h3)⟩

theorem corner_BL_ge_one {S : List Cell} (hnd : S.Nodup) (H : Hull S)
    (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hc : (H.xmin, H.ymin) ∉ S) (hnotL : ¬ L_BL S H) :
    1 ≤ ((deadPairs S).filter (fun pq => inBL H pq.2)).length := by
  have hD : ((deadPairs (S.map flipY)).filter (fun pq => inTL (hullFlipY H) pq.2)).length =
      ((deadPairs S).filter (fun pq => inBL H pq.2)).length :=
    deadPairs_filter_map_invol flipY_invol flipY_nbhd3 hnd _ _ (fun _ q => inTL_hullFlipY H q)
  rw [← hD]
  apply corner_TL_ge_one (map_invol_nodup flipY_invol hnd) (hullFlipY H) hW (by simp [hullFlipY]; omega)
  · intro hm; apply hc
    have h1 : flipY (H.xmin, H.ymin) = ((hullFlipY H).xmin, (hullFlipY H).ymax) := by simp [flipY, hullFlipY]
    exact (mem_map_invol flipY_invol S (H.xmin, H.ymin)).mp (h1 ▸ hm)
  · intro ⟨h1, h2, h3⟩; apply hnotL
    have e1 : flipY (H.xmin + 1, H.ymin) = ((hullFlipY H).xmin + 1, (hullFlipY H).ymax) := by simp [flipY, hullFlipY]
    have e2 : flipY (H.xmin + 1, H.ymin + 1) = ((hullFlipY H).xmin + 1, (hullFlipY H).ymax - 1) := by simp [flipY, hullFlipY]; omega
    have e3 : flipY (H.xmin, H.ymin + 1) = ((hullFlipY H).xmin, (hullFlipY H).ymax - 1) := by simp [flipY, hullFlipY]; omega
    exact ⟨(mem_map_invol flipY_invol S _).mp (e1 ▸ h1),
           (mem_map_invol flipY_invol S _).mp (e2 ▸ h2),
           (mem_map_invol flipY_invol S _).mp (e3 ▸ h3)⟩

theorem corner_TL_strong {S : List Cell} (hnd : S.Nodup) (H : Hull S)
    (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hc : (H.xmin, H.ymax) ∉ S) (hnotL : ¬ L_TL S H)
    (hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q)
    (hkL : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmin → q.1 = H.xmin → p = q) :
    2 ≤ ((deadPairs S).filter (fun pq => inTL H pq.2)).length ∨
    (1 ≤ ((deadPairs S).filter (fun pq => inTL H pq.2)).length ∧
     ∃ p ∈ S, p.1 - p.2 = H.dmin ∧ aliveNext S p = false) := by
  have hD : ((deadPairs (S.map flipX)).filter (fun pq => inTR (hullFlipX H) pq.2)).length =
      ((deadPairs S).filter (fun pq => inTL H pq.2)).length :=
    deadPairs_filter_map_invol flipX_invol flipX_nbhd3 hnd _ _ (fun _ q => inTR_hullFlipX H q)
  have hres := corner_TR_strong (hullFlipX H) (by simp [hullFlipX]; omega) hH
    (by intro hm; apply hc
        have h1 : flipX (H.xmin, H.ymax) = ((hullFlipX H).xmax, (hullFlipX H).ymax) := by simp [flipX, hullFlipX]
        exact (mem_map_invol flipX_invol S _).mp (h1 ▸ hm))
    (by intro ⟨h1, h2, h3⟩; apply hnotL
        have e1 : flipX (H.xmin + 1, H.ymax) = ((hullFlipX H).xmax - 1, (hullFlipX H).ymax) := by simp [flipX, hullFlipX]; omega
        have e2 : flipX (H.xmin + 1, H.ymax - 1) = ((hullFlipX H).xmax - 1, (hullFlipX H).ymax - 1) := by simp [flipX, hullFlipX]; omega
        have e3 : flipX (H.xmin, H.ymax - 1) = ((hullFlipX H).xmax, (hullFlipX H).ymax - 1) := by simp [flipX, hullFlipX]
        exact ⟨(mem_map_invol flipX_invol S _).mp (e1 ▸ h1),
               (mem_map_invol flipX_invol S _).mp (e2 ▸ h2),
               (mem_map_invol flipX_invol S _).mp (e3 ▸ h3)⟩)
    (by intro a ha b hb ha2 hb2
        rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
        rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
        have := hkT a0 ha0 b0 hb0 ha2 hb2; simp [this])
    (by intro a ha b hb ha1 hb1
        rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
        rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
        simp only [flipX, hullFlipX] at ha1 hb1
        have := hkL a0 ha0 b0 hb0 (by omega) (by omega); simp [this])
  rw [hD] at hres
  rcases hres with h2 | ⟨h1, p, hp, hps, hdead⟩
  · exact Or.inl h2
  · rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩
    refine Or.inr ⟨h1, p0, hp0, ?_, ?_⟩
    · simp only [flipX, hullFlipX] at hps; omega
    · rwa [aliveNext_map_invol flipX_invol flipX_nbhd3] at hdead

theorem corner_BR_strong {S : List Cell} (hnd : S.Nodup) (H : Hull S)
    (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax)
    (hc : (H.xmax, H.ymin) ∉ S) (hnotL : ¬ L_BR S H)
    (hkB : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymin → q.2 = H.ymin → p = q)
    (hkR : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmax → q.1 = H.xmax → p = q) :
    2 ≤ ((deadPairs S).filter (fun pq => inBR H pq.2)).length ∨
    (1 ≤ ((deadPairs S).filter (fun pq => inBR H pq.2)).length ∧
     ∃ p ∈ S, p.1 - p.2 = H.dmax ∧ aliveNext S p = false) := by
  have hD : ((deadPairs (S.map flipY)).filter (fun pq => inTR (hullFlipY H) pq.2)).length =
      ((deadPairs S).filter (fun pq => inBR H pq.2)).length :=
    deadPairs_filter_map_invol flipY_invol flipY_nbhd3 hnd _ _ (fun _ q => inTR_hullFlipY H q)
  have hres := corner_TR_strong (hullFlipY H) hW (by simp [hullFlipY]; omega)
    (by intro hm; apply hc
        have h1 : flipY (H.xmax, H.ymin) = ((hullFlipY H).xmax, (hullFlipY H).ymax) := by simp [flipY, hullFlipY]
        exact (mem_map_invol flipY_invol S _).mp (h1 ▸ hm))
    (by intro ⟨h1, h2, h3⟩; apply hnotL
        have e1 : flipY (H.xmax - 1, H.ymin) = ((hullFlipY H).xmax - 1, (hullFlipY H).ymax) := by simp [flipY, hullFlipY]
        have e2 : flipY (H.xmax - 1, H.ymin + 1) = ((hullFlipY H).xmax - 1, (hullFlipY H).ymax - 1) := by simp [flipY, hullFlipY]; omega
        have e3 : flipY (H.xmax, H.ymin + 1) = ((hullFlipY H).xmax, (hullFlipY H).ymax - 1) := by simp [flipY, hullFlipY]; omega
        exact ⟨(mem_map_invol flipY_invol S _).mp (e1 ▸ h1),
               (mem_map_invol flipY_invol S _).mp (e2 ▸ h2),
               (mem_map_invol flipY_invol S _).mp (e3 ▸ h3)⟩)
    (by intro a ha b hb ha2 hb2
        rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
        rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
        simp only [flipY, hullFlipY] at ha2 hb2
        have := hkB a0 ha0 b0 hb0 (by omega) (by omega); simp [this])
    (by intro a ha b hb ha1 hb1
        rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
        rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
        have := hkR a0 ha0 b0 hb0 ha1 hb1; simp [this])
  rw [hD] at hres
  rcases hres with h2 | ⟨h1, p, hp, hps, hdead⟩
  · exact Or.inl h2
  · rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩
    refine Or.inr ⟨h1, p0, hp0, ?_, ?_⟩
    · simp only [flipY, hullFlipY] at hps; omega
    · rwa [aliveNext_map_invol flipY_invol flipY_nbhd3] at hdead

-- Isolated TL-corner reduction:
-- If k_T = 1, k_L = 1, (xmin, ymax) ∈ S, and (xmin + 1, ymax - 1) ∉ S, then
-- |step S| ≤ |step (S.erase (xmin, ymax))| + 1!
theorem isolated_TL_step_le {S : List Cell} (_hnd : S.Nodup) (H : Hull S)
    (hcTL : (H.xmin, H.ymax) ∈ S)
    (hiso : (H.xmin + 1, H.ymax - 1) ∉ S)
    (hkT : ∀ p ∈ S, ∀ q ∈ S, p.2 = H.ymax → q.2 = H.ymax → p = q)
    (hkL : ∀ p ∈ S, ∀ q ∈ S, p.1 = H.xmin → q.1 = H.xmin → p = q) :
    (step S).length ≤ (step (S.erase (H.xmin, H.ymax))).length + 1 := by
  let pTL : Cell := (H.xmin, H.ymax)
  let S' := S.erase pTL
  let diag : Cell := (H.xmin + 1, H.ymax - 1)
  have hsub : ∀ q ∈ step S, q ∈ diag :: step S' := by
    intro q hq
    by_cases hqd : q = diag
    · simp [hqd]
    · apply List.mem_cons_of_mem
      rw [mem_step_iff] at hq ⊢
      -- Show q ∉ nbhd3 pTL, OR if q ∈ nbhd3 pTL then q = diag (contradiction)!
      have hnotN : pTL ∉ nbhd3 q := by
        intro hpN
        rw [mem_nbhd3_symm, mem_nbhd3_iff] at hpN
        -- Show count3 S q ≤ 2 for every q ∈ nbhd3 pTL  {diag}!
        have h3 := count3_ge_3_of_aliveNext hq
        have hle2 : count3 S q ≤ 2 := by
          -- Every cell in nbhd3 q ∩ S has x ≥ xmin, y ≤ ymax.
          -- Since k_T = 1 and k_L = 1 and (xmin+1, ymax-1) ∉ S:
          -- If q.2 = ymax + 1: only pTL in nbhd3 q ∩ S (since k_T = 1) -> ≤ 1
          -- If q.1 = xmin - 1: only pTL in nbhd3 q ∩ S (since k_L = 1) -> ≤ 1
          -- If q = pTL: only pTL in nbhd3 pTL ∩ S -> ≤ 1
          -- If q = (xmin+1, ymax): only pTL and (xmin+2, ymax-1) -> ≤ 2
          -- If q = (xmin, ymax-1): only pTL and (xmin+1, ymax-2) -> ≤ 2
          rcases q with ⟨qx, qy⟩
          simp only [pTL, diag, Prod.mk.injEq] at hpN hqd ⊢
          have hqx : qx = H.xmin - 1 ∨ qx = H.xmin ∨ qx = H.xmin + 1 := by omega
          have hqy : qy = H.ymax - 1 ∨ qy = H.ymax ∨ qy = H.ymax + 1 := by omega
          rcases hqx with rfl | rfl | rfl <;> rcases hqy with rfl | rfl | rfl
          · -- (xmin-1, ymax-1)
            apply Nat.le_trans (count3_le_of_subset (cand := [pTL]) _) (by simp)
            intro x hxN hxS; rw [mem_nbhd3_iff] at hxN
            have := H.hxmin x hxS; have hxe : x.1 = H.xmin := by omega
            simp [hkL x hxS pTL hcTL hxe rfl]
          · -- (xmin-1, ymax)
            apply Nat.le_trans (count3_le_of_subset (cand := [pTL]) _) (by simp)
            intro x hxN hxS; rw [mem_nbhd3_iff] at hxN
            have := H.hxmin x hxS; have hxe : x.1 = H.xmin := by omega
            simp [hkL x hxS pTL hcTL hxe rfl]
          · -- (xmin-1, ymax+1)
            apply Nat.le_trans (count3_le_of_subset (cand := [pTL]) _) (by simp)
            intro x hxN hxS; rw [mem_nbhd3_iff] at hxN
            have := H.hxmin x hxS; have hxe : x.1 = H.xmin := by omega
            simp [hkL x hxS pTL hcTL hxe rfl]
          · -- (xmin, ymax-1): only pTL and (xmin+1, ymax-2)
            apply Nat.le_trans (count3_le_of_subset (cand := [pTL, (H.xmin + 1, H.ymax - 2)]) _) (by simp)
            intro x hxN hxS; rw [mem_nbhd3_iff] at hxN
            have := H.hxmin x hxS; have := H.hymax x hxS
            by_cases h1 : x.1 = H.xmin
            · simp [hkL x hxS pTL hcTL h1 rfl]
            · by_cases h2 : x.2 = H.ymax
              · simp [hkT x hxS pTL hcTL h2 rfl]
              · have hx1 : x.1 = H.xmin + 1 := by omega
                by_cases h3 : x.2 = H.ymax - 1
                · have h' : x = (H.xmin + 1, H.ymax - 1) := Prod.ext hx1 h3
                  exact absurd (h' ▸ hxS) hiso
                · have hx2 : x.2 = H.ymax - 2 := by omega
                  have h' : x = (H.xmin + 1, H.ymax - 2) := Prod.ext hx1 hx2
                  simp [h']
          · -- (xmin, ymax) = pTL: only pTL!
            apply Nat.le_trans (count3_le_of_subset (cand := [pTL]) _) (by simp)
            intro x hxN hxS; rw [mem_nbhd3_iff] at hxN
            have := H.hxmin x hxS; have := H.hymax x hxS
            by_cases h1 : x.1 = H.xmin
            · simp [hkL x hxS pTL hcTL h1 rfl]
            · by_cases h2 : x.2 = H.ymax
              · simp [hkT x hxS pTL hcTL h2 rfl]
              · have h' : x = (H.xmin + 1, H.ymax - 1) := Prod.ext (by omega) (by omega)
                exact absurd (h' ▸ hxS) hiso
          · -- (xmin, ymax+1): only pTL
            apply Nat.le_trans (count3_le_of_subset (cand := [pTL]) _) (by simp)
            intro x hxN hxS; rw [mem_nbhd3_iff] at hxN
            have := H.hymax x hxS; have hye : x.2 = H.ymax := by omega
            simp [hkT x hxS pTL hcTL hye rfl]
          · -- (xmin+1, ymax-1) = diag!
            exact absurd ⟨rfl, rfl⟩ hqd
          · -- (xmin+1, ymax): only pTL and (xmin+2, ymax-1)
            apply Nat.le_trans (count3_le_of_subset (cand := [pTL, (H.xmin + 2, H.ymax - 1)]) _) (by simp)
            intro x hxN hxS; rw [mem_nbhd3_iff] at hxN
            have := H.hxmin x hxS; have := H.hymax x hxS
            by_cases h1 : x.1 = H.xmin
            · simp [hkL x hxS pTL hcTL h1 rfl]
            · by_cases h2 : x.2 = H.ymax
              · simp [hkT x hxS pTL hcTL h2 rfl]
              · have hx2 : x.2 = H.ymax - 1 := by omega
                by_cases h3 : x.1 = H.xmin + 1
                · have h' : x = (H.xmin + 1, H.ymax - 1) := Prod.ext h3 hx2
                  exact absurd (h' ▸ hxS) hiso
                · have hx1 : x.1 = H.xmin + 2 := by omega
                  have h' : x = (H.xmin + 2, H.ymax - 1) := Prod.ext hx1 hx2
                  simp [h']
          · -- (xmin+1, ymax+1): only pTL
            apply Nat.le_trans (count3_le_of_subset (cand := [pTL]) _) (by simp)
            intro x hxN hxS; rw [mem_nbhd3_iff] at hxN
            have := H.hymax x hxS; have hye : x.2 = H.ymax := by omega
            simp [hkT x hxS pTL hcTL hye rfl]
        omega
      -- Since pTL ∉ nbhd3 q, q ≠ pTL and count3 S' q = count3 S q and (q ∈ S' ↔ q ∈ S)!
      have hqne : q ≠ pTL := fun h => hnotN (h ▸ mem_nbhd3_self pTL)
      have hc3 : count3 S' q = count3 S q := by
        unfold count3
        congr 1
        apply List.filter_congr
        intro x hx
        have hxne : x ≠ pTL := fun h => hnotN (h ▸ hx)
        apply Bool.eq_iff_iff.mpr
        simp only [S', decide_eq_true_eq, List.mem_erase_of_ne hxne]
      rw [aliveNext_iff_count3] at hq ⊢
      rw [hc3]
      simp only [S', List.mem_erase_of_ne hqne]
      exact hq
  have hle := nodup_length_le_of_subset (step_nodup S) hsub
  simp only [List.length_cons] at hle
  exact hle

end PopGrowth
