import PopGrowth.Accounting

namespace PopGrowth

-- Helper: map preserves Nodup when f is injective on elements of l
theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: t, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on f hnd.2 (fun x hx y hy hxy => hinj x (by simp [hx]) y (by simp [hy]) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have heq : b = a := hinj b (by simp [hb]) a (by simp) hfb
    exact hnd.1 (heq ▸ hb)

-- Min and Max over non-empty lists of Cells
def listMin (f : Cell → Int) : (S : List Cell) → S ≠ [] → Int
  | [a], _ => f a
  | a :: b :: t, _ => min (f a) (listMin f (b :: t) (by simp))
  | [], h => absurd rfl h

def listMax (f : Cell → Int) : (S : List Cell) → S ≠ [] → Int
  | [a], _ => f a
  | a :: b :: t, _ => max (f a) (listMax f (b :: t) (by simp))
  | [], h => absurd rfl h

theorem listMin_le (f : Cell → Int) :
    ∀ (S : List Cell) (h : S ≠ []) (p : Cell), p ∈ S → listMin f S h ≤ f p
  | [a], _, p, hp => by
    simp only [List.mem_singleton] at hp; subst hp; simp [listMin]
  | a :: b :: t, _, p, hp => by
    simp only [listMin, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp'
    · exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (listMin_le f (b :: t) (by simp) p (List.mem_cons.mpr hp'))
  | [], h, _, _ => absurd rfl h

theorem exists_listMin (f : Cell → Int) :
    ∀ (S : List Cell) (h : S ≠ []), ∃ p ∈ S, f p = listMin f S h
  | [a], _ => ⟨a, by simp, rfl⟩
  | a :: b :: t, _ => by
    rcases exists_listMin f (b :: t) (by simp) with ⟨p, hp, hfp⟩
    simp only [listMin]
    by_cases hle : f a ≤ listMin f (b :: t) (by simp)
    · refine ⟨a, by simp, ?_⟩; omega
    · refine ⟨p, by simp [hp], ?_⟩; omega
  | [], h => absurd rfl h

theorem le_listMax (f : Cell → Int) :
    ∀ (S : List Cell) (h : S ≠ []) (p : Cell), p ∈ S → f p ≤ listMax f S h
  | [a], _, p, hp => by
    simp only [List.mem_singleton] at hp; subst hp; simp [listMax]
  | a :: b :: t, _, p, hp => by
    simp only [listMax, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp'
    · exact Int.le_max_left _ _
    · exact Int.le_trans (le_listMax f (b :: t) (by simp) p (List.mem_cons.mpr hp')) (Int.le_max_right _ _)
  | [], h, _, _ => absurd rfl h

theorem exists_listMax (f : Cell → Int) :
    ∀ (S : List Cell) (h : S ≠ []), ∃ p ∈ S, f p = listMax f S h
  | [a], _ => ⟨a, by simp, rfl⟩
  | a :: b :: t, _ => by
    rcases exists_listMax f (b :: t) (by simp) with ⟨p, hp, hfp⟩
    simp only [listMax]
    by_cases hle : listMax f (b :: t) (by simp) ≤ f a
    · refine ⟨a, by simp, ?_⟩; omega
    · refine ⟨p, by simp [hp], ?_⟩; omega
  | [], h => absurd rfl h

-- Bounding box + octagonal hull structure for a non-empty S
structure Hull (S : List Cell) where
  xmin : Int
  xmax : Int
  ymin : Int
  ymax : Int
  smin : Int
  smax : Int
  dmin : Int
  dmax : Int
  hxmin : ∀ p ∈ S, xmin ≤ p.1
  hxmax : ∀ p ∈ S, p.1 ≤ xmax
  hymin : ∀ p ∈ S, ymin ≤ p.2
  hymax : ∀ p ∈ S, p.2 ≤ ymax
  hsmin : ∀ p ∈ S, smin ≤ p.1 + p.2
  hsmax : ∀ p ∈ S, p.1 + p.2 ≤ smax
  hdmin : ∀ p ∈ S, dmin ≤ p.1 - p.2
  hdmax : ∀ p ∈ S, p.1 - p.2 ≤ dmax
  ex_xmin : ∃ p ∈ S, p.1 = xmin
  ex_xmax : ∃ p ∈ S, p.1 = xmax
  ex_ymin : ∃ p ∈ S, p.2 = ymin
  ex_ymax : ∃ p ∈ S, p.2 = ymax
  ex_smin : ∃ p ∈ S, p.1 + p.2 = smin
  ex_smax : ∃ p ∈ S, p.1 + p.2 = smax
  ex_dmin : ∃ p ∈ S, p.1 - p.2 = dmin
  ex_dmax : ∃ p ∈ S, p.1 - p.2 = dmax

def mkHull (S : List Cell) (h : S ≠ []) : Hull S where
  xmin := listMin (·.1) S h
  xmax := listMax (·.1) S h
  ymin := listMin (·.2) S h
  ymax := listMax (·.2) S h
  smin := listMin (fun p => p.1 + p.2) S h
  smax := listMax (fun p => p.1 + p.2) S h
  dmin := listMin (fun p => p.1 - p.2) S h
  dmax := listMax (fun p => p.1 - p.2) S h
  hxmin := listMin_le (·.1) S h
  hxmax := le_listMax (·.1) S h
  hymin := listMin_le (·.2) S h
  hymax := le_listMax (·.2) S h
  hsmin := listMin_le (fun p => p.1 + p.2) S h
  hsmax := le_listMax (fun p => p.1 + p.2) S h
  hdmin := listMin_le (fun p => p.1 - p.2) S h
  hdmax := le_listMax (fun p => p.1 - p.2) S h
  ex_xmin := exists_listMin (·.1) S h
  ex_xmax := exists_listMax (·.1) S h
  ex_ymin := exists_listMin (·.2) S h
  ex_ymax := exists_listMax (·.2) S h
  ex_smin := exists_listMin (fun p => p.1 + p.2) S h
  ex_smax := exists_listMax (fun p => p.1 + p.2) S h
  ex_dmin := exists_listMin (fun p => p.1 - p.2) S h
  ex_dmax := exists_listMax (fun p => p.1 - p.2) S h

-- Helper: if a subset of nbhd3 q contains all p ∈ nbhd3 q ∩ S, then count3 S q ≤ its length
theorem count3_le_of_subset {S : List Cell} {q : Cell} {cand : List Cell}
    (h : ∀ p ∈ nbhd3 q, p ∈ S → p ∈ cand) :
    count3 S q ≤ cand.length := by
  unfold count3
  apply nodup_length_le_of_subset (nodup_filter _ (nbhd3_nodup q))
  intro p hp
  simp only [List.mem_filter, decide_eq_true_eq] at hp
  exact h p hp.1 hp.2

theorem count3_ge_of_subset {S : List Cell} {q : Cell} {sub : List Cell}
    (hnd : sub.Nodup) (h1 : ∀ p ∈ sub, p ∈ nbhd3 q) (h2 : ∀ p ∈ sub, p ∈ S) :
    sub.length ≤ count3 S q := by
  unfold count3
  apply nodup_length_le_of_subset hnd
  intro p hp
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨h1 p hp, h2 p hp⟩

theorem aliveNext_false_of_count3_le_two {S : List Cell} {q : Cell} (h : count3 S q ≤ 2) :
    aliveNext S q = false := by
  cases hal : aliveNext S q
  · rfl
  · have := count3_ge_3_of_aliveNext hal; omega

theorem aliveNext_false_of_count3_ge_five {S : List Cell} {q : Cell} (h : 5 ≤ count3 S q) :
    aliveNext S q = false := by
  cases hal : aliveNext S q
  · rfl
  · have := count3_le_4_of_aliveNext hal; omega

-- 1D Case: if all cells of S share the same y-coordinate, then |step S| ≤ 3|S| - 6 for |S| ≥ 2
theorem pop_growth_1d_horiz {S : List Cell} (hnd : S.Nodup) (hlen : 2 ≤ S.length)
    (y0 : Int) (hy : ∀ p ∈ S, p.2 = y0) :
    (step S).length ≤ 3 * S.length - 6 := by
  have hne : S ≠ [] := by intro h; subst h; simp at hlen
  let H := mkHull S hne
  have hq_triple : ∀ q ∈ step S,
      (q.2 = y0 - 1 ∨ q.2 = y0 ∨ q.2 = y0 + 1) ∧
      (q.1 - 1, y0) ∈ S ∧ (q.1, y0) ∈ S ∧ (q.1 + 1, y0) ∈ S := by
    intro q hq
    rw [mem_step_iff] at hq
    have h3 := count3_ge_3_of_aliveNext hq
    have hyq : q.2 = y0 - 1 ∨ q.2 = y0 ∨ q.2 = y0 + 1 := by
      have hpos : 0 < count3 S q := by omega
      rw [count3_pos_iff] at hpos
      rcases hpos with ⟨p, hpS, hpN⟩
      have hpy := hy p hpS
      rw [mem_nbhd3_iff] at hpN
      omega
    have hsub : ∀ p ∈ nbhd3 q, p ∈ S →
        p ∈ [(q.1 - 1, y0), (q.1, y0), (q.1 + 1, y0)] := by
      intro p hpN hpS
      have hpy := hy p hpS
      rw [mem_nbhd3_iff] at hpN
      rcases p with ⟨px, py⟩
      simp only at hpy hpN ⊢
      subst hpy
      have : px = q.1 - 1 ∨ px = q.1 ∨ px = q.1 + 1 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    have hmem : ∀ a ∈ [(q.1 - 1, y0), (q.1, y0), (q.1 + 1, y0)], a ∈ S := by
      intro a ha
      apply Classical.byContradiction; intro hna
      have hsub' : ∀ p ∈ nbhd3 q, p ∈ S →
          p ∈ ([(q.1 - 1, y0), (q.1, y0), (q.1 + 1, y0)] : List Cell).erase a := by
        intro p hpN hpS
        have hne_a : p ≠ a := fun h => hna (h ▸ hpS)
        exact (List.mem_erase_of_ne hne_a).mpr (hsub p hpN hpS)
      have hle := count3_le_of_subset hsub'
      rw [List.length_erase_of_mem ha] at hle
      simp at hle
      omega
    exact ⟨hyq, hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  let mid := S.filter (fun p => decide (H.xmin < p.1 ∧ p.1 < H.xmax))
  have hxmin_lt_xmax : H.xmin < H.xmax := by
    rcases H.ex_xmin with ⟨p1, hp1, hx1⟩
    rcases H.ex_xmax with ⟨p2, hp2, hx2⟩
    have hle : H.xmin ≤ H.xmax := by have := H.hxmax p1 hp1; omega
    apply Classical.byContradiction; intro hge
    have heq : H.xmin = H.xmax := by omega
    have hsub1 : ∀ p ∈ S, p ∈ [(H.xmin, y0)] := by
      intro p hp
      have h1 := H.hxmin p hp
      have h2 := H.hxmax p hp
      have h3 := hy p hp
      rcases p with ⟨px, py⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2 h3 ⊢
      omega
    have := nodup_length_le_of_subset hnd hsub1
    simp at this
    omega
  have hmid_le : mid.length + 2 ≤ S.length := by
    rcases H.ex_xmin with ⟨p1, hp1, hx1⟩
    rcases H.ex_xmax with ⟨p2, hp2, hx2⟩
    have hne12 : p1 ≠ p2 := by intro heq; subst heq; omega
    have h1not : p1 ∉ mid := by simp [mid, hx1]
    have h2not : p2 ∉ mid := by simp [mid, hx2]
    have hnd' : (p1 :: p2 :: mid).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ⟨h2not, nodup_filter _ hnd⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨hne12, h1not⟩
    have hsub : ∀ p ∈ p1 :: p2 :: mid, p ∈ S := by
      intro p hp
      simp only [List.mem_cons, List.mem_filter, mid] at hp
      rcases hp with rfl | rfl | ⟨hpS, _⟩
      · exact hp1
      · exact hp2
      · exact hpS
    have := nodup_length_le_of_subset hnd' hsub
    simp only [List.length_cons] at this
    omega
  let cand := mid.flatMap (fun p => [(p.1, y0 - 1), (p.1, y0), (p.1, y0 + 1)])
  have hcand_len : cand.length = 3 * mid.length := by
    unfold cand
    induction mid with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, ih]; omega
  have hstep_sub : ∀ q ∈ step S, q ∈ cand := by
    intro q hq
    rcases hq_triple q hq with ⟨hyq, hL, hM, hR⟩
    have hmin_lt : H.xmin < q.1 := by have := H.hxmin _ hL; simp at this; omega
    have hmax_gt : q.1 < H.xmax := by have := H.hxmax _ hR; simp at this; omega
    have hM_mid : (q.1, y0) ∈ mid := by
      simp only [mid, List.mem_filter, decide_eq_true_eq]
      exact ⟨hM, hmin_lt, hmax_gt⟩
    simp only [cand, List.mem_flatMap]
    refine ⟨(q.1, y0), hM_mid, ?_⟩
    rcases q with ⟨qx, qy⟩
    simp only at hyq ⊢
    rcases hyq with rfl | rfl | rfl <;> simp
  have hstep_le := nodup_length_le_of_subset (step_nodup S) hstep_sub
  omega

theorem pop_growth_1d_vert {S : List Cell} (hnd : S.Nodup) (hlen : 2 ≤ S.length)
    (x0 : Int) (hx : ∀ p ∈ S, p.1 = x0) :
    (step S).length ≤ 3 * S.length - 6 := by
  rw [← step_length_swapXY]
  have hnd' := map_invol_nodup swapXY_invol hnd
  have hlen' : 2 ≤ (S.map swapXY).length := by simp [hlen]
  have hy' : ∀ p ∈ S.map swapXY, p.2 = x0 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hx q hq
  have h := pop_growth_1d_horiz hnd' hlen' x0 hy'
  simpa using h

-- Top strip defect: D_T ≥ 3, and if |S_T| ≥ 2 then D_T ≥ 6
theorem top_strip_dead_ge {S : List Cell} (hnd : S.Nodup) (H : Hull S) :
    let S_T := S.filter (fun p => decide (p.2 = H.ymax))
    let D_T := ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymax + 1))).length
    3 ≤ D_T ∧ (2 ≤ S_T.length → 6 ≤ D_T) := by
  intro S_T D_T
  let topPairs : List (Cell × Cell) := S_T.flatMap (fun p => [(p, (p.1 - 1, H.ymax + 1)), (p, (p.1, H.ymax + 1)), (p, (p.1 + 1, H.ymax + 1))])
  have htop_len : topPairs.length = 3 * S_T.length := by
    unfold topPairs
    induction S_T with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, ih]; omega
  have htop_nd : topPairs.Nodup := by
    have hnd_ST : S_T.Nodup := nodup_filter _ hnd
    have hmap : topPairs = S_T.flatMap (fun p =>
        ([(p.1 - 1, H.ymax + 1), (p.1, H.ymax + 1), (p.1 + 1, H.ymax + 1)] : List Cell).map (fun q => (p, q))) := by
      simp [topPairs]
    rw [hmap]
    apply nodup_flatMap_prod_fst hnd_ST
    intro p _
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.nodup_nil, and_true, not_or]
    refine ⟨⟨by omega, by omega⟩, by omega, by simp⟩
  have htop_mem : ∀ pq, pq ∈ topPairs ↔ pq.1 ∈ S ∧ pq.2 ∈ nbhd3 pq.1 ∧ pq.2.2 = H.ymax + 1 := by
    intro ⟨p, q⟩
    simp only [topPairs, S_T, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨p', ⟨hp'S, hp'y⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · refine ⟨hp'S, ?_, rfl⟩; rw [mem_nbhd3_iff]; omega
      · refine ⟨hp'S, ?_, rfl⟩; rw [mem_nbhd3_iff]; omega
      · refine ⟨hp'S, ?_, rfl⟩; rw [mem_nbhd3_iff]; omega
    · rintro ⟨hpS, hqN, hqy⟩
      rw [mem_nbhd3_iff] at hqN
      have hpy_le := H.hymax p hpS
      have hpy : p.2 = H.ymax := by omega
      refine ⟨p, ⟨hpS, hpy⟩, ?_⟩
      rcases q with ⟨qx, qy⟩
      simp only at hqy hqN ⊢
      have hqx : qx = p.1 - 1 ∨ qx = p.1 ∨ qx = p.1 + 1 := by omega
      rcases hqx with rfl | rfl | rfl <;> simp [hqy]
  have hsplit := filter_add_filter_not_length (fun pq : Cell × Cell => aliveNext S pq.2) topPairs
  have hdead_eq : (topPairs.filter (fun pq => !aliveNext S pq.2)).length = D_T := by
    apply nodup_length_eq_of_iff (nodup_filter _ htop_nd) (nodup_filter _ (deadPairs_nodup hnd))
    intro pq
    simp only [List.mem_filter, htop_mem, mem_deadPairs_iff, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨h1, h2, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2, h4⟩, h3⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
  let topAlive := (step S).filter (fun q => decide (q.2 = H.ymax + 1))
  have hq_ST : ∀ q ∈ topAlive,
      (q.1 - 1, H.ymax) ∈ S_T ∧ (q.1, H.ymax) ∈ S_T ∧ (q.1 + 1, H.ymax) ∈ S_T := by
    intro q hq
    simp only [topAlive, List.mem_filter, mem_step_iff, decide_eq_true_eq] at hq
    have h3 := count3_ge_3_of_aliveNext hq.1
    have hsub : ∀ p ∈ nbhd3 q, p ∈ S →
        p ∈ [(q.1 - 1, H.ymax), (q.1, H.ymax), (q.1 + 1, H.ymax)] := by
      intro p hpN hpS
      have hpy_le := H.hymax p hpS
      rw [mem_nbhd3_iff] at hpN
      rcases p with ⟨px, py⟩
      simp only at hpy_le hpN ⊢
      have hpy : py = H.ymax := by omega
      have hpx : px = q.1 - 1 ∨ px = q.1 ∨ px = q.1 + 1 := by omega
      rcases hpx with rfl | rfl | rfl <;> simp [hpy]
    have hmem : ∀ a ∈ [(q.1 - 1, H.ymax), (q.1, H.ymax), (q.1 + 1, H.ymax)], a ∈ S_T := by
      intro a ha
      have haS : a ∈ S := by
        apply Classical.byContradiction; intro hna
        have hsub' : ∀ p ∈ nbhd3 q, p ∈ S →
            p ∈ ([(q.1 - 1, H.ymax), (q.1, H.ymax), (q.1 + 1, H.ymax)] : List Cell).erase a := by
          intro p hpN hpS
          exact (List.mem_erase_of_ne (by intro h; subst h; exact hna hpS)).mpr (hsub p hpN hpS)
        have hle := count3_le_of_subset hsub'
        rw [List.length_erase_of_mem ha] at hle
        simp at hle
        omega
      simp only [S_T, List.mem_filter, decide_eq_true_eq]
      refine ⟨haS, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rfl
    exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  let liveCand := topAlive.flatMap (fun q => [((q.1 - 1, H.ymax), q), ((q.1, H.ymax), q), ((q.1 + 1, H.ymax), q)])
  have hliveCand_len : liveCand.length = 3 * topAlive.length := by
    unfold liveCand
    induction topAlive with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, ih]; omega
  have hlive_le : (topPairs.filter (fun pq => aliveNext S pq.2)).length ≤ 3 * topAlive.length := by
    rw [← hliveCand_len]
    apply nodup_length_le_of_subset (nodup_filter _ htop_nd)
    intro ⟨p, q⟩ hpq
    simp only [List.mem_filter, htop_mem] at hpq
    rcases hpq with ⟨⟨hpS, hqN, hqy⟩, hal⟩
    have hq_ta : q ∈ topAlive := by
      simp only [topAlive, List.mem_filter, mem_step_iff, decide_eq_true_eq]
      exact ⟨hal, hqy⟩
    simp only [liveCand, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    refine ⟨q, hq_ta, ?_⟩
    rw [mem_nbhd3_iff] at hqN
    have hpy_le := H.hymax p hpS
    rcases p with ⟨px, py⟩
    simp only at hpy_le hqN hqy ⊢
    have hpy : py = H.ymax := by omega
    have hpx : px = q.1 - 1 ∨ px = q.1 ∨ px = q.1 + 1 := by omega
    rcases hpx with rfl | rfl | rfl <;> simp [hpy]
  have hST_ne : S_T ≠ [] := by
    rcases H.ex_ymax with ⟨p, hp, hpy⟩
    intro heq
    have : p ∈ S_T := by simp [S_T, hp, hpy]
    rw [heq] at this; simp at this
  have hST_pos : 1 ≤ S_T.length := by
    cases h : S_T with
    | nil => exact absurd h hST_ne
    | cons _ _ => simp
  let tmin := listMin (·.1) S_T hST_ne
  let tmax := listMax (·.1) S_T hST_ne
  let midT := S_T.filter (fun p => decide (tmin < p.1 ∧ p.1 < tmax))
  have hta_le_mid : topAlive.length ≤ midT.length := by
    have hmap_len : (topAlive.map (fun q => (q.1, H.ymax))).length = topAlive.length := List.length_map ..
    rw [← hmap_len]
    apply nodup_length_le_of_subset
    · apply nodup_map_on _ (nodup_filter _ (step_nodup S))
      intro a ha b hb heq
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      have h1 := (Prod.mk.inj heq).1
      rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩
      simp only at ha hb h1
      ext <;> omega
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases hq_ST q hq with ⟨hL, hM, hR⟩
      have h1 : tmin ≤ q.1 - 1 := listMin_le (·.1) S_T hST_ne _ hL
      have h2 : q.1 + 1 ≤ tmax := le_listMax (·.1) S_T hST_ne _ hR
      simp only [midT, List.mem_filter, decide_eq_true_eq]
      exact ⟨hM, by omega, by omega⟩
  have hmid_le_1 : midT.length + 1 ≤ S_T.length := by
    rcases exists_listMin (·.1) S_T hST_ne with ⟨p1, hp1, hx1⟩
    have h1not : p1 ∉ midT := by simp [midT, hx1, tmin]
    have hnd' : (p1 :: midT).Nodup := List.nodup_cons.mpr ⟨h1not, nodup_filter _ (nodup_filter _ hnd)⟩
    have hsub : ∀ p ∈ p1 :: midT, p ∈ S_T := by
      intro p hp
      simp only [List.mem_cons, midT, List.mem_filter] at hp
      rcases hp with rfl | ⟨hpS, _⟩
      · exact hp1
      · exact hpS
    have := nodup_length_le_of_subset hnd' hsub
    simp only [List.length_cons] at this
    omega
  rw [htop_len, hdead_eq] at hsplit
  constructor
  · omega
  · intro hST2
    have hlt : tmin < tmax := by
      rcases exists_listMin (·.1) S_T hST_ne with ⟨p1, hp1, hx1⟩
      rcases exists_listMax (·.1) S_T hST_ne with ⟨p2, hp2, hx2⟩
      have hle : tmin ≤ tmax := by have := le_listMax (·.1) S_T hST_ne p1 hp1; omega
      apply Classical.byContradiction; intro hge
      have heq : tmin = tmax := by omega
      have hsub1 : ∀ p ∈ S_T, p ∈ [(tmin, H.ymax)] := by
        intro p hp
        have h1 := listMin_le (·.1) S_T hST_ne p hp
        have h2 := le_listMax (·.1) S_T hST_ne p hp
        simp only [S_T, List.mem_filter, decide_eq_true_eq] at hp
        rcases p with ⟨px, py⟩
        simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2 hp ⊢
        omega
      have hlen1 := nodup_length_le_of_subset (nodup_filter _ hnd) hsub1
      simp only [List.length_singleton] at hlen1
      change S_T.length ≤ 1 at hlen1
      omega
    have hmid_le_2 : midT.length + 2 ≤ S_T.length := by
      rcases exists_listMin (·.1) S_T hST_ne with ⟨p1, hp1, hx1⟩
      rcases exists_listMax (·.1) S_T hST_ne with ⟨p2, hp2, hx2⟩
      have hne12 : p1 ≠ p2 := by intro heq; subst heq; omega
      have h1not : p1 ∉ midT := by simp [midT, hx1, tmin]
      have h2not : p2 ∉ midT := by simp [midT, hx2, tmax]
      have hnd' : (p1 :: p2 :: midT).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        exact ⟨by simp [hne12, h1not], ⟨h2not, nodup_filter _ (nodup_filter _ hnd)⟩⟩
      have hsub : ∀ p ∈ p1 :: p2 :: midT, p ∈ S_T := by
        intro p hp
        simp only [List.mem_cons, midT, List.mem_filter] at hp
        rcases hp with rfl | rfl | ⟨hpS, _⟩
        · exact hp1
        · exact hp2
        · exact hpS
      have := nodup_length_le_of_subset hnd' hsub
      simp only [List.length_cons] at this
      omega
    omega

-- Symmetry transfer of deadPairs filter length under involutions
theorem deadPairs_filter_map_invol {f : Cell → Cell} (hf : ∀ p, f (f p) = p)
    (hnb : ∀ p q, q ∈ nbhd3 p ↔ f q ∈ nbhd3 (f p))
    {S : List Cell} (hnd : S.Nodup) (P Q : Cell × Cell → Bool)
    (hPQ : ∀ p q, P (f p, f q) = Q (p, q)) :
    ((deadPairs (S.map f)).filter P).length = ((deadPairs S).filter Q).length := by
  let g : Cell × Cell → Cell × Cell := fun pq => (f pq.1, f pq.2)
  have hg : ∀ pq, g (g pq) = pq := fun ⟨a, b⟩ => by simp [g, hf]
  have hmap_len : (((deadPairs S).filter Q).map g).length = ((deadPairs S).filter Q).length :=
    List.length_map ..
  rw [← hmap_len]
  apply nodup_length_eq_of_iff
  · exact nodup_filter _ (deadPairs_nodup (map_invol_nodup hf hnd))
  · apply nodup_map_on g (nodup_filter _ (deadPairs_nodup hnd))
    intro a _ b _ hab
    have := congrArg g hab; rw [hg, hg] at this; exact this
  · intro ⟨p, q⟩
    simp only [List.mem_filter, mem_deadPairs_iff]
    constructor
    · rintro ⟨⟨hp, hqN, hal⟩, hP⟩
      apply List.mem_map.mpr
      refine ⟨(f p, f q), ?_, by simp [g, hf]⟩
      simp only [List.mem_filter, mem_deadPairs_iff]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← mem_map_invol hf, hf]; exact hp
      · rw [hnb, hf, hf]; exact hqN
      · rw [← aliveNext_map_invol hf hnb, hf]; exact hal
      · rw [← hPQ, hf, hf]; exact hP
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨a, b⟩, hab, heq⟩
      have hp : p = f a := (Prod.mk.inj heq).1.symm
      have hq : q = f b := (Prod.mk.inj heq).2.symm
      subst hp; subst hq
      simp only [List.mem_filter, mem_deadPairs_iff] at hab
      rcases hab with ⟨⟨ha, hbN, hal⟩, hQ⟩
      refine ⟨⟨(mem_map_invol hf S a).mpr ha, (hnb a b).mp hbN, ?_⟩, ?_⟩
      · rw [aliveNext_map_invol hf hnb]; exact hal
      · rw [hPQ]; exact hQ

-- Hull transforms under flipY and swapXY
def hullFlipY {S : List Cell} (H : Hull S) : Hull (S.map flipY) where
  xmin := H.xmin; xmax := H.xmax
  ymin := -H.ymax; ymax := -H.ymin
  smin := H.dmin; smax := H.dmax
  dmin := H.smin; dmax := H.smax
  hxmin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact H.hxmin q hq
  hxmax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact H.hxmax q hq
  hymin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hymax q hq; simp [flipY]; omega
  hymax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hymin q hq; simp [flipY]; omega
  hsmin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hdmin q hq; simp [flipY]; omega
  hsmax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hdmax q hq; simp [flipY]; omega
  hdmin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hsmin q hq; simp [flipY]; omega
  hdmax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hsmax q hq; simp [flipY]; omega
  ex_xmin := by rcases H.ex_xmin with ⟨q, hq, h⟩; exact ⟨flipY q, List.mem_map.mpr ⟨q, hq, rfl⟩, h⟩
  ex_xmax := by rcases H.ex_xmax with ⟨q, hq, h⟩; exact ⟨flipY q, List.mem_map.mpr ⟨q, hq, rfl⟩, h⟩
  ex_ymin := by rcases H.ex_ymax with ⟨q, hq, h⟩; exact ⟨flipY q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipY, h]⟩
  ex_ymax := by rcases H.ex_ymin with ⟨q, hq, h⟩; exact ⟨flipY q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipY, h]⟩
  ex_smin := by rcases H.ex_dmin with ⟨q, hq, h⟩; exact ⟨flipY q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipY]; omega⟩
  ex_smax := by rcases H.ex_dmax with ⟨q, hq, h⟩; exact ⟨flipY q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipY]; omega⟩
  ex_dmin := by rcases H.ex_smin with ⟨q, hq, h⟩; exact ⟨flipY q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipY]; omega⟩
  ex_dmax := by rcases H.ex_smax with ⟨q, hq, h⟩; exact ⟨flipY q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [flipY]; omega⟩

def hullSwapXY {S : List Cell} (H : Hull S) : Hull (S.map swapXY) where
  xmin := H.ymin; xmax := H.ymax
  ymin := H.xmin; ymax := H.xmax
  smin := H.smin; smax := H.smax
  dmin := -H.dmax; dmax := -H.dmin
  hxmin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact H.hymin q hq
  hxmax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact H.hymax q hq
  hymin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact H.hxmin q hq
  hymax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact H.hxmax q hq
  hsmin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hsmin q hq; simp [swapXY]; omega
  hsmax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hsmax q hq; simp [swapXY]; omega
  hdmin := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hdmax q hq; simp [swapXY]; omega
  hdmax := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have := H.hdmin q hq; simp [swapXY]; omega
  ex_xmin := by rcases H.ex_ymin with ⟨q, hq, h⟩; exact ⟨swapXY q, List.mem_map.mpr ⟨q, hq, rfl⟩, h⟩
  ex_xmax := by rcases H.ex_ymax with ⟨q, hq, h⟩; exact ⟨swapXY q, List.mem_map.mpr ⟨q, hq, rfl⟩, h⟩
  ex_ymin := by rcases H.ex_xmin with ⟨q, hq, h⟩; exact ⟨swapXY q, List.mem_map.mpr ⟨q, hq, rfl⟩, h⟩
  ex_ymax := by rcases H.ex_xmax with ⟨q, hq, h⟩; exact ⟨swapXY q, List.mem_map.mpr ⟨q, hq, rfl⟩, h⟩
  ex_smin := by rcases H.ex_smin with ⟨q, hq, h⟩; exact ⟨swapXY q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [swapXY]; omega⟩
  ex_smax := by rcases H.ex_smax with ⟨q, hq, h⟩; exact ⟨swapXY q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [swapXY]; omega⟩
  ex_dmin := by rcases H.ex_dmax with ⟨q, hq, h⟩; exact ⟨swapXY q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [swapXY]; omega⟩
  ex_dmax := by rcases H.ex_dmin with ⟨q, hq, h⟩; exact ⟨swapXY q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [swapXY]; omega⟩

-- Bottom, Right, Left strip defect bounds via symmetry!
theorem bot_strip_dead_ge {S : List Cell} (hnd : S.Nodup) (H : Hull S) :
    let S_B := S.filter (fun p => decide (p.2 = H.ymin))
    let D_B := ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymin - 1))).length
    3 ≤ D_B ∧ (2 ≤ S_B.length → 6 ≤ D_B) := by
  have h := top_strip_dead_ge (map_invol_nodup flipY_invol hnd) (hullFlipY H)
  have hD : ((deadPairs (S.map flipY)).filter (fun pq => decide (pq.2.2 = (hullFlipY H).ymax + 1))).length =
      ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymin - 1))).length :=
    deadPairs_filter_map_invol flipY_invol flipY_nbhd3 hnd _ _ (fun _ ⟨qx, qy⟩ => by
      apply Bool.eq_iff_iff.mpr
      change decide (-qy = -H.ymin + 1) = true ↔ decide (qy = H.ymin - 1) = true
      simp only [decide_eq_true_eq]; constructor <;> intro h' <;> omega)
  have hS : ((S.map flipY).filter (fun p => decide (p.2 = (hullFlipY H).ymax))).length =
      (S.filter (fun p => decide (p.2 = H.ymin))).length := by
    rw [List.filter_map, List.length_map]
    have hfn : ((fun p : Cell => decide (p.2 = (hullFlipY H).ymax)) ∘ flipY) =
        (fun p : Cell => decide (p.2 = H.ymin)) := by
      funext ⟨px, py⟩
      apply Bool.eq_iff_iff.mpr
      change decide (-py = -H.ymin) = true ↔ decide (py = H.ymin) = true
      simp only [decide_eq_true_eq]; constructor <;> intro h' <;> omega
    rw [hfn]
  simpa only [hD, hS] using h

theorem right_strip_dead_ge {S : List Cell} (hnd : S.Nodup) (H : Hull S) :
    let S_R := S.filter (fun p => decide (p.1 = H.xmax))
    let D_R := ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmax + 1))).length
    3 ≤ D_R ∧ (2 ≤ S_R.length → 6 ≤ D_R) := by
  have h := top_strip_dead_ge (map_invol_nodup swapXY_invol hnd) (hullSwapXY H)
  have hD : ((deadPairs (S.map swapXY)).filter (fun pq => decide (pq.2.2 = (hullSwapXY H).ymax + 1))).length =
      ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmax + 1))).length :=
    deadPairs_filter_map_invol swapXY_invol swapXY_nbhd3 hnd _ _ (fun _ _ => rfl)
  have hS : ((S.map swapXY).filter (fun p => decide (p.2 = (hullSwapXY H).ymax))).length =
      (S.filter (fun p => decide (p.1 = H.xmax))).length := by
    rw [List.filter_map, List.length_map]; rfl
  simpa only [hD, hS] using h

theorem left_strip_dead_ge {S : List Cell} (hnd : S.Nodup) (H : Hull S) :
    let S_L := S.filter (fun p => decide (p.1 = H.xmin))
    let D_L := ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmin - 1))).length
    3 ≤ D_L ∧ (2 ≤ S_L.length → 6 ≤ D_L) := by
  have h := bot_strip_dead_ge (map_invol_nodup swapXY_invol hnd) (hullSwapXY H)
  have hD : ((deadPairs (S.map swapXY)).filter (fun pq => decide (pq.2.2 = (hullSwapXY H).ymin - 1))).length =
      ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmin - 1))).length :=
    deadPairs_filter_map_invol swapXY_invol swapXY_nbhd3 hnd _ _ (fun _ _ => rfl)
  have hS : ((S.map swapXY).filter (fun p => decide (p.2 = (hullSwapXY H).ymin))).length =
      (S.filter (fun p => decide (p.1 = H.xmin))).length := by
    rw [List.filter_map, List.length_map]; rfl
  simpa only [hD, hS] using h

-- Region predicates for a Hull H
def inBox {S : List Cell} (H : Hull S) (q : Cell) : Bool :=
  decide (H.xmin ≤ q.1 ∧ q.1 ≤ H.xmax ∧ H.ymin ≤ q.2 ∧ q.2 ≤ H.ymax)

def inTR {S : List Cell} (H : Hull S) (q : Cell) : Bool :=
  inBox H q && decide (H.smax < q.1 + q.2)

def inTL {S : List Cell} (H : Hull S) (q : Cell) : Bool :=
  inBox H q && decide (q.1 - q.2 < H.dmin)

def inBR {S : List Cell} (H : Hull S) (q : Cell) : Bool :=
  inBox H q && decide (H.dmax < q.1 - q.2)

def inBL {S : List Cell} (H : Hull S) (q : Cell) : Bool :=
  inBox H q && decide (q.1 + q.2 < H.smin)

def inOct {S : List Cell} (H : Hull S) (q : Cell) : Bool :=
  inBox H q && decide (H.smin ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ H.smax ∧ H.dmin ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ H.dmax)

-- Exact outside-box identity: D_out + C = D_T + D_B + D_L + D_R (when xmin < xmax and ymin < ymax)
theorem D_out_add_corners {S : List Cell} (hnd : S.Nodup) (H : Hull S)
    (hW : H.xmin < H.xmax) (hH : H.ymin < H.ymax) :
    let D_out := ((deadPairs S).filter (fun pq => !inBox H pq.2)).length
    let D_T := ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymax + 1))).length
    let D_B := ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymin - 1))).length
    let D_L := ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmin - 1))).length
    let D_R := ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmax + 1))).length
    let cTL := if (H.xmin, H.ymax) ∈ S then 1 else 0
    let cTR := if (H.xmax, H.ymax) ∈ S then 1 else 0
    let cBL := if (H.xmin, H.ymin) ∈ S then 1 else 0
    let cBR := if (H.xmax, H.ymin) ∈ S then 1 else 0
    D_out + (cTL + cTR + cBL + cBR) = D_T + D_B + D_L + D_R := by
  intro D_out D_T D_B D_L D_R cTL cTR cBL cBR
  -- Prove pointwise identity on every pq ∈ deadPairs S:
  -- I(!inBox) + I(TL_outer) + I(TR_outer) + I(BL_outer) + I(BR_outer) = I(T) + I(B) + I(L) + I(R)
  let pTL : Cell × Cell := ((H.xmin, H.ymax), (H.xmin - 1, H.ymax + 1))
  let pTR : Cell × Cell := ((H.xmax, H.ymax), (H.xmax + 1, H.ymax + 1))
  let pBL : Cell × Cell := ((H.xmin, H.ymin), (H.xmin - 1, H.ymin - 1))
  let pBR : Cell × Cell := ((H.xmax, H.ymin), (H.xmax + 1, H.ymin - 1))
  have hsum_gen : ∀ L : List (Cell × Cell),
      (∀ pq ∈ L, pq.1 ∈ S ∧ pq.2 ∈ nbhd3 pq.1) →
      (L.filter (fun pq => !inBox H pq.2)).length +
      (L.filter (fun pq => decide (pq = pTL))).length +
      (L.filter (fun pq => decide (pq = pTR))).length +
      (L.filter (fun pq => decide (pq = pBL))).length +
      (L.filter (fun pq => decide (pq = pBR))).length =
      (L.filter (fun pq => decide (pq.2.2 = H.ymax + 1))).length +
      (L.filter (fun pq => decide (pq.2.2 = H.ymin - 1))).length +
      (L.filter (fun pq => decide (pq.2.1 = H.xmin - 1))).length +
      (L.filter (fun pq => decide (pq.2.1 = H.xmax + 1))).length := by
    intro L hL
    induction L with
    | nil => simp
    | cons pq t ih =>
      have ⟨hpS, hqN⟩ := hL pq (by simp)
      have iht := ih (fun x hx => hL x (by simp [hx]))
      have hx1 := H.hxmin pq.1 hpS
      have hx2 := H.hxmax pq.1 hpS
      have hy1 := H.hymin pq.1 hpS
      have hy2 := H.hymax pq.1 hpS
      rw [mem_nbhd3_iff] at hqN
      rcases pq with ⟨⟨px, py⟩, ⟨qx, qy⟩⟩
      simp only [List.filter_cons]
      have hf : ∀ (b : Bool) (l : List (Cell × Cell)),
          (if b = true then ((px, py), (qx, qy)) :: l else l).length =
          l.length + if b = true then 1 else 0 := by
        intro b l; cases b <;> simp
      repeat rw [hf]
      have hpt :
          (if (!inBox H (qx, qy)) = true then 1 else 0) +
          (if decide (((px, py), (qx, qy)) = pTL) = true then 1 else 0) +
          (if decide (((px, py), (qx, qy)) = pTR) = true then 1 else 0) +
          (if decide (((px, py), (qx, qy)) = pBL) = true then 1 else 0) +
          (if decide (((px, py), (qx, qy)) = pBR) = true then 1 else 0) =
          (if decide (qy = H.ymax + 1) = true then 1 else 0) +
          (if decide (qy = H.ymin - 1) = true then 1 else 0) +
          (if decide (qx = H.xmin - 1) = true then 1 else 0) +
          (if decide (qx = H.xmax + 1) = true then 1 else 0) := by
        simp only [inBox, pTL, pTR, pBL, pBR, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, Prod.mk.injEq] at hx1 hx2 hy1 hy2 hqN ⊢
        by_cases hT : qy = H.ymax + 1 <;>
        by_cases hB : qy = H.ymin - 1 <;>
        by_cases hL : qx = H.xmin - 1 <;>
        by_cases hR : qx = H.xmax + 1 <;>
        (simp only [hT, hB, hL, hR, ↓reduceIte, and_false, false_and, and_true, true_and]; repeat (split <;> try omega); try omega)
      omega
  have hmain := hsum_gen (deadPairs S) (fun pq hpq => by
    rw [mem_deadPairs_iff] at hpq; exact ⟨hpq.1, hpq.2.1⟩)
  -- Now show for each corner, ((deadPairs S).filter (· == p_corner)).length = c_corner!
  have hcorner : ∀ (a b : Cell), b ∈ nbhd3 a → count3 S b ≤ 2 →
      ((deadPairs S).filter (fun pq => decide (pq = (a, b)))).length = if a ∈ S then 1 else 0 := by
    intro a b hab hle2
    have hdead : aliveNext S b = false := aliveNext_false_of_count3_le_two hle2
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte]
      apply nodup_length_eq_of_iff (nodup_filter _ (deadPairs_nodup hnd)) (by simp : ([(a, b)]).Nodup)
      intro pq
      simp only [List.mem_filter, mem_deadPairs_iff, decide_eq_true_eq, List.mem_singleton]
      constructor
      · exact fun ⟨_, h⟩ => h
      · rintro rfl; exact ⟨⟨ha, hab, hdead⟩, rfl⟩
    · simp only [ha, ↓reduceIte]
      rw [List.length_eq_zero_iff]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro pq hpq
      simp only [List.mem_filter, mem_deadPairs_iff, decide_eq_true_eq] at hpq
      rcases hpq with ⟨⟨h1, _, _⟩, rfl⟩
      exact ha h1
  have hcTL : ((deadPairs S).filter (fun pq => decide (pq = pTL))).length = cTL := by
    apply hcorner
    · rw [mem_nbhd3_iff]; omega
    · apply Nat.le_trans (count3_le_of_subset (cand := [(H.xmin, H.ymax)]) _) (by simp)
      intro p hpN hpS; rw [mem_nbhd3_iff] at hpN
      have := H.hxmin p hpS; have := H.hymax p hpS
      rcases p with ⟨px, py⟩; simp only [List.mem_singleton, Prod.mk.injEq] at *; omega
  have hcTR : ((deadPairs S).filter (fun pq => decide (pq = pTR))).length = cTR := by
    apply hcorner
    · rw [mem_nbhd3_iff]; omega
    · apply Nat.le_trans (count3_le_of_subset (cand := [(H.xmax, H.ymax)]) _) (by simp)
      intro p hpN hpS; rw [mem_nbhd3_iff] at hpN
      have := H.hxmax p hpS; have := H.hymax p hpS
      rcases p with ⟨px, py⟩; simp only [List.mem_singleton, Prod.mk.injEq] at *; omega
  have hcBL : ((deadPairs S).filter (fun pq => decide (pq = pBL))).length = cBL := by
    apply hcorner
    · rw [mem_nbhd3_iff]; omega
    · apply Nat.le_trans (count3_le_of_subset (cand := [(H.xmin, H.ymin)]) _) (by simp)
      intro p hpN hpS; rw [mem_nbhd3_iff] at hpN
      have := H.hxmin p hpS; have := H.hymin p hpS
      rcases p with ⟨px, py⟩; simp only [List.mem_singleton, Prod.mk.injEq] at *; omega
  have hcBR : ((deadPairs S).filter (fun pq => decide (pq = pBR))).length = cBR := by
    apply hcorner
    · rw [mem_nbhd3_iff]; omega
    · apply Nat.le_trans (count3_le_of_subset (cand := [(H.xmax, H.ymin)]) _) (by simp)
      intro p hpN hpS; rw [mem_nbhd3_iff] at hpN
      have := H.hxmax p hpS; have := H.hymin p hpS
      rcases p with ⟨px, py⟩; simp only [List.mem_singleton, Prod.mk.injEq] at *; omega
  omega

-- 6-region pairwise disjointness and sum bound!
theorem six_regions_sum_le {S : List Cell} (H : Hull S) :
    let D_out := ((deadPairs S).filter (fun pq => !inBox H pq.2)).length
    let D_TR := ((deadPairs S).filter (fun pq => inTR H pq.2)).length
    let D_TL := ((deadPairs S).filter (fun pq => inTL H pq.2)).length
    let D_BR := ((deadPairs S).filter (fun pq => inBR H pq.2)).length
    let D_BL := ((deadPairs S).filter (fun pq => inBL H pq.2)).length
    let D_oct := ((deadPairs S).filter (fun pq => inOct H pq.2)).length
    D_out + D_TR + D_TL + D_BR + D_BL + D_oct ≤ (deadPairs S).length := by
  -- Prove pointwise for every q: at most 1 of the 6 predicates holds!
  have hdisj : ∀ q : Cell,
      (if !inBox H q then 1 else 0) +
      (if inTR H q then 1 else 0) +
      (if inTL H q then 1 else 0) +
      (if inBR H q then 1 else 0) +
      (if inBL H q then 1 else 0) +
      (if inOct H q then 1 else 0) ≤ 1 := by
    intro q
    rcases H.ex_ymax with ⟨pT, hpT, hyT⟩
    rcases H.ex_ymin with ⟨pB, hpB, hyB⟩
    rcases H.ex_xmin with ⟨pL, hpL, hxL⟩
    rcases H.ex_xmax with ⟨pR, hpR, hxR⟩
    have h1 := H.hsmax pT hpT; have h2 := H.hdmin pT hpT
    have h3 := H.hdmax pB hpB; have h4 := H.hsmin pB hpB
    have h5 := H.hsmax pR hpR; have h6 := H.hdmax pR hpR
    have h7 := H.hdmin pL hpL; have h8 := H.hsmin pL hpL
    have h9 := H.hsmin pT hpT; have h10 := H.hdmax pT hpT
    simp only [inBox, inTR, inTL, inBR, inBL, inOct, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    split <;> split <;> split <;> split <;> split <;> split <;> omega
  have hgen : ∀ L : List (Cell × Cell),
      (L.filter (fun pq => !inBox H pq.2)).length +
      (L.filter (fun pq => inTR H pq.2)).length +
      (L.filter (fun pq => inTL H pq.2)).length +
      (L.filter (fun pq => inBR H pq.2)).length +
      (L.filter (fun pq => inBL H pq.2)).length +
      (L.filter (fun pq => inOct H pq.2)).length ≤ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons pq t ih =>
      have hq := hdisj pq.2
      simp only [List.filter_cons, List.length_cons]
      have hf : ∀ (b : Bool) (l : List (Cell × Cell)), (if b = true then pq :: l else l).length = l.length + if b = true then 1 else 0 := by
        intro b l; cases b <;> simp
      repeat rw [hf]
      omega
  exact hgen (deadPairs S)

-- Strengthened strip defect: if S_T has 3 distinct cells each missing a left or right neighbor in S_T, then D_T ≥ 9!
theorem top_strip_dead_ge_9 {S : List Cell} (hnd : S.Nodup) (H : Hull S)
    (a b c : Cell) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S ∧ a.2 = H.ymax) (hb : b ∈ S ∧ b.2 = H.ymax) (hc : c ∈ S ∧ c.2 = H.ymax)
    (ha' : (a.1 - 1, H.ymax) ∉ S ∨ (a.1 + 1, H.ymax) ∉ S)
    (hb' : (b.1 - 1, H.ymax) ∉ S ∨ (b.1 + 1, H.ymax) ∉ S)
    (hc' : (c.1 - 1, H.ymax) ∉ S ∨ (c.1 + 1, H.ymax) ∉ S) :
    9 ≤ ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymax + 1))).length := by
  let S_T := S.filter (fun p => decide (p.2 = H.ymax))
  let D_T := ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymax + 1))).length
  let topPairs : List (Cell × Cell) := S_T.flatMap (fun p => [(p, (p.1 - 1, H.ymax + 1)), (p, (p.1, H.ymax + 1)), (p, (p.1 + 1, H.ymax + 1))])
  have htop_len : topPairs.length = 3 * S_T.length := by
    unfold topPairs
    induction S_T with
    | nil => simp
    | cons x t ih => simp [List.flatMap_cons, ih]; omega
  have htop_nd : topPairs.Nodup := by
    have hmap : topPairs = S_T.flatMap (fun p =>
        ([(p.1 - 1, H.ymax + 1), (p.1, H.ymax + 1), (p.1 + 1, H.ymax + 1)] : List Cell).map (fun q => (p, q))) := by
      simp [topPairs]
    rw [hmap]
    apply nodup_flatMap_prod_fst (nodup_filter _ hnd)
    intro p _
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.nodup_nil, and_true, not_or]
    refine ⟨⟨by omega, by omega⟩, by omega, by simp⟩
  have htop_mem : ∀ pq, pq ∈ topPairs ↔ pq.1 ∈ S ∧ pq.2 ∈ nbhd3 pq.1 ∧ pq.2.2 = H.ymax + 1 := by
    intro ⟨p, q⟩
    simp only [topPairs, S_T, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨p', ⟨hp'S, hp'y⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · refine ⟨hp'S, ?_, rfl⟩; rw [mem_nbhd3_iff]; omega
      · refine ⟨hp'S, ?_, rfl⟩; rw [mem_nbhd3_iff]; omega
      · refine ⟨hp'S, ?_, rfl⟩; rw [mem_nbhd3_iff]; omega
    · rintro ⟨hpS, hqN, hqy⟩
      rw [mem_nbhd3_iff] at hqN
      have hpy_le := H.hymax p hpS
      have hpy : p.2 = H.ymax := by omega
      refine ⟨p, ⟨hpS, hpy⟩, ?_⟩
      rcases q with ⟨qx, qy⟩
      simp only at hqy hqN ⊢
      have hqx : qx = p.1 - 1 ∨ qx = p.1 ∨ qx = p.1 + 1 := by omega
      rcases hqx with rfl | rfl | rfl <;> simp [hqy]
  have hsplit := filter_add_filter_not_length (fun pq : Cell × Cell => aliveNext S pq.2) topPairs
  have hdead_eq : (topPairs.filter (fun pq => !aliveNext S pq.2)).length = D_T := by
    apply nodup_length_eq_of_iff (nodup_filter _ htop_nd) (nodup_filter _ (deadPairs_nodup hnd))
    intro pq
    simp only [List.mem_filter, htop_mem, mem_deadPairs_iff, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨h1, h2, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2, h4⟩, h3⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
  let topAlive := (step S).filter (fun q => decide (q.2 = H.ymax + 1))
  have hq_ST : ∀ q ∈ topAlive,
      (q.1 - 1, H.ymax) ∈ S ∧ (q.1, H.ymax) ∈ S ∧ (q.1 + 1, H.ymax) ∈ S := by
    intro q hq
    simp only [topAlive, List.mem_filter, mem_step_iff, decide_eq_true_eq] at hq
    have h3 := count3_ge_3_of_aliveNext hq.1
    have hsub : ∀ p ∈ nbhd3 q, p ∈ S →
        p ∈ [(q.1 - 1, H.ymax), (q.1, H.ymax), (q.1 + 1, H.ymax)] := by
      intro p hpN hpS
      have hpy_le := H.hymax p hpS
      rw [mem_nbhd3_iff] at hpN
      rcases p with ⟨px, py⟩
      simp only at hpy_le hpN ⊢
      have hpy : py = H.ymax := by omega
      have hpx : px = q.1 - 1 ∨ px = q.1 ∨ px = q.1 + 1 := by omega
      rcases hpx with rfl | rfl | rfl <;> simp [hpy]
    have hmem : ∀ x ∈ [(q.1 - 1, H.ymax), (q.1, H.ymax), (q.1 + 1, H.ymax)], x ∈ S := by
      intro x hx
      apply Classical.byContradiction; intro hnx
      have hsub' : ∀ p ∈ nbhd3 q, p ∈ S →
          p ∈ ([(q.1 - 1, H.ymax), (q.1, H.ymax), (q.1 + 1, H.ymax)] : List Cell).erase x := by
        intro p hpN hpS
        exact (List.mem_erase_of_ne (by intro h; subst h; exact hnx hpS)).mpr (hsub p hpN hpS)
      have hle := count3_le_of_subset hsub'
      rw [List.length_erase_of_mem hx] at hle
      simp at hle
      omega
    exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  let liveCand := topAlive.flatMap (fun q => [((q.1 - 1, H.ymax), q), ((q.1, H.ymax), q), ((q.1 + 1, H.ymax), q)])
  have hliveCand_len : liveCand.length = 3 * topAlive.length := by
    unfold liveCand
    induction topAlive with
    | nil => simp
    | cons x t ih => simp [List.flatMap_cons, ih]; omega
  have hlive_le : (topPairs.filter (fun pq => aliveNext S pq.2)).length ≤ 3 * topAlive.length := by
    rw [← hliveCand_len]
    apply nodup_length_le_of_subset (nodup_filter _ htop_nd)
    intro ⟨p, q⟩ hpq
    simp only [List.mem_filter, htop_mem] at hpq
    rcases hpq with ⟨⟨hpS, hqN, hqy⟩, hal⟩
    have hq_ta : q ∈ topAlive := by
      simp only [topAlive, List.mem_filter, mem_step_iff, decide_eq_true_eq]
      exact ⟨hal, hqy⟩
    simp only [liveCand, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    refine ⟨q, hq_ta, ?_⟩
    rw [mem_nbhd3_iff] at hqN
    have hpy_le := H.hymax p hpS
    rcases p with ⟨px, py⟩
    simp only at hpy_le hqN hqy ⊢
    have hpy : py = H.ymax := by omega
    have hpx : px = q.1 - 1 ∨ px = q.1 ∨ px = q.1 + 1 := by omega
    rcases hpx with rfl | rfl | rfl <;> simp [hpy]
  -- Map topAlive into S_T; none of a, b, c is in the image!
  let img := topAlive.map (fun q => (q.1, H.ymax))
  have himg_len : img.length = topAlive.length := List.length_map ..
  have himg_nd : img.Nodup := by
    apply nodup_map_on _ (nodup_filter _ (step_nodup S))
    intro x hx y hy heq
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    have h1 := (Prod.mk.inj heq).1
    rcases x with ⟨xx, xy⟩; rcases y with ⟨yx, yy⟩
    simp only at hx hy h1; ext <;> omega
  have hnot_img : ∀ u : Cell, ((u.1 - 1, H.ymax) ∉ S ∨ (u.1 + 1, H.ymax) ∉ S) → u ∉ img := by
    intro u hu hm
    rcases List.mem_map.mp hm with ⟨q, hq, heq⟩
    have ⟨hL, _, hR⟩ := hq_ST q hq
    have hux : q.1 = u.1 := (Prod.mk.inj heq).1
    rw [hux] at hL hR
    rcases hu with h1 | h2
    · exact h1 hL
    · exact h2 hR
  have hnd3 : (a :: b :: c :: img).Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hnot_img c hc', himg_nd⟩
    · simp only [List.mem_cons, not_or]; exact ⟨hab, hac, hnot_img a ha'⟩
    · simp only [List.mem_cons, not_or]; exact ⟨hbc, hnot_img b hb'⟩
  have hsub3 : ∀ x ∈ a :: b :: c :: img, x ∈ S_T := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hm
    · simp [S_T, ha.1, ha.2]
    · simp [S_T, hb.1, hb.2]
    · simp [S_T, hc.1, hc.2]
    · rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
      have ⟨_, hM, _⟩ := hq_ST q hq
      simp [S_T, hM]
  have hle3 := nodup_length_le_of_subset hnd3 hsub3
  simp only [List.length_cons] at hle3
  rw [htop_len, hdead_eq] at hsplit
  change 9 ≤ D_T
  omega

theorem bot_strip_dead_ge_9 {S : List Cell} (hnd : S.Nodup) (H : Hull S)
    (a b c : Cell) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S ∧ a.2 = H.ymin) (hb : b ∈ S ∧ b.2 = H.ymin) (hc : c ∈ S ∧ c.2 = H.ymin)
    (ha' : (a.1 - 1, H.ymin) ∉ S ∨ (a.1 + 1, H.ymin) ∉ S)
    (hb' : (b.1 - 1, H.ymin) ∉ S ∨ (b.1 + 1, H.ymin) ∉ S)
    (hc' : (c.1 - 1, H.ymin) ∉ S ∨ (c.1 + 1, H.ymin) ∉ S) :
    9 ≤ ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymin - 1))).length := by
  have hD : ((deadPairs (S.map flipY)).filter (fun pq => decide (pq.2.2 = (hullFlipY H).ymax + 1))).length =
      ((deadPairs S).filter (fun pq => decide (pq.2.2 = H.ymin - 1))).length :=
    deadPairs_filter_map_invol flipY_invol flipY_nbhd3 hnd _ _ (fun _ ⟨qx, qy⟩ => by
      apply Bool.eq_iff_iff.mpr
      change decide (-qy = -H.ymin + 1) = true ↔ decide (qy = H.ymin - 1) = true
      simp only [decide_eq_true_eq]; constructor <;> intro h' <;> omega)
  rw [← hD]
  have hne : ∀ u v : Cell, u ≠ v → flipY u ≠ flipY v := fun u v huv h =>
    huv (by have := congrArg flipY h; rwa [flipY_invol, flipY_invol] at this)
  have hmiss : ∀ u : Cell, ((u.1 - 1, H.ymin) ∉ S ∨ (u.1 + 1, H.ymin) ∉ S) →
      ((flipY u).1 - 1, (hullFlipY H).ymax) ∉ S.map flipY ∨
      ((flipY u).1 + 1, (hullFlipY H).ymax) ∉ S.map flipY := by
    intro u hu
    rcases hu with h1 | h2
    · left; intro hm; apply h1
      have e : flipY (u.1 - 1, H.ymin) = ((flipY u).1 - 1, (hullFlipY H).ymax) := rfl
      exact (mem_map_invol flipY_invol S _).mp (e ▸ hm)
    · right; intro hm; apply h2
      have e : flipY (u.1 + 1, H.ymin) = ((flipY u).1 + 1, (hullFlipY H).ymax) := rfl
      exact (mem_map_invol flipY_invol S _).mp (e ▸ hm)
  exact top_strip_dead_ge_9 (map_invol_nodup flipY_invol hnd) (hullFlipY H)
    (flipY a) (flipY b) (flipY c) (hne a b hab) (hne a c hac) (hne b c hbc)
    ⟨(mem_map_invol flipY_invol S a).mpr ha.1, by simp [flipY, hullFlipY, ha.2]⟩
    ⟨(mem_map_invol flipY_invol S b).mpr hb.1, by simp [flipY, hullFlipY, hb.2]⟩
    ⟨(mem_map_invol flipY_invol S c).mpr hc.1, by simp [flipY, hullFlipY, hc.2]⟩
    (hmiss a ha') (hmiss b hb') (hmiss c hc')

theorem right_strip_dead_ge_9 {S : List Cell} (hnd : S.Nodup) (H : Hull S)
    (a b c : Cell) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S ∧ a.1 = H.xmax) (hb : b ∈ S ∧ b.1 = H.xmax) (hc : c ∈ S ∧ c.1 = H.xmax)
    (ha' : (H.xmax, a.2 - 1) ∉ S ∨ (H.xmax, a.2 + 1) ∉ S)
    (hb' : (H.xmax, b.2 - 1) ∉ S ∨ (H.xmax, b.2 + 1) ∉ S)
    (hc' : (H.xmax, c.2 - 1) ∉ S ∨ (H.xmax, c.2 + 1) ∉ S) :
    9 ≤ ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmax + 1))).length := by
  have hD : ((deadPairs (S.map swapXY)).filter (fun pq => decide (pq.2.2 = (hullSwapXY H).ymax + 1))).length =
      ((deadPairs S).filter (fun pq => decide (pq.2.1 = H.xmax + 1))).length :=
    deadPairs_filter_map_invol swapXY_invol swapXY_nbhd3 hnd _ _ (fun _ _ => rfl)
  rw [← hD]
  have hne : ∀ u v : Cell, u ≠ v → swapXY u ≠ swapXY v := fun u v huv h =>
    huv (by have := congrArg swapXY h; rwa [swapXY_invol, swapXY_invol] at this)
  have hmiss : ∀ u : Cell, ((H.xmax, u.2 - 1) ∉ S ∨ (H.xmax, u.2 + 1) ∉ S) →
      ((swapXY u).1 - 1, (hullSwapXY H).ymax) ∉ S.map swapXY ∨
      ((swapXY u).1 + 1, (hullSwapXY H).ymax) ∉ S.map swapXY := by
    intro u hu
    rcases hu with h1 | h2
    · left; intro hm; apply h1
      have e : swapXY (H.xmax, u.2 - 1) = ((swapXY u).1 - 1, (hullSwapXY H).ymax) := rfl
      exact (mem_map_invol swapXY_invol S _).mp (e ▸ hm)
    · right; intro hm; apply h2
      have e : swapXY (H.xmax, u.2 + 1) = ((swapXY u).1 + 1, (hullSwapXY H).ymax) := rfl
      exact (mem_map_invol swapXY_invol S _).mp (e ▸ hm)
  exact top_strip_dead_ge_9 (map_invol_nodup swapXY_invol hnd) (hullSwapXY H)
    (swapXY a) (swapXY b) (swapXY c) (hne a b hab) (hne a c hac) (hne b c hbc)
    ⟨(mem_map_invol swapXY_invol S a).mpr ha.1, ha.2⟩
    ⟨(mem_map_invol swapXY_invol S b).mpr hb.1, hb.2⟩
    ⟨(mem_map_invol swapXY_invol S c).mpr hc.1, hc.2⟩
    (hmiss a ha') (hmiss b hb') (hmiss c hc')

end PopGrowth
