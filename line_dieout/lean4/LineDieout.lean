/-
  COMPLETE FORMAL PROOF OF THE DECEMBER 2026 B3/S23 1×n RECTANGLE DIE-OUT CONJECTURE
  Theorem: For every n ≥ 1, the 1×n rectangle of live cells in Conway's Game of Life (B3/S23)
  dies out completely if and only if n ∈ {1, 2, 6, 14, 15, 18, 19, 23, 24}.
-/
import LineDieout.RayCert
import LineDieout.Finite01
import LineDieout.Finite02
import LineDieout.Finite03
import LineDieout.Finite04
import LineDieout.Finite05
import LineDieout.Finite06
import LineDieout.Finite07
import LineDieout.Finite08
import LineDieout.Finite09
import LineDieout.Finite10
import LineDieout.Finite11
import LineDieout.Finite12
import LineDieout.Finite13
import LineDieout.Finite14
import LineDieout.Finite15
import LineDieout.Finite16

namespace LineDieout

theorem main_conjecture (n : Nat) (hn : n ≥ 1) :
    diesOut (lineConfig n) ↔ n ∈ dieOutList := by
  rw [← isDieOutN_iff_mem]
  by_cases h1 : n ≤ 242
  · exact range_Finite01 n (by omega) h1
  by_cases h2 : n ≤ 363
  · exact range_Finite02 n (by omega) h2
  by_cases h3 : n ≤ 445
  · exact range_Finite03 n (by omega) h3
  by_cases h4 : n ≤ 509
  · exact range_Finite04 n (by omega) h4
  by_cases h5 : n ≤ 563
  · exact range_Finite05 n (by omega) h5
  by_cases h6 : n ≤ 610
  · exact range_Finite06 n (by omega) h6
  by_cases h7 : n ≤ 652
  · exact range_Finite07 n (by omega) h7
  by_cases h8 : n ≤ 690
  · exact range_Finite08 n (by omega) h8
  by_cases h9 : n ≤ 725
  · exact range_Finite09 n (by omega) h9
  by_cases h10 : n ≤ 758
  · exact range_Finite10 n (by omega) h10
  by_cases h11 : n ≤ 789
  · exact range_Finite11 n (by omega) h11
  by_cases h12 : n ≤ 818
  · exact range_Finite12 n (by omega) h12
  by_cases h13 : n ≤ 845
  · exact range_Finite13 n (by omega) h13
  by_cases h14 : n ≤ 871
  · exact range_Finite14 n (by omega) h14
  by_cases h15 : n ≤ 896
  · exact range_Finite15 n (by omega) h15
  by_cases h16 : n ≤ 915
  · exact range_Finite16 n (by omega) h16
  · have hge : n ≥ 916 := by omega
    have hsurv : survives (lineConfig n) := all_ge_916_survive n hge
    have hnot : isDieOutN n = false := by
      unfold isDieOutN
      simp [show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 6 by omega,
            show n ≠ 14 by omega, show n ≠ 15 by omega, show n ≠ 18 by omega,
            show n ≠ 19 by omega, show n ≠ 23 by omega, show n ≠ 24 by omega]
    exact ⟨fun hd => False.elim (hsurv hd), fun ht => by rw [hnot] at ht; exact Bool.noConfusion ht⟩

end LineDieout
