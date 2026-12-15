import TowerSquareWeights
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem rootMass_tail {m N : ℕ} (hm : 3 ≤ m) :
    ((m:ℚ)-2)*(m-1)*rootMass N m ≤ (m:ℚ)*(m+1) := by
  generalize he : N+1-m = n
  induction n generalizing m with
  | zero =>
    have hu : liftedRoots N m ⊆ {1} := by
      intro d hd
      obtain ⟨h,h1|h2⟩ := mem_filter.mp hd
      · exact mem_singleton.mpr h1
      obtain ⟨hl,hb⟩ := mem_Icc.mp h
      have hv := Nat.minFac_le hl
      have hk := Nat.sub_eq_zero_iff_le.mp he
      exact False.elim (by linarith)
    have hr : rootMass N m ≤ 1 := by
      unfold rootMass
      apply (sum_le_sum_of_subset_of_nonneg hu (fun d _ _ => squareCost_nonneg d)).trans
      rw [sum_singleton,unit_squareCost]
    have hc : (3:ℚ) ≤ m := by exact_mod_cast hm
    have hq := mul_le_mul_of_nonneg_left hr (mul_nonneg
      (show 0 ≤ (m:ℚ)-2 by linarith) (show 0 ≤ (m:ℚ)-1 by linarith))
    linarith
  | succ k ih =>
    have hv : m ≤ N+1 := le_of_not_gt fun hg => by
      rw [Nat.sub_eq_zero_of_le hg.le] at he
      exact Nat.succ_ne_zero _ he.symm
    have hj := Nat.sub_add_cancel hv
    rw [he] at hj
    have hl := ih (m:=m+1) (by linarith) (by
      rw [show N+1=k+(m+1) by linarith,Nat.add_sub_cancel])
    push_cast at hl
    have hc : (3:ℚ) ≤ m := by exact_mod_cast hm
    have hp := rootMass_strip (show 2 ≤ m by linarith) N
    have hd := rootMass_mono (Nat.div_le_self N m) m
    have hm' : (0:ℚ) < m := by linarith
    have hs : ((m:ℚ)-2)*(m+2)*rootMass N m ≤ (m:ℚ)^2*rootMass N (m+1) := by
      have h1 := mul_le_mul_of_nonneg_left hp (sq_nonneg (m:ℚ))
      rw [mul_add,← mul_assoc (_^2) (4/_),mul_div_cancel₀ _ (by positivity : (m:ℚ)^2 ≠ 0)] at h1
      linarith only [h1,hd]
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℚ)+2 by positivity)
    have hv := mul_le_mul_of_nonneg_left hs (show 0 ≤ (m:ℚ)-1 by linarith)
    linarith only [hv,mul_le_mul_of_nonneg_left hl hm'.le]

theorem odd_rootMass (N : ℕ) : rootMass N 3 ≤ 6 := by
  have h := rootMass_tail (N:=N) (m:=3) le_rfl
  norm_num at h
  linarith

theorem above_five_rootMass (N : ℕ) : 15*rootMass N 7 ≤ 28 := by
  have h := rootMass_tail (N:=N) (m:=7) (by norm_num)
  norm_num at h
  linarith

theorem full_rootMass {N k : ℕ} (hn : N < 2^k) : rootMass N 2 ≤ 6*(k:ℚ) := by
  induction k generalizing N with
  | zero =>
    have h : N=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    norm_num [h,rootMass,liftedRoots]
  | succ k ih =>
    rw [pow_succ] at hn
    have h := ih ((Nat.div_lt_iff_lt_mul (by norm_num : 0<2)).mpr hn)
    have ht := rootMass_strip (m:=2) le_rfl N
    norm_num at ht ⊢
    linarith only [odd_rootMass N,h,ht]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
