import SeparateTriples
import PriceShift
import OwnerPrice
import MovingOwners
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Finset

def positiveCube (N z : ℕ) : ℤ := (max 0 (priceWave N z))^3

theorem cube_control {N z : ℕ} (hn : 2 ≤ N) (hz : z ≤ N*N) :
    positiveCube N z ≤ 2*(if 0 < priceWave N z then pricedTriple N z else 0) +
      (128 * (Nat.log 2 N : ℤ) * (N.sqrt+1 : ℕ))^3 := by
  by_cases h : 0 < priceWave N z
  · rw [ite_eq_left h,positiveCube,max_eq_right h.le,price_active,pricedTriple]
    rw [price_active] at h
    refine triple_shortfall _ _ _ _ (by positivity) (by simp) ?_ ?_ h.le
    · have hc : (movingOwners N z).card ≤ 2 * (N.sqrt+1)^2 := by
        apply (moving_card hz).trans
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt N).le
      exact_mod_cast hc
    intro p hp
    rw [abs_mul,Int.abs_natCast]
    refine (mul_le_of_le_one_right (Int.natCast_nonneg _) (swing_size _ _ _)).trans ?_
    exact_mod_cast price_height hn (mem_filter.mp hp).1
  · rw [ite_eq_right h,positiveCube,max_eq_left (not_lt.mp h)]
    simp only [mul_zero,zero_pow (by norm_num : 3 ≠ 0),zero_add]
    positivity

theorem cube_sum_upper {N : ℕ} (hn : 2 ≤ N) :
    ∑ z ∈ range (N*N+1), positiveCube N z ≤
      2 * positiveTripleMass N +
      (↑(N*N+1) : ℤ) * (128 * (Nat.log 2 N : ℤ) * (N.sqrt+1 : ℕ))^3 := by
  have h := sum_le_sum (s:=range (N*N+1)) (fun z hz =>
    cube_control hn (Nat.le_of_lt_succ (mem_range.mp hz)))
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at h
  exact h

theorem missed_cube {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ ShellPrime N) :
    (N : ℤ)^4 < 100*(Nat.log 2 N : ℤ)*∑ z ∈ range (N*N+1), positiveCube N z := by
  let R := 100 * Nat.log 2 N
  let S := range (N/R+1)
  let f := fun i => N*N - i
  have hp : 0 < R := Nat.mul_pos (by norm_num)
    (Nat.log_pos (by norm_num) (by linarith))
  have hi (i : ℕ) (he : i ∈ S) : R*i ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ (mem_range.mp he))
  have hf (i : ℕ) (he : i ∈ S) : i ≤ N*N := by
    have hc := (Nat.le_mul_of_pos_left i hp).trans (hi i he)
    exact hc.trans (Nat.le_mul_of_pos_right _ (by linarith))
  have hj : Set.InjOn f ↑S := by
    intro i h j g he
    unfold f at he
    linarith only [he,Nat.sub_add_cancel (hf i h),Nat.sub_add_cancel (hf j g)]
  have hs : S.image f ⊆ range (N*N+1) :=
    fun _ hz => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  have hc : (↑(N/R+1) : ℤ)*(N:ℤ)^3 ≤ ∑ z ∈ range (N*N+1), positiveCube N z := by
    calc
      _ = ∑ _i ∈ S, (N:ℤ)^3 := by rw [sum_const,nsmul_eq_mul]; simp [S]
      _ ≤ ∑ i ∈ S, positiveCube N (f i) := by
        refine sum_le_sum fun i he => pow_le_pow_left₀ (by positivity) ?_ _
        exact (missed_price_ramp hn hd (hi i he) (hf i he)).le.trans (le_max_right _ _)
      _ = ∑ z ∈ S.image f, positiveCube N z := (sum_image hj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
        pow_nonneg (le_max_left _ _) _)
  have hb : (N:ℤ) < ↑(N/R+1)*(R:ℤ) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (N/R))
  have ha := mul_lt_mul_of_pos_right hb (show (0:ℤ) < (N:ℤ)^3 by
    exact pow_pos (by exact_mod_cast (show 0<N by linarith)) _)
  have hv : (R:ℤ) = 100*(Nat.log 2 N : ℤ) := by simp [R]
  rw [← hv]
  linarith only [ha,mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg R)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
