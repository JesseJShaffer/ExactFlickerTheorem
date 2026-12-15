import VerticalAreaBound
import GridCharge
import AddressTent
import CofactorPrefix
import SquareRayCharges
import ShiftedCrestBudget
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def gridPrice (N K : ℕ) := flatGrid K (N*N) (2*N-N/3) (N/3)

theorem price_subtract (N J L : ℕ) (hj : 5 ≤ J) :
    gridPrice N (J+L) - gridPrice N J =
      29*crestChunk (fun i => crest30 (i+29)) N (J+1) L := by
  unfold gridPrice flatGrid crestChunk
  rw [sum_range_add,mul_add,add_sub_cancel_left]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [levelMark,ite_eq_left (by linarith),markStep,
    show J+1+i+1+29 = J+i+1+30 by ring,show J+1+i+29 = J+i+30 by ring,
    crest_period,crest_period,show J+1+i = J+i+1 by ring,rimArea]

theorem price_band {N T J K : ℕ} (ht : 30 ≤ T) (hn : 16*T^33 ≤ N)
    (hj : 5 ≤ J) (hl : J ≤ K) (hu : K ≤ N) (hb : N ≤ T*(J+1)) :
    (T:ℤ)*|gridPrice N K - gridPrice N J| ≤ 870*(N:ℤ)^2 := by
  have hp (i : ℕ) : crest30 (i+30+29) = crest30 (i+29) := by
    rw [add_right_comm,crest_period]
  have hc (i : ℕ) : |crest30 (i+29)| ≤ ((1:ℕ):ℤ) := by
    rcases crest_values (i+29) with he|he <;> norm_num [he]
  have he := vertical_area_bound (c := fun i => crest30 (i+29)) (L := K-J)
    hp hc (by norm_num) ht hn (Nat.succ_pos J) hb
    (by linarith [Nat.sub_add_cancel hl])
  have hh := price_subtract N J (K-J) hj
  rw [Nat.add_sub_of_le hl] at hh
  rw [hh,abs_mul]
  norm_num at he ⊢
  linarith only [he]

theorem price_frontier {N J : ℕ} (hj : 2^25 ≤ J) :
    (400:ℤ)*gridPrice N J ≤ -725*↑(N/3)*↑(2*N-N/3)+783*(J:ℤ)*J := by
  have hh : (400:ℚ)*(gridPrice N J:ℚ) ≤
      -725*(↑(N/3):ℚ)*↑(2*N-N/3)+783*(J:ℚ)*J := by
    unfold gridPrice
    linarith only [grid_components hj (N*N) (2*N-N/3) (N/3)]
  apply (Int.cast_le (R := ℚ)).mp
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,Int.cast_add,Int.cast_ofNat]
  exact hh

theorem stacked_grid_gain {N K : ℕ} (hn : 16*262144^33 ≤ N) (hl : N/262144 ≤ K) (hk : K ≤ N) :
    gridPrice N K ≤ -3*(N:ℤ)*↑(N/3) := by
  have hn0 : 2^50 ≤ N := le_trans (by norm_num) hn
  let J := N/262144
  have hj : 2^25 ≤ J :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 262144)).mpr (by linarith)
  have hb : N ≤ 262144*(J+1) := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by norm_num : 0 < 262144)).mp (Nat.lt_succ_self _)).le
  have ha := hn
  have hT := price_band (by norm_num : 30 ≤ 262144) ha (by linarith : 5 ≤ J) hl hk hb
  have hv := price_frontier (N := N) hj
  have h1 : 262144*J*J ≤ N*N := Nat.mul_le_mul (Nat.mul_div_le N 262144) (hl.trans hk)
  have h2 : N ≤ 4*(N/3) := by
    linarith only [hn0,Nat.div_add_mod N 3,Nat.mod_lt N (by norm_num : 0 < 3)]
  have h3 : 5*N ≤ 3*(2*N-N/3) := by
    linarith only [Nat.mul_div_le N 3,Nat.sub_add_cancel
      (show N/3 ≤ 2*N from (Nat.div_le_self N 3).trans (Nat.le_mul_of_pos_left _ (by norm_num)))]
  push_cast at hT
  have he := le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℤ) ≤ 262144)) hT
  have h1' := Int.ofNat_le.mpr h1
  have h2' := Int.ofNat_le.mpr (Nat.mul_le_mul_left N h2)
  have h3' := Int.ofNat_le.mpr (Nat.mul_le_mul_left (N/3) h3)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h1' h2' h3'
  linarith only [he,hv,h1',h2',h3',sq_nonneg (N:ℤ)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
