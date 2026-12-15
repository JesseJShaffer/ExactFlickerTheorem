import PrimeTowerOctave
import PowerTailPayment
import EarlierRankSigns
import EarlierClipCharge
import PrefixColumns
import OwnerPairs
import RulerHeadFit
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem raised_cost {N z k J : ℕ} (hn : 2 ≤ N) (hl : J ≤ N) (hk : 2^k ≤ z) :
    ((k*z:ℕ):ℤ)*|cutExcess N J-pricedFront N J z 1| ≤
      320*((Nat.log 2 N:ℤ)+1)*(N:ℤ)^2 := by
  have hw (j : ℕ) (hj : 2 ≤ j) : |clipMark J j| ≤ ((1:ℕ):ℤ) := by
    rw [clipMark,earlier_mark_form hj]
    split_ifs <;> norm_num
  have hs : latePowers N z 1 ⊆ ownerPairs N := filter_subset _ _
  rw [clipped_earlier hl,owner_split,pricedFront,sub_sub_sub_cancel_right,paidOwners,
    ←sum_sdiff hs,add_sub_cancel_left]
  have hv := sum_le_sum (s := latePowers N z 1) (fun _ hx => paid_magnitude hn
    (hw _ (paid_pair_spec (hs hx)).2.2.1) (hs hx))
  rw [sum_const,nsmul_eq_mul,Nat.cast_one,mul_one] at hv
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hv) (Int.natCast_nonneg _)).trans
  have h := lifted_tower_count (N := N) hk (by norm_num : 1 ≤ 1)
  rw [pow_one] at h
  exact_mod_cast (show k*z*((latePowers N z 1).card*(40*(Nat.log 2 N+1)*(N/3))) ≤
    320*(Nat.log 2 N+1)*N^2 by
    linarith only [Nat.mul_le_mul_right ((Nat.log 2 N+1)*(N/3)) h,
      Nat.mul_le_mul_left ((Nat.log 2 N+1)*N) (Nat.mul_div_le N 3)])

theorem common_head_cost {N J k : ℕ} (hl : 3072 ≤ Nat.log 2 N)
    (hj : J ≤ N) (hk : 2^k ≤ sharedHead N) :
    (k:ℤ)*|cutExcess N J-pricedFront N J (sharedHead N) 1| ≤ 192000*(N:ℤ)^2 := by
  obtain ⟨hz,hh,_⟩ := sharedHead_limits hl
  have hn : 2 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have he := raised_cost hn hj hk
  rw [Nat.cast_mul] at he
  have hq : (Nat.log 2 N:ℤ)+1 ≤ 600*(sharedHead N:ℤ) := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (show 0 < (sharedHead N:ℤ) by linarith)
  linarith only [he,mul_le_mul_of_nonneg_right hq (sq_nonneg (N:ℤ))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
