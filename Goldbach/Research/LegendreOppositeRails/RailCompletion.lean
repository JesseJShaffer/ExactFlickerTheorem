import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreKorialRows.KorialCompletion
import Goldbach.Research.LegendreOppositeRails.KorialChart
import Goldbach.Research.LegendreOppositeRails.KorialBalance
import Goldbach.Research.LegendreKorialRows.KorialStep

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b t p x y k P L : ℕ}

def railRefund (N b : ℕ) :=
  ∑ x ∈ bundleRows N b, completionCredit (bundleBank N b x) (N*N+2*N) x

def railFloor (N b : ℕ) : ℚ :=
  ((bundleRows N b).card:ℚ) - bundleMoment N b 1 + railRefund N b

theorem rail_point (hx : x ∈ bundleRows N b) :
    (1:ℚ) + completionCredit (bundleBank N b x) (N*N+2*N) x ≤
      (if bundleStrikes N b x = ∅ then 1 else (0:ℚ)) +
        (↑(rayHits (bundleBank N b x) 1 x).card:ℚ) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  have hr := completion_refund (D:=bundleBank N b x)
    (fun _ h => (bundle_prime h).2.2) (Nat.zero_lt_of_lt hl) hu
  rw [ray_binomial,Nat.choose_one_right]
  apply (add_le_add_right hr (1:ℚ)).trans
  change (1:ℚ) + ↑((bundleStrikes N b x).card - 1:ℕ) ≤ _
  split
  · exact add_le_add le_rfl (Nat.cast_le.mpr (Nat.sub_le ..))
  rename_i h
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (mt card_eq_zero.mp h)),Nat.cast_one]
  linarith

theorem rail_completion_floor (N b : ℕ) : railFloor N b ≤ (bundleClear N b).card := by
  have h := sum_le_sum (fun _ h => rail_point (N:=N) (b:=b) h)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [railFloor,bundleMoment,Nat.cast_sum,railRefund,bundleClear]
  linarith only [h]

theorem rail_pair_refund (hn : N < (b+1)^3) :
    2/5*(bundleMoment N b 2:ℚ) ≤ railRefund N b := by
  have hu : N*N+2*N < (b+1)^6 := by
    rw [show 6=3*2 by rfl,pow_mul]
    exact (show N*N+2*N < (N+1)^2 by nlinarith).trans_le (Nat.pow_le_pow_left hn 2)
  rw [bundleMoment,Nat.cast_sum,mul_sum,railRefund]
  refine sum_le_sum fun x hx => ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun S hh => ?_
  have ht := (completion_hits (D:=bundleBank N b x) (U:=N*N+2*N)
    (fun _ h => (bundle_prime h).2.2) (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1)
    (mem_Ioc.mp (mem_filter.mp hx).1).2 hh)
  rw [ray_hits_exact (fun _ h => (bundle_prime h).2.2)] at hh
  have hm := (mem_powersetCard.mp hh).2.symm.trans_le (card_le_card (mem_powersetCard.mp hh).1)
  exact div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr
    ((by norm_num : 0<2).trans_le (hm.trans ht)))
    (by exact_mod_cast completion_five (fun _ h => (bundle_prime h).1) hu)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
