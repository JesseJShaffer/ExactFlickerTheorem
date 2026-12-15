import CombRead
import TickCombEnergy
import OccupiedArea
import PrefixWindowCost
import EvenLabelEnergy
import TickPrism
import LabelTicks
import WindowMoment
import LagBudget
import LiftedColumns
import LiftedSupply
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N k H b : ℕ}

theorem tick_comb_magnitude (hn : 64 ≤ N) (hb : N < (b+1)^3) (h2 : 2 ≤ b)
    (hs : b ≤ N.sqrt) (hh : H ≤ N.sqrt+1) (hk : 2^k ≤ b) (hd : (2^k)^2 ≤ H) (j : ℕ) :
    ((k:ℤ)+2)^2*|tickSum N H (contacts N b) j| ≤ (4*((k:ℤ)+2)+16)*H := by
  let T := tickRows N b H j
  obtain ⟨hi,A,ha⟩ := tick_comb_carrier hn h2 hh j
  have h := octave_read (f:=fun _ => (1:ℤ)) (Nat.le_add_right ..) hi ha
    (fun _ h p hp hd => hk.trans_lt (tick_comb_screen h p hp hd))
  have hu : |tickSum N H (contacts N b) j| ≤ (T.card:ℤ) := by
    rw [tickSum,←sum_filter]
    apply (abs_sum_le_sum_abs ..).trans
    change (∑ i ∈ T, |upperSign N i.2|) ≤ (T.card:ℤ)
    simpa using sum_le_sum (s:=T) (fun _ h => contact_unit_sign hn hb h2 hs (mem_filter.mp h).1)
  apply (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans
  rcases T.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,mul_zero]
    positivity
  simp only [sum_const,one_pow,nsmul_eq_mul,mul_one] at h
  push_cast at h
  have hv : (2^k:ℤ)^2 ≤ H := by exact_mod_cast hd
  have ht : 0 < (T.card:ℤ) := by exact_mod_cast card_pos.mpr he
  apply le_of_mul_le_mul_right _ ht
  unfold T at *
  linarith only [h,mul_le_mul_of_nonneg_right hv ht.le]

theorem early_comb_cost (hn : 64 ≤ N) (hb : N < (b+1)^3) (h2 : 2 ≤ b)
    (hs : b ≤ N.sqrt) (hh : H ≤ N.sqrt+1) (hk : 2^k ≤ b) (hd : (2^k)^2 ≤ H) :
    ((k:ℚ)+2)^4 * earlyMoment N b ≤
      keyMass N * ((N:ℚ)+H*gridRoot N)^2 * (4*((k:ℚ)+2)+16)^2 := by
  let R := (N:ℚ)+H*gridRoot N
  let T := contacts N b
  have h1 : ((k:ℚ)+2)^4 * tickEnergy N H T ≤
      ((occupiedTicks H T).card:ℚ)*((4*((k:ℚ)+2)+16)*H)^2 := by
    have h : ((k:ℤ)+2)^4 * tickEnergy N H T ≤
        ((occupiedTicks H T).card:ℤ)*((4*((k:ℤ)+2)+16)*H)^2 := by
      rw [tickEnergy,mul_sum,←nsmul_eq_mul,←sum_const]
      refine sum_le_sum fun j _ => ?_
      have hj := pow_le_pow_left₀ (by positivity) (tick_comb_magnitude hn hb h2 hs hh hk hd j) 2
      rw [mul_pow,sq_abs,←pow_mul] at hj
      exact hj
    exact_mod_cast h
  have ht := h1.trans (mul_le_mul_of_nonneg_right (tick_area hb h2 hs H) (sq_nonneg _))
  have hu : (H:ℚ)^2 * earlyMoment N b ≤ R*tickEnergy N H T := by
    unfold T R
    exact_mod_cast short_window_bound hn h2 hh
  have hh0 : 0 < H := lt_of_lt_of_le (by positivity) hd
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℚ)^2 by positivity)
  have hv := mul_le_mul_of_nonneg_left ht (show 0 ≤ R by unfold R; positivity)
  unfold R at hu hv
  linarith only [hv,mul_le_mul_of_nonneg_left hu (show 0 ≤ ((k:ℚ)+2)^4 by positivity)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
