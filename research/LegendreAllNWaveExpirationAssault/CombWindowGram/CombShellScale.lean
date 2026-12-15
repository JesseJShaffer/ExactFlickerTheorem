import CombRead
import TickCombEnergy
import TickTent
import EvenLabelEnergy
import WindowMoment
import LabelTicks
import LiftedColumns
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
variable {N k b H : ℕ}

theorem comb_shell_card (hk : 2^k ≤ b) :
    ((k:ℤ)+2)^2*(headRows N b).card ≤ 4*((k:ℤ)+2)*N+16*(2^k:ℤ)^2 := by
  let A := headRows N b
  have hu : Set.InjOn (fun x : ℕ => x) ↑A := fun _ _ _ _ h => h
  have hm : ∀ x ∈ A, x ∈ Ioc (N*N) (N*N+2*N) := fun _ hx => (mem_filter.mp hx).1
  have he := octave_read (f:=fun _ => (1:ℤ)) (Nat.le_add_right ..) hu hm
    (fun _ hx p hp hd => hk.trans_lt (above_bank_iff.mp (mem_filter.mp hx).2 p hp hd))
  simp only [sum_const,one_pow,nsmul_eq_mul,mul_one] at he
  change ((k:ℤ)+2)^2*A.card ≤ _
  rcases A.eq_empty_or_nonempty with ha|ha
  · rw [ha,card_empty,Nat.cast_zero,mul_zero]
    positivity
  push_cast at he
  apply le_of_mul_le_mul_right _ (show 0 < (A.card:ℤ) by exact_mod_cast card_pos.mpr ha)
  linarith only [he]

theorem octave_shell_card (hk : 2^k ≤ N.sqrt) :
    ((k:ℤ)+2)^2*(headRows N N.sqrt).card ≤ (4*((k:ℤ)+2)+16)*N := by
  have h : (2^k:ℤ)^2 ≤ N := by exact_mod_cast (show (2^k)^2 ≤ N by
    rw [sq]; exact Nat.le_sqrt.mp hk)
  linarith only [comb_shell_card (N:=N) hk,h]

theorem comb_local_pressure (hn : 64 ≤ N) (h2 : 2 ≤ b) (hk : 2^k ≤ b)
    (hh : H ≤ N.sqrt+1) (hd : (2^k)^2 ≤ H) :
    ((k:ℤ)+2)^2*earlyMoment N b ≤
      ((N:ℤ)+H*gridRoot N)*(4*((k:ℤ)+2)+16)*tickDiagonal N (contacts N b) := by
  have hh0 : 0 < H := lt_of_lt_of_le (by positivity) hd
  have he := short_window_bound hn (b:=b) h2 hh
  have hs := tick_comb_energy hn h2 hh hk
  have hd' : (2^k:ℤ)^2 ≤ H := by exact_mod_cast hd
  have hl := mul_le_mul_of_nonneg_left he (sq_nonneg ((k:ℤ)+2))
  have ht : 0 ≤ tickDiagonal N (contacts N b) := sum_nonneg fun _ _ => sq_nonneg _
  have hc := mul_le_mul_of_nonneg_left (show ((k:ℤ)+2)^2 * tickEnergy N H (contacts N b) ≤
      (4*((k:ℤ)+2)+16)*H^2*tickDiagonal N (contacts N b) by
        linarith only [hs,mul_le_mul_of_nonneg_right hd' (mul_nonneg (Int.natCast_nonneg H) ht)])
    (show 0 ≤ (N:ℤ)+H*gridRoot N by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℤ)^2 by positivity)
  linarith only [hl,hc]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
