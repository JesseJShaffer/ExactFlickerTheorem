import SupplyScale
import WavePrefixRatio
import ContactSplit
import SignedPolarity
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open Park01Legendre942

theorem prefix_linear_loss (hn : 32768 ≤ n) :
    genPrimorial n ≤ (genPrimorial n).totient*(n+2) := by
  refine (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp ?_
  refine (wave_prefix_ratio (by linarith : 2 ≤ n)).trans ?_
  rw [mul_pow,mul_comm]
  apply Nat.mul_le_mul_left
  calc
    53*(n-1) ≤ (n+2)*(n+2) := Nat.mul_le_mul (by linarith) ((Nat.sub_le n 1).trans (Nat.le_add_right _ _))
    _ ≤ (n+2)^3 := by rw [pow_succ',sq]; nlinarith only [Nat.zero_le (n*n*n),Nat.zero_le (n*n),Nat.zero_le n]

theorem inner_rounding (hn : 32768 ≤ n) :
    (2:ℚ)^(n+1)*(scanY n 2:ℚ)^2 ≤ (genPrimorial n).totient/1000 := by
  rw [le_div_iff₀ (by norm_num)]
  suffices h : 2^(n+1)*(scanY n 2)^2*1000 ≤ (genPrimorial n).totient by exact_mod_cast h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n+2 by positivity)
  refine le_trans ?_ ((unit_scale_bound hn le_rfl).trans (prefix_linear_loss hn))
  rw [mul_assoc _ 1000 _]
  apply Nat.mul_le_mul_left
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ ((show 1000 ≤ (n+2) by linarith).trans
    (Nat.le_self_pow (by norm_num : 2 ≠ 0) _))

theorem inner_contacts_paid (hn : 32768 ≤ n) (ht : t ∈ freshGaps n 2)
    (hr : innerRate n ≤ 1387/2000) :
    (∑ p ∈ innerLabels n t, (contactCard n t p : ℚ)) ≤
      (347/500)*(2*((genPrimorial n).totient:ℚ)) := by
  have h := inner_contact_upper (show 3 ≤ n by linarith) ht
  linarith only [h,inner_rounding hn,mul_le_mul_of_nonneg_left hr
    (show 0 ≤ 2*((genPrimorial n).totient:ℚ) by positivity)]

theorem outer_contacts_only (hn : 32768 ≤ n) (ht : t ∈ freshGaps n 2)
    (hr : innerRate n ≤ 1387/2000) :
    (153/500)*(2*((genPrimorial n).totient:ℚ)) - outerContacts n t ≤ -(sourceSum n t:ℚ) := by
  linarith only [source_split ht, inner_contacts_paid hn ht hr]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
