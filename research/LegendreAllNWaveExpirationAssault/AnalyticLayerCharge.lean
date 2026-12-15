import AnalyticBankBaseline
import AnalyticLayerDensity
import AnalyticLayerSchedule
import AnalyticBandGrid
import AnalyticCenteredRead
import LayeredBank
import BandSchedule
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem band_allowance {i N b : ℕ} (hb : 1 ≤ b)
    (hh : Nat.log 2 N+1 ≤ 2048*layerWeight i*(b+b)) :
    48*(N:ℝ)^2*(Nat.log 2 N+1) ≤ (b+2:ℝ)*layerCharge N i := by
  have h : (Nat.log 2 N:ℝ)+1 ≤ 2048*layerWeight i*(b+b:ℝ) := by exact_mod_cast hh
  have hs := mul_le_mul_of_nonneg_left h (sq_nonneg (N:ℝ))
  have ht : (0:ℝ) ≤ layerWeight i*(N:ℝ)^2 := by positivity
  have hu := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ b by exact_mod_cast hb) ht
  unfold layerCharge
  linarith only [hs,hu,ht]

theorem band_common_cost {N i b : ℕ} (hb : 1 ≤ b) (hn : 2 ≤ N)
    (hh : Nat.log 2 N+1 ≤ 2048*layerWeight i*(b+b)) :
    |unitShare (2^b)*centeredPulse N 1| ≤ layerCharge N i := by
  obtain ⟨hp,hu⟩ := unit_share_bounds b
  have h := mul_le_mul hu (unmasked_center_bound hn) (abs_nonneg _) (by norm_num)
  rw [abs_mul,abs_of_nonneg hp]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<b+2 by positivity)
  linarith only [h,band_allowance hb hh]

theorem band_grid_cost {N i b d : ℕ} (hb : 1 ≤ b) (hn : 2^b ≤ N)
    (hh : Nat.log 2 N+1 ≤ 2048*layerWeight i*(b+b))
    (hd : 1 ≤ d) (hc : d.Coprime (primorialUpTo (2^b))) :
    (d:ℝ)*gridFunctional N (waveGate (2^b) d) ≤ layerCharge N i := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<b+2 by positivity)
  linarith only [packed_grid_cost hn hd hc,band_allowance hb hh,
    show 0 ≤ (N:ℝ)^2*(Nat.log 2 N+1) by positivity]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
