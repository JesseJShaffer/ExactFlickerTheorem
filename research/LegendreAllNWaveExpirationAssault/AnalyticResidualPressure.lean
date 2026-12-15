import AnalyticEntireBand
import CrossingRulerThreshold
import PrefixColumns
import BandTransferScale
import RankedTurnPressure
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open FirstWave

theorem phase_factor_removal {N : ℕ} (hl : 181760 ≤ Nat.log 2 N) :
    400*|cutExcess N N-cutExcess N (N/phaseFactor N)| ≤ (N:ℤ)^2 := by
  obtain ⟨hf,hh,e,he,hs⟩ := phase_factor_room hl
  have hp : (0:ℤ) < phaseFactor N := by exact_mod_cast (by linarith : 0 < phaseFactor N)
  have hh' : 117600000*((Nat.log 2 N:ℤ)+2)^2 ≤ phaseFactor N := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [full_band_removal hf he hs,mul_le_mul_of_nonneg_right hh' (sq_nonneg (N:ℤ))]

/-- A missing shell would force pressure entirely on the indicated short cofactors.
The rank cutoff applies to the generator term, retaining the full reference. -/
theorem joint_rank_phase_pressure {N : ℕ} (hl : 181760 ≤ Nat.log 2 N)
    (hs : ¬ ShellPrime N) :
    2197*(N:ℤ)^2 < 600*rankFront N (N/phaseFactor N) (rankLimit N) := by
  have hn := (block_floor (le_trans (by norm_num : 1020 ≤ 181760) hl)).2.2
  have hc := (mul_le_mul_of_nonneg_left (le_abs_self _)
    (by norm_num : (0:ℤ) ≤ 400)).trans (phase_factor_removal hl)
  have hr := rank_front_consumption ((by norm_num : 2 ≤ 16*262144^33).trans hn)
    (Nat.div_le_self N (phaseFactor N))
  linarith only [hr,hc,full_pressure hn hs]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
