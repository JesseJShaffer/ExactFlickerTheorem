import LabelCrossingScale
import CrossingPriceBand
import BandTransferScale
import RankedTurnPressure
import PricedCrestTurns
import OwnerTurnoverRead
import PrefixColumns
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open FirstWave

def crossingTail (N : ℕ) := paidChunk crestSign (crossingPrice (crossingCut N))
  N (N/turnScale N+1) (N-N/turnScale N)

theorem crossing_consumption {N : ℕ} (hl : 1020 ≤ Nat.log 2 N) :
    400*|2*(cutExcess N N - cutExcess N (N/turnScale N)) - crossingTail N| ≤
    (N:ℤ)^2 := by
  obtain ⟨hb,ht,hc⟩ := crossing_cut_controls hl
  have ht' : 0 < (turnScale N:ℤ) := by
    unfold turnScale
    positivity
  have hc' : 400*(1720*(crossingCut N:ℤ)*(Nat.log 2 N+1)+1218) ≤ turnScale N := by
    exact_mod_cast hc
  obtain ⟨ha,hh⟩ := short_cut_edges hl
  have h := crossing_price_transfer hb ht (block_floor hl).1 ha hh (Nat.div_le_self ..)
  unfold crossingTail
  apply le_of_mul_le_mul_left _ ht'
  linarith only [h,mul_le_mul_of_nonneg_right hc' (sq_nonneg (N:ℤ))]

theorem rank_crossing_pressure {N : ℕ} (hl : 1020 ≤ Nat.log 2 N) (hs : ¬ ShellPrime N) :
    8791*(N:ℤ)^2 < 1200*(2*rankFront N (N/turnScale N) (rankLimit N) + crossingTail N) := by
  have hn := (block_floor hl).2.2
  have hp := full_pressure hn hs
  have hf := rank_front_consumption (le_trans (by norm_num : 2 ≤ 16*262144^33) hn)
    (Nat.div_le_self N (turnScale N))
  have he := (mul_le_mul_of_nonneg_left (le_abs_self _)
    (by norm_num : (0:ℤ) ≤ 400)).trans (crossing_consumption hl)
  linarith only [hp,hf,he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
