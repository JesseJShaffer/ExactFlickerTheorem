import TreeInteractions
import ScaleCountercase
import DyadicLoss
import Goldbach.Research.JhObstruction.JhMarkRelay
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem four_threshold {N : ℕ} (hn : 2^128 ≤ N) (hd : ¬ShellPrime N) :
    let d := shiftLevels N
    ((N:ℤ)*shiftLength N d)^4 < 3*(d:ℤ)^3*treeFour N d := by
  intro d
  have h := fourth_required (show 2^25 ≤ N by linarith) hd
  have hb := mul_le_mul_of_nonneg_left (scale_split (show 2 ≤ N by linarith) d)
    (by positivity : (0:ℤ) ≤ (d:ℤ)^3)
  have he : 15*(N:ℤ) ≤ 16*((N:ℤ)-19) := by linarith
  have ht := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right he (Int.natCast_nonneg (shiftLength N d))) 4
  have hh : 0 ≤ ((N:ℤ)*shiftLength N d)^4 := by positivity
  have hw := tree_repeat_payment hn
  change 64*(d:ℤ)^3*((d:ℤ)*2^d*repeatCost N d) ≤ _ at hw
  change (((N:ℤ)-19)*shiftLength N d)^4 < (d:ℤ)^3*_ at h
  linarith only [h,hb,ht,hw,hh]

theorem four_discount {N : ℕ} (hn : 2^128 ≤ N)
    (hp : ∀ x : ℕ, N*N ≤ x → 2^(36*x/25) ≤ primorialUpTo x) (hd : ¬ShellPrime N) :
    let d := shiftLevels N
    300*((N:ℤ)*shiftLength N d)^4 < (d:ℤ)^3*treeFour N d := by
  intro d
  have h := fourth_discount (show 2^25 ≤ N by linarith) hp hd
  have hb := mul_le_mul_of_nonneg_left (scale_split (show 2 ≤ N by linarith) d)
    (by positivity : (0:ℤ) ≤ (d:ℤ)^3)
  have he : 499*(N:ℤ) ≤ 100*(5*(N:ℤ)-19) := by linarith
  have ht := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right he (Int.natCast_nonneg (shiftLength N d))) 4
  have hh : 0 ≤ ((N:ℤ)*shiftLength N d)^4 := by positivity
  have hw := tree_repeat_payment hn
  change 64*(d:ℤ)^3*((d:ℤ)*2^d*repeatCost N d) ≤ _ at hw
  change ((5*(N:ℤ)-19)*shiftLength N d)^4 < (d:ℤ)^3*_ at h
  linarith only [h,hb,ht,hw,hh]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
