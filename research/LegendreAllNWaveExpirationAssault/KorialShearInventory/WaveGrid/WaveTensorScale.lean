import WaveTensorPrice
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave Park01Legendre942 LegendreCubeLPFGeode
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t R c m : ℕ}

def waveExactRadius (n : ℕ) :=
  ((scanTop n 2).sqrt / (scanY n 2+1) + 1 - scanY n 2) / 2

theorem wave_exact_radius_bound (n : ℕ) :
    (scanTop n 2).sqrt ≤ (scanY n 2+1)*(scanY n 2+1+2*waveExactRadius n) := by
  let y := scanY n 2
  let D := (scanTop n 2).sqrt
  let K := D/(y+1)
  have h : K ≤ y + 2*waveExactRadius n := by
    have hh := Nat.mod_add_div (K+1-y) 2
    change K ≤ y + 2*((K+1-y)/2)
    linarith only [hh,Nat.mod_lt (K+1-y) (by norm_num : 0 < 2),show K+1 ≤ K+1-y+y from le_tsub_add]
  have hh : D < (K+1)*(y+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos y)).mp (Nat.lt_succ_self K)
  rw [mul_comm] at hh
  exact hh.le.trans (Nat.mul_le_mul_left (y+1) (by linarith))

def waveThreeQuarter (m : ℕ) : ℚ := (m^3).sqrt.sqrt

noncomputable def waveScalePrice (D : Finset ℕ) (w : ℕ → ℚ) :=
  ∑ m ∈ (cap2LcmImage D).erase 1, |lambda2Weight D m| * w m / m

theorem wave_scale_positive (hm : 0 < m) : 0 < waveThreeQuarter m := by
  unfold waveThreeQuarter
  exact Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (pow_pos hm _)))

theorem wave_scale_charge {w : ℕ → ℚ} {K : ℚ}
    (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (hc : 1 ≤ c)
    (h : ∀ m ∈ (cap2LcmImage (cap2SetSelbergSupport n c)).erase 1,
      |(waveTensorRead n t (waveExactRadius n) m : ℚ)| ≤ K * w m) :
    cap2GroupedTri n t (cap2SetSelbergSupport n c) ≤
      K * waveScalePrice (cap2SetSelbergSupport n c) w := by
  let D := cap2SetSelbergSupport n c
  have h1 : 1 ∈ D := (cap2Set_quadSupport n c hc).unit
  have hL : 1 ∈ cap2LcmImage D := mem_image.mpr
    ⟨(1,1),mem_product.mpr ⟨h1,h1⟩,by simp⟩
  have hu : waveTensorRead n t (waveExactRadius n) 1 = 0 := by
    have he := wave_tensor_count hn ht (wave_exact_radius_bound n) (c := c) hL
    simpa [cap2DivCount,cap2Card] using he
  rw [← wave_tensor_price hn ht (wave_exact_radius_bound n) c]
  unfold waveTensorCost waveScalePrice
  dsimp only
  rw [← sum_erase_add _ _ hL,hu]
  simp only [Int.cast_zero,zero_div,mul_zero,abs_zero,add_zero,mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hm0 : 0 ≤ (m:ℚ) := Nat.cast_nonneg _
  rw [abs_mul,abs_div,abs_of_nonneg hm0,← mul_div_assoc,← mul_div_assoc,
    mul_left_comm K]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h m hm) (abs_nonneg _)) hm0

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
