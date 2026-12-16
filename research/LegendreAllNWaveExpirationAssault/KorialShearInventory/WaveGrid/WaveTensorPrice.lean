import WaveTensor
import WaveCapSurface
import WaveGridSplit
import FTDM_Orthogonal_WaveModulator.CosetTensorBridge
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.LegendreCubeLPFGeode.TransposedSingleQuotientLPF
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FTDM_Orthogonal_WaveModulator.CosetTensorBridge
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
open FirstWave Park01Legendre942 LegendreCubeLPFGeode
variable {m n t c R a d b : ℕ}

/-- Move the whole nonconstant tensor to the physical address before summing. -/
theorem wave_tensor_mark (ht : t ∈ freshGaps n 2)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c))
    (h : (⟨a,d,b⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ waveSurface n t R) :
    waveInteraction m (d*a*b) + 1 = if m ∣ b then (m:ℤ) else 0 := by
  obtain ⟨_,hr,hp⟩ := wave_lcm_support hm
  obtain ⟨ha,_,_,hg,_,_,_,_,hb,_⟩ := waveSurface_bounds ht h
  have pa : a.Prime := (mem_filter.mp (mem_sigma.mp h).1).2
  rw [← wave_interaction_exact (pa.pos.trans_le hb) hr]
  unfold waveInteraction
  apply congrArg (· + 1)
  refine sum_congr rfl fun s hs => prod_congr rfl fun p hps => ?_
  have hi := mem_powerset.mp (mem_erase.mp hs).2 hps
  exact wave_tensor_transport ha hg (Nat.prime_of_mem_primeFactors hi) (hp p hi) pa b

def waveTensorRead (n t R m : ℕ) : ℤ :=
  ∑ v ∈ waveSurface n t R, waveInteraction m (v.2.1 * v.1 * v.2.2)

theorem wave_tensor_count (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hr : (scanTop n 2).sqrt ≤ (scanY n 2+1)*(scanY n 2+1+2*R))
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) :
    waveTensorRead n t R m + cap2Card n t = (m:ℤ)*cap2DivCount n t m := by
  let F := waveSurface n t R
  have hF : F = cap2Rows n t := (wave_grid_exact hn ht hr).2
  have he : ∑ v ∈ F, (waveInteraction m (v.2.1*v.1*v.2.2) + 1) =
      ∑ v ∈ F, if m ∣ v.2.2 then (m:ℤ) else 0 := by
    refine sum_congr rfl ?_
    rintro ⟨a,d,b⟩ h
    exact wave_tensor_mark ht hm h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter,sum_const,nsmul_eq_mul,
    mul_comm _ (m:ℤ)] at he
  unfold waveTensorRead cap2Card cap2DivCount
  rw [← hF]
  exact he

noncomputable def waveTensorCost (n t R c : ℕ) : ℚ :=
  let D := cap2SetSelbergSupport n c
  ∑ m ∈ cap2LcmImage D, |lambda2Weight D m * ((waveTensorRead n t R m:ℚ) / m)|

theorem wave_tensor_price (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hr : (scanTop n 2).sqrt ≤ (scanY n 2+1)*(scanY n 2+1+2*R)) (c : ℕ) :
    waveTensorCost n t R c = cap2GroupedTri n t (cap2SetSelbergSupport n c) := by
  refine sum_congr rfl fun m hm => ?_
  have h0 : 0 < (m:ℚ) := Nat.cast_pos.mpr (wave_lcm_support hm).1
  have he : (waveTensorRead n t R m:ℚ) + cap2Card n t = (m:ℚ)*cap2DivCount n t m := by
    exact_mod_cast wave_tensor_count hn ht hr hm
  have ht' : (waveTensorRead n t R m:ℚ)/m = cap2Err n t m := by
    rw [cap2Err,div_eq_iff h0.ne',sub_mul,div_mul_cancel₀ _ h0.ne',mul_comm _ (m:ℚ)]
    exact eq_sub_of_add_eq he
  rw [ht']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
