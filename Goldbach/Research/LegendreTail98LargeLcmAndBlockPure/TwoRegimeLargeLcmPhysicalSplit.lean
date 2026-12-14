import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.SquarefreeTailDepthAndFiberMultiplicity
import Goldbach.Research.LegendreCubeLPFGeode.Gem07cEvenGeodeMajorant
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.JhObstruction.JhM6Frontier
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreTail98LargeLcmAndBlockPure

open Park01Legendre942 Finset FirstWave LegendreCubeLPFGeode LegendreHeadCapAndAdaptiveGeode
open LegendreQuadMajorantAndSqfreeDepth PrimePulseGenerator.RecursivePrimeWaveBankPromotion

noncomputable section

def cap2ZeroFiber (n t m : ℕ) : Finset ℕ :=
  (Ico (t*genPrimorial n) ((t+2)*genPrimorial n)).filter
    fun x => m ∣ x ∧ x.Coprime (genPrimorial n)

def cap2SmallLcmErr (n t : ℕ) (D : Finset ℕ) : ℚ :=
  ∑ m ∈ (cap2LcmImage D).filter (fun m => m ≤ scanY n 2), lambda2Weight D m * cap2Err n t m

def cap2LargeLcmErr (n t : ℕ) (D : Finset ℕ) : ℚ :=
  ∑ m ∈ (cap2LcmImage D).filter (fun m => scanY n 2 < m), lambda2Weight D m * cap2Err n t m

/-- Bound the uncentered positive part on the large side only. -/
def largeCharge (n t m : ℕ) :=
  if (scanY n 2 + 1)^2 ≤ m then 0 else (cap2ZeroFiber n t m).card

def largeLcmUpper (n t : ℕ) (D : Finset ℕ) : ℚ :=
  ∑ m ∈ (cap2LcmImage D).filter (fun m => scanY n 2 < m),
    (max (lambda2Weight D m) 0 * (largeCharge n t m : ℚ) -
      lambda2Weight D m * ((cap2Card n t : ℚ) / m))

theorem cap2_signed_split (n t : ℕ) (D : Finset ℕ) :
    cap2CoherentErr n t D = cap2SmallLcmErr n t D + cap2LargeLcmErr n t D := by
  rw [cap2CoherentErr_eq_lcm_grouped]
  have h := sum_filter_add_sum_filter_not (cap2LcmImage D)
    (fun m => m ≤ scanY n 2) (fun m => lambda2Weight D m * cap2Err n t m)
  have he : ((cap2LcmImage D).filter fun m => ¬ m ≤ scanY n 2) =
      ((cap2LcmImage D).filter fun m => scanY n 2 < m) :=
    filter_congr fun _ _ => not_le
  rw [he] at h
  exact h.symm

variable {n t cut m : ℕ}

theorem cap2DivCount_vanish (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2)
    (hm : (scanY n 2 + 1)^2 ≤ m) : cap2DivCount n t m = 0 := by
  have hu := (mem_Icc.mp (mem_filter.mp ht).1).2
  have hc := (scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t hu
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  rintro ⟨a,⟨p,b⟩⟩ hv
  obtain ⟨hx,hd⟩ := mem_filter.mp hv
  obtain ⟨hb,_,_,hl⟩ := cap_bounds hc hx
  exact (hl.trans_le hm).not_ge (Nat.le_of_dvd (lt_of_lt_of_le (by norm_num) hb) hd)

theorem beyond_square_center (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (D : Finset ℕ)
    (hm : (scanY n 2 + 1)^2 ≤ m) :
    lambda2Weight D m * cap2Err n t m = -(lambda2Weight D m * ((cap2Card n t : ℚ) / m)) := by
  rw [cap2Err,cap2DivCount_vanish hn ht hm,Nat.cast_zero,zero_sub,mul_neg]

theorem cap2_dual_charge (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (m : ℕ) :
    cap2DivCount n t m ≤ 2 * (cap2ZeroFiber n t m).card := by
  have hu := (mem_Icc.mp (mem_filter.mp ht).1).2
  have hc := (scan_head_admissible (scan_head_cap_unconditional_all_n_ge_2 n hn)).2.2 t hu
  have hb := scan_covers_base hn (by norm_num : 1 ≤ (2:ℕ))
  have hw := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  have hz := scan_cube hu
  rw [← pow_two,← pow_succ] at hz
  refine cap2set_div_count_le_two_mul_zero_fiber (q := genPrimeAt (n+1)) hw ?_ hz hc m
  exact fun s hp h => ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 s hp |>.mp h).trans hb

theorem cap2_large_charge (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n cut)) (hy : scanY n 2 < m) :
    cap2DivCount n t m ≤ largeCharge n t m := by
  unfold largeCharge
  split
  · next h => exact le_of_eq (cap2DivCount_vanish hn ht h)
  · obtain ⟨⟨d,e⟩,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hd,he⟩ := mem_product.mp hd
    exact generated_large_lcm_single_charge hn ht hd he hy

theorem cap2_large_weighted_upper (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (cut : ℕ) :
    let D := cap2SetSelbergSupport n cut
    cap2LargeLcmErr n t D ≤ largeLcmUpper n t D := by
  intro D
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hi,hy⟩ := mem_filter.mp hm
  rw [cap2Err,mul_sub]
  have h := (Nat.cast_le (α := ℚ)).mpr (cap2_large_charge hn ht hi hy)
  exact sub_le_sub (mul_le_mul (le_max_left _ _) h (Nat.cast_nonneg _) (le_max_right _ _)) le_rfl

/-- The cutoff square kills the physical count only. The rational center survives. -/
theorem cap2CoherentErr_two_regime_split_and_large_lcm_bound
    (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (cut : ℕ) :
    let D := cap2SetSelbergSupport n cut
    cap2CoherentErr n t D = cap2SmallLcmErr n t D + cap2LargeLcmErr n t D ∧
    (∀ m ≤ scanY n 2, cap2DivCount n t m ≤ 2 * (cap2ZeroFiber n t m).card) ∧
    (∀ m ∈ cap2LcmImage D, scanY n 2 < m →
      cap2DivCount n t m ≤ (cap2ZeroFiber n t m).card) ∧
    (∀ m ≥ (scanY n 2 + 1)^2, cap2DivCount n t m = 0) ∧
    cap2LargeLcmErr n t D ≤ largeLcmUpper n t D := by
  intro D
  refine ⟨cap2_signed_split n t D,fun m _ => cap2_dual_charge hn ht m,
    fun m hi hy => (cap2_large_charge hn ht hi hy).trans ?_,
    fun _ h => cap2DivCount_vanish hn ht h,cap2_large_weighted_upper hn ht cut⟩
  unfold largeCharge
  split
  · exact Nat.zero_le _
  · exact le_rfl

end
end ExactFlickerTheorem.Research.LegendreTail98LargeLcmAndBlockPure
