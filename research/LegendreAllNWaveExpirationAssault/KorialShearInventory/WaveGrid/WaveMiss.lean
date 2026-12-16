import WaveTailFloor
import WaveGridSplit
import WaveTensorScale
import WaveTensorMass
import WaveTensorPrice
import WaveTensor
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n m t c R : ℕ}

theorem wave_lcm_cut (hm : m ∈ (cap2LcmImage (cap2SetSelbergSupport n c)).erase 1) :
    genPrimeAt (n+1) ≤ m ∧ m ≤ c^2 := by
  have hh := (mem_erase.mp hm).2
  have hm0 := (wave_lcm_support hh).1
  obtain ⟨⟨d,e⟩,h,he⟩ := mem_image.mp hh
  obtain ⟨hd,hs⟩ := mem_product.mp h
  have hp := Nat.minFac_prime (mem_erase.mp hm).1
  have dv : m ∣ d*e := he ▸ Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d)
  have hdl := mem_Icc.mp (mem_filter.mp hd).1
  have hel := mem_Icc.mp (mem_filter.mp hs).1
  have hl : genPrimeAt n < m.minFac := by
    rcases hp.dvd_mul.mp ((Nat.minFac_dvd m).trans dv) with h|h
    · exact ((mem_filter.mp hd).2.2 _ (Nat.mem_primeFactors.mpr ⟨hp,h,Nat.ne_of_gt hdl.1⟩)).1
    · exact ((mem_filter.mp hs).2.2 _ (Nat.mem_primeFactors.mpr ⟨hp,h,Nat.ne_of_gt hel.1⟩)).1
  have hq := le_of_not_gt (fun hh => (genPrimeAt_and_genPrimorial_spec n).2.2.2.2.2 _ hl hh hp)
  exact ⟨hq.trans (Nat.minFac_le hm0), (Nat.le_of_dvd (Nat.mul_pos hdl.1 hel.1) dv).trans
    (by rw [pow_two]; exact Nat.mul_le_mul hdl.2 hel.2)⟩

/-- The same start must fail every permitted choice, including every choice
    of conductor scale. The excess witness may depend on the choice. -/
theorem wave_miss (hn : 3 ≤ n) (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      (∀ R, ¬ WaveGridRoom n t R) ∧
      ∀ R c, c ∈ Icc 1 (scanY n 2) → ∀ (K : ℚ) (w : ℕ → ℚ),
        waveDC n t c + K * waveScalePrice (cap2SetSelbergSupport n c) w <
          (waveBase n t).card - ((waveOuter n t R).card:ℚ) →
        ∃ m ∈ (cap2LcmImage (cap2SetSelbergSupport n c)).erase 1,
          (genPrimeAt (n+1) ≤ m ∧ m ≤ c^2) ∧
          K * w m < |(waveTensorRead n t (waveExactRadius n) m:ℚ)| := by
  have h := mt (wave_grid_tail99 hn) hf
  push Not at h
  obtain ⟨t,ht,hm,h⟩ := h
  refine ⟨t,ht,hm,fun r => (h r).1,?_⟩
  intro r k hk K w hK
  by_contra! hbad
  have he := wave_scale_charge (K := K) (w := w) hn ht (mem_Icc.mp hk).1
    (fun i hi => hbad i hi (wave_lcm_cut hi))
  apply (h r).2
  refine ⟨k,hk,?_⟩
  rw [wave_tensor_price hn ht (wave_exact_radius_bound n)]
  exact (add_le_add le_rfl he).trans_lt hK

/-- A sufficient cap with the grouped coefficients eliminated entirely. -/
theorem wave_uniform_envelope (hn : 3 ≤ n)
    (h : ∀ t ∈ freshGaps n 2, dualTrough n t → ∃ R,
      WaveGridRoom n t R ∨ ∃ c ∈ Icc 1 (scanY n 2), ∃ B : ℚ, 0 ≤ B ∧
       waveDC n t c + B*((totalG (cap2SetSelbergSupport n c) idQ)^3-1) <
         (waveBase n t).card - ((waveOuter n t R).card:ℚ) ∧
       ∀ m ∈ (cap2LcmImage (cap2SetSelbergSupport n c)).erase 1,
         |(waveTensorRead n t (waveExactRadius n) m:ℚ)| ≤ B) :
    Tail99BlockPureFloor n := by
  by_contra hh
  obtain ⟨t,ht,hm,hg,he⟩ := wave_miss hn hh
  obtain ⟨r,h1⟩ := h t ht hm
  obtain ⟨c,hc,B,hB,hprice,hrow⟩ := h1.resolve_left (hg r)
  have hh' := wave_group_charge (w := fun _ => 1)
    (cap2Set_quadSupport n c (mem_Icc.mp hc).1) zero_le_one (fun _ _ => le_rfl)
  rw [one_mul] at hh'
  have hs := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh' hB)).trans_lt hprice
  obtain ⟨m,hi,_,hx⟩ := he r c hc B (fun _ => 1) hs
  exact (hrow m hi).not_gt (by simpa only [mul_one] using hx)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
