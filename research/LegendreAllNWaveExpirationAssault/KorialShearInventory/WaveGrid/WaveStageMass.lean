import WaveRootMass
import WaveUnitPromotion
import WaveTensorScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LegendreHeadCapAndAdaptiveGeode LegendreQuadMajorantAndSqfreeDepth
variable {n c r : ℕ}

theorem wave_support_pulse (h : r ∈ cap2SetSelbergSupport n c) :
    r ∈ waveUnits (genPrimorial n) c ∧ (r = 1 ∨ genPrimeAt (n+1) ≤ r) := by
  obtain ⟨hi,_,hp⟩ := mem_filter.mp h
  have hr : r ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hi).1
  have hs (p : ℕ) (pp : p.Prime) (hd : p ∣ r) :=
    (hp p (Nat.mem_primeFactors.mpr ⟨pp,hd,hr⟩)).1
  refine ⟨mem_filter.mpr ⟨hi,Nat.coprime_of_dvd fun p pp hd he => ?_⟩,?_⟩
  · exact (hs p pp hd).not_ge (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ pp).mp he)
  · by_cases h1 : r = 1
    · exact Or.inl h1
    have hf := Nat.minFac_prime h1
    have hl : genPrimeAt (n+1) ≤ r.minFac := le_of_not_gt fun hlt =>
      (genPrimeAt_and_genPrimorial_spec n).2.2.2.2.2 _ (hs _ hf (Nat.minFac_dvd r)) hlt hf
    exact Or.inr (hl.trans (Nat.minFac_le (Nat.pos_of_ne_zero hr)))

theorem wave_stage_mass (hn : 3 ≤ n) (hc : 1 ≤ c) :
    waveScalePrice (cap2SetSelbergSupport n c) (fun m => m.sqrt) + 1 ≤
      c * (1+1/(((genPrimeAt (n+1)).sqrt:ℚ)-1)) ∧
    waveScalePrice (cap2SetSelbergSupport n c) (fun m => m.sqrt) + 1 ≤ (3:ℚ)/2*c := by
  have hw : 6 ∣ genPrimorial n :=
    (show 6 ∣ genPrimorial 1 from dvd_of_eq rfl).trans (earlier_mark_dvd (by linarith))
  have hq : 3 ≤ (genPrimeAt (n+1)).sqrt := Nat.le_sqrt.mpr
    ((show 3*3 ≤ genPrimeAt 4 from Nat.le_of_ble_eq_true rfl).trans
      (genPrimeAt_strictMono.monotone (Nat.succ_le_succ hn)))
  have he := wave_root_mass (cap2Set_quadSupport n c hc) hw
    (fun _ h => (wave_support_pulse h).1) (lt_of_lt_of_le (by norm_num : 1 < 3) hq)
    (fun _ h => Nat.sqrt_le_sqrt ((wave_support_pulse (mem_erase.mp h).2).2.resolve_left
      (mem_erase.mp h).1))
  refine ⟨he,he.trans ?_⟩
  rw [mul_comm ((3:ℚ)/2)]
  have hs : (3:ℚ) ≤ (genPrimeAt (n+1)).sqrt := by exact_mod_cast hq
  have hb := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 2)
    (show (2:ℚ) ≤ ((genPrimeAt (n+1)).sqrt:ℚ)-1 by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith only [hb]) (Nat.cast_nonneg _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
