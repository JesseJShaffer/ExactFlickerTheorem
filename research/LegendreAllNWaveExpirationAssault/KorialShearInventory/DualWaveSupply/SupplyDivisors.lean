import WaveUnitPromotion
import WaveTerminalMass
import WaveCommonRung
import WaveStageMass
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n c r : ℕ}

theorem divisors_unit_read (n c : ℕ) (hr : 0 < r) :
    (∑ d ∈ (cap2SetSelbergSupport n c).filter (r ∣ ·), 1/(d:ℚ)) ≤
      waveH (genPrimorial n) c / r := by
  let U := waveUnits (genPrimorial n) c
  have hs : (cap2SetSelbergSupport n c).filter (r ∣ ·) ⊆ U.image (fun j => r*j) := by
    intro i hi
    obtain ⟨hd,j,rfl⟩ := mem_filter.mp hi
    obtain ⟨hb,hp⟩ := mem_filter.mp (wave_support_pulse hd).1
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    have hj : 0 < j := Nat.pos_of_ne_zero fun e => by simp [e] at hl
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,(Nat.le_mul_of_pos_left _ hr).trans hu⟩,
      (Nat.coprime_mul_iff_left.mp hp).2⟩,rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans_eq ?_
  rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hr he),waveH,div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.cast_mul, one_div, mul_inv, mul_comm]

/-- A uniform comparison with the harmonic mass of the same unit slots. -/
theorem divisors_unit_upper (hn : 3 ≤ n) (hc : 1 ≤ c) :
    totalG (cap2SetSelbergSupport n c) idQ ≤
      waveH (genPrimorial n) c * (1+1/(((genPrimeAt (n+1)).sqrt:ℚ)-1)) := by
  let D := cap2SetSelbergSupport n c
  let H := waveH (genPrimorial n) c
  have hH : 0 ≤ H := le_trans zero_le_one (waveH_one _ hc)
  have hs := cap2Set_quadSupport n c hc
  have hw : 6 ∣ genPrimorial n := (show 6 ∣ genPrimorial 1 from dvd_of_eq rfl).trans
    (LegendreHeadCapAndAdaptiveGeode.earlier_mark_dvd (by linarith))
  have hk : 1 < (genPrimeAt (n+1)).sqrt :=
    (by norm_num : 1 < 2).trans_le (Nat.le_sqrt.mpr (by
      exact (show 2*2 ≤ n+1 by linarith).trans (genPrimeAt_strictMono.id_le _)))
  have he := wave_common_mass hw (fun _ h => (wave_support_pulse h).1) hs.unit hk
    (fun _ h => Nat.sqrt_le_sqrt ((wave_support_pulse (mem_erase.mp h).2).2.resolve_left
      (mem_erase.mp h).1))
  calc
    _ = ∑ d ∈ D, ∑ r ∈ D, if r ∣ d then (1:ℚ)/r.totient * (1/d) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [kernelG_id_eq_totient]
      exact wave_terminal_divisors hs hi
    _ ≤ H * ∑ r ∈ D, (1:ℚ)/(r*r.sqrt) := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun r hr => ?_
      rw [← sum_filter,← mul_sum]
      have hp := support_pos hs hr
      have hu : (r.sqrt:ℚ) ≤ (r.totient:ℚ) := Nat.cast_le.mpr (wave_support_totient hr)
      have hf : 0 < (r.sqrt:ℚ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hp)
      refine (mul_le_mul (one_div_le_one_div_of_le hf hu)
        (divisors_unit_read n c hp) (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
      rw [div_mul_div_comm,one_mul,mul_comm (r.sqrt:ℚ),mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left he hH

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
