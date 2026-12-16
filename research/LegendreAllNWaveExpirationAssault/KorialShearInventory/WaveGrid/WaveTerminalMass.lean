import WaveTerminalPacking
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
variable {n c d : ℕ}

theorem wave_support_totient (hd : d ∈ cap2SetSelbergSupport n c) : d.sqrt ≤ d.totient := by
  obtain ⟨hi,hp,hs⟩ := mem_filter.mp hd
  have ht : d.totient = ∏ p ∈ d.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,hp,Nat.div_self (mem_Icc.mp hi).1,one_mul]
  have he : d ≤ d.totient^2 := by
    rw [ht,← prod_pow]
    refine hp.ge.trans (prod_le_prod ?_)
    intro p h
    have hh := (genPrimeAt_prime _).two_le.trans_lt (hs p h).1
    have hl : 2 ≤ p-1 := by exact Nat.le_sub_one_of_lt hh
    rw [pow_two]
    linarith only [Nat.mul_le_mul_right (p-1) hl,Nat.sub_add_cancel (le_trans (by norm_num : 1 ≤ 2) hh.le),hh]
  exact (Nat.sqrt_le_sqrt he).trans_eq (Nat.sqrt_eq' _)

/-- Keep every reciprocal divisor of the squarefree label. -/
theorem wave_terminal_divisors {D : Finset ℕ} (hs : QuadSupport D idQ) (hd : d ∈ D) :
    (1:ℚ)/d.totient =
      ∑ r ∈ D, if r ∣ d then (1:ℚ)/r.totient * (1/d) else 0 := by
  have hd0 := support_pos hs hd
  have hdiv : D.filter (· ∣ d) = d.divisors := by
    ext r
    simp only [mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hd0.ne'⟩,fun h => ⟨hs.closed h.1 hd,h.1⟩⟩
  rw [← sum_filter,hdiv]
  have hf : 0 < (d.totient:ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd0)
  have hx : 0 < (d:ℚ) := Nat.cast_pos.mpr hd0
  apply mul_right_cancel₀ (mul_pos hf hx).ne'
  rw [← mul_assoc,one_div_mul_cancel hf.ne',one_mul,sum_mul]
  have eq := (Nat.sum_div_divisors d Nat.totient).trans (Nat.sum_totient _)
  conv_lhs => rw [← eq,Nat.cast_sum]
  refine sum_congr rfl fun r hr => ?_
  have hv := (Nat.mem_divisors.mp hr).1
  have hp : 0 < (r.totient:ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hv hd0))
  have ht : (d.totient:ℚ) = r.totient*((d/r).totient:ℚ) := by
    have he := Nat.coprime_of_squarefree_mul (show Squarefree (r*(d/r)) by
      rw [Nat.mul_div_cancel' hv]
      exact hs.free _ hd)
    exact_mod_cast (show d.totient = r.totient*(d/r).totient from
      (congrArg Nat.totient (Nat.mul_div_cancel' hv)).symm.trans (Nat.totient_mul he))
  rw [ht]
  field_simp

theorem wave_terminal_mass (hn : 3 ≤ n) (hc : 1 ≤ c) :
    totalG (waveTerminal n c) idQ ≤ 2*(1+1/(((genPrimeAt (n+1)).sqrt:ℚ)-1)) := by
  let D := cap2SetSelbergSupport n c
  let T := waveTerminal n c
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
    _ = ∑ d ∈ T, ∑ r ∈ D, if r ∣ d then (1:ℚ)/r.totient * (1/d) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [kernelG_id_eq_totient]
      exact wave_terminal_divisors hs (mem_filter.mp hi).1
    _ ≤ 2 * ∑ r ∈ D, (1:ℚ)/(r*r.sqrt) := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun r hr => ?_
      rw [← sum_filter,← mul_sum]
      have hp := support_pos hs hr
      have hu : (r.sqrt:ℚ) ≤ (r.totient:ℚ) := Nat.cast_le.mpr (wave_support_totient hr)
      have hf : 0 < (r.sqrt:ℚ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hp)
      refine (mul_le_mul (one_div_le_one_div_of_le hf hu)
        (wave_terminal_reciprocal n hc hp) (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
      rw [div_mul_div_comm,mul_one_div,one_mul,mul_comm]
    _ ≤ _ := by linarith only [he]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
