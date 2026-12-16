import WaveStageMass
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import WaveTerminalWeights
import WaveTerminalPacking
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Park01Legendre942 LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n c d e m u : ℕ} {B : Finset ℕ}
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- Removing any shared prime leaves a divisor in the same short interval.
    When every short divisor is prime, the full common part is that prime. -/
theorem wave_shared_prime (hc : c ∈ Icc 1 (scanY n 2))
    (hd : d ∈ cap2SetSelbergSupport n c) (he : e ∈ cap2SetSelbergSupport n c)
    (hl : d.lcm e ∈ waveTopLabels n c B) (hg : d.gcd e ≠ 1) :
    (d/d.gcd e).Prime ∧ (d.gcd e).Prime ∧ (e/d.gcd e).Prime ∧ d ∈ waveTerminal n c := by
  have hh := (mem_Icc.mp hc).1
  have hs := cap2Set_quadSupport n c hh
  have hd0 := support_pos hs hd
  have he0 := support_pos hs he
  have hfree := (mem_filter.mp hl).2.2.1.resolve_left fun hu => by
    have h := (wave_terminal_axes hc hd he hl hu).1
    have heq := Nat.gcd_mul_lcm d e
    rw [h] at heq
    exact hg (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hd0 he0) (heq.trans (one_mul _).symm))
  have hi := wave_axis_reduction hh hd he hg
  have hj := wave_axis_reduction hh he hd (by rwa [Nat.gcd_comm])
  rw [Nat.gcd_comm e,Nat.lcm_comm e] at hj
  have hu := hfree _ hi
  let g := d.gcd e
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime hg
  have hpg : p ∣ g := Nat.minFac_dvd _
  have hg1 : g ∣ d := Nat.gcd_dvd_left _ _
  have hpd := hpg.trans hg1
  have hq := (wave_support_pulse (hs.closed hpd hd)).2.resolve_left hp.ne_one
  have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).2
  have hdiv : d/g ∣ d/p := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [Nat.mul_div_cancel' hpd]
    exact (mul_dvd_mul_right hpg (d/g)).trans (dvd_of_eq (Nat.mul_div_cancel' hg1))
  have hpp : (d/p).Prime := by
    apply hfree
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hpd).trans
      (Nat.dvd_lcm_left _ _),(Nat.lcm_pos hd0 he0).ne'⟩,?_,?_⟩
    · exact (Nat.mul_le_mul_right _ hq).trans ((Nat.mul_div_cancel' hpd).le.trans hd1)
    · exact (mem_filter.mp hi).2.2.trans
        (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hd0 hpd) hp.pos) hdiv))
  have heq : g = p := by
    apply Nat.eq_of_mul_eq_mul_right hpp.pos
    exact (congrArg (g*·) ((Nat.prime_dvd_prime_iff_eq hu hpp).mp hdiv).symm).trans
      ((Nat.mul_div_cancel' hg1).trans (Nat.mul_div_cancel' hpd).symm)
  refine ⟨hu,show g.Prime by rwa [heq],hfree _ hj,mem_filter.mpr ⟨hd,?_⟩⟩
  by_contra! ha
  have hx := hfree d (mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨Nat.dvd_lcm_left _ _,(Nat.lcm_pos hd0 he0).ne'⟩,ha,(Nat.lcm_le_mul hd0 he0).trans
      (by rw [mul_comm c]; exact Nat.mul_le_mul_left _ (mem_Icc.mp (mem_filter.mp he).1).2)⟩)
  have h1 : p = d := (Nat.prime_dvd_prime_iff_eq hp hx).mp hpd
  exact hpp.ne_one (by rw [h1,Nat.div_self hd0])


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
