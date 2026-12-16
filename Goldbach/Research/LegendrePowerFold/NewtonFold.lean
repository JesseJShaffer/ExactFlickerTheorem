import Goldbach.Research.LegendrePowerFold.ScaledReflection
import Goldbach.Research.LegendrePowerFold.KernelParity
import FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
import RiemannHypothesis.Research.DirectRHJointHead.SquarefreeMobiusM2Shift
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar DirectRHJointHead
open FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge

def foldScales (r : ℕ) := (Icc 1 r).filter Squarefree

/-- Linear pulse count. Even repeated digits are kept until the final read. -/
def foldPulse (N r x : ℕ) :=
  ∑ e ∈ foldScales r, (scaledMarks N x e).card

variable {N r x e : ℕ}

theorem shell_newton (hx : x ∈ shellSet N) :
    1 < sqFreeKernelNat x ∧ 0 < sqRootAmpNat x ∧
    sqFreeKernelNat x * (sqRootAmpNat x)^2 = x ∧ Squarefree (sqFreeKernelNat x) := by
  obtain ⟨ha,hs,_⟩ := canonical_newton_DT2_and_recovery (Nat.one_le_of_lt (mem_Ioc.mp hx).1)
  refine ⟨lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hs.ne_zero) ?_,?_,ha,hs⟩
  · intro he
    rw [← he,one_mul,sq] at ha
    exact (shell_bounds hx).2 _ ha
  apply Nat.pos_of_ne_zero
  intro h
  rw [h,sq,zero_mul,mul_zero] at ha
  exact (Nat.zero_lt_of_lt (mem_Ioc.mp hx).1).ne' ha.symm

theorem scaled_newton_read (hx : x ∈ shellSet N) (he : 0 < e)
    (hd : e ∣ sqRootAmpNat x) :
    2*(scaledMarks N x e).card =
      (sqFreeKernelNat x * (sqRootAmpNat x/e)^2).divisors.card := by
  apply scaled_half_count hx he
  calc
    _ = sqFreeKernelNat x * (e*(sqRootAmpNat x/e))^2 := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hd,(shell_newton hx).2.2.1]

theorem cancelled_kernel (hx : x ∈ shellSet N) (hn : ¬(sqFreeKernelNat x).Prime) :
    foldPulse N r x % 2 = 0 := by
  obtain ⟨hD,ht,_,hs⟩ := shell_newton hx
  have hh := add_mark_bits (foldScales r) (fun e => (scaledMarks N x e).card)
    (fun _ => 0) (by
      intro e he
      have hp := (mem_Icc.mp (mem_filter.mp he).1).1
      by_cases hd : e ∣ sqRootAmpNat x
      · exact composite_kernel_even hs hD hn
          (Nat.div_pos (Nat.le_of_dvd ht hd) hp) (scaled_newton_read hx hp hd)
      rw [scaled_marks_empty hx hp (mt (square_source_iff
        (Nat.one_le_of_lt (mem_Ioc.mp hx).1) hp).mp hd),card_empty])
  simpa only [foldPulse,sum_const_zero,Nat.zero_mod] using hh

/-- For a prime kernel larger than the amplitude, the pulse reduces to the
squarefree divisors of the amplitude. The rank is the distinct prime count. -/
theorem full_fold_rank (hx : x ∈ shellSet N) (hp : (sqFreeKernelNat x).Prime)
    (hlt : sqRootAmpNat x < sqFreeKernelNat x) (ht : sqRootAmpNat x ≤ r) :
    foldPulse N r x % 2 = (2^(sqRootAmpNat x).primeFactors.card) % 2 := by
  have ht' := (shell_newton hx).2.1
  have ha : (foldScales r).filter (· ∣ sqRootAmpNat x) =
      (sqRootAmpNat x).divisors.filter Squarefree := by
    ext e
    rw [foldScales,mem_filter,mem_filter,mem_Icc,mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,ht'.ne'⟩,h.1.2⟩,fun h =>
      ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 ht',(Nat.le_of_dvd ht' h.1.1).trans ht⟩,h.2⟩,h.1.1⟩⟩
  have hh := add_mark_bits (foldScales r) (fun e => (scaledMarks N x e).card)
    (fun e => if e ∣ sqRootAmpNat x then 1 else 0) (by
      intro e he
      have hm := (mem_Icc.mp (mem_filter.mp he).1).1
      split
      · rename_i hd
        exact prime_kernel_odd hp (Nat.div_pos (Nat.le_of_dvd ht' hd) hm)
          ((Nat.div_le_self _ _).trans_lt hlt) (scaled_newton_read hx hm hd)
      rename_i hd
      rw [scaled_marks_empty hx hm (mt (square_source_iff
        (Nat.one_le_of_lt (mem_Ioc.mp hx).1) hm).mp hd),card_empty])
  simpa only [foldPulse,sum_boole,Nat.cast_id,ha,square_scale_count ht'] using hh

theorem short_fold_prime (hx : x ∈ shellSet N) (hf : foldPulse N r x % 2 = 1)
    (hlt : sqRootAmpNat x < sqFreeKernelNat x) (ht : sqRootAmpNat x ≤ r) :
    x.Prime := by
  have hp : (sqFreeKernelNat x).Prime := by
    by_contra hn
    rw [cancelled_kernel hx hn] at hf
    contradiction
  rw [full_fold_rank hx hp hlt ht] at hf
  have h0 : (sqRootAmpNat x).primeFactors.card = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    have hd := Nat.pow_dvd_pow 2 (show 1 ≤ (sqRootAmpNat x).primeFactors.card from h)
    rw [pow_one] at hd
    rw [Nat.mod_eq_zero_of_dvd hd] at hf
    contradiction
  have hu := (Nat.primeFactors_eq_empty.mp (card_eq_zero.mp h0)).resolve_left
    (shell_newton hx).2.1.ne'
  have he := (shell_newton hx).2.2.1
  rw [hu,one_pow,mul_one] at he
  exact he ▸ hp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
