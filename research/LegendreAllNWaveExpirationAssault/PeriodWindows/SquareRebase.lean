import NewtonFold
import KernelParity
import ScaledReflection
import WindowRead
import PowerHalf
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import RiemannHypothesis.Research.DirectRHJointHead.SquarefreeMobiusM2Shift
import FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar DirectRHJointHead
open FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge

variable {N r x e g : ℕ}

/-- Scaling both arms of the grid by e moves a digit d to m = e*d.
The inverse reads the common divisor of m and the reciprocal arm x/m. -/
theorem rebase_scale_count (hx : x ∈ shellSet N) (he : 0 < e) :
    (scaledMarks N x e).card =
      ((placedDigits N x 0 N).filter fun m => e ∣ Nat.gcd m (x/m)).card := by
  refine card_bij' (fun d _ => e*d) (fun m _ => m/e) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨h1,h2,h3⟩ := (scaled_marks_iff hx he).mp hd
    rw [Nat.le_div_iff_mul_le he,mul_comm] at h2
    rw [show e^2*d = (e*d)*e by ring] at h3
    have dv := (dvd_mul_right _ _).trans h3
    refine mem_filter.mpr ⟨(placed_digit_iff hx).mpr ⟨Nat.mul_pos he h1,h2,dv⟩,
      Nat.dvd_gcd (dvd_mul_right ..) ?_⟩
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos he h1)
    rwa [Nat.mul_div_cancel' dv]
  · intro m hm
    obtain ⟨ha,hb⟩ := mem_filter.mp hm
    obtain ⟨h1,h2,h3⟩ := (placed_digit_iff hx).mp ha
    have hd := hb.trans (Nat.gcd_dvd_left ..)
    refine (scaled_marks_iff hx he).mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hd) he,
      Nat.div_le_div_right h2,?_⟩
    rw [sq,mul_assoc,Nat.mul_div_cancel' hd,mul_comm e m]
    exact (Nat.mul_dvd_mul_left m (hb.trans (Nat.gcd_dvd_right ..))).trans
      (dvd_of_eq (Nat.mul_div_cancel' h3))
  · exact fun _ _ => Nat.mul_div_cancel_left _ he
  · exact fun _ hm => Nat.mul_div_cancel' ((mem_filter.mp hm).2.trans (Nat.gcd_dvd_left ..))

theorem square_rebase_bit (hg : 0 < g) (hr : g ≤ r) :
    ((foldScales r).filter (· ∣ g)).card % 2 = if g = 1 then 1 else 0 := by
  have ha : (foldScales r).filter (· ∣ g) = g.divisors.filter Squarefree := by
    ext e
    rw [foldScales,mem_filter,mem_filter,mem_Icc,mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,hg.ne'⟩,h.1.2⟩,fun h =>
      ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hg,(Nat.le_of_dvd hg h.1.1).trans hr⟩,h.2⟩,h.1.1⟩⟩
  rw [ha,square_scale_count hg]
  split
  · next h => simp [h]
  next h =>
    have h1 : 1 ≤ g.primeFactors.card := Nat.pos_of_ne_zero fun hh =>
      h ((Nat.primeFactors_eq_empty.mp (card_eq_zero.mp hh)).resolve_left hg.ne')
    exact Nat.mod_eq_zero_of_dvd (by simpa only [pow_one] using Nat.pow_dvd_pow 2 h1)

/-- The full fold keeps exactly the unitary cuts modulo two, including
when the kernel and amplitude of the Newton decomposition share a prime. -/
theorem amplitude_rebase (hx : x ∈ shellSet N) (ht : sqRootAmpNat x ≤ r) :
    foldPulse N r x % 2 = (unitaryDigits N x).card % 2 := by
  let S := placedDigits N x 0 N
  have he : foldPulse N r x = ∑ m ∈ S, ((foldScales r).filter (· ∣ Nat.gcd m (x/m))).card := by
    unfold foldPulse
    trans ∑ e ∈ foldScales r, ∑ m ∈ S, if e ∣ Nat.gcd m (x/m) then 1 else 0
    · refine sum_congr rfl fun e he => ?_
      rw [sum_boole,Nat.cast_id]
      exact rebase_scale_count hx (mem_Icc.mp (mem_filter.mp he).1).1
    rw [sum_comm]
    simp only [sum_boole,Nat.cast_id]
  rw [he]
  have hb := add_mark_bits S (fun m => ((foldScales r).filter (· ∣ Nat.gcd m (x/m))).card)
    (fun m => if m.Coprime (x/m) then 1 else 0) (by
      intro m hm
      obtain ⟨hp,_,hd⟩ := (placed_digit_iff hx).mp hm
      have hg := Nat.gcd_pos_of_pos_left (x/m) hp
      have hs : (Nat.gcd m (x/m))^2 ∣ x := by
        rw [sq]
        exact (Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)).trans
          (dvd_of_eq (Nat.mul_div_cancel' hd))
      have hdv := (square_source_iff (Nat.one_le_of_lt (mem_Ioc.mp hx).1) hg).mp hs
      have ha := square_rebase_bit hg ((Nat.le_of_dvd (shell_newton hx).2.1 hdv).trans ht)
      simpa only [Nat.coprime_iff_gcd_eq_one,apply_ite (fun t : ℕ => t%2),Nat.zero_mod,
        Nat.mod_eq_of_lt (by norm_num : 1 < 2)] using ha)
  simpa only [S,unitaryDigits,sum_boole,Nat.cast_id] using hb

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
