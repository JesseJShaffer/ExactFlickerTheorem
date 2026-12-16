import Goldbach.Research.LegendreKorialShear.LiftedSupply
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
variable {N x b : ℕ}

def gapRate (u v : ℕ) : ℚ := ∑ p ∈ gapPrimes u v, (1:ℚ)/p

def phaseReturn (A : Finset ℕ) (u v : ℕ) (f : ℕ → ℤ) : ℚ :=
  ∑ p ∈ gapPrimes u v, (compensation f A p:ℚ)/p

theorem phase_sum (A : Finset ℕ) (u v : ℕ) (f : ℕ → ℤ) :
    (∑ x ∈ A, (f x:ℚ)*(1-(((gapPrimes u v).filter (· ∣ x)).card:ℚ))) =
      (1-gapRate u v)*(∑ x ∈ A, (f x:ℚ)) + phaseReturn A u v f := by
  have hp (p : ℕ) (hp : p ∈ gapPrimes u v) :
      (compensation f A p:ℚ)/p =
      1/(p:ℚ)*(∑ x ∈ A,(f x:ℚ)) - ∑ x ∈ A, if p ∣ x then (f x:ℚ) else 0 := by
    have h : (p:ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
    simp only [compensation,strikeMass,strikeOn,sum_filter,Int.cast_sub,Int.cast_sum,
      Int.cast_mul,Int.cast_natCast,Int.cast_ite,Int.cast_zero,sub_div]
    rw [mul_div_cancel_left₀ _ h,div_mul_eq_mul_div,one_mul]
  rw [phaseReturn,sum_congr rfl hp,sum_sub_distrib,←sum_mul,←gapRate,sub_mul,one_mul]
  have h (x : ℕ) :
      (f x:ℚ)*(((gapPrimes u v).filter (· ∣ x)).card:ℚ) =
        ∑ p ∈ gapPrimes u v, if p ∣ x then (f x:ℚ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp only [mul_sub,mul_one,h,sum_sub_distrib]
  rw [sum_comm (s:=A) (t:=gapPrimes u v)]
  ring

theorem read_lower_band (hx : x ∈ headRows N b) :
    (gapPrimes b N.sqrt).filter (· ∣ x) = lowerBand N.sqrt x := by
  obtain ⟨ha,hr⟩ := mem_filter.mp hx
  ext p
  simp only [gapPrimes,mem_filter,mem_Ioc,lowerBand,proper_read_on_shell ha]
  exact ⟨fun h => ⟨⟨h.1.2,h.1.1.2.trans (Nat.sqrt_le_self _),h.2⟩,h.1.1.2⟩,
    fun h => ⟨⟨⟨above_bank_iff.mp hr p h.1.1 h.1.2.2,h.2⟩,h.1.1⟩,h.1.2.2⟩⟩

theorem read_upper_band (hx : x ∈ headRows N b) :
    (gapPrimes (gridRoot N) N).filter (· ∣ x) = outerBand N x := by
  ext p
  simp only [gapPrimes,mem_filter,mem_Ioc,outerBand,upperBand,
    proper_read_on_shell (mem_filter.mp hx).1,gridRoot]
  exact ⟨fun h => ⟨⟨h.1.2,h.1.1.2,h.2⟩,h.1.1.1⟩,
    fun h => ⟨⟨⟨h.2,h.1.2.1⟩,h.1.1⟩,h.1.2.2⟩⟩

def mixedReturn (N b : ℕ) : ℚ :=
  (1-gapRate b N.sqrt) * phaseReturn (headRows N b) (gridRoot N) N (fun _ => 1) +
    phaseReturn (headRows N b) b N.sqrt (upperSign N)

/-- Upper charges remain signed inside the lower response. -/
theorem lifted_phase_split (N b : ℕ) :
    (liftedSupply N b:ℚ) =
      (1-gapRate b N.sqrt)*(1-gapRate (gridRoot N) N)*(headRows N b).card + mixedReturn N b := by
  let A := headRows N b
  have hu : (∑ x ∈ A, (upperSign N x:ℚ)) =
      (1-gapRate (gridRoot N) N)*A.card + phaseReturn A (gridRoot N) N (fun _ => 1) := by
    have ht := phase_sum A (gridRoot N) N (fun _ => 1)
    simp only [Int.cast_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at ht
    rw [←ht]
    refine sum_congr rfl fun x hx => ?_
    simp only [upperSign,read_upper_band hx,Int.cast_sub,Int.cast_one,Int.cast_natCast]
  have hl := phase_sum A b N.sqrt (upperSign N)
  rw [hu] at hl
  rw [liftedSupply,Int.cast_sum]
  refine Eq.trans (b:=∑ x ∈ A, (upperSign N x:ℚ)*
    (1-(((gapPrimes b N.sqrt).filter (· ∣ x)).card:ℚ))) ?_ ?_
  · refine sum_congr rfl fun x hx => ?_
    rw [read_lower_band hx,Int.cast_mul,mul_comm]
    simp
  rw [hl,mixedReturn]
  unfold A
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
