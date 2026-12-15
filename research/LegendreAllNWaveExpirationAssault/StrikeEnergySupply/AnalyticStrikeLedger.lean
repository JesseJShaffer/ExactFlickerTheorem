import StrikeOverlap
import AnalyticRailGram
import AnalyticClipSupports
import SupportCombs
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
open CubicRSCTrapezoidGrammar
variable {b x : ℕ}

def strikeRefund (b : ℕ) (L : ℝ) (T : Finset ℕ) :=
  ∑ x ∈ T, (strikeExcess b x:ℝ)*railRead (pulseBank b) (railTop L) x ^ 2

theorem strike_address (b x : ℕ) (L : ℝ) :
    (if isZRough b x then (railArea (pulseBank b) (railTop L))^2 else 0) +
      ∑ p ∈ pulseBank b, (if p ∣ x then railRead (pulseBank b) (railTop L) x ^ 2 else 0) =
    railRead (pulseBank b) (railTop L) x ^ 2 +
      (strikeExcess b x:ℝ)*railRead (pulseBank b) (railTop L) x ^ 2 := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have he := congrArg (fun n : ℕ => (n:ℝ)) (strike_count_balance b x)
  push_cast at he
  have hc := congrArg (fun z : ℝ => z*railRead (pulseBank b) (railTop L) x ^ 2) he
  rw [add_mul,add_mul,one_mul] at hc
  rw [← hc]
  by_cases h : isZRough b x
  · have hu : railRead (pulseBank b) (railTop L) x = railArea (pulseBank b) (railTop L) := by
      exact sum_congr rfl fun S hs => by
        rw [comb_unit (S:=S) (x:=x) (fun p hp => h p (mem_powerset.mp hs hp)),Int.cast_one,mul_one]
    simp [h,hu]
  simp [h]

theorem strike_ledger (b : ℕ) (L : ℝ) (T : Finset ℕ) :
    ((T.filter (isZRough b)).card:ℝ) * (railArea (pulseBank b) (railTop L))^2 +
      (∑ p ∈ pulseBank b, ∑ x ∈ T with p ∣ x, railRead (pulseBank b) (railTop L) x ^ 2) =
    (∑ x ∈ T, railRead (pulseBank b) (railTop L) x ^ 2) + strikeRefund b L T := by
  have he := sum_congr (s₁:=T) rfl (fun x _ => strike_address b x L)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,sum_comm] at he
  simpa only [sum_filter,strikeRefund] using he

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
