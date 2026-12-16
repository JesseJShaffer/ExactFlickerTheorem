import FifthExchange
import BundleReciprocals
import AxisDepth
import SignedAxisLaw
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreBilateralRead.ReciprocalTensorClip
import Goldbach.Research.LegendreBilateralRead.BilateralReadout
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar LimitsAndBounds.GPFownershipRules
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b : ℕ}

def fifthMark (N : ℕ) := irootExec (N*N+2*N) 5

theorem fifth_scales (hn : 30 ≤ N) :
    let b := fifthMark N
    2 ≤ b ∧ b ≤ gridRoot N ∧ N < (b+1)^3 ∧ N*N+2*N < (b+1)^5 := by
  let b := fifthMark N
  have ht := irootExec_spec (X:=N*N+2*N) (by norm_num : 1 ≤ 5)
  have h2 : 2 ≤ b := (le_irootExec_iff (by norm_num : 1 ≤ 5)).mpr (by nlinarith)
  have hy : b ≤ gridRoot N := le_icbrtNat_of_cube_le
    ((Nat.pow_le_pow_right (show 0 < b by linarith) (by norm_num : 3 ≤ 5)).trans ht.1)
  refine ⟨h2,hy,?_,ht.2⟩
  apply lt_of_not_ge
  intro he
  have h : (b+1)^5 ≤ N*N+2*N := calc
    _ ≤ (b+1)^6 := Nat.pow_le_pow_right (by positivity) (by norm_num)
    _ = (b+1)^3*(b+1)^3 := by ring
    _ ≤ _ := (Nat.mul_le_mul he he).trans (Nat.le_add_right _ _)
  exact ht.2.not_ge h

def fifthAxes (N b d : ℕ) :=
  (Ioc (N*N/d) ((N*N+2*N)/d)).filter (isZRough b)

def heightTotal (N : ℕ) (V : Finset ℕ) := ∑ x ∈ V, axisDepth N x

def contactTotal (N b : ℕ) := ∑ d ∈ freeColumns N b, (fifthAxes N b d).card

def crossTotal (N b : ℕ) := ∑ d ∈ freeColumns N b, heightTotal N (fifthAxes N b d)

def fifthPrice (N b : ℕ) := ∑ x ∈ headRows N b, (exteriorPairPrice N x + axisLoss N x)

theorem fifth_shear (N b d : ℕ) (hd : 0 < d) :
    (∑ x ∈ headRows N b with d ∣ x, axisSign N (x/d)) =
      if isZRough b d then
        ∑ u ∈ fifthAxes N b d, axisSign N u
      else 0 := by
  have he := shear_sum (N*N) (N*N+2*N) hd fun x =>
    ((if isZRough b x then axisSign N (x/d) else 0 : ℤ) : ℚ)
  simp only [bilateral_read,Nat.mul_div_cancel_left _ hd] at he
  unfold headRows shellSet fifthAxes
  rw [filter_comm,sum_filter]
  split
  · rename_i h
    simp only [h,true_and] at he
    conv_rhs => rw [sum_filter]
    exact_mod_cast he
  rename_i h
  simp only [h,false_and,ite_false,Int.cast_zero,sum_const_zero] at he
  exact_mod_cast he

theorem cofactor_total (N b : ℕ) :
    (∑ x ∈ headRows N b, cofactorRow N x) =
      ((headRows N b).card:ℤ) - heightTotal N (headRows N b) -
      (contactTotal N b - (crossTotal N b : ℤ)) := by
  have hu (x : ℕ) (hx : x ∈ headRows N b) :
      placedDigits N x (gridRoot N) N = (Ioc (gridRoot N) N).filter (· ∣ x) := by
    ext p
    rw [placed_digit_iff (mem_filter.mp hx).1,mem_filter,mem_Ioc,and_assoc]
  have hs (V : Finset ℕ) :
      ∑ x ∈ V, axisSign N x = (V.card : ℤ) - heightTotal N V := by
    simp [axisSign,heightTotal,sum_sub_distrib]
  unfold cofactorRow
  rw [sum_sub_distrib,hs]
  congr 1
  rw [sum_congr rfl (fun x hx => (congrArg (fun s => ∑ d ∈ s, axisSign N (x/d))
    (hu x hx)).trans (sum_filter ..)),sum_comm,contactTotal,crossTotal,
    Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  unfold freeColumns
  rw [sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [←sum_filter,fifth_shear _ _ _ (Nat.zero_lt_of_lt (mem_Ioc.mp hd).1),hs]

theorem fifth_pressure_balance (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (hw : N*N+2*N < (b+1)^5) (hn : b ≤ N) :
    (headRows N b).card + crossTotal N b + fifthPrice N b =
      ((shellSet N).filter Nat.Prime).card + heightTotal N (headRows N b) + contactTotal N b := by
  have hp : (headRows N b).filter Nat.Prime = (shellSet N).filter Nat.Prime := by
    ext x
    simp only [headRows,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,prime_clears_cut h.1 h.2 hn⟩,h.2⟩⟩
  have hi := sum_congr rfl (fun _ hx => cofactor_row_exact hb hz hw hx)
  rw [sum_add_distrib,sum_add_distrib,sum_boole,hp,cofactor_total] at hi
  unfold fifthPrice
  rw [sum_add_distrib]
  zify
  linarith only [hi]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
