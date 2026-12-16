import ReciprocalSignal
import SignedAxisLaw
import AxisDepth
import Goldbach.Research.LegendreBilateralRead.ReciprocalTensorClip
import Goldbach.Research.LegendreBilateralRead.BilateralReadout
import Goldbach.Research.JhObstruction.JhRelayAnchors
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b d : ℕ}

def signalMain (N b : ℕ) := ∑ x ∈ headRows N b, axisSign N x
def signalGrid (N b : ℕ) :=
  ∑ d ∈ Ioc (gridRoot N) N with isZRough b d,
    ∑ u ∈ Ioc (N*N/d) ((N*N+2*N)/d) with isZRough b u, signalCell N d u

theorem signal_shear (N b : ℕ) (hd : 0 < d) :
    (∑ x ∈ headRows N b with d ∣ x, signalCell N d (x/d)) =
      if isZRough b d then
        ∑ u ∈ Ioc (N*N/d) ((N*N+2*N)/d) with isZRough b u, signalCell N d u
      else 0 := by
  have he := shear_sum (N*N) (N*N+2*N) hd fun x =>
    ((if isZRough b x then signalCell N d (x/d) else 0 : ℤ) : ℚ)
  simp only [bilateral_read,Nat.mul_div_cancel_left _ hd] at he
  unfold headRows shellSet
  rw [filter_comm,sum_filter]
  split
  · rename_i h
    simp only [h,true_and] at he
    conv_rhs => rw [sum_filter]
    exact_mod_cast he
  rename_i h
  simp only [h,false_and,ite_false,Int.cast_zero,sum_const_zero] at he
  exact_mod_cast he

theorem signal_transpose (N b : ℕ) :
    ∑ x ∈ headRows N b, ∑ d ∈ placedDigits N x (gridRoot N) N, signalCell N d (x/d) =
      signalGrid N b := by
  have h (x : ℕ) (hx : x ∈ headRows N b) :
      placedDigits N x (gridRoot N) N = (Ioc (gridRoot N) N).filter (· ∣ x) := by
    ext p
    rw [placed_digit_iff (mem_filter.mp hx).1,mem_filter,mem_Ioc,and_assoc]
  rw [sum_congr rfl (fun x hx => (congrArg (fun s => ∑ d ∈ s, signalCell N d (x/d)) (h x hx)).trans (sum_filter ..))]
  rw [sum_comm,signalGrid,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [←sum_filter]
  exact signal_shear N b (Nat.zero_lt_of_lt (mem_Ioc.mp hd).1)

theorem signed_signal_conservation (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (hbn : b ≤ N) :
    signalMain N b - signalGrid N b + ∑ x ∈ headRows N b, (axisLoss N x : ℤ) =
      (((shellSet N).filter Nat.Prime).card : ℤ) := by
  rw [signalMain,←signal_transpose,←sum_sub_distrib,←sum_add_distrib]
  have hp : (headRows N b).filter Nat.Prime = (shellSet N).filter Nat.Prime := by
    ext x
    simp only [headRows,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,prime_clears_cut h.1 h.2 hbn⟩,h.2⟩⟩
  rw [←hp,←sum_boole]
  exact sum_congr rfl fun x hx => by rw [signal_row hb hz hx,signed_axis_law hb hz hx]

theorem signed_signal_reduction
    (h : ∀ N : ℕ, 30 ≤ N → signalGrid N (icbrtNat N) < signalMain N (icbrtNat N)) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro n hn
  rcases lt_or_ge n 30 with hl|hl
  · exact FirstWave.first_thirty_shells hn hl
  have hz : 1 ≤ gridRoot n := le_icbrtNat_of_cube_le (by nlinarith)
  have hb : icbrtNat n ≤ n := le_of_not_gt fun hh =>
    (lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by norm_num : 3 ≠ 0) (n+1))).not_ge ((Nat.pow_le_pow_left hh 3).trans (icbrtNat_spec n).1)
  have he := signed_signal_conservation (icbrtNat_spec n).2 hz hb
  have hp : (0:ℤ) < ((shellSet n).filter Nat.Prime).card := by
    rw [←he]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (h n hl))
      (sum_nonneg fun _ _ => Int.natCast_nonneg _)
  obtain ⟨p,hm⟩ := card_pos.mp (show 0 < ((shellSet n).filter Nat.Prime).card by exact_mod_cast hp)
  obtain ⟨hi,pp⟩ := mem_filter.mp hm
  obtain ⟨ha,hb'⟩ := mem_Ioc.mp hi
  exact ⟨p,pp,ha,by nlinarith only [hb']⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
