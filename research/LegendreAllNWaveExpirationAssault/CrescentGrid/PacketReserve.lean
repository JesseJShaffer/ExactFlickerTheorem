import PacketReciprocals
import BundleReciprocals
import FifthPressure
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar LimitsAndBounds.GPFownershipRules
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b : ℕ}

/-- Both reference prices refer to exactly the same lower bank. -/
def packetMargin (N b : ℕ) : ℚ :=
  (1 - packetTowers b (gridRoot N))*(1 - columnReciprocal N b)

def heightDeviation (N b : ℕ) (V : Finset ℕ) : ℚ :=
  (heightTotal N V : ℚ) - packetTowers b (gridRoot N)*V.card

def packetError (N b : ℕ) : ℚ :=
  heightDeviation N b (headRows N b) -
    (∑ d ∈ freeColumns N b, heightDeviation N b (fifthAxes N b d)) +
    (1 - packetTowers b (gridRoot N))*
      ((contactTotal N b : ℚ) - columnReciprocal N b*(headRows N b).card)

theorem packet_reserve (hn : 30 ≤ N) (hb : 2^84 ≤ fifthMark N + 1) :
    1/25 < packetMargin N (fifthMark N) := by
  obtain ⟨h2,hz,hc,hw⟩ := fifth_scales hn
  have hv := icbrtNat_spec (N*N+2*N)
  have ha := tower_price hb hz (show gridRoot N ^ 3 ≤ (fifthMark N+1)^5 from hv.1.trans hw.le)
  have hg : N^2 ≤ (gridRoot N+1)^3 := (show N^2 ≤ N*N+2*N by nlinarith).trans hv.2.le
  have hd := free_columns_cap hc (by linarith : 1 ≤ gridRoot N) hb hz hw hg
  change _ < (1-packetTowers (fifthMark N) (gridRoot N)) * (1-columnReciprocal N (fifthMark N))
  exact lt_of_lt_of_le (by norm_num : (1:ℚ)/25 < (3/14)*(19/100))
    (mul_le_mul (by linarith only [ha]) (by linarith only [hd]) (by norm_num)
      (by linarith only [ha]))

theorem packet_large_start (hn : 2^210 ≤ N) : 2^84 ≤ fifthMark N + 1 := by
  have he : (2^84)^5 ≤ N*N+2*N := calc
    _ = (2^210)*(2^210) := by norm_num
    _ ≤ _ := (Nat.mul_le_mul hn hn).trans (Nat.le_add_right _ _)
  exact Nat.le_succ_of_le ((le_irootExec_iff (by norm_num : 1 ≤ 5)).mpr he)

theorem packet_decomposition (hn : 30 ≤ N) :
    let b := fifthMark N
    (((shellSet N).filter Nat.Prime).card : ℚ) + packetError N b =
      packetMargin N b * (headRows N b).card + fifthPrice N b := by
  obtain ⟨h2,hz,hc,hw⟩ := fifth_scales hn
  have ht := fifth_pressure_balance hc (by linarith : 1 ≤ gridRoot N) hw
    (hz.trans (grid_root_le N))
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℚ) ht
  push_cast at he
  dsimp only [packetError,heightDeviation,packetMargin]
  rw [sum_sub_distrib,←Nat.cast_sum,←mul_sum,←Nat.cast_sum]
  unfold crossTotal contactTotal at he
  unfold contactTotal
  linarith only [he]

theorem missing_fifth_packet (hn : 2^210 ≤ N) (hm : ¬ FirstWave.ShellPrime N) :
    let b := fifthMark N
    (↑(headRows N b).card : ℚ)/25 + fifthPrice N b ≤ packetError N b := by
  have h30 : 30 ≤ N := by linarith only [hn]
  have hz : (shellSet N).filter Nat.Prime = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => hm ?_
    obtain ⟨hi,hp⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact ⟨x,hp,hl,by nlinarith only [hu]⟩
  have he := packet_decomposition h30
  dsimp only at he ⊢
  rw [hz,card_empty,Nat.cast_zero,zero_add] at he
  rw [he,div_eq_mul_inv,mul_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (by simpa using (packet_reserve h30 (packet_large_start hn)).le)
    (Nat.cast_nonneg _)) _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
