import AnalyticHeightPrice
import AnalyticSeventhScale
import AnalyticChartRate
import HeightRungs
import SparseRungs
import HeightInterior
import LagScale
import LagByPeriod
import LagPacket
import RailCompletion
import KorialChart
import ChartCharacters
import ChartRate
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {N : ℕ}

theorem lag_ruler_fit (hn : 1 < N) (hs : heightStart N) :
    3 ≤ heightRoot N^7 ∧ heightRoot N^7 ≤ N.sqrt ∧ 2^2048 ≤ N := by
  have h0 : 0 < heightRoot N := by unfold heightRoot; positivity
  have h := (height_fit hn hs)
  refine ⟨le_trans ?_ h.2.1,Nat.le_sqrt.mpr ?_,?_⟩
  · exact (show 3 ≤ (4:ℕ)^4 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) h.1)
  · rw [←sq,←pow_mul]
    exact (Nat.pow_le_pow_right h0 (by norm_num : 7*2≤19)).trans (height_root_rung hn).1
  have lift (i : ℕ) (hi : i ≤ Nat.log 2 N) : 2^i ≤ N :=
    (Nat.pow_le_pow_right Nat.two_pos hi).trans (Nat.pow_log_le_self 2 (Nat.zero_lt_of_lt hn).ne')
  exact lift 2048 ((by norm_num : 2048 ≤ 40000000000000).trans hs)

theorem lag_ruler_supply (hn : 1<N) (hs : heightStart N) :
    N ≤ 256000*2^sparseIndex N*(bundleRows N (heightRoot N^7)).card := by
  obtain ⟨_,hb,_⟩ := lag_ruler_fit hn hs
  have he := (sparse_bracket hn (height_fit hn hs).2.2).2
  have hl : Nat.log 2 (heightRoot N^7)+1 ≤ 256*2^sparseIndex N :=
    (Nat.log_lt_iff_lt_pow Nat.one_lt_two
      (show heightRoot N^7 ≠ 0 by unfold heightRoot; positivity)).mpr
        ((hb.trans (Nat.sqrt_le_self _)).trans_lt he)
  refine (seventh_supply_integer (height_onset hs) (height_root_rung hn).1 (N*N)).trans ?_
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left 1000 hl).trans_eq (by ring)

/-- No assumed early-band equidistribution. Truncate the primes above
P and all positive shifts up through L at a joint cost of 17M/1000. -/
theorem lag_height_floor (hn : 1 < N) (hs : heightStart N) :
    let b := heightRoot N^7
    let P := heightCut N (heightSpan N)
    let L := lagStop N
    let A := (((shellSet N).filter Nat.Prime).card:ℚ)
    let M := ((bundleRows N b).card:ℚ)
    4*(2*((bundleClear N b).card:ℚ)-1) ≤ 12*A + 3*lagExposed N P L + 17*M/1000 ∧
    4*(2*railFloor N b-1) ≤ 12*A + 3*lagExposed N P L + 17*M/1000 := by
  intro b P L A M
  obtain ⟨hb,hc,hl⟩ := lag_ruler_fit hn hs
  have hr : ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ 3/4 :=
    fun _ ht => chart_rate_three_quarters ht hl
  obtain ⟨h1,h2⟩ := lag_floor hb hc hr P L
  have hp : lagClipPrice P L ≤ M/1000 := lag_clip_absorb hn hs (lag_ruler_supply hn hs)
  have ht : heightTail N b P ≤ M/2000 := height_tail_share hn hs
  unfold M b A at *
  constructor <;> linarith only [h1,h2,hp,ht]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
