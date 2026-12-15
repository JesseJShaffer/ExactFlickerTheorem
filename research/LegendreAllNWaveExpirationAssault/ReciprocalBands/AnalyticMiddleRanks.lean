import AnalyticFixedReserve
import AnalyticSignedHead
import AnalyticBandReserve
import AnalyticClipTransfer
import AnalyticFaceTotal
import AnalyticRepeatPrice
import AnalyticFifthPrice
import RankRulerSchedule
import ReciprocalFifthStage
import ReciprocalLocalMark
import ReciprocalFaceTranspose
import ReciprocalRepeatCount
import ReciprocalBandBalance
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

noncomputable section

variable {N r y z : ℕ}

/-- Keep the entire signed read, including the mixed credit, on the middle ranks. -/
theorem rank_budget_split (he : N < (y+1)*(z+1)) (r : ℕ) :
    screenSum N r (bandValue y z) ≤
      (∑ x ∈ middleRanks N r, bandValue y z x) + (fewShortRows N r).card +
      (repeatedRows N r).card + (manySourceRows N r 30).card := by
  let S := (shellSet N).filter (isZRough r)
  let A := middleRanks N r
  let B := fewShortRows N r
  let C := repeatedRows N r
  let D := manySourceRows N r 30
  have ha : A ⊆ S := fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have hr : S \ A ⊆ B ∪ C ∪ D := by
    intro x hx
    obtain ⟨h,hx⟩ := mem_sdiff.mp hx
    obtain ⟨hs,hc⟩ := mem_filter.mp h
    by_cases ht : 30 ≤ x.primeFactors.card
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,hc,ht⟩)
    apply mem_union_left
    by_cases hu : Squarefree x
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,hc,hu,
        lt_of_not_ge fun hg => hx (mem_filter.mpr ⟨hs,hc,hu,hg,lt_of_not_ge ht⟩)⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hs,hc,hu⟩)
  have ho : (S \ A).card ≤ B.card+C.card+D.card := (card_le_card hr).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hv : (∑ x ∈ S \ A, bandValue y z x) ≤ ((S \ A).card:ℝ) := by
    simpa using sum_le_sum (s:=S \ A) (fun x h => band_top
      (mem_filter.mp (mem_sdiff.mp h).1).1 he)
  have hm : ((S \ A).card:ℝ) ≤ B.card+(C.card:ℝ)+D.card := by exact_mod_cast ho
  change (∑ x ∈ S, bandValue y z x) ≤ (∑ x ∈ A, bandValue y z x) +
    (B.card:ℝ) + C.card + D.card
  linarith only [hv,hm,sum_sdiff ha (f:=bandValue y z)]

/-- The middle population necessarily carries substantial positive weight.
    This lower bound also charges the entire prime population among the
    discarded rows. It diagnoses a loss in a positive-part argument. -/
theorem middle_rank_reserve (hl : 4000000000 ≤ Nat.log 2 N) :
    let r := rankRuler N
    let y := N.sqrt
    let z := icbrtNat (N*N+2*N)
    2*(N:ℝ)*(2529/10000) + headGain r * screenSum N r (mixCredit y z) ≤
      headGain r * ∑ x ∈ middleRanks N r, bandValue y z x := by
  let r := rankRuler N
  let y := N.sqrt
  let z := icbrtNat (N*N+2*N)
  obtain ⟨hr,hd,_⟩ := fifth_stage (le_trans (by norm_num) hl)
  have hh : r ≤ y := Nat.le_sqrt.mpr (by
    rw [←sq]
    have h1 := (rank_ruler_under (le_trans (by norm_num) hl)).1
    exact (Nat.pow_le_pow_left hr _).trans
      ((Nat.pow_le_pow_right (Nat.zero_lt_of_lt (h1.trans hr)) (by norm_num : 2 ≤ 5)).trans hd))
  have hz : y ≤ z := by
    apply le_icbrtNat_of_cube_le
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul (Nat.sqrt_le N) (Nat.sqrt_le_self N)).trans (Nat.le_add_right _ _)
  have ht := fixed_screen_reserve hl hh hz (Nat.sqrt_le_self N)
    (by rw [sq]; exact (Nat.lt_succ_sqrt N).le)
  have hb := mul_le_mul_of_nonneg_left (rank_budget_split (shell_cross_cut N) r) (gain_pos r).le
  have h30 := thirty_sources_paid hl
  dsimp only [r,y,z] at ht hb h30 ⊢
  linarith only [ht,hb,h30,repeat_price hl,few_short_cost hl]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
