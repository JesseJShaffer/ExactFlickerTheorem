import ArcGrid
import ArcColumns
import ArcBudget
import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.FLogCurves.StageRulers
import Goldbach.Research.FLogCurves.RulerCuts
import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset LimitsAndBounds.GPFownershipRules FLogPLogGLogCurves
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
variable {N H K : ℕ}

def arcSheet (N H K : ℕ) := (range H ×ˢ range K).filter fun t =>
  (arcPoint N t.1 t.2).1.Coprime (arcPoint N t.1 t.2).2

theorem arc_sheet_card (N H K : ℕ) :
    (arcSheet N H K).card = ∑ t ∈ range H, (arcLive N t K).card := by
  unfold arcSheet arcLive
  simp_rw [card_filter, sum_product]

/-- The first shared mark in each column is priced by its own source
inventory. Only further copies use the two-coordinate step bound. -/
theorem arc_source_supply (hn : H ≤ N) (hk : K ≤ H) :
    H*K ≤ 2*(arcSheet N H K).card +
      2*∑ t ∈ range H, (arcSources (N-t)).card := by
  have ht := sum_le_sum (s := range H) fun t h =>
    arc_source_loss (K := K) ((mem_range.mp h).trans_le hn)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_add_distrib,←arc_sheet_card] at ht
  linarith only [ht,arc_joint_cost hn hk]

theorem arc_ruler_supply (hn : H ≤ N) (hk : K ≤ H) :
    H*K ≤ 2*(arcSheet N H K).card + 2*H*plog N := by
  have ht : ∑ t ∈ range H, (arcSources (N-t)).card ≤ H*plog N := by
    apply le_trans (b := ∑ _t ∈ range H, plog N)
    · refine sum_le_sum fun t h => ?_
      apply le_trans (card_le_card (erase_subset ..))
      rw [←smallOmega_eq_card]
      exact (distinct_source_ceiling (Nat.sub_pos_of_lt ((mem_range.mp h).trans_le hn))).trans
        (plog_mono (Nat.sub_le ..))
    rw [sum_const,card_range,smul_eq_mul]
  rw [mul_assoc 2 H]
  exact (arc_source_supply hn hk).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)

theorem arc_quarter_supply (hn : H ≤ N) (hk : K ≤ H) (hw : 4*plog N ≤ K) :
    H*K ≤ 4*(arcSheet N H K).card := by
  linarith only [arc_ruler_supply hn hk,Nat.mul_le_mul_left H hw]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
