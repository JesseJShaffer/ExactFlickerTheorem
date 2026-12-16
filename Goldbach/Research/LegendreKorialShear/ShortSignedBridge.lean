import Goldbach.Research.JhObstruction.JhRelayAnchors
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreKorialShear.ShortRotorPanel
import Goldbach.Research.LegendreShortGrid.ShortRotorCount
import Goldbach.Research.LegendreShortGrid.ShortOwnerCrossing
import Goldbach.Research.LegendreShortGrid.ShortBankBalance
import Goldbach.Research.LegendreShortGrid.ShortBankRead
import Goldbach.Research.LegendreShortGrid.ShortBankEdges
import Goldbach.Research.LegendreShortGrid.ShortGridLoss
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {N b : ℕ}

def clipGain (N b : ℕ) : ℕ :=
  ∑ x ∈ headRows N b, ((digitSet (gridRoot N) b x).card -
    (1 + (bankKept N b x).card + 2*(if bankCross N x then 1 else 0)))

theorem all_digit_total (N b : ℕ) (A : Finset ℕ) :
    labelHits A b N = ∑ x ∈ A, ((digitSet N b x).card:ℚ) := by
  simp only [labelHits,strikeOn,digitSet,←sum_boole]
  rw [sum_comm]

theorem short_clipping_balance (hb : N < (b+1)^3) (hc : b ≤ gridRoot N) :
    let A := headRows N b
    (lowerSupply N b:ℚ) + labelHits A b N + rotorTax N b =
      (A.card:ℚ) + (∑ x ∈ A, ((shortEdges N b x).card:ℚ)) +
      2*(crossedRows N b).card + clipGain N b + outerMarginal N b := by
  let A := headRows N b
  let m (x : ℕ) := 1 + (bankKept N b x).card + 2*(if bankCross N x then 1 else 0)
  have f (x : ℕ) (hx : x ∈ A) :
      clippedCredit N b x + (digitSet N b x).card +
        (shortEdges N b x \ keptShort N b x).card =
      1 + (shortEdges N b x).card + 2*(if ownerCross N x then 1 else 0) +
        ((digitSet (gridRoot N) b x).card - m x) + (digitSet N (gridRoot N) x).card := by
    have h1 := Nat.sub_add_eq_max (m x) (digitSet (gridRoot N) b x).card
    have h2 := Nat.sub_add_eq_max (digitSet (gridRoot N) b x).card (m x)
    rw [max_comm] at h2
    have h3 := card_sdiff_add_card_eq_card
      (show keptShort N b x ⊆ shortEdges N b x from filter_subset ..)
    have hm : m x = 1 + (keptShort N b x).card + 2*(if ownerCross N x then 1 else 0) := by
      simp only [m,bank_kept_exact hb hx,bank_cross_exact hx]
    change m x - _ + _ + _ = _
    rw [digits_split_at_cube hc]
    linarith only [h1,h2,h3,hm]
  have hs := sum_congr rfl f
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,←mul_sum] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_boole] at hs
  dsimp only
  rw [all_digit_total,outer_marginal_rows]
  dsimp only [lowerSupply,rotorTax,clipGain,crossedRows]
  unfold m A at hs
  exact_mod_cast hs

/-- A common normalization for the short two-label tensor, the lower bank
    and the old singleton charge. Each unit enters on just one side. -/
theorem short_signed_exact (hb : N < (b+1)^3) (hc : b ≤ gridRoot N) :
    edgeReference N b * (headRows N b).card + 2*(crossedRows N b).card +
      clipGain N b + omittedBank N b + singletonTotal N b N =
    ((shellSet N).filter Nat.Prime).card + edgeReturn N b + rotorTax N b := by
  have he := short_missing_exact hb hc
  have hd := congrArg (Nat.cast (R:=ℚ)) he
  push_cast at hd
  linarith only [short_clipping_balance hb hc,short_reference_balance N b,hd]

open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

/-- A missed shell would have to realize both balances, with no size gap
    after the initial prefix and no double use of the lower products. -/
theorem missed_short_defect (hn : 1 ≤ N) (hm : ¬ FirstWave.ShellPrime N) :
    let b := icbrtNat N
    30 ≤ N ∧
    outerMarginal N b = lowerSupply N b + omittedBank N b + singletonTotal N b N ∧
    edgeReturn N b + rotorTax N b =
      edgeReference N b * (headRows N b).card + 2*(crossedRows N b).card +
      clipGain N b + omittedBank N b + singletonTotal N b N := by
  have hc : icbrtNat N ≤ gridRoot N := le_icbrtNat_of_cube_le
    ((icbrtNat_spec N).1.trans (by nlinarith))
  have hz : ((shellSet N).filter Nat.Prime).card = 0 := by
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun p hp => hm ?_
    obtain ⟨hi,pp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact ⟨p,pp,hl,by nlinarith only [hu]⟩
  have ha := short_missing_exact (icbrtNat_spec N).2 hc
  have hd := short_signed_exact (icbrtNat_spec N).2 hc
  rw [hz,add_zero] at ha
  rw [hz,Nat.cast_zero,zero_add] at hd
  exact ⟨le_of_not_gt fun hu => hm (FirstWave.first_thirty_shells hn hu), ha.symm,hd.symm⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
