import Goldbach.Research.LegendreShortGrid.ShortBankRead
import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreShortGrid.ShortRotorReflection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {N b x p q : ℕ}

def bankEdges (N b x : ℕ) :=
  let L := digitSet (gridRoot N) b x
  (L ×ˢ L).filter fun e => e.1 < e.2 ∧ e.1*e.2 ≤ N

def bankKept (N b x : ℕ) :=
  let a := lowerRead (gridRoot N) x
  (bankEdges N b x).filter fun e =>
    e.1 = a ∨ isZRough (min N.sqrt (gridRoot N)) (x/(a*(e.1*e.2)))

theorem short_below_cut (hb : N < (b+1)^3) (he : (p,q) ∈ shortEdges N b x) :
    p ≤ gridRoot N ∧ q ≤ gridRoot N := by
  obtain ⟨hp,hlt,hm⟩ := mem_filter.mp he
  have h : q ≤ gridRoot N := by
    apply le_of_not_gt
    intro hq
    have hl := (digit_read (mem_product.mp hp).1).2.1
    exact (paired_cube_cut hb).not_ge ((Nat.mul_le_mul hl hq).trans hm)
  exact ⟨hlt.le.trans h,h⟩

theorem bank_edges_exact (hb : N < (b+1)^3) :
    bankEdges N b x = shortEdges N b x := by
  have h (p : ℕ) : p ∈ digitSet (gridRoot N) b x ↔
      p ∈ digitSet N b x ∧ p ≤ gridRoot N := by
    simp only [digitSet,gapPrimes,mem_filter,mem_Ioc]
    exact ⟨fun k => ⟨⟨⟨⟨k.1.1.1,k.1.1.2.trans (grid_root_le _)⟩,k.1.2⟩,k.2⟩,k.1.1.2⟩,
      fun k => ⟨⟨⟨k.1.1.1.1,k.2⟩,k.1.1.2⟩,k.1.2⟩⟩
  ext ⟨p,q⟩
  constructor
  · simp only [bankEdges,shortEdges,mem_filter,mem_product,h]
    tauto
  intro hh
  have hu := short_below_cut hb hh
  simp only [bankEdges,shortEdges,mem_filter,mem_product,h] at hh ⊢
  tauto

theorem bank_kept_exact (hb : N < (b+1)^3) (hx : x ∈ headRows N b) :
    bankKept N b x = keptShort N b x := by
  have hs : N.sqrt ≤ gridRoot N := outer_cut_ge _
  dsimp only [bankKept]
  rw [bank_edges_exact hb,min_eq_left hs]
  ext ⟨p,q⟩
  by_cases he : (p,q) ∈ shortEdges N b x
  · have h1 := (shell_bounds (mem_filter.mp hx).1).1
    have hz := (digit_read (mem_product.mp (mem_filter.mp he).1).1).2.2.2.2.trans
      (short_below_cut hb he).1
    rw [mem_filter,lower_read_exact (by linarith only [h1] : 1 < x),ite_eq_left hz]
    by_cases h : p = x.minFac
    · simp only [keptShort,mem_filter,or_iff_left_of_imp (fun _ => h)]
    simpa only [he,true_and,or_iff_right h] using (short_partner_test hb hx he h).symm
  simp [keptShort,he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
