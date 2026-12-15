import FullBankProjection
import ExactSpillProjection
import Goldbach.Research.LegendreStage5RowSpace.LegendreASliceRowSpaceDualAndMobiusCoprimeBridge
import Goldbach.Research.LegendreTail98ASliceDispersion.Cap2ASlicePartitionAndPureRatCS
import Goldbach.Research.LegendreTail98ASliceDispersion.TypeIIDiagOffDiagAndKuramaASliceCapstone
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open FirstWave Park01Legendre942 GoldbachO1GreedyDualOffDiag LegendreQuadMajorantAndSqfreeDepth
open LegendreTail98ASliceDispersion LegendreTail98LargeLcmAndBlockPure
open LegendreStage5RowSpaceAndStage3C11

noncomputable section

/-- The number of surviving physical triples with given first factor a. -/
def sliceHits (n t a : ℕ) :=
  ((cap2ASlice n t a).filter fun v => v.2.2.Prime).card

def bankRatio (n : ℕ) : ℚ :=
  ((fullCut n).totient : ℚ) / fullCut n

/-- The cross term counting mixed pairs within each occupied a column.
Dividing by the actual occupancy preserves the weight of every label. -/
def mixedPairs (n t : ℕ) : ℚ :=
  ∑ a ∈ activeAShell n t, (sliceHits n t a : ℚ) *
    ((cap2ASliceCard n t a : ℚ) - sliceHits n t a) / cap2ASliceCard n t a

theorem bank_ratio_eq (n : ℕ) :
    1 / totalG (fullCut n).divisors idQ = bankRatio n := by
  rw [reflected_total (full_support_ok n),one_div,inv_div]
  rfl

theorem full_main (n t : ℕ) :
    mainMass n t (fullCut n).divisors = (cap2Card n t : ℚ) * bankRatio n := by
  rw [mainMass,← bank_ratio_eq,← mul_div_assoc,mul_one]

variable {n t : ℕ}

theorem full_slice (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (a : ℕ) :
    cap2ASliceErr n t (fullCut n).divisors a =
      (sliceHits n t a : ℚ) - cap2ASliceCard n t a * bankRatio n := by
  have e : ∑ v ∈ cap2ASlice n t a,
      (scanWeight (fullCut n).divisors (best (fullCut n).divisors idQ) v.2.2)^2 =
        (sliceHits n t a : ℚ) := by
    unfold sliceHits
    rw [← sum_boole]
    refine sum_congr rfl fun v hv => ?_
    rw [cap2_read_exact hn ht (mem_filter.mp hv).1]
    split <;> norm_num
  rw [cap2ASliceErr_eq_sum_rowCentered n t (full_support_ok n) a]
  simp only [rowCenteredWeight,sum_sub_distrib,e,sum_const,nsmul_eq_mul,cap2ASliceCard,bank_ratio_eq]

theorem full_coherent (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    cap2CoherentErr n t (fullCut n).divisors =
      (spill4 n 2 t : ℚ) - cap2Card n t * bankRatio n := by
  have he := spill_projection hn ht
  rw [selberg_cap2set_main_plus_err_decomp n t (full_support_ok n)] at he
  exact eq_sub_of_add_eq' ((full_main n t) ▸
    (show mainMass n t (fullCut n).divisors + _ = _ from he))

theorem slice_total (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    ∑ a ∈ activeAShell n t, (sliceHits n t a : ℚ) = (spill4 n 2 t : ℚ) := by
  obtain ⟨hs,hc⟩ := cap2_active_sums n t (fullCut n).divisors
  simp only [full_coherent hn ht,full_slice hn ht,sum_sub_distrib,← sum_mul,← hc] at hs
  exact (sub_left_inj.mp hs).symm

theorem mixed_nonneg (n t : ℕ) : 0 ≤ mixedPairs n t := by
  refine sum_nonneg fun a _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (Nat.cast_nonneg _)
  exact sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

/-- Exact quadratic cost, with no lcm sum, and no absolute values. -/
theorem full_dispersion (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    let C := (cap2Card n t : ℚ)
    let R := (spill4 n 2 t : ℚ)
    let M := C * bankRatio n
    aSliceDispersionSq n t (fullCut n).divisors =
      C * (R - mixedPairs n t) - 2 * M * R + M^2 := by
  have step (a : ℕ) (ha : a ∈ activeAShell n t) :
      (cap2ASliceErr n t (fullCut n).divisors a)^2 / (cap2ASliceCard n t a : ℚ) =
      ((sliceHits n t a : ℚ) -
        (sliceHits n t a : ℚ) * (cap2ASliceCard n t a - (sliceHits n t a : ℚ)) /
          cap2ASliceCard n t a) - 2 * bankRatio n * sliceHits n t a +
        (cap2ASliceCard n t a : ℚ) * (bankRatio n)^2 := by
    have hc : 0 < (cap2ASliceCard n t a : ℚ) := Nat.cast_pos.mpr (mem_filter.mp ha).2
    rw [full_slice hn ht]
    field_simp
    ring
  rw [aSliceDispersionSq,← aSlice_weighted_sq_eq_diag_add_offDiag, sum_congr rfl step]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
      slice_total hn ht,← (cap2_active_sums n t (fullCut n).divisors).2]
  unfold mixedPairs
  ring

/-- This test includes the empty carrier. The strict comparison accounts
for the entire slice penalty. -/
theorem full_budget_iff (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) :
    let C := (cap2Card n t : ℚ)
    let R := (spill4 n 2 t : ℚ)
    let P := (blockPure (genPrimorial n) t 2 : ℚ)
    let M := C * bankRatio n
    let D := cap2SetSelbergSupport n (fullCut n)
    (∃ B : ℚ, 0 ≤ B ∧ aSliceDispersionSq n t D ≤ B^2 ∧ mainMass n t D + B < P) ↔
      M < P ∧ C * (R - mixedPairs n t) + 2 * M * (P-R) < P^2 := by
  dsimp only
  rw [complete_support,rational_budget_iff _ _ _
    ((sq_nonneg _).trans (coherent_sq_le_dispersion n t _)),full_main,full_dispersion hn ht]
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith only [h]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
