import StripBalance
import Goldbach.Research.JhObstruction.JhMarkRelay
import StripCore
import StripContact
import StripCounts
import QuotaColumns
import PairBandRead
import LiftedSupply
import MixedShearCells
import TensorCorners
import TensorProjection
import TensorContacts
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b M p q : ℕ}

/-- Count each ordered low-high contact on a removed lower label exactly once.
    The upper label may be on either side of its strip boundary. -/
def stripRefund (N b M : ℕ) :=
  ∑ p ∈ gapPrimes b (min (2*M*b) (gridRoot N)), (shearRow N b p).card

theorem refund_label (hp : p ∈ gapPrimes b (min (2*M*b) (gridRoot N))) :
    p ∈ gapPrimes b (gridRoot N) := by
  obtain ⟨hi,h⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans (min_le_right ..)⟩,h⟩

theorem strip_refund_tensor (h2 : 2 ≤ b) (hb : N < (b+1)^3) (M : ℕ) :
    let A := headRows N b
    (stripRefund N b M:ℚ) =
      ∑ p ∈ gapPrimes b (min (2*M*b) (gridRoot N)), ∑ q ∈ gapPrimes (gridRoot N) N,
        ((clippedTensor A p q:ℚ) + p*(strikeOn A p).card +
          q*(strikeOn A q).card - A.card) / ((p:ℚ)*q) := by
  intro A
  rw [stripRefund,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have hp := refund_label hi
  have h (j : ℕ) (hj : j ∈ gapPrimes (gridRoot N) N) :
      ((clippedTensor A i j:ℚ) + i*(strikeOn A i).card +
        j*(strikeOn A j).card - A.card) / ((i:ℚ)*j) =
        if j ∈ shearRow N b i then 1 else 0 := by
    rw [←joint_single_cell h2 hb hp hj]
    have hl := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hr := (mem_Ioc.mp (mem_filter.mp hj).1).1
    have h0 := (mem_filter.mp hp).2.pos
    have h1 := (mem_filter.mp hj).2.pos
    rw [clipped_tensor_count A (hl.trans_lt hr).ne,div_eq_iff (by positivity)]
    unfold jointCount
    dsimp only [A]
    push_cast
    ring
  rw [sum_congr rfl h,sum_boole]
  congr 1
  exact congrArg card (filter_mem_eq_inter.trans
    (inter_eq_right.mpr (filter_subset _ _))).symm

theorem signed_strip_balance (h2 : 2 ≤ b) (hb : N < (b+1)^3) (hm : 1 ≤ M) :
    ((headRows N b).card:ℤ) + stripRefund N b M ≤
      bandRead N b (gridRoot N) + stripContact N b M + stripStarts N b M + stripRest N b M := by
  have ht := band_read_split b (grid_root_le N)
  obtain ⟨hu,du⟩ := strip_partition hm (gridRoot N) N
  obtain ⟨hl,dl⟩ := strip_partition hm b (gridRoot N)
  rw [hu,hl,sum_union du,sum_union dl] at ht
  have ha := clipped_total (headRows N b) (stripKeys (gridRoot N) N M) (fun _ => 1) M
  have hc := clipped_total (headRows N b) (stripKeys b (gridRoot N) M) (upperSign N) M
  have h (i : ℕ) : strikeMass (fun _ => 1) (headRows N b) i =
      ((strikeOn (headRows N b) i).card:ℤ) := by simp [strikeMass]
  rw [sum_congr rfl (fun i _ => h i),sum_congr rfl
    (fun _ hi => shear_strike_charge h2 hb (refund_label hi)),sum_sub_distrib] at ht
  simp only [stripRefund,stripContact,stripBill,stripStarts,stripRest,Nat.cast_sum,Nat.cast_add]
  linarith only [ht,ha,hc]

theorem signed_strip_floor (h2 : 2 ≤ b) (hb : N < (b+1)^3) (hm : 1 ≤ M) :
    let A := headRows N b
    let C := ∑ x ∈ A, missedLowerRepeats (gridRoot N) x
    (max 0 ((A.card:ℚ) - (A.filter Nat.Prime).card + C + stripRefund N b M -
      stripContact N b M - stripStarts N b M))^2 ≤ stripRate N b M * stripCost N b M := by
  intro A C
  have h : (bandRead N b (gridRoot N):ℚ) + C = (A.filter Nat.Prime).card := by
    have he := band_read_terminal hb
    rw [←Nat.cast_sum] at he
    dsimp only [A,C]
    exact_mod_cast he
  have hd : (A.card:ℚ) + stripRefund N b M ≤ bandRead N b (gridRoot N) +
      stripContact N b M + stripStarts N b M + stripRest N b M := by
    exact_mod_cast signed_strip_balance h2 hb hm
  apply le_trans _ (strip_cs N b M)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) (by linarith only [h,hd])) 2

/-- Integer threshold with actual start costs and the signed contacts.
    Only the rate needs to be bounded. The shell size does not enter as
    an approximation for either of the two costs. -/
theorem signed_strip_obstruction (h2 : 2 ≤ b) (hb : N < (b+1)^3) (hm : 1 ≤ M)
    (hr : stripRate N b M ≤ 3/10) (hx : ¬ FirstWave.ShellPrime N) :
    let A := headRows N b
    let C := ∑ x ∈ A, missedLowerRepeats (gridRoot N) x
    10*(A.card + C + stripRefund N b M - (stripContact N b M + stripStarts N b M))^2 ≤
      3*stripCost N b M := by
  intro A C
  have hp : A.filter Nat.Prime = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x h => ?_
    obtain ⟨hu,hp⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hu).1
    exact hx ⟨x,hp,hl,by nlinarith only [hu]⟩
  have ht := (signed_strip_floor h2 hb hm).trans
    (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  change (max 0 ((A.card:ℚ) - (A.filter Nat.Prime).card + C + stripRefund N b M -
    stripContact N b M - stripStarts N b M))^2 ≤ 3/10 * stripCost N b M at ht
  rw [hp,card_empty,Nat.cast_zero,sub_zero] at ht
  rcases le_total (A.card+C+stripRefund N b M) (stripContact N b M+stripStarts N b M) with h|h
  · simp [Nat.sub_eq_zero_of_le h]
  suffices (10:ℚ)*((↑(A.card+C+stripRefund N b M-(stripContact N b M+stripStarts N b M):ℕ):ℚ))^2 ≤
      3*stripCost N b M by exact_mod_cast this
  rw [Nat.cast_sub h]
  push_cast
  have hv : (stripContact N b M:ℚ)+stripStarts N b M ≤
      A.card+(C:ℚ)+stripRefund N b M := by exact_mod_cast h
  rw [max_eq_right (by linarith only [hv])] at ht
  linarith only [ht]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
