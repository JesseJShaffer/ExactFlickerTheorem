import Goldbach.Research.LegendreKorialShear.TensorProjection
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreKorialShear.PairBandRead
import Goldbach.Research.LegendreKorialShear.MixedShearCells
import Goldbach.Research.LegendreKorialShear.PhaseSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b p q : ℕ}

theorem joint_single_cell (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) (hq : q ∈ gapPrimes (gridRoot N) N) :
    jointCount (headRows N b) p q = if q ∈ shearRow N b p then 1 else 0 := by
  let S := strikeOn (strikeOn (headRows N b) p) q
  have hv (x : ℕ) (hx : x ∈ S) : q ∈ outerBand N x := by
    obtain ⟨ha,hd⟩ := mem_filter.mp hx
    rw [← read_upper_band (mem_filter.mp ha).1]
    exact mem_filter.mpr ⟨hq,hd⟩
  have hc : S.card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    exact by_contra fun h => disjoint_left.mp (shear_disjoint h2 hb hp
      (mem_filter.mp hx).1 (mem_filter.mp hy).1 h) (hv x hx) (hv y hy)
  have he : q ∈ shearRow N b p ↔ 0 < S.card := by
    rw [shear_row_union h2 hb hp,mem_biUnion,card_pos]
    constructor
    · rintro ⟨x,hx,h⟩
      rw [← read_upper_band (mem_filter.mp hx).1] at h
      exact ⟨x,mem_filter.mpr ⟨hx,(mem_filter.mp h).2⟩⟩
    rintro ⟨x,hx⟩
    exact ⟨x,(mem_filter.mp hx).1,hv x hx⟩
  change (S.card : ℚ) = _
  split
  · next h => rw [le_antisymm hc (he.mp h),Nat.cast_one]
  · next h => rw [Nat.eq_zero_of_not_pos (mt he.mpr h),Nat.cast_zero]

def tensorBase (N b : ℕ) : ℤ :=
  let A := headRows N b
  (A.card:ℤ) + (∑ x ∈ A, (missedLowerRepeats (gridRoot N) x:ℤ)) -
    (∑ p ∈ gapPrimes b (gridRoot N), ((strikeOn A p).card:ℤ)) -
    (∑ q ∈ gapPrimes (gridRoot N) N, ((strikeOn A q).card:ℤ))

theorem tensor_prime_account (h2 : 2 ≤ b) (hb : N < (b+1)^3) :
    ((headRows N b).filter Nat.Prime).card =
      (tensorBase N b:ℚ) + ∑ q ∈ gapPrimes (gridRoot N) N,
        ∑ p ∈ gapPrimes b (gridRoot N), jointCount (headRows N b) p q := by
  let A := headRows N b
  let S := gapPrimes b (gridRoot N)
  let T := gapPrimes (gridRoot N) N
  have h (p : ℕ) (hp : p ∈ S) :
      ∑ q ∈ T, jointCount A p q = ((shearRow N b p).card:ℚ) := by
    rw [sum_congr rfl (fun _ hq => joint_single_cell h2 hb hp hq),sum_boole]
    congr 1
    exact congrArg card (filter_mem_eq_inter.trans
      (inter_eq_right.mpr (filter_subset _ _)))
  have e := band_read_split b (grid_root_le N)
  rw [sum_congr rfl (fun _ hp => shear_strike_charge h2 hb hp),sum_sub_distrib] at e
  have hh (q : ℕ) : strikeMass (fun _ => 1) A q = ((strikeOn A q).card:ℤ) := by
    simp [strikeMass]
  rw [sum_congr rfl (fun q _ => hh q)] at e
  rw [sum_comm,sum_congr rfl h]
  suffices (((headRows N b).filter Nat.Prime).card:ℤ) =
      tensorBase N b + ∑ p ∈ S, ((shearRow N b p).card:ℤ) by exact_mod_cast this
  dsimp only [S,A] at *
  unfold tensorBase
  dsimp only
  linarith only [band_read_terminal hb,e]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
