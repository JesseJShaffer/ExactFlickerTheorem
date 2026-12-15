import OwnerPairPressure
import OwnerSweep
import ContactPriorPrice
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {A : Finset ℕ} {a : ℚ} {b N y : ℕ}

theorem sweep_log_tick (ha : 0 < a) (A : Finset ℕ) (p : ℕ)
    (hd : 200*((priorOwner A (p+1)).card:ℝ) ≤ 3*(a:ℝ)) :
    Real.log ((a:ℝ) + (ownerRest A p).card) -
      Real.log ((a:ℝ) + (ownerRest A (p+1)).card) ≤
        203/200 * (sweepShare A a (p+1):ℝ) := by
  let B : ℝ := a + (ownerRest A (p+1)).card
  let d : ℝ := (priorOwner A (p+1)).card
  have hb : 0 < B := by unfold B; positivity
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hh : 200*d ≤ 3*B := by
    unfold d B
    linarith only [hd,Nat.cast_nonneg (α:=ℝ) (ownerRest A (p+1)).card]
  have h := Real.log_le_sub_one_of_pos (div_pos (add_pos_of_pos_of_nonneg hb hd0) hb)
  rw [Real.log_div (by positivity) hb.ne'] at h
  have hi : (a:ℝ) + (ownerRest A p).card = B+d := by
    rw [←owner_sweep_tick, Nat.cast_add,←add_assoc]
  rw [sweepShare,sweepWidth,Nat.add_sub_cancel,Rat.cast_div,Rat.cast_add,
    Rat.cast_natCast,Rat.cast_natCast,hi]
  change Real.log (B+d) - Real.log B ≤ 203/200 * (d/(B+d))
  refine h.trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh hd0]

/-- At every stage use the actual remaining carrier before the next strike. -/
theorem sweep_log_bound (ha : 0 < a) (hA : A ⊆ shellSet N) (hby : b ≤ y)
    (hd : ∀ p ∈ gapPrimes b y, 200*((priorOwner A p).card:ℝ) ≤ 3*(a:ℝ)) :
    Real.log ((a:ℝ) + (ownerRest A b).card) - Real.log ((a:ℝ) + (ownerRest A y).card)
      ≤ 203/200 * ((∑ p ∈ gapPrimes b y, sweepShare A a p:ℚ):ℝ) := by
  induction y, hby using Nat.le_induction with
  | base => simp [gapPrimes]
  | succ y hby ih =>
    have hi : gapPrimes b y ⊆ gapPrimes b (y+1) := by
      intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,Nat.le_succ_of_le
        (mem_Ioc.mp hm).2⟩,hp⟩
    have hi' := ih fun p h => hd p (hi h)
    have he : Ioc b (y+1) = insert (y+1) (Ioc b y) :=
      (insert_Ioc_right_eq_Ioc_succ hby).symm
    rw [gapPrimes,he,filter_insert]
    by_cases hp : (y+1).Prime
    · have ht := sweep_log_tick ha A y (hd _ (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨Nat.lt_succ_of_le hby,le_rfl⟩,hp⟩))
      rw [ite_eq_left hp,sum_insert (fun h => (Nat.not_succ_le_self y) (mem_Ioc.mp (mem_filter.mp h).1).2),Rat.cast_add]
      unfold gapPrimes at hi'
      linarith only [ht,hi']
    have he' := owner_sweep_tick A y
    rw [owner_sweep_skip hA hp,card_empty,add_zero] at he'
    rw [he',ite_eq_right hp]
    exact hi'

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
