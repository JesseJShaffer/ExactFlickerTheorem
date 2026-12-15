import TowerExteriorRead
import AnalyticBankTower
import AnalyticSignedHead
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

theorem tower_gain_covers (B z : ℕ) :
    (∑ x ∈ towerCells B z, 1/(x:ℝ)) ≤ headGain z := by
  have hi : ∀ d ∈ towerCells B z, d.primeFactors ∈ (pulseBank z).powerset :=
    fun _ h => mem_powerset.mpr (mem_filter.mp h).2
  have he : headGain z = ∏ p ∈ pulseBank z, (1+(((p-1:ℕ):ℝ))⁻¹) := by
    refine prod_congr rfl fun p hp => ?_
    have h := (mem_filter.mp hp).2
    have hh : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h.one_lt)
    rw [Nat.cast_sub h.one_le,Nat.cast_one]
    field_simp
    ring
  rw [he,prod_one_add,←sum_fiberwise_of_maps_to hi]
  refine sum_le_sum fun s hs => ?_
  have h := (radical_fiber_inv_sum_eq_inv_phi s
    (fun _ h => (mem_filter.mp (mem_powerset.mp hs h)).2) B).2
  refine le_trans (b := ∑ m ∈ Icc 1 B with m.primeFactors = s, 1/(m:ℝ)) ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset ..))
      (fun _ _ _ => by positivity)
  rw [prod_inv_distrib]
  simpa only [phiProd,Rat.cast_sum,Rat.cast_inv,Rat.cast_div,Rat.cast_one,Rat.cast_prod,
    Rat.cast_natCast,one_div] using (Rat.cast_le (K := ℝ)).mpr h

theorem exterior_axis_read (z : ℕ) :
    (∑ x ∈ towerOutside z, 1/(x:ℝ)) ≤
      ∑ u ∈ Icc 1 z, recipPrimeSum z (z*z/u) / (u:ℝ) := by
  let f : (Σ _ : ℕ, ℕ) → ℝ := fun a => 1 / (↑(a.snd*a.fst:ℕ):ℝ)
  have he : (∑ x ∈ towerOutside z, 1/(x:ℝ)) ≤ ∑ a ∈ towerFibers z, f a := by
    apply sum_le_sum_of_injOn towerAddress (tower_address_injective z)
    · exact image_subset_iff.mpr fun _ h => (tower_gpf_address h).1
    · intro x hx
      simp only [f,(tower_gpf_address hx).2,le_refl]
    · intro a _ _
      unfold f
      positivity
  refine he.trans ?_
  rw [towerFibers,sum_sigma]
  refine sum_le_sum fun u _ => ?_
  rw [recipPrimeSum,div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun p _ => ?_
  simp only [f,Nat.cast_mul,div_eq_mul_inv,mul_inv,one_mul,le_refl]

theorem joint_tower_cover (z : ℕ) :
    (harmonicQ (z*z):ℝ) ≤ headGain z +
      ∑ u ∈ Icc 1 z, recipPrimeSum z (z*z/u) / (u:ℝ) := by
  rw [harmonicQ,Rat.cast_sum]
  simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_one]
  rw [←sum_filter_add_sum_filter_not _ (fun x => x.primeFactors ⊆ pulseBank z)]
  exact add_le_add (tower_gain_covers _ _) (exterior_axis_read z)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
