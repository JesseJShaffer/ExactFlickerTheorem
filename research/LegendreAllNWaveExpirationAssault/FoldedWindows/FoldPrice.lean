import FoldedColumns
import NewtonFold
import FoldRays
import SquareBitmapCost
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
variable {N r x : ℕ} {S : Finset ℕ} {α : Type} [DecidableEq α]

/-- A price that requires neither a list of primes nor a primality test. -/
def squarePrice (N r : ℕ) (S : Finset ℕ) :=
  ∑ t ∈ Ioc r N, (clippedQuotients N (t^2) S).card

theorem short_fold_price (hs : S ⊆ shellSet N) (hr : r^3 ≤ N*N) (label : ℕ → α) :
    foldReading N r S label ≤ ((shellSet N).filter Nat.Prime).card + squarePrice N r S := by
  let A := fun t : ℕ => S.filter (t^2 ∣ ·)
  have hi : S ∩ litRows N r ⊆ (shellSet N).filter Nat.Prime ∪ (Ioc r N).biUnion A := by
    intro x hx
    obtain ⟨hs',hl⟩ := mem_inter.mp hx
    obtain ⟨hi,hf⟩ := mem_filter.mp hl
    obtain ⟨ha,hu⟩ := mem_Ioc.mp hi
    obtain ⟨hd,_,he,_⟩ := shell_newton hi
    rcases le_or_gt (sqRootAmpNat x) r with hh|hh
    · have hlt : sqRootAmpNat x < sqFreeKernelNat x := by
        apply lt_of_not_ge
        intro h
        have hl := Nat.mul_le_mul (h.trans hh) (Nat.pow_le_pow_left hh 2)
        rw [he,← pow_succ'] at hl
        exact ha.not_ge (hl.trans hr)
      exact mem_union_left _ (mem_filter.mpr ⟨hi,short_fold_prime hi hf hlt hh⟩)
    have ht : sqRootAmpNat x ≤ N := by
      apply le_of_not_gt
      intro ht
      have hg := Nat.mul_le_mul hd.le (Nat.pow_le_pow_left ht 2)
      rw [one_mul,he] at hg
      nlinarith only [hg,hu]
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_Ioc.mpr ⟨hh,ht⟩,
      mem_filter.mpr ⟨hs',(dvd_mul_left _ _).trans (dvd_of_eq he)⟩⟩)
  have hc : ((Ioc r N).biUnion A).card ≤ squarePrice N r S := by
    refine (card_biUnion_le).trans (sum_le_sum fun t ht => ?_)
    exact (clipped_quotient_card hs (pow_pos (Nat.zero_lt_of_lt (mem_Ioc.mp ht).1) 2)).ge
  exact (fold_reading_le hs r label).trans ((card_le_card hi).trans
    ((card_union_le ..).trans (Nat.add_le_add_left hc _)))

theorem fold_ray_price (hs : S ⊆ shellSet N) (r : ℕ) (label : ℕ → α) :
    foldReading N r S label ≤ ((shellSet N).filter Nat.Prime).card +
      (smallRays N).card + (midRays N r).card := by
  have hm := (card_union_le ((shellSet N).filter Nat.Prime) (smallKernelRows N)).trans
    (Nat.add_le_add_left kernel_ray_injection _)
  exact (fold_reading_le hs r label).trans ((card_le_card
    (inter_subset_right.trans fold_cover)).trans
      ((card_union_le ..).trans (Nat.add_le_add_right hm _)))

theorem cube_fold_price (hs : S ⊆ shellSet N) (label : ℕ → α) :
    foldReading N (gridRoot N) S label ≤ ((shellSet N).filter Nat.Prime).card +
      (smallRays N).card := by
  simpa [midRays] using
    fold_ray_price hs (gridRoot N) label

/-- Stop the square recursion anywhere below the cube rung. -/
theorem fold_uniform_error (hs : S ⊆ shellSet N)
    (hr : 1 ≤ r) (hz : r ≤ gridRoot N) (label : ℕ → α) :
    foldReading N r S label + 2*N/gridRoot N ≤
    ((shellSet N).filter Nat.Prime).card + (smallRays N).card +
      2*N/r + (gridRoot N - r) := by
  have hh : (midRays N r).card ≤ ∑ t ∈ Ioc r (gridRoot N), (2*N/t^2 + 1) := by
    apply card_biUnion_le.trans
    exact sum_le_sum fun _ ht =>
      clipped_multiples (pow_pos (Nat.zero_lt_of_lt (mem_Ioc.mp ht).1) _)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc] at hh
  linarith only [fold_ray_price hs r label,hh,square_floors (2*N) hr hz]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
