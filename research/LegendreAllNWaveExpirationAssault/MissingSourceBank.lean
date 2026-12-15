import SignedCrest
import VerticalCrest
import OrderedPayments
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.limits.PureNDyadicPrimeSupply
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open Goldbach.limits.PureNDyadicPrimeSupply

def absentSources (N x : ℕ) :=
  (derivedGeneratorFinset x).filter fun p => N < p ∧ firstMark x p = 0

theorem absent_subset {N x : ℕ} (hu : x ≤ shellTop N) :
    absentSources N x ⊆ oldExterior N := by
  intro p hp
  obtain ⟨ha,hl,hb⟩ := mem_filter.mp hp
  obtain ⟨he,hq⟩ := mem_derivedGeneratorFinset_iff_prime.mp ha
  refine mem_filter.mpr ⟨mem_derivedGeneratorFinset_iff_prime.mpr ⟨?_,hq⟩,hl⟩
  by_contra! hg
  have ha' := crest_middle_vanishes hq.pos he ((Nat.div_le_div_right hu).trans_lt hg) le_rfl
  have h := first_cast x p
  rw [ha',Nat.div_self hq.pos,hb] at h
  norm_num [crest30] at h

theorem crest_prefix_divides (x : ℕ) : depthProduct x (firstMark x) ∣ crestValue x := by
  rw [← Nat.factorization_le_iff_dvd (depth_pos _ _).ne' (crest_pos _).ne']
  intro p
  by_cases hp : p.Prime
  · rw [depth_at hp,crest_split _ hp]
    split <;> simp
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- The missing first-level generators carry the primorial mass left
over after the full factorial crest and the square-horizon head. -/
theorem absent_product (N x : ℕ) :
    primorialUpTo x ≤ crestValue x * 4^N * ∏ p ∈ absentSources N x, p := by
  let S := derivedGeneratorFinset x
  have hsmall : ∏ p ∈ S.filter (· ≤ N), p ≤ 4^N := by
    have hs : S.filter (· ≤ N) ⊆ derivedGeneratorFinset N := by
      intro p hp
      obtain ⟨h,hl⟩ := mem_filter.mp hp
      exact mem_derivedGeneratorFinset_iff_prime.mpr ⟨hl,
        (mem_derivedGeneratorFinset_iff_prime.mp h).2⟩
    exact (prod_le_prod_of_subset_of_one_le hs (fun _ h _ =>
      (mem_derivedGeneratorFinset_iff_prime.mp h).2.pos)).trans (odd_primorial_le_four_pow N)
  have hc := Nat.le_of_dvd (crest_pos x) (crest_prefix_divides x)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hsmall))
  unfold absentSources depthProduct S primorialUpTo
  rw [prod_filter,prod_filter,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod fun p hp => ?_
  have hpos := (mem_derivedGeneratorFinset_iff_prime.mp hp).2.pos
  rcases le_or_gt p N with h|h
  · rw [ite_eq_left h,ite_eq_right (fun he => h.not_gt he.1),mul_one]
    exact Nat.le_mul_of_pos_left _ (pow_pos hpos _)
  rw [ite_eq_right h.not_ge,mul_one]
  by_cases ha : firstMark x p = 0
  · simp [h,ha]
  rw [ite_eq_right (fun he => ha he.2),mul_one]
  exact Nat.le_self_pow ha p

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
