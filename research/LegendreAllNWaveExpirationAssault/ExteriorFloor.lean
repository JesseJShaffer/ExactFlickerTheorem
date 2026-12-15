import ShellOctaves
import ShellPressure
import SignedCrest
import VerticalCrest
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.limits.PureNDyadicPrimeSupply
import PrimePulseGenerator.FactorialPrimorialGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

open FirstWave Goldbach.limits.PureNDyadicPrimeSupply
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

/-- A common prefix at both endpoints. The self-hit band is absent. -/
def exteriorPhase (N x : ℕ) :=
  depthProduct (shellTop N/6) (fun p => if N < p then firstMark x p else 0)

theorem exterior_split (N x : ℕ) :
    exteriorPhase N x ≤ depthProduct (shellTop N/6) (firstMark x) ∧
    depthProduct (shellTop N/6) (firstMark x) ≤ 4^N * exteriorPhase N x := by
  let V := shellTop N/6
  have hv : ∀ p ∈ derivedGeneratorFinset V, Nat.Prime p :=
    fun _ h => (mem_derivedGeneratorFinset_iff_prime.mp h).2
  constructor
  · refine prod_le_prod fun p hp => Nat.pow_le_pow_right (hv p hp).pos ?_
    split <;> simp
  let low := (derivedGeneratorFinset V).filter (fun p => ¬ N < p)
  have hh : low ⊆ derivedGeneratorFinset N := by
    intro p h
    obtain ⟨hs,he⟩ := mem_filter.mp h
    exact mem_derivedGeneratorFinset_iff_prime.mpr ⟨le_of_not_gt he,hv _ hs⟩
  have hl : (∏ p ∈ low, p) ≤ primorialUpTo N :=
    prod_le_prod_of_subset_of_one_le hh (fun _ hp _ =>
      (mem_derivedGeneratorFinset_iff_prime.mp hp).2.pos)
  apply le_trans _ (Nat.mul_le_mul_right _ (hl.trans (odd_primorial_le_four_pow N)))
  unfold low
  rw [prod_filter,exteriorPhase,depthProduct,depthProduct,← prod_mul_distrib]
  refine prod_le_prod fun p hp => ?_
  by_cases h : N < p
  · simp [h]
  · have ha : firstMark x p ≤ 1 := by
      rcases crest_values (x/p) with e|e <;> simp [firstMark,e]
    simpa [h] using Nat.pow_le_pow_right (hv _ hp).pos ha

theorem empty_shell_first {N : ℕ} (hN : 2^25 ≤ N) (hd : ¬ShellPrime N) :
    2^(2*N+N/5) * depthProduct (shellTop N/6) (firstMark (N*N)) <
      depthProduct (shellTop N/6) (firstMark (shellTop N)) := by
  obtain ⟨hb,hu⟩ := icbrtNat_spec (shellTop N)
  have hf := shell_forward_price hN hb
  have hg := empty_forces_pressure (show 2 ≤ N by linarith) hu hd
  have ha := (Nat.mul_lt_mul_of_pos_right hf
    (depth_pos (shellTop N/6) (firstMark (N*N)))).trans_le hg
  rw [mul_right_comm (crestValue (N*N)) _ ((shellTop N * N)^_),
    mul_assoc (crestValue (N*N) * _) (2^_)] at ha
  exact Nat.lt_of_mul_lt_mul_left ha

/-- Any counterexample past the explicit threshold has exponential net
excess on the exterior carrier alone, after paying every small prime. -/
theorem empty_shell_exterior {N : ℕ} (hN : 2^25 ≤ N) (hd : ¬ShellPrime N) :
    2^(N/5) * exteriorPhase N (N*N) < exteriorPhase N (shellTop N) := by
  have h := (Nat.mul_le_mul_left (2^(2*N+N/5)) (exterior_split N (N*N)).1).trans_lt
    ((empty_shell_first hN hd).trans_le (exterior_split N (shellTop N)).2)
  rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 by norm_num,mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
