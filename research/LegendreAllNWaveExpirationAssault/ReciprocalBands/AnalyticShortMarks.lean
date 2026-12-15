import ReciprocalIndexedPrice
import ReciprocalLocalMark
import ReciprocalRootWindows
import AnalyticTerminalBill
import AnalyticRootCost
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import ExactSpecies.RSC_canonicalDefinitions
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset ExactSpecies.RSC_canonicalDefinitions
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {N D r j : ℕ} {T : Finset ℕ}

/-- Uniform cost per complete ordered set of short sources. -/
theorem short_mark_unit_price (hd : 1 ≤ D) (hw : D^(j+2) ≤ N)
    (hl : 30 ≤ Real.log D) (ht : N < (D+1)^5)
    (hh : T ∈ powersetCard j (gapPrimes r D)) :
    (((shortMarkedRows N r D j).filter (fun x => localMark D x = T)).card:ℝ) * Real.log N ≤
      11*N*(∏ p ∈ T, 1/(p:ℝ)) := by
  let m := ∏ p ∈ T, p
  have hp : 0 < m := prod_pos fun p h => (mem_filter.mp ((mem_powersetCard.mp hh).1 h)).2.pos
  have hs : m * D^2 ≤ N := by
    rw [pow_add] at hw
    refine (Nat.mul_le_mul_right _ ?_).trans hw
    rw [← (mem_powersetCard.mp hh).2]
    exact prod_le_pow_card T id D fun p h =>
      (mem_Ioc.mp (mem_filter.mp ((mem_powersetCard.mp hh).1 h)).1).2
  let a : ℝ := harmonicQ D
  have h1 : 30 ≤ a := hl.trans ((Real.log_le_log (by positivity)
    (le_add_of_nonneg_right zero_le_one)).trans (log_rung_below D))
  have h2 : a ≤ (D:ℝ)^2 := by
    have h : 1 ≤ (D:ℝ) := by exact_mod_cast hd
    exact (root_harmonic_upper D).trans (by nlinarith)
  have h3 : (D:ℝ)^2 ≤ N*(1/(m:ℝ)) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hs
  have h4 : Real.log N ≤ 5*a := by
    have hn : 0 < N := lt_of_lt_of_le (by positivity) hs
    have h := Real.log_le_log (by positivity : 0 < (N:ℝ))
      (show (N:ℝ) ≤ ((D:ℝ)+1)^5 by exact_mod_cast ht.le)
    rw [Real.log_pow] at h
    norm_num at h
    unfold a
    linarith only [h,log_rung_below D]
  let B : ℝ := ((shortMarkedRows N r D j).filter (fun x => localMark D x = T)).card
  have h5 : B*a^2 ≤ 2*N*(1/(m:ℝ))*a + (a+4*(D:ℝ)^2) :=
    (mul_le_mul_of_nonneg_right (show B ≤ _ from
      (Rat.cast_le (K := ℝ)).mpr (short_mark_column (N:=N) hd hh) |>.trans_eq rfl)
      (sq_nonneg a)).trans (terminal_column_bound N D hp)
  have h6 : 5*(B*a) ≤ 11*(N*(1/(m:ℝ))) := by
    apply le_of_mul_le_mul_right _ (by linarith only [h1] : 0 < a)
    linarith only [h5,h2,h3,show 0 ≤ (N:ℝ)*(1/m) by positivity,mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (N:ℝ)*(1/m) by positivity)]
  have h7 : 0 ≤ B := by unfold B; positivity
  have hp' : ∏ p ∈ T, 1/(p:ℝ) = 1/(m:ℝ) := by simp only [m,one_div,Nat.cast_prod,prod_inv_distrib]
  rw [hp']
  linarith only [h6,mul_le_mul_of_nonneg_left h4 h7]

theorem short_mark_total (hd : 1 ≤ D) (hw : D^(j+2) ≤ N)
    (hl : 30 ≤ Real.log D) (ht : N < (D+1)^5) (r : ℕ) :
    ((shortMarkedRows N r D j).card:ℝ) * Real.log N * j.factorial ≤
      11*N*(recipPrimeSum r D)^j := by
  let z := fun p : ℕ => 1/(p:ℝ)
  let S := gapPrimes r D
  let A := shortMarkedRows N r D j
  have he : ∑ T ∈ powersetCard j S, ((A.filter (fun x => localMark D x = T)).card:ℝ) =
      (A.card:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to (s := A) (g := localMark D) (t := powersetCard j S)
        (fun _ h => short_mark_bank h) (fun _ => (1:ℝ))
  have h := sum_le_sum (s := powersetCard j S) fun T h =>
    short_mark_unit_price hd hw hl ht h
  rw [←sum_mul,he,←mul_sum,←indexed_face_price] at h
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg j.factorial)).trans ?_
  rw [mul_assoc,mul_comm _ (j.factorial:ℝ)]
  exact mul_le_mul_of_nonneg_left (indexed_factorial_ceiling S z (by intro p; unfold z; positivity)
    j) (by positivity)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
