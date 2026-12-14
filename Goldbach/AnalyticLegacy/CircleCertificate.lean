import Goldbach.Research.TernaryContinuance.ThreevenMURBand
import Goldbach.Research.PairedFTDMWave
import Mathlib.Analysis.Fourier.AddCircle

/-! The real-circle cubic coefficient of a finite prime signal. All arcs use
normalized Haar measure on ℝ/ℤ. A strict major/minor comparison at N yields
three primes at N, including repeated summands. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.AnalyticLegacy.CircleCertificate

open MeasureTheory AddCircle
open Goldbach.TernaryCrossover (IsThreeUnifiedPrimeSum)
open Goldbach.Research.PairedFTDMWave (pulseRSC pulse_species_prime_iff)
open Goldbach.Research.TernaryContinuance (factRem k_band_prime_iff ternary_through_109783779)
open ExactSpecies.ExactSpecies_canonicalDefinitions (classify5Tuple)

abbrev Torus := AddCircle (1 : ℝ)

/-- A finite band of the native pulse classifier, with its prime seeds. -/
def receivedPrimes (A X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter fun p => classify5Tuple (pulseRSC A p) = .P_A

theorem mem_receivedPrimes {A X p : ℕ} :
    p ∈ receivedPrimes A X ↔ (2 ≤ p ∧ p ≤ X) ∧ p.Prime := by
  simp only [receivedPrimes, Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  exact fun h => pulse_species_prime_iff A p h.1

noncomputable def signal (S : Finset ℕ) (w : ℕ → ℂ) (x : Torus) : ℂ :=
  ∑ p ∈ S, w p * fourier (p : ℤ) x

private theorem continuous_signal (S : Finset ℕ) (w : ℕ → ℂ) : Continuous (signal S w) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous

private theorem circle_integrable {F : Type*} [NormedAddCommGroup F] {f : Torus → F}
    (hc : Continuous f) : Integrable f haarAddCircle := by
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

abbrev Triple := (ℕ × ℕ) × ℕ

private def frequency (u : Triple) : ℕ := u.1.1 + u.1.2 + u.2

private def weight (w : ℕ → ℂ) (u : Triple) : ℂ := w u.1.1 * w u.1.2 * w u.2

private theorem cubic_expansion (S : Finset ℕ) (w : ℕ → ℂ) :
    (fun x => signal S w x ^ 3) =
      ∑ u ∈ (S ×ˢ S) ×ˢ S, (fun x : Torus => weight w u * fourier (frequency u : ℤ) x) := by
  funext x
  simp only [signal, pow_succ, pow_zero, one_mul, Finset.sum_apply, Finset.sum_product,
    Finset.sum_mul, Finset.mul_sum, weight, frequency, Nat.cast_add, fourier_add]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  ac_rfl

/-- The cubic Fourier coefficient counts the ordered triples at this
exact integer frequency with their chosen weights. -/
theorem cubic_coefficient (S : Finset ℕ) (w : ℕ → ℂ) (N : ℕ) :
    fourierCoeff (fun x => signal S w x ^ 3) (N : ℤ) =
      ∑ u ∈ (S ×ˢ S) ×ˢ S, if u.1.1 + u.1.2 + u.2 = N then w u.1.1 * w u.1.2 * w u.2 else 0 := by
  rw [cubic_expansion, fourierCoeff.sum ((S ×ˢ S) ×ˢ S)
    (fun u x => weight w u * fourier (frequency u : ℤ) x) (fun u _ =>
    circle_integrable (continuous_const.mul (fourier (frequency u : ℤ)).continuous)),
    Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  change weight w u * (if (N : ℤ) = (frequency u : ℤ) then 1 else 0) =
    if frequency u = N then weight w u else 0
  by_cases h : frequency u = N
  · simp [h]
  · have hn : (N : ℤ) ≠ (frequency u : ℤ) := fun e => h (Nat.cast_injective e.symm)
    rw [ite_eq_right hn, ite_eq_right h, mul_zero]

noncomputable def arcIntegral (S : Finset ℕ) (w : ℕ → ℂ) (N : ℕ) (arc : Set Torus) : ℂ :=
  ∫ x in arc, fourier (-(N : ℤ)) x * signal S w x ^ 3 ∂haarAddCircle

/-- The third copy supplies the supremum factor in the minor-arc bound. -/
theorem cubic_minor_bound (S : Finset ℕ) (w : ℕ → ℂ) (N : ℕ) {arc : Set Torus}
    (ha : MeasurableSet arc) (U : ℝ) (hU : ∀ x ∈ arc, ‖signal S w x‖ ≤ U) :
    ‖arcIntegral S w N arc‖ ≤ U * ∫ x in arc, ‖signal S w x‖ ^ 2 ∂haarAddCircle := by
  have hs := continuous_signal S w
  have hc := (fourier (-(N : ℤ)) (T := (1 : ℝ))).continuous.mul (hs.pow 3)
  calc
    _ ≤ ∫ x in arc, ‖fourier (-(N : ℤ)) x * signal S w x ^ 3‖ ∂haarAddCircle :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in arc, U * ‖signal S w x‖ ^ 2 ∂haarAddCircle := by
      apply setIntegral_mono_on (circle_integrable hc.norm).integrableOn
        (circle_integrable (continuous_const.mul (hs.norm.pow 2))).integrableOn ha
      intro x hx
      change ‖fourier (-(N : ℤ)) x * signal S w x ^ 3‖ ≤ U * ‖signal S w x‖ ^ 2
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, norm_pow,
        pow_succ, mul_comm (‖signal S w x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hU x hx) (sq_nonneg _)
    _ = _ := integral_const_mul U _

/-- A pointwise strict arc margin for a prime-supported signal produces an
actual three-prime witness. Complex or signed weights are allowed. -/
theorem ternary_of_arc_margin {N : ℕ} (S : Finset ℕ) (w : ℕ → ℂ)
    (hS : ∀ p ∈ S, p.Prime) (major : Set Torus) (hm : MeasurableSet major)
    (U : ℝ) (hU : ∀ x ∈ majorᶜ, ‖signal S w x‖ ≤ U)
    (hmargin : U * (∫ x in majorᶜ, ‖signal S w x‖ ^ 2 ∂haarAddCircle) <
      ‖arcIntegral S w N major‖) : IsThreeUnifiedPrimeSum N := by
  have hs := continuous_signal S w
  have hsplit : arcIntegral S w N major + arcIntegral S w N majorᶜ =
      fourierCoeff (fun x => signal S w x ^ 3) (N : ℤ) :=
    integral_add_compl hm (circle_integrable ((fourier (-(N : ℤ))).continuous.mul (hs.pow 3)))
  have hne : fourierCoeff (fun x => signal S w x ^ 3) (N : ℤ) ≠ 0 := by
    intro hzero
    rw [hzero] at hsplit
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hsplit)
    rw [norm_neg] at hnorm
    exact ((cubic_minor_bound S w N hm.compl U hU).trans_lt hmargin).ne hnorm.symm
  rw [cubic_coefficient] at hne
  obtain ⟨⟨⟨p, q⟩, r⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hpq, hr⟩ := Finset.mem_product.mp hmem
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
  by_cases htarget : p + q + r = N
  · exact ⟨p, q, r, hS p hp, hS q hq, hS r hr, htarget⟩
  · simp [htarget] at hterm

/-- Charge a target triple just once when one or more inputs are composite
or units. This permits a von Mangoldt signal that also reads higher powers. -/
noncomputable def nonprimeWeight (S : Finset ℕ) (w : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ u ∈ (S ×ˢ S) ×ˢ S, if u.1.1 + u.1.2 + u.2 = N ∧
    ¬ (u.1.1.Prime ∧ u.1.2.Prime ∧ u.2.Prime) then ‖w u.1.1 * w u.1.2 * w u.2‖ else 0

/-- For a signal supported on primes and prime powers, deduct the actual
weight of the nonprime triples before reading the three-prime conclusion. -/
theorem ternary_after_nonprime_weight {N : ℕ} (S : Finset ℕ) (w : ℕ → ℂ)
    (major : Set Torus) (hm : MeasurableSet major) (U : ℝ)
    (hU : ∀ x ∈ majorᶜ, ‖signal S w x‖ ≤ U)
    (hmargin : U * (∫ x in majorᶜ, ‖signal S w x‖ ^ 2 ∂haarAddCircle) + nonprimeWeight S w N <
      ‖arcIntegral S w N major‖) : IsThreeUnifiedPrimeSum N := by
  by_contra hno
  have hweight : ‖fourierCoeff (fun x => signal S w x ^ 3) (N : ℤ)‖ ≤ nonprimeWeight S w N := by
    rw [cubic_coefficient, nonprimeWeight]
    apply (norm_sum_le ..).trans
    apply Finset.sum_le_sum
    rintro ⟨⟨p, q⟩, r⟩ _
    by_cases hn : p + q + r = N
    · have hbad : ¬ (p.Prime ∧ q.Prime ∧ r.Prime) :=
        fun ⟨hp, hq, hr⟩ => hno ⟨p, q, r, hp, hq, hr, hn⟩
      simp [hn, hbad]
    · simp [hn]
  have hsplit : arcIntegral S w N major + arcIntegral S w N majorᶜ =
      fourierCoeff (fun x => signal S w x ^ 3) (N : ℤ) :=
    integral_add_compl hm (circle_integrable
      ((fourier (-(N : ℤ))).continuous.mul ((continuous_signal S w).pow 3)))
  have hn := norm_sub_le (fourierCoeff (fun x => signal S w x ^ 3) (N : ℤ)) (arcIntegral S w N majorᶜ)
  rw [← eq_sub_of_add_eq hsplit] at hn
  linarith [cubic_minor_bound S w N hm.compl U hU]

/-- The roughness threshold and shell order may vary with the individual
input. The factorial test supplies prime support for the continuous cubic theorem. -/
theorem ternary_of_factorial_arc_margin {N : ℕ} (S : Finset ℕ) (w : ℕ → ℂ)
    (rows : ∀ n ∈ S, ∃ p k, 5 ≤ p ∧ 3 ≤ k ∧ p ≤ n.minFac ∧
      p ^ (k - 1) ≤ n ∧ n < p ^ k ∧ factRem 1 n (p ^ (k - 1) - 1) ≠ 0)
    (major : Set Torus) (hm : MeasurableSet major)
    (U : ℝ) (hU : ∀ x ∈ majorᶜ, ‖signal S w x‖ ≤ U)
    (hmargin : U * (∫ x in majorᶜ, ‖signal S w x‖ ^ 2 ∂haarAddCircle) <
      ‖arcIntegral S w N major‖) : IsThreeUnifiedPrimeSum N := by
  apply ternary_of_arc_margin S w _ major hm U hU hmargin
  intro n hn
  obtain ⟨p, k, hp, hk, hr, hlo, hhi, hrem⟩ := rows n hn
  exact (k_band_prime_iff hp hk hr hlo hhi).mpr hrem

/-- The finite prefix supplies the lower handoff. The remaining hypothesis
specifies a genuine strict margin for each larger odd N on a received band. -/
theorem ternary_from_received_tail
    (tail : ∀ N : ℕ, 109783779 < N → N % 2 = 1 →
      ∃ (A X : ℕ) (w : ℕ → ℂ) (major : Set Torus) (U : ℝ),
        MeasurableSet major ∧ (∀ x ∈ majorᶜ, ‖signal (receivedPrimes A X) w x‖ ≤ U) ∧
        U * (∫ x in majorᶜ, ‖signal (receivedPrimes A X) w x‖ ^ 2 ∂haarAddCircle) <
          ‖arcIntegral (receivedPrimes A X) w N major‖) :
    ∀ N : ℕ, 7 ≤ N → N % 2 = 1 → IsThreeUnifiedPrimeSum N := by
  intro N hlo hodd
  by_cases hi : N ≤ 109783779
  · exact ternary_through_109783779 hlo hi hodd
  · obtain ⟨A, X, w, major, U, hm, hU, hmargin⟩ := tail N (lt_of_not_ge hi) hodd
    exact ternary_of_arc_margin _ w (fun _ hp => (mem_receivedPrimes.mp hp).2) major hm U hU hmargin

end ExactFlickerTheorem.Goldbach.AnalyticLegacy.CircleCertificate
