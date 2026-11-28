module

public import RiemannHypothesis.Research.FrequencyDiskBisectionEquivalenceEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PrimeRailCombinedFrequencyAndTentEngine

open ExactFlickerTheorem.RiemannHypothesis.Research
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open HigherDegJensenHyperbolicityBridge AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open RealZeroJensenTransferEngine PhysicalThetaJensenEquivalenceBridge FrequencyDiskBisectionEquivalenceEngine
open scoped Classical

@[expose] public section

/-- The three completed physical waveforms, with the principal factor twice. -/
noncomputable def combinedFrequency (t : ℂ) : ℂ :=
  thetaFrequency .xi t ^ 2 * thetaFrequency .chi4 t * thetaFrequency .chi12 t

/-- Positive multiplicities in this product preserve the union of the three zero sets. -/
theorem combinedFrequency_zero (t : ℂ) :
    combinedFrequency t = 0 ↔ ∃ f : Family, thetaFrequency f t = 0 := by
  simp only [combinedFrequency, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨.xi, h⟩
    · exact ⟨.chi4, h⟩
    · exact ⟨.chi12, h⟩
  · rintro ⟨f, hf⟩
    cases f with
    | xi => exact Or.inl (Or.inl hf)
    | chi4 => exact Or.inl (Or.inr hf)
    | chi12 => exact Or.inr hf

/-- A single product receiver detects every Jensen shift and degree in the three families. -/
theorem all_families_iff_combined_real :
    (∀ f : Family, AllJensenHyperbolicContract f.gamma) ↔
      ∀ t : ℂ, combinedFrequency t = 0 → t.im = 0 := by
  constructor
  · intro h t ht
    obtain ⟨f, hf⟩ := (combinedFrequency_zero t).mp ht
    exact (all_jensen_iff_frequency_real f).mp (h f) t hf
  · intro h f
    exact (all_jensen_iff_frequency_real f).mpr fun t ht =>
      h t ((combinedFrequency_zero t).mpr ⟨f, ht⟩)

/-- Coincident zeros add all three analytic orders, with the principal order doubled. -/
theorem combinedFrequency_order (t : ℂ) :
    analyticOrderAt combinedFrequency t =
      2 • analyticOrderAt (thetaFrequency .xi) t + analyticOrderAt (thetaFrequency .chi4) t +
      analyticOrderAt (thetaFrequency .chi12) t := by
  have h (f : Family) : AnalyticAt ℂ (thetaFrequency f) t :=
    frequency_analytic f Set.univ t (Set.mem_univ _)
  change analyticOrderAt ((thetaFrequency .xi)^2 * thetaFrequency .chi4 * thetaFrequency .chi12) t = _
  rw [analyticOrderAt_mul (((h .xi).pow 2).mul (h .chi4)) (h .chi12),
    analyticOrderAt_mul ((h .xi).pow 2) (h .chi4), analyticOrderAt_pow (h .xi)]

/-- The geometric mean in the Riesz residue dominates the shifted squared ordinate. -/
theorem residue_denominator (y : ℝ) (hy : 0 ≤ y) :
    y + 3/4 ≤ Real.sqrt ((y+1/4)*(y+9/4)) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  nlinarith

/-- A three-moment polynomial majorizes the shifted reciprocal at every positive address. -/
theorem reciprocal_three_moments (c u : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) :
    u/(1+c*u) ≤ u-c*u^2+c^2*u^3 := by
  apply (div_le_iff₀ (by positivity : 0 < 1+c*u)).mpr
  nlinarith only [show 0 ≤ c^3*u^4 by positivity]

/-- The published Dirichlet right-half-plane statement supplies the principal family at modulus one. -/
theorem all_families_of_dirichlet_right
    (hdir : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0) (f : Family) :
    AllJensenHyperbolicContract f.gamma := by
  apply (all_jensen_iff_real_zeros f).mpr
  intro w hw
  have hz (s : ℂ) (hs : 1/2+(0:ℝ) < s.re) (h1 : s ≠ 1) : riemannZeta s ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      hdir 1 (1 : DirichletCharacter ℂ 1) s (by linarith) (Or.inr h1)
  exact (square_zero_location
    (family_square_nonzero_right 0 le_rfl hz (by simpa using hdir) f) hw).1

/-- Exact chord debit of a physical positive-part pulse at a relative address u. -/
theorem chord_tent (u v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (1-v)*max (-u) 0 + v*max (1-u) 0 - max (v-u) 0 =
      max 0 (min (v*(1-u)) ((1-v)*u)) := by
  by_cases h0 : u ≤ 0
  · rw [max_eq_left (by linarith : 0 ≤ -u), max_eq_left (by linarith : 0 ≤ 1-u),
      max_eq_left (by linarith : 0 ≤ v-u), max_eq_left (min_le_right _ _ |>.trans
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0))]
    ring
  by_cases h1 : 1 ≤ u
  · rw [max_eq_right (by linarith : -u ≤ 0), max_eq_right (by linarith : 1-u ≤ 0),
      max_eq_right (by linarith : v-u ≤ 0), max_eq_left (min_le_left _ _ |>.trans
        (mul_nonpos_of_nonneg_of_nonpos hv (by linarith)))]
    ring
  rw [max_eq_right (by linarith : -u ≤ 0), max_eq_left (by linarith : 0 ≤ 1-u),
    max_eq_right (le_min (mul_nonneg hv (by linarith)) (mul_nonneg (by linarith) (by linarith)))]
  by_cases huv : u ≤ v
  · rw [max_eq_left (by linarith : 0 ≤ v-u), min_eq_right (by nlinarith)]
    ring
  · rw [max_eq_right (by linarith : v-u ≤ 0), min_eq_left (by nlinarith)]
    ring

/-- The normalized deficit per source is bounded by v(1-v), also at the cell endpoints. -/
theorem chord_tent_le (u v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    max 0 (min (v*(1-u)) ((1-v)*u)) ≤ v*(1-v) := by
  apply max_le (mul_nonneg hv (by linarith))
  rcases le_total u v with huv | hvu
  · exact (min_le_right _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hv')])
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by linarith) hv)

/-- Sum the local chord debit over a finite physical carrier with its nonnegative masses. -/
theorem finite_chord_debit {ι : Type*} (C : Finset ι) (u mass : ι → ℝ)
    (hm : ∀ i ∈ C, 0 ≤ mass i) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (∑ i ∈ C, mass i * ((1-v)*max (-u i) 0 + v*max (1-u i) 0 - max (v-u i) 0)) ≤
      (∑ i ∈ C, mass i) * (v*(1-v)) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [chord_tent _ _ hv hv']
  exact mul_le_mul_of_nonneg_left (chord_tent_le _ _ hv hv') (hm i hi)

/-- Endpoint margins above a convex comparison suffice after charging the chord debit. -/
theorem inside_cell_floor {A B X a b x v d : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hA : d ≤ A-a) (hB : d ≤ B-b) (hcurve : x ≤ (1-v)*a+v*b)
    (hpulse : (1-v)*A+v*B-X ≤ d) : x ≤ X := by
  nlinarith only [hcurve, hpulse, mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hA),
    mul_nonneg hv (sub_nonneg.mpr hB)]

/-- Fourth-power prefix anchors have a cubically bounded local gap. -/
theorem quartic_anchor_width (W m : ℝ) (hW : 0 ≤ W) (hm : 1 ≤ m) :
    W*(m+1)^4-W*m^4 ≤ 15*W*m^3 := by
  have h2 : m ≤ m^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m by linarith)]
  have h3 : m^2 ≤ m^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg m)]
  have h : (m+1)^4-m^4 ≤ 15*m^3 := by nlinarith
  nlinarith [mul_nonneg hW (sub_nonneg.mpr h)]

/-- Interpolation across an arbitrary run of k missing multiplier addresses. -/
theorem quartic_gap_width {W m k : ℝ} (hW : 0 ≤ W) (hk : 0 ≤ k) (hkm : k ≤ m) :
    W*(m+k)^4-W*m^4 ≤ 15*W*m^3*k := by
  have hm := hk.trans hkm
  have h : 4*m^3 + 6*m^2*k + 4*m*k^2 + k^3 ≤ 15*m^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hkm) (sq_nonneg m),
      mul_nonneg (sub_nonneg.mpr hkm) (mul_nonneg hm hk),
      mul_nonneg (sub_nonneg.mpr hkm) (sq_nonneg k)]
  calc
    _ = W*k*(4*m^3 + 6*m^2*k + 4*m*k^2 + k^3) := by ring
    _ ≤ W*k*(15*m^3) := mul_le_mul_of_nonneg_left h (mul_nonneg hW hk)
    _ = _ := by ring

/-- Chord excess of the principal quadratic when interpolating upper endpoint bounds. -/
theorem principal_chord_excess (a b v : ℝ) :
    (1-v)*a^2/2 + v*b^2/2 - ((1-v)*a+v*b)^2/2 = (b-a)^2*v*(1-v)/2 := by ring

end

#print axioms combinedFrequency_zero
#print axioms all_families_iff_combined_real
#print axioms combinedFrequency_order
#print axioms residue_denominator
#print axioms reciprocal_three_moments
#print axioms all_families_of_dirichlet_right
#print axioms chord_tent
#print axioms chord_tent_le
#print axioms finite_chord_debit
#print axioms inside_cell_floor
#print axioms quartic_anchor_width
#print axioms quartic_gap_width
#print axioms principal_chord_excess

end ExactFlickerTheorem.RiemannHypothesis.Research.PrimeRailCombinedFrequencyAndTentEngine
