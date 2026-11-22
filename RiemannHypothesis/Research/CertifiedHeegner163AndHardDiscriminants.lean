module

public import RiemannHypothesis.Research.CertifiedSiegelAntiderivEngineP8

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.SiegelCrossoverPositivityEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngineP8
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelAntiderivEngineP8

@[expose] public section

-- ============================================================================
-- SECTION 1: PRIMALITY WITNESSES & FOUR POINTWISE-POSITIVE HARD PRIMES
--            (`d = -79`, `d = +29` [`RH-GUARD-11`], `d = -59`, `d = -83`)
-- ============================================================================

/-- Primality witness `Fact (Nat.Prime 29)`. -/
theorem fact_prime29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩
/-- Primality witness `Fact (Nat.Prime 59)`. -/
theorem fact_prime59 : Fact (Nat.Prime 59) := ⟨by norm_num⟩
/-- Primality witness `Fact (Nat.Prime 79)`. -/
theorem fact_prime79 : Fact (Nat.Prime 79) := ⟨by norm_num⟩
/-- Primality witness `Fact (Nat.Prime 83)`. -/
theorem fact_prime83 : Fact (Nat.Prime 83) := ⟨by norm_num⟩
/-- Primality witness `Fact (Nat.Prime 163)`. -/
theorem fact_prime163 : Fact (Nat.Prime 163) := ⟨by norm_num⟩

private def vals79 : List ℤ := [1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1]
private def vals29 : List ℤ := [1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1]
private def vals59 : List ℤ := [1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1]
private def vals83 : List ℤ := [1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1]
private def vals53 : List ℤ := [1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1]

private theorem cert_prime_neg79 :
    letI := fact_prime79
    CertifiedNoSiegelZero 79 (oddPrimeQuadCharC 79) (fun n => quadraticChar (ZMod 79) (n : ZMod 79)) := by
  have := fact_prime79
  have hp := oddPrimeQuadCharC_primitive_and_lift 79 (by norm_num)
  have hodd : (oddPrimeQuadCharC 79).Odd := hp.2.2.2.1 (by norm_num)
  have hpar : (oddPrimeQuadCharC 79).Even ↔ false = true :=
    ⟨fun he => False.elim ((oddPrimeQuadCharC 79).not_even_and_odd ⟨he, hodd⟩), by simp⟩
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 79) (n : ZMod 79)
  have hvals : ∀ n : ℕ, 1 ≤ n → n ≤ 18 → χZ (n : ℤ) = vals79.getD (n - 1) 0 :=
    quadChar_eq_of_checkQuadList (p := 79) (by norm_num) (by norm_num) vals79 [78, 70, 0, 77, 59, 0, 0, 61, 76, 57, 66, 0, 48, 0, 0, 75, 0, 52] rfl
  have hb0 := exp_neg_bracket_p8 79 0 1 1 104056828 104056830 96101332 96101335 104056828 104056830 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hab := tierA_abel_p8 (by norm_num) hp.2.2.2.2 false hpar 18 (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) 96101332 96101335 61 21205451 59256919 347442478
    hb0.1 hb0.2.1 vals79 hvals [100000000, 277508116, 59256919, 279550107, 472070057, 322900199, 219120992, 284440432, 321816613, 341324533, 350633921, 346564901, 348196011, 347595705, 347392710, 347455798, 347437744, 347442478] rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < realParityTheta 79 χZ (if (oddPrimeQuadCharC 79).Even then .even0 else .odd1) t :=
    fun t ht => hab t (by norm_num; exact ht)
  have hd := unconditional_noSiegelZero_of_realTheta_cert (by norm_num) hp.1 hp.2.1 hp.2.2.2.2
    (hpos 1 le_rfl).ne' (noSiegelZero_of_pos_all (by norm_num) hp.2.2.2.2 hpos)
  exact ⟨hp.1, hp.2.1, hd.1, hp.2.2.2.2, hd.2.1, hd.2.2.1, hd.2.2.2⟩

private theorem cert_prime_pos29 :
    letI := fact_prime29
    CertifiedNoSiegelZero 29 (oddPrimeQuadCharC 29) (fun n => quadraticChar (ZMod 29) (n : ZMod 29)) := by
  have := fact_prime29
  have hp := oddPrimeQuadCharC_primitive_and_lift 29 (by norm_num)
  have hpar : (oddPrimeQuadCharC 29).Even ↔ true = true := ⟨fun _ => rfl, fun _ => hp.2.2.1 (by norm_num)⟩
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 29) (n : ZMod 29)
  have hvals : ∀ n : ℕ, 1 ≤ n → n ≤ 12 → χZ (n : ℤ) = vals29.getD (n - 1) 0 :=
    quadChar_eq_of_checkQuadList (p := 29) (by norm_num) (by norm_num) vals29 [28, 0, 0, 27, 18, 21, 23, 0, 26, 0, 0, 0] rfl
  have hb0 := exp_neg_bracket_p8 29 0 1 1 111441628 111441633 89733071 89733076 111441628 111441633 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb1 := exp_neg_bracket_p8 29 0 21 20 114073947 114073953 87662430 87662436 114073947 114073953 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := exp_neg_bracket_p8 29 0 11 10 117187738 117187745 85333154 85333161 117187738 117187745 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbx0 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 true hpar 12 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) (by norm_num) 89733076 87662430 (1921656) 2 5366847 hb0.2.1 hb1.1 vals29 hvals rfl rfl rfl (by norm_num)
  have hbx1 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 true hpar 12 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((21 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) (by norm_num) 87662436 85333154 (5859426) 1 2857365 hb1.2.1 hb2.1 vals29 hvals rfl rfl rfl (by norm_num)
  have hab := tierA_abel_p8 (by norm_num) hp.2.2.2.2 true hpar 12 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((11 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) 85333154 85333161 1 1380962 9747241 21666353 hb2.1 hb2.2.1 vals29 hvals [100000000, 37862539, 9747241, 19010565, 21232989, 21621248, 21670639, 21666063, 21666371, 21666355, 21666354, 21666353] rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < realParityTheta 29 χZ (if (oddPrimeQuadCharC 29).Even then .even0 else .odd1) t := fun t ht => by
    by_cases hc0 : t ≤ (((21 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx0 t ⟨by norm_num; exact ht, hc0⟩; norm_num at hlb; linarith
    by_cases hc1 : t ≤ (((11 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx1 t ⟨le_of_not_ge hc0, hc1⟩; norm_num at hlb; linarith
    exact hab t (le_of_not_ge hc1)
  have hd := unconditional_noSiegelZero_of_realTheta_cert (by norm_num) hp.1 hp.2.1 hp.2.2.2.2
    (hpos 1 le_rfl).ne' (noSiegelZero_of_pos_all (by norm_num) hp.2.2.2.2 hpos)
  exact ⟨hp.1, hp.2.1, hd.1, hp.2.2.2.2, hd.2.1, hd.2.2.1, hd.2.2.2⟩

private theorem cert_prime_neg59 :
    letI := fact_prime59
    CertifiedNoSiegelZero 59 (oddPrimeQuadCharC 59) (fun n => quadraticChar (ZMod 59) (n : ZMod 59)) := by
  have := fact_prime59
  have hp := oddPrimeQuadCharC_primitive_and_lift 59 (by norm_num)
  have hodd : (oddPrimeQuadCharC 59).Odd := hp.2.2.2.1 (by norm_num)
  have hpar : (oddPrimeQuadCharC 59).Even ↔ false = true := ⟨fun he => False.elim ((oddPrimeQuadCharC 59).not_even_and_odd ⟨he, hodd⟩), by simp⟩
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 59) (n : ZMod 59)
  have hvals : ∀ n : ℕ, 1 ≤ n → n ≤ 18 → χZ (n : ℤ) = vals59.getD (n - 1) 0 :=
    quadChar_eq_of_checkQuadList (p := 59) (by norm_num) (by norm_num) vals59 [58, 0, 48, 57, 51, 0, 40, 0, 56, 0, 0, 37, 0, 0, 30, 55, 31, 0] rfl
  have hb0 := exp_neg_bracket_p8 59 0 1 1 105469046 105469048 94814546 94814549 105469046 105469048 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb1 := exp_neg_bracket_p8 59 0 89 80 108498251 108498255 92167380 92167385 108498251 108498255 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := exp_neg_bracket_p8 59 0 49 40 112739124 112739130 88700347 88700353 112739124 112739130 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 := exp_neg_bracket_p8 59 0 107 80 118578062 118578069 84332626 84332632 118578062 118578069 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb4 := exp_neg_bracket_p8 59 0 29 20 126538967 126538978 79027033 79027040 126538967 126538978 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbx0 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 18 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) (by norm_num) 94814549 92167380 (140598715) 1 12535005 hb0.2.1 hb1.1 vals59 hvals rfl rfl rfl (by norm_num)
  have hbx1 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 18 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((89 : ℕ) : ℝ) / ((80 : ℕ) : ℝ)) ^ 4) (by norm_num) 92167385 88700347 (95535150) 1 4154451 hb1.2.1 hb2.1 vals59 hvals rfl rfl rfl (by norm_num)
  have hbx2 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 18 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((49 : ℕ) : ℝ) / ((40 : ℕ) : ℝ)) ^ 4) (by norm_num) 88700353 84332626 (50279058) 1 931299 hb2.2.1 hb3.1 vals59 hvals rfl rfl rfl (by norm_num)
  have hbx3 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 18 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((107 : ℕ) : ℝ) / ((80 : ℕ) : ℝ)) ^ 4) (by norm_num) 84332632 79027033 (23272529) 1 129967 hb3.2.1 hb4.1 vals59 hvals rfl rfl rfl (by norm_num)
  have hab := tierA_abel_p8 (by norm_num) hp.2.2.2.2 false hpar 18 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((29 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) 79027033 79027040 1 10311 1290910 60252640 hb4.1 hb4.2.1 vals59 hvals [100000000, 1290910, 46928914, 58642638, 60402933, 60244329, 60253002, 60252706, 60252706, 60252696, 60252685, 60252685, 60252672, 60252658, 60252658, 60252658, 60252658, 60252640] rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < realParityTheta 59 χZ (if (oddPrimeQuadCharC 59).Even then .even0 else .odd1) t := fun t ht => by
    by_cases hc0 : t ≤ (((89 : ℕ) : ℝ) / ((80 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx0 t ⟨by norm_num; exact ht, hc0⟩; norm_num at hlb; linarith
    by_cases hc1 : t ≤ (((49 : ℕ) : ℝ) / ((40 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx1 t ⟨le_of_not_ge hc0, hc1⟩; norm_num at hlb; linarith
    by_cases hc2 : t ≤ (((107 : ℕ) : ℝ) / ((80 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx2 t ⟨le_of_not_ge hc1, hc2⟩; norm_num at hlb; linarith
    by_cases hc3 : t ≤ (((29 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx3 t ⟨le_of_not_ge hc2, hc3⟩; norm_num at hlb; linarith
    exact hab t (le_of_not_ge hc3)
  have hd := unconditional_noSiegelZero_of_realTheta_cert (by norm_num) hp.1 hp.2.1 hp.2.2.2.2
    (hpos 1 le_rfl).ne' (noSiegelZero_of_pos_all (by norm_num) hp.2.2.2.2 hpos)
  exact ⟨hp.1, hp.2.1, hd.1, hp.2.2.2.2, hd.2.1, hd.2.2.1, hd.2.2.2⟩

private theorem cert_prime_neg83 :
    letI := fact_prime83
    CertifiedNoSiegelZero 83 (oddPrimeQuadCharC 83) (fun n => quadraticChar (ZMod 83) (n : ZMod 83)) := by
  have := fact_prime83
  have hp := oddPrimeQuadCharC_primitive_and_lift 83 (by norm_num)
  have hodd : (oddPrimeQuadCharC 83).Odd := hp.2.2.2.1 (by norm_num)
  have hpar : (oddPrimeQuadCharC 83).Even ↔ false = true := ⟨fun he => False.elim ((oddPrimeQuadCharC 83).not_even_and_odd ⟨he, hodd⟩), by simp⟩
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 83) (n : ZMod 83)
  have hvals : ∀ n : ℕ, 1 ≤ n → n ≤ 20 → χZ (n : ℤ) = vals83.getD (n - 1) 0 :=
    quadChar_eq_of_checkQuadList (p := 83) (by norm_num) (by norm_num) vals83 [82, 0, 70, 81, 0, 0, 67, 0, 80, 50, 54, 57, 0, 0, 0, 79, 73, 0, 0, 0] rfl
  have hb0 := exp_neg_bracket_p8 83 0 1 1 103857596 103857598 96285685 96285688 103857596 103857598 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb1 := exp_neg_bracket_p8 83 0 26 25 104527471 104527474 95668627 95668631 104527471 104527474 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := exp_neg_bracket_p8 83 0 27 25 105284412 105284415 94980819 94980823 105284412 105284415 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 := exp_neg_bracket_p8 83 0 113 100 106365836 106365839 94015147 94015150 106365836 106365839 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb4 := exp_neg_bracket_p8 83 0 6 5 108164908 108164912 92451422 92451427 108164908 108164912 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb5 := exp_neg_bracket_p8 83 0 32 25 110694523 110694527 90338703 90338707 110694523 110694527 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb6 := exp_neg_bracket_p8 83 0 69 50 114714233 114714239 87173136 87173141 114714233 114714239 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb7 := exp_neg_bracket_p8 83 0 149 100 120509600 120509609 82980934 82980941 120509600 120509609 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb8 := exp_neg_bracket_p8 83 0 8 5 128153307 128153318 78031534 78031541 128153307 128153318 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbx0 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 20 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) (by norm_num) 96285688 95668627 (24203663) 6 19640606 hb0.2.1 hb1.1 vals83 hvals rfl rfl rfl (by norm_num)
  have hbx1 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 20 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((26 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) (by norm_num) 95668631 94980819 (35179225) 1 14896737 hb1.2.1 hb2.1 vals83 hvals rfl rfl rfl (by norm_num)
  have hbx2 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 20 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((27 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) (by norm_num) 94980823 94015147 (33484423) 1 10923079 hb2.2.1 hb3.1 vals83 hvals rfl rfl rfl (by norm_num)
  have hbx3 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 20 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((113 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) (by norm_num) 94015150 92451422 (27780146) 1 7038943 hb3.2.1 hb4.1 vals83 hvals rfl rfl rfl (by norm_num)
  have hbx4 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 20 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4) (by norm_num) 92451427 90338703 (37151720) 1 3422047 hb4.2.1 hb5.1 vals83 hvals rfl rfl rfl (by norm_num)
  have hbx5 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 20 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((32 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) (by norm_num) 90338707 87173136 (30408795) 1 1266417 hb5.2.1 hb6.1 vals83 hvals rfl rfl rfl (by norm_num)
  have hbx6 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 20 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((69 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4) (by norm_num) 87173141 82980934 (23174041) 1 273185 hb6.2.1 hb7.1 vals83 hvals rfl rfl rfl (by norm_num)
  have hbx7 := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 20 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((149 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) (by norm_num) 82980941 78031534 (17494314) 1 32815 hb7.2.1 hb8.1 vals83 hvals rfl rfl rfl (by norm_num)
  have hab := tierA_abel_p8 (by norm_num) hp.2.2.2.2 false hpar 20 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((8 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4) 78031534 78031541 1 2332 4974416 54500413 hb8.1 hb8.2.1 vals83 hvals [100000000, 4974416, 46210970, 55896242, 54597702, 54495930, 54500648, 54500512, 54500512, 54500512, 54500512, 54500512, 54500499, 54500485, 54500470, 54500470, 54500470, 54500452, 54500433, 54500413] rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < realParityTheta 83 χZ (if (oddPrimeQuadCharC 83).Even then .even0 else .odd1) t := fun t ht => by
    by_cases hc0 : t ≤ (((26 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx0 t ⟨by norm_num; exact ht, hc0⟩; norm_num at hlb; linarith
    by_cases hc1 : t ≤ (((27 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx1 t ⟨le_of_not_ge hc0, hc1⟩; norm_num at hlb; linarith
    by_cases hc2 : t ≤ (((113 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx2 t ⟨le_of_not_ge hc1, hc2⟩; norm_num at hlb; linarith
    by_cases hc3 : t ≤ (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx3 t ⟨le_of_not_ge hc2, hc3⟩; norm_num at hlb; linarith
    by_cases hc4 : t ≤ (((32 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx4 t ⟨le_of_not_ge hc3, hc4⟩; norm_num at hlb; linarith
    by_cases hc5 : t ≤ (((69 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx5 t ⟨le_of_not_ge hc4, hc5⟩; norm_num at hlb; linarith
    by_cases hc6 : t ≤ (((149 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx6 t ⟨le_of_not_ge hc5, hc6⟩; norm_num at hlb; linarith
    by_cases hc7 : t ≤ (((8 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4
    · have hlb := hbx7 t ⟨le_of_not_ge hc6, hc7⟩; norm_num at hlb; linarith
    exact hab t (le_of_not_ge hc7)
  have hd := unconditional_noSiegelZero_of_realTheta_cert (by norm_num) hp.1 hp.2.1 hp.2.2.2.2
    (hpos 1 le_rfl).ne' (noSiegelZero_of_pos_all (by norm_num) hp.2.2.2.2 hpos)
  exact ⟨hp.1, hp.2.1, hd.1, hp.2.2.2.2, hd.2.1, hd.2.2.1, hd.2.2.2⟩

-- ============================================================================
-- SECTION 2: FIRST CERTIFIED EVEN INERT CHAMPION `d = +53` (`RH-GUARD-10b`, `Θ(1) < 0`)
-- ============================================================================

private theorem cert_prime_pos53 :
    letI := fact_prime53
    CertifiedNoSiegelZero 53 (oddPrimeQuadCharC 53) (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) := by
  have := fact_prime53
  have hp := oddPrimeQuadCharC_primitive_and_lift 53 (by norm_num)
  have hev : (oddPrimeQuadCharC 53).Even := hp.2.2.1 (by norm_num)
  have hpar : (oddPrimeQuadCharC 53).Even ↔ true = true := ⟨fun _ => rfl, fun _ => hev⟩
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 53) (n : ZMod 53)
  have hvals : ∀ n : ℕ, 1 ≤ n → n ≤ 14 → χZ (n : ℤ) = vals53.getD (n - 1) 0 :=
    quadChar_eq_of_checkQuadList (p := 53) (by norm_num) (by norm_num) vals53 [52, 0, 0, 51, 0, 35, 31, 0, 50, 40, 45, 0, 38, 0] rfl

  have hb0 := exp_neg_bracket_p8 53 0 1 1 106106733 106106736 94244723 94244727 106106733 106106736 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb1 := exp_neg_bracket_p8 53 0 5 4 115571030 115571036 86526869 86526875 115571030 115571036 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := exp_neg_bracket_p8 53 1 3 2 116188147 116188154 74075790 74075800 134996855 134996872 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 := exp_neg_bracket_p8 53 2 2 1 126756949 126756960 38735818 38735833 258158903 258158997 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb4 := exp_neg_bracket_p8 53 4 5 2 115571030 115571036 9872244 9872254 1012939978 1012940915 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgap_raw := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 true hpar 14 (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) (by norm_num)
    94244727 86526869 (-65510657) 163 15920951
    hb0.2.1 hb1.1 vals53 hvals rfl rfl rfl (by norm_num)
  have hgap : ∀ t ∈ Set.Icc (1 : ℝ) ((5 / 4 : ℝ) ^ 4), -(132 / 100 : ℝ) ≤ realParityTheta 53 χZ .even0 t := fun t ht => by
    have hlb := hgap_raw t ⟨by norm_num; exact ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩
    simp only [hev, ↓reduceIte] at hlb; norm_num at hlb; linarith
  have hab := tierA_abel_p8 (by norm_num) hp.2.2.2.2 true hpar 14 (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < (((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ 4) 86526869 86526875 1 1126373 3798049 12823225
    hb1.1 hb1.2.1 vals53 hvals [100000000, 35218193, 3798049, 15207500, 12105623, 12736993, 12833208, 12822229, 12823166, 12823225, 12823227, 12823226, 12823226, 12823225] rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hpos_all : ∀ t : ℝ, (5 / 4 : ℝ) ^ 4 ≤ t → 0 ≤ realParityTheta 53 χZ .even0 t := fun t ht => by
    have h := hab t (by simpa only [Nat.cast_ofNat] using ht); simp only [hev, ↓reduceIte] at h; exact h.le
  have hdvd53 : ∀ i : ℕ, i < 14 → (i + 1) ^ 2 ∣ 129859329600 := fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | (norm_num; done) | linarith

  have hf0 := even_antideriv_p8 (by norm_num) hp.2.2.2.2 hev 14 129859329600 (by norm_num) (by norm_num) (by norm_num) hdvd53 (by norm_num : (0 : ℝ) < (((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ 4) 86526869 86526875 (9092630819630767149) (9092632671126141842) 1 1126373 hb1.1 hb1.2.1 vals53 hvals rfl rfl rfl rfl (by norm_num)
  have hf1 := even_antideriv_p8 (by norm_num) hp.2.2.2.2 hev 14 129859329600 (by norm_num) (by norm_num) (by norm_num) hdvd53 (by norm_num : (0 : ℝ) < (((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ^ 4) 74075790 74075800 (8551421092847088027) (8551423241515947016) 1 9120 hb2.1 hb2.2.1 vals53 hvals rfl rfl rfl rfl (by norm_num)
  have hf2 := even_antideriv_p8 (by norm_num) hp.2.2.2.2 hev 14 129859329600 (by norm_num) (by norm_num) (by norm_num) hdvd53 (by norm_num : (0 : ℝ) < (((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) 38735818 38735833 (4956833079993099591) (4956835232540806696) 1 1 hb3.1 hb3.2.1 vals53 hvals rfl rfl rfl rfl (by norm_num)
  have hf3 := even_antideriv_p8 (by norm_num) hp.2.2.2.2 hev 14 129859329600 (by norm_num) (by norm_num) (by norm_num) hdvd53 (by norm_num : (0 : ℝ) < (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ^ 4) 9872244 9872254 (1281694580828066691) (1281695954219796196) 1 1 hb4.1 hb4.2.1 vals53 hvals rfl rfl rfl rfl (by norm_num)
  have heng := even_gap_tail_crossover_engine (by norm_num) hp.2.2.2.2 hev
  have hLp : (1 / (3 / 2 : ℝ) ^ 3) * (evenThetaAntideriv 53 χZ ((5 / 4 : ℝ) ^ 4) - evenThetaAntideriv 53 χZ ((3 / 2 : ℝ) ^ 4)) +
      (1 / (2 : ℝ) ^ 3) * (evenThetaAntideriv 53 χZ ((3 / 2 : ℝ) ^ 4) - evenThetaAntideriv 53 χZ ((2 : ℝ) ^ 4)) +
      (1 / (5 / 2 : ℝ) ^ 3) * (evenThetaAntideriv 53 χZ ((2 : ℝ) ^ 4) - evenThetaAntideriv 53 χZ ((5 / 2 : ℝ) ^ 4)) ≤
      ∫ t in Set.Ioi ((5 / 4 : ℝ) ^ 4), realParityTheta 53 χZ .even0 t * t ^ (-(3 / 4 : ℝ)) := by
    have htd := heng.2.2.2.1 (by norm_num : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ 4) (by norm_num : (5 / 4 : ℝ) ^ 4 ≤ (5 / 2 : ℝ) ^ 4)
      (fun t ht => hpos_all t (by linarith [show (5 / 4 : ℝ) ^ 4 ≤ (5 / 2 : ℝ) ^ 4 by norm_num]))
    rw [heng.2.2.1 (by norm_num : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ 4) (by norm_num : (5 / 4 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 4) (by norm_num),
      heng.2.2.1 (by norm_num : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ 4) (by norm_num : (5 / 4 : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ 4) (by norm_num)] at htd
    have hb_0 := heng.2.1 (by norm_num) (by norm_num : (5 / 4 : ℝ) ≤ 3 / 2) (fun t ht => hpos_all t ht.1)
    have hb_1 := heng.2.1 (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)
      (fun t ht => hpos_all t (by linarith [ht.1, show (5 / 4 : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ 4 by norm_num]))
    have hb_2 := heng.2.1 (by norm_num) (by norm_num : (2 : ℝ) ≤ 5 / 2)
      (fun t ht => hpos_all t (by linarith [ht.1, show (5 / 4 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 4 by norm_num]))
    linarith
  have hfac_p : 0 < 2 * (53 : ℝ) / Real.pi := by positivity
  have hLsum : (2 * (53 : ℝ) / Real.pi) * (6506 / 100000 : ℝ) ≤
      (1 / (3 / 2 : ℝ) ^ 3) * (evenThetaAntideriv 53 χZ ((5 / 4 : ℝ) ^ 4) - evenThetaAntideriv 53 χZ ((3 / 2 : ℝ) ^ 4)) +
      (1 / (2 : ℝ) ^ 3) * (evenThetaAntideriv 53 χZ ((3 / 2 : ℝ) ^ 4) - evenThetaAntideriv 53 χZ ((2 : ℝ) ^ 4)) +
      (1 / (5 / 2 : ℝ) ^ 3) * (evenThetaAntideriv 53 χZ ((2 : ℝ) ^ 4) - evenThetaAntideriv 53 χZ ((5 / 2 : ℝ) ^ 4)) := by
    have hd0 := antideriv_diff_ge (d := (41676 / 1000000 : ℝ)) hfac_p.le hf0.1 hf1.2 (by norm_num)
    have hd1 := antideriv_diff_ge (d := (276806 / 1000000 : ℝ)) hfac_p.le hf1.1 hf2.2 (by norm_num)
    have hd2 := antideriv_diff_ge (d := (283009 / 1000000 : ℝ)) hfac_p.le hf2.1 hf3.2 (by norm_num)
    have hE0 : (((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ 4 = (5 / 4 : ℝ) ^ 4 := by norm_num
    have hE1 : (((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ^ 4 = (3 / 2 : ℝ) ^ 4 := by norm_num
    have hE2 : (((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 = (2 : ℝ) ^ 4 := by norm_num
    have hE3 : (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ^ 4 = (5 / 2 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd0; rw [hE1, hE2] at hd1; rw [hE2, hE3] at hd2
    linarith
  have hpos_c : NoSiegelZeroPositivityContract (completedCharAbsorber 53 χZ .even0) :=
    heng.2.2.2.2 (by norm_num) (by norm_num) hgap hpos_all hLp
      (tierB_combine_pos_p8 (by norm_num) (by norm_num) hLsum (by norm_num))
  have hth1_neg : realParityTheta 53 χZ .even0 1 < 0 := certified_tierA_abel_four_and_even_guard10b_53.2.2.2.2
  have hd := unconditional_noSiegelZero_of_realTheta_cert (by norm_num) hp.1 hp.2.1 hp.2.2.2.2
    (by simp [hev]; exact hth1_neg.ne) (by simp [hev]; exact hpos_c)
  exact ⟨hp.1, hp.2.1, hd.1, hp.2.2.2.2, hd.2.1, hd.2.2.1, hd.2.2.2⟩

-- ============================================================================
-- SECTION 3: FINAL HEEGNER CLASS-NUMBER-1 CHAMPION `d = -163` (`Θ(1) < 0`)
-- ============================================================================

private def heegner163Vals : List ℤ :=
  [1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1]

private theorem heegner163_vals_spec :
    letI := fact_prime163
    ∀ n : ℕ, 1 ≤ n → n ≤ 26 →
      quadraticChar (ZMod 163) (n : ZMod 163) = heegner163Vals.getD (n - 1) 0 := by
  have := fact_prime163
  exact quadChar_eq_of_checkQuadList (p := 163) (by norm_num) (by norm_num) heegner163Vals
    [162, 0, 0, 161, 0, 150, 0, 0, 160, 93, 0, 0, 0, 103, 129, 159, 0, 0, 0, 0, 99, 115, 0, 137, 158, 134] rfl

private theorem heegner163_dvd26 : ∀ i : ℕ, i < 26 → (i + 1) ∣ 26771144400 := fun i hi => by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    first | (norm_num; done) | linarith

private theorem heegner163_dvd22 : ∀ i : ℕ, i < 22 → (i + 1) ∣ 232792560 := fun i hi => by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    first | (norm_num; done) | linarith

private theorem heegner163_neg_part1 :
    letI := fact_prime163
    let χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 163) (n : ZMod 163)
    realParityTheta 163 χZ .odd1 1 < 0 ∧
    (∀ t ∈ Set.Icc (1 : ℝ) ((149 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t ≤ 0) ∧
    (2 * (163 : ℝ) / Real.pi) * (-128183 / 1000000 : ℝ) ≤
      ∫ t in Set.Ioc (1 : ℝ) ((149 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
  have := fact_prime163
  have hp := oddPrimeQuadCharC_primitive_and_lift 163 (by norm_num)
  have hodd : (oddPrimeQuadCharC 163).Odd := hp.2.2.2.1 (by norm_num)
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 163) (n : ZMod 163)
  have hvals := heegner163_vals_spec
  have hχ2 : χZ 2 = -1 := hvals 2 (by norm_num) (by norm_num)
  have hbn0 := exp_neg_bracket_p8 163 0 1 1 101946050 101946052 98091096 98091099 101946050 101946052 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn1 := exp_neg_bracket_p8 163 0 107 100 102558555 102558556 97505272 97505274 102558555 102558556 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn2 := exp_neg_bracket_p8 163 0 57 50 103308791 103308793 96797181 96797184 103308791 103308793 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn3 := exp_neg_bracket_p8 163 0 121 100 104217993 104217995 95952719 95952721 104217993 104217995 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn4 := exp_neg_bracket_p8 163 0 32 25 105309884 105309887 94957845 94957849 105309884 105309887 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn5 := exp_neg_bracket_p8 163 0 27 20 106611082 106611085 93798876 93798880 106611082 106611085 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn6 := exp_neg_bracket_p8 163 0 71 50 108151605 108151609 92462794 92462798 108151605 108151609 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn7 := exp_neg_bracket_p8 163 0 149 100 109965492 109965496 90937615 90937619 109965492 109965496 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hneg0 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) (by norm_num) 98091099 97505272 102558556 (-93949678) 87 34644015 hbn0.2.1 hbn1.1 hbn1.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg1 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((107 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) (by norm_num) 97505274 96797181 103308793 (-116370049) 2 24919883 hbn1.2.1 hbn2.1 hbn2.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg2 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((57 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4) (by norm_num) 96797184 95952719 104217995 (-126836326) 1 16689755 hbn2.2.1 hbn3.1 hbn3.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg3 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((121 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) (by norm_num) 95952721 94957845 105309887 (-130718808) 1 10307454 hbn3.2.1 hbn4.1 hbn4.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg4 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((32 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) (by norm_num) 94957849 93798876 106611085 (-130856300) 1 5810292 hbn4.2.1 hbn5.1 hbn5.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg5 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((27 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) (by norm_num) 93798880 92462794 108151609 (-129129966) 1 2957136 hbn5.2.1 hbn6.1 hbn6.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg6 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((71 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4) (by norm_num) 92462798 90937615 109965496 (-126274203) 1 1343344 hbn6.2.1 hbn7.1 hbn7.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hfn0 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) 98091096 98091099 (837013945191503701) (837016803014678213) 80 34644015 hbn0.1 hbn0.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn1 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((107 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 97505272 97505274 (895625991172367203) (895627712266530905) 2 24919883 hbn1.1 hbn1.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn2 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((57 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4) 96797181 96797184 (954181966005982375) (954183777202829686) 1 16689755 hbn2.1 hbn2.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn3 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((121 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 95952719 95952721 (1012767386654621850) (1012768437730762921) 1 10307454 hbn3.1 hbn3.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn4 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((32 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) 94957845 94957849 (1071394700192988320) (1071396026484359961) 1 5810292 hbn4.1 hbn4.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn5 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((27 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) 93798876 93798880 (1129973234064253625) (1129974342135462586) 1 2957136 hbn5.1 hbn5.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn6 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((71 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4) 92462794 92462798 (1188414813498299060) (1188415851656451951) 1 1343344 hbn6.1 hbn6.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn7 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((149 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 90937615 90937619 (1246506593589277370) (1246507415986388941) 1 538143 hbn7.1 hbn7.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have heng := tierB_odd_crossover_box_positivity_engine (by norm_num) hp.2.2.2.2 hodd
  have hsp := oddTheta_weight_integral_split_and_tail_drop (by norm_num) hp.2.2.2.2
  have hfac_p : 0 < 2 * (163 : ℝ) / Real.pi := by positivity
  have hIn0 : (1 / (1 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-21895 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((1 : ℝ) ^ 4) ((107 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-21895 / 1000000 : ℝ)) hfac_p.le hfn0.1 hfn1.2 (by norm_num)
    have hE0 : (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 = (1 : ℝ) ^ 4 := by norm_num
    have hE1 : (((107 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (107 / 100 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg0 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn1 : (1 / (107 / 100 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-21874 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((107 / 100 : ℝ) ^ 4) ((57 / 50 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-21874 / 1000000 : ℝ)) hfac_p.le hfn1.1 hfn2.2 (by norm_num)
    have hE0 : (((107 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (107 / 100 : ℝ) ^ 4 := by norm_num
    have hE1 : (((57 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4 = (57 / 50 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg1 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn2 : (1 / (57 / 50 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-21885 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((57 / 50 : ℝ) ^ 4) ((121 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-21885 / 1000000 : ℝ)) hfac_p.le hfn2.1 hfn3.2 (by norm_num)
    have hE0 : (((57 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4 = (57 / 50 : ℝ) ^ 4 := by norm_num
    have hE1 : (((121 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (121 / 100 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg2 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn3 : (1 / (121 / 100 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-21900 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((121 / 100 : ℝ) ^ 4) ((32 / 25 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-21900 / 1000000 : ℝ)) hfac_p.le hfn3.1 hfn4.2 (by norm_num)
    have hE0 : (((121 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (121 / 100 : ℝ) ^ 4 := by norm_num
    have hE1 : (((32 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (32 / 25 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg3 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn4 : (1 / (32 / 25 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-21882 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((32 / 25 : ℝ) ^ 4) ((27 / 20 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-21882 / 1000000 : ℝ)) hfac_p.le hfn4.1 hfn5.2 (by norm_num)
    have hE0 : (((32 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (32 / 25 : ℝ) ^ 4 := by norm_num
    have hE1 : (((27 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4 = (27 / 20 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg4 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn5 : (1 / (27 / 20 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-21831 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((27 / 20 : ℝ) ^ 4) ((71 / 50 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-21831 / 1000000 : ℝ)) hfac_p.le hfn5.1 hfn6.2 (by norm_num)
    have hE0 : (((27 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4 = (27 / 20 : ℝ) ^ 4 := by norm_num
    have hE1 : (((71 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4 = (71 / 50 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg5 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn6 : (1 / (71 / 50 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-21700 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((71 / 50 : ℝ) ^ 4) ((149 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-21700 / 1000000 : ℝ)) hfac_p.le hfn6.1 hfn7.2 (by norm_num)
    have hE0 : (((71 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4 = (71 / 50 : ℝ) ^ 4 := by norm_num
    have hE1 : (((149 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (149 / 100 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg6 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  refine ⟨hneg0 1 ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro t ht
    by_cases hc0 : t ≤ (((107 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4
    · exact (hneg0 t ⟨by norm_num; exact ht.1, hc0⟩).le
    by_cases hc1 : t ≤ (((57 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4
    · exact (hneg1 t ⟨le_of_not_ge hc0, hc1⟩).le
    by_cases hc2 : t ≤ (((121 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4
    · exact (hneg2 t ⟨le_of_not_ge hc1, hc2⟩).le
    by_cases hc3 : t ≤ (((32 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4
    · exact (hneg3 t ⟨le_of_not_ge hc2, hc3⟩).le
    by_cases hc4 : t ≤ (((27 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4
    · exact (hneg4 t ⟨le_of_not_ge hc3, hc4⟩).le
    by_cases hc5 : t ≤ (((71 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4
    · exact (hneg5 t ⟨le_of_not_ge hc4, hc5⟩).le
    exact (hneg6 t ⟨le_of_not_ge hc5, by simpa only [Nat.cast_ofNat] using ht.2⟩).le
  · have h1eq : Set.Ioc (1 : ℝ) ((149 / 100 : ℝ) ^ 4) = Set.Ioc ((1 : ℝ) ^ 4) ((149 / 100 : ℝ) ^ 4) := by norm_num
    rw [h1eq]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (1 : ℝ) ^ 4) (by norm_num : (1 : ℝ) ^ 4 ≤ (71 / 50 : ℝ) ^ 4) (by norm_num : (71 / 50 : ℝ) ^ 4 ≤ (149 / 100 : ℝ) ^ 4)]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (1 : ℝ) ^ 4) (by norm_num : (1 : ℝ) ^ 4 ≤ (27 / 20 : ℝ) ^ 4) (by norm_num : (27 / 20 : ℝ) ^ 4 ≤ (71 / 50 : ℝ) ^ 4)]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (1 : ℝ) ^ 4) (by norm_num : (1 : ℝ) ^ 4 ≤ (32 / 25 : ℝ) ^ 4) (by norm_num : (32 / 25 : ℝ) ^ 4 ≤ (27 / 20 : ℝ) ^ 4)]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (1 : ℝ) ^ 4) (by norm_num : (1 : ℝ) ^ 4 ≤ (121 / 100 : ℝ) ^ 4) (by norm_num : (121 / 100 : ℝ) ^ 4 ≤ (32 / 25 : ℝ) ^ 4)]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (1 : ℝ) ^ 4) (by norm_num : (1 : ℝ) ^ 4 ≤ (57 / 50 : ℝ) ^ 4) (by norm_num : (57 / 50 : ℝ) ^ 4 ≤ (121 / 100 : ℝ) ^ 4)]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (1 : ℝ) ^ 4) (by norm_num : (1 : ℝ) ^ 4 ≤ (107 / 100 : ℝ) ^ 4) (by norm_num : (107 / 100 : ℝ) ^ 4 ≤ (57 / 50 : ℝ) ^ 4)]
    have hc : (-128183 / 1000000 : ℝ) ≤
        (1 / (1 : ℝ)) * (-21895 / 1000000 : ℝ) + (1 / (107 / 100 : ℝ)) * (-21874 / 1000000 : ℝ) +
        (1 / (57 / 50 : ℝ)) * (-21885 / 1000000 : ℝ) + (1 / (121 / 100 : ℝ)) * (-21900 / 1000000 : ℝ) +
        (1 / (32 / 25 : ℝ)) * (-21882 / 1000000 : ℝ) + (1 / (27 / 20 : ℝ)) * (-21831 / 1000000 : ℝ) +
        (1 / (71 / 50 : ℝ)) * (-21700 / 1000000 : ℝ) := by norm_num
    have hm := mul_le_mul_of_nonneg_left hc hfac_p.le
    linarith

private theorem heegner163_neg_part2 :
    letI := fact_prime163
    let χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 163) (n : ZMod 163)
    (∀ t ∈ Set.Icc ((149 / 100 : ℝ) ^ 4) ((199 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t ≤ 0) ∧
    (∀ t ∈ Set.Icc ((199 / 100 : ℝ) ^ 4) ((203 / 100 : ℝ) ^ 4), -(12 / 100 : ℝ) ≤ realParityTheta 163 χZ .odd1 t) ∧
    (2 * (163 : ℝ) / Real.pi) * (-63618 / 1000000 : ℝ) ≤
      ∫ t in Set.Ioc ((149 / 100 : ℝ) ^ 4) ((199 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
  have := fact_prime163
  have hp := oddPrimeQuadCharC_primitive_and_lift 163 (by norm_num)
  have hodd : (oddPrimeQuadCharC 163).Odd := hp.2.2.2.1 (by norm_num)
  have hpar : (oddPrimeQuadCharC 163).Even ↔ false = true :=
    ⟨fun he => False.elim ((oddPrimeQuadCharC 163).not_even_and_odd ⟨he, hodd⟩), by simp⟩
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 163) (n : ZMod 163)
  have hvals := heegner163_vals_spec
  have hχ2 : χZ 2 = -1 := hvals 2 (by norm_num) (by norm_num)
  have hbn7 := exp_neg_bracket_p8 163 0 149 100 109965492 109965496 90937615 90937619 109965492 109965496 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn8 := exp_neg_bracket_p8 163 0 39 25 112091572 112091578 89212768 89212774 112091572 112091578 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn9 := exp_neg_bracket_p8 163 0 163 100 114574422 114574428 87279510 87279516 114574422 114574428 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn10 := exp_neg_bracket_p8 163 0 17 10 117465535 117465542 85131348 85131354 117465535 117465542 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn11 := exp_neg_bracket_p8 163 0 177 100 120824790 120824798 82764466 82764473 120824790 120824798 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn12 := exp_neg_bracket_p8 163 0 46 25 124722265 124722275 80178139 80178147 124722265 124722275 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn13 := exp_neg_bracket_p8 163 1 191 100 113683995 113684001 77375113 77375123 129240507 129240521 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbn14 := exp_neg_bracket_p8 163 1 199 100 116314535 116314541 73914896 73914906 135290710 135290725 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp0 := exp_neg_bracket_p8 163 1 203 100 117780215 117780222 72086719 72086729 138721790 138721807 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hneg7 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((149 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) (by norm_num) 90937619 89212768 112091578 (-121807120) 1 538143 hbn7.2.1 hbn8.1 hbn8.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg8 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((39 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) (by norm_num) 89212774 87279510 114574428 (-114642034) 1 187711 hbn8.2.1 hbn9.1 hbn9.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg9 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((163 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) (by norm_num) 87279516 85131348 117465542 (-103722365) 1 56258 hbn9.2.1 hbn10.1 hbn10.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg10 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((17 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) (by norm_num) 85131354 82764466 120824798 (-88238146) 1 14287 hbn10.2.1 hbn11.1 hbn11.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg11 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((177 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) (by norm_num) 82764473 80178139 124722275 (-67524094) 1 3031 hbn11.2.1 hbn12.1 hbn12.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg12 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((46 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) (by norm_num) 80178147 77375113 129240521 (-40882588) 1 530 hbn12.2.1 hbn13.1 hbn13.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg13 := m2_neg_box_p8 (by norm_num) hp.2.2.2.2 hχ2 26 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((191 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) (by norm_num) 77375123 73914896 135290725 (-851270) 1 76 hbn13.2.1 hbn14.1 hbn14.2.2.2 heegner163Vals hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hgap_raw := direct_box_lower_p8 (by norm_num) hp.2.2.2.2 false hpar 26 (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < (((199 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) (by norm_num)
    73914906 72086719 (-5497862) 1 7 hbn14.2.1 hbp0.1 heegner163Vals hvals rfl rfl rfl (by norm_num)
  have hfn7 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((149 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 90937615 90937619 (1246506593589277370) (1246507415986388941) 1 538143 hbn7.1 hbn7.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn8 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((39 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) 89212768 89212774 (1303593034084880390) (1303594010309837561) 1 187711 hbn8.1 hbn8.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn9 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((163 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 87279510 87279516 (1358379782586079130) (1358380622097600871) 1 56258 hbn9.1 hbn9.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn10 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((17 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) 85131348 85131354 (1408988874150323980) (1408989594667392481) 1 14287 hbn10.1 hbn10.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn11 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((177 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 82764466 82764473 (1453181798927014670) (1453182487807389511) 1 3031 hbn11.1 hbn11.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn12 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((46 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) 80178139 80178147 (1488625044979526110) (1488625768024980471) 1 530 hbn12.1 hbn12.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn13 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((191 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 77375113 77375123 (1513143358367038340) (1513144105209065501) 1 76 hbn13.1 hbn13.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have hfn14 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 26 26771144400 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd26 (by norm_num : (0 : ℝ) < (((199 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 73914896 73914906 (1525515930636911870) (1525516605196849151) 1 7 hbn14.1 hbn14.2.1 heegner163Vals hvals rfl rfl rfl rfl (by norm_num)
  have heng := tierB_odd_crossover_box_positivity_engine (by norm_num) hp.2.2.2.2 hodd
  have hsp := oddTheta_weight_integral_split_and_tail_drop (by norm_num) hp.2.2.2.2
  have hfac_p : 0 < 2 * (163 : ℝ) / Real.pi := by positivity
  have hIn7 : (1 / (149 / 100 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-21325 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((149 / 100 : ℝ) ^ 4) ((39 / 25 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-21325 / 1000000 : ℝ)) hfac_p.le hfn7.1 hfn8.2 (by norm_num)
    have hE0 : (((149 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (149 / 100 : ℝ) ^ 4 := by norm_num
    have hE1 : (((39 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (39 / 25 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg7 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn8 : (1 / (39 / 25 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-20466 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((39 / 25 : ℝ) ^ 4) ((163 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-20466 / 1000000 : ℝ)) hfac_p.le hfn8.1 hfn9.2 (by norm_num)
    have hE0 : (((39 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (39 / 25 : ℝ) ^ 4 := by norm_num
    have hE1 : (((163 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (163 / 100 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg8 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn9 : (1 / (163 / 100 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-18905 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((163 / 100 : ℝ) ^ 4) ((17 / 10 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-18905 / 1000000 : ℝ)) hfac_p.le hfn9.1 hfn10.2 (by norm_num)
    have hE0 : (((163 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (163 / 100 : ℝ) ^ 4 := by norm_num
    have hE1 : (((17 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4 = (17 / 10 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg9 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn10 : (1 / (17 / 10 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-16508 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((17 / 10 : ℝ) ^ 4) ((177 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-16508 / 1000000 : ℝ)) hfac_p.le hfn10.1 hfn11.2 (by norm_num)
    have hE0 : (((17 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4 = (17 / 10 : ℝ) ^ 4 := by norm_num
    have hE1 : (((177 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (177 / 100 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg10 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn11 : (1 / (177 / 100 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-13240 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((177 / 100 : ℝ) ^ 4) ((46 / 25 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-13240 / 1000000 : ℝ)) hfac_p.le hfn11.1 hfn12.2 (by norm_num)
    have hE0 : (((177 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (177 / 100 : ℝ) ^ 4 := by norm_num
    have hE1 : (((46 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (46 / 25 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg11 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn12 : (1 / (46 / 25 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-9159 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((46 / 25 : ℝ) ^ 4) ((191 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-9159 / 1000000 : ℝ)) hfac_p.le hfn12.1 hfn13.2 (by norm_num)
    have hE0 : (((46 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (46 / 25 : ℝ) ^ 4 := by norm_num
    have hE1 : (((191 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (191 / 100 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg12 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  have hIn13 : (1 / (191 / 100 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (-4622 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((191 / 100 : ℝ) ^ 4) ((199 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (-4622 / 1000000 : ℝ)) hfac_p.le hfn13.1 hfn14.2 (by norm_num)
    have hE0 : (((191 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (191 / 100 : ℝ) ^ 4 := by norm_num
    have hE1 : (((199 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (199 / 100 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.1 (by norm_num) (by norm_num) (fun t ht => (hneg13 t ⟨by simpa only [hE0] using ht.1, by simpa only [hE1] using ht.2⟩).le))
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    by_cases hc7 : t ≤ (((39 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4
    · exact (hneg7 t ⟨by simpa only [Nat.cast_ofNat] using ht.1, hc7⟩).le
    by_cases hc8 : t ≤ (((163 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4
    · exact (hneg8 t ⟨le_of_not_ge hc7, hc8⟩).le
    by_cases hc9 : t ≤ (((17 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4
    · exact (hneg9 t ⟨le_of_not_ge hc8, hc9⟩).le
    by_cases hc10 : t ≤ (((177 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4
    · exact (hneg10 t ⟨le_of_not_ge hc9, hc10⟩).le
    by_cases hc11 : t ≤ (((46 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4
    · exact (hneg11 t ⟨le_of_not_ge hc10, hc11⟩).le
    by_cases hc12 : t ≤ (((191 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4
    · exact (hneg12 t ⟨le_of_not_ge hc11, hc12⟩).le
    exact (hneg13 t ⟨le_of_not_ge hc12, by simpa only [Nat.cast_ofNat] using ht.2⟩).le
  · intro t ht
    have hlb := hgap_raw t ⟨by simpa only [Nat.cast_ofNat] using ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩
    simp only [hodd.not_even, ↓reduceIte] at hlb; norm_num at hlb; linarith
  · rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (149 / 100 : ℝ) ^ 4) (by norm_num : (149 / 100 : ℝ) ^ 4 ≤ (191 / 100 : ℝ) ^ 4) (by norm_num : (191 / 100 : ℝ) ^ 4 ≤ (199 / 100 : ℝ) ^ 4)]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (149 / 100 : ℝ) ^ 4) (by norm_num : (149 / 100 : ℝ) ^ 4 ≤ (46 / 25 : ℝ) ^ 4) (by norm_num : (46 / 25 : ℝ) ^ 4 ≤ (191 / 100 : ℝ) ^ 4)]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (149 / 100 : ℝ) ^ 4) (by norm_num : (149 / 100 : ℝ) ^ 4 ≤ (177 / 100 : ℝ) ^ 4) (by norm_num : (177 / 100 : ℝ) ^ 4 ≤ (46 / 25 : ℝ) ^ 4)]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (149 / 100 : ℝ) ^ 4) (by norm_num : (149 / 100 : ℝ) ^ 4 ≤ (17 / 10 : ℝ) ^ 4) (by norm_num : (17 / 10 : ℝ) ^ 4 ≤ (177 / 100 : ℝ) ^ 4)]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (149 / 100 : ℝ) ^ 4) (by norm_num : (149 / 100 : ℝ) ^ 4 ≤ (163 / 100 : ℝ) ^ 4) (by norm_num : (163 / 100 : ℝ) ^ 4 ≤ (17 / 10 : ℝ) ^ 4)]
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (149 / 100 : ℝ) ^ 4) (by norm_num : (149 / 100 : ℝ) ^ 4 ≤ (39 / 25 : ℝ) ^ 4) (by norm_num : (39 / 25 : ℝ) ^ 4 ≤ (163 / 100 : ℝ) ^ 4)]
    have hc : (-63618 / 1000000 : ℝ) ≤
        (1 / (149 / 100 : ℝ)) * (-21325 / 1000000 : ℝ) + (1 / (39 / 25 : ℝ)) * (-20466 / 1000000 : ℝ) +
        (1 / (163 / 100 : ℝ)) * (-18905 / 1000000 : ℝ) + (1 / (17 / 10 : ℝ)) * (-16508 / 1000000 : ℝ) +
        (1 / (177 / 100 : ℝ)) * (-13240 / 1000000 : ℝ) + (1 / (46 / 25 : ℝ)) * (-9159 / 1000000 : ℝ) +
        (1 / (191 / 100 : ℝ)) * (-4622 / 1000000 : ℝ) := by norm_num
    have hm := mul_le_mul_of_nonneg_left hc hfac_p.le
    linarith

private theorem heegner163_pos_part1 :
    letI := fact_prime163
    let χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 163) (n : ZMod 163)
    (∀ t : ℝ, (203 / 100 : ℝ) ^ 4 ≤ t → 0 ≤ realParityTheta 163 χZ .odd1 t) ∧
    (2 * (163 : ℝ) / Real.pi) * (60706 / 1000000 : ℝ) ≤
      ∫ t in Set.Ioc ((203 / 100 : ℝ) ^ 4) ((51 / 20 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
  have := fact_prime163
  have hp := oddPrimeQuadCharC_primitive_and_lift 163 (by norm_num)
  have hodd : (oddPrimeQuadCharC 163).Odd := hp.2.2.2.1 (by norm_num)
  have hpar : (oddPrimeQuadCharC 163).Even ↔ false = true :=
    ⟨fun he => False.elim ((oddPrimeQuadCharC 163).not_even_and_odd ⟨he, hodd⟩), by simp⟩
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 163) (n : ZMod 163)
  have hvals22 : ∀ n : ℕ, 1 ≤ n → n ≤ 22 → χZ (n : ℤ) = heegner163Vals.getD (n - 1) 0 :=
    fun n h1 h22 => heegner163_vals_spec n h1 (by linarith)
  have hbp0 := exp_neg_bracket_p8 163 1 203 100 117780215 117780222 72086719 72086729 138721790 138721807 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp1 := exp_neg_bracket_p8 163 1 21 10 120613033 120613041 68740306 68740316 145475037 145475057 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp2 := exp_neg_bracket_p8 163 1 109 50 124315156 124315166 64707075 64707086 154542580 154542605 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp3 := exp_neg_bracket_p8 163 2 57 25 113906661 113906667 59402321 59402335 168343551 168343588 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp4 := exp_neg_bracket_p8 163 2 12 5 117334976 117334983 52758195 52758211 189543959 189544010 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp5 := exp_neg_bracket_p8 163 2 51 20 122597165 122597174 44266803 44266818 225902847 225902918 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hab := tierA_abel_p8 (by norm_num) hp.2.2.2.2 false hpar 22 (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < (((203 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 72086719 72086729 1 21 3204516 5967217
    hbp0.1 hbp0.2.1 heegner163Vals hvals22 [100000000, 25080312, 3204516, 6154964, 5961099, 5967447, 5967335, 5967327, 5967327, 5967327, 5967316, 5967304, 5967291, 5967291, 5967291, 5967291, 5967274, 5967256, 5967237, 5967217, 5967217, 5967217] rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hpos_all : ∀ t : ℝ, (203 / 100 : ℝ) ^ 4 ≤ t → 0 ≤ realParityTheta 163 χZ .odd1 t := fun t ht => by
    have h := hab t (by simpa only [Nat.cast_ofNat] using ht); simp only [hodd.not_even, ↓reduceIte] at h; exact h.le
  have hfp0 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((203 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 72086719 72086729 (13259916341996990) (13259921801060987) 1 21 hbp0.1 hbp0.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have hfp1 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((21 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) 68740306 68740316 (13151510110688186) (13151515298160863) 1 3 hbp1.1 hbp1.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have hfp2 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((109 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4) 64707075 64707086 (12873871893642854) (12873876970261931) 1 1 hbp2.1 hbp2.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have hfp3 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((57 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) 59402321 59402335 (12309060822802838) (12309066578400215) 1 1 hbp3.1 hbp3.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have hfp4 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((12 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4) 52758195 52758211 (11355573633047738) (11355579225690323) 1 1 hbp4.1 hbp4.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have hfp5 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((51 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) 44266803 44266818 (9852986883756110) (9852991584027215) 1 1 hbp5.1 hbp5.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have heng := tierB_odd_crossover_box_positivity_engine (by norm_num) hp.2.2.2.2 hodd
  have hsp := oddTheta_weight_integral_split_and_tail_drop (by norm_num) hp.2.2.2.2
  have hfac_p : 0 < 2 * (163 : ℝ) / Real.pi := by positivity
  have hIp0 : (1 / (21 / 10 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (4656 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((203 / 100 : ℝ) ^ 4) ((21 / 10 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (4656 / 1000000 : ℝ)) hfac_p.le hfp0.1 hfp1.2 (by norm_num)
    have hE0 : (((203 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (203 / 100 : ℝ) ^ 4 := by norm_num
    have hE1 : (((21 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4 = (21 / 10 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.2.1 (by norm_num) (by norm_num) (fun t ht => hpos_all t ht.1))
  have hIp1 : (1 / (109 / 50 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (11926 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((21 / 10 : ℝ) ^ 4) ((109 / 50 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (11926 / 1000000 : ℝ)) hfac_p.le hfp1.1 hfp2.2 (by norm_num)
    have hE0 : (((21 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4 = (21 / 10 : ℝ) ^ 4 := by norm_num
    have hE1 : (((109 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4 = (109 / 50 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.2.1 (by norm_num) (by norm_num) (fun t ht => hpos_all t (by linarith [ht.1, show (203 / 100 : ℝ) ^ 4 ≤ (21 / 10 : ℝ) ^ 4 by norm_num])))
  have hIp2 : (1 / (57 / 25 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (24262 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((109 / 50 : ℝ) ^ 4) ((57 / 25 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (24262 / 1000000 : ℝ)) hfac_p.le hfp2.1 hfp3.2 (by norm_num)
    have hE0 : (((109 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4 = (109 / 50 : ℝ) ^ 4 := by norm_num
    have hE1 : (((57 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (57 / 25 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.2.1 (by norm_num) (by norm_num) (fun t ht => hpos_all t (by linarith [ht.1, show (203 / 100 : ℝ) ^ 4 ≤ (109 / 50 : ℝ) ^ 4 by norm_num])))
  have hIp3 : (1 / (12 / 5 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (40958 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((57 / 25 : ℝ) ^ 4) ((12 / 5 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (40958 / 1000000 : ℝ)) hfac_p.le hfp3.1 hfp4.2 (by norm_num)
    have hE0 : (((57 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (57 / 25 : ℝ) ^ 4 := by norm_num
    have hE1 : (((12 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4 = (12 / 5 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.2.1 (by norm_num) (by norm_num) (fun t ht => hpos_all t (by linarith [ht.1, show (203 / 100 : ℝ) ^ 4 ≤ (57 / 25 : ℝ) ^ 4 by norm_num])))
  have hIp4 : (1 / (51 / 20 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (64545 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((12 / 5 : ℝ) ^ 4) ((51 / 20 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (64545 / 1000000 : ℝ)) hfac_p.le hfp4.1 hfp5.2 (by norm_num)
    have hE0 : (((12 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4 = (12 / 5 : ℝ) ^ 4 := by norm_num
    have hE1 : (((51 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4 = (51 / 20 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.2.1 (by norm_num) (by norm_num) (fun t ht => hpos_all t (by linarith [ht.1, show (203 / 100 : ℝ) ^ 4 ≤ (12 / 5 : ℝ) ^ 4 by norm_num])))
  refine ⟨hpos_all, ?_⟩
  rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (203 / 100 : ℝ) ^ 4) (by norm_num : (203 / 100 : ℝ) ^ 4 ≤ (12 / 5 : ℝ) ^ 4) (by norm_num : (12 / 5 : ℝ) ^ 4 ≤ (51 / 20 : ℝ) ^ 4)]
  rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (203 / 100 : ℝ) ^ 4) (by norm_num : (203 / 100 : ℝ) ^ 4 ≤ (57 / 25 : ℝ) ^ 4) (by norm_num : (57 / 25 : ℝ) ^ 4 ≤ (12 / 5 : ℝ) ^ 4)]
  rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (203 / 100 : ℝ) ^ 4) (by norm_num : (203 / 100 : ℝ) ^ 4 ≤ (109 / 50 : ℝ) ^ 4) (by norm_num : (109 / 50 : ℝ) ^ 4 ≤ (57 / 25 : ℝ) ^ 4)]
  rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (203 / 100 : ℝ) ^ 4) (by norm_num : (203 / 100 : ℝ) ^ 4 ≤ (21 / 10 : ℝ) ^ 4) (by norm_num : (21 / 10 : ℝ) ^ 4 ≤ (109 / 50 : ℝ) ^ 4)]
  have hc : (60706 / 1000000 : ℝ) ≤
      (1 / (21 / 10 : ℝ)) * (4656 / 1000000 : ℝ) + (1 / (109 / 50 : ℝ)) * (11926 / 1000000 : ℝ) +
      (1 / (57 / 25 : ℝ)) * (24262 / 1000000 : ℝ) + (1 / (12 / 5 : ℝ)) * (40958 / 1000000 : ℝ) +
      (1 / (51 / 20 : ℝ)) * (64545 / 1000000 : ℝ) := by norm_num
  have hm := mul_le_mul_of_nonneg_left hc hfac_p.le
  linarith

private theorem heegner163_pos_part2
    (hpos_all : letI := fact_prime163; ∀ t : ℝ, (203 / 100 : ℝ) ^ 4 ≤ t →
      0 ≤ realParityTheta 163 (fun n => quadraticChar (ZMod 163) (n : ZMod 163)) .odd1 t) :
    letI := fact_prime163
    let χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 163) (n : ZMod 163)
    (2 * (163 : ℝ) / Real.pi) * (132194 / 1000000 : ℝ) ≤
      ∫ t in Set.Ioc ((51 / 20 : ℝ) ^ 4) ((47 / 10 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
  have := fact_prime163
  have hp := oddPrimeQuadCharC_primitive_and_lift 163 (by norm_num)
  have hodd : (oddPrimeQuadCharC 163).Odd := hp.2.2.2.1 (by norm_num)
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 163) (n : ZMod 163)
  have hvals22 : ∀ n : ℕ, 1 ≤ n → n ≤ 22 → χZ (n : ℤ) = heegner163Vals.getD (n - 1) 0 :=
    fun n h1 h22 => heegner163_vals_spec n h1 (by linarith)
  have hbp5 := exp_neg_bracket_p8 163 2 51 20 122597165 122597174 44266803 44266818 225902847 225902918 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp6 := exp_neg_bracket_p8 163 3 11 4 114772913 114772919 33211200 33211216 301103099 301103239 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp7 := exp_neg_bracket_p8 163 3 3 1 121548709 121548718 20989250 20989264 476434050 476434352 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp8 := exp_neg_bracket_p8 163 4 17 5 117465535 117465542 7610833 7610841 1313915285 1313916613 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp9 := exp_neg_bracket_p8 163 5 4 1 116671086 116671093 719739 719742 13893883963 13893912961 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbp10 := exp_neg_bracket_p8 163 6 47 10 115829763 115829769 8232 8233 1214760304494 1214764868330 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfp5 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((51 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) 44266803 44266818 (9852986883756110) (9852991584027215) 1 1 hbp5.1 hbp5.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have hfp6 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((11 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ 4) 33211200 33211216 (7589333777021090) (7589338360895915) 1 1 hbp6.1 hbp6.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have hfp7 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) 20989250 20989264 (4863544158669290) (4863548121763955) 1 1 hbp7.1 hbp7.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have hfp8 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((17 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4) 7610833 7610841 (1771354376387690) (1771356865129475) 1 1 hbp8.1 hbp8.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have hfp9 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) 719739 719742 (167549472446450) (167550797225435) 1 1 hbp9.1 hbp9.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have hfp10 := odd_antideriv_p8 (by norm_num) hp.2.2.2.2 22 232792560 (by norm_num) (by norm_num) (by norm_num) heegner163_dvd22 (by norm_num : (0 : ℝ) < (((47 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) 8232 8233 (1915936458530) (1916795652395) 1 1 hbp10.1 hbp10.2.1 heegner163Vals hvals22 rfl rfl rfl rfl (by norm_num)
  have heng := tierB_odd_crossover_box_positivity_engine (by norm_num) hp.2.2.2.2 hodd
  have hsp := oddTheta_weight_integral_split_and_tail_drop (by norm_num) hp.2.2.2.2
  have hfac_p : 0 < 2 * (163 : ℝ) / Real.pi := by positivity
  have hIp5 : (1 / (11 / 4 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (97238 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((51 / 20 : ℝ) ^ 4) ((11 / 4 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (97238 / 1000000 : ℝ)) hfac_p.le hfp5.1 hfp6.2 (by norm_num)
    have hE0 : (((51 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4 = (51 / 20 : ℝ) ^ 4 := by norm_num
    have hE1 : (((11 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ 4 = (11 / 4 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.2.1 (by norm_num) (by norm_num) (fun t ht => hpos_all t (by linarith [ht.1, show (203 / 100 : ℝ) ^ 4 ≤ (51 / 20 : ℝ) ^ 4 by norm_num])))
  have hIp6 : (1 / (3 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (117090 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((11 / 4 : ℝ) ^ 4) ((3 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (117090 / 1000000 : ℝ)) hfac_p.le hfp6.1 hfp7.2 (by norm_num)
    have hE0 : (((11 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ 4 = (11 / 4 : ℝ) ^ 4 := by norm_num
    have hE1 : (((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 = (3 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.2.1 (by norm_num) (by norm_num) (fun t ht => hpos_all t (by linarith [ht.1, show (203 / 100 : ℝ) ^ 4 ≤ (11 / 4 : ℝ) ^ 4 by norm_num])))
  have hIp7 : (1 / (17 / 5 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (132830 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((3 : ℝ) ^ 4) ((17 / 5 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (132830 / 1000000 : ℝ)) hfac_p.le hfp7.1 hfp8.2 (by norm_num)
    have hE0 : (((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 = (3 : ℝ) ^ 4 := by norm_num
    have hE1 : (((17 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4 = (17 / 5 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.2.1 (by norm_num) (by norm_num) (fun t ht => hpos_all t (by linarith [ht.1, show (203 / 100 : ℝ) ^ 4 ≤ (3 : ℝ) ^ 4 by norm_num])))
  have hIp8 : (1 / (4 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (68894 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((17 / 5 : ℝ) ^ 4) ((4 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (68894 / 1000000 : ℝ)) hfac_p.le hfp8.1 hfp9.2 (by norm_num)
    have hE0 : (((17 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4 = (17 / 5 : ℝ) ^ 4 := by norm_num
    have hE1 : (((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 = (4 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.2.1 (by norm_num) (by norm_num) (fun t ht => hpos_all t (by linarith [ht.1, show (203 / 100 : ℝ) ^ 4 ≤ (17 / 5 : ℝ) ^ 4 by norm_num])))
  have hIp9 : (1 / (47 / 10 : ℝ)) * ((2 * (163 : ℝ) / Real.pi) * (7115 / 1000000 : ℝ)) ≤ ∫ t in Set.Ioc ((4 : ℝ) ^ 4) ((47 / 10 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have hd := antideriv_diff_ge (d := (7115 / 1000000 : ℝ)) hfac_p.le hfp9.1 hfp10.2 (by norm_num)
    have hE0 : (((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 = (4 : ℝ) ^ 4 := by norm_num
    have hE1 : (((47 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4 = (47 / 10 : ℝ) ^ 4 := by norm_num
    rw [hE0, hE1] at hd
    exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (heng.2.1 (by norm_num) (by norm_num) (fun t ht => hpos_all t (by linarith [ht.1, show (203 / 100 : ℝ) ^ 4 ≤ (4 : ℝ) ^ 4 by norm_num])))
  dsimp only
  rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (51 / 20 : ℝ) ^ 4) (by norm_num : (51 / 20 : ℝ) ^ 4 ≤ (4 : ℝ) ^ 4) (by norm_num : (4 : ℝ) ^ 4 ≤ (47 / 10 : ℝ) ^ 4)]
  rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (51 / 20 : ℝ) ^ 4) (by norm_num : (51 / 20 : ℝ) ^ 4 ≤ (17 / 5 : ℝ) ^ 4) (by norm_num : (17 / 5 : ℝ) ^ 4 ≤ (4 : ℝ) ^ 4)]
  rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (51 / 20 : ℝ) ^ 4) (by norm_num : (51 / 20 : ℝ) ^ 4 ≤ (3 : ℝ) ^ 4) (by norm_num : (3 : ℝ) ^ 4 ≤ (17 / 5 : ℝ) ^ 4)]
  rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (51 / 20 : ℝ) ^ 4) (by norm_num : (51 / 20 : ℝ) ^ 4 ≤ (11 / 4 : ℝ) ^ 4) (by norm_num : (11 / 4 : ℝ) ^ 4 ≤ (3 : ℝ) ^ 4)]
  have hc : (132194 / 1000000 : ℝ) ≤
      (1 / (11 / 4 : ℝ)) * (97238 / 1000000 : ℝ) + (1 / (3 : ℝ)) * (117090 / 1000000 : ℝ) +
      (1 / (17 / 5 : ℝ)) * (132830 / 1000000 : ℝ) + (1 / (4 : ℝ)) * (68894 / 1000000 : ℝ) +
      (1 / (47 / 10 : ℝ)) * (7115 / 1000000 : ℝ) := by norm_num
  have hm := mul_le_mul_of_nonneg_left hc hfac_p.le
  linarith

private theorem cert_heegner163 :
    letI := fact_prime163
    let χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 163) (n : ZMod 163)
    realParityTheta 163 χZ .odd1 1 < 0 ∧ CertifiedNoSiegelZero 163 (oddPrimeQuadCharC 163) χZ := by
  have := fact_prime163
  have hp := oddPrimeQuadCharC_primitive_and_lift 163 (by norm_num)
  have hodd : (oddPrimeQuadCharC 163).Odd := hp.2.2.2.1 (by norm_num)
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 163) (n : ZMod 163)
  have hn1 := heegner163_neg_part1
  have hn2 := heegner163_neg_part2
  have hp1 := heegner163_pos_part1
  have hp2 := heegner163_pos_part2 hp1.1
  have heng := tierB_odd_crossover_box_positivity_engine (by norm_num) hp.2.2.2.2 hodd
  have hsp := oddTheta_weight_integral_split_and_tail_drop (by norm_num) hp.2.2.2.2
  have hneg_all : ∀ t ∈ Set.Icc (1 : ℝ) ((199 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t ≤ 0 := fun t ht => by
    by_cases hmid : t ≤ (149 / 100 : ℝ) ^ 4
    · exact hn1.2.1 t ⟨ht.1, hmid⟩
    · exact hn2.1 t ⟨le_of_not_ge hmid, ht.2⟩
  have hLn : (2 * (163 : ℝ) / Real.pi) * (-191801 / 1000000 : ℝ) ≤
      ∫ t in Set.Ioc (1 : ℝ) ((199 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ (149 / 100 : ℝ) ^ 4)
      (by norm_num : (149 / 100 : ℝ) ^ 4 ≤ (199 / 100 : ℝ) ^ 4)]
    have h1 := hn1.2.2; have h2 := hn2.2.2; linarith
  have hLp : (2 * (163 : ℝ) / Real.pi) * (192900 / 1000000 : ℝ) ≤
      ∫ t in Set.Ioi ((203 / 100 : ℝ) ^ 4), realParityTheta 163 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have htd := hsp.2 (by norm_num : (1 : ℝ) ≤ (203 / 100 : ℝ) ^ 4)
      (by norm_num : (203 / 100 : ℝ) ^ 4 ≤ (47 / 10 : ℝ) ^ 4)
      (fun t ht => hp1.1 t (by linarith [show (203 / 100 : ℝ) ^ 4 ≤ (47 / 10 : ℝ) ^ 4 by norm_num]))
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (203 / 100 : ℝ) ^ 4)
      (by norm_num : (203 / 100 : ℝ) ^ 4 ≤ (51 / 20 : ℝ) ^ 4)
      (by norm_num : (51 / 20 : ℝ) ^ 4 ≤ (47 / 10 : ℝ) ^ 4)] at htd
    have h1 := hp1.2; linarith
  have hLsum : (2 * (163 : ℝ) / Real.pi) * (1099 / 1000000 : ℝ) ≤
      (2 * (163 : ℝ) / Real.pi) * (-191801 / 1000000 : ℝ) + (2 * (163 : ℝ) / Real.pi) * (192900 / 1000000 : ℝ) := by
    linarith
  have hcomb : 0 < (2 * (163 : ℝ) / Real.pi) * (-191801 / 1000000 : ℝ) -
      (12 / 100 : ℝ) * ((4 / 3 : ℝ) * ((203 / 100 : ℝ) ^ 3 - (199 / 100 : ℝ) ^ 3)) +
      (2 * (163 : ℝ) / Real.pi) * (192900 / 1000000 : ℝ) := by
    have h := tierB_combine_pos_p8 (D := 163) (by norm_num) (by norm_num) hLsum (by norm_num :
      0 < (2 * (163 : ℝ) / (3141593 / 1000000 : ℝ)) * (1099 / 1000000 : ℝ) -
        (12 / 100 : ℝ) * ((4 / 3 : ℝ) * ((203 / 100 : ℝ) ^ 3 - (199 / 100 : ℝ) ^ 3)))
    linarith
  have hpos_contract : NoSiegelZeroPositivityContract (completedCharAbsorber 163 χZ .odd1) :=
    heng.2.2 (by norm_num) (by norm_num) (by norm_num) hneg_all hn2.2.1 hp1.1 hLn hLp hcomb
  have hd := unconditional_noSiegelZero_of_realTheta_cert (by norm_num) hp.1 hp.2.1 hp.2.2.2.2
    (by simp [hodd.not_even]; exact hn1.1.ne) (by simp [hodd.not_even]; exact hpos_contract)
  exact ⟨hn1.1, hp.1, hp.2.1, hd.1, hp.2.2.2.2, hd.2.1, hd.2.2.1, hd.2.2.2⟩

-- ============================================================================
-- SECTION 4: MASTER CAPSTONES — ALL 9 HEEGNER FIELDS, ALL 24 PRIMES < 100 &
--            28 UNCONDITIONALLY CERTIFIED SIEGEL-ZERO-FREE DISCRIMINANTS!
-- ============================================================================

/-- **`GRH3e.1` (Complete Certification of ALL NINE Heegner Class-Number-1 Fundamental Discriminants:
    `d = -3, -4, -7, -8, -11, -19, -43, -67, -163` + Formal `Θ(1) < 0` Witnesses on `-19, -43, -67, -163`):** -/
theorem certified_all_nine_heegner_discriminants :
    letI := fact_prime3; letI := fact_prime7; letI := fact_prime11
    letI := fact_prime19; letI := fact_prime43; letI := fact_prime67; letI := fact_prime163
    CertifiedNoSiegelZero 3 (oddPrimeQuadCharC 3) (fun n => quadraticChar (ZMod 3) (n : ZMod 3)) ∧
    CertifiedNoSiegelZero 4 char4C (fun n => ZMod.χ₄ (n : ZMod 4)) ∧
    CertifiedNoSiegelZero 7 (oddPrimeQuadCharC 7) (fun n => quadraticChar (ZMod 7) (n : ZMod 7)) ∧
    CertifiedNoSiegelZero 8 char8OddC (fun n => ZMod.χ₈' (n : ZMod 8)) ∧
    CertifiedNoSiegelZero 11 (oddPrimeQuadCharC 11) (fun n => quadraticChar (ZMod 11) (n : ZMod 11)) ∧
    (realParityTheta 19 (fun n => quadraticChar (ZMod 19) (n : ZMod 19)) .odd1 1 < 0 ∧
      CertifiedNoSiegelZero 19 (oddPrimeQuadCharC 19) (fun n => quadraticChar (ZMod 19) (n : ZMod 19))) ∧
    (realParityTheta 43 (fun n => quadraticChar (ZMod 43) (n : ZMod 43)) .odd1 1 < 0 ∧
      CertifiedNoSiegelZero 43 (oddPrimeQuadCharC 43) (fun n => quadraticChar (ZMod 43) (n : ZMod 43))) ∧
    (realParityTheta 67 (fun n => quadraticChar (ZMod 67) (n : ZMod 67)) .odd1 1 < 0 ∧
      CertifiedNoSiegelZero 67 (oddPrimeQuadCharC 67) (fun n => quadraticChar (ZMod 67) (n : ZMod 67))) ∧
    (realParityTheta 163 (fun n => quadraticChar (ZMod 163) (n : ZMod 163)) .odd1 1 < 0 ∧
      CertifiedNoSiegelZero 163 (oddPrimeQuadCharC 163) (fun n => quadraticChar (ZMod 163) (n : ZMod 163))) := by
  have := fact_prime3; have := fact_prime7; have := fact_prime11
  have := fact_prime19; have := fact_prime43; have := fact_prime67; have := fact_prime163
  have h10 := certified_unconditional_noSiegelZero_ten_fundamental_discriminants
  exact ⟨h10.1.1, h10.1.2.1, h10.1.2.2.1, h10.1.2.2.2.1, h10.1.2.2.2.2.1,
    ⟨h10.2.1.1, h10.2.2.1⟩, ⟨h10.2.1.2.1, h10.2.2.2.1⟩, ⟨h10.2.1.2.2, h10.2.2.2.2⟩, cert_heegner163⟩

/-- **`GRH3e.2` (Six New Hard Discriminants: `d = -79, +29 [RH-GUARD-11], -59, -83, +53 [RH-GUARD-10b], -163 [Heegner #9]`):** -/
theorem certified_six_hard_discriminants_29_53_59_79_83_163 :
    letI := fact_prime79; letI := fact_prime29; letI := fact_prime59
    letI := fact_prime83; letI := fact_prime53; letI := fact_prime163
    CertifiedNoSiegelZero 79 (oddPrimeQuadCharC 79) (fun n => quadraticChar (ZMod 79) (n : ZMod 79)) ∧
    CertifiedNoSiegelZero 29 (oddPrimeQuadCharC 29) (fun n => quadraticChar (ZMod 29) (n : ZMod 29)) ∧
    CertifiedNoSiegelZero 59 (oddPrimeQuadCharC 59) (fun n => quadraticChar (ZMod 59) (n : ZMod 59)) ∧
    CertifiedNoSiegelZero 83 (oddPrimeQuadCharC 83) (fun n => quadraticChar (ZMod 83) (n : ZMod 83)) ∧
    (realParityTheta 53 (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) .even0 1 < 0 ∧
      CertifiedNoSiegelZero 53 (oddPrimeQuadCharC 53) (fun n => quadraticChar (ZMod 53) (n : ZMod 53))) ∧
    (realParityTheta 163 (fun n => quadraticChar (ZMod 163) (n : ZMod 163)) .odd1 1 < 0 ∧
      CertifiedNoSiegelZero 163 (oddPrimeQuadCharC 163) (fun n => quadraticChar (ZMod 163) (n : ZMod 163))) := by
  have := fact_prime79; have := fact_prime29; have := fact_prime59
  have := fact_prime83; have := fact_prime53; have := fact_prime163
  exact ⟨cert_prime_neg79, cert_prime_pos29, cert_prime_neg59, cert_prime_neg83,
    ⟨certified_tierA_abel_four_and_even_guard10b_53.2.2.2.2, cert_prime_pos53⟩, cert_heegner163⟩

/-- **`GRH3e.3` (Master Capstone — 28 Unconditionally Certified Siegel-Zero-Free Fundamental Discriminants,
    Covering ALL 9/9 Heegner Discriminants, ALL 24/24 Prime Discriminants `|d| < 100`, and All 3 Power-of-2 Discriminants):** -/
theorem certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants :
    letI := fact_prime3; letI := fact_prime5; letI := fact_prime7; letI := fact_prime11
    letI := fact_prime13; letI := fact_prime17; letI := fact_prime19; letI := fact_prime23
    letI := fact_prime29; letI := fact_prime31; letI := fact_prime37; letI := fact_prime41
    letI := fact_prime43; letI := fact_prime47; letI := fact_prime53; letI := fact_prime59
    letI := fact_prime61; letI := fact_prime67; letI := fact_prime71; letI := fact_prime73
    letI := fact_prime79; letI := fact_prime83; letI := fact_prime89; letI := fact_prime97
    letI := fact_prime163
    (CertifiedNoSiegelZero 3 (oddPrimeQuadCharC 3) (fun n => quadraticChar (ZMod 3) (n : ZMod 3)) ∧
     CertifiedNoSiegelZero 4 char4C (fun n => ZMod.χ₄ (n : ZMod 4)) ∧
     CertifiedNoSiegelZero 7 (oddPrimeQuadCharC 7) (fun n => quadraticChar (ZMod 7) (n : ZMod 7)) ∧
     CertifiedNoSiegelZero 8 char8OddC (fun n => ZMod.χ₈' (n : ZMod 8)) ∧
     CertifiedNoSiegelZero 11 (oddPrimeQuadCharC 11) (fun n => quadraticChar (ZMod 11) (n : ZMod 11)) ∧
     CertifiedNoSiegelZero 5 (oddPrimeQuadCharC 5) (fun n => quadraticChar (ZMod 5) (n : ZMod 5)) ∧
     CertifiedNoSiegelZero 8 char8EvenC (fun n => ZMod.χ₈ (n : ZMod 8)) ∧
     CertifiedNoSiegelZero 19 (oddPrimeQuadCharC 19) (fun n => quadraticChar (ZMod 19) (n : ZMod 19)) ∧
     CertifiedNoSiegelZero 43 (oddPrimeQuadCharC 43) (fun n => quadraticChar (ZMod 43) (n : ZMod 43)) ∧
     CertifiedNoSiegelZero 67 (oddPrimeQuadCharC 67) (fun n => quadraticChar (ZMod 67) (n : ZMod 67))) ∧
    (CertifiedNoSiegelZero 13 (oddPrimeQuadCharC 13) (fun n => quadraticChar (ZMod 13) (n : ZMod 13)) ∧
     CertifiedNoSiegelZero 17 (oddPrimeQuadCharC 17) (fun n => quadraticChar (ZMod 17) (n : ZMod 17)) ∧
     CertifiedNoSiegelZero 23 (oddPrimeQuadCharC 23) (fun n => quadraticChar (ZMod 23) (n : ZMod 23)) ∧
     CertifiedNoSiegelZero 37 (oddPrimeQuadCharC 37) (fun n => quadraticChar (ZMod 37) (n : ZMod 37)) ∧
     CertifiedNoSiegelZero 41 (oddPrimeQuadCharC 41) (fun n => quadraticChar (ZMod 41) (n : ZMod 41)) ∧
     CertifiedNoSiegelZero 71 (oddPrimeQuadCharC 71) (fun n => quadraticChar (ZMod 71) (n : ZMod 71)) ∧
     CertifiedNoSiegelZero 73 (oddPrimeQuadCharC 73) (fun n => quadraticChar (ZMod 73) (n : ZMod 73)) ∧
     CertifiedNoSiegelZero 97 (oddPrimeQuadCharC 97) (fun n => quadraticChar (ZMod 97) (n : ZMod 97)) ∧
     CertifiedNoSiegelZero 31 (oddPrimeQuadCharC 31) (fun n => quadraticChar (ZMod 31) (n : ZMod 31)) ∧
     CertifiedNoSiegelZero 47 (oddPrimeQuadCharC 47) (fun n => quadraticChar (ZMod 47) (n : ZMod 47)) ∧
     CertifiedNoSiegelZero 61 (oddPrimeQuadCharC 61) (fun n => quadraticChar (ZMod 61) (n : ZMod 61)) ∧
     CertifiedNoSiegelZero 89 (oddPrimeQuadCharC 89) (fun n => quadraticChar (ZMod 89) (n : ZMod 89))) ∧
    (CertifiedNoSiegelZero 79 (oddPrimeQuadCharC 79) (fun n => quadraticChar (ZMod 79) (n : ZMod 79)) ∧
     CertifiedNoSiegelZero 29 (oddPrimeQuadCharC 29) (fun n => quadraticChar (ZMod 29) (n : ZMod 29)) ∧
     CertifiedNoSiegelZero 59 (oddPrimeQuadCharC 59) (fun n => quadraticChar (ZMod 59) (n : ZMod 59)) ∧
     CertifiedNoSiegelZero 83 (oddPrimeQuadCharC 83) (fun n => quadraticChar (ZMod 83) (n : ZMod 83)) ∧
     CertifiedNoSiegelZero 53 (oddPrimeQuadCharC 53) (fun n => quadraticChar (ZMod 53) (n : ZMod 53)) ∧
     CertifiedNoSiegelZero 163 (oddPrimeQuadCharC 163) (fun n => quadraticChar (ZMod 163) (n : ZMod 163))) := by
  have := fact_prime3; have := fact_prime5; have := fact_prime7; have := fact_prime11
  have := fact_prime13; have := fact_prime17; have := fact_prime19; have := fact_prime23
  have := fact_prime29; have := fact_prime31; have := fact_prime37; have := fact_prime41
  have := fact_prime43; have := fact_prime47; have := fact_prime53; have := fact_prime59
  have := fact_prime61; have := fact_prime67; have := fact_prime71; have := fact_prime73
  have := fact_prime79; have := fact_prime83; have := fact_prime89; have := fact_prime97
  have := fact_prime163
  have h22 := certified_unconditional_noSiegelZero_twentyTwo_fundamental_discriminants
  have h10 := h22.1
  have h8 := h22.2.1
  have h4 := h22.2.2
  have h6 := certified_six_hard_discriminants_29_53_59_79_83_163
  exact ⟨⟨h10.1.1, h10.1.2.1, h10.1.2.2.1, h10.1.2.2.2.1, h10.1.2.2.2.2.1, h10.1.2.2.2.2.2.1, h10.1.2.2.2.2.2.2,
      h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2⟩,
    ⟨h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1, h8.2.2.2.2.2.1, h8.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2,
      h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1⟩,
    ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1.2, h6.2.2.2.2.2.2⟩⟩

end

#print axioms certified_all_nine_heegner_discriminants
#print axioms certified_six_hard_discriminants_29_53_59_79_83_163
#print axioms certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants

end ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
