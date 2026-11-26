module

public import RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.SiegelCrossoverPositivityEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: EXPLICIT PRIME FACT WITNESSES & 7 TIER-A CERTIFICATES
-- ============================================================================

/-- Primality witness `Fact (Nat.Prime 3)`. -/
theorem fact_prime3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
/-- Primality witness `Fact (Nat.Prime 5)`. -/
theorem fact_prime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
/-- Primality witness `Fact (Nat.Prime 7)`. -/
theorem fact_prime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
/-- Primality witness `Fact (Nat.Prime 11)`. -/
theorem fact_prime11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
/-- Primality witness `Fact (Nat.Prime 19)`. -/
theorem fact_prime19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
/-- Primality witness `Fact (Nat.Prime 43)`. -/
theorem fact_prime43 : Fact (Nat.Prime 43) := ⟨by norm_num⟩
/-- Primality witness `Fact (Nat.Prime 67)`. -/
theorem fact_prime67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- **`GRH3c.1` (7 Tier-A Unconditional Certificates: `d = -3, -4, -7, -8, -11, +5, +8`):** -/
theorem certified_tierA_seven_fundamental_discriminants :
    letI := fact_prime3; letI := fact_prime5; letI := fact_prime7; letI := fact_prime11
    CertifiedNoSiegelZero 3 (oddPrimeQuadCharC 3) (fun n => quadraticChar (ZMod 3) (n : ZMod 3)) ∧
    CertifiedNoSiegelZero 4 char4C (fun n => ZMod.χ₄ (n : ZMod 4)) ∧
    CertifiedNoSiegelZero 7 (oddPrimeQuadCharC 7) (fun n => quadraticChar (ZMod 7) (n : ZMod 7)) ∧
    CertifiedNoSiegelZero 8 char8OddC (fun n => ZMod.χ₈' (n : ZMod 8)) ∧
    CertifiedNoSiegelZero 11 (oddPrimeQuadCharC 11) (fun n => quadraticChar (ZMod 11) (n : ZMod 11)) ∧
    CertifiedNoSiegelZero 5 (oddPrimeQuadCharC 5) (fun n => quadraticChar (ZMod 5) (n : ZMod 5)) ∧
    CertifiedNoSiegelZero 8 char8EvenC (fun n => ZMod.χ₈ (n : ZMod 8)) := by
  have := fact_prime3; have := fact_prime5; have := fact_prime7; have := fact_prime11
  have h3 := oddPrimeQuadCharC_primitive_and_lift 3 (by norm_num)
  have h5 := oddPrimeQuadCharC_primitive_and_lift 5 (by norm_num)
  have h7 := oddPrimeQuadCharC_primitive_and_lift 7 (by norm_num)
  have h11 := oddPrimeQuadCharC_primitive_and_lift 11 (by norm_num)
  have h48 := char4_char8_primitive_and_lifts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- d = -3
    have h2 : quadraticChar (ZMod 3) (2 : ZMod 3) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have h4 : quadraticChar (ZMod 3) (4 : ZMod 3) = 1 := qchar_sq (a := 4) (x := 1) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h3.1 h3.2.1 h3.2.2.2.2 false
      ⟨fun he => False.elim ((oddPrimeQuadCharC 3).not_even_and_odd ⟨he, h3.2.2.2.1 (by norm_num)⟩), by simp⟩
      3 2 129925 129927 35091 35094 284951 284972 8646 1 2
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [-1, 0, 1] (fun j hj => by
        rcases j with _ | _ | _ | j
        · exact h2
        · show quadraticChar (ZMod 3) (3 : ZMod 3) = 0; rw [show (3 : ZMod 3) = ((3 : ℕ) : ZMod 3) by rfl, ZMod.natCast_self, quadraticChar_zero]
        · exact h4
        · linarith) rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = -4
    refine cert_of_tierA (by norm_num) h48.1.1 h48.1.2.1 h48.1.2.2.2 false
      ⟨fun he => False.elim (char4C.not_even_and_odd ⟨he, h48.1.2.2.1⟩), by simp⟩
      3 1 148095 148098 45593 45596 219321 219331 561 1 18
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [0, -1, 0] (fun j hj => by
        rcases j with _ | _ | _ | j; rfl; rfl; rfl; linarith) rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = -7
    have h2 : quadraticChar (ZMod 7) (2 : ZMod 7) = 1 := qchar_sq (a := 2) (x := 3) (by norm_num) (by norm_num)
    have h3v : quadraticChar (ZMod 7) (3 : ZMod 7) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have h4v : quadraticChar (ZMod 7) (4 : ZMod 7) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have h5v : quadraticChar (ZMod 7) (5 : ZMod 7) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h7.1 h7.2.1 h7.2.2.2.2 false
      ⟨fun he => False.elim ((oddPrimeQuadCharC 7).not_even_and_odd ⟨he, h7.2.2.2.1 (by norm_num)⟩), by simp⟩
      4 0 156639 156644 63839 63842 156639 156644 8295 1 294
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [1, -1, 1, -1] (fun j hj => by
        rcases j with _ | _ | _ | _ | j; exact h2; exact h3v; exact h4v; exact h5v; linarith) rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = -8
    refine cert_of_tierA (by norm_num) h48.2.2.1 h48.2.2.2.1 h48.2.2.2.2.2 false
      ⟨fun he => False.elim (char8OddC.not_even_and_odd ⟨he, h48.2.2.2.2.1⟩), by simp⟩
      4 0 148095 148098 67522 67525 148095 148098 45 1 608
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [0, 1, 0, -1] (fun j hj => by
        rcases j with _ | _ | _ | _ | j; rfl; rfl; rfl; rfl; linarith) rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = -11
    have h2 : quadraticChar (ZMod 11) (2 : ZMod 11) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have h3v : quadraticChar (ZMod 11) (3 : ZMod 11) = 1 := qchar_sq (a := 3) (x := 5) (by norm_num) (by norm_num)
    have h4v : quadraticChar (ZMod 11) (4 : ZMod 11) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    have h5v : quadraticChar (ZMod 11) (5 : ZMod 11) = 1 := qchar_sq (a := 5) (x := 4) (by norm_num) (by norm_num)
    have h6v : quadraticChar (ZMod 11) (6 : ZMod 11) = -1 := by
      rw [show (6 : ZMod 11) = ((2 * 3 : ℕ) : ZMod 11) by norm_num, qchar_mul]
      simp only [Nat.cast_ofNat]; rw [h2, h3v]; norm_num
    have h7v : quadraticChar (ZMod 11) (7 : ZMod 11) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h11.1 h11.2.1 h11.2.2.2.2 false
      ⟨fun he => False.elim ((oddPrimeQuadCharC 11).not_even_and_odd ⟨he, h11.2.2.2.1 (by norm_num)⟩), by simp⟩
      6 0 133054 133057 75155 75158 133054 133057 84955 1 780
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [-1, 1, 1, 1, -1, -1] (fun j hj => by
        rcases j with _ | _ | _ | _ | _ | _ | j; exact h2; exact h3v; exact h4v; exact h5v; exact h6v; exact h7v; linarith)
      rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = +5
    have h2 : quadraticChar (ZMod 5) (2 : ZMod 5) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have h3v : quadraticChar (ZMod 5) (3 : ZMod 5) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
    have h4v : quadraticChar (ZMod 5) (4 : ZMod 5) = 1 := qchar_sq (a := 4) (x := 2) (by norm_num) (by norm_num)
    refine cert_of_tierA (by norm_num) h5.1 h5.2.1 h5.2.2.2.2 true
      ⟨fun _ => rfl, fun _ => h5.2.2.1 (by norm_num)⟩
      3 1 136909 136911 53348 53351 187440 187447 15843 1 100
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [-1, -1, 1] (fun j hj => by
        rcases j with _ | _ | _ | j; exact h2; exact h3v; exact h4v; linarith) rfl rfl rfl (by norm_num) (by norm_num)
  · -- d = +8
    refine cert_of_tierA (by norm_num) h48.2.1.1 h48.2.1.2.1 h48.2.1.2.2.2 true
      ⟨fun _ => rfl, fun _ => h48.2.1.2.2.1⟩
      4 0 148095 148098 67522 67525 148095 148098 4332 1 608
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [0, -1, 0, -1] (fun j hj => by
        rcases j with _ | _ | _ | _ | j; rfl; rfl; rfl; rfl; linarith) rfl rfl rfl (by norm_num) (by norm_num)

-- ============================================================================
-- SECTION 2: TIER-B HEEGNER INERT CHAMPIONS (`d = -19, -43, -67`, `Θ_χ(1) < 0`)
-- ============================================================================

private def vals19 : List ℤ := [1, -1, -1, 1, 1, 1, 1, -1]
private def vals43 : List ℤ := [1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1]
private def vals67 : List ℤ := [1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1]

private theorem cert_heegner19 :
    letI := fact_prime19
    let χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 19) (n : ZMod 19)
    realParityTheta 19 χZ .odd1 1 < 0 ∧ CertifiedNoSiegelZero 19 (oddPrimeQuadCharC 19) χZ := by
  have := fact_prime19
  have hp19 := oddPrimeQuadCharC_primitive_and_lift 19 (by norm_num)
  have hodd : (oddPrimeQuadCharC 19).Odd := hp19.2.2.2.1 (by norm_num)
  set χ := oddPrimeQuadCharC 19
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 19) (n : ZMod 19)
  have hlift : IsRealCharLift 19 χ χZ := hp19.2.2.2.2
  have h1 : χZ 1 = 1 := by simp [χZ]
  have h2 : χZ 2 = -1 := qchar_nonsq (p := 19) (by norm_num) (by norm_num) (by norm_num)
  have h3 : χZ 3 = -1 := qchar_nonsq (p := 19) (by norm_num) (by norm_num) (by norm_num)
  have h4 : χZ 4 = 1 := qchar_sq (p := 19) (a := 4) (x := 2) (by norm_num) (by norm_num)
  have h5 : χZ 5 = 1 := qchar_sq (p := 19) (a := 5) (x := 9) (by norm_num) (by norm_num)
  have h6 : χZ 6 = 1 := by
    change quadraticChar (ZMod 19) ((2 * 3 : ℕ) : ZMod 19) = 1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 2 * χZ 3 = 1; rw [h2, h3]; norm_num
  have h7 : χZ 7 = 1 := qchar_sq (p := 19) (a := 7) (x := 8) (by norm_num) (by norm_num)
  have h8 : χZ 8 = -1 := by
    change quadraticChar (ZMod 19) ((2 * 4 : ℕ) : ZMod 19) = -1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 2 * χZ 4 = -1; rw [h2, h4]; norm_num
  have h9 : χZ 9 = 1 := qchar_sq (p := 19) (a := 9) (x := 3) (by norm_num) (by norm_num)
  have hvals : ∀ n : ℕ, 1 ≤ n → n ≤ 8 → χZ (n : ℤ) = vals19.getD (n - 1) 0 := fun n h1n h8n => by
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · linarith
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · linarith
  have hvals_dom : ∀ k : ℕ, k < 8 → χZ (k + 2 : ℕ) = ([-1, -1, 1, 1, 1, 1, -1, 1] : List ℤ).getD k 0 := fun k hk => by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · linarith
  have hb0 := exp_neg_bracket_of_taylor 19 0 1 1 117979 117981 84759 84761 117979 117981 (by norm_num) le_rfl (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb1 := exp_neg_bracket_of_taylor 19 0 11 10 127389 127391 78498 78500 127389 127391 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := exp_neg_bracket_of_taylor 19 0 23 20 133533 133536 74886 74888 133533 133536 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 := exp_neg_bracket_of_taylor 19 0 6 5 140895 140898 70973 70975 140895 140898 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb4 := exp_neg_bracket_of_taylor 19 1 29 20 144115 144118 48146 48149 207691 207700 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb5 := exp_neg_bracket_of_taylor 19 2 37 20 162283 162288 14416 14419 693569 693659 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hneg0 := m2_box_of_fp_cert (by norm_num) hlift h2 8 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) (by norm_num) 84761 78498 (by norm_num) (-15415) 1 4324 hb0.2 hb1.1 vals19 hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg1 := m2_box_of_fp_cert (by norm_num) hlift h2 8 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((11 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) (by norm_num) 78500 74886 (by norm_num) (-45352) 1 1007 hb1.2 hb2.1 vals19 hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hth1_neg : realParityTheta 19 χZ .odd1 1 < 0 := hneg0 1 ⟨by norm_num, by norm_num⟩
  have hneg_all : ∀ t ∈ Set.Icc (1 : ℝ) ((23 / 20 : ℝ) ^ 4), realParityTheta 19 χZ .odd1 t ≤ 0 := fun t ht => by
    rcases le_total t ((11 / 10 : ℝ) ^ 4) with hle | hge
    · exact (hneg0 t ⟨by norm_num; exact ht.1, by simpa only [Nat.cast_ofNat] using hle⟩).le
    · exact (hneg1 t ⟨by simpa only [Nat.cast_ofNat] using hge, by simpa only [Nat.cast_ofNat] using ht.2⟩).le
  have hgap := gap_of_fp_cert (by norm_num) hlift 8 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((23 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) (by norm_num) 74888 70973 85146 72719 1 412 hb2.2 hb3.1 vals19 hvals rfl rfl rfl rfl (by norm_num) (25 / 100 : ℝ) (by norm_num)
  have hpos_all : ∀ t : ℝ, ((6 / 5 : ℝ) ^ 4) ≤ t → 0 < realParityTheta 19 χZ .odd1 t := by
    have h := (tierA_of_fp_cert (by norm_num) hlift false ⟨fun he => False.elim (χ.not_even_and_odd ⟨he, hodd⟩), by simp⟩
      8 70975 90836 1 76 (by norm_num : (0 : ℝ) < (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4) (by norm_num) (by norm_num) hb3.2 _ hvals_dom rfl rfl rfl (by norm_num) (by norm_num)).1
    intro t ht; simpa [hodd.not_even] using h t (by simpa only [Nat.cast_ofNat] using ht)
  have hdvd8 : ∀ i : ℕ, i < 8 → (i + 1) ∣ 840 := fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | (norm_num; done) | linarith
  have hf0 := antideriv_of_fp_cert (by norm_num) hlift 8 840 (by norm_num) (by norm_num) (by norm_num) hdvd8 (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) 84759 84761 44992123 45003262 1 4324 hb0.1 hb0.2 vals19 hvals rfl rfl rfl rfl (by norm_num)
  have hf1 := antideriv_of_fp_cert (by norm_num) hlift 8 840 (by norm_num) (by norm_num) (by norm_num) hdvd8 (by norm_num : (0 : ℝ) < (((11 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) 78498 78500 47297187 47303488 1 1007 hb1.1 hb1.2 vals19 hvals rfl rfl rfl rfl (by norm_num)
  have hf2 := antideriv_of_fp_cert (by norm_num) hlift 8 840 (by norm_num) (by norm_num) (by norm_num) hdvd8 (by norm_num : (0 : ℝ) < (((23 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) 74886 74888 47836173 47842894 1 412 hb2.1 hb2.2 vals19 hvals rfl rfl rfl rfl (by norm_num)
  have hf3 := antideriv_of_fp_cert (by norm_num) hlift 8 840 (by norm_num) (by norm_num) (by norm_num) hdvd8 (by norm_num : (0 : ℝ) < (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4) 70973 70975 47768959 47774490 1 149 hb3.1 hb3.2 vals19 hvals rfl rfl rfl rfl (by norm_num)
  have hf4 := antideriv_of_fp_cert (by norm_num) hlift 8 840 (by norm_num) (by norm_num) (by norm_num) hdvd8 (by norm_num : (0 : ℝ) < (((29 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) 48146 48149 38145835 38150498 1 1 hb4.1 hb4.2 vals19 hvals rfl rfl rfl rfl (by norm_num)
  have hf5 := antideriv_of_fp_cert (by norm_num) hlift 8 840 (by norm_num) (by norm_num) (by norm_num) hdvd8 (by norm_num : (0 : ℝ) < (((37 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) 14416 14419 12090575 12094538 1 1 hb5.1 hb5.2 vals19 hvals rfl rfl rfl rfl (by norm_num)
  have heng := tierB_odd_crossover_box_positivity_engine (by norm_num) hlift hodd
  have hsp := oddTheta_weight_integral_split_and_tail_drop (by norm_num) hlift
  have hLn : (1 / (1 : ℝ)) * (oddThetaAntideriv 19 χZ ((1 : ℝ) ^ 4) - oddThetaAntideriv 19 χZ ((11 / 10 : ℝ) ^ 4)) +
      (1 / (11 / 10 : ℝ)) * (oddThetaAntideriv 19 χZ ((11 / 10 : ℝ) ^ 4) - oddThetaAntideriv 19 χZ ((23 / 20 : ℝ) ^ 4)) ≤
      ∫ t in Set.Ioc (1 : ℝ) ((23 / 20 : ℝ) ^ 4), realParityTheta 19 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    rw [hsp.1 le_rfl (by norm_num : (1 : ℝ) ≤ (11 / 10 : ℝ) ^ 4) (by norm_num)]
    have hb_0 := heng.1 le_rfl (by norm_num : (1 : ℝ) ≤ 11 / 10) (fun t ht => (hneg0 t ⟨by norm_num; linarith [ht.1], by simpa only [Nat.cast_ofNat] using ht.2⟩).le)
    have hb_1 := heng.1 (by norm_num) (by norm_num : (11 / 10 : ℝ) ≤ 23 / 20) (fun t ht => (hneg1 t ⟨by simpa only [Nat.cast_ofNat] using ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩).le)
    norm_num at hb_0; linarith
  have hLp : (1 / (29 / 20 : ℝ)) * (oddThetaAntideriv 19 χZ ((6 / 5 : ℝ) ^ 4) - oddThetaAntideriv 19 χZ ((29 / 20 : ℝ) ^ 4)) +
      (1 / (37 / 20 : ℝ)) * (oddThetaAntideriv 19 χZ ((29 / 20 : ℝ) ^ 4) - oddThetaAntideriv 19 χZ ((37 / 20 : ℝ) ^ 4)) ≤
      ∫ t in Set.Ioi ((6 / 5 : ℝ) ^ 4), realParityTheta 19 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have htd := hsp.2 (by norm_num : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ 4) (by norm_num : (6 / 5 : ℝ) ^ 4 ≤ (37 / 20 : ℝ) ^ 4)
      (fun t ht => (hpos_all t (by linarith [show ((6 / 5 : ℝ) ^ 4) ≤ (37 / 20 : ℝ) ^ 4 by norm_num])).le)
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ 4) (by norm_num : (6 / 5 : ℝ) ^ 4 ≤ (29 / 20 : ℝ) ^ 4) (by norm_num)] at htd
    have hb_0 := heng.2.1 (by norm_num) (by norm_num : (6 / 5 : ℝ) ≤ 29 / 20) (fun t ht => (hpos_all t ht.1).le)
    have hb_1 := heng.2.1 (by norm_num) (by norm_num : (29 / 20 : ℝ) ≤ 37 / 20)
      (fun t ht => (hpos_all t (by linarith [ht.1, show ((6 / 5 : ℝ) ^ 4) ≤ (29 / 20 : ℝ) ^ 4 by norm_num])).le)
    linarith
  have hfac_p : 0 < 2 * (19 : ℝ) / Real.pi := by positivity
  have hLsum : (2 * (19 : ℝ) / Real.pi) * (21 / 100 : ℝ) ≤
      ((1 / (1 : ℝ)) * (oddThetaAntideriv 19 χZ ((1 : ℝ) ^ 4) - oddThetaAntideriv 19 χZ ((11 / 10 : ℝ) ^ 4)) +
       (1 / (11 / 10 : ℝ)) * (oddThetaAntideriv 19 χZ ((11 / 10 : ℝ) ^ 4) - oddThetaAntideriv 19 χZ ((23 / 20 : ℝ) ^ 4))) +
      ((1 / (29 / 20 : ℝ)) * (oddThetaAntideriv 19 χZ ((6 / 5 : ℝ) ^ 4) - oddThetaAntideriv 19 χZ ((29 / 20 : ℝ) ^ 4)) +
       (1 / (37 / 20 : ℝ)) * (oddThetaAntideriv 19 χZ ((29 / 20 : ℝ) ^ 4) - oddThetaAntideriv 19 χZ ((37 / 20 : ℝ) ^ 4))) := by
    have hd0 := antideriv_diff_ge (d := -(276 / 10000 : ℝ)) hfac_p.le hf0.1 hf1.2 (by norm_num)
    have hd1 := antideriv_diff_ge (d := -(65 / 10000 : ℝ)) hfac_p.le hf1.1 hf2.2 (by norm_num)
    have hd2 := antideriv_diff_ge (d := (1145 / 10000 : ℝ)) hfac_p.le hf3.1 hf4.2 (by norm_num)
    have hd3 := antideriv_diff_ge (d := (3101 / 10000 : ℝ)) hfac_p.le hf4.1 hf5.2 (by norm_num)
    have hEq0 : (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 = (1 : ℝ) ^ 4 := by norm_num
    have hEq1 : (((11 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4 = (11 / 10 : ℝ) ^ 4 := by norm_num
    have hEq2 : (((23 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4 = (23 / 20 : ℝ) ^ 4 := by norm_num
    have hEq3 : (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4 = (6 / 5 : ℝ) ^ 4 := by norm_num
    have hEq4 : (((29 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4 = (29 / 20 : ℝ) ^ 4 := by norm_num
    have hEq5 : (((37 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4 = (37 / 20 : ℝ) ^ 4 := by norm_num
    rw [hEq0, hEq1] at hd0; rw [hEq1, hEq2] at hd1; rw [hEq3, hEq4] at hd2; rw [hEq4, hEq5] at hd3
    linarith
  have hgap' : ∀ t ∈ Set.Icc ((23 / 20 : ℝ) ^ 4) ((6 / 5 : ℝ) ^ 4), -(25 / 100 : ℝ) ≤ realParityTheta 19 χZ .odd1 t :=
    fun t ht => hgap t ⟨by simpa only [Nat.cast_ofNat] using ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩
  have hpos_contract : NoSiegelZeroPositivityContract (completedCharAbsorber 19 χZ .odd1) :=
    heng.2.2 (by norm_num) (by norm_num) (by norm_num) hneg_all hgap' (fun t ht => (hpos_all t ht).le) hLn hLp
      (tierB_combine_pos (by norm_num) (by norm_num) hLsum (by norm_num))
  have hd := unconditional_noSiegelZero_of_realTheta_cert (by norm_num) hp19.1 hp19.2.1 hlift
    (by simp [hodd.not_even]; exact hth1_neg.ne) (by simp [hodd.not_even]; exact hpos_contract)
  exact ⟨hth1_neg, hp19.1, hp19.2.1, hd.1, hlift, hd.2.1, hd.2.2.1, hd.2.2.2⟩

private theorem cert_heegner43 :
    letI := fact_prime43
    let χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 43) (n : ZMod 43)
    realParityTheta 43 χZ .odd1 1 < 0 ∧ CertifiedNoSiegelZero 43 (oddPrimeQuadCharC 43) χZ := by
  have := fact_prime43
  have hp43 := oddPrimeQuadCharC_primitive_and_lift 43 (by norm_num)
  have hodd : (oddPrimeQuadCharC 43).Odd := hp43.2.2.2.1 (by norm_num)
  set χ := oddPrimeQuadCharC 43
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 43) (n : ZMod 43)
  have hlift : IsRealCharLift 43 χ χZ := hp43.2.2.2.2
  have h1 : χZ 1 = 1 := by simp [χZ]
  have h2 : χZ 2 = -1 := qchar_nonsq (p := 43) (by norm_num) (by norm_num) (by norm_num)
  have h3 : χZ 3 = -1 := qchar_nonsq (p := 43) (by norm_num) (by norm_num) (by norm_num)
  have h4 : χZ 4 = 1 := qchar_sq (p := 43) (a := 4) (x := 2) (by norm_num) (by norm_num)
  have h5 : χZ 5 = -1 := qchar_nonsq (p := 43) (by norm_num) (by norm_num) (by norm_num)
  have h6 : χZ 6 = 1 := by change quadraticChar (ZMod 43) ((2 * 3 : ℕ) : ZMod 43) = 1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 2 * χZ 3 = 1; rw [h2, h3]; norm_num
  have h7 : χZ 7 = -1 := qchar_nonsq (p := 43) (by norm_num) (by norm_num) (by norm_num)
  have h8 : χZ 8 = -1 := by change quadraticChar (ZMod 43) ((2 * 4 : ℕ) : ZMod 43) = -1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 2 * χZ 4 = -1; rw [h2, h4]; norm_num
  have h9 : χZ 9 = 1 := qchar_sq (p := 43) (a := 9) (x := 3) (by norm_num) (by norm_num)
  have h10 : χZ 10 = 1 := by change quadraticChar (ZMod 43) ((2 * 5 : ℕ) : ZMod 43) = 1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 2 * χZ 5 = 1; rw [h2, h5]; norm_num
  have h11 : χZ 11 = 1 := qchar_sq (p := 43) (a := 11) (x := 21) (by norm_num) (by norm_num)
  have h12 : χZ 12 = -1 := by change quadraticChar (ZMod 43) ((3 * 4 : ℕ) : ZMod 43) = -1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 3 * χZ 4 = -1; rw [h3, h4]; norm_num
  have h13 : χZ 13 = 1 := qchar_sq (p := 43) (a := 13) (x := 20) (by norm_num) (by norm_num)
  have hvals : ∀ n : ℕ, 1 ≤ n → n ≤ 12 → χZ (n : ℤ) = vals43.getD (n - 1) 0 := fun n h1n h12n => by
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · linarith
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · linarith
  have hvals_dom : ∀ k : ℕ, k < 12 → χZ (k + 2 : ℕ) = ([-1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1] : List ℤ).getD k 0 := fun k hk => by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · linarith
  have hb0 := exp_neg_bracket_of_taylor 43 0 1 1 107579 107580 92954 92955 107579 107580 (by norm_num) le_rfl (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb1 := exp_neg_bracket_of_taylor 43 0 29 25 114143 114144 87608 87610 114143 114144 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := exp_neg_bracket_of_taylor 43 0 33 25 124832 124834 80106 80108 124832 124834 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 := exp_neg_bracket_of_taylor 43 0 7 5 132400 132402 75527 75529 132400 132402 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb4 := exp_neg_bracket_of_taylor 43 0 29 20 138120 138122 72399 72401 138120 138122 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb5 := exp_neg_bracket_of_taylor 43 1 7 4 140860 140863 50397 50400 198415 198424 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb6 := exp_neg_bracket_of_taylor 43 2 11 5 153395 153399 18059 18062 553660 553723 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hneg0 := m2_box_of_fp_cert (by norm_num) hlift h2 12 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) (by norm_num) 92955 87608 (by norm_num) 40841 1 13915 hb0.2 hb1.1 vals43 hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg1 := m2_box_of_fp_cert (by norm_num) hlift h2 12 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((29 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) (by norm_num) 87610 80106 (by norm_num) (-13137) 1 2814 hb1.2 hb2.1 vals43 hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg2 := m2_box_of_fp_cert (by norm_num) hlift h2 12 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((33 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) (by norm_num) 80108 75527 (by norm_num) (-46627) 1 252 hb2.2 hb3.1 vals43 hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hth1_neg : realParityTheta 43 χZ .odd1 1 < 0 := hneg0 1 ⟨by norm_num, by norm_num⟩
  have hneg_all : ∀ t ∈ Set.Icc (1 : ℝ) ((7 / 5 : ℝ) ^ 4), realParityTheta 43 χZ .odd1 t ≤ 0 := fun t ht => by
    rcases le_total t ((29 / 25 : ℝ) ^ 4) with h1t | h1t
    · exact (hneg0 t ⟨by norm_num; exact ht.1, by simpa only [Nat.cast_ofNat] using h1t⟩).le
    · rcases le_total t ((33 / 25 : ℝ) ^ 4) with h2t | h2t
      · exact (hneg1 t ⟨by simpa only [Nat.cast_ofNat] using h1t, by simpa only [Nat.cast_ofNat] using h2t⟩).le
      · exact (hneg2 t ⟨by simpa only [Nat.cast_ofNat] using h2t, by simpa only [Nat.cast_ofNat] using ht.2⟩).le
  have hgap := gap_of_fp_cert (by norm_num) hlift 12 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4) (by norm_num) 75529 72399 89568 74675 1 52 hb3.2 hb4.1 vals43 hvals rfl rfl rfl rfl (by norm_num) (30 / 100 : ℝ) (by norm_num)
  have hpos_all : ∀ t : ℝ, ((29 / 20 : ℝ) ^ 4) ≤ t → 0 < realParityTheta 43 χZ .odd1 t := by
    have h := (tierA_of_fp_cert (by norm_num) hlift false ⟨fun he => False.elim (χ.not_even_and_odd ⟨he, hodd⟩), by simp⟩
      12 72401 98806 1 9 (by norm_num : (0 : ℝ) < (((29 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) (by norm_num) (by norm_num) hb4.2 _ hvals_dom rfl rfl rfl (by norm_num) (by norm_num)).1
    intro t ht; simpa [hodd.not_even] using h t (by simpa only [Nat.cast_ofNat] using ht)
  have hdvd12 : ∀ i : ℕ, i < 12 → (i + 1) ∣ 27720 := fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | (norm_num; done) | linarith
  have hf0 := antideriv_of_fp_cert (by norm_num) hlift 12 27720 (by norm_num) (by norm_num) (by norm_num) hdvd12 (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) 92954 92955 1209086903 1209549477 1 13915 hb0.1 hb0.2 vals43 hvals rfl rfl rfl rfl (by norm_num)
  have hf1 := antideriv_of_fp_cert (by norm_num) hlift 12 27720 (by norm_num) (by norm_num) (by norm_num) hdvd12 (by norm_num : (0 : ℝ) < (((29 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) 87608 87610 1397317460 1397711052 1 2814 hb1.1 hb1.2 vals43 hvals rfl rfl rfl rfl (by norm_num)
  have hf2 := antideriv_of_fp_cert (by norm_num) hlift 12 27720 (by norm_num) (by norm_num) (by norm_num) hdvd12 (by norm_num : (0 : ℝ) < (((33 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) 80106 80108 1542100461 1542347522 1 252 hb2.1 hb2.2 vals43 hvals rfl rfl rfl rfl (by norm_num)
  have hf3 := antideriv_of_fp_cert (by norm_num) hlift 12 27720 (by norm_num) (by norm_num) (by norm_num) hdvd12 (by norm_num : (0 : ℝ) < (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4) 75527 75529 1575890745 1576103816 1 52 hb3.1 hb3.2 vals43 hvals rfl rfl rfl rfl (by norm_num)
  have hf4 := antideriv_of_fp_cert (by norm_num) hlift 12 27720 (by norm_num) (by norm_num) (by norm_num) hdvd12 (by norm_num : (0 : ℝ) < (((29 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4) 72399 72401 1579282287 1579482422 1 17 hb4.1 hb4.2 vals43 hvals rfl rfl rfl rfl (by norm_num)
  have hf5 := antideriv_of_fp_cert (by norm_num) hlift 12 27720 (by norm_num) (by norm_num) (by norm_num) hdvd12 (by norm_num : (0 : ℝ) < (((7 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ 4) 50397 50400 1305608271 1305786692 1 1 hb5.1 hb5.2 vals43 hvals rfl rfl rfl rfl (by norm_num)
  have hf6 := antideriv_of_fp_cert (by norm_num) hlift 12 27720 (by norm_num) (by norm_num) (by norm_num) hdvd12 (by norm_num : (0 : ℝ) < (((11 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4) 18059 18062 499087941 499229402 1 1 hb6.1 hb6.2 vals43 hvals rfl rfl rfl rfl (by norm_num)
  have heng := tierB_odd_crossover_box_positivity_engine (by norm_num) hlift hodd
  have hsp := oddTheta_weight_integral_split_and_tail_drop (by norm_num) hlift
  have hLn : (1 / (1 : ℝ)) * (oddThetaAntideriv 43 χZ ((1 : ℝ) ^ 4) - oddThetaAntideriv 43 χZ ((29 / 25 : ℝ) ^ 4)) +
      (1 / (29 / 25 : ℝ)) * (oddThetaAntideriv 43 χZ ((29 / 25 : ℝ) ^ 4) - oddThetaAntideriv 43 χZ ((33 / 25 : ℝ) ^ 4)) +
      (1 / (33 / 25 : ℝ)) * (oddThetaAntideriv 43 χZ ((33 / 25 : ℝ) ^ 4) - oddThetaAntideriv 43 χZ ((7 / 5 : ℝ) ^ 4)) ≤
      ∫ t in Set.Ioc (1 : ℝ) ((7 / 5 : ℝ) ^ 4), realParityTheta 43 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    rw [hsp.1 le_rfl (by norm_num : (1 : ℝ) ≤ (29 / 25 : ℝ) ^ 4) (by norm_num),
      hsp.1 (by norm_num : (1 : ℝ) ≤ (29 / 25 : ℝ) ^ 4) (by norm_num : (29 / 25 : ℝ) ^ 4 ≤ (33 / 25 : ℝ) ^ 4) (by norm_num)]
    have hb_0 := heng.1 le_rfl (by norm_num : (1 : ℝ) ≤ 29 / 25) (fun t ht => (hneg0 t ⟨by norm_num; linarith [ht.1], by simpa only [Nat.cast_ofNat] using ht.2⟩).le)
    have hb_1 := heng.1 (by norm_num) (by norm_num : (29 / 25 : ℝ) ≤ 33 / 25) (fun t ht => (hneg1 t ⟨by simpa only [Nat.cast_ofNat] using ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩).le)
    have hb_2 := heng.1 (by norm_num) (by norm_num : (33 / 25 : ℝ) ≤ 7 / 5) (fun t ht => (hneg2 t ⟨by simpa only [Nat.cast_ofNat] using ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩).le)
    norm_num at hb_0; linarith
  have hLp : (1 / (7 / 4 : ℝ)) * (oddThetaAntideriv 43 χZ ((29 / 20 : ℝ) ^ 4) - oddThetaAntideriv 43 χZ ((7 / 4 : ℝ) ^ 4)) +
      (1 / (11 / 5 : ℝ)) * (oddThetaAntideriv 43 χZ ((7 / 4 : ℝ) ^ 4) - oddThetaAntideriv 43 χZ ((11 / 5 : ℝ) ^ 4)) ≤
      ∫ t in Set.Ioi ((29 / 20 : ℝ) ^ 4), realParityTheta 43 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have htd := hsp.2 (by norm_num : (1 : ℝ) ≤ (29 / 20 : ℝ) ^ 4) (by norm_num : (29 / 20 : ℝ) ^ 4 ≤ (11 / 5 : ℝ) ^ 4)
      (fun t ht => (hpos_all t (by linarith [show ((29 / 20 : ℝ) ^ 4) ≤ (11 / 5 : ℝ) ^ 4 by norm_num])).le)
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (29 / 20 : ℝ) ^ 4) (by norm_num : (29 / 20 : ℝ) ^ 4 ≤ (7 / 4 : ℝ) ^ 4) (by norm_num)] at htd
    have hb_0 := heng.2.1 (by norm_num) (by norm_num : (29 / 20 : ℝ) ≤ 7 / 4) (fun t ht => (hpos_all t ht.1).le)
    have hb_1 := heng.2.1 (by norm_num) (by norm_num : (7 / 4 : ℝ) ≤ 11 / 5)
      (fun t ht => (hpos_all t (by linarith [ht.1, show ((29 / 20 : ℝ) ^ 4) ≤ (7 / 4 : ℝ) ^ 4 by norm_num])).le)
    linarith
  have hfac_p : 0 < 2 * (43 : ℝ) / Real.pi := by positivity
  have hLsum : (2 * (43 : ℝ) / Real.pi) * (65 / 1000 : ℝ) ≤
      ((1 / (1 : ℝ)) * (oddThetaAntideriv 43 χZ ((1 : ℝ) ^ 4) - oddThetaAntideriv 43 χZ ((29 / 25 : ℝ) ^ 4)) +
       (1 / (29 / 25 : ℝ)) * (oddThetaAntideriv 43 χZ ((29 / 25 : ℝ) ^ 4) - oddThetaAntideriv 43 χZ ((33 / 25 : ℝ) ^ 4)) +
       (1 / (33 / 25 : ℝ)) * (oddThetaAntideriv 43 χZ ((33 / 25 : ℝ) ^ 4) - oddThetaAntideriv 43 χZ ((7 / 5 : ℝ) ^ 4))) +
      ((1 / (7 / 4 : ℝ)) * (oddThetaAntideriv 43 χZ ((29 / 20 : ℝ) ^ 4) - oddThetaAntideriv 43 χZ ((7 / 4 : ℝ) ^ 4)) +
       (1 / (11 / 5 : ℝ)) * (oddThetaAntideriv 43 χZ ((7 / 4 : ℝ) ^ 4) - oddThetaAntideriv 43 χZ ((11 / 5 : ℝ) ^ 4))) := by
    have hd0 := antideriv_diff_ge (d := -(681 / 10000 : ℝ)) hfac_p.le hf0.1 hf1.2 (by norm_num)
    have hd1 := antideriv_diff_ge (d := -(524 / 10000 : ℝ)) hfac_p.le hf1.1 hf2.2 (by norm_num)
    have hd2 := antideriv_diff_ge (d := -(123 / 10000 : ℝ)) hfac_p.le hf2.1 hf3.2 (by norm_num)
    have hd3 := antideriv_diff_ge (d := (986 / 10000 : ℝ)) hfac_p.le hf4.1 hf5.2 (by norm_num)
    have hd4 := antideriv_diff_ge (d := (2908 / 10000 : ℝ)) hfac_p.le hf5.1 hf6.2 (by norm_num)
    have hEq0 : (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 = (1 : ℝ) ^ 4 := by norm_num
    have hEq1 : (((29 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (29 / 25 : ℝ) ^ 4 := by norm_num
    have hEq2 : (((33 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (33 / 25 : ℝ) ^ 4 := by norm_num
    have hEq3 : (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4 = (7 / 5 : ℝ) ^ 4 := by norm_num
    have hEq4 : (((29 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) ^ 4 = (29 / 20 : ℝ) ^ 4 := by norm_num
    have hEq5 : (((7 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ 4 = (7 / 4 : ℝ) ^ 4 := by norm_num
    have hEq6 : (((11 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4 = (11 / 5 : ℝ) ^ 4 := by norm_num
    rw [hEq0, hEq1] at hd0; rw [hEq1, hEq2] at hd1; rw [hEq2, hEq3] at hd2; rw [hEq4, hEq5] at hd3; rw [hEq5, hEq6] at hd4
    linarith
  have hgap' : ∀ t ∈ Set.Icc ((7 / 5 : ℝ) ^ 4) ((29 / 20 : ℝ) ^ 4), -(30 / 100 : ℝ) ≤ realParityTheta 43 χZ .odd1 t :=
    fun t ht => hgap t ⟨by simpa only [Nat.cast_ofNat] using ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩
  have hpos_contract : NoSiegelZeroPositivityContract (completedCharAbsorber 43 χZ .odd1) :=
    heng.2.2 (by norm_num) (by norm_num) (by norm_num) hneg_all hgap' (fun t ht => (hpos_all t ht).le) hLn hLp
      (tierB_combine_pos (by norm_num) (by norm_num) hLsum (by norm_num))
  have hd := unconditional_noSiegelZero_of_realTheta_cert (by norm_num) hp43.1 hp43.2.1 hlift
    (by simp [hodd.not_even]; exact hth1_neg.ne) (by simp [hodd.not_even]; exact hpos_contract)
  exact ⟨hth1_neg, hp43.1, hp43.2.1, hd.1, hlift, hd.2.1, hd.2.2.1, hd.2.2.2⟩

private theorem cert_heegner67 :
    letI := fact_prime67
    let χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 67) (n : ZMod 67)
    realParityTheta 67 χZ .odd1 1 < 0 ∧ CertifiedNoSiegelZero 67 (oddPrimeQuadCharC 67) χZ := by
  have := fact_prime67
  have hp67 := oddPrimeQuadCharC_primitive_and_lift 67 (by norm_num)
  have hodd : (oddPrimeQuadCharC 67).Odd := hp67.2.2.2.1 (by norm_num)
  set χ := oddPrimeQuadCharC 67
  set χZ : ℤ → ℤ := fun n => quadraticChar (ZMod 67) (n : ZMod 67)
  have hlift : IsRealCharLift 67 χ χZ := hp67.2.2.2.2
  have h1 : χZ 1 = 1 := by simp [χZ]
  have h2 : χZ 2 = -1 := qchar_nonsq (p := 67) (by norm_num) (by norm_num) (by norm_num)
  have h3 : χZ 3 = -1 := qchar_nonsq (p := 67) (by norm_num) (by norm_num) (by norm_num)
  have h4 : χZ 4 = 1 := qchar_sq (p := 67) (a := 4) (x := 2) (by norm_num) (by norm_num)
  have h5 : χZ 5 = -1 := qchar_nonsq (p := 67) (by norm_num) (by norm_num) (by norm_num)
  have h6 : χZ 6 = 1 := by change quadraticChar (ZMod 67) ((2 * 3 : ℕ) : ZMod 67) = 1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 2 * χZ 3 = 1; rw [h2, h3]; norm_num
  have h7 : χZ 7 = -1 := qchar_nonsq (p := 67) (by norm_num) (by norm_num) (by norm_num)
  have h8 : χZ 8 = -1 := by change quadraticChar (ZMod 67) ((2 * 4 : ℕ) : ZMod 67) = -1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 2 * χZ 4 = -1; rw [h2, h4]; norm_num
  have h9 : χZ 9 = 1 := qchar_sq (p := 67) (a := 9) (x := 3) (by norm_num) (by norm_num)
  have h10 : χZ 10 = 1 := by change quadraticChar (ZMod 67) ((2 * 5 : ℕ) : ZMod 67) = 1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 2 * χZ 5 = 1; rw [h2, h5]; norm_num
  have h11 : χZ 11 = -1 := qchar_nonsq (p := 67) (by norm_num) (by norm_num) (by norm_num)
  have h12 : χZ 12 = -1 := by change quadraticChar (ZMod 67) ((3 * 4 : ℕ) : ZMod 67) = -1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 3 * χZ 4 = -1; rw [h3, h4]; norm_num
  have h13 : χZ 13 = -1 := qchar_nonsq (p := 67) (by norm_num) (by norm_num) (by norm_num)
  have h14 : χZ 14 = 1 := by change quadraticChar (ZMod 67) ((2 * 7 : ℕ) : ZMod 67) = 1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 2 * χZ 7 = 1; rw [h2, h7]; norm_num
  have h15 : χZ 15 = 1 := by change quadraticChar (ZMod 67) ((3 * 5 : ℕ) : ZMod 67) = 1; rw [qchar_mul]; simp only [Nat.cast_ofNat]; change χZ 3 * χZ 5 = 1; rw [h3, h5]; norm_num
  have h16 : χZ 16 = 1 := qchar_sq (p := 67) (a := 16) (x := 4) (by norm_num) (by norm_num)
  have hvals : ∀ n : ℕ, 1 ≤ n → n ≤ 15 → χZ (n : ℤ) = vals67.getD (n - 1) 0 := fun n h1n h15n => by
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · linarith
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · linarith
  have hvals_dom : ∀ k : ℕ, k < 15 → χZ (k + 2 : ℕ) = ([-1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1] : List ℤ).getD k 0 := fun k hk => by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · exact h16
    · linarith
  have hb0 := exp_neg_bracket_of_taylor 67 0 1 1 104800 104801 95418 95420 104800 104801 (by norm_num) le_rfl (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb1 := exp_neg_bracket_of_taylor 67 0 28 25 107656 107658 92886 92889 107656 107658 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := exp_neg_bracket_of_taylor 67 0 13 10 114329 114331 87465 87467 114329 114331 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 := exp_neg_bracket_of_taylor 67 0 37 25 125227 125229 79853 79855 125227 125229 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb4 := exp_neg_bracket_of_taylor 67 0 157 100 132960 132962 75209 75211 132960 132962 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb5 := exp_neg_bracket_of_taylor 67 0 81 50 138118 138120 72400 72402 138118 138120 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb6 := exp_neg_bracket_of_taylor 67 1 19 10 135733 135736 54276 54279 184234 184243 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb7 := exp_neg_bracket_of_taylor 67 2 23 10 138822 138825 26923 26926 371390 371426 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb8 := exp_neg_bracket_of_taylor 67 3 14 5 143368 143371 5601 5603 1784885 1785240 (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hneg0 := m2_box_of_fp_cert (by norm_num) hlift h2 15 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) (by norm_num) 95420 92886 (by norm_num) 48903 1 21292 hb0.2 hb1.1 vals67 hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg1 := m2_box_of_fp_cert (by norm_num) hlift h2 15 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((28 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) (by norm_num) 92889 87465 (by norm_num) 40145 1 8769 hb1.2 hb2.1 vals67 hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg2 := m2_box_of_fp_cert (by norm_num) hlift h2 15 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((13 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) (by norm_num) 87467 79853 (by norm_num) (-13306) 1 1206 hb2.2 hb3.1 vals67 hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hneg3 := m2_box_of_fp_cert (by norm_num) hlift h2 15 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((37 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) (by norm_num) 79855 75209 (by norm_num) (-46040) 1 60 hb3.2 hb4.1 vals67 hvals rfl rfl rfl (by norm_num) (by norm_num)
  have hth1_neg : realParityTheta 67 χZ .odd1 1 < 0 := hneg0 1 ⟨by norm_num, by norm_num⟩
  have hneg_all : ∀ t ∈ Set.Icc (1 : ℝ) ((157 / 100 : ℝ) ^ 4), realParityTheta 67 χZ .odd1 t ≤ 0 := fun t ht => by
    rcases le_total t ((28 / 25 : ℝ) ^ 4) with h1t | h1t
    · exact (hneg0 t ⟨by norm_num; exact ht.1, by simpa only [Nat.cast_ofNat] using h1t⟩).le
    · rcases le_total t ((13 / 10 : ℝ) ^ 4) with h2t | h2t
      · exact (hneg1 t ⟨by simpa only [Nat.cast_ofNat] using h1t, by simpa only [Nat.cast_ofNat] using h2t⟩).le
      · rcases le_total t ((37 / 25 : ℝ) ^ 4) with h3t | h3t
        · exact (hneg2 t ⟨by simpa only [Nat.cast_ofNat] using h2t, by simpa only [Nat.cast_ofNat] using h3t⟩).le
        · exact (hneg3 t ⟨by simpa only [Nat.cast_ofNat] using h3t, by simpa only [Nat.cast_ofNat] using ht.2⟩).le
  have hgap := gap_of_fp_cert (by norm_num) hlift 15 (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < (((157 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) (by norm_num) 75211 72400 87565 74676 1 10 hb4.2 hb5.1 vals67 hvals rfl rfl rfl rfl (by norm_num) (26 / 100 : ℝ) (by norm_num)
  have hpos_all : ∀ t : ℝ, ((81 / 50 : ℝ) ^ 4) ≤ t → 0 < realParityTheta 67 χZ .odd1 t := by
    have h := (tierA_of_fp_cert (by norm_num) hlift false ⟨fun he => False.elim (χ.not_even_and_odd ⟨he, hodd⟩), by simp⟩
      15 72402 98835 1 2 (by norm_num : (0 : ℝ) < (((81 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4) (by norm_num) (by norm_num) hb5.2 _ hvals_dom rfl rfl rfl (by norm_num) (by norm_num)).1
    intro t ht; simpa [hodd.not_even] using h t (by simpa only [Nat.cast_ofNat] using ht)
  have hdvd15 : ∀ i : ℕ, i < 15 → (i + 1) ∣ 360360 := fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | (norm_num; done) | linarith
  have hf0 := antideriv_of_fp_cert (by norm_num) hlift 15 360360 (by norm_num) (by norm_num) (by norm_num) hdvd15 (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4) 95418 95420 14064874607 14078239646 1 21292 hb0.1 hb0.2 vals67 hvals rfl rfl rfl rfl (by norm_num)
  have hf1 := antideriv_of_fp_cert (by norm_num) hlift 15 360360 (by norm_num) (by norm_num) (by norm_num) hdvd15 (by norm_num : (0 : ℝ) < (((28 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) 92886 92889 15753305694 15763776288 1 8769 hb1.1 hb1.2 vals67 hvals rfl rfl rfl rfl (by norm_num)
  have hf2 := antideriv_of_fp_cert (by norm_num) hlift 15 360360 (by norm_num) (by norm_num) (by norm_num) hdvd15 (by norm_num : (0 : ℝ) < (((13 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) 87465 87467 18216594119 18221292804 1 1206 hb2.1 hb2.2 vals67 hvals rfl rfl rfl rfl (by norm_num)
  have hf3 := antideriv_of_fp_cert (by norm_num) hlift 15 360360 (by norm_num) (by norm_num) (by norm_num) hdvd15 (by norm_num : (0 : ℝ) < (((37 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4) 79853 79855 20084050281 20087411630 1 60 hb3.1 hb3.2 vals67 hvals rfl rfl rfl rfl (by norm_num)
  have hf4 := antideriv_of_fp_cert (by norm_num) hlift 15 360360 (by norm_num) (by norm_num) (by norm_num) hdvd15 (by norm_num : (0 : ℝ) < (((157 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4) 75209 75211 20499978651 20503078310 1 10 hb4.1 hb4.2 vals67 hvals rfl rfl rfl rfl (by norm_num)
  have hf5 := antideriv_of_fp_cert (by norm_num) hlift 15 360360 (by norm_num) (by norm_num) (by norm_num) hdvd15 (by norm_num : (0 : ℝ) < (((81 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4) 72400 72402 20530669311 20533468670 1 3 hb5.1 hb5.2 vals67 hvals rfl rfl rfl rfl (by norm_num)
  have hf6 := antideriv_of_fp_cert (by norm_num) hlift 15 360360 (by norm_num) (by norm_num) (by norm_num) hdvd15 (by norm_num : (0 : ℝ) < (((19 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) 54276 54279 17945698923 17948276060 1 1 hb6.1 hb6.2 vals67 hvals rfl rfl rfl rfl (by norm_num)
  have hf7 := antideriv_of_fp_cert (by norm_num) hlift 15 360360 (by norm_num) (by norm_num) (by norm_num) hdvd15 (by norm_num : (0 : ℝ) < (((23 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4) 26923 26926 9606818373 9608734850 1 1 hb7.1 hb7.2 vals67 hvals rfl rfl rfl rfl (by norm_num)
  have hf8 := antideriv_of_fp_cert (by norm_num) hlift 15 360360 (by norm_num) (by norm_num) (by norm_num) hdvd15 (by norm_num : (0 : ℝ) < (((14 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4) 5601 5603 2017816953 2019373070 1 1 hb8.1 hb8.2 vals67 hvals rfl rfl rfl rfl (by norm_num)
  have heng := tierB_odd_crossover_box_positivity_engine (by norm_num) hlift hodd
  have hsp := oddTheta_weight_integral_split_and_tail_drop (by norm_num) hlift
  have hLn : (1 / (1 : ℝ)) * (oddThetaAntideriv 67 χZ ((1 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((28 / 25 : ℝ) ^ 4)) +
      (1 / (28 / 25 : ℝ)) * (oddThetaAntideriv 67 χZ ((28 / 25 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((13 / 10 : ℝ) ^ 4)) +
      (1 / (13 / 10 : ℝ)) * (oddThetaAntideriv 67 χZ ((13 / 10 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((37 / 25 : ℝ) ^ 4)) +
      (1 / (37 / 25 : ℝ)) * (oddThetaAntideriv 67 χZ ((37 / 25 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((157 / 100 : ℝ) ^ 4)) ≤
      ∫ t in Set.Ioc (1 : ℝ) ((157 / 100 : ℝ) ^ 4), realParityTheta 67 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    rw [hsp.1 le_rfl (by norm_num : (1 : ℝ) ≤ (28 / 25 : ℝ) ^ 4) (by norm_num),
      hsp.1 (by norm_num : (1 : ℝ) ≤ (28 / 25 : ℝ) ^ 4) (by norm_num : (28 / 25 : ℝ) ^ 4 ≤ (13 / 10 : ℝ) ^ 4) (by norm_num),
      hsp.1 (by norm_num : (1 : ℝ) ≤ (13 / 10 : ℝ) ^ 4) (by norm_num : (13 / 10 : ℝ) ^ 4 ≤ (37 / 25 : ℝ) ^ 4) (by norm_num)]
    have hb_0 := heng.1 le_rfl (by norm_num : (1 : ℝ) ≤ 28 / 25) (fun t ht => (hneg0 t ⟨by norm_num; linarith [ht.1], by simpa only [Nat.cast_ofNat] using ht.2⟩).le)
    have hb_1 := heng.1 (by norm_num) (by norm_num : (28 / 25 : ℝ) ≤ 13 / 10) (fun t ht => (hneg1 t ⟨by simpa only [Nat.cast_ofNat] using ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩).le)
    have hb_2 := heng.1 (by norm_num) (by norm_num : (13 / 10 : ℝ) ≤ 37 / 25) (fun t ht => (hneg2 t ⟨by simpa only [Nat.cast_ofNat] using ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩).le)
    have hb_3 := heng.1 (by norm_num) (by norm_num : (37 / 25 : ℝ) ≤ 157 / 100) (fun t ht => (hneg3 t ⟨by simpa only [Nat.cast_ofNat] using ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩).le)
    norm_num at hb_0; linarith
  have hLp : (1 / (19 / 10 : ℝ)) * (oddThetaAntideriv 67 χZ ((81 / 50 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((19 / 10 : ℝ) ^ 4)) +
      (1 / (23 / 10 : ℝ)) * (oddThetaAntideriv 67 χZ ((19 / 10 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((23 / 10 : ℝ) ^ 4)) +
      (1 / (14 / 5 : ℝ)) * (oddThetaAntideriv 67 χZ ((23 / 10 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((14 / 5 : ℝ) ^ 4)) ≤
      ∫ t in Set.Ioi ((81 / 50 : ℝ) ^ 4), realParityTheta 67 χZ .odd1 t * t ^ (-(1 / 4 : ℝ)) := by
    have htd := hsp.2 (by norm_num : (1 : ℝ) ≤ (81 / 50 : ℝ) ^ 4) (by norm_num : (81 / 50 : ℝ) ^ 4 ≤ (14 / 5 : ℝ) ^ 4)
      (fun t ht => (hpos_all t (by linarith [show ((81 / 50 : ℝ) ^ 4) ≤ (14 / 5 : ℝ) ^ 4 by norm_num])).le)
    rw [hsp.1 (by norm_num : (1 : ℝ) ≤ (81 / 50 : ℝ) ^ 4) (by norm_num : (81 / 50 : ℝ) ^ 4 ≤ (19 / 10 : ℝ) ^ 4) (by norm_num),
      hsp.1 (by norm_num : (1 : ℝ) ≤ (19 / 10 : ℝ) ^ 4) (by norm_num : (19 / 10 : ℝ) ^ 4 ≤ (23 / 10 : ℝ) ^ 4) (by norm_num)] at htd
    have hb_0 := heng.2.1 (by norm_num) (by norm_num : (81 / 50 : ℝ) ≤ 19 / 10) (fun t ht => (hpos_all t ht.1).le)
    have hb_1 := heng.2.1 (by norm_num) (by norm_num : (19 / 10 : ℝ) ≤ 23 / 10)
      (fun t ht => (hpos_all t (by linarith [ht.1, show ((81 / 50 : ℝ) ^ 4) ≤ (19 / 10 : ℝ) ^ 4 by norm_num])).le)
    have hb_2 := heng.2.1 (by norm_num) (by norm_num : (23 / 10 : ℝ) ≤ 14 / 5)
      (fun t ht => (hpos_all t (by linarith [ht.1, show ((81 / 50 : ℝ) ^ 4) ≤ (23 / 10 : ℝ) ^ 4 by norm_num])).le)
    linarith
  have hfac_p : 0 < 2 * (67 : ℝ) / Real.pi := by positivity
  have hLsum : (2 * (67 : ℝ) / Real.pi) * (56 / 1000 : ℝ) ≤
      ((1 / (1 : ℝ)) * (oddThetaAntideriv 67 χZ ((1 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((28 / 25 : ℝ) ^ 4)) +
       (1 / (28 / 25 : ℝ)) * (oddThetaAntideriv 67 χZ ((28 / 25 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((13 / 10 : ℝ) ^ 4)) +
       (1 / (13 / 10 : ℝ)) * (oddThetaAntideriv 67 χZ ((13 / 10 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((37 / 25 : ℝ) ^ 4)) +
       (1 / (37 / 25 : ℝ)) * (oddThetaAntideriv 67 χZ ((37 / 25 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((157 / 100 : ℝ) ^ 4))) +
      ((1 / (19 / 10 : ℝ)) * (oddThetaAntideriv 67 χZ ((81 / 50 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((19 / 10 : ℝ) ^ 4)) +
       (1 / (23 / 10 : ℝ)) * (oddThetaAntideriv 67 χZ ((19 / 10 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((23 / 10 : ℝ) ^ 4)) +
       (1 / (14 / 5 : ℝ)) * (oddThetaAntideriv 67 χZ ((23 / 10 : ℝ) ^ 4) - oddThetaAntideriv 67 χZ ((14 / 5 : ℝ) ^ 4))) := by
    have hd0 := antideriv_diff_ge (d := -(472 / 10000 : ℝ)) hfac_p.le hf0.1 hf1.2 (by norm_num)
    have hd1 := antideriv_diff_ge (d := -(686 / 10000 : ℝ)) hfac_p.le hf1.1 hf2.2 (by norm_num)
    have hd2 := antideriv_diff_ge (d := -(520 / 10000 : ℝ)) hfac_p.le hf2.1 hf3.2 (by norm_num)
    have hd3 := antideriv_diff_ge (d := -(117 / 10000 : ℝ)) hfac_p.le hf3.1 hf4.2 (by norm_num)
    have hd4 := antideriv_diff_ge (d := (716 / 10000 : ℝ)) hfac_p.le hf5.1 hf6.2 (by norm_num)
    have hd5 := antideriv_diff_ge (d := (2313 / 10000 : ℝ)) hfac_p.le hf6.1 hf7.2 (by norm_num)
    have hd6 := antideriv_diff_ge (d := (2105 / 10000 : ℝ)) hfac_p.le hf7.1 hf8.2 (by norm_num)
    have hEq0 : (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 4 = (1 : ℝ) ^ 4 := by norm_num
    have hEq1 : (((28 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (28 / 25 : ℝ) ^ 4 := by norm_num
    have hEq2 : (((13 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4 = (13 / 10 : ℝ) ^ 4 := by norm_num
    have hEq3 : (((37 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ 4 = (37 / 25 : ℝ) ^ 4 := by norm_num
    have hEq4 : (((157 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) ^ 4 = (157 / 100 : ℝ) ^ 4 := by norm_num
    have hEq5 : (((81 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) ^ 4 = (81 / 50 : ℝ) ^ 4 := by norm_num
    have hEq6 : (((19 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4 = (19 / 10 : ℝ) ^ 4 := by norm_num
    have hEq7 : (((23 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 4 = (23 / 10 : ℝ) ^ 4 := by norm_num
    have hEq8 : (((14 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 4 = (14 / 5 : ℝ) ^ 4 := by norm_num
    rw [hEq0, hEq1] at hd0; rw [hEq1, hEq2] at hd1; rw [hEq2, hEq3] at hd2; rw [hEq3, hEq4] at hd3
    rw [hEq5, hEq6] at hd4; rw [hEq6, hEq7] at hd5; rw [hEq7, hEq8] at hd6
    linarith
  have hgap' : ∀ t ∈ Set.Icc ((157 / 100 : ℝ) ^ 4) ((81 / 50 : ℝ) ^ 4), -(26 / 100 : ℝ) ≤ realParityTheta 67 χZ .odd1 t :=
    fun t ht => hgap t ⟨by simpa only [Nat.cast_ofNat] using ht.1, by simpa only [Nat.cast_ofNat] using ht.2⟩
  have hpos_contract : NoSiegelZeroPositivityContract (completedCharAbsorber 67 χZ .odd1) :=
    heng.2.2 (by norm_num) (by norm_num) (by norm_num) hneg_all hgap' (fun t ht => (hpos_all t ht).le) hLn hLp
      (tierB_combine_pos (by norm_num) (by norm_num) hLsum (by norm_num))
  have hd := unconditional_noSiegelZero_of_realTheta_cert (by norm_num) hp67.1 hp67.2.1 hlift
    (by simp [hodd.not_even]; exact hth1_neg.ne) (by simp [hodd.not_even]; exact hpos_contract)
  exact ⟨hth1_neg, hp67.1, hp67.2.1, hd.1, hlift, hd.2.1, hd.2.2.1, hd.2.2.2⟩

/-- **`GRH3c.2` (Master Unconditional Siegel-Zero Exclusion Theorem for 10 Fundamental Discriminants):**
    Unconditionally discharges `χ.IsPrimitive`, `χ⁻¹ = χ`, `χ.rootNumber = 1`, `NoSiegelZeroPositivityContract`,
    `∀ σ ∈ (1/2, 1), DirichletCharacter.LFunction χ σ ≠ 0`, and non-vacuous `#123` `SiegelZeroParityInterface`
    for **7 Tier-A discriminants** (`d = -3, -4, -7, -8, -11, +5, +8`) AND **3 Tier-B Heegner inert champions**
    (`d = -19, -43, -67`), while simultaneously certifying `RH-GUARD-10` (`Θ_χ(1) < 0` on all three)! -/
theorem certified_unconditional_noSiegelZero_ten_fundamental_discriminants :
    letI := fact_prime3; letI := fact_prime5; letI := fact_prime7; letI := fact_prime11
    letI := fact_prime19; letI := fact_prime43; letI := fact_prime67
    (CertifiedNoSiegelZero 3 (oddPrimeQuadCharC 3) (fun n => quadraticChar (ZMod 3) (n : ZMod 3)) ∧
     CertifiedNoSiegelZero 4 char4C (fun n => ZMod.χ₄ (n : ZMod 4)) ∧
     CertifiedNoSiegelZero 7 (oddPrimeQuadCharC 7) (fun n => quadraticChar (ZMod 7) (n : ZMod 7)) ∧
     CertifiedNoSiegelZero 8 char8OddC (fun n => ZMod.χ₈' (n : ZMod 8)) ∧
     CertifiedNoSiegelZero 11 (oddPrimeQuadCharC 11) (fun n => quadraticChar (ZMod 11) (n : ZMod 11)) ∧
     CertifiedNoSiegelZero 5 (oddPrimeQuadCharC 5) (fun n => quadraticChar (ZMod 5) (n : ZMod 5)) ∧
     CertifiedNoSiegelZero 8 char8EvenC (fun n => ZMod.χ₈ (n : ZMod 8))) ∧
    (realParityTheta 19 (fun n => quadraticChar (ZMod 19) (n : ZMod 19)) .odd1 1 < 0 ∧
     realParityTheta 43 (fun n => quadraticChar (ZMod 43) (n : ZMod 43)) .odd1 1 < 0 ∧
     realParityTheta 67 (fun n => quadraticChar (ZMod 67) (n : ZMod 67)) .odd1 1 < 0) ∧
    (CertifiedNoSiegelZero 19 (oddPrimeQuadCharC 19) (fun n => quadraticChar (ZMod 19) (n : ZMod 19)) ∧
     CertifiedNoSiegelZero 43 (oddPrimeQuadCharC 43) (fun n => quadraticChar (ZMod 43) (n : ZMod 43)) ∧
     CertifiedNoSiegelZero 67 (oddPrimeQuadCharC 67) (fun n => quadraticChar (ZMod 67) (n : ZMod 67))) :=
  ⟨certified_tierA_seven_fundamental_discriminants,
    ⟨cert_heegner19.1, cert_heegner43.1, cert_heegner67.1⟩,
    ⟨cert_heegner19.2, cert_heegner43.2, cert_heegner67.2⟩⟩

end

#print axioms certified_tierA_seven_fundamental_discriminants
#print axioms certified_unconditional_noSiegelZero_ten_fundamental_discriminants

end ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
