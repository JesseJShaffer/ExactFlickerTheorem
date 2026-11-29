module

public import RiemannHypothesis.Research.G3GuardBoxCheckEngine
public import RiemannHypothesis.Research.WalkupBinomialTuranAndCyclotomicBridge
public import RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
public import RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
public import RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
public import RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.G3GuardDiscriminantsAllNTuran

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC ExactFlickerTheorem.RiemannHypothesis.Research.ParametricLogConcaveTuranEngine ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranTailAndMono ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranBoxEngine ExactFlickerTheorem.RiemannHypothesis.Research.DirichletUniformTailAndDampedTuranEngine ExactFlickerTheorem.RiemannHypothesis.Research.WalkupBinomialTuranAndCyclotomicBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngineP8 ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems ExactFlickerTheorem.RiemannHypothesis.Research.G3GuardBoxCheckEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem ExactFlickerTheorem.RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem

@[expose] public section

/-! `GRH37.4`: `d = +29` undamped all-`n` deg-2 Turan; `d ∈ {-7,+17,+28,+89}` `cosh`-damped; Walkup `ℚ(√-7,i)` + `G3-GUARD-02/03`. -/
theorem fact_prime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
theorem fact_prime17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
theorem fact_prime89 : Fact (Nat.Prime 89) := ⟨by norm_num⟩
private lemma nat_le_of_intLeB {a b : ℕ} (h : intLeB a b = true) : a ≤ b := by exact_mod_cast intLeB_spec h
private lemma nat_lt_of_intLeB {a b : ℕ} (h : intLeB (a + 1) b = true) : a < b := Nat.lt_of_succ_le (by exact_mod_cast intLeB_spec h)

-- ============================================================================
-- SECTION 1: CHARACTER LIFTS (`d = +28` VIA `χ₄ · χ₇` + CERTIFIED `d ∈ {-7, 17, 29, 89}`)
-- ============================================================================

def chi28Z (n : ℤ) : ℤ :=
  letI := fact_prime7
  ZMod.χ₄ (n : ZMod 4) * quadraticChar (ZMod 7) (n : ZMod 7)

noncomputable def char28EvenC : DirichletCharacter ℂ 28 :=
  letI := fact_prime7
  DirichletCharacter.changeLevel (by norm_num : 7 ∣ 28) (oddPrimeQuadCharC 7) *
    DirichletCharacter.changeLevel (by norm_num : 4 ∣ 28) char4C

private lemma not_isUnit_zmod_of_not_isCoprime {N : ℕ} [NeZero N] {n : ℤ} (h : ¬ IsCoprime n (N : ℤ)) : ¬ IsUnit (n : ZMod N) := by
  intro hu
  have hco : IsUnit ((n.natAbs : ℤ) : ZMod N) := by
    rcases Int.natAbs_eq n with hn | hn
    · exact (congrArg (fun x : ℤ => (x : ZMod N)) hn ▸ hu :)
    · have : ((n.natAbs : ℤ) : ZMod N) = -(n : ZMod N) := by
        calc ((n.natAbs : ℤ) : ZMod N) = (((-(-n.natAbs : ℤ) : ℤ) : ZMod N)) := by simp
          _ = ((-n : ℤ) : ZMod N) := by rw [← hn]
          _ = -(n : ZMod N) := Int.cast_neg n
      rw [this]; exact hu.neg
  have h1 : IsUnit (n.natAbs : ZMod N) := by simpa using hco
  rw [ZMod.isUnit_iff_coprime] at h1; exact h (Int.isCoprime_iff_nat_coprime.mpr (by simpa using h1))

private def vals7_q : List ℤ := [1, 1, -1, 1, -1, -1, 0, 1, 1, -1, 1, -1, -1, 0, 1]
private def wits7_q : List ℕ := [1, 3, 0, 2, 0, 0, 0, 1, 3, 0, 2, 0, 0, 0, 1]
private def vals17_q : List ℤ := [1, 1, -1, 1, -1, -1, -1, 1, 1, -1]
private def wits17_q : List ℕ := [1, 6, 0, 2, 0, 0, 0, 5, 3, 0]
private def vals29_q : List ℤ := [1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1]
private def wits29_q : List ℕ := [1, 0, 0, 2, 11, 8, 6, 0, 3, 0, 0, 0, 10]
private def vals89_q : List ℤ := [1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1]
private def wits89_q : List ℕ := [1, 25, 0, 2, 19, 0, 0, 39, 3, 30, 10, 0, 0, 0, 0, 4, 27, 14, 0, 38, 33, 17, 0]
private theorem q7_chk : checkQuadList 7 1 vals7_q wits7_q = true := rfl
private theorem q17_chk : checkQuadList 17 1 vals17_q wits17_q = true := rfl
private theorem q29_chk : checkQuadList 29 1 vals29_q wits29_q = true := rfl
private theorem q89_chk : checkQuadList 89 1 vals89_q wits89_q = true := rfl

private lemma char28EvenC_primitive_and_lift :
    char28EvenC.IsPrimitive ∧ char28EvenC⁻¹ = char28EvenC ∧ char28EvenC.Even ∧ IsRealCharLift 28 char28EvenC chi28Z := by
  let := fact_prime7
  have h4 := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.1.2.1
  have h7 := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.1.2.2.1
  have hlift4 := h4.2.2.2.1; have hlift7 := h7.2.2.2.1
  have heval_int : ∀ n : ℤ, (char28EvenC (n : ZMod 28) : ℂ) = (chi28Z n : ℂ) := fun n => by
    unfold char28EvenC chi28Z; rw [MulChar.mul_apply]
    by_cases hcop : IsCoprime n (28 : ℤ)
    · rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' (oddPrimeQuadCharC 7) (by norm_num : 7 ∣ 28) hcop,
          DirichletCharacter.changeLevel_eq_cast_of_dvd' char4C (by norm_num : 4 ∣ 28) hcop, ← hlift7.1 n, ← hlift4.1 n, Int.cast_mul]; ring
    · rw [MulChar.map_nonunit _ (not_isUnit_zmod_of_not_isCoprime hcop), zero_mul]
      have h47 : ¬ IsCoprime n (4 : ℤ) ∨ ¬ IsCoprime n (7 : ℤ) := by
        by_contra h; rw [not_or, not_not, not_not] at h; exact hcop (by simpa [show (28 : ℤ) = 4 * 7 by norm_num] using h.1.mul_right h.2)
      rcases h47 with h4n | h7n
      · have hz4 : ZMod.χ₄ (n : ZMod 4) = 0 := by exact_mod_cast (by rw [hlift4.1 n, MulChar.map_nonunit _ (not_isUnit_zmod_of_not_isCoprime h4n)] : (ZMod.χ₄ (n : ZMod 4) : ℂ) = 0)
        simp [hz4]
      · have hz7 : quadraticChar (ZMod 7) (n : ZMod 7) = 0 := by exact_mod_cast (by rw [hlift7.1 n, MulChar.map_nonunit _ (not_isUnit_zmod_of_not_isCoprime h7n)] : (quadraticChar (ZMod 7) (n : ZMod 7) : ℂ) = 0)
        simp [hz7]
  have hval : ∀ n : ℤ, chi28Z n = 0 ∨ chi28Z n = 1 ∨ chi28Z n = -1 := fun n => by
    unfold chi28Z; rcases hlift4.2 n with h1 | h1 | h1 <;> rcases hlift7.2 n with h2 | h2 | h2 <;> simp [h1, h2]
  have hlift : IsRealCharLift 28 char28EvenC chi28Z := ⟨fun n => (heval_int n).symm, hval⟩
  have hinv : char28EvenC⁻¹ = char28EvenC := by
    unfold char28EvenC; rw [mul_inv_rev, mul_comm, ← map_inv, ← map_inv, h7.2.1, h4.2.1]
  have heven : char28EvenC.Even := by
    change char28EvenC (-1 : ZMod 28) = 1; unfold char28EvenC; rw [MulChar.mul_apply]
    have hcop : IsCoprime (-1 : ℤ) (28 : ℤ) := ⟨-1, 0, by norm_num⟩
    have hc1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (oddPrimeQuadCharC 7) (by norm_num : 7 ∣ 28) hcop
    have hc2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' char4C (by norm_num : 4 ∣ 28) hcop
    simp only [Int.cast_neg, Int.cast_one] at hc1 hc2
    have h7o : (oddPrimeQuadCharC 7) (-1 : ZMod 7) = -1 := (oddPrimeQuadCharC_primitive_and_lift 7 (by norm_num)).2.2.2.1 (by norm_num)
    have h4o : char4C (-1 : ZMod 4) = -1 := by
      have hz : (ZMod.χ₄ ((-1 : ℤ) : ZMod 4) : ℂ) = char4C ((-1 : ℤ) : ZMod 4) := hlift4.1 (-1)
      have hc3 : ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1 := by rw [show ((-1 : ℤ) : ZMod 4) = (3 : ZMod 4) from rfl]; norm_num [ZMod.χ₄]
      rw [show (-1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by norm_num, ← hz, hc3]; norm_num
    rw [hc1, hc2, h7o, h4o]; norm_num
  have hprim : char28EvenC.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]; by_contra hne
    have hdvd := char28EvenC.conductor_dvd_level; have hle := Nat.le_of_dvd (by norm_num) hdvd
    have : NeZero char28EvenC.conductor := ⟨char28EvenC.conductor_ne_zero⟩
    have hkill : ∀ k : ℕ, char28EvenC.conductor ∣ k → IsCoprime (k + 1 : ℤ) (28 : ℤ) → char28EvenC (((k + 1 : ℕ) : ℤ) : ZMod 28) ≠ 1 → False := fun k hdk hcop hv => by
      have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd' char28EvenC.primitiveCharacter hdvd hcop; rw [char28EvenC.changeLevel_primitiveCharacter] at hc
      have hmod : (((k : ℤ) + 1 : ℤ) : ZMod char28EvenC.conductor) = 1 := by
        rw [Int.cast_add, Int.cast_natCast, Int.cast_one, (ZMod.natCast_eq_zero_iff k char28EvenC.conductor).mpr hdk, zero_add]
      rw [hmod, map_one] at hc
      exact hv (by simpa [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one] using hc)
    have hq7 := quadChar_eq_of_checkQuadList (p := 7) (by norm_num) (by norm_num) vals7_q wits7_q q7_chk
    have hlen7 : vals7_q.length = 15 := rfl
    have h5 : char28EvenC (((4 + 1 : ℕ) : ℤ) : ZMod 28) ≠ 1 := by
      rw [show (((4 + 1 : ℕ) : ℤ) : ZMod 28) = ((5 : ℤ) : ZMod 28) from by norm_num, heval_int 5]; unfold chi28Z
      have h5q : quadraticChar (ZMod 7) ((5 : ℕ) : ZMod 7) = -1 := (hq7 5 (by norm_num) (by rw [hlen7]; norm_num)).trans rfl
      rw [show ZMod.χ₄ ((5 : ℤ) : ZMod 4) = 1 from by rw [show ((5 : ℤ) : ZMod 4) = (1 : ZMod 4) from rfl]; norm_num [ZMod.χ₄],
        show quadraticChar (ZMod 7) ((5 : ℤ) : ZMod 7) = -1 from by simpa [Int.cast_natCast] using h5q]; norm_num
    have h15 : char28EvenC (((14 + 1 : ℕ) : ℤ) : ZMod 28) ≠ 1 := by
      rw [show (((14 + 1 : ℕ) : ℤ) : ZMod 28) = ((15 : ℤ) : ZMod 28) from by norm_num, heval_int 15]; unfold chi28Z
      have h15q : quadraticChar (ZMod 7) ((15 : ℕ) : ZMod 7) = 1 := (hq7 15 (by norm_num) (by rw [hlen7])).trans rfl
      rw [show ZMod.χ₄ ((15 : ℤ) : ZMod 4) = -1 from by rw [show ((15 : ℤ) : ZMod 4) = (3 : ZMod 4) from rfl]; norm_num [ZMod.χ₄],
        show quadraticChar (ZMod 7) ((15 : ℤ) : ZMod 7) = 1 from by simpa [Int.cast_natCast] using h15q]; norm_num
    have hlt28 : char28EvenC.conductor < 28 := lt_of_le_of_ne hle hne
    have h414 : char28EvenC.conductor ∣ 4 ∨ char28EvenC.conductor ∣ 14 := by
      by_cases h7c : 7 ∣ char28EvenC.conductor
      · right; rcases h7c with ⟨m, hm⟩
        have hm4 : m ∣ 4 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 7) (by rw [← hm]; exact hdvd)
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hz => char28EvenC.conductor_ne_zero (by rw [hm, hz, mul_zero])
        have hm_lt4 : m < 4 := by by_contra hmge; have h28 : 28 ≤ char28EvenC.conductor := by { rw [hm]; linarith [not_lt.mp hmge] }; exact absurd h28 (not_le_of_gt hlt28)
        rcases m with _ | _ | _ | _ | _ <;> [exact absurd hm_pos (by norm_num); exact ⟨2, by rw [hm]⟩; exact ⟨1, by rw [hm]⟩; exact absurd hm4 (by norm_num); exact absurd hm_lt4 (by norm_num)]
      · left; exact ((Nat.Prime.coprime_iff_not_dvd fact_prime7.out).mpr h7c).symm.dvd_of_dvd_mul_left (show char28EvenC.conductor ∣ 7 * 4 from hdvd)
    rcases h414 with h_4 | h_14
    · exact hkill 4 h_4 ⟨-11, 2, by norm_num⟩ h5
    · exact hkill 14 h_14 ⟨-13, 7, by norm_num⟩ h15
  exact ⟨hprim, hinv, heven, hlift⟩

private lemma chi28Z_of_nat {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 13) :
    chi28Z (n : ℤ) = ([1, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, -1] : List ℤ).getD (n - 1) 0 := by
  let := fact_prime7
  have hqr : quadraticChar (ZMod 7) ((n : ℕ) : ZMod 7) = vals7_q.getD (n - 1) 0 := by
    simpa using quadChar_eq_of_checkQuadList (p := 7) (by norm_num) (by norm_num) vals7_q wits7_q q7_chk n hn (by rw [show vals7_q.length = 15 from rfl]; linarith)
  have hc4 : ∀ m : ℕ, ZMod.χ₄ ((m : ℕ) : ZMod 4) = ([0, 1, 0, -1] : List ℤ).getD (m % 4) 0 := fun m => by
    rw [ZMod.χ₄_nat_mod_four]; have hlt := Nat.mod_lt m (by norm_num : 0 < 4)
    rcases hm : m % 4 with _ | _ | _ | _ | _ <;> [norm_num [ZMod.χ₄]; norm_num [ZMod.χ₄]; norm_num [ZMod.χ₄]; norm_num [ZMod.χ₄]; (exfalso; linarith)]
  unfold chi28Z; simp only [Int.cast_natCast]; rw [hc4 n, hqr]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n' <;> (try rfl) <;> linarith

private theorem char28EvenC_certified : CertifiedNoSiegelZero 28 char28EvenC chi28Z := by
  have hp := char28EvenC_primitive_and_lift
  have hpar : char28EvenC.Even ↔ true = true := ⟨fun _ => rfl, fun _ => hp.2.2.1⟩
  have hvals : ∀ j : ℕ, j < 12 → chi28Z ((j + 2 : ℕ) : ℤ) = ([0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, -1] : List ℤ).getD j 0 := fun j hj => by
    rw [chi28Z_of_nat (by linarith) (by linarith)]
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _; rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; exfalso; linarith
  exact cert_of_tierA (by norm_num) hp.1 hp.2.1 hp.2.2.2 true hpar
    12 0 111873 111874 89386 89388 111873 111874 6776 1 3867 (by norm_num) (by norm_num) (by norm_num)
    rfl rfl (by norm_num) (by norm_num [pow_zero]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    [0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, -1] hvals rfl rfl rfl (by norm_num) (by norm_num)

-- ============================================================================
-- SECTION 2: ANALYTIC LOG-DERIV CHAIN, MVT, TAIL CHECKER & POINT WITNESSES
-- ============================================================================

private lemma h1R_pos_of_nonneg {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} {ε : CharParity}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1) (hlift : IsRealCharLift D χ χZ)
    (hpar : ε = .even0 ∧ χ.Even ∨ ε = .odd1 ∧ χ.Odd) (hχ1 : χZ 1 = 1)
    (hpos : ∀ u : ℝ, 0 ≤ u → 0 < 1 + charRSeries D χZ ε 0 u) :
    ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries D χZ ε 0 t := fun t ht => by
  rcases le_or_gt 0 t with hnn | hneg
  · exact hpos t hnn
  · have hT0p : ∀ s : ℝ, 0 < charT0 D ε s := fun s => by unfold charT0; positivity
    have hKpos : 0 < charPolyaKernel D χZ ε (-t) := by rw [charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε (-t)]; exact mul_pos (hT0p (-t)) (hpos (-t) (by linarith))
    have hKt : 0 < charPolyaKernel D χZ ε t := by rw [← charPolyaKernel_even hD2 hprim hinv hroot hlift hpar t]; exact hKpos
    rw [charPolyaKernel_eq_T0_mul_one_add_R hD2 hlift hχ1 ε t] at hKt; exact (mul_pos_iff_of_pos_left (hT0p t)).mp hKt

private lemma charLogDeriv3_eq_of_chain {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} {ε : CharParity}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1) (hlift : IsRealCharLift D χ χZ)
    (hpar : ε = .even0 ∧ χ.Even ∨ ε = .odd1 ∧ χ.Odd) (hχ1 : χZ 1 = 1)
    (h1R : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries D χZ ε 0 t) {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    iteratedDeriv 3 (fun t => Real.log (charPolyaKernel D χZ ε t)) u = -8 * charXVar D u + charLog1RDeriv3 D χZ ε u := by
  have hc := (hasDerivAt_log_charPolyaKernel_chain hD2 hprim hinv hroot hlift hpar hχ1 h1R).1
  have h2d := (hc u hu).2.2.2.2.2.1; have hd0 := charRSeries_hasDerivAt hD2 hlift ε hu; have h1p := h1R u hu
  have hdx : HasDerivAt (charXVar D) (2 * charXVar D u) u :=
    (((Real.hasDerivAt_exp (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)).const_mul (Real.pi / (D : ℝ))).congr_deriv (by unfold charXVar; ring)
  set R0 := charRSeries D χZ ε 0 u; set R1 := charRSeries D χZ ε 1 u; set R2 := charRSeries D χZ ε 2 u; set R3 := charRSeries D χZ ε 3 u
  have hnum := (hd0.2.2.1.mul (hd0.1.const_add 1)).sub ((hd0.2.1.pow 2).congr_deriv (by ring : (↑(2 : ℕ) * R1 ^ (2 - 1)) * R2 = 2 * R1 * R2))
  have hden := ((hd0.1.const_add 1).pow 2).congr_deriv (by ring : (↑(2 : ℕ) * (1 + R0) ^ (2 - 1)) * R1 = 2 * (1 + R0) * R1)
  have hfn := (hdx.const_mul (-4)).add (hnum.div hden (pow_ne_zero 2 h1p.ne'))
  have hcon : ∀ᶠ t in 𝓝 u, iteratedDeriv 2 (fun s => Real.log (charPolyaKernel D χZ ε s)) t =
      -4 * charXVar D t + (charRSeries D χZ ε 2 t * (1 + charRSeries D χZ ε 0 t) - charRSeries D χZ ε 1 t ^ 2) / (1 + charRSeries D χZ ε 0 t) ^ 2 :=
    Filter.eventually_of_mem (Ioi_mem_nhds hu) fun t ht => (hc t ht).2.2.2.2.1
  rw [h2d.unique (hfn.congr_of_eventuallyEq hcon)]; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; dsimp only [R0, R1, R2, R3]; unfold charLog1RDeriv3; dsimp only; field_simp [h1p.ne']; ring

private lemma prefix_L3_of_L4_le {f L4 : ℝ → ℝ} {tgt β₀ : ℝ}
    (hf0 : f 0 = 0) (hderiv : ∀ t ∈ Set.Icc 0 tgt, HasDerivAt f (L4 t) t) (hL4 : ∀ t ∈ Set.Icc 0 tgt, L4 t ≤ 16 * β₀) :
    ∀ u ∈ Set.Icc 0 tgt, f u ≤ 16 * β₀ * u := fun u hu => by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [hf0]
  · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f L4 hu_pos
      (fun t ht => (hderiv t ⟨ht.1, ht.2.trans hu.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le.trans hu.2⟩)
    have hdiv : (f u - f 0) / (u - 0) ≤ 16 * β₀ := by rw [← hmv]; exact hL4 c ⟨hc.1.le, hc.2.le.trans hu.2⟩
    rw [hf0, sub_zero, sub_zero, div_le_iff₀ hu_pos] at hdiv; linarith

private lemma polyaEPoly_abs_le_1_2_4_8_16 (j : ℕ) (hj : j ≤ 4) {z : ℝ} (hz : 1 ≤ z) :
    |polyaEPoly j z| ≤ (([1, 2, 4, 8, 16] : List ℕ).getD j 16 : ℝ) * z ^ j := by
  rcases j with _ | _ | _ | _ | j'
  · simp [polyaEPoly]
  · simp [polyaEPoly]; rw [abs_of_nonneg (by linarith)]
  · simp [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
  · simp [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith [show 0 ≤ (z - 1) ^ 2 * z by positivity]
  · have hj0 : j' = 0 := Nat.lt_one_iff.mp (by linarith); subst hj0
    simp [polyaEPoly]; rw [abs_le]; constructor <;> [nlinarith [show 0 ≤ z * (z - 1) ^ 2 by positivity]; nlinarith [show 0 ≤ z * (z - 1) by positivity]]

def natTailBdAt (isOdd : Bool) (AK xmin5 eHi qHi j pj : ℕ) : Bool :=
  let B := ([1, 2, 4, 8, 16] : List ℕ).getD j 16
  let p := if isOdd then j + 1 else j; let mul := if isOdd then 2 * xmin5 else 1
  intLeB (B * (AK * xmin5) ^ p * eHi ^ 20 * 100000 : ℕ) (mul * pj * (10000000000 - qHi * qHi) * 10 ^ (5 * j + 90) : ℕ)

def natTailCheck (D : ℕ) (isOdd : Bool) (K cur : ℕ) (pjs : List ℕ) : Bool :=
  let xmin5 := (xBounds5 D cur cur).1; let AK := (K + 2) ^ 2 - 1
  let step5 := (AK * xmin5) / 20; let qhalf5 := ((2 * K + 5) * xmin5) / 8
  let eHi := (expNegPt5 step5).2; let qHi := (expNegPt5 qhalf5).2
  intLeB 1 xmin5 && intLeB 1 K && intLeB AK 2047 && intLeB cur 800000 && intLeB 1 (expNegU5 cur).1 &&
    intLeB ((xBounds5 D cur cur).2 : ℤ) 400000 && intLeB step5 200000 && intLeB qhalf5 200000 &&
    intLeB 800000 (AK * xmin5) && intLeB (qHi * qHi + 1) 10000000000 &&
    (List.zip [0, 1, 2, 3, 4] pjs).all fun (j, pj) => natTailBdAt isOdd AK xmin5 eHi qHi j pj

private lemma natTailCheck_sound {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    {K cur tgt : ℕ} (pjs : List ℕ) (hlen : pjs.length ≤ 5) (hchk : natTailCheck D isOdd K cur pjs = true)
    {j : ℕ} (hj : j < pjs.length) {u : ℝ} (hu : u ∈ Set.Icc ((cur : ℝ) / 100000) ((tgt : ℝ) / 100000)) :
    |∑' m : ℕ, charRTerm D χZ ε j (m + K) u| ≤ ((pjs.getD j 0 : ℕ) : ℝ) / 100000 := by
  unfold natTailCheck at hchk
  have hb := Bool.and_eq_true_iff.mp hchk; have h9 := Bool.and_eq_true_iff.mp hb.1; have h8 := Bool.and_eq_true_iff.mp h9.1
  have h7 := Bool.and_eq_true_iff.mp h8.1; have h6 := Bool.and_eq_true_iff.mp h7.1; have h5 := Bool.and_eq_true_iff.mp h6.1
  have h4 := Bool.and_eq_true_iff.mp h5.1; have h3 := Bool.and_eq_true_iff.mp h4.1; have h2 := Bool.and_eq_true_iff.mp h3.1
  have h1 := Bool.and_eq_true_iff.mp h2.1
  set xmin5 := (xBounds5 D cur cur).1; set AK := (K + 2) ^ 2 - 1; set step5 := AK * xmin5 / 20; set qhalf5 := (2 * K + 5) * xmin5 / 8
  set eHi := (expNegPt5 step5).2; set qHi := (expNegPt5 qhalf5).2
  have hxmin_pos : 0 < xmin5 := by exact_mod_cast intLeB_spec h1.1
  have hK1 : 1 ≤ K := by exact_mod_cast intLeB_spec h1.2
  have hstep_le : step5 ≤ 200000 := by exact_mod_cast intLeB_spec h6.2
  have hqhalf_le : qhalf5 ≤ 200000 := by exact_mod_cast intLeB_spec h7.2
  have h8e5 : 800000 ≤ AK * xmin5 := by exact_mod_cast intLeB_spec h8.2
  have hq_lt : qHi * qHi + 1 ≤ 10000000000 := by exact_mod_cast intLeB_spec h9.2
  have hx_cur := box_unpack hD2 (u := (cur : ℝ) / 100000) le_rfl le_rfl h3.2 h4.2 h5.2
  have hxmin_u : (xmin5 : ℝ) / 100000 ≤ charXVar D u :=
    hx_cur.1.trans (by unfold charXVar; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.1])) (by positivity))
  have hAK_eq : charAShift K = (AK : ℝ) := by unfold charAShift; rw [show AK = (K + 2) ^ 2 - 1 from rfl, Nat.cast_sub (Nat.one_le_pow 2 _ (Nat.succ_pos _))]; push_cast; ring
  have he20 : Real.exp (-(charAShift K * ((xmin5 : ℝ) / 100000))) ≤ (eHi : ℝ) ^ 20 / 10 ^ 100 := by
    have hmr : (20 : ℝ) * (step5 : ℝ) ≤ (AK : ℝ) * (xmin5 : ℝ) := by exact_mod_cast Nat.mul_div_le (AK * xmin5) 20
    have hexp : Real.exp (-(charAShift K * ((xmin5 : ℝ) / 100000))) ≤ (Real.exp (-((step5 : ℝ) / 100000))) ^ 20 := by rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr; rw [hAK_eq]; linarith
    exact hexp.trans ((pow_le_pow_left₀ (Real.exp_pos _).le (expNegPt5_sound hstep_le).2 20).trans (le_of_eq (by ring)))
  have hq2 : Real.exp (-(↑(2 * K + 5) * ((xmin5 : ℝ) / 100000) / 4)) ≤ (qHi : ℝ) ^ 2 / 10 ^ 10 := by
    have hmr : (8 : ℝ) * (qhalf5 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) * (xmin5 : ℝ) := by exact_mod_cast Nat.mul_div_le ((2 * K + 5) * xmin5) 8
    have hexp : Real.exp (-(↑(2 * K + 5) * ((xmin5 : ℝ) / 100000) / 4)) ≤ (Real.exp (-((qhalf5 : ℝ) / 100000))) ^ 2 := by rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by linarith)
    exact hexp.trans ((pow_le_pow_left₀ (Real.exp_pos _).le (expNegPt5_sound hqhalf_le).2 2).trans (le_of_eq (by ring)))
  have hq_lt1 : (qHi : ℝ) ^ 2 / 10 ^ 10 < 1 := by
    have hqs : qHi * qHi < 10 ^ 10 := by simpa using Nat.lt_of_succ_le hq_lt
    have hqr : (qHi : ℝ) * qHi < 10 ^ 10 := by exact_mod_cast hqs
    rw [sq]; linarith
  have h8z : 8 ≤ charAShift K * ((xmin5 : ℝ) / 100000) := by
    rw [hAK_eq]; have h8r : (800000 : ℝ) ≤ (AK : ℝ) * xmin5 := by exact_mod_cast h8e5
    linarith
  have hj4 : j ≤ 4 := by linarith
  have hmem : (j, pjs.getD j 0) ∈ List.zip [0, 1, 2, 3, 4] pjs := by
    rcases j with _ | _ | _ | _ | j'
    · rcases pjs with _ | ⟨_, _⟩ <;> [exact absurd hj (by simp); simp]
    · rcases pjs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> [exact absurd hj (by simp); exact absurd hj (by simp); simp]
    · rcases pjs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> [exact absurd hj (by simp); exact absurd hj (by simp); exact absurd hj (by simp); simp]
    · rcases pjs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> [exact absurd hj (by simp); exact absurd hj (by simp); exact absurd hj (by simp); exact absurd hj (by simp); simp]
    · have : j' = 0 := by linarith
      subst this; rcases pjs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> [exact absurd hj (by simp); exact absurd hj (by simp); exact absurd hj (by simp); exact absurd hj (by simp); exact absurd hj (by simp); simp]
  have hbd_nat : ([1, 2, 4, 8, 16] : List ℕ).getD j 16 * (AK * xmin5) ^ (if isOdd then j + 1 else j) * eHi ^ 20 * 100000 ≤
      (if isOdd then 2 * xmin5 else 1) * pjs.getD j 0 * (10000000000 - qHi * qHi) * 10 ^ (5 * j + 90) := by
    exact_mod_cast intLeB_spec ((List.all_eq_true.mp hb.2) (j, pjs.getD j 0) hmem)
  have hqdiff : (0 : ℝ) < 1 - (qHi : ℝ) ^ 2 / 10 ^ 10 := by linarith
  have htail := char_tail_abs_le hD2 hlift ε j K j (B := (([1, 2, 4, 8, 16] : List ℕ).getD j 16 : ℝ))
    hK1 (by positivity) hj4 (by positivity) (by positivity) hq_lt1 (fun z hz => polyaEPoly_abs_le_1_2_4_8_16 j hj4 hz)
    h8z he20 hq2 (by linarith [hu.1, show (0 : ℝ) ≤ (cur : ℝ) / 100000 by positivity]) hxmin_u
  have hbdR : ((([1, 2, 4, 8, 16] : List ℕ).getD j 16 : ℝ) * ((AK : ℝ) * xmin5) ^ (if isOdd then j + 1 else j) * (eHi : ℝ) ^ 20 * 100000) ≤
      (if isOdd then 2 * (xmin5 : ℝ) else 1) * (pjs.getD j 0 : ℝ) * (10 ^ 10 - (qHi : ℝ) ^ 2) * 10 ^ (5 * j + 90) := by
    have hqq : ((qHi * qHi : ℕ) : ℝ) = (qHi : ℝ) ^ 2 := by push_cast; ring
    have hs : ((10000000000 - qHi * qHi : ℕ) : ℝ) = 10 ^ 10 - (qHi : ℝ) ^ 2 := by rw [Nat.cast_sub (Nat.le_of_lt (Nat.lt_of_succ_le hq_lt)), hqq]; norm_num
    have hr := (by exact_mod_cast hbd_nat : (([1, 2, 4, 8, 16] : List ℕ).getD j 16 : ℝ) * ((AK : ℝ) * xmin5) ^ (if isOdd then j + 1 else j) * (eHi : ℝ) ^ 20 * 100000 ≤
        ((if isOdd then 2 * xmin5 else 1 : ℕ) : ℝ) * (pjs.getD j 0 : ℝ) * ((10000000000 - qHi * qHi : ℕ) : ℝ) * 10 ^ (5 * j + 90))
    rw [hs] at hr; cases isOdd <;> simpa using hr
  refine htail.trans ?_; have hxposR : (0 : ℝ) < xmin5 := by exact_mod_cast hxmin_pos
  have hqsub : (0 : ℝ) < 10 ^ 10 - (qHi : ℝ) ^ 2 := by nlinarith [hqdiff]
  have hten_p : (100000 : ℝ) = (10 : ℝ) ^ 5 := by norm_num
  rcases hodd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [↓reduceIte] at hbdR ⊢; rw [hAK_eq, div_le_iff₀ hqdiff]
    have hdiv := div_le_div_of_nonneg_right hbdR (by positivity : (0 : ℝ) ≤ (2 * (xmin5 : ℝ)) * (10 ^ 10 - (qHi : ℝ) ^ 2) * (10 : ℝ) ^ (5 * j + 90) * 100000)
    have hpow_eq : ((AK : ℝ) * ((xmin5 : ℝ) / 100000)) ^ (j + 1) = ((AK : ℝ) * xmin5) ^ (j + 1) / (10 : ℝ) ^ (5 * j + 5) := by
      rw [mul_pow, div_pow, ← mul_div_assoc, ← mul_pow, hten_p, ← pow_mul, show 5 * (j + 1) = 5 * j + 5 by ring]
    have hL : (([1, 2, 4, 8, 16] : List ℕ).getD j 16 : ℝ) / (2 * ((xmin5 : ℝ) / 100000)) * ((AK : ℝ) * ((xmin5 : ℝ) / 100000)) ^ (j + 1) * ((eHi : ℝ) ^ 20 / 10 ^ 100) =
        (([1, 2, 4, 8, 16] : List ℕ).getD j 16 : ℝ) * ((AK : ℝ) * xmin5) ^ (j + 1) * (eHi : ℝ) ^ 20 * 100000 / ((2 * (xmin5 : ℝ)) * (10 ^ 10 - (qHi : ℝ) ^ 2) * (10 : ℝ) ^ (5 * j + 90) * 100000) * (1 - (qHi : ℝ) ^ 2 / 10 ^ 10) := by
      rw [hpow_eq]; field_simp [hxposR.ne', hqsub.ne']; rw [hten_p, pow_add, pow_add]; ring
    have hR : ((pjs.getD j 0 : ℕ) : ℝ) / 100000 * (1 - (qHi : ℝ) ^ 2 / 10 ^ 10) =
        (2 * (xmin5 : ℝ)) * (pjs.getD j 0 : ℝ) * (10 ^ 10 - (qHi : ℝ) ^ 2) * (10 : ℝ) ^ (5 * j + 90) / ((2 * (xmin5 : ℝ)) * (10 ^ 10 - (qHi : ℝ) ^ 2) * (10 : ℝ) ^ (5 * j + 90) * 100000) * (1 - (qHi : ℝ) ^ 2 / 10 ^ 10) := by
      field_simp [hxposR.ne', hqsub.ne']
    rw [hL, hR]; exact mul_le_mul_of_nonneg_right hdiv hqdiff.le
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbdR ⊢; simp only [one_mul] at hbdR ⊢; rw [hAK_eq, div_le_iff₀ hqdiff]
    have hdiv := div_le_div_of_nonneg_right hbdR (by positivity : (0 : ℝ) ≤ (10 ^ 10 - (qHi : ℝ) ^ 2) * (10 : ℝ) ^ (5 * j + 90) * 100000)
    have hpow_eq : ((AK : ℝ) * ((xmin5 : ℝ) / 100000)) ^ j = ((AK : ℝ) * xmin5) ^ j / (10 : ℝ) ^ (5 * j) := by
      rw [mul_pow, div_pow, ← mul_div_assoc, ← mul_pow, hten_p, ← pow_mul]
    have hL : (([1, 2, 4, 8, 16] : List ℕ).getD j 16 : ℝ) * ((AK : ℝ) * ((xmin5 : ℝ) / 100000)) ^ j * ((eHi : ℝ) ^ 20 / 10 ^ 100) =
        (([1, 2, 4, 8, 16] : List ℕ).getD j 16 : ℝ) * ((AK : ℝ) * xmin5) ^ j * (eHi : ℝ) ^ 20 * 100000 / ((10 ^ 10 - (qHi : ℝ) ^ 2) * (10 : ℝ) ^ (5 * j + 90) * 100000) * (1 - (qHi : ℝ) ^ 2 / 10 ^ 10) := by
      rw [hpow_eq]; field_simp [hqsub.ne']; rw [pow_add]; ring
    have hR : ((pjs.getD j 0 : ℕ) : ℝ) / 100000 * (1 - (qHi : ℝ) ^ 2 / 10 ^ 10) =
        (pjs.getD j 0 : ℝ) * (10 ^ 10 - (qHi : ℝ) ^ 2) * (10 : ℝ) ^ (5 * j + 90) / ((10 ^ 10 - (qHi : ℝ) ^ 2) * (10 : ℝ) ^ (5 * j + 90) * 100000) * (1 - (qHi : ℝ) ^ 2 / 10 ^ 10) := by
      field_simp [hqsub.ne']
    rw [hL, hR]; exact mul_le_mul_of_nonneg_right hdiv hqdiff.le

private lemma tail3_of_tl {D K cur tgt : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    {p0 p1 p2 : ℕ} (hchk : natTailCheck D isOdd K cur [p0, p1, p2] = true)
    {v : ℝ} (hv : v ∈ Set.Icc ((cur : ℝ) / 100000) ((tgt : ℝ) / 100000)) :
    |∑' m : ℕ, charRTerm D χZ ε 0 (m + K) v| ≤ ((p0 : ℤ) : ℝ) / 100000 ∧ |∑' m : ℕ, charRTerm D χZ ε 1 (m + K) v| ≤ ((p1 : ℤ) : ℝ) / 100000 ∧ |∑' m : ℕ, charRTerm D χZ ε 2 (m + K) v| ≤ ((p2 : ℤ) : ℝ) / 100000 :=
  ⟨by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2] (by norm_num) hchk (j := 0) (by norm_num) hv, by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2] (by norm_num) hchk (j := 1) (by norm_num) hv, by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2] (by norm_num) hchk (j := 2) (by norm_num) hv⟩

private lemma tail4_of_tl {D K cur tgt : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    {p0 p1 p2 p3 : ℕ} (hchk : natTailCheck D isOdd K cur [p0, p1, p2, p3] = true)
    {v : ℝ} (hv : v ∈ Set.Icc ((cur : ℝ) / 100000) ((tgt : ℝ) / 100000)) :
    |∑' m : ℕ, charRTerm D χZ ε 0 (m + K) v| ≤ ((p0 : ℤ) : ℝ) / 100000 ∧ |∑' m : ℕ, charRTerm D χZ ε 1 (m + K) v| ≤ ((p1 : ℤ) : ℝ) / 100000 ∧ |∑' m : ℕ, charRTerm D χZ ε 2 (m + K) v| ≤ ((p2 : ℤ) : ℝ) / 100000 ∧ |∑' m : ℕ, charRTerm D χZ ε 3 (m + K) v| ≤ ((p3 : ℤ) : ℝ) / 100000 :=
  ⟨by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2, p3] (by norm_num) hchk (j := 0) (by norm_num) hv, by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2, p3] (by norm_num) hchk (j := 1) (by norm_num) hv, by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2, p3] (by norm_num) hchk (j := 2) (by norm_num) hv, by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2, p3] (by norm_num) hchk (j := 3) (by norm_num) hv⟩

private lemma tail5_of_tl {D K cur tgt : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    {p0 p1 p2 p3 p4 : ℕ} (hchk : natTailCheck D isOdd K cur [p0, p1, p2, p3, p4] = true)
    {v : ℝ} (hv : v ∈ Set.Icc ((cur : ℝ) / 100000) ((tgt : ℝ) / 100000)) :
    |∑' m : ℕ, charRTerm D χZ ε 0 (m + K) v| ≤ ((p0 : ℤ) : ℝ) / 100000 ∧ |∑' m : ℕ, charRTerm D χZ ε 1 (m + K) v| ≤ ((p1 : ℤ) : ℝ) / 100000 ∧ |∑' m : ℕ, charRTerm D χZ ε 2 (m + K) v| ≤ ((p2 : ℤ) : ℝ) / 100000 ∧ |∑' m : ℕ, charRTerm D χZ ε 3 (m + K) v| ≤ ((p3 : ℤ) : ℝ) / 100000 ∧ |∑' m : ℕ, charRTerm D χZ ε 4 (m + K) v| ≤ ((p4 : ℤ) : ℝ) / 100000 :=
  ⟨by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2, p3, p4] (by norm_num) hchk (j := 0) (by norm_num) hv, by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2, p3, p4] (by norm_num) hchk (j := 1) (by norm_num) hv, by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2, p3, p4] (by norm_num) hchk (j := 2) (by norm_num) hv, by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2, p3, p4] (by norm_num) hchk (j := 3) (by norm_num) hv, by simpa using natTailCheck_sound hD2 hlift hodd [p0, p1, p2, p3, p4] (by norm_num) hchk (j := 4) (by norm_num) hv⟩

private lemma prefixMatch_hvals {χZ : ℤ → ℤ} {vals fvals : List ℤ}
    (hf : ∀ n : ℕ, 1 ≤ n → n ≤ fvals.length → χZ (n : ℤ) = fvals.getD (n - 1) 0) (hlen : vals.length + 1 ≤ fvals.length)
    (hpm : (List.range vals.length).all (fun i => vals.getD i 0 == fvals.getD (i + 1) 0) = true) :
    ∀ i < vals.length, χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0 := fun i hi => by
  have h1 := hf (i + 2) (by linarith) (by linarith)
  have h3 : vals.getD i 0 = fvals.getD (i + 1) 0 := beq_iff_eq.mp ((List.all_eq_true.mp hpm) i (List.mem_range.mpr hi))
  simpa [Nat.add_sub_cancel] using h1.trans h3.symm

private lemma hvals_q {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp_lt : p / 2 < 1024)
    {vals fvals : List ℤ} {wits : List ℕ} (hcq : checkQuadList p 1 fvals wits = true) (hlen : vals.length + 1 ≤ fvals.length)
    (hpm : (List.range vals.length).all (fun i => vals.getD i 0 == fvals.getD (i + 1) 0) = true) :
    ∀ i < vals.length, (quadraticChar (ZMod p) ((i + 2 : ℕ) : ZMod p) : ℤ) = vals.getD i 0 := by
  simpa [Int.cast_natCast] using prefixMatch_hvals (χZ := fun m : ℤ => (quadraticChar (ZMod p) (m : ZMod p) : ℤ))
    (fun n h1 hn => by simpa [Int.cast_natCast] using quadChar_eq_of_checkQuadList hp2 hp_lt fvals wits hcq n h1 hn) hlen hpm

def ptChkL3Pos (D : ℕ) (isOdd : Bool) (vals : List ℤ) (p0 p1 p2 p3 : ℤ) (uN : ℕ) : Bool :=
  let (xloN, xhiN) := xBounds5 D uN uN; let eL := expNeg400k5 xloN; let eR := expNeg400k5 xhiN
  let r0 := padIv (sumPrefixDirect5 isOdd 0 xloN xhiN eL eR vals) p0; let r1 := padIv (sumPrefixDirect5 isOdd 1 xloN xhiN eL eR vals) p1
  let r2 := padIv (sumPrefixDirect5 isOdd 2 xloN xhiN eL eR vals) p2; let r3 := padIv (sumPrefixDirect5 isOdd 3 xloN xhiN eL eR vals) p3
  let P : ℤ := 100000; let d1l := P + r0.1; let d1h := P + r0.2
  if intLeB xloN xhiN && intLeB xhiN 400000 && intLeB (uN : ℤ) 800000 && intLeB 1 (expNegU5 uN).1 && intLeB 10000 d1l then
    let t1 := if intLeB 0 r3.1 then (r3.1 * P) / d1h else (r3.1 * P) / d1l
    let p21_hi := (mulIv5 r2.1 r2.2 r1.1 r1.2).2; let d2l := (d1l * d1l) / P; let d2h := cdivZ (d1h * d1h) P
    let t2 := if intLeB 0 (-3 * p21_hi) then (-3 * p21_hi * P) / d2h else (-3 * p21_hi * P) / d2l
    let num3 := 2 * (intMin (r1.1 ^ 3) (r1.2 ^ 3) / (P * P)); let d3l := (d2l * d1l) / P; let d3h := cdivZ (d2h * d1h) P
    intLeB (8 * (xhiN : ℤ) + 1) (t1 + t2 + (if intLeB 0 num3 then (num3 * P) / d3h else (num3 * P) / d3l))
  else false

def ptChkL4Pos (D : ℕ) (isOdd : Bool) (vals : List ℤ) (p0 p1 p2 p3 p4 : ℤ) : Bool :=
  let (xloN, xhiN) := xBounds5 D 0 0; let eL := expNeg400k5 xloN; let eR := expNeg400k5 xhiN
  let r0 := padIv (sumPrefixDirect5 isOdd 0 xloN xhiN eL eR vals) p0; let r1 := padIv (sumPrefixDirect5 isOdd 1 xloN xhiN eL eR vals) p1
  let r2 := padIv (sumPrefixDirect5 isOdd 2 xloN xhiN eL eR vals) p2; let r3 := padIv (sumPrefixDirect5 isOdd 3 xloN xhiN eL eR vals) p3
  let r4 := padIv (sumPrefixDirect5 isOdd 4 xloN xhiN eL eR vals) p4; let P : ℤ := 100000; let d1l := P + r0.1; let d1h := P + r0.2
  if intLeB xloN xhiN && intLeB xhiN 400000 && intLeB 1 (expNegU5 0).1 && intLeB 10000 d1l then
    let divLo (nl dl dh : ℤ) := if intLeB 0 nl then (nl * P) / dh else (nl * P) / dl
    let t1 := divLo r4.1 d1l d1h; let p31 := mulIv5 r3.1 r3.2 r1.1 r1.2; let d2l := (d1l * d1l) / P; let d2h := cdivZ (d1h * d1h) P
    let t2 := divLo (-4 * p31.2) d2l d2h; let r2sq := mulIv5 r2.1 r2.2 r2.1 r2.2; let t3 := divLo (-3 * r2sq.2) d2l d2h
    let r1sq := mulIv5 r1.1 r1.2 r1.1 r1.2; let p2r1 := mulIv5 r2.1 r2.2 r1sq.1 r1sq.2
    let d3l := (d2l * d1l) / P; let d3h := cdivZ (d2h * d1h) P; let t4 := divLo (12 * p2r1.1) d3l d3h
    let r1_4 := mulIv5 r1sq.1 r1sq.2 r1sq.1 r1sq.2; let d4l := (d3l * d1l) / P; let d4h := cdivZ (d3h * d1h) P
    intLeB (16 * (xhiN : ℤ) + 1) (t1 + t2 + t3 + t4 + divLo (-6 * r1_4.2) d4l d4h)
  else false

private lemma ptL3Pos_of_chk {D uN : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    (vals : List ℤ) (p0 p1 p2 p3 : ℤ) (hchk : ptChkL3Pos D isOdd vals p0 p1 p2 p3 uN = true)
    (hka : (vals.length + 2) ^ 2 - 1 < 2048) (hvals : ∀ i < vals.length, χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0)
    (ht0 : |∑' m, charRTerm D χZ ε 0 (m + vals.length) ((uN : ℝ) / 100000)| ≤ (p0 : ℝ) / 100000)
    (ht1 : |∑' m, charRTerm D χZ ε 1 (m + vals.length) ((uN : ℝ) / 100000)| ≤ (p1 : ℝ) / 100000)
    (ht2 : |∑' m, charRTerm D χZ ε 2 (m + vals.length) ((uN : ℝ) / 100000)| ≤ (p2 : ℝ) / 100000)
    (ht3 : |∑' m, charRTerm D χZ ε 3 (m + vals.length) ((uN : ℝ) / 100000)| ≤ (p3 : ℝ) / 100000) :
    0 < -8 * charXVar D ((uN : ℝ) / 100000) + charLog1RDeriv3 D χZ ε ((uN : ℝ) / 100000) := by
  unfold ptChkL3Pos at hchk; dsimp only at hchk
  set xloN := (xBounds5 D uN uN).1; set xhiN := (xBounds5 D uN uN).2
  set r0 := padIv (sumPrefixDirect5 isOdd 0 xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) p0
  set r1 := padIv (sumPrefixDirect5 isOdd 1 xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) p1
  set r2 := padIv (sumPrefixDirect5 isOdd 2 xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) p2
  set r3 := padIv (sumPrefixDirect5 isOdd 3 xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) p3
  by_cases hcnd : (intLeB xloN xhiN && intLeB xhiN 400000 && intLeB (uN : ℤ) 800000 && intLeB 1 (expNegU5 uN).1 && intLeB 10000 (100000 + r0.1)) = true
  · simp only [hcnd, ↓reduceIte] at hchk
    have hc4 := Bool.and_eq_true_iff.mp hcnd; have hc3 := Bool.and_eq_true_iff.mp hc4.1; have hc2 := Bool.and_eq_true_iff.mp hc3.1; have hc1 := Bool.and_eq_true_iff.mp hc2.1
    obtain ⟨hx1, hx2, hxhi⟩ := box_unpack hD2 (u := (uN : ℝ) / 100000) le_rfl le_rfl hc2.2 hc3.2 hc1.2
    have hu0 : -(1 / 10 : ℝ) < (uN : ℝ) / 100000 := by linarith [show (0 : ℝ) ≤ (uN : ℝ) / 100000 by positivity]
    have h0 := padded_prefix_sound hD2 hlift hodd (j := 0) (by norm_num) hxhi vals p0 hka hvals hu0 hx1 hx2 ht0; have h1 := padded_prefix_sound hD2 hlift hodd (j := 1) (by norm_num) hxhi vals p1 hka hvals hu0 hx1 hx2 ht1
    have h2 := padded_prefix_sound hD2 hlift hodd (j := 2) (by norm_num) hxhi vals p2 hka hvals hu0 hx1 hx2 ht2; have h3 := padded_prefix_sound hD2 hlift hodd (j := 3) (by norm_num) hxhi vals p3 hka hvals hu0 hx1 hx2 ht3
    obtain ⟨_, ⟨hd1l, hd1h, h11, h12⟩, ⟨hd2l, hd2h, h21, h22⟩, ⟨hd3l, hd3h, h31, h32⟩, _⟩ := denom_chain (intLeB_spec hc4.2) h0.1 h0.2
    have hp21 := mulIv5_sound h2.1 h2.2 h1.1 h1.2; have hcube := cube_iv_bounds h1.1 h1.2
    set p21_hi := (mulIv5 r2.1 r2.2 r1.1 r1.2).2; set num3 := 2 * (intMin (r1.1 ^ 3) (r1.2 ^ 3) / (100000 * 100000))
    have ht1' := div_lb_iv hd1l hd1h h3.1 h11 h12
    have ht2' := div_lb_iv hd2l hd2h (by push_cast; linarith [hp21.2] : ((-3 * p21_hi : ℤ) : ℝ) / 100000 ≤ -(3 * charRSeries D χZ ε 2 ((uN : ℝ) / 100000) * charRSeries D χZ ε 1 ((uN : ℝ) / 100000))) h21 h22
    have ht3' := div_lb_iv hd3l hd3h (by dsimp only [num3]; push_cast; linarith [hcube.1] : (num3 : ℝ) / 100000 ≤ 2 * charRSeries D χZ ε 1 ((uN : ℝ) / 100000) ^ 3) h31 h32
    have hsum' := div_le_div_of_nonneg_right (Int.cast_le.mpr (intLeB_spec hchk)) (by norm_num : (0 : ℝ) ≤ 100000); have h8eq : ((8 * (xhiN : ℤ) + 1 : ℤ) : ℝ) / 100000 = 8 * ((xhiN : ℝ) / 100000) + 1 / 100000 := by push_cast; ring
    have hx8 : 8 * charXVar D ((uN : ℝ) / 100000) ≤ 8 * ((xhiN : ℝ) / 100000) := mul_le_mul_of_nonneg_left hx2 (by norm_num); have hrew : charRSeries D χZ ε 3 ((uN : ℝ) / 100000) / (1 + charRSeries D χZ ε 0 ((uN : ℝ) / 100000)) - 3 * charRSeries D χZ ε 2 ((uN : ℝ) / 100000) * charRSeries D χZ ε 1 ((uN : ℝ) / 100000) / (1 + charRSeries D χZ ε 0 ((uN : ℝ) / 100000)) ^ 2 + 2 * charRSeries D χZ ε 1 ((uN : ℝ) / 100000) ^ 3 / (1 + charRSeries D χZ ε 0 ((uN : ℝ) / 100000)) ^ 3 = charRSeries D χZ ε 3 ((uN : ℝ) / 100000) / (1 + charRSeries D χZ ε 0 ((uN : ℝ) / 100000)) + -(3 * charRSeries D χZ ε 2 ((uN : ℝ) / 100000) * charRSeries D χZ ε 1 ((uN : ℝ) / 100000)) / (1 + charRSeries D χZ ε 0 ((uN : ℝ) / 100000)) ^ 2 + 2 * charRSeries D χZ ε 1 ((uN : ℝ) / 100000) ^ 3 / (1 + charRSeries D χZ ε 0 ((uN : ℝ) / 100000)) ^ 3 := by ring
    rw [h8eq, Int.cast_add, Int.cast_add, add_div, add_div] at hsum'; dsimp only [r0, r1, r2, r3, p21_hi, num3] at ht1' ht2' ht3' hsum'; unfold charLog1RDeriv3; dsimp only; linarith [ht1', ht2', ht3', hsum', hx8, hrew]
  · simp only [hcnd, Bool.false_eq_true, ↓reduceIte] at hchk

private lemma ptL4Pos_of_chk {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    (vals : List ℤ) (p0 p1 p2 p3 p4 : ℤ) (hchk : ptChkL4Pos D isOdd vals p0 p1 p2 p3 p4 = true)
    (hka : (vals.length + 2) ^ 2 - 1 < 2048) (hvals : ∀ i < vals.length, χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0)
    (ht0 : |∑' m, charRTerm D χZ ε 0 (m + vals.length) 0| ≤ (p0 : ℝ) / 100000) (ht1 : |∑' m, charRTerm D χZ ε 1 (m + vals.length) 0| ≤ (p1 : ℝ) / 100000)
    (ht2 : |∑' m, charRTerm D χZ ε 2 (m + vals.length) 0| ≤ (p2 : ℝ) / 100000) (ht3 : |∑' m, charRTerm D χZ ε 3 (m + vals.length) 0| ≤ (p3 : ℝ) / 100000)
    (ht4 : |∑' m, charRTerm D χZ ε 4 (m + vals.length) 0| ≤ (p4 : ℝ) / 100000) :
    0 < -16 * charXVar D 0 + charLog1RDeriv4 D χZ ε 0 := by
  unfold ptChkL4Pos at hchk; dsimp only at hchk
  set xloN := (xBounds5 D 0 0).1; set xhiN := (xBounds5 D 0 0).2
  set r0 := padIv (sumPrefixDirect5 isOdd 0 xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) p0; set r1 := padIv (sumPrefixDirect5 isOdd 1 xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) p1
  set r2 := padIv (sumPrefixDirect5 isOdd 2 xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) p2; set r3 := padIv (sumPrefixDirect5 isOdd 3 xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) p3
  set r4 := padIv (sumPrefixDirect5 isOdd 4 xloN xhiN (expNeg400k5 xloN) (expNeg400k5 xhiN) vals) p4
  by_cases hcnd : (intLeB xloN xhiN && intLeB xhiN 400000 && intLeB 1 (expNegU5 0).1 && intLeB 10000 (100000 + r0.1)) = true
  · simp only [hcnd, ↓reduceIte] at hchk
    have hc3 := Bool.and_eq_true_iff.mp hcnd; have hc2 := Bool.and_eq_true_iff.mp hc3.1; have hc1 := Bool.and_eq_true_iff.mp hc2.1
    obtain ⟨hx1, hx2, hxhi⟩ := box_unpack hD2 (u := (0 : ℝ)) (by norm_num) (by norm_num) (by rfl) hc2.2 hc1.2
    have hu0 : -(1 / 10 : ℝ) < (0 : ℝ) := by norm_num
    have h0 := padded_prefix_sound hD2 hlift hodd (j := 0) (by norm_num) hxhi vals p0 hka hvals hu0 hx1 hx2 (by simpa using ht0); have h1 := padded_prefix_sound hD2 hlift hodd (j := 1) (by norm_num) hxhi vals p1 hka hvals hu0 hx1 hx2 (by simpa using ht1)
    have h2 := padded_prefix_sound hD2 hlift hodd (j := 2) (by norm_num) hxhi vals p2 hka hvals hu0 hx1 hx2 (by simpa using ht2); have h3 := padded_prefix_sound hD2 hlift hodd (j := 3) (by norm_num) hxhi vals p3 hka hvals hu0 hx1 hx2 (by simpa using ht3)
    have h4 := padded_prefix_sound hD2 hlift hodd (j := 4) (by norm_num) hxhi vals p4 hka hvals hu0 hx1 hx2 (by simpa using ht4)
    obtain ⟨_, ⟨hd1l, hd1h, h11, h12⟩, ⟨hd2l, hd2h, h21, h22⟩, ⟨hd3l, hd3h, h31, h32⟩, ⟨hd4l, hd4h, h41, h42⟩⟩ := denom_chain (intLeB_spec hc3.2) h0.1 h0.2
    set R0 := charRSeries D χZ ε 0 0; set R1 := charRSeries D χZ ε 1 0; set R2 := charRSeries D χZ ε 2 0; set R3 := charRSeries D χZ ε 3 0; set R4 := charRSeries D χZ ε 4 0
    have hp31 := mulIv5_sound h3.1 h3.2 h1.1 h1.2; have hr2 := mulIv5_sound h2.1 h2.2 h2.1 h2.2; have hr1 := mulIv5_sound h1.1 h1.2 h1.1 h1.2
    set r1sq := mulIv5 r1.1 r1.2 r1.1 r1.2; have hr1_sq : (r1sq.1 : ℝ) / 100000 ≤ R1 ^ 2 ∧ R1 ^ 2 ≤ (r1sq.2 : ℝ) / 100000 := by rw [sq]; exact hr1
    have hp2r := mulIv5_sound h2.1 h2.2 hr1_sq.1 hr1_sq.2; have hr14 := mulIv5_sound hr1_sq.1 hr1_sq.2 hr1_sq.1 hr1_sq.2
    have ht1' := div_lb_iv hd1l hd1h h4.1 h11 h12; have ht2' := div_lb_iv hd2l hd2h (by push_cast; linarith [hp31.2] : ((-4 * (mulIv5 r3.1 r3.2 r1.1 r1.2).2 : ℤ) : ℝ) / 100000 ≤ -(4 * R3 * R1)) h21 h22
    have ht3' := div_lb_iv hd2l hd2h (by push_cast; linarith [hr2.2, show R2 * R2 = R2 ^ 2 by ring] : ((-3 * (mulIv5 r2.1 r2.2 r2.1 r2.2).2 : ℤ) : ℝ) / 100000 ≤ -(3 * R2 ^ 2)) h21 h22
    have ht4' := div_lb_iv hd3l hd3h (by push_cast; linarith [hp2r.1] : ((12 * (mulIv5 r2.1 r2.2 r1sq.1 r1sq.2).1 : ℤ) : ℝ) / 100000 ≤ 12 * R2 * R1 ^ 2) h31 h32
    have ht5' := div_lb_iv hd4l hd4h (by push_cast; linarith [hr14.2, show R1 ^ 2 * R1 ^ 2 = R1 ^ 4 by ring] : ((-6 * (mulIv5 r1sq.1 r1sq.2 r1sq.1 r1sq.2).2 : ℤ) : ℝ) / 100000 ≤ -(6 * R1 ^ 4)) h41 h42
    have hsum' := div_le_div_of_nonneg_right (Int.cast_le.mpr (intLeB_spec hchk)) (by norm_num : (0 : ℝ) ≤ 100000)
    repeat rw [Int.cast_add] at hsum'
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one] at hsum'; simp only [add_div] at hsum'
    have hrew : R4 / (1 + R0) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R0) ^ 2 + 12 * R2 * R1 ^ 2 / (1 + R0) ^ 3 - 6 * R1 ^ 4 / (1 + R0) ^ 4 = R4 / (1 + R0) + -(4 * R3 * R1) / (1 + R0) ^ 2 + -(3 * R2 ^ 2) / (1 + R0) ^ 2 + 12 * R2 * R1 ^ 2 / (1 + R0) ^ 3 + -(6 * R1 ^ 4) / (1 + R0) ^ 4 := by ring
    unfold charLog1RDeriv4; dsimp only [r0, r1, r2, r3, r4] at hsum' ⊢; linarith [ht1', ht2', ht3', ht4', ht5', hsum', hx2, hrew]
  · simp only [hcnd, Bool.false_eq_true, ↓reduceIte] at hchk

-- ============================================================================
-- SECTION 3: KERNEL `rfl` CERTIFICATES (25 COVERING + 21 TAIL + 7 POINT WITNESSES)
-- ============================================================================

private def d7N_z0_vals : List ℤ := [1, -1, 1, -1, -1]
private def d7N_z0_0_boxes : List (ℕ × ℕ) := [(0,406), (406,812), (812,1218), (1218,1625), (1625,2031), (2031,2437), (2437,2843), (2843,3250), (3250,3656), (3656,4062), (4062,4468), (4468,4875)]
private def d7N_z0_1_boxes : List (ℕ × ℕ) := [(4875,5281), (5281,5687), (5687,6093), (6093,6500), (6500,6906), (6906,7312), (7312,8125), (8125,8937), (8937,9750), (9750,10562), (10562,11375), (11375,12187)]
private def d7N_z0_2_boxes : List (ℕ × ℕ) := [(12187,13000), (13000,13812), (13812,14625), (14625,15437), (15437,16250), (16250,17062), (17062,17875), (17875,19500), (19500,21125), (21125,22750), (22750,24375), (24375,26000)]
private def d7N_m1_vals : List ℤ := [1, -1, 1]
private def d7N_m1_boxes : List (ℕ × ℕ) := [(26000,32090), (32090,38181), (38181,50362), (50362,74741)]
private def d17P_z0_vals : List ℤ := [1, -1, 1, -1, -1, -1, 1, 1]
private def d17P_z0_0_boxes : List (ℕ × ℕ) := [(0,750), (750,1500), (1500,2250), (2250,3000), (3000,3750), (3750,4500), (4500,5250), (5250,6000)]
private def d17P_z0_1_boxes : List (ℕ × ℕ) := [(6000,6750), (6750,7500), (7500,8250), (8250,9000), (9000,9750), (9750,10500), (10500,11250), (11250,12000)]
private def d17P_m1_vals : List ℤ := [1, -1, 1, -1, -1, -1, 1]
private def d17P_m1_0_boxes : List (ℕ × ℕ) := [(12000,14375), (14375,16750), (16750,19125), (19125,21500), (21500,23875), (23875,26250), (26250,28625), (28625,31000)]
private def d17P_m1_1_boxes : List (ℕ × ℕ) := [(31000,33375), (33375,35750), (35750,38125), (38125,40500), (40500,42875), (42875,45250), (45250,47625), (47625,50000)]
private def d17P_m2_vals : List ℤ := [1, -1, 1, -1, -1]
private def d17P_m2_boxes : List (ℕ × ℕ) := [(50000,54318), (54318,58636), (58636,62954), (62954,67272), (67272,71590), (71590,75908), (75908,84545), (84545,93181), (93181,101817), (101817,110453), (110453,114771), (114771,116930), (116930,119109)]
private def d28P_z0_vals : List ℤ := [0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0]
private def d28P_z0_0_boxes : List (ℕ × ℕ) := [(0,1000), (1000,2000), (2000,3000), (3000,4000), (4000,5000), (5000,6000), (6000,7000), (7000,8000), (8000,9000), (9000,10000), (10000,11000)]
private def d28P_z0_1_boxes : List (ℕ × ℕ) := [(11000,12000), (12000,13000), (13000,14000), (14000,15000), (15000,16000), (16000,17000), (17000,18000), (18000,19000), (19000,20000), (20000,21000), (21000,22000)]
private def d28P_z0_2_boxes : List (ℕ × ℕ) := [(22000,23000), (23000,24000), (24000,25000), (25000,26000), (26000,27000), (27000,28000), (28000,29000), (29000,30000), (30000,32000)]
private def d28P_m1_vals : List ℤ := [0, 1, 0, -1, 0, 0, 0, 1]
private def d28P_m1_boxes : List (ℕ × ℕ) := [(32000,35312), (35312,38625), (38625,45250), (45250,51875), (51875,58500), (58500,71750), (71750,85000)]
private def d28P_m2_vals : List ℤ := [0, 1, 0, -1]
private def d28P_m2_boxes : List (ℕ × ℕ) := [(85000,114520), (114520,144047)]
private def d89P_z0_vals : List ℤ := [1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1]
private def d89P_z0_boxes : List (ℕ × ℕ) := [(0,1000), (1000,2000), (2000,3000), (3000,4000), (4000,5000), (5000,5500), (5500,6000), (6000,6500), (6500,7000), (7000,7500), (7500,8000)]
private def d89P_m1_vals : List ℤ := [1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1]
private def d89P_m1_0_boxes : List (ℕ × ℕ) := [(8000,9156), (9156,10312), (10312,11468), (11468,12625), (12625,13781), (13781,14937), (14937,17250), (17250,19562), (19562,21875), (21875,24187)]
private def d89P_m1_1_boxes : List (ℕ × ℕ) := [(24187,26500), (26500,28812), (28812,31125), (31125,33437), (33437,35750), (35750,38062), (38062,40375), (40375,42687), (42687,45000)]
private def d89P_m2_vals : List ℤ := [1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1]
private def d89P_m2_boxes : List (ℕ × ℕ) := [(45000,49062), (49062,53125), (53125,57187), (57187,61250), (61250,65312), (65312,69375), (69375,77500), (77500,85625), (85625,93750), (93750,101875), (101875,105937), (105937,110000)]
private def d89P_m3_vals : List ℤ := [1, -1, 1, 1, -1, -1]
private def d89P_m3_boxes : List (ℕ × ℕ) := [(110000,123750), (123750,137500), (137500,151250), (151250,165000)]
private def d89P_m4_vals : List ℤ := [1, -1, 1]
private def d89P_m4_boxes : List (ℕ × ℕ) := [(165000,183430), (183430,201888)]
private def r29_z0_vals : List ℤ := [-1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1]
private def r29_z0_boxes : List (ℕ × ℕ) := [(0,1875), (1875,2812), (2812,3750), (3750,4687), (4687,5625), (5625,6093), (6093,6562), (6562,7031), (7031,7500)]
private def r29_r1_vals : List ℤ := [-1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1]
private def r29_r1_0_boxes : List (ℕ × ℕ) := [(7500,7631), (7631,7763), (7763,7895), (7895,8027), (8027,8290), (8290,8554), (8554,8817), (8817,9081), (9081,9345), (9345,9609), (9609,9872), (9872,10136)]
private def r29_r1_1_boxes : List (ℕ × ℕ) := [(10136,10663), (10663,11190), (11190,11718), (11718,12245), (12245,12772), (12772,13299), (13299,13827), (13827,14882), (14882,15937), (15937,16991), (16991,18046), (18046,19101)]
private def r29_r1_2_boxes : List (ℕ × ℕ) := [(19101,20156), (20156,22265), (22265,24375), (24375,26484), (26484,28593), (28593,32812), (32812,37031), (37031,41250), (41250,49687), (49687,58125), (58125,66562), (66562,75000)]
private def r29_r2_vals : List ℤ := [-1, -1, 1, 1, 1]
private def r29_r2_boxes : List (ℕ × ℕ) := [(75000,92698), (92698,110397), (110397,145814)]

private theorem d7N_z0_0_rfl : coversAndOk (boxChkL4 7 true 5 1 d7N_z0_vals 2 2 4 105 4520) 0 4875 d7N_z0_0_boxes = true := rfl
private theorem d7N_z0_1_rfl : coversAndOk (boxChkL4 7 true 5 1 d7N_z0_vals 2 2 4 105 4520) 4875 12187 d7N_z0_1_boxes = true := rfl
private theorem d7N_z0_2_rfl : coversAndOk (boxChkL4 7 true 5 1 d7N_z0_vals 2 2 4 105 4520) 12187 26000 d7N_z0_2_boxes = true := rfl
private theorem d7N_m1_rfl : coversAndOk (boxChkL3 7 true 5 1 d7N_m1_vals 2 2 26 890) 26000 74741 d7N_m1_boxes = true := rfl
private theorem d17P_z0_0_rfl : coversAndOk (boxChkL4 17 false 1 1 d17P_z0_vals 2 2 4 91 3320) 0 6000 d17P_z0_0_boxes = true := rfl
private theorem d17P_z0_1_rfl : coversAndOk (boxChkL4 17 false 1 1 d17P_z0_vals 2 2 4 91 3320) 6000 12000 d17P_z0_1_boxes = true := rfl
private theorem d17P_m1_0_rfl : coversAndOk (boxChkL3 17 false 1 1 d17P_m1_vals 2 2 3 56) 12000 31000 d17P_m1_0_boxes = true := rfl
private theorem d17P_m1_1_rfl : coversAndOk (boxChkL3 17 false 1 1 d17P_m1_vals 2 2 3 56) 31000 50000 d17P_m1_1_boxes = true := rfl
private theorem d17P_m2_rfl : coversAndOk (boxChkL3 17 false 1 1 d17P_m2_vals 2 2 2 2) 50000 119109 d17P_m2_boxes = true := rfl
private theorem d28P_z0_0_rfl : coversAndOk (boxChkL4 28 false 2 1 d28P_z0_vals 2 2 3 67 2520) 0 11000 d28P_z0_0_boxes = true := rfl
private theorem d28P_z0_1_rfl : coversAndOk (boxChkL4 28 false 2 1 d28P_z0_vals 2 2 3 67 2520) 11000 22000 d28P_z0_1_boxes = true := rfl
private theorem d28P_z0_2_rfl : coversAndOk (boxChkL4 28 false 2 1 d28P_z0_vals 2 2 3 67 2520) 22000 32000 d28P_z0_2_boxes = true := rfl
private theorem d28P_m1_rfl : coversAndOk (boxChkL3 28 false 2 1 d28P_m1_vals 2 2 2 9) 32000 85000 d28P_m1_boxes = true := rfl
private theorem d28P_m2_rfl : coversAndOk (boxChkL3 28 false 2 1 d28P_m2_vals 2 2 2 6) 85000 144047 d28P_m2_boxes = true := rfl
private theorem d89P_z0_rfl : coversAndOk (boxChkL4 89 false 2 1 d89P_z0_vals 2 2 5 124 4650) 0 8000 d89P_z0_boxes = true := rfl
private theorem d89P_m1_0_rfl : coversAndOk (boxChkL3 89 false 2 1 d89P_m1_vals 2 2 6 165) 8000 24187 d89P_m1_0_boxes = true := rfl
private theorem d89P_m1_1_rfl : coversAndOk (boxChkL3 89 false 2 1 d89P_m1_vals 2 2 6 165) 24187 45000 d89P_m1_1_boxes = true := rfl
private theorem d89P_m2_rfl : coversAndOk (boxChkL3 89 false 2 1 d89P_m2_vals 2 2 3 45) 45000 110000 d89P_m2_boxes = true := rfl
private theorem d89P_m3_rfl : coversAndOk (boxChkL3 89 false 2 1 d89P_m3_vals 2 2 2 18) 110000 165000 d89P_m3_boxes = true := rfl
private theorem d89P_m4_rfl : coversAndOk (boxChkL3 89 false 2 1 d89P_m4_vals 2 2 2 3) 165000 201888 d89P_m4_boxes = true := rfl
private theorem r29_z0_rfl : coversAndOk (boxChkL4 29 false 0 1 r29_z0_vals 2 2 5 118 4250) 0 7500 r29_z0_boxes = true := rfl
private theorem r29_r1_0_rfl : coversAndOk (boxChkRad 29 false r29_r1_vals 2 2 2) 7500 10136 r29_r1_0_boxes = true := rfl
private theorem r29_r1_1_rfl : coversAndOk (boxChkRad 29 false r29_r1_vals 2 2 2) 10136 19101 r29_r1_1_boxes = true := rfl
private theorem r29_r1_2_rfl : coversAndOk (boxChkRad 29 false r29_r1_vals 2 2 2) 19101 75000 r29_r1_2_boxes = true := rfl
private theorem r29_r2_rfl : coversAndOk (boxChkRad 29 false r29_r2_vals 2 2 2) 75000 145814 r29_r2_boxes = true := rfl

private theorem tgt_ge2_chk : (((((intLeB 200000 (xBounds5 7 74741 74741).1 && intLeB 200000 (xBounds5 17 119109 119109).1) &&
    intLeB 200000 (xBounds5 28 144047 144047).1) && intLeB 200000 (xBounds5 89 201888 201888).1) &&
    intLeB 200000 (xBounds5 29 145814 145814).1) = true) := rfl

private lemma xvar_ge2_of_tgt {D : ℕ} (tgt : ℕ) (hD2 : 2 ≤ D) (hle : (200000 : ℤ) ≤ (xBounds5 D tgt tgt).1)
    (h1 : intLeB (tgt : ℤ) 800000 = true) (h2 : intLeB 1 (expNegU5 tgt).1 = true)
    (h3 : intLeB ((xBounds5 D tgt tgt).2 : ℤ) 400000 = true) {u : ℝ} (hu : (tgt : ℝ) / 100000 ≤ u) : 2 ≤ charXVar D u := by
  have hx := (box_unpack hD2 (u := (tgt : ℝ) / 100000) le_rfl le_rfl h1 h2 h3).1
  have h200 : (200000 : ℝ) ≤ ((xBounds5 D tgt tgt).1 : ℝ) := by exact_mod_cast hle
  have h2t : (2 : ℝ) ≤ charXVar D ((tgt : ℝ) / 100000) := by linarith
  exact h2t.trans (by unfold charXVar; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))

-- SECTION 4: ALL-`n` DEG-2 TURAN & `G3-GUARD-02` / `03` MAIN THEOREMS
private lemma exp_neg_pow_integrable_and_tendsto (m : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-u)) (Set.Ioi 0) ∧ Tendsto (fun u : ℝ => u ^ m * Real.exp (-u)) atTop (𝓝 0) := by
  have hpow : ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u → u ^ k * Real.exp (-u) ≤ (k.factorial : ℝ) := fun k u hu => by
    have hterm : u ^ k / (k.factorial : ℝ) ≤ Real.exp u :=
      (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (Real.sum_le_exp_of_nonneg hu (k + 1))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hkpos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc u ^ k = (k.factorial : ℝ) * (u ^ k / (k.factorial : ℝ)) := by field_simp [hkpos.ne']
      _ ≤ (k.factorial : ℝ) * Real.exp u := mul_le_mul_of_nonneg_left hterm hkpos.le
  have htend : Tendsto (fun u : ℝ => u ^ m * Real.exp (-u)) atTop (𝓝 0) := by
    refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; positivity) ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun u : ℝ => ((m + 1).factorial : ℝ) / u) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; have h1 := hpow (m + 1) u hu.le; rw [pow_succ'] at h1; rw [le_div_iff₀ hu]; linarith
  have hioc : IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-u)) (Set.Ioc 0 1) := Continuous.integrableOn_Ioc (by fun_prop)
  have hioi1 : IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-u)) (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul ((m + 2).factorial : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : (1 : ℝ) < u := hu; have hu0 : 0 < u := by linarith
    have h1 := hpow (m + 2) u hu0.le; rw [Real.norm_of_nonneg (by positivity)]
    have hrp : u ^ (-2 : ℝ) = (u ^ (2 : ℕ))⁻¹ := by rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast]
    rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hu0)]
    calc u ^ m * Real.exp (-u) * u ^ (2 : ℕ) = (u ^ m * u ^ (2 : ℕ)) * Real.exp (-u) := by ring
      _ = u ^ (m + 2) * Real.exp (-u) := by rw [pow_add]
      _ ≤ ((m + 2).factorial : ℝ) := h1
  exact ⟨(hioc.union hioi1).mono_set (fun u hu => by rcases le_or_gt u 1 with h | h <;> [exact Or.inl ⟨hu, h⟩; exact Or.inr h]), htend⟩

private lemma d29_integrable_and_decay : let _ := fact_prime29
    ∀ (hlift : IsRealCharLift 29 (oddPrimeQuadCharC 29) (fun m => quadraticChar (ZMod 29) (m : ZMod 29)))
    (hprim : (oddPrimeQuadCharC 29).IsPrimitive) (hinv : (oddPrimeQuadCharC 29)⁻¹ = oddPrimeQuadCharC 29)
    (hroot : (oddPrimeQuadCharC 29).rootNumber = 1) (heven : (oddPrimeQuadCharC 29).Even)
    (h1R : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries 29 (fun m => quadraticChar (ZMod 29) (m : ZMod 29)) .even0 0 t),
    let χZ := fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ); let Φ := charPolyaKernel 29 χZ .even0; let Φ' := charPhiDeriv 29 χZ .even0
    (∀ k : ℕ, IntegrableOn (fun u => u ^ (2 * k) * Φ u) (Set.Ioi 0)) ∧
    (∀ k : ℕ, IntegrableOn (fun u => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0)) ∧ (∀ k : ℕ, Tendsto (fun u => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0)) := by
  intro _ hlift hprim hinv hroot heven h1R χZ Φ Φ'; dsimp only [Φ, Φ', χZ]; let := fact_prime29; have hχ1 : (quadraticChar (ZMod 29) ((1 : ℤ) : ZMod 29) : ℤ) = 1 := by simp
  have hc := (hasDerivAt_log_charPolyaKernel_chain (by norm_num) hprim hinv hroot hlift (Or.inl ⟨rfl, heven⟩) hχ1 h1R).1
  have hx_lb : ∀ u : ℝ, 0 ≤ u → 1 / 10 ≤ charXVar 29 u ∧ (1 / 10 : ℝ) * Real.exp (2 * u) ≤ charXVar 29 u := fun u hu => by
    unfold charXVar; have h2 : (1 / 10 : ℝ) ≤ Real.pi / 29 := by linarith [Real.pi_gt_d4]
    have h1 : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith); exact ⟨le_trans h2 (by nlinarith), mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le⟩
  have htail_u : ∀ j : ℕ, j ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → |charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 j u| ≤ C := fun j hj => by
    have htb : ∀ u : ℝ, 0 ≤ u → |∑' m : ℕ, charRTerm 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 j (m + 10) u| ≤ ([1, 2] : List ℕ).getD j 2 * (charAShift 10 * (1 / 10 : ℝ)) ^ j * 1 / (1 - Real.exp (-(25 / 40 : ℝ))) := fun u hu =>
      char_tail_abs_le (by norm_num) hlift .even0 j 10 j (B := ([1, 2] : List ℕ).getD j 2) (by norm_num) (Nat.cast_nonneg _) (by linarith) (by norm_num) (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
        (fun z hz => by rcases j with _ | _ | _ <;> [exact polyaEPoly_abs_le_1_2_4_8_16 0 (by norm_num) hz; exact polyaEPoly_abs_le_1_2_4_8_16 1 (by norm_num) hz; (exfalso; linarith)])
        (by unfold charAShift; norm_num) (Real.exp_le_one_iff.mpr (by unfold charAShift; norm_num)) (by norm_num) (by linarith) (hx_lb u hu).1
    have hC_nn : 0 ≤ ∑ _k ∈ Finset.range 10, (2 : ℝ) + ([1, 2] : List ℕ).getD j 2 * (charAShift 10 * (1 / 10 : ℝ)) ^ j * 1 / (1 - Real.exp (-(25 / 40 : ℝ))) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => by norm_num) (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (by linarith [(charAShift_props 10).1]) (by norm_num)) _)) zero_le_one) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))).le)
    refine ⟨_, hC_nn, fun u hu => ?_⟩
    rw [charRSeries_split_prefix (by norm_num) hlift .even0 j 10 (by linarith)]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)) (htb u hu))
    have hax : |charRTerm 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 j k u| ≤ |polyaEPoly j (charAShift k * charXVar 29 u)| * Real.exp (-(charAShift k * charXVar 29 u)) := by
      unfold charRTerm charWeight; simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
      rw [mul_assoc]; rw [Int.cast_natCast]; refine mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) ?_
      have hq := hlift.2 ((k + 2 : ℕ) : ℤ); dsimp only at hq; rw [Int.cast_natCast] at hq; rcases hq with h | h | h <;> rw [h] <;> norm_num
    have hx_pos : 0 < charXVar 29 u := by unfold charXVar; positivity
    refine hax.trans ?_; rcases j with _ | _ | _
    · have hre := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith [(charAShift_props k).1] : 0 ≤ charAShift k) hx_pos.le))
      simp only [polyaEPoly, abs_one, one_mul]; exact hre.trans (by norm_num)
    · have ha_nn : 0 ≤ charAShift k := by linarith [(charAShift_props k).1]
      simp only [polyaEPoly]; rw [abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha_nn hx_pos.le))]
      have := Real.add_one_le_exp (charAShift k * charXVar 29 u)
      have hye : (charAShift k * charXVar 29 u) * Real.exp (-(charAShift k * charXVar 29 u)) ≤ 1 := by rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
      linarith
    · exfalso; linarith
  obtain ⟨C0, hC0_nn, hR0b⟩ := htail_u 0 (by norm_num); obtain ⟨C1, hC1_nn, hR1b⟩ := htail_u 1 (by norm_num)
  have hexp_half : ∀ u : ℝ, charXVar 29 u * Real.exp (-(charXVar 29 u / 2)) ≤ 2 := fun u => by have := Real.add_one_le_exp (charXVar 29 u / 2); rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  have hexp_dom : ∀ u : ℝ, 0 ≤ u → Real.exp (u / 2 - charXVar 29 u / 2) ≤ Real.exp 6 * Real.exp (-u) := fun u hu => by
    have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * u) 3; have hex2 : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hs; linarith
    have hx2 : (1 / 10 : ℝ) * u ^ 2 ≤ charXVar 29 u / 2 := by nlinarith [(hx_lb u hu).2]
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [show 0 ≤ (u - 15 / 2) ^ 2 / 10 by positivity])
  let K0 : ℝ := 4 * ((9 / 2 : ℝ) * (1 + C0) + C1) * Real.exp 6
  have hK0_nn : 0 ≤ K0 := by positivity
  have hKb : ∀ u : ℝ, 0 ≤ u → |charPolyaKernel 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u| ≤ K0 * Real.exp (-u) ∧ |charPhiDeriv 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u| ≤ K0 * Real.exp (-u) := fun u hu => by
    have hx_pos : 0 < charXVar 29 u := by unfold charXVar; positivity
    have hKeq := charPolyaKernel_eq_T0_mul_one_add_R (by norm_num : 2 ≤ 29) hlift hχ1 .even0 u; have hΦpos := (hc u (by linarith)).1; have hL1 := (hc u (by linarith)).2.2.1; have h1p := h1R u (by linarith)
    have hL1eq : charPhiDeriv 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u / charPolyaKernel 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u = charAlpha .even0 - 2 * charXVar 29 u + charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 1 u / (1 + charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 0 u) := by rw [← ((hc u (by linarith)).2.1.log hΦpos.ne').deriv]; exact hL1.deriv
    have hΦ'eq : charPhiDeriv 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u = charT0 29 .even0 u * ((1 / 2 - 2 * charXVar 29 u) * (1 + charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 0 u) + charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 1 u) := by
      have : charPhiDeriv 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u = charPolyaKernel 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u * (charPhiDeriv 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u / charPolyaKernel 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u) := by field_simp [hΦpos.ne']
      rw [this, hL1eq, hKeq]; unfold charAlpha; field_simp [h1p.ne']
    have hT0eq : charT0 29 .even0 u = 4 * Real.exp (u / 2 - charXVar 29 u / 2) * Real.exp (-(charXVar 29 u / 2)) := by unfold charT0 charAlpha; rw [mul_assoc, mul_assoc]; congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hT0_le : charT0 29 .even0 u ≤ 4 * Real.exp 6 * Real.exp (-u) := by
      have hex : Real.exp (-(charXVar 29 u / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [hT0eq]; calc 4 * Real.exp (u / 2 - charXVar 29 u / 2) * Real.exp (-(charXVar 29 u / 2)) ≤ 4 * (Real.exp 6 * Real.exp (-u)) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hexp_dom u hu) (by norm_num)) hex (Real.exp_pos _).le (by positivity)
        _ = 4 * Real.exp 6 * Real.exp (-u) := by ring
    have hxT0_le : charXVar 29 u * charT0 29 .even0 u ≤ 8 * Real.exp 6 * Real.exp (-u) := by
      rw [hT0eq]; calc _ = 4 * Real.exp (u / 2 - charXVar 29 u / 2) * (charXVar 29 u * Real.exp (-(charXVar 29 u / 2))) := by ring
        _ ≤ 4 * (Real.exp 6 * Real.exp (-u)) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left (hexp_dom u hu) (by norm_num)) (hexp_half u) (mul_nonneg hx_pos.le (Real.exp_pos _).le) (by positivity)
        _ = 8 * Real.exp 6 * Real.exp (-u) := by ring
    have h1r0 : |1 + charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 0 u| ≤ 1 + C0 := (abs_add_le _ _).trans (by rw [abs_one]; linarith [hR0b u hu])
    have h0b : |charPolyaKernel 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u| ≤ 4 * (1 + C0) * Real.exp 6 * Real.exp (-u) := by rw [hKeq, abs_mul, abs_of_pos (by unfold charT0; positivity)]; exact (mul_le_mul hT0_le h1r0 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have hmid : |(1 / 2 - 2 * charXVar 29 u) * (1 + charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 0 u) + charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 1 u| ≤ (1 / 2 + 2 * charXVar 29 u) * (1 + C0) + C1 := by
      have habs : |1 / 2 - 2 * charXVar 29 u| ≤ 1 / 2 + 2 * charXVar 29 u := by rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_pos (by norm_num), abs_of_pos (mul_pos (by norm_num) hx_pos)])
      exact (abs_add_le _ _).trans (add_le_add ((abs_mul _ _).le.trans (mul_le_mul habs h1r0 (abs_nonneg _) (by positivity))) (hR1b u hu))
    have h1b : |charPhiDeriv 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u| ≤ K0 * Real.exp (-u) := by
      rw [hΦ'eq, abs_mul, abs_of_pos (by unfold charT0; positivity)]; refine (mul_le_mul_of_nonneg_left hmid (by unfold charT0; positivity : 0 ≤ charT0 29 .even0 u)).trans ?_
      calc charT0 29 .even0 u * ((1 / 2 + 2 * charXVar 29 u) * (1 + C0) + C1) = (1 / 2 * (1 + C0) + C1) * charT0 29 .even0 u + 2 * (1 + C0) * (charXVar 29 u * charT0 29 .even0 u) := by ring
        _ ≤ (1 / 2 * (1 + C0) + C1) * (4 * Real.exp 6 * Real.exp (-u)) + 2 * (1 + C0) * (8 * Real.exp 6 * Real.exp (-u)) := add_le_add (mul_le_mul_of_nonneg_left hT0_le (by positivity)) (mul_le_mul_of_nonneg_left hxT0_le (by positivity))
        _ = K0 * Real.exp (-u) := by dsimp only [K0]; ring
    exact ⟨h0b.trans (mul_le_mul_of_nonneg_right (by dsimp only [K0]; nlinarith [Real.exp_pos 6]) (Real.exp_pos _).le), h1b⟩
  have hΦ_meas : ContinuousOn (charPolyaKernel 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0) (Set.Ici 0) := fun u hu => (hc u (by linarith [show 0 ≤ u from hu])).2.1.continuousAt.continuousWithinAt
  have hΦ'_cont : ContinuousOn (charPhiDeriv 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0) (Set.Ioi 0) := fun u hu => by
    have hd0 := charRSeries_hasDerivAt (by norm_num) hlift .even0 (u := u) (by linarith [show 0 < u from hu]); have hdx : ContinuousAt (charXVar 29) u := by unfold charXVar; fun_prop
    have hmul : ContinuousAt (fun t => charPolyaKernel 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 t * (charAlpha .even0 - 2 * charXVar 29 t + charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 1 t / (1 + charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 0 t))) u :=
      (hc u (by linarith [show 0 < u from hu])).2.1.continuousAt.mul ((continuousAt_const.sub (hdx.const_mul 2)).add (hd0.2.1.continuousAt.div (hd0.1.continuousAt.const_add 1) (h1R u (by linarith [show 0 < u from hu])).ne'))
    exact (hmul.congr (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith [show 0 < u from hu] : -(1 / 10 : ℝ) < u)) fun t ht => by dsimp only; rw [← (hc t ht).2.2.1.deriv, ((hc t ht).2.1.log (hc t ht).1.ne').deriv]; exact mul_div_cancel₀ _ (hc t ht).1.ne')).continuousWithinAt
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · refine ((exp_neg_pow_integrable_and_tendsto (2 * k)).1.const_mul K0).mono' ((ContinuousOn.mul (by fun_prop) (hΦ_meas.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_; filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hu) _)]; exact (mul_le_mul_of_nonneg_left (hKb u (le_of_lt hu)).1 (pow_nonneg (le_of_lt hu) _)).trans (le_of_eq (by ring))
  · refine ((exp_neg_pow_integrable_and_tendsto (2 * k + 1)).1.const_mul K0).mono' ((ContinuousOn.mul (by fun_prop) hΦ'_cont).aestronglyMeasurable measurableSet_Ioi) ?_; filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hu) _)]; exact (mul_le_mul_of_nonneg_left (hKb u (le_of_lt hu)).2 (pow_nonneg (le_of_lt hu) _)).trans (le_of_eq (by ring))
  · refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; exact mul_nonneg (pow_nonneg hu _) (hc u (by linarith)).1.le) ?_ (by simpa using (exp_neg_pow_integrable_and_tendsto (2 * k + 1)).2.const_mul K0 : Tendsto (fun u => K0 * (u ^ (2 * k + 1) * Real.exp (-u))) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; exact (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hu _)).trans ((mul_le_mul_of_nonneg_left (hKb u hu).1 (pow_nonneg hu _)).trans (le_of_eq (by ring)))

private lemma l4_cov_tl {D b0 b1 cur tgt : ℕ} (hD2 : 2 ≤ D) (hb1 : 0 < b1) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    (vals : List ℤ) {p0 p1 p2 p3 p4 : ℕ} (boxes : List (ℕ × ℕ)) {c t : ℕ}
    (hcov : coversAndOk (boxChkL4 D isOdd b0 b1 vals p0 p1 p2 p3 p4) c t boxes = true) (htl : natTailCheck D isOdd vals.length cur [p0, p1, p2, p3, p4] = true)
    (hka : (vals.length + 2) ^ 2 - 1 < 2048) (hvals : ∀ i < vals.length, χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0)
    (hc_cur : cur ≤ c) (ht_tgt : t ≤ tgt) {β₀ : ℝ} (hb : ((b0 : ℕ) : ℝ) / b1 ≤ β₀) {u : ℝ} (hu : u ∈ Set.Icc ((c : ℝ) / 100000) ((t : ℝ) / 100000)) :
    0 < 1 + charRSeries D χZ ε 0 u ∧ -16 * charXVar D u + charLog1RDeriv4 D χZ ε u ≤ 16 * β₀ :=
  charL4Damped_of_covers hD2 hb1 hlift hodd vals p0 p1 p2 p3 p4 boxes hcov hka hvals
    (fun _ hw => tail5_of_tl hD2 hlift hodd htl ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hc_cur) (by positivity)) hw.1, hw.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast ht_tgt) (by positivity))⟩) hb hu

private lemma l3_cov_tl {D b0 b1 cur tgt : ℕ} (hD2 : 2 ≤ D) (hb1 : 0 < b1) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) {ε : CharParity} {isOdd : Bool} (hodd : (ε = .odd1 ∧ isOdd = true) ∨ (ε = .even0 ∧ isOdd = false))
    (vals : List ℤ) {p0 p1 p2 p3 : ℕ} (boxes : List (ℕ × ℕ)) {c t : ℕ}
    (hcov : coversAndOk (boxChkL3 D isOdd b0 b1 vals p0 p1 p2 p3) c t boxes = true) (htl : natTailCheck D isOdd vals.length cur [p0, p1, p2, p3] = true)
    (hka : (vals.length + 2) ^ 2 - 1 < 2048) (hvals : ∀ i < vals.length, χZ ((i + 2 : ℕ) : ℤ) = vals.getD i 0)
    (hc_cur : cur ≤ c) (ht_tgt : t ≤ tgt) {β₀ : ℝ} (hb0 : 0 ≤ β₀) (hb : ((b0 : ℕ) : ℝ) / b1 ≤ β₀) {u : ℝ} (hu : u ∈ Set.Icc ((c : ℝ) / 100000) ((t : ℝ) / 100000)) :
    0 < 1 + charRSeries D χZ ε 0 u ∧ -8 * charXVar D u + charLog1RDeriv3 D χZ ε u ≤ 16 * β₀ * u :=
  charL3Damped_of_covers hD2 hb1 hlift hodd vals p0 p1 p2 p3 boxes hcov hka hvals
    (fun _ hw => tail4_of_tl hD2 hlift hodd htl ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hc_cur) (by positivity)) hw.1, hw.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast ht_tgt) (by positivity))⟩) hb0 hb hu

private lemma d29_boxes_and_h1R :
    let _ := fact_prime29; let χZ := fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)
    (∀ u ∈ Set.Icc (0 : ℝ) (7500 / 100000), 0 < 1 + charRSeries 29 χZ .even0 0 u ∧ -16 * charXVar 29 u + charLog1RDeriv4 29 χZ .even0 u ≤ 0) ∧
    (∀ u ∈ Set.Icc ((7500 : ℝ) / 100000) (145814 / 100000), 0 < 1 + charRSeries 29 χZ .even0 0 u ∧
      u * (-4 * charXVar 29 u + (charRSeries 29 χZ .even0 2 u * (1 + charRSeries 29 χZ .even0 0 u) - charRSeries 29 χZ .even0 1 u ^ 2) / (1 + charRSeries 29 χZ .even0 0 u) ^ 2) ≤
        charAlpha .even0 - 2 * charXVar 29 u + charRSeries 29 χZ .even0 1 u / (1 + charRSeries 29 χZ .even0 0 u)) ∧
    (∀ u : ℝ, 145814 / 100000 ≤ u → 2 ≤ charXVar 29 u) ∧ (∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries 29 χZ .even0 0 t) := by
  intro _; let := fact_prime29; set χZ := fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)
  have hc29 := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.2.2.2.1; have hlift := hc29.2.2.2.1
  have heven := (oddPrimeQuadCharC_primitive_and_lift 29 (by norm_num)).2.2.1 (by norm_num)
  have hv0 := hvals_q (p := 29) (by norm_num) (by norm_num) q29_chk (vals := r29_z0_vals) (nat_le_of_intLeB rfl) rfl
  have hvr1 := hvals_q (p := 29) (by norm_num) (by norm_num) q29_chk (vals := r29_r1_vals) (nat_le_of_intLeB rfl) rfl
  have hvr2 := hvals_q (p := 29) (by norm_num) (by norm_num) q29_chk (vals := r29_r2_vals) (nat_le_of_intLeB rfl) rfl
  have hz0_ok : ∀ u ∈ Set.Icc (0 : ℝ) (7500 / 100000), 0 < 1 + charRSeries 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 0 u ∧
      -16 * charXVar 29 u + charLog1RDeriv4 29 (fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)) .even0 u ≤ 16 * (0 : ℝ) := fun u hu => by
    exact l4_cov_tl (tgt := 7500) (β₀ := 0) (by norm_num) (by norm_num) hlift (Or.inr ⟨rfl, rfl⟩) r29_z0_vals r29_z0_boxes r29_z0_rfl (by rfl) (nat_lt_of_intLeB rfl) hv0 le_rfl le_rfl (by norm_num) ⟨by linarith [hu.1], hu.2⟩
  have hrad_box : ∀ u ∈ Set.Icc ((7500 : ℝ) / 100000) (145814 / 100000), 0 < 1 + charRSeries 29 χZ .even0 0 u ∧
      u * (-4 * charXVar 29 u + (charRSeries 29 χZ .even0 2 u * (1 + charRSeries 29 χZ .even0 0 u) - charRSeries 29 χZ .even0 1 u ^ 2) / (1 + charRSeries 29 χZ .even0 0 u) ^ 2) ≤
        charAlpha .even0 - 2 * charXVar 29 u + charRSeries 29 χZ .even0 1 u / (1 + charRSeries 29 χZ .even0 0 u) := fun u hu => by
    have ht1 : ∀ c t boxes (hc : coversAndOk (boxChkRad 29 false r29_r1_vals 2 2 2) c t boxes = true), 7500 ≤ c → t ≤ 75000 → u ∈ Set.Icc ((c : ℝ) / 100000) ((t : ℝ) / 100000) →
        0 < 1 + charRSeries 29 χZ .even0 0 u ∧ u * (-4 * charXVar 29 u + (charRSeries 29 χZ .even0 2 u * (1 + charRSeries 29 χZ .even0 0 u) - charRSeries 29 χZ .even0 1 u ^ 2) / (1 + charRSeries 29 χZ .even0 0 u) ^ 2) ≤ charAlpha .even0 - 2 * charXVar 29 u + charRSeries 29 χZ .even0 1 u / (1 + charRSeries 29 χZ .even0 0 u) := fun c t boxes hc hcc htt hv =>
      charRad_of_covers (by norm_num) hlift (Or.inr ⟨rfl, rfl⟩) r29_r1_vals 2 2 2 boxes hc (nat_lt_of_intLeB rfl) hvr1
        (fun w hw => tail3_of_tl (tgt := 75000) (by norm_num) hlift (Or.inr ⟨rfl, rfl⟩) (by rfl : natTailCheck 29 false 11 7500 [2, 2, 2] = true) ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hcc) (by positivity)) hw.1, hw.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast htt) (by positivity))⟩) hv
    rcases le_or_gt u (10136 / 100000) with h | h; exact ht1 7500 10136 r29_r1_0_boxes r29_r1_0_rfl le_rfl (by norm_num) ⟨hu.1, h⟩
    rcases le_or_gt u (19101 / 100000) with h2 | h2; exact ht1 10136 19101 r29_r1_1_boxes r29_r1_1_rfl (by norm_num) (by norm_num) ⟨h.le, h2⟩
    rcases le_or_gt u (75000 / 100000) with h3 | h3; exact ht1 19101 75000 r29_r1_2_boxes r29_r1_2_rfl (by norm_num) le_rfl ⟨h2.le, h3⟩
    exact charRad_of_covers (by norm_num) hlift (Or.inr ⟨rfl, rfl⟩) r29_r2_vals 2 2 2 r29_r2_boxes r29_r2_rfl (nat_lt_of_intLeB rfl) hvr2
      (fun w hw => tail3_of_tl (tgt := 145814) (by norm_num) hlift (Or.inr ⟨rfl, rfl⟩) (by rfl : natTailCheck 29 false 5 75000 [2, 2, 2] = true) hw) ⟨h3.le, hu.2⟩
  have hx2_tail : ∀ u : ℝ, 145814 / 100000 ≤ u → 2 ≤ charXVar 29 u := fun u hu =>
    xvar_ge2_of_tgt 145814 (by norm_num) (intLeB_spec (Bool.and_eq_true_iff.mp tgt_ge2_chk).2) (by rfl) (by rfl) (by rfl) hu
  have h1R := h1R_pos_of_nonneg (by norm_num) hc29.1 hc29.2.1 hc29.2.2.1 hlift (Or.inl ⟨rfl, heven⟩) (by simp) fun u hu => by
    rcases le_or_gt u (7500 / 100000) with h | h; exact (hz0_ok u ⟨hu, h⟩).1
    rcases le_or_gt u (145814 / 100000) with h2 | h2; exact (hrad_box u ⟨h.le, h2⟩).1
    exact (dirichlet_uniform_tail_logDeriv3_nonpos (by norm_num) hlift .even0 (hx2_tail u h2.le)).1
  exact ⟨fun u hu => ⟨(hz0_ok u hu).1, by linarith [(hz0_ok u hu).2]⟩, hrad_box, hx2_tail, h1R⟩

theorem d29_undamped_all_n_turan_and_deg2_hyperbolic (n : ℕ) :
    let _ := fact_prime29; let γ := charPolyaJensenGamma 29 (fun m => quadraticChar (ZMod 29) (m : ZMod 29)) .even0
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  intro _; let := fact_prime29; set χZ := fun m : ℤ => (quadraticChar (ZMod 29) (m : ZMod 29) : ℤ)
  have hc29 := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.2.2.2.1
  have hprim := hc29.1; have hinv := hc29.2.1; have hroot := hc29.2.2.1; have hlift := hc29.2.2.2.1
  have heven := (oddPrimeQuadCharC_primitive_and_lift 29 (by norm_num)).2.2.1 (by norm_num); have hχ1 : χZ 1 = 1 := by simp [χZ]
  obtain ⟨hz0_ok, hrad_box, hx2_tail, h1R⟩ := d29_boxes_and_h1R
  have hc := (hasDerivAt_log_charPolyaKernel_chain (by norm_num) hprim hinv hroot hlift (Or.inl ⟨rfl, heven⟩) hχ1 h1R).1
  have hcl := (hasDerivAt_log_charPolyaKernel_chain (by norm_num) hprim hinv hroot hlift (Or.inl ⟨rfl, heven⟩) hχ1 h1R).2
  set L := fun t => Real.log (charPolyaKernel 29 χZ .even0 t)
  have hrad_all : ∀ u ∈ Set.Ioi (0 : ℝ), u * iteratedDeriv 2 L u ≤ deriv L u := fun u hu => by
    have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => deriv L s - s * iteratedDeriv 2 L s) (-t * iteratedDeriv 3 L t) t := fun t ht =>
      ((hc t (by linarith)).2.2.2.1.sub ((hasDerivAt_id t).mul (hc t (by linarith)).2.2.2.2.2.1)).congr_deriv (by dsimp only [id_eq]; ring)
    rcases le_or_gt u (7500 / 100000) with h1 | h1
    · have hL3 := prefix_L3_of_L4_le (β₀ := 0) (tgt := 7500 / 100000) hcl.2 (fun t ht => (hc t (by linarith [ht.1])).2.2.2.2.2.2) (fun t ht => by linarith [(hz0_ok t ht).2])
      obtain ⟨c, hcb, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => deriv L s - s * iteratedDeriv 2 L s) (fun s => -s * iteratedDeriv 3 L s) hu
        (fun t ht => (hg_deriv t ht.1).continuousAt.continuousWithinAt) (fun t ht => hg_deriv t ht.1.le)
      have hcL : 0 ≤ -c * iteratedDeriv 3 L c := mul_nonneg_of_nonpos_of_nonpos (by linarith [hcb.1]) (by simpa using hL3 c ⟨hcb.1.le, hcb.2.le.trans h1⟩)
      rw [hmv, show deriv L 0 - 0 * iteratedDeriv 2 L 0 = 0 from by rw [hcl.1, zero_mul, sub_zero], sub_zero, sub_zero] at hcL; have := (le_div_iff₀ hu).mp hcL; linarith
    rcases le_or_gt u (145814 / 100000) with h2 | h2
    · have hle := (hrad_box u ⟨h1.le, h2⟩).2; rw [(hc u (by linarith)).2.2.1.deriv, (hc u (by linarith)).2.2.2.2.1]; exact hle
    · set u₁ : ℝ := 145814 / 100000; have hu1_pos : (0 : ℝ) < u₁ := by norm_num
      have h145 : 0 ≤ deriv L u₁ - u₁ * iteratedDeriv 2 L u₁ := by have hle := (hrad_box u₁ ⟨by norm_num, le_rfl⟩).2; rw [(hc u₁ (by norm_num)).2.2.1.deriv, (hc u₁ (by norm_num)).2.2.2.2.1]; exact sub_nonneg.mpr hle
      obtain ⟨c, hcb, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => deriv L s - s * iteratedDeriv 2 L s) (fun s => -s * iteratedDeriv 3 L s) h2
        (fun t ht => (hg_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt) (fun t ht => hg_deriv t (by linarith [ht.1]))
      have hnc : 0 ≤ -c * iteratedDeriv 3 L c := mul_nonneg_of_nonpos_of_nonpos (by linarith [hcb.1, hu1_pos]) (dirichlet_uniform_tail_logDeriv3_nonpos (by norm_num) hlift .even0 (hx2_tail c hcb.1.le)).2.2.2
      rw [hmv] at hnc; have := (le_div_iff₀ (sub_pos.mpr h2)).mp hnc; linarith
  have hint := d29_integrable_and_decay hlift hprim hinv hroot heven h1R
  exact kernel_all_n_turan_of_radial_logDeriv_ineq (fun u hu => (hc u (by linarith [show 0 < u from hu])).1)
    ((hc 0 (by norm_num)).2.1.continuousAt.continuousWithinAt) (fun u hu => (hc u (by linarith [show 0 < u from hu])).2.1)
    (fun u hu => (hc u (by linarith [show 0 < u from hu])).2.2.2.1.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith [show 0 < u from hu] : -(1 / 10 : ℝ) < u))
      fun t ht => ((hc t ht).2.1.log (hc t ht).1.ne').deriv.symm))
    (fun u hu => by rw [← ((hc u (by linarith [show 0 < u from hu])).2.1.log (hc u (by linarith [show 0 < u from hu])).1.ne').deriv]; exact hrad_all u hu)
    hint.1 hint.2.1 hint.2.2 n

private lemma damped_all_n_of_covers {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} {ε : CharParity}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1) (hlift : IsRealCharLift D χ χZ)
    (hpar : ε = .even0 ∧ χ.Even ∨ ε = .odd1 ∧ χ.Odd) (hχ1 : χZ 1 = 1) (z0_tgt tgt : ℕ) {β₀ β : ℝ} (hb0 : 0 ≤ β₀) (hb : β₀ ≤ β)
    (hL4 : ∀ u ∈ Set.Icc (0 : ℝ) (z0_tgt / 100000), 0 < 1 + charRSeries D χZ ε 0 u ∧ -16 * charXVar D u + charLog1RDeriv4 D χZ ε u ≤ 16 * β₀)
    (hL3 : ∀ u ∈ Set.Icc ((z0_tgt : ℝ) / 100000) (tgt / 100000), 0 < 1 + charRSeries D χZ ε 0 u ∧ -8 * charXVar D u + charLog1RDeriv3 D χZ ε u ≤ 16 * β₀ * u)
    (hx2 : ∀ u : ℝ, (tgt : ℝ) / 100000 ≤ u → 2 ≤ charXVar D u) :
    (∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries D χZ ε 0 t) ∧
    (∀ n : ℕ, let Φ := coshDampedCharKernel D χZ ε β; let γ := fun k => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * Φ u
      0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n)) := by
  have h1R := h1R_pos_of_nonneg hD2 hprim hinv hroot hlift hpar hχ1 fun u hu => by
    rcases le_or_gt u (z0_tgt / 100000) with h | h; exact (hL4 u ⟨hu, h⟩).1
    rcases le_or_gt u (tgt / 100000) with h2 | h2; exact (hL3 u ⟨h.le, h2⟩).1
    exact (dirichlet_uniform_tail_logDeriv3_nonpos hD2 hlift ε (hx2 u h2.le)).1
  have hch := hasDerivAt_log_charPolyaKernel_chain hD2 hprim hinv hroot hlift hpar hχ1 h1R
  have hpre : ∀ u ∈ Set.Icc 0 (dirichletPrefixEnd D), iteratedDeriv 3 (fun t => Real.log (charPolyaKernel D χZ ε t)) u ≤ 16 * β₀ * u := fun u hu => by
    have hu_le : u ≤ (tgt : ℝ) / 100000 := hu.2.trans ((charXVar_ge_two_iff hD2 _).mp (hx2 _ le_rfl))
    rcases le_or_gt u (z0_tgt / 100000) with h | h
    · exact prefix_L3_of_L4_le hch.2.2 (fun t ht => (hch.1 t (by linarith [ht.1])).2.2.2.2.2.2) (fun t ht => (hL4 t ht).2) u ⟨hu.1, h⟩
    · rw [charLogDeriv3_eq_of_chain hD2 hprim hinv hroot hlift hpar hχ1 h1R (by linarith [hu.1])]; exact (hL3 u ⟨h.le, hu_le⟩).2
  exact ⟨h1R, fun n => coshDamped_dirichlet_infinite_family_all_n_turan hD2 hprim hinv hroot hlift hpar h1R hb0 hb hpre n⟩

private lemma d7_damped_bundle {β₇ : ℝ} (hb7 : 5 ≤ β₇) :
    let _ := fact_prime7
    (∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries 7 (fun m => quadraticChar (ZMod 7) (m : ZMod 7)) .odd1 0 t) ∧
    (∀ n : ℕ, let Φ := coshDampedCharKernel 7 (fun m => quadraticChar (ZMod 7) (m : ZMod 7)) .odd1 β₇
      let γ₇ := fun k => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * Φ u
      0 < γ₇ n ∧ γ₇ n * γ₇ (n + 2) ≤ γ₇ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ₇ 2 n)) := by
  intro _; let := fact_prime7; have hc := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.1.2.2.1
  have hpar := (oddPrimeQuadCharC_primitive_and_lift 7 (by norm_num)).2.2.2.1 (by norm_num); set χZ := fun m : ℤ => (quadraticChar (ZMod 7) (m : ZMod 7) : ℤ); have hl := hc.2.2.2.1
  have hv0 := hvals_q (p := 7) (by norm_num) (by norm_num) q7_chk (vals := d7N_z0_vals) (nat_le_of_intLeB rfl) rfl; have hv1 := hvals_q (p := 7) (by norm_num) (by norm_num) q7_chk (vals := d7N_m1_vals) (nat_le_of_intLeB rfl) rfl
  refine damped_all_n_of_covers (by norm_num) hc.1 hc.2.1 hc.2.2.1 hl (Or.inr ⟨rfl, hpar⟩) (by simp [χZ]) 26000 74741 (by norm_num) hb7
    (fun u hu => by
      have ht : ∀ c t boxes (hcov : coversAndOk (boxChkL4 7 true 5 1 d7N_z0_vals 2 2 4 105 4520) c t boxes = true), t ≤ 26000 → u ∈ Set.Icc ((c : ℝ) / 100000) ((t : ℝ) / 100000) →
          0 < 1 + charRSeries 7 χZ .odd1 0 u ∧ -16 * charXVar 7 u + charLog1RDeriv4 7 χZ .odd1 u ≤ 16 * (5 : ℝ) := fun c t boxes hcov htt =>
        l4_cov_tl (tgt := 26000) (β₀ := 5) (by norm_num) (by norm_num) hl (Or.inl ⟨rfl, rfl⟩) d7N_z0_vals boxes hcov (by rfl) (nat_lt_of_intLeB rfl) hv0 (Nat.zero_le _) htt (by norm_num)
      rcases le_or_gt u (4875 / 100000) with h | h; exact ht 0 4875 d7N_z0_0_boxes d7N_z0_0_rfl (by norm_num) ⟨by linarith [hu.1], h⟩; rcases le_or_gt u (12187 / 100000) with h2 | h2; exact ht 4875 12187 d7N_z0_1_boxes d7N_z0_1_rfl (by norm_num) ⟨h.le, h2⟩; exact ht 12187 26000 d7N_z0_2_boxes d7N_z0_2_rfl le_rfl ⟨h2.le, hu.2⟩)
    (fun u hu => l3_cov_tl (tgt := 74741) (β₀ := 5) (by norm_num) (by norm_num) hl (Or.inl ⟨rfl, rfl⟩) d7N_m1_vals d7N_m1_boxes d7N_m1_rfl (by rfl : natTailCheck 7 true d7N_m1_vals.length 26000 [2, 2, 26, 890] = true) (nat_lt_of_intLeB rfl) hv1 le_rfl le_rfl (by norm_num) (by norm_num) hu)
    (fun u hu => xvar_ge2_of_tgt 74741 (by norm_num) (intLeB_spec (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tgt_ge2_chk).1).1).1).1) (by rfl) (by rfl) (by rfl) hu)

private lemma d17_damped_bundle {β₁₇ : ℝ} (hb17 : 1 ≤ β₁₇) :
    let _ := fact_prime17
    (∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries 17 (fun m => quadraticChar (ZMod 17) (m : ZMod 17)) .even0 0 t) ∧
    (∀ n : ℕ, let Φ := coshDampedCharKernel 17 (fun m => quadraticChar (ZMod 17) (m : ZMod 17)) .even0 β₁₇
      let γ₁₇ := fun k => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * Φ u
      0 < γ₁₇ n ∧ γ₁₇ n * γ₁₇ (n + 2) ≤ γ₁₇ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ₁₇ 2 n)) := by
  intro _; let := fact_prime17; have hc := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.2.1.2.1
  have hpar := (oddPrimeQuadCharC_primitive_and_lift 17 (by norm_num)).2.2.1 (by norm_num); set χZ := fun m : ℤ => (quadraticChar (ZMod 17) (m : ZMod 17) : ℤ); have hl := hc.2.2.2.1
  have hv0 := hvals_q (p := 17) (by norm_num) (by norm_num) q17_chk (vals := d17P_z0_vals) (nat_le_of_intLeB rfl) rfl; have hv1 := hvals_q (p := 17) (by norm_num) (by norm_num) q17_chk (vals := d17P_m1_vals) (nat_le_of_intLeB rfl) rfl; have hv2 := hvals_q (p := 17) (by norm_num) (by norm_num) q17_chk (vals := d17P_m2_vals) (nat_le_of_intLeB rfl) rfl
  refine damped_all_n_of_covers (by norm_num) hc.1 hc.2.1 hc.2.2.1 hl (Or.inl ⟨rfl, hpar⟩) (by simp [χZ]) 12000 119109 (by norm_num) hb17
    (fun u hu => by
      have ht : ∀ c t boxes (hcov : coversAndOk (boxChkL4 17 false 1 1 d17P_z0_vals 2 2 4 91 3320) c t boxes = true), t ≤ 12000 → u ∈ Set.Icc ((c : ℝ) / 100000) ((t : ℝ) / 100000) →
          0 < 1 + charRSeries 17 χZ .even0 0 u ∧ -16 * charXVar 17 u + charLog1RDeriv4 17 χZ .even0 u ≤ 16 * (1 : ℝ) := fun c t boxes hcov htt =>
        l4_cov_tl (tgt := 12000) (β₀ := 1) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d17P_z0_vals boxes hcov (by rfl) (nat_lt_of_intLeB rfl) hv0 (Nat.zero_le _) htt (by norm_num)
      rcases le_or_gt u (6000 / 100000) with h | h; exact ht 0 6000 d17P_z0_0_boxes d17P_z0_0_rfl (by norm_num) ⟨by linarith [hu.1], h⟩; exact ht 6000 12000 d17P_z0_1_boxes d17P_z0_1_rfl le_rfl ⟨h.le, hu.2⟩)
    (fun u hu => by
      have hm1 : ∀ c t boxes (hcov : coversAndOk (boxChkL3 17 false 1 1 d17P_m1_vals 2 2 3 56) c t boxes = true), 12000 ≤ c → t ≤ 50000 → u ∈ Set.Icc ((c : ℝ) / 100000) ((t : ℝ) / 100000) →
          0 < 1 + charRSeries 17 χZ .even0 0 u ∧ -8 * charXVar 17 u + charLog1RDeriv3 17 χZ .even0 u ≤ 16 * (1 : ℝ) * u := fun c t boxes hcov hcc htt =>
        l3_cov_tl (tgt := 50000) (β₀ := 1) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d17P_m1_vals boxes hcov (by rfl) (nat_lt_of_intLeB rfl) hv1 hcc htt (by norm_num) (by norm_num)
      rcases le_or_gt u (31000 / 100000) with h | h; exact hm1 12000 31000 d17P_m1_0_boxes d17P_m1_0_rfl le_rfl (by norm_num) ⟨hu.1, h⟩; rcases le_or_gt u (50000 / 100000) with h2 | h2; exact hm1 31000 50000 d17P_m1_1_boxes d17P_m1_1_rfl (by norm_num) le_rfl ⟨h.le, h2⟩
      exact l3_cov_tl (tgt := 119109) (β₀ := 1) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d17P_m2_vals d17P_m2_boxes d17P_m2_rfl (by rfl) (nat_lt_of_intLeB rfl) hv2 le_rfl le_rfl (by norm_num) (by norm_num) ⟨h2.le, hu.2⟩)
    (fun u hu => xvar_ge2_of_tgt 119109 (by norm_num) (intLeB_spec (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tgt_ge2_chk).1).1).1).2) (by rfl) (by rfl) (by rfl) hu)

private lemma d28_damped_bundle {β₂₈ : ℝ} (hb28 : 2 ≤ β₂₈) :
    (∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries 28 chi28Z .even0 0 t) ∧
    (∀ n : ℕ, let Φ := coshDampedCharKernel 28 chi28Z .even0 β₂₈
      let γ₂₈ := fun k => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * Φ u
      0 < γ₂₈ n ∧ γ₂₈ n * γ₂₈ (n + 2) ≤ γ₂₈ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ₂₈ 2 n)) := by
  have hc := char28EvenC_certified; have hl := hc.2.2.2.1; have hpar := char28EvenC_primitive_and_lift.2.2.1
  have h28f : ∀ {vals : List ℤ}, vals.length + 1 ≤ 13 → (List.range vals.length).all (fun i => vals.getD i 0 == [1, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, -1].getD (i + 1) 0) = true →
      ∀ i < vals.length, chi28Z ((i + 2 : ℕ) : ℤ) = vals.getD i 0 := fun hlen hpm => prefixMatch_hvals (fun n h1 hn => chi28Z_of_nat h1 (by simpa using hn)) hlen hpm
  have hv0 := h28f (vals := d28P_z0_vals) (nat_le_of_intLeB rfl) rfl; have hv1 := h28f (vals := d28P_m1_vals) (nat_le_of_intLeB rfl) rfl; have hv2 := h28f (vals := d28P_m2_vals) (nat_le_of_intLeB rfl) rfl
  refine damped_all_n_of_covers (by norm_num) hc.1 hc.2.1 hc.2.2.1 hl (Or.inl ⟨rfl, hpar⟩) (by rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, chi28Z_of_nat le_rfl (by norm_num)]; rfl) 32000 144047 (by norm_num) hb28
    (fun u hu => by
      have ht : ∀ c t boxes (hcov : coversAndOk (boxChkL4 28 false 2 1 d28P_z0_vals 2 2 3 67 2520) c t boxes = true), t ≤ 32000 → u ∈ Set.Icc ((c : ℝ) / 100000) ((t : ℝ) / 100000) →
          0 < 1 + charRSeries 28 chi28Z .even0 0 u ∧ -16 * charXVar 28 u + charLog1RDeriv4 28 chi28Z .even0 u ≤ 16 * (2 : ℝ) := fun c t boxes hcov htt =>
        l4_cov_tl (tgt := 32000) (β₀ := 2) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d28P_z0_vals boxes hcov (by rfl) (nat_lt_of_intLeB rfl) hv0 (Nat.zero_le _) htt (by norm_num)
      rcases le_or_gt u (11000 / 100000) with h | h; exact ht 0 11000 d28P_z0_0_boxes d28P_z0_0_rfl (by norm_num) ⟨by linarith [hu.1], h⟩; rcases le_or_gt u (22000 / 100000) with h2 | h2; exact ht 11000 22000 d28P_z0_1_boxes d28P_z0_1_rfl (by norm_num) ⟨h.le, h2⟩; exact ht 22000 32000 d28P_z0_2_boxes d28P_z0_2_rfl le_rfl ⟨h2.le, hu.2⟩)
    (fun u hu => by rcases le_or_gt u (85000 / 100000) with h | h; exact l3_cov_tl (tgt := 85000) (β₀ := 2) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d28P_m1_vals d28P_m1_boxes d28P_m1_rfl (by rfl) (nat_lt_of_intLeB rfl) hv1 le_rfl le_rfl (by norm_num) (by norm_num) ⟨hu.1, h⟩; exact l3_cov_tl (tgt := 144047) (β₀ := 2) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d28P_m2_vals d28P_m2_boxes d28P_m2_rfl (by rfl) (nat_lt_of_intLeB rfl) hv2 le_rfl le_rfl (by norm_num) (by norm_num) ⟨h.le, hu.2⟩)
    (fun u hu => xvar_ge2_of_tgt 144047 (by norm_num) (intLeB_spec (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tgt_ge2_chk).1).1).2) (by rfl) (by rfl) (by rfl) hu)

private lemma d89_damped_bundle {β₈₉ : ℝ} (hb89 : 2 ≤ β₈₉) :
    let _ := fact_prime89
    (∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries 89 (fun m => quadraticChar (ZMod 89) (m : ZMod 89)) .even0 0 t) ∧
    (∀ n : ℕ, let Φ := coshDampedCharKernel 89 (fun m => quadraticChar (ZMod 89) (m : ZMod 89)) .even0 β₈₉
      let γ₈₉ := fun k => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * Φ u
      0 < γ₈₉ n ∧ γ₈₉ n * γ₈₉ (n + 2) ≤ γ₈₉ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ₈₉ 2 n)) := by
  intro _; let := fact_prime89; have hc := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.2.1.2.2.2.2.2.2.2.2.2.2.2
  have hpar := (oddPrimeQuadCharC_primitive_and_lift 89 (by norm_num)).2.2.1 (by norm_num); set χZ := fun m : ℤ => (quadraticChar (ZMod 89) (m : ZMod 89) : ℤ); have hl := hc.2.2.2.1
  have hv0 := hvals_q (p := 89) (by norm_num) (by norm_num) q89_chk (vals := d89P_z0_vals) (nat_le_of_intLeB rfl) rfl; have hv1 := hvals_q (p := 89) (by norm_num) (by norm_num) q89_chk (vals := d89P_m1_vals) (nat_le_of_intLeB rfl) rfl; have hv2 := hvals_q (p := 89) (by norm_num) (by norm_num) q89_chk (vals := d89P_m2_vals) (nat_le_of_intLeB rfl) rfl
  have hv3 := hvals_q (p := 89) (by norm_num) (by norm_num) q89_chk (vals := d89P_m3_vals) (nat_le_of_intLeB rfl) rfl; have hv4 := hvals_q (p := 89) (by norm_num) (by norm_num) q89_chk (vals := d89P_m4_vals) (nat_le_of_intLeB rfl) rfl
  refine damped_all_n_of_covers (by norm_num) hc.1 hc.2.1 hc.2.2.1 hl (Or.inl ⟨rfl, hpar⟩) (by simp [χZ]) 8000 201888 (by norm_num) hb89
    (fun u hu => l4_cov_tl (tgt := 8000) (β₀ := 2) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d89P_z0_vals d89P_z0_boxes d89P_z0_rfl (by rfl) (nat_lt_of_intLeB rfl) hv0 le_rfl le_rfl (by norm_num) (by simpa using hu))
    (fun u hu => by
      have hm1 : ∀ c t boxes (hcov : coversAndOk (boxChkL3 89 false 2 1 d89P_m1_vals 2 2 6 165) c t boxes = true), 8000 ≤ c → t ≤ 45000 → u ∈ Set.Icc ((c : ℝ) / 100000) ((t : ℝ) / 100000) →
          0 < 1 + charRSeries 89 χZ .even0 0 u ∧ -8 * charXVar 89 u + charLog1RDeriv3 89 χZ .even0 u ≤ 16 * (2 : ℝ) * u := fun c t boxes hcov hcc htt =>
        l3_cov_tl (tgt := 45000) (β₀ := 2) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d89P_m1_vals boxes hcov (by rfl) (nat_lt_of_intLeB rfl) hv1 hcc htt (by norm_num) (by norm_num)
      rcases le_or_gt u (24187 / 100000) with h | h; exact hm1 8000 24187 d89P_m1_0_boxes d89P_m1_0_rfl le_rfl (by norm_num) ⟨hu.1, h⟩; rcases le_or_gt u (45000 / 100000) with h2 | h2; exact hm1 24187 45000 d89P_m1_1_boxes d89P_m1_1_rfl (by norm_num) le_rfl ⟨h.le, h2⟩
      rcases le_or_gt u (110000 / 100000) with h3 | h3; exact l3_cov_tl (tgt := 110000) (β₀ := 2) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d89P_m2_vals d89P_m2_boxes d89P_m2_rfl (by rfl) (nat_lt_of_intLeB rfl) hv2 le_rfl le_rfl (by norm_num) (by norm_num) ⟨h2.le, h3⟩
      rcases le_or_gt u (165000 / 100000) with h4 | h4; exact l3_cov_tl (tgt := 165000) (β₀ := 2) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d89P_m3_vals d89P_m3_boxes d89P_m3_rfl (by rfl) (nat_lt_of_intLeB rfl) hv3 le_rfl le_rfl (by norm_num) (by norm_num) ⟨h3.le, h4⟩
      exact l3_cov_tl (tgt := 201888) (β₀ := 2) (by norm_num) (by norm_num) hl (Or.inr ⟨rfl, rfl⟩) d89P_m4_vals d89P_m4_boxes d89P_m4_rfl (by rfl) (nat_lt_of_intLeB rfl) hv4 le_rfl le_rfl (by norm_num) (by norm_num) ⟨h4.le, hu.2⟩)
    (fun u hu => xvar_ge2_of_tgt 201888 (by norm_num) (intLeB_spec (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tgt_ge2_chk).1).2) (by rfl) (by rfl) (by rfl) hu)

theorem g3_guard_four_damped_all_n_turan_families (n : ℕ) {β₇ β₁₇ β₂₈ β₈₉ : ℝ} (hb7 : 5 ≤ β₇) (hb17 : 1 ≤ β₁₇) (hb28 : 2 ≤ β₂₈) (hb89 : 2 ≤ β₈₉) :
    let _ := fact_prime7; let _ := fact_prime17; let _ := fact_prime89
    let γ₇ := fun k : ℕ => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * coshDampedCharKernel 7 (fun m => quadraticChar (ZMod 7) (m : ZMod 7)) .odd1 β₇ u
    let γ₁₇ := fun k : ℕ => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * coshDampedCharKernel 17 (fun m => quadraticChar (ZMod 17) (m : ZMod 17)) .even0 β₁₇ u
    let γ₂₈ := fun k : ℕ => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * coshDampedCharKernel 28 chi28Z .even0 β₂₈ u
    let γ₈₉ := fun k : ℕ => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * coshDampedCharKernel 89 (fun m => quadraticChar (ZMod 89) (m : ZMod 89)) .even0 β₈₉ u
    (0 < γ₇ n ∧ γ₇ n * γ₇ (n + 2) ≤ γ₇ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ₇ 2 n)) ∧ (0 < γ₁₇ n ∧ γ₁₇ n * γ₁₇ (n + 2) ≤ γ₁₇ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ₁₇ 2 n)) ∧
    (0 < γ₂₈ n ∧ γ₂₈ n * γ₂₈ (n + 2) ≤ γ₂₈ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ₂₈ 2 n)) ∧ (0 < γ₈₉ n ∧ γ₈₉ n * γ₈₉ (n + 2) ≤ γ₈₉ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ₈₉ 2 n)) := by
  intro _ _ _; exact ⟨(d7_damped_bundle hb7).2 n, (d17_damped_bundle hb17).2 n, (d28_damped_bundle hb28).2 n, (d89_damped_bundle hb89).2 n⟩

theorem biquadratic_sqrt_neg7_i_walkup_damped_turan (n : ℕ) {β₇ β₂₈ : ℝ} (hb7 : 5 ≤ β₇) (hb28 : 2 ≤ β₂₈) :
    let _ := fact_prime7; let γ₀ := xiPolyaJensenGamma; let γ₁ := charPolyaJensenGamma 4 chi4Z .odd1
    let γ₂ := fun k : ℕ => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * coshDampedCharKernel 7 (fun m => quadraticChar (ZMod 7) (m : ZMod 7)) .odd1 β₇ u
    let γ₃ := fun k : ℕ => ↑k.factorial / ↑(2 * k).factorial * ∫ u in Set.Ioi 0, u ^ (2 * k) * coshDampedCharKernel 28 chi28Z .even0 β₂₈ u
    let γ := quadrupleBinomConv γ₀ γ₁ γ₂ γ₃
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  intro _; exact walkup4_all_n_turan_and_deg2_hyperbolic (fun k => let h := csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩) (fun k => let h := dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic k; ⟨h.1, h.2.1⟩) (fun k => let h := (d7_damped_bundle hb7).2 k; ⟨h.1, h.2.1⟩) (fun k => let h := (d28_damped_bundle hb28).2 k; ⟨h.1, h.2.1⟩) n

theorem g3_guard_02_and_03_formal_witnesses : let _ := fact_prime7; let _ := fact_prime17; let _ := fact_prime29; let _ := fact_prime89
    0 < iteratedDeriv 3 (fun t => Real.log (charPolyaKernel 7 (fun m => quadraticChar (ZMod 7) (m : ZMod 7)) .odd1 t)) (5000 / 100000) ∧
    0 < iteratedDeriv 3 (fun t => Real.log (charPolyaKernel 17 (fun m => quadraticChar (ZMod 17) (m : ZMod 17)) .even0 t)) (55000 / 100000) ∧
    0 < iteratedDeriv 3 (fun t => Real.log (charPolyaKernel 28 chi28Z .even0 t)) (5000 / 100000) ∧
    0 < iteratedDeriv 3 (fun t => Real.log (charPolyaKernel 29 (fun m => quadraticChar (ZMod 29) (m : ZMod 29)) .even0 t)) (50000 / 100000) ∧
    0 < iteratedDeriv 3 (fun t => Real.log (charPolyaKernel 89 (fun m => quadraticChar (ZMod 89) (m : ZMod 89)) .even0 t)) (45000 / 100000) ∧
    0 < iteratedDeriv 4 (fun t => Real.log (charPolyaKernel 7 (fun m => quadraticChar (ZMod 7) (m : ZMod 7)) .odd1 t)) 0 ∧
    0 < iteratedDeriv 4 (fun t => Real.log (charPolyaKernel 28 chi28Z .even0 t)) 0 := by
  intro _ _ _ _; let := fact_prime7; let := fact_prime17; let := fact_prime29; let := fact_prime89
  have h1R7 := (d7_damped_bundle (by norm_num : (5 : ℝ) ≤ 5)).1; have h1R17 := (d17_damped_bundle (by norm_num : (1 : ℝ) ≤ 1)).1; have h1R28 := (d28_damped_bundle (by norm_num : (2 : ℝ) ≤ 2)).1; have h1R89 := (d89_damped_bundle (by norm_num : (2 : ℝ) ≤ 2)).1; have h1R29 := d29_boxes_and_h1R.2.2.2
  have hc7 := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.1.2.2.1; have hc17 := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.2.1.2.1; have hc28 := char28EvenC_certified; have hc29 := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.2.2.2.1; have hc89 := certified_unconditional_noSiegelZero_twentyEight_fundamental_discriminants.2.1.2.2.2.2.2.2.2.2.2.2.2
  have hpar7 := (oddPrimeQuadCharC_primitive_and_lift 7 (by norm_num)).2.2.2.1 (by norm_num); have hpar17 := (oddPrimeQuadCharC_primitive_and_lift 17 (by norm_num)).2.2.1 (by norm_num); have hpar28 := char28EvenC_primitive_and_lift.2.2.1; have hpar29 := (oddPrimeQuadCharC_primitive_and_lift 29 (by norm_num)).2.2.1 (by norm_num); have hpar89 := (oddPrimeQuadCharC_primitive_and_lift 89 (by norm_num)).2.2.1 (by norm_num); have hl7 := hc7.2.2.2.1; have hl17 := hc17.2.2.2.1; have hl28 := hc28.2.2.2.1; have hl29 := hc29.2.2.2.1; have hl89 := hc89.2.2.2.1
  have t7w := tail4_of_tl (by norm_num) hl7 (Or.inl ⟨rfl, rfl⟩) (by rfl : natTailCheck 7 true 5 5000 [2, 2, 2, 16] = true) (tgt := 5000) ⟨le_rfl, le_rfl⟩; have t17w := tail4_of_tl (by norm_num) hl17 (Or.inr ⟨rfl, rfl⟩) (by rfl : natTailCheck 17 false 4 55000 [2, 2, 2, 27] = true) (tgt := 55000) ⟨le_rfl, le_rfl⟩; have t28w := tail4_of_tl (by norm_num) hl28 (Or.inr ⟨rfl, rfl⟩) (by rfl : natTailCheck 28 false 11 5000 [2, 2, 2, 13] = true) (tgt := 5000) ⟨le_rfl, le_rfl⟩; have t29w := tail4_of_tl (by norm_num) hl29 (Or.inr ⟨rfl, rfl⟩) (by rfl : natTailCheck 29 false 6 50000 [2, 2, 3, 64] = true) (tgt := 50000) ⟨le_rfl, le_rfl⟩; have t89w := tail4_of_tl (by norm_num) hl89 (Or.inr ⟨rfl, rfl⟩) (by rfl : natTailCheck 89 false 13 45000 [2, 2, 3, 45] = true) (tgt := 45000) ⟨le_rfl, le_rfl⟩
  have t7_0 := tail5_of_tl (K := d7N_z0_vals.length) (by norm_num) hl7 (Or.inl ⟨rfl, rfl⟩) (by rfl : natTailCheck 7 true d7N_z0_vals.length 0 [2, 2, 4, 105, 4520] = true) (tgt := 0) ⟨le_rfl, by norm_num⟩; have t28_0 := tail5_of_tl (K := d28P_z0_vals.length) (by norm_num) hl28 (Or.inr ⟨rfl, rfl⟩) (by rfl : natTailCheck 28 false d28P_z0_vals.length 0 [2, 2, 3, 67, 2520] = true) (tgt := 0) ⟨le_rfl, by norm_num⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [charLogDeriv3_eq_of_chain (by norm_num) hc7.1 hc7.2.1 hc7.2.2.1 hl7 (Or.inr ⟨rfl, hpar7⟩) (by simp) h1R7 (by norm_num)]; exact ptL3Pos_of_chk (by norm_num) hl7 (Or.inl ⟨rfl, rfl⟩) [1, -1, 1, -1, -1] 2 2 2 16 (by rfl) (by norm_num) (hvals_q (p := 7) (by norm_num) (by norm_num) q7_chk (nat_le_of_intLeB rfl) rfl) t7w.1 t7w.2.1 t7w.2.2.1 t7w.2.2.2
  · rw [charLogDeriv3_eq_of_chain (by norm_num) hc17.1 hc17.2.1 hc17.2.2.1 hl17 (Or.inl ⟨rfl, hpar17⟩) (by simp) h1R17 (by norm_num)]; exact ptL3Pos_of_chk (by norm_num) hl17 (Or.inr ⟨rfl, rfl⟩) [1, -1, 1, -1] 2 2 2 27 (by rfl) (by norm_num) (hvals_q (p := 17) (by norm_num) (by norm_num) q17_chk (nat_le_of_intLeB rfl) rfl) t17w.1 t17w.2.1 t17w.2.2.1 t17w.2.2.2
  · rw [charLogDeriv3_eq_of_chain (by norm_num) hc28.1 hc28.2.1 hc28.2.2.1 hl28 (Or.inl ⟨rfl, hpar28⟩) (by rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, chi28Z_of_nat le_rfl (by norm_num)]; rfl) h1R28 (by norm_num)]; exact ptL3Pos_of_chk (by norm_num) hl28 (Or.inr ⟨rfl, rfl⟩) d28P_z0_vals 2 2 2 13 (by rfl) (nat_lt_of_intLeB rfl) (prefixMatch_hvals (fun n h1 hn => chi28Z_of_nat h1 (by simpa using hn)) (nat_le_of_intLeB rfl) rfl) t28w.1 t28w.2.1 t28w.2.2.1 t28w.2.2.2
  · rw [charLogDeriv3_eq_of_chain (by norm_num) hc29.1 hc29.2.1 hc29.2.2.1 hl29 (Or.inl ⟨rfl, hpar29⟩) (by simp) h1R29 (by norm_num)]; exact ptL3Pos_of_chk (by norm_num) hl29 (Or.inr ⟨rfl, rfl⟩) [-1, -1, 1, 1, 1, 1] 2 2 3 64 (by rfl) (by norm_num) (hvals_q (p := 29) (by norm_num) (by norm_num) q29_chk (nat_le_of_intLeB rfl) rfl) t29w.1 t29w.2.1 t29w.2.2.1 t29w.2.2.2
  · rw [charLogDeriv3_eq_of_chain (by norm_num) hc89.1 hc89.2.1 hc89.2.2.1 hl89 (Or.inl ⟨rfl, hpar89⟩) (by simp) h1R89 (by norm_num)]; exact ptL3Pos_of_chk (by norm_num) hl89 (Or.inr ⟨rfl, rfl⟩) d89P_m2_vals 2 2 3 45 (by rfl) (nat_lt_of_intLeB rfl) (hvals_q (p := 89) (by norm_num) (by norm_num) q89_chk (nat_le_of_intLeB rfl) rfl) t89w.1 t89w.2.1 t89w.2.2.1 t89w.2.2.2
  · rw [iteratedDeriv_succ, ((hasDerivAt_log_charPolyaKernel_chain (by norm_num) hc7.1 hc7.2.1 hc7.2.2.1 hl7 (Or.inr ⟨rfl, hpar7⟩) (by simp) h1R7).1 0 (by norm_num)).2.2.2.2.2.2.deriv]; exact ptL4Pos_of_chk (by norm_num) hl7 (Or.inl ⟨rfl, rfl⟩) d7N_z0_vals 2 2 4 105 4520 (by rfl) (nat_lt_of_intLeB rfl) (hvals_q (p := 7) (by norm_num) (by norm_num) q7_chk (nat_le_of_intLeB rfl) rfl) (by simpa only [Nat.cast_zero, zero_div, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] using t7_0.1) (by simpa only [Nat.cast_zero, zero_div, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] using t7_0.2.1) (by simpa only [Nat.cast_zero, zero_div, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] using t7_0.2.2.1) (by simpa only [Nat.cast_zero, zero_div, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] using t7_0.2.2.2.1) (by simpa only [Nat.cast_zero, zero_div, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] using t7_0.2.2.2.2)
  · rw [iteratedDeriv_succ, ((hasDerivAt_log_charPolyaKernel_chain (by norm_num) hc28.1 hc28.2.1 hc28.2.2.1 hl28 (Or.inl ⟨rfl, hpar28⟩) (by rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, chi28Z_of_nat le_rfl (by norm_num)]; rfl) h1R28).1 0 (by norm_num)).2.2.2.2.2.2.deriv]; exact ptL4Pos_of_chk (by norm_num) hl28 (Or.inr ⟨rfl, rfl⟩) d28P_z0_vals 2 2 3 67 2520 (by rfl) (nat_lt_of_intLeB rfl) (prefixMatch_hvals (fun n h1 hn => chi28Z_of_nat h1 (by simpa using hn)) (nat_le_of_intLeB rfl) rfl) (by simpa only [Nat.cast_zero, zero_div, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] using t28_0.1) (by simpa only [Nat.cast_zero, zero_div, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] using t28_0.2.1) (by simpa only [Nat.cast_zero, zero_div, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] using t28_0.2.2.1) (by simpa only [Nat.cast_zero, zero_div, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] using t28_0.2.2.2.1) (by simpa only [Nat.cast_zero, zero_div, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] using t28_0.2.2.2.2)

end
#print axioms d29_undamped_all_n_turan_and_deg2_hyperbolic
#print axioms g3_guard_four_damped_all_n_turan_families
#print axioms biquadratic_sqrt_neg7_i_walkup_damped_turan
#print axioms g3_guard_02_and_03_formal_witnesses
end ExactFlickerTheorem.RiemannHypothesis.Research.G3GuardDiscriminantsAllNTuran
