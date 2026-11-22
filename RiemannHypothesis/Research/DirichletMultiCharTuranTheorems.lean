module

public import RiemannHypothesis.Research.DirichletCharTuranBoxEngine
public import RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranTailAndMono
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranBoxEngine

@[expose] public section

-- ============================================================================
-- SECTION 0: REUSABLE `expNegPt5` EXPONENTIAL BOUNDS, 5-TUPLE TAIL HELPER & `d = +12`
-- ============================================================================

private theorem exp_neg_le_of_pt5 {m xN eHi : ℕ} (hxN : xN ≤ 200000)
    (he : (expNegPt5 xN).2 = eHi) {z b : ℝ}
    (hz : (m : ℝ) * ((xN : ℝ) / 100000) ≤ z)
    (hb : ((eHi : ℝ) / 100000) ^ m ≤ b) :
    Real.exp (-z) ≤ b := by
  have h1 : Real.exp (-z) ≤ Real.exp (-((m : ℝ) * ((xN : ℝ) / 100000))) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-((m : ℝ) * ((xN : ℝ) / 100000))) = (Real.exp (-((xN : ℝ) / 100000))) ^ m := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hpt : Real.exp (-((xN : ℝ) / 100000)) ≤ (eHi : ℝ) / 100000 := he ▸ (expNegPt5_sound hxN).2
  exact h1.trans (h2 ▸ (pow_le_pow_left₀ (Real.exp_pos _).le hpt m).trans hb)

private theorem exp_neg_ge_of_pt5 {m xN eLo : ℕ} (hxN : xN ≤ 200000)
    (he : (expNegPt5 xN).1 = eLo) {z b : ℝ}
    (hz : z ≤ (m : ℝ) * ((xN : ℝ) / 100000))
    (hb : b ≤ ((eLo : ℝ) / 100000) ^ m) :
    b ≤ Real.exp (-z) := by
  have h1 : Real.exp (-((m : ℝ) * ((xN : ℝ) / 100000))) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-((m : ℝ) * ((xN : ℝ) / 100000))) = (Real.exp (-((xN : ℝ) / 100000))) ^ m := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hpt : (eLo : ℝ) / 100000 ≤ Real.exp (-((xN : ℝ) / 100000)) := he ▸ (expNegPt5_sound hxN).1
  exact hb.trans ((pow_le_pow_left₀ (by positivity) hpt m).trans (h2 ▸ h1))

private noncomputable def charTailPref (ε : CharParity) (xmin B : ℝ) : ℝ :=
  match ε with | .even0 => B | .odd1 => B / (2 * xmin)

private def charTailExp (ε : CharParity) (d : ℕ) : ℕ :=
  match ε with | .even0 => d | .odd1 => d + 1

private theorem char_tail_5tuple_le {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) (ε : CharParity) (K : ℕ) {xmin ez0 q t0 t1 t2 t3 t4 : ℝ}
    (hK1 : 1 ≤ K) (hxmin : 0 < xmin) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hz0_ge : 8 ≤ charAShift K * xmin)
    (hez0 : Real.exp (-(charAShift K * xmin)) ≤ ez0)
    (hq : Real.exp (-(((2 * K + 5 : ℕ) : ℝ) * xmin / 4)) ≤ q)
    {u : ℝ} (hu_gt : -(1 / 10 : ℝ) < u) (hx : xmin ≤ charXVar D u)
    (hb0 : charTailPref ε xmin 1 * (charAShift K * xmin) ^ charTailExp ε 0 * ez0 / (1 - q) ≤ t0)
    (hb1 : charTailPref ε xmin 2 * (charAShift K * xmin) ^ charTailExp ε 1 * ez0 / (1 - q) ≤ t1)
    (hb2 : charTailPref ε xmin 4 * (charAShift K * xmin) ^ charTailExp ε 2 * ez0 / (1 - q) ≤ t2)
    (hb3 : charTailPref ε xmin 8 * (charAShift K * xmin) ^ charTailExp ε 3 * ez0 / (1 - q) ≤ t3)
    (hb4 : charTailPref ε xmin 16 * (charAShift K * xmin) ^ charTailExp ε 4 * ez0 / (1 - q) ≤ t4) :
    |∑' m : ℕ, charRTerm D χZ ε 0 (m + K) u| ≤ t0 ∧
    |∑' m : ℕ, charRTerm D χZ ε 1 (m + K) u| ≤ t1 ∧
    |∑' m : ℕ, charRTerm D χZ ε 2 (m + K) u| ≤ t2 ∧
    |∑' m : ℕ, charRTerm D χZ ε 3 (m + K) u| ≤ t3 ∧
    |∑' m : ℕ, charRTerm D χZ ε 4 (m + K) u| ≤ t4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (char_tail_abs_le hD2 hlift ε 0 K 0 (B := 1) hK1 (by norm_num) (by norm_num) hxmin hq0 hq1
      (fun z hz => by simpa using polyaEPoly_abs_le_Bd 0 hz) hz0_ge hez0 hq hu_gt hx).trans (by
      cases ε <;> simpa [charTailPref, charTailExp] using hb0)
  · exact (char_tail_abs_le hD2 hlift ε 1 K 1 (B := 2) hK1 (by norm_num) (by norm_num) hxmin hq0 hq1
      (fun z hz => by simpa using polyaEPoly_abs_le_Bd 1 hz) hz0_ge hez0 hq hu_gt hx).trans (by
      cases ε <;> simpa [charTailPref, charTailExp] using hb1)
  · exact (char_tail_abs_le hD2 hlift ε 2 K 2 (B := 4) hK1 (by norm_num) (by norm_num) hxmin hq0 hq1
      (fun z hz => by have := polyaEPoly_abs_le_Bd 2 hz; norm_num at this; exact this) hz0_ge hez0 hq hu_gt hx).trans (by
      cases ε <;> simpa [charTailPref, charTailExp] using hb2)
  · exact (char_tail_abs_le hD2 hlift ε 3 K 3 (B := 8) hK1 (by norm_num) (by norm_num) hxmin hq0 hq1
      (fun z hz => by have := polyaEPoly_abs_le_Bd 3 hz; norm_num at this; exact this) hz0_ge hez0 hq hu_gt hx).trans (by
      cases ε <;> simpa [charTailPref, charTailExp] using hb3)
  · exact (char_tail_abs_le hD2 hlift ε 4 K 4 (B := 16) hK1 (by norm_num) (by norm_num) hxmin hq0 hq1
      (fun z hz => by have := polyaEPoly_abs_le_Bd 4 hz; norm_num at this; exact this) hz0_ge hez0 hq hu_gt hx).trans (by
      cases ε <;> simpa [charTailPref, charTailExp] using hb4)

/-- Integer-valued primitive even quadratic character mod `12` (`d = +12`): `χ_{+12} = χ_{-3} · χ_{-4}`. -/
def chi12Z (n : ℤ) : ℤ :=
  match n % 12 with
  | 1 | 11 => 1
  | 5 | 7 => -1
  | _ => 0

/-- Explicit primitive even quadratic character mod `12` (`d = +12`) in `DirichletCharacter ℂ 12`. -/
noncomputable def char12EvenC : DirichletCharacter ℂ 12 :=
  letI := fact_prime3
  DirichletCharacter.changeLevel (by norm_num : 3 ∣ 12) (oddPrimeQuadCharC 3) *
    DirichletCharacter.changeLevel (by norm_num : 4 ∣ 12) char4C

private theorem zmod12_not_unit_of_dvd {r d : ℕ} (hd1 : 1 < d) (hdr : d ∣ r) (hd12 : d ∣ 12) :
    ¬ IsUnit (r : ZMod 12) := by
  rw [ZMod.isUnit_iff_coprime]
  intro hcop
  have hd_gcd : d ∣ Nat.gcd r 12 := Nat.dvd_gcd hdr hd12
  rw [hcop.gcd_eq_one] at hd_gcd
  exact absurd (Nat.le_of_dvd zero_lt_one hd_gcd) (by linarith)

private theorem char12EvenC_eval_unit {r : ℕ} (hcop : IsCoprime (r : ℤ) (12 : ℤ)) :
    letI := fact_prime3
    char12EvenC (r : ZMod 12) =
      (quadraticChar (ZMod 3) (r : ZMod 3) : ℂ) * (ZMod.χ₄ (r : ZMod 4) : ℂ) := by
  have := fact_prime3
  unfold char12EvenC; rw [MulChar.mul_apply]
  have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (oddPrimeQuadCharC 3) (by norm_num : 3 ∣ 12) hcop
  have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' char4C (by norm_num : 4 ∣ 12) hcop
  simp only [Int.cast_natCast] at h1 h2
  rw [h1, h2]; rfl

private theorem char12EvenC_eval_nat (r : ℕ) (hr : r < 12) :
    char12EvenC (r : ZMod 12) = (chi12Z (r : ℤ) : ℂ) := by
  have := fact_prime3
  have hq3_2 : quadraticChar (ZMod 3) (2 : ZMod 3) = -1 := qchar_nonsq (by norm_num) (by norm_num) (by norm_num)
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  · rw [MulChar.map_nonunit _ (zmod12_not_unit_of_dvd (d := 2) (by norm_num) (by norm_num) (by norm_num))]; simp [chi12Z]
  · rw [char12EvenC_eval_unit ⟨1, 0, by norm_num⟩]
    rw [show ((1 : ℕ) : ZMod 3) = 1 from rfl, map_one, show ((1 : ℕ) : ZMod 4) = 1 from rfl, map_one]; simp [chi12Z]
  · rw [MulChar.map_nonunit _ (zmod12_not_unit_of_dvd (d := 2) (by norm_num) (by norm_num) (by norm_num))]; simp [chi12Z]
  · rw [MulChar.map_nonunit _ (zmod12_not_unit_of_dvd (d := 3) (by norm_num) (by norm_num) (by norm_num))]; simp [chi12Z]
  · rw [MulChar.map_nonunit _ (zmod12_not_unit_of_dvd (d := 2) (by norm_num) (by norm_num) (by norm_num))]; simp [chi12Z]
  · rw [char12EvenC_eval_unit ⟨5, -2, by norm_num⟩]
    rw [show ((5 : ℕ) : ZMod 3) = (2 : ZMod 3) from rfl, hq3_2,
      show ZMod.χ₄ ((5 : ℕ) : ZMod 4) = 1 from rfl]; simp [chi12Z]
  · rw [MulChar.map_nonunit _ (zmod12_not_unit_of_dvd (d := 2) (by norm_num) (by norm_num) (by norm_num))]; simp [chi12Z]
  · rw [char12EvenC_eval_unit ⟨-5, 3, by norm_num⟩]
    rw [show ((7 : ℕ) : ZMod 3) = 1 from rfl, map_one,
      show ZMod.χ₄ ((7 : ℕ) : ZMod 4) = -1 from rfl]; simp [chi12Z]
  · rw [MulChar.map_nonunit _ (zmod12_not_unit_of_dvd (d := 2) (by norm_num) (by norm_num) (by norm_num))]; simp [chi12Z]
  · rw [MulChar.map_nonunit _ (zmod12_not_unit_of_dvd (d := 3) (by norm_num) (by norm_num) (by norm_num))]; simp [chi12Z]
  · rw [MulChar.map_nonunit _ (zmod12_not_unit_of_dvd (d := 2) (by norm_num) (by norm_num) (by norm_num))]; simp [chi12Z]
  · rw [char12EvenC_eval_unit ⟨-1, 1, by norm_num⟩]
    rw [show ((11 : ℕ) : ZMod 3) = (2 : ZMod 3) from rfl, hq3_2,
      show ZMod.χ₄ ((11 : ℕ) : ZMod 4) = -1 from rfl]; simp [chi12Z]
  · exfalso; linarith

/-- **Primitivity, self-inversion, evenness, and real integer lift for `d = +12` (`char12EvenC`).** -/
theorem char12EvenC_primitive_and_lift :
    char12EvenC.IsPrimitive ∧ char12EvenC⁻¹ = char12EvenC ∧ char12EvenC.Even ∧
    IsRealCharLift 12 char12EvenC chi12Z := by
  have heval_int : ∀ n : ℤ, char12EvenC (n : ZMod 12) = (chi12Z n : ℂ) := fun n => by
    have hnn : 0 ≤ n % 12 := Int.emod_nonneg n (by norm_num)
    have hlt : n % 12 < 12 := Int.emod_lt_of_pos n (by norm_num)
    set r : ℕ := (n % 12).toNat
    have hr_eq : (r : ℤ) = n % 12 := Int.toNat_of_nonneg hnn
    have hr_lt : r < 12 := by exact_mod_cast (hr_eq.symm ▸ hlt)
    have hdm := Int.emod_add_mul_ediv n 12
    have hmod_z : (n : ZMod 12) = (r : ZMod 12) := by
      have : (n : ZMod 12) = ((n % 12 + 12 * (n / 12) : ℤ) : ZMod 12) := by rw [hdm]
      rw [this, Int.cast_add, Int.cast_mul, show ((12 : ℤ) : ZMod 12) = 0 from rfl, zero_mul, add_zero, ← hr_eq, Int.cast_natCast]
    have hchi_eq : chi12Z n = chi12Z (r : ℤ) := by unfold chi12Z; rw [hr_eq, Int.emod_emod]
    rw [hmod_z, hchi_eq, char12EvenC_eval_nat r hr_lt]
  have hquad_val : ∀ n : ℤ, chi12Z n = 0 ∨ chi12Z n = 1 ∨ chi12Z n = -1 := fun n => by
    have hnn : 0 ≤ n % 12 := Int.emod_nonneg n (by norm_num)
    have hlt : n % 12 < 12 := Int.emod_lt_of_pos n (by norm_num)
    set r : ℕ := (n % 12).toNat
    have hr_eq : (r : ℤ) = n % 12 := Int.toNat_of_nonneg hnn
    have hr_lt : r < 12 := by exact_mod_cast (hr_eq.symm ▸ hlt)
    have hchi : chi12Z n = chi12Z (r : ℤ) := by unfold chi12Z; rw [hr_eq, Int.emod_emod]
    rw [hchi]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
    · left; rfl
    · right; left; rfl
    · left; rfl
    · left; rfl
    · left; rfl
    · right; right; rfl
    · left; rfl
    · right; right; rfl
    · left; rfl
    · left; rfl
    · left; rfl
    · right; left; rfl
    · exfalso; linarith
  have hlift : IsRealCharLift 12 char12EvenC chi12Z := ⟨fun n => (heval_int n).symm, hquad_val⟩
  have hq : char12EvenC.IsQuadratic := fun x => by
    have hx : x = ((x.val : ℤ) : ZMod 12) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hx, heval_int]
    rcases hquad_val x.val with h | h | h <;> rw [h]
    · left; simp
    · right; left; simp
    · right; right; simp
  have heven : char12EvenC.Even := by
    change char12EvenC ((-1 : ℤ) : ZMod 12) = 1
    rw [heval_int, show chi12Z (-1) = 1 from rfl]; simp
  have hprim : char12EvenC.IsPrimitive := by
    unfold DirichletCharacter.IsPrimitive
    by_contra hne
    have hdvd := char12EvenC.conductor_dvd_level
    have hle : char12EvenC.conductor ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    have : NeZero char12EvenC.conductor := ⟨char12EvenC.conductor_ne_zero⟩
    have hkill : ∀ (k : ℕ), char12EvenC.conductor ∣ k → IsCoprime ((k + 1 : ℤ)) (12 : ℤ) →
        char12EvenC (((k + 1 : ℕ) : ℤ) : ZMod 12) ≠ 1 → False := fun k hdk hcop hval => by
      have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd' char12EvenC.primitiveCharacter hdvd hcop
      rw [char12EvenC.changeLevel_primitiveCharacter] at hc
      have h1 : (((k + 1 : ℕ) : ℤ) : ZMod char12EvenC.conductor) = 1 := by
        rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, (ZMod.natCast_eq_zero_iff k char12EvenC.conductor).mpr hdk, zero_add]
      have h2 : (((k : ℤ) + 1 : ℤ) : ZMod 12) = (((k + 1 : ℕ) : ℤ) : ZMod 12) := by push_cast; rfl
      have h3 : (((k : ℤ) + 1 : ℤ) : ZMod char12EvenC.conductor) = (((k + 1 : ℕ) : ℤ) : ZMod char12EvenC.conductor) := by push_cast; rfl
      rw [h2, h3, h1, map_one] at hc; exact hval hc
    have h5 : char12EvenC (((4 + 1 : ℕ) : ℤ) : ZMod 12) ≠ 1 := by
      rw [heval_int]; rw [show chi12Z ((4 + 1 : ℕ) : ℤ) = -1 from rfl]; norm_num
    have h7 : char12EvenC (((6 + 1 : ℕ) : ℤ) : ZMod 12) ≠ 1 := by
      rw [heval_int]; rw [show chi12Z ((6 + 1 : ℕ) : ℤ) = -1 from rfl]; norm_num
    have hc46 : char12EvenC.conductor ∣ 4 ∨ char12EvenC.conductor ∣ 6 := by
      rcases h : char12EvenC.conductor with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
      · rw [h] at hdvd; norm_num at hdvd
      · left; exact one_dvd 4
      · left; exact ⟨2, by norm_num⟩
      · right; exact ⟨2, by norm_num⟩
      · left; exact dvd_refl 4
      · rw [h] at hdvd; norm_num at hdvd
      · right; exact dvd_refl 6
      · rw [h] at hdvd; norm_num at hdvd
      · rw [h] at hdvd; norm_num at hdvd
      · rw [h] at hdvd; norm_num at hdvd
      · rw [h] at hdvd; norm_num at hdvd
      · rw [h] at hdvd; norm_num at hdvd
      · exact False.elim (hne (by linarith))
    rcases hc46 with h4 | h6
    · exact hkill 4 h4 ⟨5, -2, by norm_num⟩ h5
    · exact hkill 6 h6 ⟨-5, 3, by norm_num⟩ h7
  exact ⟨hprim, hq.inv, heven, hlift⟩

/-- **29th Unconditional Certified Siegel-Zero-Free Fundamental Discriminant (`d = +12`):**
    First composite non-prime-power fundamental discriminant certified via one-shot Tier-A+ Abel! -/
theorem certified_noSiegelZero_d12 :
    CertifiedNoSiegelZero 12 char12EvenC chi12Z := by
  have h12 := char12EvenC_primitive_and_lift
  refine cert_of_tierA_abel (by norm_num) h12.1 h12.2.1 h12.2.2.2 true
    ⟨fun _ => rfl, fun _ => h12.2.2.1⟩
    6 0 129925 129927 76966 76968 129925 129927 76822 76822 1 1972
    (by norm_num) (by norm_num) (by norm_num) rfl rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    [1, 0, 0, 0, -1, 0] [76966, 76966, 76966, 76966, 76822, 76822] rfl
    (fun i hi => by rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | linarith)
    rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

-- ============================================================================
-- SECTION 1: `d = +12` ZERO-BOX ONE-SHOT ALL-`n` DEGREE-2 TURÁN–JENSEN THEOREM
-- ============================================================================

/-- **Unconditional All-`n` Degree-2 Turán–Jensen Theorem for `L(s, χ_{+12})` (`d = +12`):** -/
theorem dirichlet_chi12_all_n_turan_and_deg2_jensen_hyperbolic (n : ℕ) :
    let γ := charPolyaJensenGamma 12 chi12Z .even0
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have h12c := certified_noSiegelZero_d12
  have h12p := char12EvenC_primitive_and_lift
  have hlift := h12c.2.2.2.1
  have hzeros : ∀ k : ℕ, k < 5 → k ≠ 3 → chi12Z ((k + 2 : ℕ) : ℤ) = 0 := fun k hk hne => by
    rcases k with _ | _ | _ | _ | _ | k <;> first | rfl | exact False.elim (hne rfl) | linarith
  have h1R_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries 12 chi12Z .even0 0 t := fun t ht => by
    have hx : (1 / 5 : ℝ) ≤ charXVar 12 t := by
      unfold charXVar
      have he : (4 / 5 : ℝ) ≤ Real.exp (2 * t) :=
        (by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))] : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ))).trans
          (Real.exp_le_exp.mpr (by linarith))
      nlinarith [Real.pi_gt_d4]
    have htail := char_tail_abs_le (by norm_num) hlift .even0 0 5 0 (B := 1) (xmin := 1 / 5)
      (ez0 := 1 / 5000) (q := 1 / 2) (by norm_num) zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun z hz => by simpa using polyaEPoly_abs_le_Bd 0 hz) (by unfold charAShift; norm_num)
      (exp_neg_le_of_pt5 (m := 6) (xN := 160000) (eHi := 20191) (by norm_num) rfl (by unfold charAShift; norm_num) (by norm_num))
      (exp_neg_le_of_pt5 (m := 1) (xN := 75000) (eHi := 47239) (by norm_num) rfl (by norm_num) (by norm_num)) ht hx
    dsimp only at htail; norm_num at htail
    rw [charRSeries_split_prefix (by norm_num) hlift .even0 0 5 ht]
    have hpre : (∑ k ∈ Finset.range 5, charRTerm 12 chi12Z .even0 0 k t) = charRTerm 12 chi12Z .even0 0 3 t := by
      rw [Finset.sum_eq_single 3]
      · intro k hk hne; unfold charRTerm; rw [hzeros k (Finset.mem_range.mp hk) hne]; simp
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by norm_num)))
    have h3 : |charRTerm 12 chi12Z .even0 0 3 t| ≤ 1 / 100 := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [show chi12Z ((3 + 2 : ℕ) : ℤ) = -1 from rfl]
      simp only [Int.cast_neg, Int.cast_one, pow_zero, mul_one, neg_mul, one_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_le_of_pt5 (m := 3) (xN := 160000) (eHi := 20191) (by norm_num) rfl (by unfold charAShift; nlinarith) (by norm_num)
    rw [hpre]
    have hR0 : |charRTerm 12 chi12Z .even0 0 3 t + ∑' m : ℕ, charRTerm 12 chi12Z .even0 0 (m + 5) t| ≤ 1 / 2 :=
      (abs_add_le _ _).trans (by linarith)
    linarith [(abs_le.mp hR0).1]
  have hmain : ∀ u : ℝ, 0 ≤ u → |charRSeries 12 chi12Z .even0 0 u| ≤ 1 ∧ |charRSeries 12 chi12Z .even0 1 u| ≤ 1 ∧
      -16 * charXVar 12 u + charLog1RDeriv4 12 chi12Z .even0 u ≤ 0 := fun u hu => by
    have hx : (31415 / 120000 : ℝ) ≤ charXVar 12 u := by
      unfold charXVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
    have hu_gt : -(1 / 10 : ℝ) < u := by linarith
    have ha5 : charAShift 5 = 48 := by unfold charAShift; norm_num
    have ha3 : charAShift 3 = 24 := by unfold charAShift; norm_num
    have ht := char_tail_5tuple_le (by norm_num) hlift .even0 5 (xmin := 31415 / 120000)
      (ez0 := 1 / 280000) (q := 41 / 100) (t0 := 1 / 10000) (t1 := 1 / 1000) (t2 := 1 / 50) (t3 := 1 / 2) (t4 := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha5]; norm_num)
      (exp_neg_le_of_pt5 (m := 8) (xN := 157075) (eHi := 20790) (by norm_num) rfl (by rw [ha5]; norm_num) (by norm_num))
      (exp_neg_le_of_pt5 (m := 1) (xN := 98171) (eHi := 37470) (by norm_num) rfl (by norm_num) (by norm_num))
      hu_gt hx
      (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
      (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
      (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
      (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
      (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
    have hres := charL4_nonpos_of_tail (by norm_num) hlift .even0 3 5 (by norm_num) hzeros rfl
      (xmin := 31415 / 120000) (e0 := 1 / 530) (by rw [ha3]; norm_num)
      (exp_neg_le_of_pt5 (m := 4) (xN := 157075) (eHi := 20790) (by norm_num) rfl (by rw [ha3]; norm_num) (by norm_num))
      hu_gt hx ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
      (by unfold charWeight; norm_num)
      (by dsimp only; unfold charWeight; rw [ha3]; norm_num)
    exact ⟨hres.1.trans (by unfold charWeight; norm_num), hres.2.1.trans (by unfold charWeight; rw [ha3]; norm_num), hres.2.2⟩
  exact char_all_n_turan_and_deg2_jensen_of_deriv4_nonpos (by norm_num) h12c.1 h12c.2.1 h12c.2.2.1 hlift
    (Or.inl ⟨rfl, h12p.2.2.1⟩) rfl h1R_pos (B := 1) zero_le_one
    (fun u hu => ⟨(hmain u hu).1, (hmain u hu).2.1⟩) (fun u hu => (hmain u hu).2.2) n

-- ============================================================================
-- SECTION 2: `d = -3` ALL-`n` DEGREE-2 TURÁN–JENSEN THEOREM (5 BOXES + TAIL)
-- ============================================================================

/-- **Unconditional All-`n` Degree-2 Turán–Jensen Theorem for `L(s, χ_{-3})` (`d = -3`):** -/
theorem dirichlet_chiNeg3_all_n_turan_and_deg2_jensen_hyperbolic (n : ℕ) :
    letI := fact_prime3
    let χZ : ℤ → ℤ := fun m => quadraticChar (ZMod 3) (m : ZMod 3)
    let γ := charPolyaJensenGamma 3 χZ .odd1
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have := fact_prime3
  have h3c := certified_tierA_seven_fundamental_discriminants.1
  have h3p := oddPrimeQuadCharC_primitive_and_lift 3 (by norm_num)
  set χZ : ℤ → ℤ := fun m => quadraticChar (ZMod 3) (m : ZMod 3)
  have hlift : IsRealCharLift 3 (oddPrimeQuadCharC 3) χZ := h3c.2.2.2.1
  have hχ1 : χZ 1 = 1 := by simp [χZ]
  have hχ2 : χZ ((0 + 2 : ℕ) : ℤ) = -1 := qchar_nonsq (p := 3) (by norm_num) (by norm_num) (by norm_num)
  have hχ3 : χZ ((1 + 2 : ℕ) : ℤ) = 0 := by
    change quadraticChar (ZMod 3) ((3 : ℕ) : ZMod 3) = 0; rw [ZMod.natCast_self, quadraticChar_zero]
  have hvals : ∀ i : ℕ, i < ([-1, 0] : List ℤ).length → χZ ((i + 2 : ℕ) : ℤ) = ([-1, 0] : List ℤ).getD i 0 := fun i hi => by
    simp only [List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | i; exact hχ2; exact hχ3; exfalso; linarith
  have ha0 : charAShift 0 = 3 := by unfold charAShift; norm_num
  have ha2 : charAShift 2 = 15 := by unfold charAShift; norm_num
  have hR01_all : ∀ t : ℝ, -(1 / 10 : ℝ) < t → |charRSeries 3 χZ .odd1 0 t| ≤ 1 / 2 ∧ |charRSeries 3 χZ .odd1 1 t| ≤ 2 := fun t ht => by
    have hx : (4 / 5 : ℝ) ≤ charXVar 3 t := by
      unfold charXVar
      have he : (4 / 5 : ℝ) ≤ Real.exp (2 * t) :=
        (by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))] : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ))).trans
          (Real.exp_le_exp.mpr (by linarith))
      nlinarith [Real.pi_gt_d4]
    have he0 : Real.exp (-(charAShift 0 * (4 / 5 : ℝ))) ≤ 1 / 10 :=
      exp_neg_le_of_pt5 (m := 2) (xN := 120000) (eHi := 30121) (by norm_num) rfl (by rw [ha0]; norm_num) (by norm_num)
    have hez2 : Real.exp (-(charAShift 2 * (4 / 5 : ℝ))) ≤ 1 / 100000 :=
      exp_neg_le_of_pt5 (m := 6) (xN := 200000) (eHi := 13535) (by norm_num) rfl (by rw [ha2]; norm_num) (by norm_num)
    have hq2 : Real.exp (-(((2 * 2 + 5 : ℕ) : ℝ) * (4 / 5 : ℝ) / 4)) ≤ 1 / 5 :=
      exp_neg_le_of_pt5 (m := 1) (xN := 180000) (eHi := 16531) (by norm_num) rfl (by norm_num) (by norm_num)
    have ht0 := char_tail_abs_le (by norm_num) hlift .odd1 0 2 0 (B := 1) (xmin := 4 / 5) (ez0 := 1 / 100000) (q := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z hz => by simpa using polyaEPoly_abs_le_Bd 0 hz)
      (by rw [ha2]; norm_num) hez2 hq2 ht hx
    have ht1 := char_tail_abs_le (by norm_num) hlift .odd1 1 2 1 (B := 2) (xmin := 4 / 5) (ez0 := 1 / 100000) (q := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z hz => by simpa using polyaEPoly_abs_le_Bd 1 hz)
      (by rw [ha2]; norm_num) hez2 hq2 ht hx
    have hpre : ∀ j : ℕ, (∑ k ∈ Finset.range 2, charRTerm 3 χZ .odd1 j k t) = charRTerm 3 χZ .odd1 j 0 t := fun j => by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h1 : charRTerm 3 χZ .odd1 j 1 t = 0 := by unfold charRTerm; rw [hχ3]; simp
      rw [h1, add_zero]
    have hz_ge : (12 / 5 : ℝ) ≤ charAShift 0 * charXVar 3 t := by rw [ha0]; linarith
    constructor
    · rw [charRSeries_split_prefix (by norm_num) hlift .odd1 0 2 ht, hpre 0]
      have h0 : |charRTerm 3 χZ .odd1 0 0 t| ≤ 2 * (1 / 10 : ℝ) := by
        unfold charRTerm charWeight; simp only [polyaEPoly]; rw [hχ2]
        have harg : ((-1 : ℤ) : ℝ) * ((0 + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ 0 * 1 * Real.exp (-(charAShift 0 * charXVar 3 t)) =
            -(2 * Real.exp (-(charAShift 0 * charXVar 3 t))) := by push_cast; ring
        rw [harg, abs_neg, abs_of_pos (by positivity)]
        have he : Real.exp (-(charAShift 0 * charXVar 3 t)) ≤ 1 / 10 :=
          (Real.exp_le_exp.mpr (by rw [ha0]; linarith)).trans he0
        linarith
      dsimp only at ht0; rw [ha2] at ht0; exact (abs_add_le _ _).trans (by norm_num at ht0; linarith)
    · rw [charRSeries_split_prefix (by norm_num) hlift .odd1 1 2 ht, hpre 1]
      have h1 : |charRTerm 3 χZ .odd1 1 0 t| ≤ 4 * ((12 / 5 : ℝ) * (1 / 10 : ℝ)) := by
        unfold charRTerm charWeight; simp only [polyaEPoly]; rw [hχ2]
        have harg : ((-1 : ℤ) : ℝ) * ((0 + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ 1 * (2 * (charAShift 0 * charXVar 3 t)) *
            Real.exp (-(charAShift 0 * charXVar 3 t)) =
            4 * ((charAShift 0 * charXVar 3 t) * Real.exp (-(charAShift 0 * charXVar 3 t))) := by push_cast; ring
        rw [harg, abs_of_pos (by positivity)]
        have hanti := pow_mul_exp_neg_antitone 1 (by norm_num : ((1 : ℕ) : ℝ) ≤ 12 / 5) hz_ge
        simp only [pow_one] at hanti
        have he0' : Real.exp (-(12 / 5 : ℝ)) ≤ 1 / 10 := by
          rw [ha0] at he0; convert he0 using 2; norm_num
        have hze := hanti.trans (mul_le_mul_of_nonneg_left he0' (by norm_num))
        linarith
      dsimp only at ht1; rw [ha2] at ht1; exact (abs_add_le _ _).trans (by norm_num at ht1; linarith)
  have hL4 : ∀ u : ℝ, 0 ≤ u → -16 * charXVar 3 u + charLog1RDeriv4 3 χZ .odd1 u ≤ 0 := fun u hu => by
    have hu_gt : -(1 / 10 : ℝ) < u := by linarith
    have hx_min : (104700 : ℝ) / 100000 ≤ charXVar 3 u := by
      unfold charXVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
    by_cases hle : charXVar 3 u ≤ (156000 : ℝ) / 100000
    · have ht := char_tail_5tuple_le (by norm_num) hlift .odd1 2 (xmin := 104700 / 100000)
        (ez0 := 1 / 6000000) (q := 1 / 10)
        (t0 := (10 : ℤ) / 100000) (t1 := (20 : ℤ) / 100000) (t2 := (200 : ℤ) / 100000)
        (t3 := (5000 : ℤ) / 100000) (t4 := (150000 : ℤ) / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha2]; norm_num)
        (exp_neg_le_of_pt5 (m := 10) (xN := 157050) (eHi := 20795) (by norm_num) rfl (by rw [ha2]; norm_num) (by norm_num))
        (exp_neg_le_of_pt5 (m := 2) (xN := 117787) (eHi := 30795) (by norm_num) rfl (by norm_num) (by norm_num))
        hu_gt hx_min
        (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
      exact charL4_nonpos_of_chain5 (by norm_num) hlift (Or.inl ⟨rfl, rfl⟩) [-1, 0] hvals
        10 20 200 5000 150000 hu_gt ht [104700, 118000, 135000, 149660, 150000, 156000]
        104700 156000 rfl rfl rfl hx_min hle
    · have hx_tail : (156 / 100 : ℝ) ≤ charXVar 3 u := by linarith
      have ht := char_tail_5tuple_le (by norm_num) hlift .odd1 2 (xmin := 156 / 100)
        (ez0 := 1 / 9000000000) (q := 1 / 30) (t0 := 1 / 1000000) (t1 := 1 / 10000) (t2 := 1 / 100) (t3 := 1 / 2) (t4 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha2]; norm_num)
        (exp_neg_le_of_pt5 (m := 15) (xN := 156000) (eHi := 21015) (by norm_num) rfl (by rw [ha2]; norm_num) (by norm_num))
        (exp_neg_le_of_pt5 (m := 2) (xN := 175500) (eHi := 17292) (by norm_num) rfl (by norm_num) (by norm_num))
        hu_gt hx_tail
        (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
      exact (charL4_nonpos_of_tail (by norm_num) hlift .odd1 0 2 (by norm_num)
        (fun k hk hne => by rcases k with _ | _ | k <;> first | exact False.elim (hne rfl) | exact hχ3 | linarith) hχ2
        (xmin := 156 / 100) (e0 := 1 / 107) (by rw [ha0]; norm_num)
        (exp_neg_le_of_pt5 (m := 3) (xN := 156000) (eHi := 21015) (by norm_num) rfl (by rw [ha0]; norm_num) (by norm_num))
        hu_gt hx_tail ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
        (by unfold charWeight; norm_num)
        (by dsimp only; unfold charWeight; rw [ha0]; norm_num)).2.2
  exact char_all_n_turan_and_deg2_jensen_of_deriv4_nonpos (by norm_num) h3c.1 h3c.2.1 h3c.2.2.1 hlift
    (Or.inr ⟨rfl, h3p.2.2.2.1 (by norm_num)⟩) hχ1 (fun t ht => by linarith [(abs_le.mp (hR01_all t ht).1).1])
    (B := 2) (by norm_num) (fun u hu => ⟨(hR01_all u (by linarith)).1.trans (by norm_num), (hR01_all u (by linarith)).2⟩) hL4 n

-- ============================================================================
-- SECTION 3: `d = +5` ALL-`n` DEGREE-2 TURÁN–JENSEN THEOREM (8+4 BOXES + TAIL)
-- ============================================================================

/-- **Unconditional All-`n` Degree-2 Turán–Jensen Theorem for `L(s, χ_{+5})` (`d = +5`):** -/
theorem dirichlet_chiPos5_all_n_turan_and_deg2_jensen_hyperbolic (n : ℕ) :
    letI := fact_prime5
    let χZ : ℤ → ℤ := fun m => quadraticChar (ZMod 5) (m : ZMod 5)
    let γ := charPolyaJensenGamma 5 χZ .even0
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have := fact_prime5
  have h5c := certified_tierA_seven_fundamental_discriminants.2.2.2.2.2.1
  have h5p := oddPrimeQuadCharC_primitive_and_lift 5 (by norm_num)
  set χZ : ℤ → ℤ := fun m => quadraticChar (ZMod 5) (m : ZMod 5)
  have hlift : IsRealCharLift 5 (oddPrimeQuadCharC 5) χZ := h5c.2.2.2.1
  have hχ1 : χZ 1 = 1 := by simp [χZ]
  have hχ2 : χZ ((0 + 2 : ℕ) : ℤ) = -1 := qchar_nonsq (p := 5) (by norm_num) (by norm_num) (by norm_num)
  have hχ3 : χZ ((1 + 2 : ℕ) : ℤ) = -1 := qchar_nonsq (p := 5) (by norm_num) (by norm_num) (by norm_num)
  have hχ4 : χZ ((2 + 2 : ℕ) : ℤ) = 1 := qchar_sq (p := 5) (a := 4) (x := 2) (by norm_num) (by norm_num)
  have hvalsA : ∀ i : ℕ, i < ([-1, -1, 1] : List ℤ).length → χZ ((i + 2 : ℕ) : ℤ) = ([-1, -1, 1] : List ℤ).getD i 0 := fun i hi => by
    simp only [List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i; exact hχ2; exact hχ3; exact hχ4; exfalso; linarith
  have hvalsB : ∀ i : ℕ, i < ([-1, -1] : List ℤ).length → χZ ((i + 2 : ℕ) : ℤ) = ([-1, -1] : List ℤ).getD i 0 := fun i hi => by
    simp only [List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | i; exact hχ2; exact hχ3; exfalso; linarith
  have ha0 : charAShift 0 = 3 := by unfold charAShift; norm_num
  have ha1 : charAShift 1 = 8 := by unfold charAShift; norm_num
  have ha2 : charAShift 2 = 15 := by unfold charAShift; norm_num
  have ha3 : charAShift 3 = 24 := by unfold charAShift; norm_num
  have hR01_all : ∀ t : ℝ, -(1 / 10 : ℝ) < t → |charRSeries 5 χZ .even0 0 t| ≤ 1 / 2 ∧ |charRSeries 5 χZ .even0 1 t| ≤ 2 := fun t ht => by
    have hx : (1 / 2 : ℝ) ≤ charXVar 5 t := by
      unfold charXVar
      have he : (4 / 5 : ℝ) ≤ Real.exp (2 * t) :=
        (by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))] : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ))).trans
          (Real.exp_le_exp.mpr (by linarith))
      nlinarith [Real.pi_gt_d4]
    have he0 : Real.exp (-(charAShift 0 * (1 / 2 : ℝ))) ≤ 1 / 4 :=
      exp_neg_le_of_pt5 (m := 1) (xN := 150000) (eHi := 22314) (by norm_num) rfl (by rw [ha0]; norm_num) (by norm_num)
    have he1 : Real.exp (-(charAShift 1 * (1 / 2 : ℝ))) ≤ 1 / 50 :=
      exp_neg_le_of_pt5 (m := 2) (xN := 200000) (eHi := 13535) (by norm_num) rfl (by rw [ha1]; norm_num) (by norm_num)
    have he2 : Real.exp (-(charAShift 2 * (1 / 2 : ℝ))) ≤ 1 / 1000 :=
      exp_neg_le_of_pt5 (m := 5) (xN := 150000) (eHi := 22314) (by norm_num) rfl (by rw [ha2]; norm_num) (by norm_num)
    have hez3 : Real.exp (-(charAShift 3 * (1 / 2 : ℝ))) ≤ 1 / 100000 :=
      exp_neg_le_of_pt5 (m := 6) (xN := 200000) (eHi := 13535) (by norm_num) rfl (by rw [ha3]; norm_num) (by norm_num)
    have hq3 : Real.exp (-(((2 * 3 + 5 : ℕ) : ℝ) * (1 / 2 : ℝ) / 4)) ≤ 1 / 3 :=
      exp_neg_le_of_pt5 (m := 1) (xN := 137500) (eHi := 25286) (by norm_num) rfl (by norm_num) (by norm_num)
    have ht0 := char_tail_abs_le (by norm_num) hlift .even0 0 3 0 (B := 1) (xmin := 1 / 2) (ez0 := 1 / 100000) (q := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z hz => by simpa using polyaEPoly_abs_le_Bd 0 hz)
      (by rw [ha3]; norm_num) hez3 hq3 ht hx
    have ht1 := char_tail_abs_le (by norm_num) hlift .even0 1 3 1 (B := 2) (xmin := 1 / 2) (ez0 := 1 / 100000) (q := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z hz => by simpa using polyaEPoly_abs_le_Bd 1 hz)
      (by rw [ha3]; norm_num) hez3 hq3 ht hx
    have habs := (isRealCharLift_props (by norm_num) hlift).2.2.1
    have hterm0 : ∀ k : ℕ, ∀ b : ℝ, Real.exp (-(charAShift k * (1 / 2 : ℝ))) ≤ b → |charRTerm 5 χZ .even0 0 k t| ≤ b := fun k b hb => by
      unfold charRTerm charWeight; simp only [polyaEPoly]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_one, abs_pow, abs_neg, abs_one, one_pow, mul_one, mul_one, mul_one, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-(charAShift k * charXVar 5 t)) ≤ b :=
        (Real.exp_le_exp.mpr (by nlinarith [(charAShift_props k).1])).trans hb
      have hχ := habs ((k + 2 : ℕ) : ℤ); nlinarith [Real.exp_pos (-(charAShift k * charXVar 5 t))]
    have hterm1 : ∀ k : ℕ, ∀ b : ℝ, ((1 : ℕ) : ℝ) ≤ charAShift k * (1 / 2 : ℝ) → Real.exp (-(charAShift k * (1 / 2 : ℝ))) ≤ b →
        |charRTerm 5 χZ .even0 1 k t| ≤ 2 * (charAShift k * (1 / 2 : ℝ)) * b := fun k b hz1 hb => by
      unfold charRTerm charWeight; simp only [polyaEPoly]
      have hpos2 : 0 < 2 * (charAShift k * charXVar 5 t) := by nlinarith [(charAShift_props k).1]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_one, abs_pow, abs_neg, abs_one, one_pow, mul_one, mul_one,
        abs_of_pos hpos2, abs_of_pos (Real.exp_pos _)]
      have hanti := pow_mul_exp_neg_antitone 1 hz1 (by nlinarith [(charAShift_props k).1] : charAShift k * (1 / 2 : ℝ) ≤ charAShift k * charXVar 5 t)
      simp only [pow_one] at hanti
      have hze := hanti.trans (mul_le_mul_of_nonneg_left hb (by push_cast at hz1; linarith))
      have hχ := habs ((k + 2 : ℕ) : ℤ)
      calc |((χZ ((k + 2 : ℕ) : ℤ) : ℤ) : ℝ)| * (2 * (charAShift k * charXVar 5 t)) * Real.exp (-(charAShift k * charXVar 5 t))
          ≤ 1 * (2 * (charAShift k * charXVar 5 t)) * Real.exp (-(charAShift k * charXVar 5 t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ hpos2.le) (Real.exp_pos _).le
        _ = 2 * ((charAShift k * charXVar 5 t) * Real.exp (-(charAShift k * charXVar 5 t))) := by ring
        _ ≤ 2 * (charAShift k * (1 / 2 : ℝ) * b) := mul_le_mul_of_nonneg_left hze (by norm_num)
        _ = 2 * (charAShift k * (1 / 2 : ℝ)) * b := by ring
    constructor
    · rw [charRSeries_split_prefix (by norm_num) hlift .even0 0 3 ht, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hterm0 0 (1 / 4) he0; have h1 := hterm0 1 (1 / 50) he1; have h2 := hterm0 2 (1 / 1000) he2
      dsimp only at ht0; rw [ha3] at ht0
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 h1)) h2)) ht0) |>.trans (by norm_num)
    · rw [charRSeries_split_prefix (by norm_num) hlift .even0 1 3 ht, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := hterm1 0 (1 / 4) (by rw [ha0]; norm_num) he0
      have h1 := hterm1 1 (1 / 50) (by rw [ha1]; norm_num) he1
      have h2 := hterm1 2 (1 / 1000) (by rw [ha2]; norm_num) he2
      rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2; dsimp only at ht1; rw [ha3] at ht1
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 h1)) h2)) ht1) |>.trans (by norm_num)
  have hL4 : ∀ u : ℝ, 0 ≤ u → -16 * charXVar 5 u + charLog1RDeriv4 5 χZ .even0 u ≤ 0 := fun u hu => by
    have hu_gt : -(1 / 10 : ℝ) < u := by linarith
    have hx_min : (62800 : ℝ) / 100000 ≤ charXVar 5 u := by
      unfold charXVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
    by_cases h1 : charXVar 5 u ≤ (105000 : ℝ) / 100000
    · have ht := char_tail_5tuple_le (by norm_num) hlift .even0 3 (xmin := 62800 / 100000)
        (ez0 := 1 / 3000000) (q := 1 / 5)
        (t0 := (10 : ℤ) / 100000) (t1 := (20 : ℤ) / 100000) (t2 := (100 : ℤ) / 100000)
        (t3 := (1500 : ℤ) / 100000) (t4 := (35000 : ℤ) / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha3]; norm_num)
        (exp_neg_le_of_pt5 (m := 10) (xN := 150720) (eHi := 22154) (by norm_num) rfl (by rw [ha3]; norm_num) (by norm_num))
        (exp_neg_le_of_pt5 (m := 1) (xN := 172700) (eHi := 17783) (by norm_num) rfl (by norm_num) (by norm_num))
        hu_gt hx_min
        (by simp only [charTailPref, charTailExp]; rw [ha3]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha3]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha3]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha3]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha3]; norm_num)
      exact charL4_nonpos_of_chain5 (by norm_num) hlift (Or.inr ⟨rfl, rfl⟩) [-1, -1, 1] hvalsA
        10 20 100 1500 35000 hu_gt ht [62800, 72000, 81250, 81500, 87000, 87340, 88330, 88670, 105000]
        62800 105000 rfl rfl rfl hx_min h1
    · have hx_b : (105000 : ℝ) / 100000 ≤ charXVar 5 u := le_of_not_ge h1
      by_cases h2 : charXVar 5 u ≤ (156000 : ℝ) / 100000
      · have ht := char_tail_5tuple_le (by norm_num) hlift .even0 2 (xmin := 105000 / 100000)
          (ez0 := 1 / 6000000) (q := 1 / 10)
          (t0 := (10 : ℤ) / 100000) (t1 := (20 : ℤ) / 100000) (t2 := (50 : ℤ) / 100000)
          (t3 := (800 : ℤ) / 100000) (t4 := (20000 : ℤ) / 100000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha2]; norm_num)
          (exp_neg_le_of_pt5 (m := 10) (xN := 157500) (eHi := 20702) (by norm_num) rfl (by rw [ha2]; norm_num) (by norm_num))
          (exp_neg_le_of_pt5 (m := 2) (xN := 118125) (eHi := 30692) (by norm_num) rfl (by norm_num) (by norm_num))
          hu_gt hx_b
          (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
          (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
          (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
          (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
          (by simp only [charTailPref, charTailExp]; rw [ha2]; norm_num)
        exact charL4_nonpos_of_chain5 (by norm_num) hlift (Or.inr ⟨rfl, rfl⟩) [-1, -1] hvalsB
          10 20 50 800 20000 hu_gt ht [105000, 128000, 149660, 150000, 156000]
          105000 156000 rfl rfl rfl hx_b h2
      · have hx_tail : (156 / 100 : ℝ) ≤ charXVar 5 u := by linarith
        have ht := char_tail_5tuple_le (by norm_num) hlift .even0 1 (xmin := 156 / 100)
          (ez0 := 1 / 260000) (q := 1 / 15) (t0 := 1 / 10000) (t1 := 1 / 1000) (t2 := 1 / 50) (t3 := 1 / 2) (t4 := 15)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha1]; norm_num)
          (exp_neg_le_of_pt5 (m := 8) (xN := 156000) (eHi := 21015) (by norm_num) rfl (by rw [ha1]; norm_num) (by norm_num))
          (exp_neg_le_of_pt5 (m := 2) (xN := 136500) (eHi := 25539) (by norm_num) rfl (by norm_num) (by norm_num))
          hu_gt hx_tail
          (by simp only [charTailPref, charTailExp]; rw [ha1]; norm_num)
          (by simp only [charTailPref, charTailExp]; rw [ha1]; norm_num)
          (by simp only [charTailPref, charTailExp]; rw [ha1]; norm_num)
          (by simp only [charTailPref, charTailExp]; rw [ha1]; norm_num)
          (by simp only [charTailPref, charTailExp]; rw [ha1]; norm_num)
        exact (charL4_nonpos_of_tail (by norm_num) hlift .even0 0 1 (by norm_num)
          (fun k hk hne => by rcases k with _ | k <;> first | exact False.elim (hne rfl) | linarith) hχ2
          (xmin := 156 / 100) (e0 := 1 / 107) (by rw [ha0]; norm_num)
          (exp_neg_le_of_pt5 (m := 3) (xN := 156000) (eHi := 21015) (by norm_num) rfl (by rw [ha0]; norm_num) (by norm_num))
          hu_gt hx_tail ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
          (by unfold charWeight; norm_num)
          (by dsimp only; unfold charWeight; rw [ha0]; norm_num)).2.2
  exact char_all_n_turan_and_deg2_jensen_of_deriv4_nonpos (by norm_num) h5c.1 h5c.2.1 h5c.2.2.1 hlift
    (Or.inl ⟨rfl, h5p.2.2.1 (by norm_num)⟩) hχ1 (fun t ht => by linarith [(abs_le.mp (hR01_all t ht).1).1])
    (B := 2) (by norm_num) (fun u hu => ⟨(hR01_all u (by linarith)).1.trans (by norm_num), (hR01_all u (by linarith)).2⟩) hL4 n

-- ============================================================================
-- SECTION 4: `d = +8` ALL-`n` DEGREE-2 TURÁN–JENSEN THEOREM (9 BOXES + TAIL)
-- ============================================================================

/-- **Unconditional All-`n` Degree-2 Turán–Jensen Theorem for `L(s, χ_{+8})` (`d = +8`):** -/
theorem dirichlet_chiPos8_all_n_turan_and_deg2_jensen_hyperbolic (n : ℕ) :
    let χZ : ℤ → ℤ := fun m => ZMod.χ₈ (m : ZMod 8)
    let γ := charPolyaJensenGamma 8 χZ .even0
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have h8c := certified_tierA_seven_fundamental_discriminants.2.2.2.2.2.2
  have h8p := char4_char8_primitive_and_lifts.2.1
  set χZ : ℤ → ℤ := fun m => ZMod.χ₈ (m : ZMod 8)
  have hlift : IsRealCharLift 8 char8EvenC χZ := h8c.2.2.2.1
  have hvals : ∀ i : ℕ, i < ([0, -1, 0, -1, 0] : List ℤ).length →
      χZ ((i + 2 : ℕ) : ℤ) = ([0, -1, 0, -1, 0] : List ℤ).getD i 0 := fun i hi => by
    simp only [List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | (exfalso; linarith)
  have ha1 : charAShift 1 = 8 := by unfold charAShift; norm_num
  have ha3 : charAShift 3 = 24 := by unfold charAShift; norm_num
  have ha4 : charAShift 4 = 35 := by unfold charAShift; norm_num
  have ha5 : charAShift 5 = 48 := by unfold charAShift; norm_num
  have hR01_all : ∀ t : ℝ, -(1 / 10 : ℝ) < t → |charRSeries 8 χZ .even0 0 t| ≤ 1 / 2 ∧ |charRSeries 8 χZ .even0 1 t| ≤ 2 := fun t ht => by
    have hx : (31 / 100 : ℝ) ≤ charXVar 8 t := by
      unfold charXVar
      have he : (4 / 5 : ℝ) ≤ Real.exp (2 * t) :=
        (by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))] : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ))).trans
          (Real.exp_le_exp.mpr (by linarith))
      nlinarith [Real.pi_gt_d4]
    have he1 : Real.exp (-(charAShift 1 * (31 / 100 : ℝ))) ≤ 1 / 10 :=
      exp_neg_le_of_pt5 (m := 2) (xN := 124000) (eHi := 28940) (by norm_num) rfl (by rw [ha1]; norm_num) (by norm_num)
    have he3 : Real.exp (-(charAShift 3 * (31 / 100 : ℝ))) ≤ 1 / 1000 :=
      exp_neg_le_of_pt5 (m := 6) (xN := 124000) (eHi := 28940) (by norm_num) rfl (by rw [ha3]; norm_num) (by norm_num)
    have hez4 : Real.exp (-(charAShift 4 * (31 / 100 : ℝ))) ≤ 1 / 40000 :=
      exp_neg_le_of_pt5 (m := 8) (xN := 135000) (eHi := 25925) (by norm_num) rfl (by rw [ha4]; norm_num) (by norm_num)
    have hq4 : Real.exp (-(((2 * 4 + 5 : ℕ) : ℝ) * (31 / 100 : ℝ) / 4)) ≤ 1 / 2 :=
      exp_neg_le_of_pt5 (m := 1) (xN := 100000) (eHi := 36789) (by norm_num) rfl (by norm_num) (by norm_num)
    have ht0 := char_tail_abs_le (by norm_num) hlift .even0 0 4 0 (B := 1) (xmin := 31 / 100) (ez0 := 1 / 40000) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z hz => by simpa using polyaEPoly_abs_le_Bd 0 hz)
      (by rw [ha4]; norm_num) hez4 hq4 ht hx
    have ht1 := char_tail_abs_le (by norm_num) hlift .even0 1 4 1 (B := 2) (xmin := 31 / 100) (ez0 := 1 / 40000) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z hz => by simpa using polyaEPoly_abs_le_Bd 1 hz)
      (by rw [ha4]; norm_num) hez4 hq4 ht hx
    have hpre : ∀ j : ℕ, (∑ k ∈ Finset.range 4, charRTerm 8 χZ .even0 j k t) =
        charRTerm 8 χZ .even0 j 1 t + charRTerm 8 χZ .even0 j 3 t := fun j => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : charRTerm 8 χZ .even0 j 0 t = 0 := by unfold charRTerm; rw [show χZ ((0 + 2 : ℕ) : ℤ) = 0 from rfl]; simp
      have h2 : charRTerm 8 χZ .even0 j 2 t = 0 := by unfold charRTerm; rw [show χZ ((2 + 2 : ℕ) : ℤ) = 0 from rfl]; simp
      rw [h0, h2]; ring
    have habs := (isRealCharLift_props (by norm_num) hlift).2.2.1
    have hterm0 : ∀ k : ℕ, ∀ b : ℝ, Real.exp (-(charAShift k * (31 / 100 : ℝ))) ≤ b → |charRTerm 8 χZ .even0 0 k t| ≤ b := fun k b hb => by
      unfold charRTerm charWeight; simp only [polyaEPoly]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_one, abs_pow, abs_neg, abs_one, one_pow, mul_one, mul_one, mul_one, abs_of_pos (Real.exp_pos _)]
      have hax : charAShift k * (31 / 100 : ℝ) ≤ charAShift k * charXVar 8 t :=
        mul_le_mul_of_nonneg_left hx (by linarith [(charAShift_props k).1])
      have he : Real.exp (-(charAShift k * charXVar 8 t)) ≤ b :=
        (Real.exp_le_exp.mpr (by linarith)).trans hb
      have hχ := habs ((k + 2 : ℕ) : ℤ)
      calc |((χZ ((k + 2 : ℕ) : ℤ) : ℤ) : ℝ)| * Real.exp (-(charAShift k * charXVar 8 t))
          ≤ 1 * Real.exp (-(charAShift k * charXVar 8 t)) := mul_le_mul_of_nonneg_right hχ (Real.exp_pos _).le
        _ ≤ b := by linarith
    have hterm1 : ∀ k : ℕ, ∀ b : ℝ, ((1 : ℕ) : ℝ) ≤ charAShift k * (31 / 100 : ℝ) → Real.exp (-(charAShift k * (31 / 100 : ℝ))) ≤ b →
        |charRTerm 8 χZ .even0 1 k t| ≤ 2 * (charAShift k * (31 / 100 : ℝ)) * b := fun k b hz1 hb => by
      unfold charRTerm charWeight; simp only [polyaEPoly]
      have hax : charAShift k * (31 / 100 : ℝ) ≤ charAShift k * charXVar 8 t :=
        mul_le_mul_of_nonneg_left hx (by linarith [(charAShift_props k).1])
      have hpos2 : 0 < 2 * (charAShift k * charXVar 8 t) := by push_cast at hz1; linarith
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_one, abs_pow, abs_neg, abs_one, one_pow, mul_one, mul_one,
        abs_of_pos hpos2, abs_of_pos (Real.exp_pos _)]
      have hanti := pow_mul_exp_neg_antitone 1 hz1 hax
      simp only [pow_one] at hanti
      have hze := hanti.trans (mul_le_mul_of_nonneg_left hb (by push_cast at hz1; linarith))
      have hχ := habs ((k + 2 : ℕ) : ℤ)
      calc |((χZ ((k + 2 : ℕ) : ℤ) : ℤ) : ℝ)| * (2 * (charAShift k * charXVar 8 t)) * Real.exp (-(charAShift k * charXVar 8 t))
          ≤ 1 * (2 * (charAShift k * charXVar 8 t)) * Real.exp (-(charAShift k * charXVar 8 t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ hpos2.le) (Real.exp_pos _).le
        _ = 2 * ((charAShift k * charXVar 8 t) * Real.exp (-(charAShift k * charXVar 8 t))) := by ring
        _ ≤ 2 * (charAShift k * (31 / 100 : ℝ) * b) := mul_le_mul_of_nonneg_left hze (by norm_num)
        _ = 2 * (charAShift k * (31 / 100 : ℝ)) * b := by ring
    constructor
    · rw [charRSeries_split_prefix (by norm_num) hlift .even0 0 4 ht, hpre 0]
      have h1 := hterm0 1 (1 / 10) he1; have h3 := hterm0 3 (1 / 1000) he3
      dsimp only at ht0; rw [ha4] at ht0
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h3)) ht0) |>.trans (by norm_num)
    · rw [charRSeries_split_prefix (by norm_num) hlift .even0 1 4 ht, hpre 1]
      have h1 := hterm1 1 (1 / 10) (by rw [ha1]; norm_num) he1
      have h3 := hterm1 3 (1 / 1000) (by rw [ha3]; norm_num) he3
      rw [ha1] at h1; rw [ha3] at h3; dsimp only at ht1; rw [ha4] at ht1
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h3)) ht1) |>.trans (by norm_num)
  have hL4 : ∀ u : ℝ, 0 ≤ u → -16 * charXVar 8 u + charLog1RDeriv4 8 χZ .even0 u ≤ 0 := fun u hu => by
    have hu_gt : -(1 / 10 : ℝ) < u := by linarith
    have hx_min : (39200 : ℝ) / 100000 ≤ charXVar 8 u := by
      unfold charXVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
    by_cases hle : charXVar 8 u ≤ (60000 : ℝ) / 100000
    · have ht := char_tail_5tuple_le (by norm_num) hlift .even0 5 (xmin := 39200 / 100000)
        (ez0 := 1 / 140000000) (q := 1 / 4)
        (t0 := (10 : ℤ) / 100000) (t1 := (20 : ℤ) / 100000) (t2 := (50 : ℤ) / 100000)
        (t3 := (200 : ℤ) / 100000) (t4 := (2500 : ℤ) / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha5]; norm_num)
        (exp_neg_le_of_pt5 (m := 12) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by rw [ha5]; norm_num) (by norm_num))
        (exp_neg_le_of_pt5 (m := 1) (xN := 147000) (eHi := 22994) (by norm_num) rfl (by norm_num) (by norm_num))
        hu_gt hx_min
        (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
      exact charL4_nonpos_of_chain5 (by norm_num) hlift (Or.inr ⟨rfl, rfl⟩) [0, -1, 0, -1, 0] hvals
        10 20 50 200 2500 hu_gt ht [39200, 40200, 41200, 42400, 44000, 46500, 50000, 56125, 56250, 60000]
        39200 60000 rfl rfl rfl hx_min hle
    · have hx_tail : (60 / 100 : ℝ) ≤ charXVar 8 u := by linarith
      have ht := char_tail_5tuple_le (by norm_num) hlift .even0 3 (xmin := 60 / 100)
        (ez0 := 1 / 1770000) (q := 1 / 5) (t0 := 1 / 100000) (t1 := 1 / 1000) (t2 := 1 / 50) (t3 := 1 / 2) (t4 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha3]; norm_num)
        (exp_neg_le_of_pt5 (m := 9) (xN := 160000) (eHi := 20191) (by norm_num) rfl (by rw [ha3]; norm_num) (by norm_num))
        (exp_neg_le_of_pt5 (m := 1) (xN := 165000) (eHi := 19206) (by norm_num) rfl (by norm_num) (by norm_num))
        hu_gt hx_tail
        (by simp only [charTailPref, charTailExp]; rw [ha3]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha3]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha3]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha3]; norm_num)
        (by simp only [charTailPref, charTailExp]; rw [ha3]; norm_num)
      exact (charL4_nonpos_of_tail (by norm_num) hlift .even0 1 3 (by norm_num)
        (fun k hk hne => by rcases k with _ | _ | _ | k <;> first | rfl | exact False.elim (hne rfl) | linarith) rfl
        (xmin := 60 / 100) (e0 := 1 / 120) (by rw [ha1]; norm_num)
        (exp_neg_le_of_pt5 (m := 3) (xN := 160000) (eHi := 20191) (by norm_num) rfl (by rw [ha1]; norm_num) (by norm_num))
        hu_gt hx_tail ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
        (by unfold charWeight; norm_num)
        (by dsimp only; unfold charWeight; rw [ha1]; norm_num)).2.2
  exact char_all_n_turan_and_deg2_jensen_of_deriv4_nonpos (by norm_num) h8c.1 h8c.2.1 h8c.2.2.1 hlift
    (Or.inl ⟨rfl, h8p.2.2.1⟩) rfl (fun t ht => by linarith [(abs_le.mp (hR01_all t ht).1).1])
    (B := 2) (by norm_num) (fun u hu => ⟨(hR01_all u (by linarith)).1.trans (by norm_num), (hR01_all u (by linarith)).2⟩) hL4 n

-- ============================================================================
-- SECTION 5: FORMAL COUNTEREXAMPLE GUARDRAIL `RH-GUARD-13` (`d = -8` AT `u = 0`)
-- ============================================================================

/-- **`RH-GUARD-13` (Formal Counterexample Guardrail: `Φ_{χ_{-8}}` is NOT Log-Concave at `u = 0`):**
    Because `χ_{-8}(3) = +1` (the first positive perturbation term at `n = 3` carries weight `3`),
    the second derivative `(log Φ_{χ_{-8}})''(0)` is STRICTLY POSITIVE (`≥ 0.85 > 0`), proving that
    no monotonicity-of-log-slope proof (`(log Φ)'''' ≤ 0`) can work for `d = -8`! -/
theorem rh_guard13_chiNeg8_not_logConcave_at_zero :
    let χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8)
    0 < iteratedDeriv 2 (fun u => Real.log (charPolyaKernel 8 χZ .odd1 u)) 0 := by
  dsimp only
  have h8c := certified_tierA_seven_fundamental_discriminants.2.2.2.1
  have h8p := char4_char8_primitive_and_lifts.2.2
  set χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8)
  have hlift : IsRealCharLift 8 char8OddC χZ := h8c.2.2.2.1
  have ha1 : charAShift 1 = 8 := by unfold charAShift; norm_num
  have ha3 : charAShift 3 = 24 := by unfold charAShift; norm_num
  have ha4 : charAShift 4 = 35 := by unfold charAShift; norm_num
  have ha5 : charAShift 5 = 48 := by unfold charAShift; norm_num
  have h1R_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries 8 χZ .odd1 0 t := fun t ht => by
    have hx : (31 / 100 : ℝ) ≤ charXVar 8 t := by
      unfold charXVar
      have he : (4 / 5 : ℝ) ≤ Real.exp (2 * t) :=
        (by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))] : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ))).trans
          (Real.exp_le_exp.mpr (by linarith))
      nlinarith [Real.pi_gt_d4]
    have ht0 := char_tail_abs_le (by norm_num) hlift .odd1 0 4 0 (B := 1) (xmin := 31 / 100) (ez0 := 1 / 40000) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z hz => by simpa using polyaEPoly_abs_le_Bd 0 hz)
      (by rw [ha4]; norm_num)
      (exp_neg_le_of_pt5 (m := 8) (xN := 135000) (eHi := 25925) (by norm_num) rfl (by rw [ha4]; norm_num) (by norm_num))
      (exp_neg_le_of_pt5 (m := 1) (xN := 100000) (eHi := 36789) (by norm_num) rfl (by norm_num) (by norm_num)) ht hx
    rw [charRSeries_split_prefix (by norm_num) hlift .odd1 0 4 ht, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : charRTerm 8 χZ .odd1 0 0 t = 0 := by unfold charRTerm; rw [show χZ ((0 + 2 : ℕ) : ℤ) = 0 from rfl]; simp
    have h2 : charRTerm 8 χZ .odd1 0 2 t = 0 := by unfold charRTerm; rw [show χZ ((2 + 2 : ℕ) : ℤ) = 0 from rfl]; simp
    have h1_nn : 0 ≤ charRTerm 8 χZ .odd1 0 1 t := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [show χZ ((1 + 2 : ℕ) : ℤ) = 1 from rfl]
      push_cast; positivity
    have h3_le : |charRTerm 8 χZ .odd1 0 3 t| ≤ 1 / 100 := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [show χZ ((3 + 2 : ℕ) : ℤ) = -1 from rfl]
      have harg : ((-1 : ℤ) : ℝ) * ((3 + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ 0 * 1 * Real.exp (-(charAShift 3 * charXVar 8 t)) =
          -(5 * Real.exp (-(charAShift 3 * charXVar 8 t))) := by push_cast; ring
      rw [harg, abs_neg, abs_of_pos (by positivity)]
      have he : Real.exp (-(charAShift 3 * charXVar 8 t)) ≤ 1 / 1000 :=
        exp_neg_le_of_pt5 (m := 6) (xN := 124000) (eHi := 28940) (by norm_num) rfl (by rw [ha3]; nlinarith) (by norm_num)
      linarith
    dsimp only at ht0; rw [ha4] at ht0
    have htb := (abs_le.mp ht0).1; have h3b := (abs_le.mp h3_le).1
    rw [h0, h2]; norm_num at htb; linarith
  have hchain := (hasDerivAt_log_charPolyaKernel_chain (by norm_num) h8c.1 h8c.2.1 h8c.2.2.1 hlift
    (Or.inr ⟨rfl, h8p.2.2.1⟩) rfl h1R_pos).1 0 (by norm_num)
  rw [hchain.2.2.2.2.1]
  have hx0 : charXVar 8 0 = Real.pi / 8 := by unfold charXVar; simp
  have hx0_ge : (392 / 1000 : ℝ) ≤ charXVar 8 0 := by rw [hx0]; linarith [Real.pi_gt_d4]
  have hpi_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hep_lo : (4320 / 100000 : ℝ) ≤ Real.exp (-Real.pi) :=
    exp_neg_ge_of_pt5 (m := 2) (xN := 157080) (eLo := 20787) (by norm_num) rfl (by linarith) (by norm_num)
  have hep_hi : Real.exp (-Real.pi) ≤ 4330 / 100000 :=
    exp_neg_le_of_pt5 (m := 2) (xN := 157075) (eHi := 20790) (by norm_num) rfl (by linarith) (by norm_num)
  have he3p_hi : Real.exp (-(3 * Real.pi)) ≤ 1 / 12000 := by
    have hpow : Real.exp (-(3 * Real.pi)) = (Real.exp (-Real.pi)) ^ 3 := by
      rw [show -(3 * Real.pi) = (3 : ℕ) * (-Real.pi) by push_cast; ring, Real.exp_natCast_mul]
    rw [hpow]; exact (pow_le_pow_left₀ (Real.exp_pos _).le hep_hi 3).trans (by norm_num)
  have htails := char_tail_5tuple_le (by norm_num) hlift .odd1 5 (xmin := 392 / 1000)
    (ez0 := 1 / 140000000) (q := 1 / 4) (t0 := 1 / 10000) (t1 := 1 / 1000) (t2 := 1 / 100) (t3 := 1) (t4 := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha5]; norm_num)
    (exp_neg_le_of_pt5 (m := 12) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by rw [ha5]; norm_num) (by norm_num))
    (exp_neg_le_of_pt5 (m := 1) (xN := 147000) (eHi := 22994) (by norm_num) rfl (by norm_num) (by norm_num))
    (by norm_num) hx0_ge
    (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
    (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
    (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
    (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
    (by simp only [charTailPref, charTailExp]; rw [ha5]; norm_num)
  have hsplit5 : ∀ j : ℕ, charRSeries 8 χZ .odd1 j 0 =
      charRTerm 8 χZ .odd1 j 1 0 + charRTerm 8 χZ .odd1 j 3 0 + ∑' m : ℕ, charRTerm 8 χZ .odd1 j (m + 5) 0 := fun j => by
    rw [charRSeries_split_prefix (by norm_num) hlift .odd1 j 5 (by norm_num)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : charRTerm 8 χZ .odd1 j 0 0 = 0 := by unfold charRTerm; rw [show χZ ((0 + 2 : ℕ) : ℤ) = 0 from rfl]; simp
    have h2 : charRTerm 8 χZ .odd1 j 2 0 = 0 := by unfold charRTerm; rw [show χZ ((2 + 2 : ℕ) : ℤ) = 0 from rfl]; simp
    have h4 : charRTerm 8 χZ .odd1 j 4 0 = 0 := by unfold charRTerm; rw [show χZ ((4 + 2 : ℕ) : ℤ) = 0 from rfl]; simp
    rw [h0, h2, h4]; ring
  have hz1 : charAShift 1 * charXVar 8 0 = Real.pi := by rw [ha1, hx0]; ring
  have hz3 : charAShift 3 * charXVar 8 0 = 3 * Real.pi := by rw [ha3, hx0]; ring
  have hR0_iv : (129 / 1000 : ℝ) ≤ charRSeries 8 χZ .odd1 0 0 ∧ charRSeries 8 χZ .odd1 0 0 ≤ 131 / 1000 := by
    rw [hsplit5 0]
    have ht1 : charRTerm 8 χZ .odd1 0 1 0 = 3 * Real.exp (-Real.pi) := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [hz1, show χZ ((1 + 2 : ℕ) : ℤ) = 1 from rfl]; push_cast; ring
    have ht3 : charRTerm 8 χZ .odd1 0 3 0 = -5 * Real.exp (-(3 * Real.pi)) := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [hz3, show χZ ((3 + 2 : ℕ) : ℤ) = -1 from rfl]; push_cast; ring
    have htb := abs_le.mp htails.1
    rw [ht1, ht3]; constructor <;> linarith [Real.exp_pos (-(3 * Real.pi))]
  have hR1_iv : -(82 / 100 : ℝ) ≤ charRSeries 8 χZ .odd1 1 0 ∧ charRSeries 8 χZ .odd1 1 0 ≤ 0 := by
    rw [hsplit5 1]
    have ht1 : charRTerm 8 χZ .odd1 1 1 0 = -6 * Real.pi * Real.exp (-Real.pi) := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [hz1, show χZ ((1 + 2 : ℕ) : ℤ) = 1 from rfl]; push_cast; ring
    have ht3 : charRTerm 8 χZ .odd1 1 3 0 = 30 * Real.pi * Real.exp (-(3 * Real.pi)) := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [hz3, show χZ ((3 + 2 : ℕ) : ℤ) = -1 from rfl]; push_cast; ring
    have htb := abs_le.mp htails.2.1
    rw [ht1, ht3]
    constructor <;> nlinarith [Real.exp_pos (-Real.pi), Real.exp_pos (-(3 * Real.pi))]
  have hR2_lo : (333 / 100 : ℝ) ≤ charRSeries 8 χZ .odd1 2 0 := by
    rw [hsplit5 2]
    have ht1 : charRTerm 8 χZ .odd1 2 1 0 = 3 * (4 * Real.pi ^ 2 - 4 * Real.pi) * Real.exp (-Real.pi) := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [hz1, show χZ ((1 + 2 : ℕ) : ℤ) = 1 from rfl]; push_cast; ring
    have ht3 : charRTerm 8 χZ .odd1 2 3 0 = -5 * (36 * Real.pi ^ 2 - 12 * Real.pi) * Real.exp (-(3 * Real.pi)) := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [hz3, show χZ ((3 + 2 : ℕ) : ℤ) = -1 from rfl]; push_cast; ring
    have htb := (abs_le.mp htails.2.2.1).1
    have h1 : (268 / 10 : ℝ) ≤ 4 * Real.pi ^ 2 - 4 * Real.pi := by nlinarith
    have h3 : 36 * Real.pi ^ 2 - 12 * Real.pi ≤ 320 := by nlinarith
    rw [ht1, ht3]; nlinarith [Real.exp_pos (-Real.pi), Real.exp_pos (-(3 * Real.pi))]
  have h1R_pos0 : (0 : ℝ) < 1 + charRSeries 8 χZ .odd1 0 0 := by linarith [hR0_iv.1]
  have hR1_sq : charRSeries 8 χZ .odd1 1 0 ^ 2 ≤ (82 / 100 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hR1_iv.1], by linarith [hR1_iv.2]⟩) 2
  have hnum : (3 : ℝ) ≤ charRSeries 8 χZ .odd1 2 0 * (1 + charRSeries 8 χZ .odd1 0 0) - charRSeries 8 χZ .odd1 1 0 ^ 2 := by
    have hmul : (333 / 100 : ℝ) * (1129 / 1000 : ℝ) ≤
        charRSeries 8 χZ .odd1 2 0 * (1 + charRSeries 8 χZ .odd1 0 0) :=
      mul_le_mul hR2_lo (by linarith [hR0_iv.1]) (by norm_num) (by linarith [hR2_lo])
    linarith [hmul, hR1_sq]
  have hden : (1 + charRSeries 8 χZ .odd1 0 0) ^ 2 ≤ (114 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ h1R_pos0.le (by linarith [hR0_iv.2]) 2
  have hfrac : (3 : ℝ) / (114 / 100 : ℝ) ^ 2 ≤
      (charRSeries 8 χZ .odd1 2 0 * (1 + charRSeries 8 χZ .odd1 0 0) - charRSeries 8 χZ .odd1 1 0 ^ 2) /
        (1 + charRSeries 8 χZ .odd1 0 0) ^ 2 :=
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h1R_pos0) hden).trans
      (div_le_div_of_nonneg_right hnum (sq_pos_of_pos h1R_pos0).le)
  rw [hx0]; linarith

end

#print axioms char12EvenC_primitive_and_lift
#print axioms certified_noSiegelZero_d12
#print axioms dirichlet_chi12_all_n_turan_and_deg2_jensen_hyperbolic
#print axioms dirichlet_chiNeg3_all_n_turan_and_deg2_jensen_hyperbolic
#print axioms dirichlet_chiPos5_all_n_turan_and_deg2_jensen_hyperbolic
#print axioms dirichlet_chiPos8_all_n_turan_and_deg2_jensen_hyperbolic
#print axioms rh_guard13_chiNeg8_not_logConcave_at_zero

end ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
