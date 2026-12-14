module

public import RiemannHypothesis.Research.TypedFPSKSchurContractionAndNewtonianTailBridge
public import RiemannHypothesis.Research.LemniscateSpineUnificationAndPrimeOuterVoidBridge
public import Goldbach.Research.PairedContinuation.FourQuadrantToroidalGridAndEightOctantFactorBridge
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LemniscateFourQuadFPSKAndDistributedDriftBridge

open Complex Matrix Set Real
open scoped BigOperators Matrix Classical
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge (inv3D)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourQuadrantToroidalGridAndEightOctantFactorBridge
  (FourQuadrantSignedGrid fourQuadRecon fourQuadFlip fourQuad_diagonal_bangZero_flip_involutive
   octantSignTriple octantParity octantXFlip evenParityOctants oddParityOctants
   octant_eight_v4_coset_partition eightOctant_real_vs_paired_imaginary_lift)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic (bangZeroOMCComplement)
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules (bangZeroCircleSwitch)
open ExactFlickerTheorem.RiemannHypothesis.Research.LemniscateSpineUnificationAndPrimeOuterVoidBridge
  (inv3D_C lemniscate_half1_inv3D_eq_half2_bangZeroCircleSwitch
   lemniscate_divisor_radius_monotone_lpf_to_sqrt lemniscate_prime_outer_lobe_void_iff)
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothInverseFlickerWeilDCACBridge (quadForm)
open ExactFlickerTheorem.RiemannHypothesis.Research.TypedFPSKSchurContractionAndNewtonianTailBridge
  (mkTypedFPSKRecord typedFPSKRecord_injective slot13_typedFPSK_separation_witnesses
   revMat bilateral_rho0_schur_ep_em_zero_leakage v4ConvOp v4Proj
   mod12_v4_four_channel_schur_projections whitened_contraction_quadForm_iff)

@[expose] public section

/-! # Run 25 (`26-M1a`) — Lemniscate `inv3D`, 4-Quadrant/8-Octant `FPSK`, `PhaseTwoSmooth` & Distributed Primorial Drift
Quarantined `ℝ`/`ℂ` bridge (`LAW-5`, `< 440`L, zero measure-theory imports):
1. `V3.1-RH-01`: Unifies `15-M5` (`inv3D` / `bangZeroCircleSwitch` outer-lobe prime void), `24-M5` (`FourQuadrantSignedGrid`
   carry-free `!0` reflection & 8-octant `V_4`), and `25-M1a` (`TypedFPSK`, `E_+ ⊕ E_-` & Mod-12 `V_4` zero-leakage Schur),
   plus `R36-GUARD-W1-01` pole-killed uniform margin vs. non-pole-killed `B_7` `E_+` decay;
2. Astra `PhaseTwoSmooth` promotion (`triprimeInnerPrimitive`, `triprime_inner_antiderivative`);
3. Growing & distributed primorial positive drift (`reset.md`: `primorialEulerDensity`, `primorialLogHarmonic`, disjoint additivity,
   factorial/telescoping lower bounds, `K`-block distributed reset drift positivity) & master bundle. -/

-- SECTION 1: `V3.1-RH-01` LEMNISCATE + 4-QUADRANT/8-OCTANT + `FPSK` & SCHUR

/-- Canonical lift of `(n / W, n % W)` into `FourQuadrantSignedGrid W` (`0 < W`). -/
def fourQuadOfNat (W n : ℕ) (hW : 0 < W) : FourQuadrantSignedGrid W :=
  ⟨(n / W : ℕ), (n % W : ℕ), Or.inr ⟨hW,
    Int.lt_of_lt_of_le (Int.neg_lt_neg (Int.natCast_pos.mpr hW)) (Int.natCast_nonneg (n % W)),
    Int.ofNat_lt.mpr (Nat.mod_lt n hW)⟩⟩

private lemma quadForm_zero_vec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : quadForm M (0 : Fin n → ℝ) = 0 := by
  simp [quadForm]

private lemma inv3D_C_normSq_pos_pair {R x y : ℝ} (hx : 0 < x) :
    Complex.normSq (bangZeroCircleSwitch R ⟨x, y⟩) = R ^ 4 / (x ^ 2 + y ^ 2) ∧
    Complex.normSq (inv3D_C (R ^ 2) ⟨x, y⟩) = R ^ 4 / (x ^ 2 + y ^ 2) := by
  have hz : (⟨x, y⟩ : ℂ) ≠ 0 := fun h => by
    have hre := congrArg Complex.re h; rw [Complex.zero_re] at hre; dsimp only at hre; linarith
  have hrad := lemniscate_half1_inv3D_eq_half2_bangZeroCircleSwitch.2.2.1 R hz
  have hns : Complex.normSq (⟨x, y⟩ : ℂ) = x ^ 2 + y ^ 2 := by rw [Complex.normSq_apply]; dsimp only; ring
  rw [hns] at hrad; exact ⟨hrad.1.trans hrad.2, hrad.2⟩

/-- **Unified `TypedFPSK` Zero-Collision, `24-M5` Carry-Free `!0` Reflection, 8-Octant `V_4` & `inv3D` Lemniscate Bridge:** -/
theorem lemniscate_fourQuad_typedFPSK_zeroCollision_zeroCarry_bridge {W d : ℕ} (hW : 1 ≤ W) :
    Function.Injective (mkTypedFPSKRecord W d) ∧
    (∀ n : ℕ, let r := mkTypedFPSKRecord W d n; let fq := fourQuadOfNat W n hW
      fq.t_wave = (r.t_wave : ℤ) ∧ fq.r_slot = (r.r_slot : ℤ) ∧ fourQuadRecon fq = (n : ℤ) ∧
      (fourQuadFlip fq).t_wave = -(r.t_wave : ℤ) ∧ (fourQuadFlip fq).r_slot = -(r.r_slot : ℤ) ∧
      fourQuadRecon (fourQuadFlip fq) = -(n : ℤ) ∧ fourQuadRecon (fourQuadFlip fq) = bangZeroOMCComplement (n : ℤ) ∧
      fourQuadFlip (fourQuadFlip fq) = fq) ∧
    (∀ {n d₁ : ℕ} (Rsq : ℚ) (R : ℝ), 0 < n → 0 < d₁ → d₁ ∣ n → let u : ℕ := n / d₁
      (octantParity (octantSignTriple (n : ℤ) (d₁ : ℤ) (u : ℤ)) = 1 ∧
        octantSignTriple (n : ℤ) (d₁ : ℤ) (u : ℤ) ∈ evenParityOctants) ∧
      (octantParity (octantSignTriple (-(n : ℤ)) (d₁ : ℤ) (u : ℤ)) = -1 ∧
        octantXFlip (octantSignTriple (n : ℤ) (d₁ : ℤ) (u : ℤ)) ∈ oddParityOctants) ∧
      bangZeroCircleSwitch R ⟨(d₁ : ℝ), (u : ℝ)⟩ = -star (inv3D_C (R ^ 2) ⟨(d₁ : ℝ), (u : ℝ)⟩) ∧
      let (X, Y, _) := inv3D Rsq ((d₁ : ℚ), (u : ℚ), 0); (X ^ 2 + Y ^ 2) ^ 2 = (Rsq ^ 2 / (n : ℚ)) * X * Y) := by
  refine ⟨(typedFPSKRecord_injective hW).1, fun n => ?_, fun {n d₁} Rsq R hn hd₁ hdvd => ?_⟩
  · have hrec : fourQuadRecon (fourQuadOfNat W n hW) = (n : ℤ) := by
      unfold fourQuadRecon fourQuadOfNat; dsimp only; exact_mod_cast Nat.div_add_mod n W
    have hfl := fourQuad_diagonal_bangZero_flip_involutive (fourQuadOfNat W n hW)
    exact ⟨rfl, rfl, hrec, hfl.2.1, hfl.2.2.1, by rw [hfl.2.2.2.1, hrec], by rw [hfl.2.2.2.2.1, hrec], hfl.1⟩
  · set u : ℕ := n / d₁; have hdu : d₁ * u = n := Nat.mul_div_cancel' hdvd
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hdu; linarith
    have h8 := eightOctant_real_vs_paired_imaginary_lift (Nat.cast_ne_zero.mpr (by linarith : n ≠ 0))
      (Nat.cast_ne_zero.mpr (by linarith : d₁ ≠ 0)) (Nat.cast_ne_zero.mpr (by linarith : u ≠ 0))
    have hev := h8.2.2.1 (by exact_mod_cast hdu.symm : (n : ℤ) = (d₁ : ℤ) * (u : ℤ))
    have hlem := lemniscate_half1_inv3D_eq_half2_bangZeroCircleSwitch
    exact ⟨hev, ⟨by rw [h8.2.2.2.2.2.2.1, hev.1], (octant_eight_v4_coset_partition.2.2.2.2.2.2.2.1 _ hev.2).2⟩,
      hlem.2.1 R _, hlem.2.2.2.2 Rsq (n : ℚ) (d₁ : ℚ) (u : ℚ) (Nat.cast_ne_zero.mpr (by linarith)) (by exact_mod_cast hdu)⟩

/-- **Outer-Lobe Prime-Void Equivalence, 8-Octant Prime-Wall Lock, Square-Tip Bound & Slot-13 Witness Separation:** -/
theorem lemniscate_outerLobe_primeVoid_and_eightOctant_factor_bridge {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) :
    (Nat.Prime N ↔ (N.divisors.filter (fun (d : ℕ) =>
      R ^ 4 / (1 + (N : ℝ) ^ 2) < R ^ 4 / ((d : ℝ) ^ 2 + ((N / d : ℕ) : ℝ) ^ 2))) = ∅) ∧
    (Nat.Prime N → ∀ Y Z : ℤ, Y ≠ 0 → Z ≠ 0 → (N : ℤ) = Y * Z → Y = 1 ∨ Y = -1 ∨ Z = 1 ∨ Z = -1) ∧
    (¬ Nat.Prime N →
      Complex.normSq (bangZeroCircleSwitch R ⟨1, (N : ℝ)⟩) <
        Complex.normSq (bangZeroCircleSwitch R ⟨(N.minFac : ℝ), ((N / N.minFac : ℕ) : ℝ)⟩) ∧
      Complex.normSq (inv3D_C (R ^ 2) ⟨(N.minFac : ℝ), ((N / N.minFac : ℕ) : ℝ)⟩) ≤ R ^ 4 / (2 * (N : ℝ))) ∧
    ((mkTypedFPSKRecord 30 7 43).r_slot = 13 ∧ (mkTypedFPSKRecord 30 7 43).base_p = 43 ∧
      ((43 : ℕ).divisors.filter (fun (d : ℕ) =>
        R ^ 4 / (1 + (43 : ℝ) ^ 2) < R ^ 4 / ((d : ℝ) ^ 2 + ((43 / d : ℕ) : ℝ) ^ 2))) = ∅ ∧
      (mkTypedFPSKRecord 30 7 133).base_p = 7 ∧ Complex.normSq (inv3D_C (R ^ 2) ⟨1, (133 : ℝ)⟩) <
        Complex.normSq (inv3D_C (R ^ 2) ⟨((133 : ℕ).minFac : ℝ), ((133 / (133 : ℕ).minFac : ℕ) : ℝ)⟩) ∧
      (mkTypedFPSKRecord 30 7 343).base_p = 7 ∧ Complex.normSq (inv3D_C (R ^ 2) ⟨1, (343 : ℝ)⟩) <
        Complex.normSq (inv3D_C (R ^ 2) ⟨((343 : ℕ).minFac : ℝ), ((343 / (343 : ℕ).minFac : ℕ) : ℝ)⟩) ∧
      (mkTypedFPSKRecord 30 7 49).base_p = 7 ∧ Complex.normSq (inv3D_C (R ^ 2) ⟨1, (49 : ℝ)⟩) <
        Complex.normSq (inv3D_C (R ^ 2) ⟨((49 : ℕ).minFac : ℝ), ((49 / (49 : ℕ).minFac : ℕ) : ℝ)⟩)) := by
  have hv := lemniscate_prime_outer_lobe_void_iff hN hR
  have hwall : Nat.Prime N → ∀ Y Z : ℤ, Y ≠ 0 → Z ≠ 0 → (N : ℤ) = Y * Z → Y = 1 ∨ Y = -1 ∨ Z = 1 ∨ Z = -1 :=
    fun hp Y Z hY hZ hmul => (eightOctant_real_vs_paired_imaginary_lift (Nat.cast_ne_zero.mpr (by linarith)) hY hZ).2.2.2.2.1
      hmul (by simpa [Int.natAbs_natCast] using hp)
  have hcomp : ¬ Nat.Prime N →
      Complex.normSq (bangZeroCircleSwitch R ⟨1, (N : ℝ)⟩) <
        Complex.normSq (bangZeroCircleSwitch R ⟨(N.minFac : ℝ), ((N / N.minFac : ℕ) : ℝ)⟩) ∧
      Complex.normSq (inv3D_C (R ^ 2) ⟨(N.minFac : ℝ), ((N / N.minFac : ℕ) : ℝ)⟩) ≤ R ^ 4 / (2 * (N : ℝ)) := fun hnp => by
    have hc := hv.2.2 hnp; have hd_pos : (0 : ℝ) < (N.minFac : ℝ) := by exact_mod_cast Nat.minFac_pos N
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hns1 := inv3D_C_normSq_pos_pair (R := R) (x := 1) (y := (N : ℝ)) zero_lt_one
    have hns2 := inv3D_C_normSq_pos_pair (R := R) (x := (N.minFac : ℝ)) (y := ((N / N.minFac : ℕ) : ℝ)) hd_pos
    have hdiv_eq : ((N / N.minFac : ℕ) : ℝ) = (N : ℝ) / (N.minFac : ℝ) := eq_div_of_mul_eq hd_pos.ne' (by
      have hmul : (N.minFac : ℝ) * ((N / N.minFac : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.minFac_dvd N)
      linarith)
    have htip := (lemniscate_divisor_radius_monotone_lpf_to_sqrt hR (N := (N : ℝ)) (by linarith)
      (d₁ := 1 / 2) (d₂ := 1) (by norm_num) (by norm_num) (by linarith)).2.1 (N.minFac : ℝ) hd_pos
    exact ⟨by rw [hns1.1, hns2.1, ← hns1.2, ← hns2.2]; exact hc.2.2, by rw [hns2.2, hdiv_eq]; exact htip⟩
  have hs13 := slot13_typedFPSK_separation_witnesses
  exact ⟨hv.2.1, hwall, hcomp,
    ⟨hs13.2.1.1, hs13.2.2.1.2.2.2.1, (lemniscate_prime_outer_lobe_void_iff (by norm_num : 2 ≤ 43) hR).2.1.mp (by norm_num),
     hs13.2.2.2.1.2.2.2.1, ((lemniscate_prime_outer_lobe_void_iff (by norm_num : 2 ≤ 133) hR).2.2 (by norm_num)).2.2,
     hs13.2.2.2.2.1.2.2.2.1, ((lemniscate_prime_outer_lobe_void_iff (by norm_num : 2 ≤ 343) hR).2.2 (by norm_num)).2.2,
     hs13.2.2.2.2.2.2.2.2.1, ((lemniscate_prime_outer_lobe_void_iff (by norm_num : 2 ≤ 49) hR).2.2 (by norm_num)).2.2⟩⟩

/-- **Unified `!0` Reflection, `E_+ ⊕ E_-` & Mod-12 `V_4` Zero-Leakage Schur & Block-to-Full Whitened Contraction Lift:** -/
theorem lemniscate_fourQuad_schur_zeroLeakage_bridge
    {n m : ℕ} (D R J : Matrix (Fin n) (Fin n) ℝ) (B : Fin 4 → Matrix (Fin m) (Fin m) ℝ)
    (hDT : Dᵀ = D) (hRT : Rᵀ = R) (hJ2 : J * J = 1) (hJT : Jᵀ = J) (hJD : J * D = D * J) (hJR : J * R = R * J) :
    ((revMat n)ᵀ = revMat n ∧ revMat n * revMat n = 1) ∧
    (∀ {A : ℕ} (c : FourQuadrantSignedGrid A), fourQuadFlip (fourQuadFlip c) = c ∧ fourQuadRecon (fourQuadFlip c) = -fourQuadRecon c) ∧
    (∀ v : Fin 4 × Fin m → ℝ, (∑ α : Fin 4, v4Proj α v) = v ∧
      dotProduct v ((v4ConvOp B) *ᵥ v) = ∑ α : Fin 4, dotProduct (v4Proj α v) ((v4ConvOp B) *ᵥ (v4Proj α v))) ∧
    (∀ α β : Fin 4, α ≠ β → ∀ u w : Fin 4 × Fin m → ℝ, dotProduct (v4Proj α u) ((v4ConvOp B) *ᵥ (v4Proj β w)) = 0) ∧
    ((∀ vp : Fin n → ℝ, vp ≠ 0 → J *ᵥ vp = vp → 0 < quadForm D vp ∧ |quadForm R vp| < quadForm D vp) →
     (∀ vm : Fin n → ℝ, vm ≠ 0 → J *ᵥ vm = -vm → 0 < quadForm D vm ∧ |quadForm R vm| < quadForm D vm) →
      ∀ v : Fin n → ℝ, v ≠ 0 →
        0 < quadForm D v ∧ 0 < quadForm (D + R) v ∧ quadForm (D + R) v < 2 * quadForm D v ∧ |quadForm R v / quadForm D v| < 1) := by
  have hDsch := bilateral_rho0_schur_ep_em_zero_leakage D J hDT hJ2 hJT hJD
  have hRsch := bilateral_rho0_schur_ep_em_zero_leakage R J hRT hJ2 hJT hJR
  have hv4 := mod12_v4_four_channel_schur_projections B
  refine ⟨hDsch.1, fun c => ⟨(fourQuad_diagonal_bangZero_flip_involutive c).1, (fourQuad_diagonal_bangZero_flip_involutive c).2.2.2.1⟩,
    fun v => ⟨hv4.2.1 v, hv4.2.2.2.2.1 v⟩, fun α β hne u w => (hv4.2.2.2.1 α β hne u w).2, fun hp hm v hv => ?_⟩
  obtain ⟨hsum, hJp, hJm, hDq⟩ := hDsch.2.2.1 v; have hRq := (hRsch.2.2.1 v).2.2.2
  set vp := (1 / 2 : ℝ) • (v + J *ᵥ v); set vm := (1 / 2 : ℝ) • (v - J *ᵥ v)
  have hDpos : 0 < quadForm D v ∧ |quadForm R v| < quadForm D v := by
    by_cases hp0 : vp = 0
    · have hm0 : vm ≠ 0 := fun h => hv (by rw [hsum, hp0, h, add_zero])
      rw [hDq, hRq, hp0, quadForm_zero_vec, quadForm_zero_vec, zero_add, zero_add]; exact hm vm hm0 hJm
    · by_cases hm0 : vm = 0
      · rw [hDq, hRq, hm0, quadForm_zero_vec, quadForm_zero_vec, add_zero, add_zero]; exact hp vp hp0 hJp
      · obtain ⟨hDp, hRp⟩ := hp vp hp0 hJp; obtain ⟨hDm, hRm⟩ := hm vm hm0 hJm
        exact ⟨by rw [hDq]; linarith, by rw [hDq, hRq]; exact lt_of_le_of_lt (abs_add_le _ _) (add_lt_add hRp hRm)⟩
  have hwc := whitened_contraction_quadForm_iff D R v hDpos.1; have htwo := hwc.1.mpr hDpos.2
  exact ⟨hDpos.1, htwo.1, htwo.2, hwc.2.mp hDpos.2⟩

/-- **`R36-GUARD-W1-01` Separation (Pole-Killed Uniform Margin vs. Positive-but-Decaying `B_7` `E_+` Rayleigh Sequence):** -/
theorem r36_guard_w1_01_poleKilled_uniform_vs_b7_decay_separation :
    (∀ (w_B g0 c_FK tau_kor p gm : ℕ → ℝ) (c₀ : ℝ), 0 < c₀ →
      (∀ k, 0 < w_B k ∧ 0 < g0 k ∧ c₀ ≤ c_FK k ∧ c_FK k < tau_kor k ∧ 0 ≤ p k ∧ 0 ≤ gm k) →
      (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, w_B k / g0 k < ε) →
      (∀ k : ℕ, 0 < w_B k / (tau_kor k * g0 k + p k + gm k) ∧
        w_B k / (tau_kor k * g0 k + p k + gm k) < w_B k / (c_FK k * g0 k + p k + gm k)) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ w_B k / g0 k) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ w_B k / (c_FK k * g0 k + p k + gm k)) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ w_B k / (tau_kor k * g0 k + p k + gm k))) ∧
    (∀ c_A : ℝ, 0 < c_A →
      let rayleigh_A : ℕ → ℝ := fun _ => c_A; let rayleigh_B : ℕ → ℝ := fun k => 1 / ((k + 1 : ℕ) : ℝ)
      let c_FK : ℕ → ℝ := fun _ => (1 / 2 : ℝ); let tau_kor : ℕ → ℝ := fun _ => (1 : ℝ)
      (∀ k : ℕ, 0 < c_A ∧ c_A ≤ rayleigh_A k) ∧ (∀ k : ℕ, 0 < c_FK k ∧ c_FK k < tau_kor k) ∧
      (∀ k : ℕ, 0 < rayleigh_B k ∧ rayleigh_B (k + 1) < rayleigh_B k) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ rayleigh_B k) ∧ (∃ k : ℕ, rayleigh_B k < c_A)) := by
  refine ⟨fun w_B g0 c_FK tau_kor p gm c₀ hc₀ hall hdec => ?_, fun c_A hcA => ?_⟩
  · have hpos_lt : ∀ k : ℕ, 0 < w_B k / (tau_kor k * g0 k + p k + gm k) ∧
        w_B k / (tau_kor k * g0 k + p k + gm k) < w_B k / (c_FK k * g0 k + p k + gm k) := fun k => by
      obtain ⟨hw, hg, hcf, htk, hp, hgm⟩ := hall k
      have hd1 : 0 < c_FK k * g0 k + p k + gm k := by nlinarith
      have hlt : c_FK k * g0 k + p k + gm k < tau_kor k * g0 k + p k + gm k := by nlinarith
      exact ⟨div_pos hw (lt_trans hd1 hlt), div_lt_div_of_pos_left hw hd1 hlt⟩
    have hno_g0 : ¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ w_B k / g0 k := by
      rintro ⟨c, hc, hbd⟩; obtain ⟨k, hk⟩ := hdec c hc; linarith [hbd k]
    have hno_fk : ¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ w_B k / (c_FK k * g0 k + p k + gm k) := by
      rintro ⟨c, hc, hbd⟩; obtain ⟨k, hk⟩ := hdec (c * c₀) (mul_pos hc hc₀); obtain ⟨hw, hg, hcf, _, hp, hgm⟩ := hall k
      have hstep : w_B k / (c_FK k * g0 k + p k + gm k) ≤ (w_B k / g0 k) / c₀ := by
        rw [div_div, mul_comm (g0 k) c₀]; exact div_le_div_of_nonneg_left hw.le (mul_pos hc₀ hg) (by nlinarith)
      have hlt_c : (w_B k / g0 k) / c₀ < c := (div_lt_iff₀ hc₀).mpr hk; linarith [hbd k]
    exact ⟨hpos_lt, hno_g0, hno_fk, fun ⟨c, hc, hbd⟩ => hno_fk ⟨c, hc, fun k => le_trans (hbd k) (hpos_lt k).2.le⟩⟩
  · dsimp only
    have hinv_small : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) < ε := fun ε hε => by
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hk1 : 1 / ε < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact ⟨k, (div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))).mpr (by linarith [(div_lt_iff₀ hε).mp hk1])⟩
    refine ⟨fun _ => ⟨hcA, le_rfl⟩, fun _ => ⟨by norm_num, by norm_num⟩, fun k => ?_,
      fun ⟨c, hc, hbd⟩ => by obtain ⟨k, hk⟩ := hinv_small c hc; linarith [hbd k], hinv_small c_A hcA⟩
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    exact ⟨one_div_pos.mpr hk1, one_div_lt_one_div_of_lt hk1 (by push_cast; linarith)⟩

-- SECTION 2: ASTRA `PhaseTwoSmooth` PROMOTION (ZERO MEASURE-THEORY IMPORTS)

/-- Smooth ordered-pair primitive for the triprime inner factor integral (`PhaseTwoSmooth`). -/
noncomputable def triprimeInnerPrimitive (s t : ℝ) : ℝ := (Real.log t - Real.log (2 - s - t)) / (2 - s)

/-- **Astra `PhaseTwoSmooth` Antiderivative & Midpoint Collapse (Zero Measure-Theory Imports):** -/
theorem triprime_inner_antiderivative {s : ℝ} (hs : 0 < s) (hroof : s < 2 / 3) :
    (∀ t : ℝ, 0 < t → t < 2 - s → HasDerivAt (triprimeInnerPrimitive s) (1 / (t * (2 - s - t))) t) ∧
    triprimeInnerPrimitive s ((2 - s) / 2) - triprimeInnerPrimitive s s = Real.log ((2 - 2 * s) / s) / (2 - s) := by
  have hs' : 0 < 2 - s := by linarith
  refine ⟨fun t ht clip => ?_, ?_⟩
  · have pos : 0 < 2 - s - t := by linarith
    have inner : HasDerivAt (fun x : ℝ => 2 - s - x) (-1) t := by convert (hasDerivAt_id' t).const_sub (2 - s) using 1
    convert ((Real.hasDerivAt_log ht.ne').sub (inner.log pos.ne')).div_const (2 - s) using 1
    · funext x; rfl
    · field_simp [ht.ne', pos.ne', hs'.ne']; ring
  · unfold triprimeInnerPrimitive
    rw [show 2 - s - (2 - s) / 2 = (2 - s) / 2 by ring, sub_self, zero_div, zero_sub,
      show 2 - s - s = 2 - 2 * s by ring, Real.log_div (by linarith : 2 - 2 * s ≠ 0) hs.ne']; ring

-- SECTION 3: GROWING & DISTRIBUTED PRIMORIAL POSITIVE DRIFT (`reset.md`)

/-- Primorial Euler coprime density `∏_{p ∈ S} (1 - 1 / p)`. -/
noncomputable def primorialEulerDensity (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))

/-- Primorial log-harmonic drift weight `h(S) = ∑_{p ∈ S} (p * log p) / (p - 1)`. -/
noncomputable def primorialLogHarmonic (S : Finset ℕ) : ℝ := ∑ p ∈ S, ((p : ℝ) * Real.log (p : ℝ)) / ((p : ℝ) - 1)

private lemma log_harmonic_term_split {p : ℕ} (hp : 2 ≤ p) :
    ((p : ℝ) * Real.log (p : ℝ)) / ((p : ℝ) - 1) = Real.log (p : ℝ) + Real.log (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by have hp2 : (2 : ℝ) ≤ (p : ℝ) := (by exact_mod_cast hp); linarith
  field_simp [hp1]; ring

private lemma log_harmonic_term_pos {p : ℕ} (hp : 2 ≤ p) : 0 < ((p : ℝ) * Real.log (p : ℝ)) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  exact div_pos (mul_pos (by linarith) (Real.log_pos (by linarith))) (by linarith)

private lemma fin_prod_le_prod : ∀ {k : ℕ} {f g : Fin k → ℝ},
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) → ∏ i : Fin k, f i ≤ ∏ i : Fin k, g i
  | 0, _, _, _, _ => by simp
  | _ + 1, _, _, hf, hfg => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    exact mul_le_mul (fin_prod_le_prod (fun i => hf i.castSucc) (fun i => hfg i.castSucc))
      (hfg (Fin.last _)) (hf (Fin.last _)) (Finset.prod_nonneg fun i _ => le_trans (hf i.castSucc) (hfg i.castSucc))

private lemma prod_one_sub_inv_add_two : ∀ k : ℕ, ∏ i : Fin k, (1 - 1 / ((i.val + 2 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [prod_one_sub_inv_add_two k]
    have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at h1 h2 ⊢; field_simp [h1, h2]; ring

private lemma prod_add_two_eq_succ_factorial : ∀ k : ℕ, ∏ i : Fin k, ((i.val + 2 : ℕ) : ℝ) = ((k + 1).factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_add_two_eq_succ_factorial k, Nat.factorial_succ (k + 1)]; push_cast; ring

/-- **Primorial Log-Harmonic Split (`h(S) = log(∏ S) + ∑ log p / (p - 1) ≥ log(∏ S)`):** -/
theorem primorialLogHarmonic_eq_log_prod_add (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    primorialLogHarmonic S = Real.log (∏ p ∈ S, (p : ℝ)) + ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1) ∧
    Real.log (∏ p ∈ S, (p : ℝ)) ≤ primorialLogHarmonic S := by
  have hsplit : primorialLogHarmonic S = (∑ p ∈ S, Real.log (p : ℝ)) + ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    unfold primorialLogHarmonic; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => log_harmonic_term_split (hS p hp)
  have hlog : Real.log (∏ p ∈ S, (p : ℝ)) = ∑ p ∈ S, Real.log (p : ℝ) :=
    Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (by linarith [hS p hp])
  have hrem_nn : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1) := Finset.sum_nonneg fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  rw [hsplit, hlog]; exact ⟨rfl, le_add_of_nonneg_right hrem_nn⟩

/-- **Disjoint Binary & Block-Union Additivity of `primorialLogHarmonic`:** -/
theorem primorialLogHarmonic_union_disjoint :
    (∀ S₁ S₂ : Finset ℕ, Disjoint S₁ S₂ → primorialLogHarmonic (S₁ ∪ S₂) = primorialLogHarmonic S₁ + primorialLogHarmonic S₂) ∧
    (∀ {ι : Type*} (I : Finset ι) (B : ι → Finset ℕ), Set.PairwiseDisjoint (I : Set ι) B →
      primorialLogHarmonic (I.biUnion B) = ∑ i ∈ I, primorialLogHarmonic (B i)) :=
  ⟨fun _ _ h => Finset.sum_union h, fun _ _ h => Finset.sum_biUnion h⟩

/-- **Growing Primorial Density Telescoping Lower Bound (`1 / (k + 1) ≤ ∏ (1 - 1 / p_i)`):** -/
theorem growing_primorial_density_ge_inv_succ (k : ℕ) (p : Fin k → ℕ) (hp : ∀ i : Fin k, i.val + 2 ≤ p i) :
    1 / ((k + 1 : ℕ) : ℝ) ≤ ∏ i : Fin k, (1 - 1 / (p i : ℝ)) := by
  rw [← prod_one_sub_inv_add_two k]
  refine fin_prod_le_prod (fun i => ?_) (fun i => sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp i)) 1)
  have hge2 : (2 : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 i.val
  have hle1 : 1 / ((i.val + 2 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

/-- **Growing Primorial Product Factorial Lower Bound (`(k + 1)! ≤ ∏ p_i`):** -/
theorem growing_primorial_prod_ge_factorial (k : ℕ) (p : Fin k → ℕ) (hp : ∀ i : Fin k, i.val + 2 ≤ p i) :
    ((k + 1).factorial : ℝ) ≤ ∏ i : Fin k, (p i : ℝ) := by
  rw [← prod_add_two_eq_succ_factorial k]
  exact fin_prod_le_prod (fun _ => by positivity) (fun i => by exact_mod_cast hp i)

/-- **Growing Primorial Positive Drift Bound (`log((k + 1)!) / (k + 1) ≤ ρ₁ · h(W)` and strict `> 0` for `k ≥ 1`):** -/
theorem growing_primorial_drift_pos (k : ℕ) (p : Fin k → ℕ) (hp : ∀ i : Fin k, i.val + 2 ≤ p i) :
    Real.log ((k + 1).factorial : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      (∏ i : Fin k, (1 - 1 / (p i : ℝ))) * (∑ i : Fin k, ((p i : ℝ) * Real.log (p i : ℝ)) / ((p i : ℝ) - 1)) ∧
    (1 ≤ k → 0 < (∏ i : Fin k, (1 - 1 / (p i : ℝ))) *
      (∑ i : Fin k, ((p i : ℝ) * Real.log (p i : ℝ)) / ((p i : ℝ) - 1))) := by
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  have hfac_ge1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + 1))
  have hlog_fac := Real.log_le_log hfac_pos (growing_primorial_prod_ge_factorial k p hp)
  have hlog_prod : Real.log (∏ i : Fin k, (p i : ℝ)) = ∑ i : Fin k, Real.log (p i : ℝ) :=
    Real.log_prod fun i _ => Nat.cast_ne_zero.mpr (by linarith [hp i])
  have hlog_le_h : ∑ i : Fin k, Real.log (p i : ℝ) ≤ ∑ i : Fin k, ((p i : ℝ) * Real.log (p i : ℝ)) / ((p i : ℝ) - 1) :=
    Finset.sum_le_sum fun i _ => by
      have hp2 : 2 ≤ p i := le_trans (Nat.le_add_left 2 i.val) (hp i); have hp2R : (2 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp2
      rw [log_harmonic_term_split hp2]; exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
  have hdens := growing_primorial_density_ge_inv_succ k p hp
  have hmain : Real.log ((k + 1).factorial : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      (∏ i : Fin k, (1 - 1 / (p i : ℝ))) * (∑ i : Fin k, ((p i : ℝ) * Real.log (p i : ℝ)) / ((p i : ℝ) - 1)) := by
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    exact mul_le_mul hdens (le_trans hlog_fac (hlog_prod ▸ hlog_le_h)) (Real.log_nonneg hfac_ge1) (le_trans (by positivity) hdens)
  refine ⟨hmain, fun hk => lt_of_lt_of_le ?_ hmain⟩
  have h2le : (2 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast (show 2 ≤ (k + 1).factorial from Nat.factorial_le (by linarith : 2 ≤ k + 1))
  exact div_pos (Real.log_pos (by linarith)) (by positivity)

/-- **Distributed `K`-Block Primorial Reset Drift Identity, Centering & Strict Positivity (`reset.md`):** -/
theorem distributed_primorial_reset_drift_pos
    {K : ℕ} (hK : 1 ≤ K) (B : Fin K → Finset ℕ) (S : Finset ℕ)
    (hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin K)) : Set (Fin K)) B)
    (hcov : Finset.univ.biUnion B = S) (hne : ∀ i : Fin K, (B i).Nonempty)
    (hge2 : ∀ i : Fin K, ∀ p ∈ B i, 2 ≤ p) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (φ : Fin K → ℝ) (hφ : ∀ i : Fin K, φ i ≠ 0) :
    (-(∑ i : Fin K, (ρ₁ / φ i) * (-(φ i) / (K : ℝ)) * primorialLogHarmonic (B i)) = ρ₁ * primorialLogHarmonic S / (K : ℝ)) ∧
    0 < ρ₁ * primorialLogHarmonic S / (K : ℝ) ∧ ρ₁ + ∑ i : Fin K, (ρ₁ / φ i) * (-(φ i) / (K : ℝ)) = 0 ∧ 0 < primorialEulerDensity S := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by linarith : 0 < K)
  have hterm : ∀ i : Fin K, (ρ₁ / φ i) * (-(φ i) / (K : ℝ)) * primorialLogHarmonic (B i) =
      -(ρ₁ / (K : ℝ)) * primorialLogHarmonic (B i) := fun i => by field_simp [hφ i, hK_pos.ne']
  have hdrift : -(∑ i : Fin K, (ρ₁ / φ i) * (-(φ i) / (K : ℝ)) * primorialLogHarmonic (B i)) =
      ρ₁ * primorialLogHarmonic S / (K : ℝ) := by
    simp_rw [hterm, ← Finset.mul_sum, ← hcov, ← primorialLogHarmonic_union_disjoint.2 Finset.univ B hdisj]; ring
  have hS_ge2 : ∀ p ∈ S, 2 ≤ p := fun p hp => by
    rw [← hcov] at hp; obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp; exact hge2 i p hpi
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hne ⟨0, hK⟩; exact ⟨p₀, hcov ▸ Finset.mem_biUnion.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, hp₀⟩⟩
  have hcenter : ρ₁ + ∑ i : Fin K, (ρ₁ / φ i) * (-(φ i) / (K : ℝ)) = 0 := by
    have hterm0 : ∀ i : Fin K, (ρ₁ / φ i) * (-(φ i) / (K : ℝ)) = -(ρ₁ / (K : ℝ)) := fun i => by field_simp [hφ i, hK_pos.ne']
    simp_rw [hterm0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hK_pos.ne']; ring
  have hdens_pos : 0 < primorialEulerDensity S := Finset.prod_pos fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS_ge2 p hp
    have hlt : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  exact ⟨hdrift, div_pos (mul_pos hρ₁ (Finset.sum_pos (fun p hp => log_harmonic_term_pos (hS_ge2 p hp)) hS_ne)) hK_pos, hcenter, hdens_pos⟩

-- SECTION 4: MASTER RUN-25 (`26-M1a`) BUNDLE

/-- **Run 25 (`26-M1a`) Master Bundle: Lemniscate `inv3D`, `24-M5` 4-Quad/8-Octant, `TypedFPSK` Schur,
    `R36-GUARD-W1-01`, Astra `PhaseTwoSmooth`, and Growing/Distributed Primorial Positive Drift:** -/
theorem v3_1_rh_lemniscate_fourQuad_fpsk_distributed_drift_bundle :
    (∀ {W d : ℕ} (hW : 1 ≤ W), Function.Injective (mkTypedFPSKRecord W d) ∧
      ∀ n : ℕ, fourQuadRecon (fourQuadFlip (fourQuadOfNat W n hW)) = -(n : ℤ)) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ {R : ℝ}, 0 < R → (Nat.Prime N ↔ (N.divisors.filter (fun (d : ℕ) =>
      R ^ 4 / (1 + (N : ℝ) ^ 2) < R ^ 4 / ((d : ℝ) ^ 2 + ((N / d : ℕ) : ℝ) ^ 2))) = ∅)) ∧
    (∀ {n m : ℕ} (D R J : Matrix (Fin n) (Fin n) ℝ) (B : Fin 4 → Matrix (Fin m) (Fin m) ℝ),
      Dᵀ = D → Rᵀ = R → J * J = 1 → Jᵀ = J → J * D = D * J → J * R = R * J →
      (∀ α β : Fin 4, α ≠ β → ∀ u w : Fin 4 × Fin m → ℝ, dotProduct (v4Proj α u) ((v4ConvOp B) *ᵥ (v4Proj β w)) = 0)) ∧
    (∀ c_A : ℝ, 0 < c_A → (¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ 1 / ((k + 1 : ℕ) : ℝ)) ∧ (∃ k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) < c_A)) ∧
    (∀ {s : ℝ}, 0 < s → s < 2 / 3 →
      (∀ t : ℝ, 0 < t → t < 2 - s → HasDerivAt (triprimeInnerPrimitive s) (1 / (t * (2 - s - t))) t) ∧
      triprimeInnerPrimitive s ((2 - s) / 2) - triprimeInnerPrimitive s s = Real.log ((2 - 2 * s) / s) / (2 - s)) ∧
    (∀ (k : ℕ) (p : Fin k → ℕ), (∀ i : Fin k, i.val + 2 ≤ p i) → 1 ≤ k →
      0 < (∏ i : Fin k, (1 - 1 / (p i : ℝ))) * (∑ i : Fin k, ((p i : ℝ) * Real.log (p i : ℝ)) / ((p i : ℝ) - 1))) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ (B : Fin K → Finset ℕ) (S : Finset ℕ),
      Set.PairwiseDisjoint ((Finset.univ : Finset (Fin K)) : Set (Fin K)) B →
      Finset.univ.biUnion B = S → (∀ i : Fin K, (B i).Nonempty) → (∀ i : Fin K, ∀ p ∈ B i, 2 ≤ p) →
      ∀ {ρ₁ : ℝ}, 0 < ρ₁ → ∀ (φ : Fin K → ℝ), (∀ i : Fin K, φ i ≠ 0) →
        -(∑ i : Fin K, (ρ₁ / φ i) * (-(φ i) / (K : ℝ)) * primorialLogHarmonic (B i)) = ρ₁ * primorialLogHarmonic S / (K : ℝ) ∧
        0 < ρ₁ * primorialLogHarmonic S / (K : ℝ)) :=
  ⟨fun {_ d} hW => ⟨(lemniscate_fourQuad_typedFPSK_zeroCollision_zeroCarry_bridge (d := d) hW).1,
      fun n => ((lemniscate_fourQuad_typedFPSK_zeroCollision_zeroCarry_bridge (d := d) hW).2.1 n).2.2.2.2.2.1⟩,
   fun {_} hN {_} hR => (lemniscate_outerLobe_primeVoid_and_eightOctant_factor_bridge hN hR).1,
   fun {_ _} D R J B hDT hRT hJ2 hJT hJD hJR => (lemniscate_fourQuad_schur_zeroLeakage_bridge D R J B hDT hRT hJ2 hJT hJD hJR).2.2.2.1,
   fun c_A hcA => let h := r36_guard_w1_01_poleKilled_uniform_vs_b7_decay_separation.2 c_A hcA; ⟨h.2.2.2.1, h.2.2.2.2⟩,
   fun {_} hs hr => triprime_inner_antiderivative hs hr, fun k p hp hk => (growing_primorial_drift_pos k p hp).2 hk,
   fun {_} hK B S hdisj hcov hne hge2 {_} hρ₁ φ hφ =>
      let h := distributed_primorial_reset_drift_pos hK B S hdisj hcov hne hge2 hρ₁ φ hφ; ⟨h.1, h.2.1⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.LemniscateFourQuadFPSKAndDistributedDriftBridge
