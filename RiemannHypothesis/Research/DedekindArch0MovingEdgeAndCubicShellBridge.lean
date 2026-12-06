module

public import RiemannHypothesis.Research.DedekindVsPrimeEXBandwidthAndBaseClosureBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DedekindArch0MovingEdgeAndCubicShellBridge

open scoped BigOperators Matrix
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothInverseFlickerWeilDCACBridge (quadForm)
open ExactFlickerTheorem.RiemannHypothesis.Research.TypedFPSKSchurContractionAndNewtonianTailBridge (whitened_contraction_quadForm_iff)
open ExactFlickerTheorem.RiemannHypothesis.Research.DedekindVsPrimeEXBandwidthAndBaseClosureBridge (dedekindArchConst zeta2ArchConst primeEXArchConst)

@[expose] public section

/-! # Run 27 (`28-M1a`) — Dedekind `D_kor_arch0`, Moving-Edge Receiver, Cubic-Shell Collapse & `ERH-GUARD-03..07`
Quarantined `ℝ` bridge (`LAW-5`, `< 420`L, `.olean < 170 KB`; lean imports via `27-M1a` only):
1. `Run 38` `V3.3-ERH-01`: `D_kor_arch0 = D_+^{Ded} + c_lift • G_0` (`c_lift = 2 log π - 2 c_ψ > 0`), `R38-GUARD-W1-01`
   non-rescuability, `A_m = D ∏ q_j > D^{2m+1}` wave-abundance bisection (`m ≥ 4 → A_m > D^9 > D^8`), and `R38-GUARD-W1-03`;
2. `Saito v7.1`: Explicit-pole Dedekind strip-height concavity `g(x) = x / R - x^2` endpoint minimum and raw entire-`L` even dichotomy;
3. `Saito v10`: Cubic-Shell `(D^2, D^6]` rank-1 collapse (`r(x) ≤ 1`, `F^(d) = T_d (M_0 - M_1) = T_d K`), extended `H < f(3)`
   shared-budget concavity `(v - 1)^2 + 5 > 0`, moving-edge conservation `1 - m_h = 1 - A_h + 2 S_h + Z_h` & `δ_crit`;
4. Formal guardrails `ERH-GUARD-03..07` and compact master conformance bundle `DedekindArch0MovingEdgeBundle`. -/

private lemma quadForm_zero_vec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : quadForm W 0 = 0 := by simp only [quadForm, dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
private lemma dotProduct_mulVec_transpose_loc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) : dotProduct v (A *ᵥ w) = dotProduct (Aᵀ *ᵥ v) w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private lemma quadForm_sub_smul {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hWT : Wᵀ = W) (x u : Fin n → ℝ) (t : ℝ) :
    quadForm W (x - t • u) = quadForm W x - 2 * t * dotProduct (W *ᵥ u) x + t ^ 2 * quadForm W u := by
  have h1 : W *ᵥ (x - t • u) = W *ᵥ x - t • (W *ᵥ u) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ => (by ring : W i j * (x j - t * u j) = W i j * x j - t * (W i j * u j)), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hexp : dotProduct (x - t • u) (W *ᵥ x - t • (W *ᵥ u)) =
      dotProduct x (W *ᵥ x) - t * dotProduct x (W *ᵥ u) - t * dotProduct u (W *ᵥ x) + t ^ 2 * dotProduct u (W *ᵥ u) := by
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => (by ring : (x i - t * u i) * ((W *ᵥ x) i - t * (W *ᵥ u) i) =
      x i * (W *ᵥ x) i - t * (x i * (W *ᵥ u) i) - t * (u i * (W *ᵥ x) i) + t ^ 2 * (u i * (W *ᵥ u) i)),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold quadForm; rw [h1, hexp, dotProduct_mulVec_transpose_loc W u x, hWT, dotProduct_comm x (W *ᵥ u)]; ring
private lemma prod_gt_pow_of_gt {m B : ℕ} (hm : 1 ≤ m) (hB : 0 < B) (q : Fin m → ℕ) (hq : ∀ j : Fin m, B < q j) : B ^ m < ∏ j : Fin m, q j := by
  induction m with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, pow_succ]
    cases k with
    | zero => have hp0 : (∏ i : Fin 0, q i.castSucc) = 1 := Finset.prod_eq_one fun i _ => i.elim0; rw [hp0, pow_zero, one_mul, one_mul]; exact hq (Fin.last 0)
    | succ r => exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (ih (Nat.succ_pos r) (fun i => q i.castSucc) (fun i => hq i.castSucc)) hB) (Nat.mul_le_mul_left _ (le_of_lt (hq (Fin.last (r + 1)))))
private lemma prime_mul_dvd_of_dvd_of_ne {p₁ p₂ x : ℕ} (hp1 : Nat.Prime p₁) (hp2 : Nat.Prime p₂) (hne : p₁ ≠ p₂) (hd1 : p₁ ∣ x) (hd2 : p₂ ∣ x) : p₁ * p₂ ∣ x := by
  rcases hd1 with ⟨m, rfl⟩
  rcases (hp2.dvd_mul.mp hd2).resolve_left (fun h21 => hne ((Nat.prime_dvd_prime_iff_eq hp2 hp1).mp h21).symm) with ⟨c, rfl⟩; exact ⟨c, by ring⟩

-- SECTION 1: `Run 38` `V3.3-ERH-01` (`D_kor_arch0`, `R38-GUARD-W1-01`, `A_m ~ D^{2m+1}` & `R38-GUARD-W1-03`)

/-- Archimedean lift constant `c_lift = 2 log π - 2 c_ψ` and native reset period `A_m = D ∏ q_j`. -/
noncomputable def dedekindArch0Lift (c_psi : ℝ) : ℝ := 2 * Real.log Real.pi - 2 * c_psi
def nativeResetPeriod (D : ℕ) {m : ℕ} (q : Fin m → ℕ) : ℕ := D * ∏ j : Fin m, q j

/-- **1. `V3.3-ERH-01` Un-Divided Dedekind Non-Circular `D_kor_arch0` Re-Weighting & Two-Sided Contraction Lift:** -/
theorem dedekind_arch0_noncircular_contraction_lift {D : ℝ} (hD : 0 < D) (c_psi : ℝ)
    {n : ℕ} (D_plus G_0 W_full : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    let c_lift := dedekindArch0Lift c_psi; let D_kor := D_plus + c_lift • G_0; let R_kor := W_full - D_kor
    dedekindArchConst D c_psi + c_lift = primeEXArchConst D ∧ c_lift = -zeta2ArchConst c_psi ∧
    (0 < c_lift ↔ c_psi < Real.log Real.pi) ∧ (c_psi ≤ 0 → 0 < c_lift) ∧
    quadForm D_kor x = quadForm D_plus x + c_lift * quadForm G_0 x ∧ quadForm R_kor x = quadForm W_full x - quadForm D_kor x ∧
    (0 < quadForm W_full x → 0 < quadForm D_kor x → quadForm W_full x < 2 * (quadForm D_plus x + c_lift * quadForm G_0 x) →
      0 < quadForm ((2 : ℝ) • D_kor - W_full) x ∧ |quadForm R_kor x| < quadForm D_kor x ∧ |quadForm R_kor x / quadForm D_kor x| < 1) ∧
    (2 * quadForm D_plus x ≤ quadForm W_full x → quadForm W_full x < 2 * (quadForm D_plus x + c_lift * quadForm G_0 x) →
      quadForm ((2 : ℝ) • D_plus - W_full) x ≤ 0 ∧ 0 < quadForm ((2 : ℝ) • D_kor - W_full) x) := by
  dsimp only; set c_lift : ℝ := dedekindArch0Lift c_psi; set D_kor := D_plus + c_lift • G_0; set R_kor := W_full - D_kor
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
  have hlogD4pi2 : Real.log (D / (4 * Real.pi ^ 2)) = Real.log (D / 4) - 2 * Real.log Real.pi := by
    rw [(show D / (4 * Real.pi ^ 2) = (D / 4) / (Real.pi ^ 2) by rw [div_div]), Real.log_div (div_pos hD (by norm_num : (0 : ℝ) < 4)).ne' (pow_pos Real.pi_pos 2).ne', Real.log_pow]; norm_num
  have hDq : quadForm D_kor x = quadForm D_plus x + c_lift * quadForm G_0 x := by simp only [quadForm, D_kor, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hRq : quadForm R_kor x = quadForm W_full x - quadForm D_kor x := by simp only [quadForm, R_kor, Matrix.sub_mulVec, dotProduct_sub]
  have h2Dk : quadForm ((2 : ℝ) • D_kor - W_full) x = 2 * quadForm D_kor x - quadForm W_full x := by simp only [quadForm, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h2Dp : quadForm ((2 : ℝ) • D_plus - W_full) x = 2 * quadForm D_plus x - quadForm W_full x := by simp only [quadForm, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  refine ⟨by unfold dedekindArchConst primeEXArchConst; dsimp only [c_lift]; unfold dedekindArch0Lift; rw [hlogD4pi2]; ring,
    by dsimp only [c_lift]; unfold dedekindArch0Lift zeta2ArchConst; ring,
    by dsimp only [c_lift]; unfold dedekindArch0Lift; exact ⟨fun h => by linarith, fun h => by linarith⟩,
    fun hle => by dsimp only [c_lift]; unfold dedekindArch0Lift; linarith, hDq, hRq, fun hWpos hDkpos hWlt => ?_, fun hbare hlift => ⟨by linarith, by linarith⟩⟩
  have hW_split : quadForm (D_kor + R_kor) x = quadForm W_full x := by rw [(show D_kor + R_kor = W_full by dsimp only [R_kor]; exact add_sub_cancel D_kor W_full)]
  have hwc := (whitened_contraction_quadForm_iff D_kor R_kor x hDkpos).1.mp (by rw [hW_split]; exact ⟨hWpos, by linarith⟩)
  exact ⟨by linarith, hwc, (whitened_contraction_quadForm_iff D_kor R_kor x hDkpos).2.mp hwc⟩
/-- **2. `R38-GUARD-W1-01` Algebraic Non-Rescuability of an Indefinite Quadratic Form (`PrimeEX` `0_arch` at `h ≥ 1/3`):** -/
theorem r38_guard_w1_01_indefinite_form_not_rescuable_by_metric_reweighting {n : ℕ}
    (W_full : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (hx_neg : quadForm W_full x < 0) :
    x ≠ 0 ∧ (¬ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < quadForm W_full v) ∧
    (∀ D_kor : Matrix (Fin n) (Fin n) ℝ, 0 < quadForm D_kor x → quadForm (W_full - D_kor) x < -(quadForm D_kor x) ∧
      quadForm D_kor x < |quadForm (W_full - D_kor) x| ∧ 1 < |quadForm (W_full - D_kor) x / quadForm D_kor x| ∧
      ¬ (0 < quadForm W_full x ∧ quadForm W_full x < 2 * quadForm D_kor x)) ∧
    (∀ T U : Matrix (Fin n) (Fin n) ℝ, U * T = 1 → ∃ y : Fin n → ℝ, quadForm (T * W_full * Tᵀ) y < 0) := by
  have hx_ne : x ≠ 0 := fun h0 => by rw [h0, quadForm_zero_vec] at hx_neg; linarith
  refine ⟨hx_ne, fun hpd => by linarith [hpd x hx_ne], fun D_kor hD => ?_, fun T U hUT => ?_⟩
  · have hR : quadForm (W_full - D_kor) x = quadForm W_full x - quadForm D_kor x := by simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub]
    have habs : quadForm D_kor x < |quadForm (W_full - D_kor) x| := by rw [abs_of_neg (by linarith)]; linarith
    exact ⟨by linarith, habs, by rw [abs_div, abs_of_pos hD]; exact (one_lt_div hD).mpr habs, fun h => by linarith [h.1]⟩
  · refine ⟨Uᵀ *ᵥ x, ?_⟩; have hT_U : Tᵀ * Uᵀ = 1 := (by rw [← Matrix.transpose_mul, hUT, Matrix.transpose_one])
    have hpull : quadForm (T * W_full * Tᵀ) (Uᵀ *ᵥ x) = quadForm W_full x := (by unfold quadForm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose_loc, Matrix.mulVec_mulVec, hT_U, Matrix.one_mulVec]); linarith
/-- **3. `R38-POS-W1-03` & `R38-GUARD-W1-03` Wave-Abundance Bisection (`A_m > D^{2m+1}`) & Sparse-Reset Amplitude Floor:** -/
theorem native_reset_wave_abundance_bisection_and_sparse_amplitude_floor {D : ℕ} (hD : 2 ≤ D)
    {m : ℕ} (q : Fin m → ℕ) (hq : ∀ j : Fin m, D ^ 2 < q j) :
    D ^ (2 * m + 1) ≤ nativeResetPeriod D q ∧ (1 ≤ m → D ^ (2 * m + 1) < nativeResetPeriod D q) ∧
    (2 ≤ m → D ^ 4 < D ^ 5 ∧ D ^ 5 < nativeResetPeriod D q ∧ D ^ 4 / nativeResetPeriod D q = 0) ∧
    (4 ≤ m → D ^ 8 < D ^ 9 ∧ D ^ 9 < nativeResetPeriod D q ∧ D ^ 8 / nativeResetPeriod D q = 0) ∧
    (∀ q₀ : ℕ, D ^ 2 < q₀ → ∀ K : ℝ, 0 < K → (D : ℝ) ^ 2 / K ≤ ((q₀ : ℝ) - 1) / K) ∧
    (∀ q₁ q₂ : ℕ, D ^ 2 < q₁ → D ^ 2 < q₂ → ∀ K : ℝ, 0 < K → (D : ℝ) ^ 4 / K < ((q₁ : ℝ) * (q₂ : ℝ) - 1) / K) := by
  have hD_pos : 0 < D := by linarith
  have hstep : ∀ k : ℕ, D ^ k < D ^ (k + 1) := fun k => by have h := Nat.mul_lt_mul_of_pos_left (by linarith : 1 < D) (pow_pos hD_pos k); rwa [mul_one, ← pow_succ] at h
  have hgt : 1 ≤ m → D ^ (2 * m + 1) < nativeResetPeriod D q := fun hm => by
    have hmul := Nat.mul_lt_mul_of_pos_left (prod_gt_pow_of_gt hm (pow_pos hD_pos 2) q hq) hD_pos; rwa [← pow_mul, mul_comm D (D ^ (2 * m)), ← pow_succ] at hmul
  have hle : D ^ (2 * m + 1) ≤ nativeResetPeriod D q := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hp0 : (∏ j : Fin 0, q j) = 1 := Finset.prod_eq_one fun i _ => i.elim0; rw [nativeResetPeriod, hp0]; simp
    · exact le_of_lt (hgt hm)
  refine ⟨hle, hgt, fun hm2 => ?_, fun hm4 => ?_, fun q₀ hq0 K hK => ?_, fun q₁ q₂ hq1 hq2 K hK => ?_⟩
  · have h5A : D ^ 5 < nativeResetPeriod D q := lt_of_le_of_lt (Nat.pow_le_pow_right hD_pos (by linarith : 5 ≤ 2 * m + 1)) (hgt (by linarith))
    exact ⟨hstep 4, h5A, Nat.div_eq_of_lt (lt_trans (hstep 4) h5A)⟩
  · have h9A : D ^ 9 < nativeResetPeriod D q := lt_of_le_of_lt (Nat.pow_le_pow_right hD_pos (by linarith : 9 ≤ 2 * m + 1)) (hgt (by linarith))
    exact ⟨hstep 8, h9A, Nat.div_eq_of_lt (lt_trans (hstep 8) h9A)⟩
  · have hqR : (D : ℝ) ^ 2 + 1 ≤ (q₀ : ℝ) := (by exact_mod_cast Nat.succ_le_of_lt hq0); exact div_le_div_of_nonneg_right (by linarith) hK.le
  · have h1 : (D : ℝ) ^ 2 + 1 ≤ (q₁ : ℝ) := (by exact_mod_cast Nat.succ_le_of_lt hq1); have h2 : (D : ℝ) ^ 2 + 1 ≤ (q₂ : ℝ) := (by exact_mod_cast Nat.succ_le_of_lt hq2)
    have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := pow_pos (by exact_mod_cast hD_pos : (0 : ℝ) < (D : ℝ)) 2
    have hprod : (D : ℝ) ^ 4 < (q₁ : ℝ) * (q₂ : ℝ) - 1 := by
      have hmul := mul_le_mul h1 h2 (by linarith) (by linarith); linarith [(show ((D : ℝ) ^ 2 + 1) * ((D : ℝ) ^ 2 + 1) = (D : ℝ) ^ 4 + 2 * (D : ℝ) ^ 2 + 1 by ring)]
    rw [div_lt_div_iff₀ hK hK]; exact mul_lt_mul_of_pos_right hprod hK

-- SECTION 2: EXPLICIT-POLE DEDEKIND RESOLVENT STRIP-HEIGHT CONCAVITY (`Saito v7.1`)

/-- Concave quadratic strip-height bound `g(x) = x / R - x^2` for explicit-pole Dedekind resolvents. -/
noncomputable def dedekindStripHeightFn (R x : ℝ) : ℝ := x / R - x ^ 2
/-- **4. Explicit-Pole Dedekind Resolvent Strip-Height Concavity & Real-Pair Exclusion (`Saito v7.1`):** -/
theorem explicit_pole_dedekind_strip_height_concavity :
    (∀ R s x : ℝ, dedekindStripHeightFn R x - ((s - x) * dedekindStripHeightFn R (s - 1) + (x - (s - 1)) * dedekindStripHeightFn R s) = (x - (s - 1)) * (s - x)) ∧
    (∀ R s x : ℝ, s - 1 ≤ x → x ≤ s → min (dedekindStripHeightFn R (s - 1)) (dedekindStripHeightFn R s) ≤ dedekindStripHeightFn R x) ∧
    (∀ R s x γ : ℝ, 0 < R → 0 < x → s - 1 ≤ x → x ≤ s → (x / (x ^ 2 + γ ^ 2) ≤ R ↔ dedekindStripHeightFn R x ≤ γ ^ 2) ∧
      (dedekindStripHeightFn R x ≤ γ ^ 2 → min (dedekindStripHeightFn R (s - 1)) (dedekindStripHeightFn R s) ≤ γ ^ 2)) ∧
    (∀ σ β : ℝ, 1 < σ → 0 < β → β < 1 → 1 / (σ - β) + 1 / (σ - (1 - β)) = (2 * σ - 1) / (σ * (σ - 1) + β * (1 - β))) ∧
    (∀ R β : ℝ, 0 < R → R < 1 / 2 → 0 < β → β < 1 → R < 1 / (2 - β)) := by
  have hconc : ∀ R s x : ℝ, dedekindStripHeightFn R x - ((s - x) * dedekindStripHeightFn R (s - 1) + (x - (s - 1)) * dedekindStripHeightFn R s) = (x - (s - 1)) * (s - x) :=
    fun R s x => by unfold dedekindStripHeightFn; ring
  have hmin : ∀ R s x : ℝ, s - 1 ≤ x → x ≤ s → min (dedekindStripHeightFn R (s - 1)) (dedekindStripHeightFn R s) ≤ dedekindStripHeightFn R x := fun R s x hlo hhi => by
    set m := min (dedekindStripHeightFn R (s - 1)) (dedekindStripHeightFn R s)
    have hm1 : m ≤ dedekindStripHeightFn R (s - 1) := min_le_left _ _; have hm2 : m ≤ dedekindStripHeightFn R s := min_le_right _ _
    have hconv : m ≤ (s - x) * dedekindStripHeightFn R (s - 1) + (x - (s - 1)) * dedekindStripHeightFn R s := by
      linarith [mul_le_mul_of_nonneg_left hm1 (by linarith : 0 ≤ s - x), mul_le_mul_of_nonneg_left hm2 (by linarith : 0 ≤ x - (s - 1)), (show (s - x) * m + (x - (s - 1)) * m = m by ring)]
    linarith [hconc R s x, mul_nonneg (by linarith : 0 ≤ x - (s - 1)) (by linarith : 0 ≤ s - x)]
  refine ⟨hconc, hmin, fun R s x γ hR hx hlo hhi => ?_, fun σ β hσ hβ0 hβ1 => ?_, fun R β _ hRhalf hβ0 hβ1 => (lt_div_iff₀ (by linarith : 0 < 2 - β)).mpr (by linarith [mul_lt_mul_of_pos_right hRhalf (by linarith : 0 < 2 - β)])⟩
  · have hden : 0 < x ^ 2 + γ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg γ)
    refine ⟨?_, fun hγ => le_trans (hmin R s x hlo hhi) hγ⟩; rw [div_le_iff₀ hden]; unfold dedekindStripHeightFn
    exact ⟨fun h => by linarith [(div_le_iff₀ hR).mpr (by linarith : x ≤ (x ^ 2 + γ ^ 2) * R)], fun h => by linarith [(div_le_iff₀ hR).mp (by linarith : x / R ≤ x ^ 2 + γ ^ 2)]⟩
  · have h1 : σ - β ≠ 0 := (by linarith); have h2 : σ - (1 - β) ≠ 0 := (by linarith)
    have h3 : σ * (σ - 1) + β * (1 - β) ≠ 0 := (add_pos (mul_pos (by linarith) (by linarith)) (mul_pos hβ0 (by linarith))).ne'; field_simp [h1, h2, h3]; ring

-- SECTION 3: RAW ENTIRE-`L` EVEN RANK-ONE DICHOTOMY (`Saito v7.1`)

/-- **5. Raw Entire-`L` Even Rank-One Dichotomy (`xᵀ W_{L,+} x - 2 F_raw^2 (Cᵀ x)^2` Fails PSD iff `2 F_raw^2 Cᵀ W_{L,+}^{-1} C > 1`):** -/
theorem raw_entire_L_even_rankOne_dichotomy_iff {n : ℕ}
    (W_mat W_inv : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) (F_raw : ℝ)
    (hWT : W_matᵀ = W_mat) (hW_pd : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < quadForm W_mat v) (hWI : W_mat * W_inv = 1) :
    let u := W_inv *ᵥ C; let K := dotProduct C u
    0 ≤ K ∧ quadForm W_mat u = K ∧ (∀ x : Fin n → ℝ, (dotProduct C x) ^ 2 ≤ quadForm W_mat x * K) ∧
    quadForm W_mat u - 2 * F_raw ^ 2 * (dotProduct C u) ^ 2 = K * (1 - 2 * F_raw ^ 2 * K) ∧
    ((∃ x : Fin n → ℝ, quadForm W_mat x - 2 * F_raw ^ 2 * (dotProduct C x) ^ 2 < 0) ↔ 1 < 2 * F_raw ^ 2 * K) ∧
    ((∀ x : Fin n → ℝ, 0 ≤ quadForm W_mat x - 2 * F_raw ^ 2 * (dotProduct C x) ^ 2) ↔ 2 * F_raw ^ 2 * K ≤ 1) := by
  dsimp only; set u : Fin n → ℝ := W_inv *ᵥ C; set K : ℝ := dotProduct C u
  have hW_psd : ∀ v : Fin n → ℝ, 0 ≤ quadForm W_mat v := fun v => if hv : v = 0 then by rw [hv, quadForm_zero_vec] else le_of_lt (hW_pd v hv)
  have hWu : W_mat *ᵥ u = C := (by dsimp only [u]; rw [Matrix.mulVec_mulVec, hWI, Matrix.one_mulVec])
  have hQu : quadForm W_mat u = K := (by unfold quadForm; rw [hWu, dotProduct_comm]); have hK_nn : 0 ≤ K := (by rw [← hQu]; exact hW_psd u)
  have hCS : ∀ x : Fin n → ℝ, (dotProduct C x) ^ 2 ≤ quadForm W_mat x * K := fun x => by
    by_cases hK0 : K = 0
    · have hu0 : u = 0 := (by by_contra hne; linarith [hW_pd u hne]); have hC0 : C = 0 := (by rw [← hWu, hu0, Matrix.mulVec_zero])
      have hdot0 : dotProduct (0 : Fin n → ℝ) x = 0 := (by simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]); rw [hC0, hdot0, hK0]; norm_num
    · have hKpos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK0); have hquad := hW_psd (x - (dotProduct C x / K) • u)
      rw [quadForm_sub_smul W_mat hWT x u (dotProduct C x / K), hWu, hQu] at hquad
      have hsimp : quadForm W_mat x - 2 * (dotProduct C x / K) * dotProduct C x + (dotProduct C x / K) ^ 2 * K = quadForm W_mat x - (dotProduct C x) ^ 2 / K := (by field_simp [hKpos.ne']; ring)
      rw [hsimp] at hquad; exact (div_le_iff₀ hKpos).mp (by linarith)
  have hres : quadForm W_mat u - 2 * F_raw ^ 2 * (dotProduct C u) ^ 2 = K * (1 - 2 * F_raw ^ 2 * K) := (by rw [hQu]; ring)
  have hiff : (∃ x : Fin n → ℝ, quadForm W_mat x - 2 * F_raw ^ 2 * (dotProduct C x) ^ 2 < 0) ↔ 1 < 2 * F_raw ^ 2 * K := by
    constructor
    · rintro ⟨x, hx⟩; by_contra hle; have hle' : 2 * F_raw ^ 2 * K ≤ 1 := le_of_not_gt hle
      have hbd := mul_le_mul_of_nonneg_left (hCS x) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg F_raw)); have hbd2 := mul_le_mul_of_nonneg_right hle' (hW_psd x)
      linarith [(show 2 * F_raw ^ 2 * (quadForm W_mat x * K) = (2 * F_raw ^ 2 * K) * quadForm W_mat x by ring)]
    · intro hgt; refine ⟨u, ?_⟩; have hKpos : 0 < K := (by by_contra hle; have hK0 : K = 0 := le_antisymm (le_of_not_gt hle) hK_nn; rw [hK0, mul_zero] at hgt; linarith)
      rw [hres]; linarith [mul_pos hKpos (by linarith : 0 < 2 * F_raw ^ 2 * K - 1), (show K * (1 - 2 * F_raw ^ 2 * K) = -(K * (2 * F_raw ^ 2 * K - 1)) by ring)]
  exact ⟨hK_nn, hQu, hCS, hres, hiff, ⟨fun hpsd => le_of_not_gt fun hgt => by obtain ⟨x, hx⟩ := hiff.mpr hgt; linarith [hpsd x], fun hle x => le_of_not_gt fun hlt => by linarith [hiff.mp ⟨x, hlt⟩]⟩⟩

-- SECTION 4: CUBIC-SHELL `(D^2, D^6]` EXACT PROPER-SOURCE RANK-1 COLLAPSE (`Saito v10`, `W4`)

/-- Native square-onset proper prime sources `{p prime : p ∣ x ∧ p^2 ≤ x}` & proper-source rank `r(x)`. -/
def properPrimeSources (x : ℕ) : Finset ℕ := x.primeFactors.filter (fun p => p ^ 2 ≤ x)
def properSourceRank (x : ℕ) : ℕ := (properPrimeSources x).card
/-- **6. Cubic-Shell `(D^2, D^6]` Exact Proper-Source Rank-1 Collapse (`r(x) ≤ 1`) & Odd-`d` Geode Identity:** -/
theorem cubicShell_properSource_rank_collapse_and_geode_identity :
    (∀ Y x : ℕ, x ≤ Y ^ 3 → (∀ p : ℕ, Nat.Prime p → p ∣ x → Y < p) → properSourceRank x ≤ 1) ∧
    (∀ D x : ℕ, x ≤ D ^ 6 → (∀ p : ℕ, Nat.Prime p → p ∣ x → D ^ 2 < p) → properSourceRank x ≤ 1) ∧
    (∀ p : ℕ, Nat.Prime p → properSourceRank p = 0 ∧ properSourceRank (p ^ 2) = 1) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p < q → properPrimeSources (p * q) = {p} ∧ properSourceRank (p * q) = 1) ∧
    (∀ D : ℕ, ∀ S : Finset ℕ, (∀ x ∈ S, x ≤ D ^ 6 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ x → D ^ 2 < p) →
      (∀ j : ℕ, 2 ≤ j → (S.filter (fun x => properSourceRank x = j)).card = 0 ∧ ∑ x ∈ S, Nat.choose (properSourceRank x) j = 0) ∧
      S.card = (S.filter (fun x => properSourceRank x = 0)).card + ∑ x ∈ S, properSourceRank x ∧
      (∀ (G : ℕ → ℝ) (T_d : ℝ), G 0 = T_d → G 1 = 0 →
        ∑ x ∈ S, G (properSourceRank x) = T_d * ((S.card : ℝ) - ∑ x ∈ S, (properSourceRank x : ℝ)) ∧
        ∑ x ∈ S, G (properSourceRank x) = T_d * ((S.filter (fun x => properSourceRank x = 0)).card : ℝ))) := by
  have hlt_absurd : ∀ Y x p₁ p₂ : ℕ, x ≤ Y ^ 3 → (∀ p : ℕ, Nat.Prime p → p ∣ x → Y < p) → p₁ ∈ properPrimeSources x → p₂ ∈ properPrimeSources x → p₁ < p₂ → False :=
    fun Y x p₁ p₂ hx_le hrough h1 h2 hlt => by
      obtain ⟨h1pf, _⟩ := Finset.mem_filter.mp h1; obtain ⟨h2pf, h2sq⟩ := Finset.mem_filter.mp h2
      obtain ⟨hp1, hd1, hx0⟩ := Nat.mem_primeFactors.mp h1pf; obtain ⟨hp2, hd2, _⟩ := Nat.mem_primeFactors.mp h2pf
      rcases prime_mul_dvd_of_dvd_of_ne hp1 hp2 (ne_of_lt hlt) hd1 hd2 with ⟨c, hc⟩
      have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 => hx0 (by rw [hc, h0, mul_zero])
      by_cases hc1 : c = 1
      · have hxeq : x = p₁ * p₂ := (by rw [hc, hc1, mul_one]); linarith [(show p₁ * p₂ < p₂ ^ 2 by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hlt hp2.pos)]
      · have hp3 : Nat.Prime c.minFac := Nat.minFac_prime hc1; have hd3c : c.minFac ∣ c := Nat.minFac_dvd c
        have hYc : Y < c := lt_of_lt_of_le (hrough c.minFac hp3 (dvd_trans hd3c ⟨p₁ * p₂, by rw [hc, mul_comm]⟩)) (Nat.le_of_dvd hc_pos hd3c)
        have h1' : Y * Y * Y ≤ Y * Y * c := Nat.mul_le_mul_left (Y * Y) (le_of_lt hYc)
        have h2' : Y * Y * c ≤ Y * p₂ * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left Y (le_of_lt (hrough p₂ hp2 hd2)))
        have h3' : Y * p₂ * c < p₁ * p₂ * c := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (hrough p₁ hp1 hd1) hp2.pos) hc_pos
        have hY3 : Y ^ 3 = Y * Y * Y := (by ring); linarith
  have hrank_le : ∀ Y x : ℕ, x ≤ Y ^ 3 → (∀ p : ℕ, Nat.Prime p → p ∣ x → Y < p) → properSourceRank x ≤ 1 := fun Y x hx_le hrough =>
    Finset.card_le_one.mpr fun a ha b hb => (lt_trichotomy a b).elim (fun h => False.elim (hlt_absurd Y x a b hx_le hrough ha hb h)) fun h => h.elim id fun h => False.elim (hlt_absurd Y x b a hx_le hrough hb ha h)
  refine ⟨hrank_le, fun D x hx hrough => hrank_le (D ^ 2) x (by rw [(show (D ^ 2) ^ 3 = D ^ 6 by ring)]; exact hx) hrough, fun p hp => ?_, fun p q hp hq hpq => ?_, fun D S hS => ?_⟩
  · have h0 : properPrimeSources p = ∅ := Finset.filter_eq_empty_iff.mpr fun q hq hsq => by
      obtain ⟨hq_pr, hqd, _⟩ := Nat.mem_primeFactors.mp hq; rw [(Nat.prime_dvd_prime_iff_eq hq_pr hp).mp hqd, sq] at hsq
      have hlt : p < p * p := (by have h := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos; rwa [mul_one] at h); linarith
    have hsq : properPrimeSources (p ^ 2) = {p} := by
      ext q; simp only [properPrimeSources, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hq, hqd, _⟩, _⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd), fun hqp => by rw [hqp]; exact ⟨⟨hp, ⟨p, by ring⟩, (pow_pos hp.pos 2).ne'⟩, le_refl _⟩⟩
    exact ⟨by unfold properSourceRank; rw [h0, Finset.card_empty], by unfold properSourceRank; rw [hsq, Finset.card_singleton]⟩
  · have hpq_eq : properPrimeSources (p * q) = {p} := by
      ext r; simp only [properPrimeSources, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hr, hrd, _⟩, hrsq⟩ => (hr.dvd_mul.mp hrd).elim (fun hrp => (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp)
          (fun hrq => by rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp hrq, sq] at hrsq; linarith [Nat.mul_lt_mul_of_pos_right hpq hq.pos]),
        fun hrp => by rw [hrp]; exact ⟨⟨hp, ⟨q, rfl⟩, (Nat.mul_pos hp.pos hq.pos).ne'⟩, by rw [sq]; exact Nat.mul_le_mul_left p (le_of_lt hpq)⟩⟩
    exact ⟨hpq_eq, by unfold properSourceRank; rw [hpq_eq, Finset.card_singleton]⟩
  · have hS_le1 : ∀ x ∈ S, properSourceRank x ≤ 1 := fun x hx => hrank_le (D ^ 2) x (by rw [(show (D ^ 2) ^ 3 = D ^ 6 by ring)]; exact (hS x hx).1) (hS x hx).2
    have hsum_r : ∑ x ∈ S, properSourceRank x = (S.filter (fun x => ¬ properSourceRank x = 0)).card := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun x => properSourceRank x = 0) properSourceRank]
      have h0 : ∑ x ∈ S.filter (fun x => properSourceRank x = 0), properSourceRank x = 0 := Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).2
      have h1 : ∑ x ∈ S.filter (fun x => ¬ properSourceRank x = 0), properSourceRank x = ∑ _x ∈ S.filter (fun x => ¬ properSourceRank x = 0), 1 :=
        Finset.sum_congr rfl fun x hx => le_antisymm (hS_le1 x (Finset.mem_filter.mp hx).1) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finset.mem_filter.mp hx).2))
      rw [h0, zero_add, h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_eq : S.card = (S.filter (fun x => properSourceRank x = 0)).card + ∑ x ∈ S, properSourceRank x := by
      have h := Finset.sum_filter_add_sum_filter_not S (fun x => properSourceRank x = 0) (fun _ => (1 : ℕ)); simp only [Finset.sum_const, smul_eq_mul, mul_one] at h; rw [← h, hsum_r]
    refine ⟨fun j hj => ?_, hcard_eq, fun G T_d hG0 hG1 => ?_⟩
    · have hemp : S.filter (fun x => properSourceRank x = j) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx heq => by linarith [hS_le1 x hx]
      exact ⟨by rw [hemp, Finset.card_empty], Finset.sum_eq_zero fun x hx => Nat.choose_eq_zero_of_lt (by linarith [hS_le1 x hx])⟩
    · have hG_sum : ∑ x ∈ S, G (properSourceRank x) = T_d * ((S.filter (fun x => properSourceRank x = 0)).card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun x => properSourceRank x = 0) (fun x => G (properSourceRank x))]
        have h0 : ∑ x ∈ S.filter (fun x => properSourceRank x = 0), G (properSourceRank x) = ∑ _x ∈ S.filter (fun x => properSourceRank x = 0), T_d := Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2, hG0]
        have h1 : ∑ x ∈ S.filter (fun x => ¬ properSourceRank x = 0), G (properSourceRank x) = 0 := Finset.sum_eq_zero fun x hx => by rw [le_antisymm (hS_le1 x (Finset.mem_filter.mp hx).1) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finset.mem_filter.mp hx).2)), hG1]
        rw [h0, h1, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hcast : (S.card : ℝ) - ∑ x ∈ S, (properSourceRank x : ℝ) = ((S.filter (fun x => properSourceRank x = 0)).card : ℝ) := by rw [hcard_eq, Nat.cast_add, Nat.cast_sum]; ring
      exact ⟨by rw [hcast, hG_sum], hG_sum⟩

-- SECTION 5: EXTENDED `H < f(3)` SHARED-BUDGET CONCAVITY & MOVING-EDGE RECEIVER (`Saito v10`)

/-- Shared-budget concavity `B_H''(r)`, LPF supply `f(v)`, width kernel `L(v)`, and moving-edge `δ_crit`. -/
noncomputable def sharedBudgetB2Deriv (v : ℝ) : ℝ := 2 - 12 * (v - 1) / ((6 - v) * (v - 2))
noncomputable def cubicSupplyF (v : ℝ) : ℝ := Real.log (v / 2) - (1 / 2 : ℝ) * Real.log (v - 1)
noncomputable def cubicSupplyL (v : ℝ) : ℝ := Real.log ((6 - v) / v)
noncomputable def movingEdgeDeltaCrit (B C_mov P_real : ℝ) : ℝ := (B + C_mov - P_real) / C_mov
/-- **7. Extended `H < f(3)` Shared-Budget Concavity (`(v - 1)^2 + 5 > 0`) & Orientation Frontier (`Saito v10`):** -/
theorem extended_shared_budget_concavity_and_orientation_frontier :
    (∀ v : ℝ, 0 < (v - 1) ^ 2 + 5) ∧ (∀ v : ℝ, v ≠ 2 → v ≠ 6 → sharedBudgetB2Deriv v = -(2 * ((v - 1) ^ 2 + 5)) / ((6 - v) * (v - 2))) ∧
    (∀ v : ℝ, 2 < v → v < 6 → sharedBudgetB2Deriv v < 0 ∧ (-6 / (v * (6 - v))) / ((v - 2) / (2 * v * (v - 1))) + 2 = sharedBudgetB2Deriv v) ∧
    (∀ v : ℝ, 2 < v → v < 3 → cubicSupplyF v < cubicSupplyF 3 ∧ cubicSupplyL 3 = 0 ∧ 0 < cubicSupplyL v + cubicSupplyF v - cubicSupplyF 3) ∧
    (∀ κ P I J_H H : ℝ, 0 ≤ κ → κ < 1 → (P - I ≥ -κ * (P + I) ↔ I ≤ ((1 + κ) / (1 - κ)) * P) ∧
      (P - I ≥ -κ * (P + I) → J_H ≤ I → P ≤ H ^ 2 / 2 → 2 * J_H ≤ ((1 + κ) / (1 - κ)) * H ^ 2)) := by
  have hid : ∀ v : ℝ, v ≠ 2 → v ≠ 6 → sharedBudgetB2Deriv v = -(2 * ((v - 1) ^ 2 + 5)) / ((6 - v) * (v - 2)) := fun v hv2 hv6 => by
    have h6v : 6 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv6); have hv2' : v - 2 ≠ 0 := sub_ne_zero.mpr hv2; unfold sharedBudgetB2Deriv; field_simp [h6v, hv2']; ring
  refine ⟨fun v => by linarith [sq_nonneg (v - 1)], hid, fun v hv2 hv6 => ?_, fun v hv2 hv3 => ?_, fun κ P I J_H H hκ0 hκ1 => ?_⟩
  · have hpos := div_pos (by linarith [sq_nonneg (v - 1)] : (0 : ℝ) < 2 * ((v - 1) ^ 2 + 5)) (mul_pos (by linarith : (0 : ℝ) < 6 - v) (by linarith : (0 : ℝ) < v - 2))
    have hneg : sharedBudgetB2Deriv v < 0 := by rw [hid v (by linarith) (by linarith), (show -(2 * ((v - 1) ^ 2 + 5)) / ((6 - v) * (v - 2)) = -((2 * ((v - 1) ^ 2 + 5)) / ((6 - v) * (v - 2))) by ring)]; linarith
    have hv0 : v ≠ 0 := (by linarith); have hv1 : v - 1 ≠ 0 := (by linarith); have hv2' : v - 2 ≠ 0 := (by linarith); have h6v : 6 - v ≠ 0 := (by linarith)
    exact ⟨hneg, by unfold sharedBudgetB2Deriv; field_simp [hv0, hv1, hv2', h6v]; ring⟩
  · have hL3 : cubicSupplyL 3 = 0 := by unfold cubicSupplyL; rw [(show ((6 : ℝ) - 3) / 3 = 1 by norm_num), Real.log_one]
    have hv_pos : 0 < v := (by linarith); have hv1_pos : 0 < v - 1 := (by linarith); have h6v_pos : 0 < 6 - v := (by linarith)
    have h32s_ne : (3 / 2 : ℝ) ^ 2 ≠ 0 := (by norm_num); have h32_ne : (3 / 2 : ℝ) ^ 2 / 2 ≠ 0 := (by norm_num)
    have hv2_ne : (v / 2) ^ 2 ≠ 0 := (pow_pos (div_pos hv_pos (by norm_num : (0 : ℝ) < 2)) 2).ne'
    have hlog_f : Real.log ((9 * (v - 1)) / (2 * v ^ 2)) = 2 * (cubicSupplyF 3 - cubicSupplyF v) := by
      rw [(show (9 * (v - 1)) / (2 * v ^ 2) = ((3 / 2 : ℝ) ^ 2 / 2) / ((v / 2) ^ 2 / (v - 1)) by field_simp [hv_pos.ne', hv1_pos.ne']; ring),
        Real.log_div h32_ne (div_ne_zero hv2_ne hv1_pos.ne'), Real.log_div h32s_ne (by norm_num), Real.log_div hv2_ne hv1_pos.ne', Real.log_pow, Real.log_pow]; unfold cubicSupplyF; rw [(show (3 : ℝ) - 1 = 2 by norm_num)]; push_cast; ring
    have hf_lt : cubicSupplyF v < cubicSupplyF 3 := by
      have hnum : 2 * v ^ 2 < 9 * (v - 1) := (by linarith [(show 9 * (v - 1) - 2 * v ^ 2 = (3 - v) * (2 * v - 3) by ring), mul_pos (by linarith : 0 < 3 - v) (by linarith : 0 < 2 * v - 3)])
      linarith [Real.log_pos ((one_lt_div (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos hv_pos 2))).mpr hnum)]
    have hLF_eq : cubicSupplyL v + cubicSupplyF v = Real.log ((6 - v) / 2) - (1 / 2 : ℝ) * Real.log (v - 1) := by
      unfold cubicSupplyL cubicSupplyF; have hm : Real.log ((6 - v) / v) + Real.log (v / 2) = Real.log ((6 - v) / 2) := (by rw [← Real.log_mul (div_pos h6v_pos hv_pos).ne' (div_pos hv_pos (by norm_num : (0 : ℝ) < 2)).ne', (show (6 - v) / v * (v / 2) = (6 - v) / 2 by field_simp [hv_pos.ne'])]); linarith
    have h6v2_ne : ((6 - v) / 2) ^ 2 ≠ 0 := (pow_pos (div_pos h6v_pos (by norm_num : (0 : ℝ) < 2)) 2).ne'
    have hlog_lf : Real.log ((2 * (6 - v) ^ 2) / (9 * (v - 1))) = 2 * (cubicSupplyL v + cubicSupplyF v - cubicSupplyF 3) := by
      rw [(show (2 * (6 - v) ^ 2) / (9 * (v - 1)) = ((6 - v) / 2) ^ 2 / (v - 1) / ((3 / 2 : ℝ) ^ 2 / 2) by field_simp [hv1_pos.ne']; ring),
        Real.log_div (div_ne_zero h6v2_ne hv1_pos.ne') h32_ne, Real.log_div h6v2_ne hv1_pos.ne', Real.log_div h32s_ne (by norm_num), Real.log_pow, Real.log_pow, hLF_eq]; unfold cubicSupplyF; rw [(show (3 : ℝ) - 1 = 2 by norm_num)]; push_cast; ring
    have hlf_pos : 0 < cubicSupplyL v + cubicSupplyF v - cubicSupplyF 3 := by
      have hnum : 9 * (v - 1) < 2 * (6 - v) ^ 2 := (by linarith [(show 2 * (6 - v) ^ 2 - 9 * (v - 1) = (3 - v) * (27 - 2 * v) by ring), mul_pos (by linarith : 0 < 3 - v) (by linarith : 0 < 27 - 2 * v)])
      linarith [Real.log_pos ((one_lt_div (mul_pos (by norm_num : (0 : ℝ) < 9) hv1_pos)).mpr hnum)]
    exact ⟨hf_lt, hL3, hlf_pos⟩
  · have h1m : 0 < 1 - κ := by linarith
    have hiff : P - I ≥ -κ * (P + I) ↔ I ≤ ((1 + κ) / (1 - κ)) * P := by
      rw [ge_iff_le, (show ((1 + κ) / (1 - κ)) * P = ((1 + κ) * P) / (1 - κ) by ring), le_div_iff₀ h1m]
      have hlin : (1 + κ) * P - I * (1 - κ) = (P - I) - (-κ * (P + I)) := (by ring); exact ⟨fun h => by linarith, fun h => by linarith⟩
    refine ⟨hiff, fun hor hJI hPH => ?_⟩
    have hI : I ≤ ((1 + κ) / (1 - κ)) * P := hiff.mp hor; linarith [mul_le_mul_of_nonneg_left hPH (div_nonneg (by linarith) h1m.le : 0 ≤ (1 + κ) / (1 - κ))]
/-- **8. Exact Moving-Edge Receiver Conservation (`1 - m_h = 1 - A_h + 2 S_h + Z_h`) & Critical Threshold (`Saito v10`):** -/
theorem moving_edge_signed_density_conservation_and_threshold :
    (∀ A_h I_h S_h Z_h m_h : ℝ, A_h = I_h + S_h + Z_h → m_h = I_h - S_h → 1 - m_h = 1 - A_h + 2 * S_h + Z_h) ∧
    (∀ B C_mov P_real δ : ℝ, 0 < C_mov → P_real - (B + (1 - δ) * C_mov) = C_mov * (δ - movingEdgeDeltaCrit B C_mov P_real) ∧
      (δ < movingEdgeDeltaCrit B C_mov P_real ↔ B + (1 - δ) * C_mov > P_real) ∧ (movingEdgeDeltaCrit B C_mov P_real < δ ↔ B + (1 - δ) * C_mov < P_real)) ∧
    (∀ B C_mov P_real A_h S_h Z_h : ℝ, movingEdgeDeltaCrit B C_mov P_real < 1 - A_h + 2 * S_h + Z_h ↔ movingEdgeDeltaCrit B C_mov P_real + A_h - 1 < 2 * S_h + Z_h) ∧
    (∀ K_h P m_h : ℝ, 0 < K_h → 0 < P → (1 / (K_h * P) < 1 - m_h ↔ 1 < K_h * P * (1 - m_h))) := by
  refine ⟨fun _ _ _ _ _ hA hm => by linarith, fun B C_mov P_real δ hC => ?_, fun _ _ _ _ _ _ => ⟨fun h => by linarith, fun h => by linarith⟩, fun K_h P m_h hKh hP => ?_⟩
  · have hdiff : P_real - (B + (1 - δ) * C_mov) = C_mov * (δ - movingEdgeDeltaCrit B C_mov P_real) := by unfold movingEdgeDeltaCrit; field_simp [hC.ne']; ring
    have hneg : C_mov * (δ - movingEdgeDeltaCrit B C_mov P_real) = -(C_mov * (movingEdgeDeltaCrit B C_mov P_real - δ)) := (by ring)
    exact ⟨hdiff, ⟨fun h => by linarith [mul_pos hC (by linarith : 0 < movingEdgeDeltaCrit B C_mov P_real - δ)],
      fun h => by by_contra hle; linarith [mul_nonneg hC.le (by linarith : 0 ≤ δ - movingEdgeDeltaCrit B C_mov P_real)]⟩,
      ⟨fun h => by linarith [mul_pos hC (by linarith : 0 < δ - movingEdgeDeltaCrit B C_mov P_real)],
      fun h => by by_contra hle; linarith [mul_nonneg hC.le (by linarith : 0 ≤ movingEdgeDeltaCrit B C_mov P_real - δ)]⟩⟩
  · have hKP : 0 < K_h * P := mul_pos hKh hP; exact ⟨fun h => by linarith [(div_lt_iff₀ hKP).mp h], fun h => (div_lt_iff₀ hKP).mpr (by linarith)⟩

-- SECTION 6: FORMAL GUARDRAILS `ERH-GUARD-03..07` & `DedekindArch0MovingEdgeBundle`

/-- **9. `ERH-GUARD-03` Pole-Killing `O_h(ε^2)` Suppression of a Real Siegel Zero (`β = 1 - ε`):** -/
theorem erh_guard_03_pole_killing_quadratic_suppression (ε : ℝ) :
    let z : ℝ := 1 / 2 - ε
    z ^ 2 - 1 / 4 = -(ε * (1 - ε)) ∧ (z ^ 2 - 1 / 4) ^ 2 = ε ^ 2 * (1 - ε) ^ 2 ∧ ((1 / 2 - (0 : ℝ)) ^ 2 - 1 / 4 = 0) ∧
    (0 < ε → ε < 1 / 2 → 0 < ε * (1 - ε) ∧ ε * (1 - ε) < ε ∧ (z ^ 2 - 1 / 4) ^ 2 < ε ^ 2) := by
  dsimp only; refine ⟨by ring, by ring, by norm_num, fun h0 hhalf => ?_⟩
  have hsq : ((1 / 2 - ε) ^ 2 - 1 / 4) ^ 2 = ε ^ 2 * (1 - ε) ^ 2 := (by ring)
  have h1m : (1 - ε) ^ 2 < 1 := by linarith [(show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring), mul_pos h0 (by linarith : 0 < 2 - ε)]
  exact ⟨mul_pos h0 (by linarith), by linarith [(show ε - ε * (1 - ε) = ε ^ 2 by ring), sq_pos_of_pos h0], by rw [hsq]; simpa only [mul_one] using mul_lt_mul_of_pos_left h1m (sq_pos_of_pos h0)⟩
/-- **10. `ERH-GUARD-04` Raw `B_3`/`B_7` Subcritical `c ≤ 1/9` Decay & Lag-14 All-Inert 1:1 Tie:** -/
theorem erh_guard_04_raw_b7_subcritical_and_lag14_tie :
    (∀ c D : ℝ, 0 < c → c ≤ 1 / 9 → 1 < Real.log D → let h := c * Real.log (Real.log D)
      0 < h ∧ Real.exp (9 * h) ≤ Real.log D ∧ Real.exp (9 * h) / (h ^ 7 * Real.log D) ≤ 1 / h ^ 7) ∧
    (∀ P b : ℝ, 0 < P → 0 < b → (∀ m : ℝ, 0 < 1 + 512 * P * m * b → (1 < 512 * P * b / (1 + 512 * P * m * b) ↔ 1 < 512 * P * b * (1 - m))) ∧
      512 * P * b / (1 + 512 * P * b) < 1) := by
  refine ⟨fun c D hc0 hc9 hlogD => ?_, fun P b hP hb => ⟨fun m hden => by rw [one_lt_div hden]; exact ⟨fun h => by linarith, fun h => by linarith⟩,
    (div_lt_one (by linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 512) hP) hb])).mpr (by linarith)⟩⟩
  dsimp only; have hlog2 : 0 < Real.log (Real.log D) := Real.log_pos hlogD; have hh : 0 < c * Real.log (Real.log D) := mul_pos hc0 hlog2
  have hexp : Real.exp (9 * (c * Real.log (Real.log D))) ≤ Real.log D :=
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (by linarith : 9 * c ≤ 1) hlog2.le, (show 9 * (c * Real.log (Real.log D)) = (9 * c) * Real.log (Real.log D) by ring)])).trans_eq (Real.exp_log (by linarith))
  have hh7 : 0 < (c * Real.log (Real.log D)) ^ 7 := pow_pos hh 7
  exact ⟨hh, hexp, by rw [div_le_div_iff₀ (mul_pos hh7 (by linarith : 0 < Real.log D)) hh7]; linarith [mul_le_mul_of_nonneg_right hexp hh7.le, (show (c * Real.log (Real.log D)) ^ 7 * Real.log D = Real.log D * (c * Real.log (Real.log D)) ^ 7 by ring)]⟩
/-- **11. `ERH-GUARD-05` Compact Autocorrelation 1:1 Continuum Tie & Spline Endpoint Leading-Coefficient Identity:** -/
theorem erh_guard_05_compact_autocorr_continuum_and_spline_tie :
    (∀ G_0 logD L_edge I_outer : ℝ, 0 < G_0 → 0 < logD → |L_edge - I_outer| ≤ 4 * G_0 →
      |L_edge - I_outer| / (G_0 * logD) ≤ 4 / logD ∧ (∀ ε : ℝ, 0 < ε → 4 / ε < logD → |L_edge - I_outer| / (G_0 * logD) < ε)) ∧
    (∀ ℓ : ℕ, ∀ d : ℝ, let m := 2 * ℓ + 1; let γ := d ^ 2 * (Nat.factorial ℓ : ℝ) ^ 2 / (Nat.factorial m : ℝ)
      2 ^ (m + 2) * γ * (Nat.factorial m : ℝ) = 2 ^ (2 * ℓ + 3) * (d * (Nat.factorial ℓ : ℝ)) ^ 2) := by
  refine ⟨fun G_0 logD L_edge I_outer hG0 hlogD hbd => ?_, fun ℓ d => ?_⟩
  · have h1 : |L_edge - I_outer| / (G_0 * logD) ≤ 4 / logD := by
      rw [div_le_div_iff₀ (mul_pos hG0 hlogD) hlogD]; linarith [mul_le_mul_of_nonneg_right hbd hlogD.le, (show 4 * (G_0 * logD) = 4 * G_0 * logD by ring)]
    exact ⟨h1, fun ε hε hbig => lt_of_le_of_lt h1 ((div_lt_iff₀ hlogD).mpr (by linarith [(div_lt_iff₀ hε).mp hbig]))⟩
  · dsimp only; have hm_ne : (Nat.factorial (2 * ℓ + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    rw [(show 2 * ℓ + 1 + 2 = 2 * ℓ + 3 by ring), mul_assoc, div_mul_cancel₀ _ hm_ne]; ring
/-- **12. `ERH-GUARD-06` Explicit-Pole Fixed-Bank Zero Leading Credit & `κ(c) > 1/2` Necessary Criterion:** -/
theorem erh_guard_06_explicit_pole_fixed_bank_zero_leading_credit :
    (∀ c κ : ℝ, 0 < c → let H := 1 / c + 1 / 2 - κ; 0 < H → (0 < 1 / H - c ↔ 1 / 2 < κ)) ∧
    (∀ c : ℝ, 0 < c → 1 / (1 / c + 1 / 2) - c = -(c ^ 2) / (2 + c) ∧ 1 / (1 / c + 1 / 2) - c < 0) ∧
    (∀ c : ℝ, 0 < c → 2 * (1 - Real.exp (-(c / 4))) / c < 1 / 2) ∧
    (∀ c κ₀ κ₁ : ℝ, let H₀ := 1 / c + 1 / 2 - κ₀; let H₁ := 1 / c + 1 / 2 - κ₁; H₀ ≠ 0 → H₁ ≠ 0 → (1 / H₁ - c) - (1 / H₀ - c) = (κ₁ - κ₀) / (H₀ * H₁)) := by
  refine ⟨fun c κ hc hH => ?_, fun c hc => ?_, fun c hc => ?_, fun c κ₀ κ₁ hH0 hH1 => ?_⟩
  · have hcH : c * (1 / c + 1 / 2 - κ) = 1 + c * (1 / 2 - κ) := by rw [(show c * (1 / c + 1 / 2 - κ) = 1 / c * c + c * (1 / 2 - κ) by ring), div_mul_cancel₀ _ hc.ne']
    have hiff : 0 < 1 / (1 / c + 1 / 2 - κ) - c ↔ c * (1 / c + 1 / 2 - κ) < 1 := ⟨fun h => (lt_div_iff₀ hH).mp (by linarith), fun h => by linarith [(lt_div_iff₀ hH).mpr h]⟩
    rw [hiff, hcH]; exact ⟨fun h => by by_contra hle; linarith [mul_nonneg hc.le (by linarith : 0 ≤ 1 / 2 - κ)], fun h => by linarith [mul_pos hc (by linarith : 0 < κ - 1 / 2), (show c * (1 / 2 - κ) = -(c * (κ - 1 / 2)) by ring)]⟩
  · have hH : 0 < 1 / c + 1 / 2 := add_pos (div_pos zero_lt_one hc) (by norm_num); have h2c : 0 < 2 + c := (by linarith)
    have heq : 1 / (1 / c + 1 / 2) - c = -(c ^ 2) / (2 + c) := by field_simp [hc.ne', hH.ne', h2c.ne']; ring
    exact ⟨heq, by rw [heq, (show -(c ^ 2) / (2 + c) = -(c ^ 2 / (2 + c)) by ring)]; linarith [div_pos (sq_pos_of_pos hc) h2c]⟩
  · have hexp : 1 - c / 4 < Real.exp (-(c / 4)) := (by linarith [Real.add_one_lt_exp (show -(c / 4) ≠ 0 by linarith)]); rw [div_lt_iff₀ hc]; linarith
  · set H₀ : ℝ := 1 / c + 1 / 2 - κ₀; set H₁ : ℝ := 1 / c + 1 / 2 - κ₁
    have hsub : H₀ - H₁ = κ₁ - κ₀ := (by dsimp only [H₀, H₁]; ring); rw [← hsub, eq_div_iff (mul_ne_zero hH0 hH1)]
    have h1 : (1 / H₁ - c - (1 / H₀ - c)) * (H₀ * H₁) = H₀ * (1 / H₁ * H₁) - (1 / H₀ * H₀) * H₁ := (by ring); rw [h1, div_mul_cancel₀ _ hH1, div_mul_cancel₀ _ hH0]; ring
/-- **13. `ERH-GUARD-07` Fixed-Support QAM Oversampling 1:1 Tie Invariance (`M`-Independent `4 / log D` Bound):** -/
theorem erh_guard_07_qam_oversampling_tie_invariance :
    (∀ (L_edge I_outer G_0 : ℕ → ℝ → ℝ) (logD : ℝ), 0 < logD → (∀ M : ℕ, ∀ h : ℝ, 0 < G_0 M h ∧ |L_edge M h - I_outer M h| ≤ 4 * G_0 M h) →
      ∀ M : ℕ, ∀ h : ℝ, |L_edge M h - I_outer M h| / (G_0 M h * logD) ≤ 4 / logD) ∧
    (∀ c D G_0 : ℝ, c ≤ 2 → 1 < Real.log D → 0 < G_0 → 4 * G_0 * (Real.exp (c * Real.log (Real.log D) / 2) - 1) ≤ 4 * G_0 * (Real.log D - 1) ∧
      4 * G_0 * (Real.exp (c * Real.log (Real.log D) / 2) - 1) < 4 * G_0 * Real.log D) ∧
    (∀ K_h P m_h : ℝ, 0 < K_h → 0 < P → (m_h = 1 → K_h * P * (1 - m_h) = 0 ∧ ¬ (1 < K_h * P * (1 - m_h))) ∧ (1 < K_h * P * (1 - m_h) → m_h < 1)) := by
  refine ⟨fun L_edge I_outer G_0 logD hlogD hbd M h =>
      (erh_guard_05_compact_autocorr_continuum_and_spline_tie.1 (G_0 M h) logD (L_edge M h) (I_outer M h) (hbd M h).1 hlogD (hbd M h).2).1,
    fun c D G_0 hc hlogD hG0 => ?_, fun K_h P m_h hKh hP => ⟨fun hm => by rw [hm]; exact ⟨by ring, by norm_num⟩,
      fun hgt => by by_contra hle; linarith [mul_nonneg (mul_pos hKh hP).le (by linarith : 0 ≤ m_h - 1), (show K_h * P * (1 - m_h) = -(K_h * P * (m_h - 1)) by ring)]⟩⟩
  have hlog2 : 0 < Real.log (Real.log D) := Real.log_pos hlogD
  have hexp : Real.exp (c * Real.log (Real.log D) / 2) ≤ Real.log D := (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (by linarith : c / 2 ≤ 1) hlog2.le, (show c * Real.log (Real.log D) / 2 = (c / 2) * Real.log (Real.log D) by ring)])).trans_eq (Real.exp_log (by linarith))
  exact ⟨mul_le_mul_of_nonneg_left (by linarith : Real.exp (c * Real.log (Real.log D) / 2) - 1 ≤ Real.log D - 1) (by linarith : 0 ≤ 4 * G_0),
    by linarith [mul_le_mul_of_nonneg_left (by linarith : Real.exp (c * Real.log (Real.log D) / 2) - 1 ≤ Real.log D - 1) (by linarith : 0 ≤ 4 * G_0), (show 4 * G_0 * (Real.log D - 1) = 4 * G_0 * Real.log D - 4 * G_0 by ring)]⟩

/-- Compact `28-M1a` master conformance bundle (`def`, not `abbrev`, for `.olean` budget). -/
def DedekindArch0MovingEdgeBundle : Prop :=
  (∀ D c_psi : ℝ, 0 < D → dedekindArchConst D c_psi + dedekindArch0Lift c_psi = primeEXArchConst D ∧ (c_psi ≤ 0 → 0 < dedekindArch0Lift c_psi)) ∧
  (∀ {n : ℕ} (W_full : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ), quadForm W_full x < 0 →
    ∀ D_kor : Matrix (Fin n) (Fin n) ℝ, 0 < quadForm D_kor x → 1 < |quadForm (W_full - D_kor) x / quadForm D_kor x|) ∧
  (∀ {D m : ℕ} (q : Fin m → ℕ), 2 ≤ D → 4 ≤ m → (∀ j : Fin m, D ^ 2 < q j) → D ^ 8 < D ^ 9 ∧ D ^ 9 < nativeResetPeriod D q ∧ D ^ 8 / nativeResetPeriod D q = 0) ∧
  (∀ R s x γ : ℝ, 0 < R → 0 < x → s - 1 ≤ x → x ≤ s → dedekindStripHeightFn R x ≤ γ ^ 2 → min (dedekindStripHeightFn R (s - 1)) (dedekindStripHeightFn R s) ≤ γ ^ 2) ∧
  (∀ {n : ℕ} (W_mat W_inv : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) (F_raw : ℝ),
    W_matᵀ = W_mat → (∀ v : Fin n → ℝ, v ≠ 0 → 0 < quadForm W_mat v) → W_mat * W_inv = 1 →
    ((∃ x : Fin n → ℝ, quadForm W_mat x - 2 * F_raw ^ 2 * (dotProduct C x) ^ 2 < 0) ↔ 1 < 2 * F_raw ^ 2 * dotProduct C (W_inv *ᵥ C))) ∧
  (∀ D x : ℕ, x ≤ D ^ 6 → (∀ p : ℕ, Nat.Prime p → p ∣ x → D ^ 2 < p) → properSourceRank x ≤ 1) ∧
  (∀ v : ℝ, 2 < v → v < 3 → sharedBudgetB2Deriv v < 0 ∧ 0 < cubicSupplyL v + cubicSupplyF v - cubicSupplyF 3) ∧
  (∀ B C_mov P_real δ : ℝ, 0 < C_mov → (δ < movingEdgeDeltaCrit B C_mov P_real ↔ B + (1 - δ) * C_mov > P_real)) ∧
  (∀ c : ℝ, 0 < c → 2 * (1 - Real.exp (-(c / 4))) / c < 1 / 2)
/-- **14. Master Summary Theorem (`28-M1a`):** unconditional proof of `DedekindArch0MovingEdgeBundle`. -/
theorem dedekindArch0MovingEdgeBundle_holds : DedekindArch0MovingEdgeBundle :=
  ⟨fun D c_psi hD => let h := dedekind_arch0_noncircular_contraction_lift hD c_psi (n := 0) 0 0 0 0; ⟨h.1, h.2.2.2.1⟩,
    fun W_full x hx D_kor hD => ((r38_guard_w1_01_indefinite_form_not_rescuable_by_metric_reweighting W_full x hx).2.2.1 D_kor hD).2.2.1,
    fun q hD hm4 hq => (native_reset_wave_abundance_bisection_and_sparse_amplitude_floor hD q hq).2.2.2.1 hm4,
    fun R s x γ hR hx hlo hhi => (explicit_pole_dedekind_strip_height_concavity.2.2.1 R s x γ hR hx hlo hhi).2,
    fun W_mat W_inv C F_raw hWT hW_pd hWI => (raw_entire_L_even_rankOne_dichotomy_iff W_mat W_inv C F_raw hWT hW_pd hWI).2.2.2.2.1,
    cubicShell_properSource_rank_collapse_and_geode_identity.2.1,
    fun v hv2 hv3 => ⟨(extended_shared_budget_concavity_and_orientation_frontier.2.2.1 v hv2 (by linarith)).1,
      (extended_shared_budget_concavity_and_orientation_frontier.2.2.2.1 v hv2 hv3).2.2⟩,
    fun B C_mov P_real δ hC => (moving_edge_signed_density_conservation_and_threshold.2.1 B C_mov P_real δ hC).2.1,
    erh_guard_06_explicit_pole_fixed_bank_zero_leading_credit.2.2.1⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.DedekindArch0MovingEdgeAndCubicShellBridge
