module

public import RiemannHypothesis.Research.DedekindArch0MovingEdgeAndCubicShellBridge

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SmoothedDedekindArch0AndWeilKernelBridge

set_option autoImplicit false

open scoped BigOperators Matrix
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothInverseFlickerWeilDCACBridge (quadForm)
open ExactFlickerTheorem.RiemannHypothesis.Research.TypedFPSKSchurContractionAndNewtonianTailBridge (revMat whitened_contraction_quadForm_iff congruence_preserves_whitened_contraction)
open ExactFlickerTheorem.RiemannHypothesis.Research.DedekindArch0MovingEdgeAndCubicShellBridge (dedekindArch0Lift dedekind_arch0_noncircular_contraction_lift movingEdgeDeltaCrit moving_edge_signed_density_conservation_and_threshold)

@[expose] public section

/-! # Run 29 (`29-M3b`) — Smoothed Dedekind `Arch0`, Positive-Shift Congruence & Weil Kernel Bridge
Quarantined `ℝ` bridge (`LAW-5`, `< 415`L, `.olean < 200 KiB`; single import via `28-M1a`):
1. Exact port of Saito v12 `PositiveShiftCongruenceBridge` (`taper_onto`, `quotient_range`, `two_sides`, `signed_groups`);
2. Direct `quadForm (T * W * T) v = quadForm W (T *ᵥ v)` congruence, two-sided contraction invariance, `D_kor_arch0` weld,
   and universal positive reversal-symmetric `quadTaper n` (specializing to Saito v12's `15`-shift `u = j + 1` grid);
3. Exact `5040×` (`7!`) literal-vs-archived Run 38 DFT/Weil scaling theorem and `c > 0` continuous-band invariance;
4. Exact fixed-form moving-edge break-even identity `C * (δ_w - δ_crit_w) = P_real - W` and `P_real < W ↔ δ_w < δ_crit_w`;
5. Formal guardrails `ERH-GUARD-08` (both reversal sectors `E_+`, `E_-`) and `ERH-GUARD-09` (archived `m = 7` shell
   emptiness `< D^2` for all `D ≥ 163, c ≤ 1/3`, plus fixed-vector `> 24.9M → < 37.9k` drop illusion) and master bundle. -/

private lemma dotProduct_mulVec_transpose_loc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v u : Fin n → ℝ) :
    dotProduct v (A *ᵥ u) = dotProduct (Aᵀ *ᵥ v) u := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private lemma diagMat_transpose {n : ℕ} (w : Fin n → ℝ) : (Matrix.diagonal w)ᵀ = Matrix.diagonal w := by
  apply Matrix.ext; intro i j; rw [Matrix.transpose_apply]; by_cases hij : i = j
  · subst hij; rfl
  · simp [Matrix.diagonal_apply_ne, hij, Ne.symm hij]
private lemma diagMat_mulVec {n : ℕ} (w v : Fin n → ℝ) : Matrix.diagonal w *ᵥ v = fun i => w i * v i := by
  funext i; simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [Matrix.diagonal_apply_ne, hji.symm]) (fun hi => absurd (Finset.mem_univ i) hi)]; simp
private lemma diagMat_mul_inv {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) :
    Matrix.diagonal w * Matrix.diagonal (fun i => (w i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; apply Matrix.ext; intro i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hw i)]
  · simp [Matrix.diagonal_apply_ne, hij]
private lemma diagMat_inv_mul {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) :
    Matrix.diagonal (fun i => (w i)⁻¹) * Matrix.diagonal w = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; apply Matrix.ext; intro i j; by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (hw i)]
  · simp [Matrix.diagonal_apply_ne, hij]
private lemma mulVec_ne_zero_iff_of_left_inv {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hBA : B * A = 1) (v : Fin n → ℝ) :
    A *ᵥ v ≠ 0 ↔ v ≠ 0 :=
  ⟨fun h hv => h (by rw [hv, Matrix.mulVec_zero]),
   fun hv h0 => hv (by have := congrArg (B *ᵥ ·) h0; rwa [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_zero] at this)⟩
private lemma quadForm_diagonal {n : ℕ} (w v : Fin n → ℝ) :
    quadForm (Matrix.diagonal w) v = ∑ i : Fin n, w i * (v i) ^ 2 := by
  unfold quadForm; rw [diagMat_mulVec]; simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma revMat_comm_diagMat_of_sym {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i j : Fin n, i.val + j.val + 1 = n → w i = w j) :
    revMat n * Matrix.diagonal w = Matrix.diagonal w * revMat n := by
  apply Matrix.ext; intro i j; simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single j (fun k _ hkj => by simp [Matrix.diagonal_apply_ne, hkj]) (fun hj => absurd (Finset.mem_univ j) hj),
      Finset.sum_eq_single i (fun k _ hki => by simp [Matrix.diagonal_apply_ne, hki.symm]) (fun hi => absurd (Finset.mem_univ i) hi)]
  by_cases hij : i.val + j.val + 1 = n
  · simp [revMat, hij, hw i j hij]
  · simp [revMat, hij]
private lemma revMat_mulVec_of_sym {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i j : Fin n, i.val + j.val + 1 = n → v i = v j) :
    revMat n *ᵥ v = v := by
  funext i; simp only [Matrix.mulVec, dotProduct, revMat, Matrix.of_apply]
  let j₀ : Fin n := ⟨n - 1 - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.zero_lt_one)⟩
  have hj0 : i.val + j₀.val + 1 = n := by
    have h1 := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt); have h2 := Nat.add_sub_of_le (Nat.le_sub_one_of_lt i.isLt)
    show i.val + (n - 1 - i.val) + 1 = n; linarith
  rw [Finset.sum_eq_single j₀]
  · rw [ite_eq_left hj0, one_mul]; exact (hv i j₀ hj0).symm
  · intro j _ hne; rw [ite_eq_right (fun h => hne (Fin.ext (by linarith))), zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
private lemma twoSided_iff_whitened_abs_lt_one {n : ℕ} (D₀ W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (hD : 0 < quadForm D₀ x) :
    (0 < quadForm W x ∧ quadForm W x < 2 * quadForm D₀ x) ↔ |quadForm (W - D₀) x / quadForm D₀ x| < 1 := by
  have hwc := whitened_contraction_quadForm_iff D₀ (W - D₀) x hD; rw [add_sub_cancel D₀ W] at hwc; exact hwc.1.trans hwc.2

-- SECTION 1: PORT OF SAITO V12 `PositiveShiftCongruenceBridge` (`4` THEOREMS)
/-- **1. `taper_onto`:** A physical taper that is nonzero on every sampled shift is surjective. -/
theorem taper_onto {ι : Type*} (a : ι → ℝ) (ha : ∀ j, a j ≠ 0) :
    Function.Surjective (fun x : ι → ℝ => fun j => a j * x j) := by
  intro y; refine ⟨fun j => y j / a j, ?_⟩; funext j; exact (mul_comm (a j) (y j / a j)).trans (div_mul_cancel₀ (y j) (ha j))
/-- **2. `quotient_range`:** Homogeneous form ratio ranges are invariant under surjective pullback. -/
theorem quotient_range {V : Type*} (T : V → V) (h : Function.Surjective T) (q b : V → ℝ) :
    Set.range (fun x => q (T x) / b (T x)) = Set.range (fun y => q y / b y) := by
  ext t; exact ⟨fun ⟨x, hx⟩ => ⟨T x, hx⟩, fun ⟨y, hy⟩ => by obtain ⟨x, hx⟩ := h y; exact ⟨x, by dsimp only; rw [hx]; exact hy⟩⟩
/-- **3. `two_sides`:** Exact lower/upper pencil complementarity `W + (2 D - W) = 2 D`. -/
theorem two_sides (D W : ℝ) : W + (2 * D - W) = 2 * D := by ring
/-- **4. `signed_groups`:** Signed receiver conservation for a common positive window normalization. -/
theorem signed_groups (A S Z I : ℝ) (h : A = I + S + Z) : 1 - (I - S) = 1 - A + 2 * S + Z := by rw [h]; ring

-- SECTION 2: `quadForm` DIAGONAL CONGRUENCE, CONTRACTION & `15`-SHIFT TAPER
/-- Positive reversal-symmetric quadratic taper `u * (n + 1 - u)` at physical shift `u = j + 1`. -/
noncomputable def quadTaper (n : ℕ) (j : Fin n) : ℝ :=
  ((j.val + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ))
/-- **5. Diagonal Congruence Pullback on `quadForm` (`quadForm (T * W * T) v = quadForm W (T *ᵥ v)`):** -/
theorem diagTaper_quadForm_pullback {n : ℕ} (w : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    let T := Matrix.diagonal w
    Tᵀ = T ∧ T *ᵥ v = (fun i => w i * v i) ∧
    quadForm (T * W * T) v = quadForm W (T *ᵥ v) ∧ quadForm (T * W * T) v = quadForm W (fun i => w i * v i) := by
  dsimp only; set T := Matrix.diagonal w
  have hTT : Tᵀ = T := diagMat_transpose w; have hmv : T *ᵥ v = fun i => w i * v i := diagMat_mulVec w v
  have hpull : quadForm (T * W * T) v = quadForm W (T *ᵥ v) := by
    unfold quadForm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose_loc, hTT]
  exact ⟨hTT, hmv, hpull, hmv ▸ hpull⟩
/-- **6. Positive Diagonal Congruence Preserves Generalized Rayleigh Ranges & Two-Sided Contraction:** -/
theorem positive_diagTaper_preserves_contraction_and_rayleigh {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (D₀ W : Matrix (Fin n) (Fin n) ℝ) :
    let T := Matrix.diagonal w; let U := Matrix.diagonal (fun i => (w i)⁻¹)
    U * T = 1 ∧ T * U = 1 ∧ T * ((2 : ℝ) • D₀ - W) * T = (2 : ℝ) • (T * D₀ * T) - T * W * T ∧
    (∀ v : Fin n → ℝ, quadForm (T * W * T) v + quadForm (T * ((2 : ℝ) • D₀ - W) * T) v = 2 * quadForm (T * D₀ * T) v) ∧
    Set.range (fun v => quadForm (T * W * T) v / quadForm (T * D₀ * T) v) = Set.range (fun y => quadForm W y / quadForm D₀ y) ∧
    Set.range (fun v => quadForm (T * ((2 : ℝ) • D₀ - W) * T) v / quadForm (T * D₀ * T) v) =
      Set.range (fun y => quadForm ((2 : ℝ) • D₀ - W) y / quadForm D₀ y) ∧
    ((∀ x : Fin n → ℝ, x ≠ 0 → 0 < quadForm D₀ x ∧ 0 < quadForm W x ∧ quadForm W x < 2 * quadForm D₀ x) ↔
      (∀ y : Fin n → ℝ, y ≠ 0 → 0 < quadForm (T * D₀ * T) y ∧ 0 < quadForm (T * W * T) y ∧ quadForm (T * W * T) y < 2 * quadForm (T * D₀ * T) y)) ∧
    ((∀ x : Fin n → ℝ, x ≠ 0 → 0 < quadForm D₀ x ∧ |quadForm (W - D₀) x / quadForm D₀ x| < 1) ↔
      (∀ y : Fin n → ℝ, y ≠ 0 → 0 < quadForm (T * D₀ * T) y ∧ |quadForm (T * W * T - T * D₀ * T) y / quadForm (T * D₀ * T) y| < 1)) ∧
    (∀ {D : ℝ}, 0 < D → ∀ (c_psi : ℝ) (D_plus G_0 : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      let D_kor := D_plus + dedekindArch0Lift c_psi • G_0
      quadForm (T * D_kor * T) v = quadForm D_plus (T *ᵥ v) + dedekindArch0Lift c_psi * quadForm G_0 (T *ᵥ v)) := by
  dsimp only; set T := Matrix.diagonal w; set U := Matrix.diagonal (fun i => (w i)⁻¹)
  have hne : ∀ i, w i ≠ 0 := fun i => (hw i).ne'
  have hUT : U * T = 1 := diagMat_inv_mul w hne; have hTU : T * U = 1 := diagMat_mul_inv w hne; have hTT : Tᵀ = T := diagMat_transpose w
  have h2eq : T * ((2 : ℝ) • D₀ - W) * T = (2 : ℝ) • (T * D₀ * T) - T * W * T := by rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hsurj : Function.Surjective (fun v : Fin n → ℝ => T *ᵥ v) := by dsimp only [T]; simpa only [diagMat_mulVec] using taper_onto w hne
  have hM_eq : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), quadForm (T * M * T) v = quadForm M (T *ᵥ v) :=
    fun M v => (diagTaper_quadForm_pullback w M v).2.2.1
  have hcw := congruence_preserves_whitened_contraction D₀ W T U hUT hTU; rw [hTT] at hcw
  have hwhit : (∀ x : Fin n → ℝ, x ≠ 0 → 0 < quadForm D₀ x ∧ |quadForm (W - D₀) x / quadForm D₀ x| < 1) ↔
      (∀ y : Fin n → ℝ, y ≠ 0 → 0 < quadForm (T * D₀ * T) y ∧ |quadForm (T * W * T - T * D₀ * T) y / quadForm (T * D₀ * T) y| < 1) :=
    ⟨fun h y hy => let ⟨hD, h1, h2⟩ := hcw.mp (fun x hx => let ⟨hD, ha⟩ := h x hx; ⟨hD, (twoSided_iff_whitened_abs_lt_one D₀ W x hD).mpr ha⟩) y hy
      ⟨hD, (twoSided_iff_whitened_abs_lt_one (T * D₀ * T) (T * W * T) y hD).mp ⟨h1, h2⟩⟩,
     fun h x hx => let ⟨hD, h1, h2⟩ := hcw.mpr (fun y hy => let ⟨hD, ha⟩ := h y hy; ⟨hD, (twoSided_iff_whitened_abs_lt_one (T * D₀ * T) (T * W * T) y hD).mpr ha⟩) x hx
      ⟨hD, (twoSided_iff_whitened_abs_lt_one D₀ W x hD).mp ⟨h1, h2⟩⟩⟩
  refine ⟨hUT, hTU, h2eq, fun v => ?_, ?_, ?_, hcw, hwhit, fun hD c_psi D_plus G_0 v => ?_⟩
  · rw [h2eq, show quadForm ((2 : ℝ) • (T * D₀ * T) - T * W * T) v = 2 * quadForm (T * D₀ * T) v - quadForm (T * W * T) v by
      simp only [quadForm, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]]
    exact two_sides (quadForm (T * D₀ * T) v) (quadForm (T * W * T) v)
  · simp_rw [hM_eq W, hM_eq D₀]; exact quotient_range (fun v => T *ᵥ v) hsurj (quadForm W) (quadForm D₀)
  · simp_rw [hM_eq ((2 : ℝ) • D₀ - W), hM_eq D₀]; exact quotient_range (fun v => T *ᵥ v) hsurj (quadForm ((2 : ℝ) • D₀ - W)) (quadForm D₀)
  · rw [hM_eq]; exact (dedekind_arch0_noncircular_contraction_lift hD c_psi D_plus G_0 W (T *ᵥ v)).2.2.2.2.1
/-- **7. Universal Positive Reversal-Symmetric Quadratic Taper (`quadTaper n`, `15`-Shift Witness):** -/
theorem quadTaper_positive_and_reversal_symmetric (n : ℕ) :
    (∀ j : Fin n, 0 < quadTaper n j) ∧ (∀ i j : Fin n, i.val + j.val + 1 = n → quadTaper n i = quadTaper n j) ∧
    revMat n * Matrix.diagonal (quadTaper n) = Matrix.diagonal (quadTaper n) * revMat n ∧
    (quadTaper 15 ⟨0, by norm_num⟩ = 15 ∧ quadTaper 15 ⟨7, by norm_num⟩ = 64 ∧ quadTaper 15 ⟨14, by norm_num⟩ = 15) := by
  have hpos : ∀ j : Fin n, 0 < quadTaper n j := fun j => by
    unfold quadTaper; have h1 : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := (by exact_mod_cast Nat.succ_pos j.val)
    have h2 : ((j.val + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := (by exact_mod_cast Nat.succ_lt_succ j.isLt); exact mul_pos h1 (by linarith)
  have hsym : ∀ i j : Fin n, i.val + j.val + 1 = n → quadTaper n i = quadTaper n j := fun i j hij => by
    unfold quadTaper; have hijR : (i.val : ℝ) + (j.val : ℝ) + 1 = (n : ℝ) := (by exact_mod_cast hij)
    push_cast; rw [show (j.val : ℝ) = (n : ℝ) - (i.val : ℝ) - 1 by linarith]; ring
  exact ⟨hpos, hsym, revMat_comm_diagMat_of_sym (quadTaper n) hsym,
    ⟨by unfold quadTaper; dsimp only; norm_num, by unfold quadTaper; dsimp only; norm_num, by unfold quadTaper; dsimp only; norm_num⟩⟩

-- SECTION 3: EXACT `5040×` RUN 38 DFT/WEIL SCALING & CONTINUOUS-BAND INVARIANCE
/-- **8. General Positive-Scale (`c > 0`) Rayleigh & Continuous-Band Scale Invariance:** -/
theorem positive_scale_rayleigh_and_band_invariance {n : ℕ} {c : ℝ} (hc : 0 < c)
    (D₀ W E_cont : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (E_disc : ℝ) :
    quadForm (c • W) v = c * quadForm W v ∧ quadForm (c • W) v / quadForm (c • D₀) v = quadForm W v / quadForm D₀ v ∧
    quadForm (c • ((2 : ℝ) • D₀ - W)) v / quadForm (c • D₀) v = quadForm ((2 : ℝ) • D₀ - W) v / quadForm D₀ v ∧
    quadForm (c • (W - D₀)) v / quadForm (c • D₀) v = quadForm (W - D₀) v / quadForm D₀ v ∧
    quadForm (c • E_cont) v / quadForm (c • W) v = quadForm E_cont v / quadForm W v ∧
    quadForm (c • W) v / quadForm (c • E_cont) v = quadForm W v / quadForm E_cont v ∧
    E_disc / quadForm W v = c * (E_disc / quadForm (c • W) v) ∧ quadForm (c • W) v / E_disc = c * (quadForm W v / E_disc) ∧
    ((0 < quadForm D₀ v ∧ 0 < quadForm W v ∧ quadForm W v < 2 * quadForm D₀ v) ↔
      (0 < quadForm (c • D₀) v ∧ 0 < quadForm (c • W) v ∧ quadForm (c • W) v < 2 * quadForm (c • D₀) v)) := by
  have hq : ∀ M : Matrix (Fin n) (Fin n) ℝ, quadForm (c • M) v = c * quadForm M v := fun M => by
    simp only [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨hq W, by rw [hq W, hq D₀, mul_div_mul_left _ _ hc.ne'], by rw [hq _, hq D₀, mul_div_mul_left _ _ hc.ne'],
    by rw [hq _, hq D₀, mul_div_mul_left _ _ hc.ne'], by rw [hq E_cont, hq W, mul_div_mul_left _ _ hc.ne'],
    by rw [hq W, hq E_cont, mul_div_mul_left _ _ hc.ne'], by rw [hq W, mul_div_assoc', mul_div_mul_left _ _ hc.ne'],
    by rw [hq W, mul_div_assoc], by rw [hq D₀, hq W]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨mul_pos hc h1, mul_pos hc h2, by nlinarith⟩,
      fun ⟨h1, h2, h3⟩ => ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩⟩
/-- **9. Exact `5040×` (`7!`) Run 38 Literal-vs-Archived DFT/Weil Scaling Theorem:** -/
theorem run38_5040x_literal_vs_archived_scaling {n : ℕ}
    (D_arch W_arch E_cont_arch : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (E_disc : ℝ) :
    let D_lit := (5040 : ℝ)⁻¹ • D_arch; let W_lit := (5040 : ℝ)⁻¹ • W_arch; let E_cont_lit := (5040 : ℝ)⁻¹ • E_cont_arch
    (Nat.factorial 7 : ℝ) = 5040 ∧ (5040 : ℝ) • W_lit = W_arch ∧
    E_disc / quadForm W_lit v = 5040 * (E_disc / quadForm W_arch v) ∧ quadForm W_arch v / E_disc = 5040 * (quadForm W_lit v / E_disc) ∧
    quadForm E_cont_lit v / quadForm W_lit v = quadForm E_cont_arch v / quadForm W_arch v ∧
    quadForm W_lit v / quadForm D_lit v = quadForm W_arch v / quadForm D_arch v ∧
    quadForm ((2 : ℝ) • D_lit - W_lit) v / quadForm D_lit v = quadForm ((2 : ℝ) • D_arch - W_arch) v / quadForm D_arch v := by
  dsimp only; set D_lit := (5040 : ℝ)⁻¹ • D_arch; set W_lit := (5040 : ℝ)⁻¹ • W_arch; set E_cont_lit := (5040 : ℝ)⁻¹ • E_cont_arch
  have h5040 : (0 : ℝ) < 5040 := by norm_num
  have hrec : ∀ M : Matrix (Fin n) (Fin n) ℝ, (5040 : ℝ) • ((5040 : ℝ)⁻¹ • M) = M := fun M => by rw [smul_smul, mul_inv_cancel₀ h5040.ne', one_smul]
  have hD : (5040 : ℝ) • D_lit = D_arch := hrec D_arch; have hW : (5040 : ℝ) • W_lit = W_arch := hrec W_arch; have hE : (5040 : ℝ) • E_cont_lit = E_cont_arch := hrec E_cont_arch
  have h2 : (5040 : ℝ) • ((2 : ℝ) • D_lit - W_lit) = (2 : ℝ) • D_arch - W_arch := by rw [smul_sub, smul_smul, mul_comm (5040 : ℝ) 2, ← smul_smul, hD, hW]
  have hsc := positive_scale_rayleigh_and_band_invariance h5040 D_lit W_lit E_cont_lit v E_disc; rw [hD, hW, hE, h2] at hsc
  exact ⟨by simp only [Nat.factorial]; push_cast; norm_num, hW, hsc.2.2.2.2.2.2.1, hsc.2.2.2.2.2.2.2.1, hsc.2.2.2.2.1.symm, hsc.2.1.symm, hsc.2.2.1.symm⟩

-- SECTION 4: EXACT FIXED-FORM BREAK-EVEN IDENTITY `C (δ_w - δ_crit,w) = P_real - W`
/-- Weighted moving-edge defect `δ_w = 1 - R_w / C` and fixed-form critical threshold `δ_crit,w` (`B_w = W - R_w`). -/
noncomputable def weightedMovingEdgeDefect (R_w C : ℝ) : ℝ := 1 - R_w / C
noncomputable def fixedFormDeltaCrit (W R_w C P_real : ℝ) : ℝ := movingEdgeDeltaCrit (W - R_w) C P_real
/-- **10. Exact Fixed-Form Break-Even Identity `C * (δ_w - δ_crit_w) = P_real - W` & Sign Equivalence (`C > 0`):** -/
theorem fixedForm_breakEven_identity_and_sign_equiv (W R_w C P_real : ℝ) (hC : 0 < C) :
    let δ_w := weightedMovingEdgeDefect R_w C; let δ_crit_w := fixedFormDeltaCrit W R_w C P_real
    C * (δ_w - δ_crit_w) = P_real - W ∧ (P_real < W ↔ δ_w < δ_crit_w) ∧ (W < P_real ↔ δ_crit_w < δ_w) ∧ (P_real = W ↔ δ_w = δ_crit_w) ∧
    (∀ R₂ C₂ : ℝ, 0 < C₂ → C * (δ_w - δ_crit_w) = C₂ * (weightedMovingEdgeDefect R₂ C₂ - fixedFormDeltaCrit W R₂ C₂ P_real) ∧
      (δ_w < δ_crit_w ↔ weightedMovingEdgeDefect R₂ C₂ < fixedFormDeltaCrit W R₂ C₂ P_real)) ∧
    (∀ α : ℝ, 0 < α → weightedMovingEdgeDefect (α * R_w) (α * C) = δ_w) ∧
    (∀ H : ℝ, 0 < H → weightedMovingEdgeDefect (R_w / H) C = weightedMovingEdgeDefect R_w (H * C)) ∧
    (∀ A I S Z : ℝ, A = I + S + Z → R_w / C = I - S → δ_w = 1 - A + 2 * S + Z) := by
  dsimp only
  have hid_any : ∀ R C' : ℝ, 0 < C' → C' * (weightedMovingEdgeDefect R C' - fixedFormDeltaCrit W R C' P_real) = P_real - W := fun R C' hC' => by
    have h1 : C' * (R / C') = R := (mul_comm C' (R / C')).trans (div_mul_cancel₀ R hC'.ne')
    have h2 : C' * ((W - R + C' - P_real) / C') = W - R + C' - P_real := (mul_comm C' _).trans (div_mul_cancel₀ _ hC'.ne')
    unfold weightedMovingEdgeDefect fixedFormDeltaCrit movingEdgeDeltaCrit; rw [mul_sub, mul_sub, mul_one, h1, h2]; ring
  have hlt_any : ∀ R C' : ℝ, 0 < C' → (P_real < W ↔ weightedMovingEdgeDefect R C' < fixedFormDeltaCrit W R C' P_real) := fun R C' hC' => by
    have hid' := hid_any R C' hC'; constructor
    · intro h; by_contra hge; linarith [mul_nonneg hC'.le (by linarith : 0 ≤ weightedMovingEdgeDefect R C' - fixedFormDeltaCrit W R C' P_real), hid']
    · intro h; linarith [mul_pos hC' (by linarith : 0 < fixedFormDeltaCrit W R C' P_real - weightedMovingEdgeDefect R C'), hid',
        show C' * (fixedFormDeltaCrit W R C' P_real - weightedMovingEdgeDefect R C') = -(C' * (weightedMovingEdgeDefect R C' - fixedFormDeltaCrit W R C' P_real)) by ring]
  have hid := hid_any R_w C hC; have hlt := hlt_any R_w C hC
  have hgt : W < P_real ↔ fixedFormDeltaCrit W R_w C P_real < weightedMovingEdgeDefect R_w C := ⟨fun h => by
    by_contra hle; linarith [mul_nonneg hC.le (by linarith : 0 ≤ fixedFormDeltaCrit W R_w C P_real - weightedMovingEdgeDefect R_w C), hid,
      show C * (fixedFormDeltaCrit W R_w C P_real - weightedMovingEdgeDefect R_w C) = -(C * (weightedMovingEdgeDefect R_w C - fixedFormDeltaCrit W R_w C P_real)) by ring],
    fun h => by linarith [mul_pos hC (by linarith : 0 < weightedMovingEdgeDefect R_w C - fixedFormDeltaCrit W R_w C P_real), hid]⟩
  have heq : P_real = W ↔ weightedMovingEdgeDefect R_w C = fixedFormDeltaCrit W R_w C P_real :=
    ⟨fun h => (mul_eq_zero.mp (by linarith : C * (weightedMovingEdgeDefect R_w C - fixedFormDeltaCrit W R_w C P_real) = 0)).elim (fun h0 => absurd h0 hC.ne') (fun h0 => by linarith),
     fun h => by rw [h, sub_self, mul_zero] at hid; linarith⟩
  refine ⟨hid, hlt, hgt, heq, fun R₂ C₂ hC₂ => ⟨hid.trans (hid_any R₂ C₂ hC₂).symm, hlt.symm.trans (hlt_any R₂ C₂ hC₂)⟩,
    fun α hα => by unfold weightedMovingEdgeDefect; rw [mul_div_mul_left _ _ hα.ne'],
    fun H _ => by unfold weightedMovingEdgeDefect; rw [div_div],
    fun A I S Z hA hR => by unfold weightedMovingEdgeDefect; rw [hR]; exact moving_edge_signed_density_conservation_and_threshold.1 A I S Z (I - S) hA rfl⟩

-- SECTION 5: FORMAL GUARDRAILS `ERH-GUARD-08`, `ERH-GUARD-09` & MASTER BUNDLE
/-- **11. `ERH-GUARD-08` Positive Diagonal Congruence Reversal-Sector Spectral Invariance (`E_+` & `E_-`):** -/
theorem erh_guard_08_positive_diag_congruence_sector_invariance {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hsym : ∀ i j : Fin n, i.val + j.val + 1 = n → w i = w j) (D₀ W : Matrix (Fin n) (Fin n) ℝ) :
    let T := Matrix.diagonal w; let U := Matrix.diagonal (fun i => (w i)⁻¹); let J := revMat n
    (J * T = T * J ∧ J * U = U * J) ∧
    Set.range (fun x : {v : Fin n → ℝ // J *ᵥ v = v} => quadForm (T * W * T) x.1 / quadForm (T * D₀ * T) x.1) =
      Set.range (fun y : {v : Fin n → ℝ // J *ᵥ v = v} => quadForm W y.1 / quadForm D₀ y.1) ∧
    Set.range (fun x : {v : Fin n → ℝ // J *ᵥ v = v} => quadForm (T * ((2 : ℝ) • D₀ - W) * T) x.1 / quadForm (T * D₀ * T) x.1) =
      Set.range (fun y : {v : Fin n → ℝ // J *ᵥ v = v} => quadForm ((2 : ℝ) • D₀ - W) y.1 / quadForm D₀ y.1) ∧
    Set.range (fun x : {v : Fin n → ℝ // J *ᵥ v = -v} => quadForm (T * W * T) x.1 / quadForm (T * D₀ * T) x.1) =
      Set.range (fun y : {v : Fin n → ℝ // J *ᵥ v = -v} => quadForm W y.1 / quadForm D₀ y.1) ∧
    Set.range (fun x : {v : Fin n → ℝ // J *ᵥ v = -v} => quadForm (T * ((2 : ℝ) • D₀ - W) * T) x.1 / quadForm (T * D₀ * T) x.1) =
      Set.range (fun y : {v : Fin n → ℝ // J *ᵥ v = -v} => quadForm ((2 : ℝ) • D₀ - W) y.1 / quadForm D₀ y.1) ∧
    ((∀ v : Fin n → ℝ, v ≠ 0 → J *ᵥ v = v → 0 < quadForm D₀ v ∧ 0 < quadForm W v ∧ quadForm W v < 2 * quadForm D₀ v) ↔
      (∀ v : Fin n → ℝ, v ≠ 0 → J *ᵥ v = v → 0 < quadForm (T * D₀ * T) v ∧ 0 < quadForm (T * W * T) v ∧ quadForm (T * W * T) v < 2 * quadForm (T * D₀ * T) v)) ∧
    ((∀ v : Fin n → ℝ, v ≠ 0 → J *ᵥ v = -v → 0 < quadForm D₀ v ∧ 0 < quadForm W v ∧ quadForm W v < 2 * quadForm D₀ v) ↔
      (∀ v : Fin n → ℝ, v ≠ 0 → J *ᵥ v = -v → 0 < quadForm (T * D₀ * T) v ∧ 0 < quadForm (T * W * T) v ∧ quadForm (T * W * T) v < 2 * quadForm (T * D₀ * T) v)) := by
  dsimp only; set T := Matrix.diagonal w; set U := Matrix.diagonal (fun i => (w i)⁻¹); set J := revMat n
  have hne : ∀ i, w i ≠ 0 := fun i => (hw i).ne'
  have hUT : U * T = 1 := diagMat_inv_mul w hne; have hTU : T * U = 1 := diagMat_mul_inv w hne; have hJT : J * T = T * J := revMat_comm_diagMat_of_sym w hsym
  have hJU : J * U = U * J := by
    calc J * U = (U * T) * (J * U) := by rw [hUT, one_mul]
      _ = U * (T * J) * U := by simp only [Matrix.mul_assoc]
      _ = U * (J * T) * U := by rw [hJT]
      _ = U * J * (T * U) := by simp only [Matrix.mul_assoc]
      _ = U * J := by rw [hTU, mul_one]
  let fEven : {v : Fin n → ℝ // J *ᵥ v = v} → {v : Fin n → ℝ // J *ᵥ v = v} :=
    fun x => ⟨T *ᵥ x.1, by rw [Matrix.mulVec_mulVec, hJT, ← Matrix.mulVec_mulVec, x.2]⟩
  let fOdd : {v : Fin n → ℝ // J *ᵥ v = -v} → {v : Fin n → ℝ // J *ᵥ v = -v} :=
    fun x => ⟨T *ᵥ x.1, by rw [Matrix.mulVec_mulVec, hJT, ← Matrix.mulVec_mulVec, x.2, Matrix.mulVec_neg]⟩
  have hfEven : Function.Surjective fEven := fun y => ⟨⟨U *ᵥ y.1, by rw [Matrix.mulVec_mulVec, hJU, ← Matrix.mulVec_mulVec, y.2]⟩,
    Subtype.ext (by dsimp only [fEven]; rw [Matrix.mulVec_mulVec, hTU, Matrix.one_mulVec])⟩
  have hfOdd : Function.Surjective fOdd := fun y => ⟨⟨U *ᵥ y.1, by rw [Matrix.mulVec_mulVec, hJU, ← Matrix.mulVec_mulVec, y.2, Matrix.mulVec_neg]⟩,
    Subtype.ext (by dsimp only [fOdd]; rw [Matrix.mulVec_mulVec, hTU, Matrix.one_mulVec])⟩
  have hM_eq : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), quadForm (T * M * T) v = quadForm M (T *ᵥ v) :=
    fun M v => (diagTaper_quadForm_pullback w M v).2.2.1
  have hTv_ne := mulVec_ne_zero_iff_of_left_inv T U hUT; have hUv_ne := mulVec_ne_zero_iff_of_left_inv U T hTU
  refine ⟨⟨hJT, hJU⟩, ?_, ?_, ?_, ?_,
    ⟨fun h v hv hJv => by rw [hM_eq D₀ v, hM_eq W v]; exact h (T *ᵥ v) ((hTv_ne v).mpr hv) (by rw [Matrix.mulVec_mulVec, hJT, ← Matrix.mulVec_mulVec, hJv]),
     fun h v hv hJv => by have h1 := h (U *ᵥ v) ((hUv_ne v).mpr hv) (by rw [Matrix.mulVec_mulVec, hJU, ← Matrix.mulVec_mulVec, hJv]); rwa [hM_eq D₀, hM_eq W, Matrix.mulVec_mulVec, hTU, Matrix.one_mulVec] at h1⟩,
    ⟨fun h v hv hJv => by rw [hM_eq D₀ v, hM_eq W v]; exact h (T *ᵥ v) ((hTv_ne v).mpr hv) (by rw [Matrix.mulVec_mulVec, hJT, ← Matrix.mulVec_mulVec, hJv, Matrix.mulVec_neg]),
     fun h v hv hJv => by have h1 := h (U *ᵥ v) ((hUv_ne v).mpr hv) (by rw [Matrix.mulVec_mulVec, hJU, ← Matrix.mulVec_mulVec, hJv, Matrix.mulVec_neg]); rwa [hM_eq D₀, hM_eq W, Matrix.mulVec_mulVec, hTU, Matrix.one_mulVec] at h1⟩⟩
  · simp_rw [hM_eq W, hM_eq D₀]; exact quotient_range fEven hfEven (fun y => quadForm W y.1) (fun y => quadForm D₀ y.1)
  · simp_rw [hM_eq ((2 : ℝ) • D₀ - W), hM_eq D₀]; exact quotient_range fEven hfEven (fun y => quadForm ((2 : ℝ) • D₀ - W) y.1) (fun y => quadForm D₀ y.1)
  · simp_rw [hM_eq W, hM_eq D₀]; exact quotient_range fOdd hfOdd (fun y => quadForm W y.1) (fun y => quadForm D₀ y.1)
  · simp_rw [hM_eq ((2 : ℝ) • D₀ - W), hM_eq D₀]; exact quotient_range fOdd hfOdd (fun y => quadForm ((2 : ℝ) • D₀ - W) y.1) (fun y => quadForm D₀ y.1)

/-- Reversal-symmetric `Fin 3` vector `(a, b, a)` for the `ERH-GUARD-09` fixed-vector counter-illusion witness. -/
noncomputable def symFin3 (a b : ℝ) (i : Fin 3) : ℝ := if i.val = 1 then b else a
private lemma symFin3_eval (a b : ℝ) : symFin3 a b 0 = a ∧ symFin3 a b 1 = b ∧ symFin3 a b 2 = a :=
  ⟨by unfold symFin3; rw [ite_eq_right (by show (0 : ℕ) ≠ 1; norm_num)], by simp [symFin3],
   by unfold symFin3; rw [ite_eq_right (by show (2 : ℕ) ≠ 1; norm_num)]⟩
private lemma symFin3_sym (a b : ℝ) : ∀ i j : Fin 3, i.val + j.val + 1 = 3 → symFin3 a b i = symFin3 a b j := fun i j hij => by
  have hiff : i.val = 1 ↔ j.val = 1 := ⟨fun h => by linarith, fun h => by linarith⟩
  unfold symFin3; by_cases hi : i.val = 1
  · rw [ite_eq_left hi, ite_eq_left (hiff.mp hi)]
  · rw [ite_eq_right hi, ite_eq_right (mt hiff.mpr hi)]
private lemma quadForm_diag_symFin3 (a b c d : ℝ) :
    quadForm (Matrix.diagonal (symFin3 a b)) (symFin3 c d) = 2 * a * c ^ 2 + b * d ^ 2 := by
  rw [quadForm_diagonal, Fin.sum_univ_three]; have h1 := symFin3_eval a b; have h2 := symFin3_eval c d; rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]; ring
/-- **12. `ERH-GUARD-09` Archived `m = 7` Shell Emptiness (`< D^2`) & Fixed-Vector `E_low / W` Drop Illusion:** -/
theorem erh_guard_09_archived_m7_shell_emptiness_and_fixed_vector_illusion :
    (∀ D c : ℝ, 163 ≤ D → 0 < c → c ≤ 1 / 3 →
      let h := c * Real.log (Real.log D)
      Real.exp ((2 * (7 : ℝ) + 4) * h) ≤ (Real.log D) ^ 6 ∧ (Real.log D) ^ 6 < D ^ 2 ∧ Real.exp ((2 * (7 : ℝ) + 4) * h) < D ^ 2 ∧
      (∀ S : Finset ℕ, ∀ f : ℕ → ℝ, (∀ n ∈ S, D ^ 2 < (n : ℝ)) → (∀ n ∈ S, (n : ℝ) ≤ Real.exp ((2 * (7 : ℝ) + 4) * h)) →
        S = ∅ ∧ ∑ n ∈ S, f n = 0 ∧ ∀ C₀ : ℝ, 0 < C₀ → weightedMovingEdgeDefect (∑ n ∈ S, f n) C₀ = 1)) ∧
    (∀ {n : ℕ} (w : Fin n → ℝ), (∀ i, 0 < w i) → ∀ (D₀ W : Matrix (Fin n) (Fin n) ℝ) (v₀ : Fin n → ℝ),
      let T := Matrix.diagonal w; let U := Matrix.diagonal (fun i => (w i)⁻¹)
      quadForm (T * W * T) (U *ᵥ v₀) = quadForm W v₀ ∧ quadForm (T * D₀ * T) (U *ᵥ v₀) = quadForm D₀ v₀ ∧
      quadForm (T * W * T) (U *ᵥ v₀) / quadForm (T * D₀ * T) (U *ᵥ v₀) = quadForm W v₀ / quadForm D₀ v₀) ∧
    (let w3 := symFin3 1 64; let T3 := Matrix.diagonal w3; let D3 : Matrix (Fin 3) (Fin 3) ℝ := 1
     let W3 := Matrix.diagonal (symFin3 (1 / 10 ^ 9) 1); let v3 := symFin3 1 (1 / 5000); let Edc : (Fin 3 → ℝ) → ℝ := fun v => (v 0 + v 1 + v 2) ^ 2 / 3
     revMat 3 *ᵥ v3 = v3 ∧ 24900000 < Edc v3 / quadForm W3 v3 ∧ Edc (T3 *ᵥ v3) / quadForm W3 (T3 *ᵥ v3) < 37900 ∧
     Set.range (fun x : {v : Fin 3 → ℝ // revMat 3 *ᵥ v = v} => quadForm (T3 * W3 * T3) x.1 / quadForm (T3 * D3 * T3) x.1) =
       Set.range (fun y : {v : Fin 3 → ℝ // revMat 3 *ᵥ v = v} => quadForm W3 y.1 / quadForm D3 y.1)) := by
  refine ⟨fun D c hD _ hc3 => ?_, fun w hw D₀ W v₀ => ?_, ?_⟩
  · dsimp only; have hD_pos : (0 : ℝ) < D := by linarith
    have he1 : Real.exp 1 < (11 / 4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he5 : Real.exp (5 : ℝ) < 163 := by
      rw [show Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 by rw [← Real.exp_natCast_mul]; congr 1; norm_num]
      exact lt_trans (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)) (by norm_num)
    have h5 : (5 : ℝ) < Real.log D := (Real.lt_log_iff_exp_lt hD_pos).mpr (lt_of_lt_of_le he5 hD)
    set L : ℝ := Real.log D; set y : ℝ := L / 3; have hy0 : (0 : ℝ) ≤ y := (by dsimp only [y]; linarith)
    have hs := Real.sum_le_exp_of_nonneg hy0 5
    rw [show ∑ k ∈ Finset.range 5, y ^ k / (Nat.factorial k : ℝ) = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring] at hs
    set t : ℝ := y - 5 / 3; have ht : (0 : ℝ) < t := (by dsimp only [t, y]; linarith)
    have hpoly : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 - 3 * y =
        289 / 1944 + 148 / 81 * t + 73 / 36 * t ^ 2 + 4 / 9 * t ^ 3 + 1 / 24 * t ^ 4 := (by dsimp only [t]; ring)
    have hL_lt : L < Real.exp y := by
      have hpos : (0 : ℝ) < 289 / 1944 + 148 / 81 * t + 73 / 36 * t ^ 2 + 4 / 9 * t ^ 3 + 1 / 24 * t ^ 4 :=
        (by linarith [pow_pos ht 2, pow_pos ht 3, pow_pos ht 4])
      have h3y : 3 * y = L := (by dsimp only [y]; ring); linarith
    have hL3 : L ^ 3 < D := by
      have hcube := pow_lt_pow_left₀ hL_lt (by linarith : (0 : ℝ) ≤ L) (by norm_num : 3 ≠ 0)
      have hexp3 : (Real.exp y) ^ 3 = D := (by rw [← Real.exp_natCast_mul, show ((3 : ℕ) : ℝ) * y = L by dsimp only [y]; push_cast; ring, Real.exp_log hD_pos])
      rwa [hexp3] at hcube
    have hL6 : L ^ 6 < D ^ 2 := by
      have hsq := pow_lt_pow_left₀ hL3 (pow_nonneg (by linarith : (0 : ℝ) ≤ L) 3) (by norm_num : 2 ≠ 0); rw [← pow_mul] at hsq; exact hsq
    have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
    have hexp18_le : Real.exp ((2 * (7 : ℝ) + 4) * (c * Real.log L)) ≤ L ^ 6 := by
      have hle : (2 * (7 : ℝ) + 4) * (c * Real.log L) ≤ ((6 : ℕ) : ℝ) * Real.log L := by
        have hm := mul_le_mul_of_nonneg_right (by linarith : (2 * (7 : ℝ) + 4) * c ≤ 6) hlogL.le
        push_cast; linarith [show (2 * (7 : ℝ) + 4) * (c * Real.log L) = ((2 * (7 : ℝ) + 4) * c) * Real.log L by ring]
      exact (Real.exp_le_exp.mpr hle).trans_eq (by rw [Real.exp_natCast_mul, Real.exp_log (by linarith : (0 : ℝ) < L)])
    refine ⟨hexp18_le, hL6, lt_of_le_of_lt hexp18_le hL6, fun S f hlo hhi => ?_⟩
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn => by linarith [hlo n hn, hhi n hn, lt_of_le_of_lt hexp18_le hL6]
    refine ⟨hS, by rw [hS, Finset.sum_empty], fun C₀ _ => ?_⟩; rw [hS, Finset.sum_empty]; unfold weightedMovingEdgeDefect; rw [zero_div, sub_zero]
  · dsimp only; set T := Matrix.diagonal w; set U := Matrix.diagonal (fun i => (w i)⁻¹)
    have hTU : T * U = 1 := diagMat_mul_inv w fun i => (hw i).ne'
    have hW : quadForm (T * W * T) (U *ᵥ v₀) = quadForm W (T *ᵥ (U *ᵥ v₀)) := (diagTaper_quadForm_pullback w W (U *ᵥ v₀)).2.2.1
    have hD : quadForm (T * D₀ * T) (U *ᵥ v₀) = quadForm D₀ (T *ᵥ (U *ᵥ v₀)) := (diagTaper_quadForm_pullback w D₀ (U *ᵥ v₀)).2.2.1
    rw [Matrix.mulVec_mulVec, hTU, Matrix.one_mulVec] at hW hD; exact ⟨hW, hD, by rw [hW, hD]⟩
  · dsimp only; set w3 := symFin3 1 64; set T3 := Matrix.diagonal w3; set D3 : Matrix (Fin 3) (Fin 3) ℝ := 1
    set W3 := Matrix.diagonal (symFin3 (1 / 10 ^ 9) 1); set v3 := symFin3 1 (1 / 5000)
    have hw3_pos : ∀ i : Fin 3, 0 < w3 i := fun i => by
      dsimp only [w3]; unfold symFin3; by_cases hi : i.val = 1
      · rw [ite_eq_left hi]; norm_num
      · rw [ite_eq_right hi]; norm_num
    have hE_sym : ∀ c d : ℝ, (symFin3 c d 0 + symFin3 c d 1 + symFin3 c d 2) ^ 2 / 3 = (2 * c + d) ^ 2 / 3 := fun c d => by
      have h := symFin3_eval c d; rw [h.1, h.2.1, h.2.2]; ring
    have hTv3 : T3 *ᵥ v3 = symFin3 1 (64 * (1 / 5000)) := by
      funext i; dsimp only [T3, w3, v3]; rw [diagMat_mulVec]; unfold symFin3; by_cases hi : i.val = 1
      · simp only [ite_eq_left hi]
      · simp only [ite_eq_right hi]; ring
    refine ⟨revMat_mulVec_of_sym v3 (symFin3_sym 1 (1 / 5000)),
      by dsimp only [W3, v3]; rw [hE_sym, quadForm_diag_symFin3]; norm_num,
      by rw [hTv3]; dsimp only [W3]; rw [hE_sym, quadForm_diag_symFin3]; norm_num,
      (erh_guard_08_positive_diag_congruence_sector_invariance w3 hw3_pos (symFin3_sym 1 64) D3 W3).2.1⟩

/-- Compact `29-M3b` master conformance bundle (`def`, not `abbrev`, for `.olean` budget). -/
def SmoothedDedekindArch0AndWeilKernelBundle : Prop :=
  (∀ {n : ℕ} (w : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), quadForm (Matrix.diagonal w * W * Matrix.diagonal w) v = quadForm W (Matrix.diagonal w *ᵥ v)) ∧
  (∀ {n : ℕ} (w : Fin n → ℝ), (∀ i, 0 < w i) → ∀ (D₀ W : Matrix (Fin n) (Fin n) ℝ),
    ((∀ x : Fin n → ℝ, x ≠ 0 → 0 < quadForm D₀ x ∧ 0 < quadForm W x ∧ quadForm W x < 2 * quadForm D₀ x) ↔
      (∀ y : Fin n → ℝ, y ≠ 0 → 0 < quadForm (Matrix.diagonal w * D₀ * Matrix.diagonal w) y ∧
        0 < quadForm (Matrix.diagonal w * W * Matrix.diagonal w) y ∧ quadForm (Matrix.diagonal w * W * Matrix.diagonal w) y < 2 * quadForm (Matrix.diagonal w * D₀ * Matrix.diagonal w) y))) ∧
  (∀ {n : ℕ} (D_arch W_arch E_cont_arch : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (E_disc : ℝ),
    E_disc / quadForm ((5040 : ℝ)⁻¹ • W_arch) v = 5040 * (E_disc / quadForm W_arch v) ∧
    quadForm ((5040 : ℝ)⁻¹ • E_cont_arch) v / quadForm ((5040 : ℝ)⁻¹ • W_arch) v = quadForm E_cont_arch v / quadForm W_arch v ∧
    quadForm ((5040 : ℝ)⁻¹ • W_arch) v / quadForm ((5040 : ℝ)⁻¹ • D_arch) v = quadForm W_arch v / quadForm D_arch v) ∧
  (∀ W R_w C P_real : ℝ, 0 < C → C * (weightedMovingEdgeDefect R_w C - fixedFormDeltaCrit W R_w C P_real) = P_real - W ∧
    (P_real < W ↔ weightedMovingEdgeDefect R_w C < fixedFormDeltaCrit W R_w C P_real)) ∧
  (∀ {n : ℕ} (w : Fin n → ℝ), (∀ i, 0 < w i) → (∀ i j : Fin n, i.val + j.val + 1 = n → w i = w j) → ∀ (D₀ W : Matrix (Fin n) (Fin n) ℝ),
    Set.range (fun x : {v : Fin n → ℝ // revMat n *ᵥ v = v} => quadForm (Matrix.diagonal w * W * Matrix.diagonal w) x.1 / quadForm (Matrix.diagonal w * D₀ * Matrix.diagonal w) x.1) =
      Set.range (fun y : {v : Fin n → ℝ // revMat n *ᵥ v = v} => quadForm W y.1 / quadForm D₀ y.1) ∧
    Set.range (fun x : {v : Fin n → ℝ // revMat n *ᵥ v = -v} => quadForm (Matrix.diagonal w * W * Matrix.diagonal w) x.1 / quadForm (Matrix.diagonal w * D₀ * Matrix.diagonal w) x.1) =
      Set.range (fun y : {v : Fin n → ℝ // revMat n *ᵥ v = -v} => quadForm W y.1 / quadForm D₀ y.1)) ∧
  (∀ D c : ℝ, 163 ≤ D → 0 < c → c ≤ 1 / 3 → Real.exp ((2 * (7 : ℝ) + 4) * (c * Real.log (Real.log D))) < D ^ 2)
/-- **13. Master Summary Theorem (`29-M3b`):** unconditional proof of `SmoothedDedekindArch0AndWeilKernelBundle`. -/
theorem smoothed_dedekind_arch0_and_weil_kernel_bundle : SmoothedDedekindArch0AndWeilKernelBundle :=
  ⟨fun w W v => (diagTaper_quadForm_pullback w W v).2.2.1,
   fun w hw D₀ W => (positive_diagTaper_preserves_contraction_and_rayleigh w hw D₀ W).2.2.2.2.2.2.1,
   fun D_arch W_arch E_cont_arch v E_disc => let h := run38_5040x_literal_vs_archived_scaling D_arch W_arch E_cont_arch v E_disc; ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
   fun W R_w C P_real hC => let h := fixedForm_breakEven_identity_and_sign_equiv W R_w C P_real hC; ⟨h.1, h.2.1⟩,
   fun w hw hsym D₀ W => let h := erh_guard_08_positive_diag_congruence_sector_invariance w hw hsym D₀ W; ⟨h.2.1, h.2.2.2.1⟩,
   fun D c hD hc0 hc3 => (erh_guard_09_archived_m7_shell_emptiness_and_fixed_vector_illusion.1 D c hD hc0 hc3).2.2.1⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.SmoothedDedekindArch0AndWeilKernelBridge
