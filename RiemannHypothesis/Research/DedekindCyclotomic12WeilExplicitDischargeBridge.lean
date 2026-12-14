module
public import RiemannHypothesis.Research.GuinandWeilHorizontalCapDecayBridge
public import RiemannHypothesis.Research.WalkupBinomialTuranAndCyclotomicBridge
public import RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
public import RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.DedekindCyclotomic12WeilExplicitDischargeBridge
open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau (isSingleSourceFlicker)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate (WeilExplicitPositivityContract RiemannHypothesisTarget)
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge (TrueWeilExplicitFormulaContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
  GuinandWeilContourMellinExplicitBridge GuinandWeilFiniteRectContourBridge
  GuinandWeilStripBoundsAndZeroCountBridge GuinandWeilHorizontalCapDecayBridge
  CertifiedNoSiegelZeroDiscriminants RealThetaKernelAndAntiderivFTC
  DirichletMultiCharTuranTheorems WalkupBinomialTuranAndCyclotomicBridge
@[expose] public section

/-! # Run 16 (`16-M4`): Dedekind `ζ_{ℚ(i)}`, `ζ_{ℚ(ω)}`, & `ζ_{ℚ(ζ_{12})}` Wall #1 Tier-(A) Discharge -/

-- SECTION 1: EXPLICIT `Fin 2 × ℕ ≃ ℕ` / `Fin 4 × ℕ ≃ ℕ` INTERLEAVING & PRIME-SUM ADDITIVITY

def finNatEquiv (d : ℕ) (hd : 0 < d) : Fin d × ℕ ≃ ℕ :=
  ⟨fun p => d * p.2 + p.1.val, fun k => (⟨k % d, Nat.mod_lt k hd⟩, k / d),
   fun ⟨r, _⟩ => Prod.ext (Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]))
     (by dsimp only; rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]), fun k => Nat.div_add_mod k d⟩
def e2 : Fin 2 × ℕ ≃ ℕ := finNatEquiv 2 (by norm_num)
def e4 : Fin 4 × ℕ ≃ ℕ := finNatEquiv 4 (by norm_num)

private lemma interleaveFin_tsum {d : ℕ} (e : Fin d × ℕ ≃ ℕ) (g : Fin d → ℕ → ℝ) (hg : ∀ i, Summable (g i)) :
    Summable (fun k : ℕ => g (e.symm k).1 (e.symm k).2) ∧ ∑' k : ℕ, g (e.symm k).1 (e.symm k).2 = ∑ i : Fin d, ∑' n : ℕ, g i n := by
  have hfib : ∀ i : Fin d, Summable (fun p : Fin d × ℕ => if p.1 = i then g i p.2 else 0) := fun i =>
    ((show Function.Injective (fun n : ℕ => (i, n)) from fun _ _ h => (Prod.mk.inj h).2).summable_iff
      (f := fun p : Fin d × ℕ => if p.1 = i then g i p.2 else 0) (fun p hp => by
        split_ifs with h; · exact False.elim (hp ⟨p.2, Prod.ext h.symm rfl⟩)
        rfl)).mp ((hg i).congr fun _ => by simp only [Function.comp_apply, ↓reduceIte])
  have hprod : Summable (fun p : Fin d × ℕ => g p.1 p.2) := (summable_sum (s := (Finset.univ : Finset (Fin d))) fun i _ => hfib i).congr fun _ => by simp
  exact ⟨(Equiv.summable_iff e).mp (by simpa [Function.comp_def] using hprod),
    ((by simpa using (e.tsum_eq (fun k : ℕ => g (e.symm k).1 (e.symm k).2)).symm : ∑' k, g (e.symm k).1 (e.symm k).2 = ∑' p : Fin d × ℕ, g p.1 p.2).trans (hprod.tsum_prod' hg)).trans (tsum_fintype _)⟩

theorem interleave2_and_interleave4_tsum_eq_sum
    (g2 : Fin 2 → ℕ → ℝ) (hg2 : ∀ i, Summable (g2 i)) (g4 : Fin 4 → ℕ → ℝ) (hg4 : ∀ i, Summable (g4 i)) :
    (Summable (fun k : ℕ => g2 (e2.symm k).1 (e2.symm k).2) ∧ ∑' k : ℕ, g2 (e2.symm k).1 (e2.symm k).2 = (∑' n : ℕ, g2 0 n) + (∑' n : ℕ, g2 1 n)) ∧
    (Summable (fun k : ℕ => g4 (e4.symm k).1 (e4.symm k).2) ∧
     ∑' k : ℕ, g4 (e4.symm k).1 (e4.symm k).2 = (∑' n : ℕ, g4 0 n) + (∑' n : ℕ, g4 1 n) + (∑' n : ℕ, g4 2 n) + (∑' n : ℕ, g4 3 n)) :=
  let ⟨hs2, he2⟩ := interleaveFin_tsum e2 g2 hg2; let ⟨hs4, he4⟩ := interleaveFin_tsum e4 g4 hg4
  ⟨⟨hs2, he2.trans (Fin.sum_univ_two _)⟩, ⟨hs4, he4.trans (Fin.sum_univ_four _)⟩⟩

theorem primePowerWeilSum_add_and_quad_bounded
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    (χ₀ χ₁ χ₂ χ₃ : ℕ → ℂ) (h₀ : ∀ n, ‖χ₀ n‖ ≤ 1) (h₁ : ∀ n, ‖χ₁ n‖ ≤ 1) (h₂ : ∀ n, ‖χ₂ n‖ ≤ 1) (h₃ : ∀ n, ‖χ₃ n‖ ≤ 1) :
    let g := shiftedGaussianConv S α t₀ x c
    (primePowerWeilSum (fun n => χ₀ n + χ₁ n) g = primePowerWeilSum χ₀ g + primePowerWeilSum χ₁ g) ∧
    (primePowerWeilSum (fun n => χ₀ n + χ₁ n + χ₂ n + χ₃ n) g = primePowerWeilSum χ₀ g + primePowerWeilSum χ₁ g + primePowerWeilSum χ₂ g + primePowerWeilSum χ₃ g) := by
  dsimp only; set g := shiftedGaussianConv S α t₀ x c
  have hta : ∀ a b : ℕ → ℂ, ∀ n, primePowerWeilTerm (fun m => a m + b m) g n = primePowerWeilTerm a g n + primePowerWeilTerm b g n := fun a b n => by
    unfold primePowerWeilTerm; split_ifs; · rw [map_add]; ring
    ring
  have s₀ := Summable.of_norm (primePowerWeilSum_summable_and_6fact_bisection S hα t₀ x c χ₀ h₀).2.1
  have s₁ := Summable.of_norm (primePowerWeilSum_summable_and_6fact_bisection S hα t₀ x c χ₁ h₁).2.1
  have s₂ := Summable.of_norm (primePowerWeilSum_summable_and_6fact_bisection S hα t₀ x c χ₂ h₂).2.1
  have s₃ := Summable.of_norm (primePowerWeilSum_summable_and_6fact_bisection S hα t₀ x c χ₃ h₃).2.1
  have s₀₁ : Summable (primePowerWeilTerm (fun n => χ₀ n + χ₁ n) g) := (s₀.add s₁).congr fun n => (hta χ₀ χ₁ n).symm
  have s₀₁₂ : Summable (primePowerWeilTerm (fun n => χ₀ n + χ₁ n + χ₂ n) g) := (s₀₁.add s₂).congr fun n => (hta _ χ₂ n).symm
  unfold primePowerWeilSum
  exact ⟨by rw [tsum_congr (hta χ₀ χ₁), s₀.tsum_add s₁], by rw [tsum_congr (hta _ χ₃), s₀₁₂.tsum_add s₃, tsum_congr (hta _ χ₂), s₀₁.tsum_add s₂, tsum_congr (hta χ₀ χ₁), s₀.tsum_add s₁]⟩

-- SECTION 2: UNIFIED LAYER-ENUMERATED SUMMABILITY + WALL #1 DISCHARGE HELPERS

private lemma layer_row_sum_eq (Z_layer : ℕ → Finset ℂ) (Λ : ℂ → ℂ) (n : ℕ) (g : ℂ → ℝ) :
    (Summable fun j : ℕ => (layerEnumMult Z_layer Λ (Nat.pair n j) : ℝ) * g (layerEnumRho Z_layer (Nat.pair n j))) ∧
    ∑' j : ℕ, (layerEnumMult Z_layer Λ (Nat.pair n j) : ℝ) * g (layerEnumRho Z_layer (Nat.pair n j)) = ∑ z ∈ Z_layer n, ((analyticOrderAt Λ z).toNat : ℝ) * g z := by
  set L := (Z_layer n).toList
  have hzero : ∀ j ∉ Finset.range L.length, (layerEnumMult Z_layer Λ (Nat.pair n j) : ℝ) * g (layerEnumRho Z_layer (Nat.pair n j)) = 0 := fun j hj => by
    rw [Finset.mem_range, not_lt] at hj; dsimp only [layerEnumMult]; rw [Nat.unpair_pair]
    split_ifs with hlt; · exact False.elim ((not_lt.mpr hj) hlt)
    simp
  exact ⟨summable_of_ne_finset_zero hzero, (tsum_eq_sum hzero).trans (Finset.sum_bij (fun j hj => L[j]'(Finset.mem_range.mp hj))
    (fun _ _ => Finset.mem_toList.mp (List.getElem_mem _)) (fun _ _ _ _ heq => (Finset.nodup_toList (Z_layer n)).getElem_inj_iff.mp heq)
    (fun z hz => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hz); exact ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    (fun j hj => by dsimp only [layerEnumMult, layerEnumRho]; simp only [Nat.unpair_pair]; have hjt : j < (Z_layer n).toList.length := Finset.mem_range.mp hj; simp only [hjt, ↓reduceDIte]; rfl))⟩

private lemma horizTerm_tendsto_zero (Λ : ℂ → ℂ) (N_cut : ℕ) {α σ C₂ C₃ N_r : ℝ} (t₀ : ℝ) (f : ℕ → ℂ)
    (hα : 0 < α) (hσ : 1 < σ) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hN : 1 ≤ N_r) (T : ℕ → ℝ)
    (hT : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < T n ∧ ∀ u ∈ Set.Icc (1 - σ) σ, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ‖logDeriv Λ ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I)‖ ≤ C₂ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1))) :
    let Φ := primeLogGaussianWeilKernel N_cut α t₀ f
    Tendsto (fun n : ℕ => (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ((∫ u : ℝ in (1 - σ)..σ, logDeriv Λ ((u : ℂ) + ((-(T n) : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-(T n) : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
       (∫ u : ℝ in (1 - σ)..σ, logDeriv Λ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))))) atTop (𝓝 0) := by
  dsimp only; set Φ := primeLogGaussianWeilKernel N_cut α t₀ f
  obtain ⟨Cs, hCs_pos, hCs⟩ := gaussianToeplitzWeilKernel_strip_norm_le (Finset.range N_cut) hα (by linarith : 0 ≤ σ - 1 / 2) t₀ (fun k => Real.log (k : ℝ)) f
  set M_pre : ℝ := (1 / Real.pi) * Cs * (2 * σ - 1); rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_logSq_add_exp_mul_gauss_zero hα C₂ C₃ N_r t₀ hC₂.le hC₃.le hN).const_mul M_pre) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (max 2 (Nat.ceil |t₀| + 1))] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn; obtain ⟨hT_gt, hbd⟩ := hT n hn2
  have hT_pos : 0 < T n := lt_of_le_of_lt (by exact_mod_cast (by linarith : 0 ≤ n)) hT_gt
  have hn_t0 : |t₀| ≤ (n : ℝ) := (Nat.le_ceil |t₀|).trans (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right 2 _) hn))
  have hEdge : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → ‖∫ u : ℝ in (1 - σ)..σ, logDeriv Λ ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))‖ ≤
        (C₂ * (Real.log (N_r * ((n : ℝ) + 4))) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1))) * Cs * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α)) * (2 * σ - 1) := fun sgn hsgn => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_).trans_eq (by rw [show σ - (1 - σ) = 2 * σ - 1 by ring, abs_of_pos (by linarith : 0 < 2 * σ - 1)])
    rw [Set.uIoc_of_le (by linarith)] at hu; have huIcc : u ∈ Set.Icc (1 - σ) σ := ⟨hu.1.le, hu.2⟩
    have hre : |((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)).re| ≤ σ - 1 / 2 := by rw [show ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)).re = u - 1 / 2 by simp]; exact abs_le.mpr ⟨by linarith [huIcc.1], by linarith [huIcc.2]⟩
    have hsq : ((n : ℝ) - |t₀|) ^ 2 ≤ (sgn * T n - t₀) ^ 2 := by
      have ht := abs_sub_abs_le_abs_sub (sgn * T n) t₀; have habs : |sgn| = 1 := hsgn.elim (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
      rw [abs_mul, habs, one_mul, abs_of_pos hT_pos] at ht; rw [← sq_abs (sgn * T n - t₀)]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hΦ : ‖Φ ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))‖ ≤ Cs * Real.exp (-(((n : ℝ) - |t₀|) ^ 2) / (2 * α)) :=
      (hCs _ hre).trans (by rw [show ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)).im = sgn * T n by simp]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))) hCs_pos.le)
    rw [norm_mul]; exact (mul_le_mul (hbd u huIcc sgn hsgn) hΦ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hpi : ‖1 / (2 * (Real.pi : ℂ) * Complex.I)‖ = 1 / (2 * Real.pi) := by rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hm1 := hEdge (-1) (Or.inr rfl); simp only [neg_one_mul] at hm1; have hp1 := hEdge 1 (Or.inl rfl); simp only [one_mul] at hp1
  rw [norm_mul, hpi]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hm1 hp1)) (one_div_nonneg.mpr (by positivity))).trans_eq (by dsimp only [M_pre]; rw [one_div, mul_inv, ← one_div]; ring)

private lemma layerEnum_zeroSum_summable_and_tendsto {N : ℕ} [NeZero N] (Λ : ℂ → ℂ) (Z_layer : ℕ → Finset ℂ) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hLayer : ∀ n : ℕ, (∀ ρ ∈ Z_layer n, 0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧ Λ ρ = 0 ∧ 1 ≤ (analyticOrderAt Λ ρ).toNat) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → (n : ℝ) ≤ |ρ.im| → |ρ.im| < (n : ℝ) + 1 → Λ ρ = 0 → ρ ∈ Z_layer n) ∧
      (∑ ρ ∈ Z_layer n, ((analyticOrderAt Λ ρ).toNat : ℝ) ≤ C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4))))
    (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (f : ℕ → ℂ) (T : ℕ → ℝ) (hT : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < T n ∧ T n < (n : ℝ) + 1)
    (Z_rect : ℕ → Finset ℂ) (hZp : ∀ n : ℕ, 2 ≤ n → ∀ ρ ∈ Z_rect n, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T n ∧ Λ ρ = 0)
    (hZm : ∀ n : ℕ, 2 ≤ n → ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → |ρ.im| < T n → Λ ρ = 0 → ρ ∈ Z_rect n) :
    let Φ := primeLogGaussianWeilKernel N_cut α t₀ f
    Summable (fun k : ℕ => (layerEnumMult Z_layer Λ k : ℝ) * (Φ (layerEnumRho Z_layer k - (1 / 2 : ℂ))).re) ∧
    Tendsto (fun n : ℕ => (∑ z ∈ Z_rect n, ((analyticOrderAt Λ z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))).re)
      atTop (𝓝 (∑' k : ℕ, (layerEnumMult Z_layer Λ k : ℝ) * (Φ (layerEnumRho Z_layer k - (1 / 2 : ℂ))).re)) := by
  dsimp only; set Φ := primeLogGaussianWeilKernel N_cut α t₀ f; set ρ := layerEnumRho Z_layer; set m := layerEnumMult Z_layer Λ
  obtain ⟨Cs, hCs_pos, hCs⟩ := gaussianToeplitzWeilKernel_strip_norm_le (Finset.range N_cut) hα (by norm_num : (0 : ℝ) ≤ 1 / 2) t₀ (fun k => Real.log (k : ℝ)) f
  set K₀ : ℕ := Nat.ceil |t₀|; have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hrow_abs : ∀ n : ℕ, (Summable fun j : ℕ => |(m (Nat.pair n j) : ℝ) * (Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re|) ∧
      ∑' j : ℕ, |(m (Nat.pair n j) : ℝ) * (Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re| = ∑ z ∈ Z_layer n, ((analyticOrderAt Λ z).toNat : ℝ) * |(Φ (z - (1 / 2 : ℂ))).re| := fun n => by
    have hr := layer_row_sum_eq Z_layer Λ n (fun z => |(Φ (z - (1 / 2 : ℂ))).re|)
    have hpt : ∀ j : ℕ, (m (Nat.pair n j) : ℝ) * |(Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re| = |(m (Nat.pair n j) : ℝ) * (Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re| :=
      fun j => (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] : |(m (Nat.pair n j) : ℝ) * (Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re| = _).symm
    exact ⟨hr.1.congr hpt, hr.2.symm ▸ tsum_congr fun j => (hpt j).symm⟩
  have hrow_sum_abs : Summable fun n : ℕ => ∑' j : ℕ, |(m (Nat.pair n j) : ℝ) * (Φ (ρ (Nat.pair n j) - (1 / 2 : ℂ))).re| :=
    (summable_nat_add_iff K₀).mp ((summable_log_mul_gauss_nat hα (C₁ * Cs) (N : ℝ) t₀ (by positivity) hN1).comp_injective (add_right_injective K₀) |>.of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => abs_nonneg _) fun n => by
        rw [(hrow_abs (n + K₀)).2]; have hn_t0 : |t₀| ≤ ((n + K₀ : ℕ) : ℝ) := (Nat.le_ceil |t₀|).trans (by exact_mod_cast Nat.le_add_left K₀ n)
        refine (Finset.sum_le_sum (g := fun z => ((analyticOrderAt Λ z).toNat : ℝ) * (Cs * Real.exp (-((((n + K₀ : ℕ) : ℝ) - |t₀|) ^ 2) / (2 * α)))) fun z hz => ?_).trans ?_
        · have hzp := (hLayer (n + K₀)).1 z hz
          have hre : |(z - (1 / 2 : ℂ)).re| ≤ 1 / 2 := by rw [Complex.sub_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num]; exact abs_le.mpr ⟨by linarith [hzp.1], by linarith [hzp.2.1]⟩
          have hsq : (((n + K₀ : ℕ) : ℝ) - |t₀|) ^ 2 ≤ ((z - (1 / 2 : ℂ)).im - t₀) ^ 2 := by rw [show (z - (1 / 2 : ℂ)).im = z.im by simp, ← sq_abs (z.im - t₀)]; exact pow_le_pow_left₀ (by linarith) (by have := abs_sub_abs_le_abs_sub z.im t₀; linarith [hzp.2.2.1]) 2
          exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((hCs _ hre).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))) hCs_pos.le))) (Nat.cast_nonneg _)
        · rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right (hLayer (n + K₀)).2.2 (by positivity)).trans_eq (by dsimp only [Function.comp_apply]; ring))
  have hpair_abs : Summable fun p : ℕ × ℕ => |(m (Nat.pair p.1 p.2) : ℝ) * (Φ (ρ (Nat.pair p.1 p.2) - (1 / 2 : ℂ))).re| := (summable_prod_of_nonneg fun _ => abs_nonneg _).mpr ⟨fun n => (hrow_abs n).1, hrow_sum_abs⟩
  have hrow_sum : Summable fun n : ℕ => ∑ z ∈ Z_layer n, ((analyticOrderAt Λ z).toNat : ℝ) * (Φ (z - (1 / 2 : ℂ))).re :=
    (hrow_sum_abs.congr fun n => (hrow_abs n).2).of_norm_bounded_eventually (Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]))
  have htsum_eq : ∑' k : ℕ, (m k : ℝ) * (Φ (ρ k - (1 / 2 : ℂ))).re = ∑' n : ℕ, ∑ z ∈ Z_layer n, ((analyticOrderAt Λ z).toNat : ℝ) * (Φ (z - (1 / 2 : ℂ))).re :=
    ((Nat.pairEquiv.tsum_eq (fun k => (m k : ℝ) * (Φ (ρ k - (1 / 2 : ℂ))).re)).symm).trans
      ((hpair_abs.of_abs.tsum_prod' fun n => (layer_row_sum_eq Z_layer Λ n (fun z => (Φ (z - (1 / 2 : ℂ))).re)).1).trans (tsum_congr fun n => (layer_row_sum_eq Z_layer Λ n (fun z => (Φ (z - (1 / 2 : ℂ))).re)).2))
  refine ⟨(Equiv.summable_iff Nat.pairEquiv).mp (show Summable ((fun k => (m k : ℝ) * (Φ (ρ k - (1 / 2 : ℂ))).re) ∘ Nat.pairEquiv) from hpair_abs.of_abs), ?_⟩
  set g : ℂ → ℝ := fun z => ((analyticOrderAt Λ z).toNat : ℝ) * (Φ (z - (1 / 2 : ℂ))).re; set S_part : ℕ → Finset ℂ := fun M => (Finset.range M).biUnion Z_layer
  have hS_sum : ∀ M : ℕ, ∑ z ∈ S_part M, g z = ∑ j ∈ Finset.range M, ∑ z ∈ Z_layer j, g z := fun M => Finset.sum_biUnion fun i _ j _ hij => Finset.disjoint_left.mpr fun z hzi hzj => by
    have hi := (hLayer i).1 z hzi; have hj := (hLayer j).1 z hzj
    exact (Nat.lt_or_gt_of_ne hij).elim (fun hlt => absurd (show (i : ℝ) + 1 ≤ (j : ℝ) by exact_mod_cast hlt) (by linarith)) (fun hlt => absurd (show (j : ℝ) + 1 ≤ (i : ℝ) by exact_mod_cast hlt) (by linarith))
  have hdiff : Tendsto (fun n : ℕ => (∑ z ∈ Z_rect n, ((analyticOrderAt Λ z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))).re - ∑ j ∈ Finset.range n, ∑ z ∈ Z_layer j, g z) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hrow_sum_abs.congr fun n => (hrow_abs n).2).tendsto_atTop_zero
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn; obtain ⟨hT_gt, hT_lt⟩ := hT n hn
    have hsub1 : S_part n ⊆ Z_rect n := fun z hz => by obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp hz; have hzp := (hLayer j).1 z hzj; exact hZm n hn z hzp.1 hzp.2.1 (by linarith [show (j : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast Finset.mem_range.mp hj]) hzp.2.2.2.2.1
    have hsub2 : Z_rect n ⊆ S_part (n + 1) := fun z hz => by obtain ⟨h0, h1, him, hΛ0⟩ := hZp n hn z hz; exact Finset.mem_biUnion.mpr ⟨Nat.floor |z.im|, Finset.mem_range.mpr (by exact_mod_cast (by linarith [Nat.floor_le (abs_nonneg z.im)] : (Nat.floor |z.im| : ℝ) < (n : ℝ) + 1)), (hLayer _).2.1 z h0 h1 (Nat.floor_le (abs_nonneg z.im)) (Nat.lt_floor_add_one _) hΛ0⟩
    rw [show (∑ z ∈ Z_rect n, ((analyticOrderAt Λ z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))).re = ∑ z ∈ Z_rect n, g z by rw [Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [g]; simp [Complex.mul_re], ← hS_sum n, ← Finset.sum_sdiff hsub1, add_sub_cancel_right]
    refine (norm_sum_le (Z_rect n \ S_part n) g).trans ((Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
      obtain ⟨hz2, hnz1⟩ := Finset.mem_sdiff.mp hz; rcases Finset.mem_biUnion.mp (hsub2 hz2) with ⟨j, hj, hzj⟩
      exact (Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj)).elim (fun hlt => False.elim (hnz1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hlt, hzj⟩))) (fun heq => heq ▸ hzj)) fun _ _ _ => norm_nonneg _).trans_eq (Finset.sum_congr rfl fun _ _ => by simp [g, Real.norm_eq_abs]))
  have hlim := hdiff.add hrow_sum.tendsto_sum_tsum_nat; rw [zero_add, ← htsum_eq] at hlim; exact hlim.congr fun _ => sub_add_cancel _ _

private lemma unified_wall1_of_layers {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (Λ_zero Λ_cap : ℂ → ℂ)
    (Z_layer : ℕ → Finset ℂ) {C₁ C₂ C₃ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hLayer : ∀ n : ℕ, (∀ ρ ∈ Z_layer n, 0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧ Λ_zero ρ = 0 ∧ 1 ≤ (analyticOrderAt Λ_zero ρ).toNat) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → (n : ℝ) ≤ |ρ.im| → |ρ.im| < (n : ℝ) + 1 → Λ_zero ρ = 0 → ρ ∈ Z_layer n) ∧
      (∑ ρ ∈ Z_layer n, ((analyticOrderAt Λ_zero ρ).toNat : ℝ) ≤ C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4))))
    (hZeroRe : ∀ z : ℂ, Λ_zero z = 0 → 0 < z.re ∧ z.re < 1) (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) (T : ℕ → ℝ)
    (hT : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < T n ∧ T n < (n : ℝ) + 1 ∧ ∀ u ∈ Set.Icc (1 - σ) σ, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ‖logDeriv Λ_cap ((u : ℂ) + ((sgn * T n : ℝ) : ℂ) * Complex.I)‖ ≤ C₂ * (Real.log ((N : ℝ) * ((n : ℝ) + 4))) ^ 2 + C₃ * Real.exp (Real.pi * ((n : ℝ) + 1)))
    (G1 G2 : (ℕ → ℂ) → ℝ → ℂ) (hG1 : ∀ f, Integrable (G1 f)) (hG2 : ∀ f, Integrable (G2 f)) (P : (ℕ → ℂ) → ℂ)
    (hRect : ∀ (f : ℕ → ℂ) (n : ℕ), 2 ≤ n → ∃ Z : Finset ℂ, (∀ z ∈ Z, 1 - σ < z.re ∧ z.re < σ ∧ -T n < z.im ∧ z.im < T n ∧ Λ_zero z = 0) ∧
      (∀ z : ℂ, 1 - σ < z.re → z.re < σ → -T n < z.im → z.im < T n → Λ_zero z = 0 → z ∈ Z) ∧
      let Φ := primeLogGaussianWeilKernel N_cut α t₀ f
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t in (-T n)..(T n), logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) + G1 f t) +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t in (-T n)..(T n), logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))) + G2 f t) +
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ((∫ u in (1 - σ)..σ, logDeriv Λ_cap ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
        (∫ u in (1 - σ)..σ, logDeriv Λ_cap ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((T n : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ)))) + P f = ∑ z ∈ Z, ((analyticOrderAt Λ_zero z).toNat : ℂ) * Φ (z - (1 / 2 : ℂ))) :
    ∀ f : ℕ → ℂ, Summable (fun k => (layerEnumMult Z_layer Λ_zero k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (layerEnumRho Z_layer k - (1 / 2 : ℂ))).re) ∧
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, G1 f t) + ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, G2 f t) + P f).re +
        (primePowerWeilSum (fun n => χ (n : ZMod N)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re =
          ∑' k, (layerEnumMult Z_layer Λ_zero k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (layerEnumRho Z_layer k - (1 / 2 : ℂ))).re := fun f => by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hT_top : Tendsto T atTop atTop := tendsto_atTop_mono' atTop ((eventually_ge_atTop 2).mono fun n hn => (hT n hn).1.le) tendsto_natCast_atTop_atTop
  have hT_neg : Tendsto (fun n => -T n) atTop atBot := tendsto_neg_atTop_atBot.comp hT_top
  have hEx : ∀ n, ∃ Z : Finset ℂ, 2 ≤ n → _ := fun n => if hn : 2 ≤ n then let ⟨Z, h⟩ := hRect f n hn; ⟨Z, fun _ => h⟩ else ⟨∅, fun h => False.elim (hn h)⟩
  choose Z_rect hZ using hEx; have hInt := vertical_gamma_and_L_integrable χ N_cut hα t₀ hσ f; set c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hRZ := layerEnum_zeroSum_summable_and_tendsto (N := N) Λ_zero Z_layer hC₁ hLayer N_cut hα t₀ f T (fun n hn => ⟨(hT n hn).1, (hT n hn).2.1⟩) Z_rect
    (fun n hn z hz => let h := (hZ n hn).1 z hz; let hr := hZeroRe z h.2.2.2.2; ⟨hr.1, hr.2, abs_lt.mpr ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩)
    (fun n hn z h0 h1 him h0z => (hZ n hn).2.1 z (by linarith) (by linarith) (abs_lt.mp him).1 (abs_lt.mp him).2 h0z)
  have hC := Complex.continuous_re.continuousAt.tendsto.comp
    (((((MeasureTheory.intervalIntegral_tendsto_integral hInt.1 hT_neg hT_top).const_mul c).add ((MeasureTheory.intervalIntegral_tendsto_integral (hG1 f) hT_neg hT_top).const_mul c)).add
      (((MeasureTheory.intervalIntegral_tendsto_integral hInt.2.1 hT_neg hT_top).const_mul c).add ((MeasureTheory.intervalIntegral_tendsto_integral (hG2 f) hT_neg hT_top).const_mul c))).add
        (horizTerm_tendsto_zero Λ_cap N_cut t₀ f hα hσ hC₂ hC₃ hN1 T (fun n hn => ⟨(hT n hn).1, (hT n hn).2.2⟩)) |>.add (tendsto_const_nhds (x := P f)))
  have hLHS : Tendsto (fun n => (∑ z ∈ Z_rect n, ((analyticOrderAt Λ_zero z).toNat : ℂ) * primeLogGaussianWeilKernel N_cut α t₀ f (z - (1 / 2 : ℂ))).re) atTop _ :=
    hC.congr' ((eventually_ge_atTop 2).mono fun n hn => by dsimp only [Function.comp_apply]; rw [← (hZ n hn).2.2, intervalIntegral.integral_add hInt.1.intervalIntegrable (hG1 f).intervalIntegrable, intervalIntegral.integral_add hInt.2.1.intervalIntegrable (hG2 f).intervalIntegrable, mul_add, mul_add])
  have hPr : (c * (∫ t : ℝ, logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) * primeLogGaussianWeilKernel N_cut α t₀ f (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))) +
      c * (∫ t : ℝ, logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) * primeLogGaussianWeilKernel N_cut α t₀ f (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))))).re =
      (primePowerWeilSum (fun n => χ (n : ZMod N)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re := by
    rw [← primeSideContourFunctional_eq_primePowerWeilSum χ N_cut hα t₀ hσ f]; unfold primeSideContourFunctional; dsimp only
    rw [show (fun t : ℝ => deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) / DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) * gaussianToeplitzWeilKernel (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) +
        deriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) / DirichletCharacter.LFunction χ⁻¹ ((σ : ℂ) + Complex.I * (t : ℂ)) * gaussianToeplitzWeilKernel (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) =
        fun t : ℝ => logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) * primeLogGaussianWeilKernel N_cut α t₀ f (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) +
        logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) * primeLogGaussianWeilKernel N_cut α t₀ f (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))) from funext fun _ => by simp only [logDeriv_apply]; rfl, integral_add hInt.1 hInt.2.1, mul_add]
  refine ⟨hRZ.1, ?_⟩; rw [← hPr, ← tendsto_nhds_unique hLHS hRZ.2]; simp only [add_zero, Complex.add_re]; ring

private lemma dirichlet_wall1_summable_discharge {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, (∀ k, 0 < (ρ k).re ∧ (ρ k).re < 1 ∧ (m k = 0 ∧ ρ k = 1 / 2 ∨ DirichletCharacter.LFunction χ (ρ k) = 0)) ∧
      (∀ f, Summable fun k => (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      (∀ f, dirichletArchAndPoleSide χ N_cut α t₀ σ f + (primePowerWeilSum (fun n => χ (n : ZMod N)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re =
          ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) := by
  obtain ⟨Z_layer, C₁, C₂, C₃, hC₁, hC₂, hC₃, hLayer, T, hT⟩ := completedLFunction_good_height_and_horiz_bound hN2 h_prim hσ
  have hMain := unified_wall1_of_layers χ (DirichletCharacter.completedLFunction χ) (DirichletCharacter.completedLFunction χ) Z_layer hC₁ hC₂ hC₃ hLayer
    (fun _ => completedLFunction_zero_re_mem_Ioo hN2 h_prim) N_cut hα t₀ hσ T (fun n hn => ⟨(hT n hn).1, (hT n hn).2.1, (hT n hn).2.2.2⟩)
    (fun f t => logDeriv χ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) * primeLogGaussianWeilKernel N_cut α t₀ f (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))
    (fun f t => (logDeriv χ⁻¹.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * primeLogGaussianWeilKernel N_cut α t₀ f (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))))
    (fun f => (vertical_gamma_and_L_integrable χ N_cut hα t₀ hσ f).2.2.1) (fun f => (vertical_gamma_and_L_integrable χ N_cut hα t₀ hσ f).2.2.2.1) (fun _ => 0)
    (fun f n hn => by obtain ⟨Z, hZp, hZm, _, hSp⟩ := finiteRectContour_split_identity hN2 h_prim (Finset.range N_cut) α t₀ (fun k => Real.log (k : ℝ)) f hσ (lt_of_le_of_lt (by exact_mod_cast (by linarith : 0 ≤ n)) (hT n hn).1) (hT n hn).2.2.1
                      exact ⟨Z, fun z hz => let h := hZp z hz; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, hZm, by simpa only [primeLogGaussianWeilKernel, add_zero, add_mul, add_assoc] using hSp⟩)
  refine ⟨layerEnumRho Z_layer, layerEnumMult Z_layer (DirichletCharacter.completedLFunction χ), fun k => ?_, fun f => (hMain f).1, fun f => by simpa only [dirichletArchAndPoleSide, add_zero] using (hMain f).2⟩
  simp only [layerEnumRho, layerEnumMult]; split_ifs with h
  · have hzp := (hLayer _).1 _ (Finset.mem_toList.mp (List.getElem_mem h)); exact ⟨hzp.1, hzp.2.1, Or.inr (by rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (Or.inr (by linarith : N ≠ 1)), hzp.2.2.2.2.1, zero_div])⟩
  · exact ⟨by norm_num, by norm_num, Or.inl ⟨rfl, rfl⟩⟩

private lemma zeta_wall1_summable_discharge (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, (∀ k, 0 < (ρ k).re ∧ (ρ k).re < 1 ∧ (m k = 0 ∧ ρ k = 1 / 2 ∨ riemannZeta (ρ k) = 0)) ∧
      (∀ f, Summable fun k => (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      (∀ f, zetaArchAndPoleSide N_cut α t₀ σ f + (primePowerWeilSum (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re =
          ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) := by
  obtain ⟨Z_layer, C₁, C₂, C₃, hC₁, hC₂, hC₃, hLayer, T, hT⟩ := xiZeta_good_height_and_horiz_bound hσ
  have hMain := unified_wall1_of_layers (1 : DirichletCharacter ℂ 1) xiZeta completedRiemannZeta Z_layer hC₁ hC₂ hC₃ (fun n => by simpa using hLayer n)
    (fun _ => xiZeta_zero_re_mem_Ioo) N_cut hα t₀ hσ T (fun n hn => ⟨(hT n hn).1, (hT n hn).2.1, by simpa using (hT n hn).2.2.2⟩)
    (fun f t => logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * primeLogGaussianWeilKernel N_cut α t₀ f (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))
    (fun f t => logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * primeLogGaussianWeilKernel N_cut α t₀ f (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))))
    (fun f => (vertical_gamma_and_L_integrable (1 : DirichletCharacter ℂ 1) N_cut hα t₀ hσ f).2.2.2.2.1) (fun f => (vertical_gamma_and_L_integrable (1 : DirichletCharacter ℂ 1) N_cut hα t₀ hσ f).2.2.2.2.2)
    (fun f => primeLogGaussianWeilKernel N_cut α t₀ f (-1 / 2 : ℂ) + primeLogGaussianWeilKernel N_cut α t₀ f (1 / 2 : ℂ))
    (fun f n hn => by obtain ⟨Z, hZp, hZm, hSp⟩ := zeta_finiteRectContour_split_identity (Finset.range N_cut) α t₀ (fun k => Real.log (k : ℝ)) f hσ (lt_of_le_of_lt (by exact_mod_cast (by linarith : 0 ≤ n)) (hT n hn).1) (hT n hn).2.2.1
                      refine ⟨Z, fun z hz => let h := hZp z hz; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, hZm, ?_⟩
                      simp only [inv_one, DirichletCharacter.LFunction_modOne_eq, primeLogGaussianWeilKernel]; have hs := hSp; simp only [add_mul] at hs; linear_combination hs)
  refine ⟨layerEnumRho Z_layer, layerEnumMult Z_layer xiZeta, fun k => ?_, fun f => (hMain f).1, fun f => by unfold zetaArchAndPoleSide; dsimp only; rw [← (hMain f).2]; congr 2; ring⟩
  simp only [layerEnumRho, layerEnumMult]; split_ifs with h
  · set z := (Z_layer (Nat.unpair k).1).toList[(Nat.unpair k).2]; have hzp := (hLayer _).1 z (Finset.mem_toList.mp (List.getElem_mem h))
    have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hzp; linarith [hzp.1]
    have hz1 : z ≠ 1 := fun h1 => by rw [h1, Complex.one_re] at hzp; linarith [hzp.2.1]
    have hcrz : completedRiemannZeta z = 0 := by have hxi := hzp.2.2.2.2.1; rw [xiZeta_eq_mul_completedRiemannZeta hz0 hz1] at hxi; exact (mul_eq_zero.mp hxi).resolve_left (mul_ne_zero hz0 (sub_ne_zero.mpr hz1))
    exact ⟨hzp.1, hzp.2.1, Or.inr (by rw [riemannZeta_def_of_ne_zero hz0, hcrz, zero_div])⟩
  · exact ⟨by norm_num, by norm_num, Or.inl ⟨rfl, rfl⟩⟩

-- SECTION 3: DEDEKIND `ζ_{ℚ(i)}`, `ζ_{ℚ(ω)}`, & `ζ_{ℚ(ζ_{12})}` WALL #1 TIER-(A) DISCHARGE

noncomputable def twistZetaQi (n : ℕ) : ℂ := (1 : DirichletCharacter ℂ 1) (n : ZMod 1) + char4C (n : ZMod 4)
noncomputable def twistZetaQw (n : ℕ) : ℂ := let _ : Fact (Nat.Prime 3) := fact_prime3; (1 : DirichletCharacter ℂ 1) (n : ZMod 1) + oddPrimeQuadCharC 3 (n : ZMod 3)
noncomputable def twistDedekindQ12 (n : ℕ) : ℂ := let _ : Fact (Nat.Prime 3) := fact_prime3; (1 : DirichletCharacter ℂ 1) (n : ZMod 1) + oddPrimeQuadCharC 3 (n : ZMod 3) + char4C (n : ZMod 4) + char12EvenC (n : ZMod 12)
noncomputable def zetaQiWeilFunctional (N_cut : ℕ) (α t₀ σ : ℝ) (f : ℕ → ℂ) : ℝ :=
  (zetaArchAndPoleSide N_cut α t₀ σ f + dirichletArchAndPoleSide char4C N_cut α t₀ σ f) + (primePowerWeilSum twistZetaQi (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re
noncomputable def zetaQwWeilFunctional (N_cut : ℕ) (α t₀ σ : ℝ) (f : ℕ → ℂ) : ℝ :=
  let _ : Fact (Nat.Prime 3) := fact_prime3; (zetaArchAndPoleSide N_cut α t₀ σ f + dirichletArchAndPoleSide (oddPrimeQuadCharC 3) N_cut α t₀ σ f) + (primePowerWeilSum twistZetaQw (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re
noncomputable def dedekindQ12WeilFunctional (N_cut : ℕ) (α t₀ σ : ℝ) (f : ℕ → ℂ) : ℝ :=
  let _ : Fact (Nat.Prime 3) := fact_prime3; (zetaArchAndPoleSide N_cut α t₀ σ f + dirichletArchAndPoleSide (oddPrimeQuadCharC 3) N_cut α t₀ σ f + dirichletArchAndPoleSide char4C N_cut α t₀ σ f + dirichletArchAndPoleSide char12EvenC N_cut α t₀ σ f) +
    (primePowerWeilSum twistDedekindQ12 (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re

private lemma quadratic_dedekind_wall1_discharge {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    let Q := fun f => (zetaArchAndPoleSide N_cut α t₀ σ f + dirichletArchAndPoleSide χ N_cut α t₀ σ f) +
      (primePowerWeilSum (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1) + χ (n : ZMod N)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re
    ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, (∀ f, Summable fun k => (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      (∀ f, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q f = ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      ((RiemannHypothesisTarget ∧ ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
        TrueWeilExplicitFormulaContract Q (fun f => ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧ WeilExplicitPositivityContract Q) := by
  dsimp only; obtain ⟨ρ₀, m₀, hρ₀, hs₀, hid₀⟩ := zeta_wall1_summable_discharge N_cut hα t₀ hσ
  obtain ⟨ρ₁, m₁, hρ₁, hs₁, hid₁⟩ := dirichlet_wall1_summable_discharge hN2 h_prim N_cut hα t₀ hσ
  let ρ : ℕ → ℂ := fun k => ![ρ₀, ρ₁] (e2.symm k).1 (e2.symm k).2; let m : ℕ → ℕ := fun k => ![m₀, m₁] (e2.symm k).1 (e2.symm k).2
  have hg : ∀ f, Summable (fun k => (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      (∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) = (∑' n, (m₀ n : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ₀ n - (1 / 2 : ℂ))).re) + (∑' n, (m₁ n : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ₁ n - (1 / 2 : ℂ))).re) := fun f =>
    (interleave2_and_interleave4_tsum_eq_sum (fun i n => (![m₀, m₁] i n : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (![ρ₀, ρ₁] i n - (1 / 2 : ℂ))).re) (fun | ⟨0, _⟩ => hs₀ f | ⟨1, _⟩ => hs₁ f) (fun _ _ => 0) (fun _ => summable_zero)).1
  have hId : ∀ f, (∀ n, isSingleSourceFlicker n = false → f n = 0) → (zetaArchAndPoleSide N_cut α t₀ σ f + dirichletArchAndPoleSide χ N_cut α t₀ σ f) +
        (primePowerWeilSum (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1) + χ (n : ZMod N)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re = ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re := fun f _ => by
    rw [(primePowerWeilSum_add_and_quad_bounded (Finset.range N_cut) hα t₀ (fun n => Real.log (n : ℝ)) f (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) (fun n => χ (n : ZMod N)) (fun _ => 0) (fun _ => 0)
      (fun n => (1 : DirichletCharacter ℂ 1).norm_le_one _) (fun n => χ.norm_le_one _) (fun _ => by simp) (fun _ => by simp)).1, Complex.add_re, (hg f).2, ← hid₀ f, ← hid₁ f]; ring
  refine ⟨ρ, m, fun f => (hg f).1, hId, fun ⟨hRH, hGχ⟩ => (guinandWeil_criticalLine_discharges_trueWeilExplicitFormulaContract N_cut hα t₀ ρ m _).1 (fun k => ?_) hId⟩
  dsimp only [ρ]; match (e2.symm k).1 with
  | ⟨0, _⟩ => exact (hρ₀ _).2.2.elim (fun h => by simp [h.2]) (fun hz => hRH _ hz (hρ₀ _).1 (hρ₀ _).2.1)
  | ⟨1, _⟩ => exact (hρ₁ _).2.2.elim (fun h => by simp [h.2]) (fun hz => hGχ _ hz (hρ₁ _).1 (hρ₁ _).2.1)

/-- Unconditional Wall #1 single-interleaved-`tsum` (`e2`) Guinand–Weil explicit formula for `ζ_{ℚ(i)}` and `ζ_{ℚ(ω)}`, plus GRH positivity discharge. -/
theorem zetaQi_and_zetaQw_weilExplicitFormula_tierA_discharge (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    (∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, (∀ f, Summable fun k => (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      (∀ f, (∀ n, isSingleSourceFlicker n = false → f n = 0) → zetaQiWeilFunctional N_cut α t₀ σ f = ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      ((RiemannHypothesisTarget ∧ ∀ s : ℂ, DirichletCharacter.LFunction char4C s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
        TrueWeilExplicitFormulaContract (zetaQiWeilFunctional N_cut α t₀ σ) (fun f => ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧ WeilExplicitPositivityContract (zetaQiWeilFunctional N_cut α t₀ σ))) ∧
    (∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, (∀ f, Summable fun k => (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      (∀ f, (∀ n, isSingleSourceFlicker n = false → f n = 0) → zetaQwWeilFunctional N_cut α t₀ σ f = ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      ((RiemannHypothesisTarget ∧ ∀ s : ℂ, DirichletCharacter.LFunction (let _ := fact_prime3; oddPrimeQuadCharC 3) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
        TrueWeilExplicitFormulaContract (zetaQwWeilFunctional N_cut α t₀ σ) (fun f => ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧ WeilExplicitPositivityContract (zetaQwWeilFunctional N_cut α t₀ σ))) :=
  let _ : Fact (Nat.Prime 3) := fact_prime3
  ⟨quadratic_dedekind_wall1_discharge (by norm_num : 2 ≤ 4) char4_char8_primitive_and_lifts.1.1 N_cut hα t₀ hσ,
   quadratic_dedekind_wall1_discharge (by norm_num : 2 ≤ 3) (oddPrimeQuadCharC_primitive_and_lift 3 (by norm_num)).1 N_cut hα t₀ hσ⟩

/-- Unconditional Wall #1 single-interleaved-`tsum` (`e4`) Guinand–Weil explicit formula for `ζ_{ℚ(ζ_{12})}`,
    welded to `dirichletChar12_exhaustive`, conditional GRH positivity discharge, and ramified-prime sums at `p = 2, 3`. -/
theorem dedekindQ12_weilExplicitFormula_tierA_discharge (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    (∀ χ : DirichletCharacter ℂ 12, χ = 1 ∨ χ = DirichletCharacter.changeLevel (by norm_num : 3 ∣ 12) (let _ := fact_prime3; oddPrimeQuadCharC 3) ∨
      χ = DirichletCharacter.changeLevel (by norm_num : 4 ∣ 12) char4C ∨ χ = char12EvenC) ∧
    ((1 : DirichletCharacter ℂ 1) ((2 : ℕ) : ZMod 1) = 1 ∧ (let _ := fact_prime3; oddPrimeQuadCharC 3 ((2 : ℕ) : ZMod 3)) = -1 ∧ char4C ((2 : ℕ) : ZMod 4) = 0 ∧ char12EvenC ((2 : ℕ) : ZMod 12) = 0 ∧ twistDedekindQ12 2 = 0) ∧
    ((1 : DirichletCharacter ℂ 1) ((3 : ℕ) : ZMod 1) = 1 ∧ (let _ := fact_prime3; oddPrimeQuadCharC 3 ((3 : ℕ) : ZMod 3)) = 0 ∧ char4C ((3 : ℕ) : ZMod 4) = -1 ∧ char12EvenC ((3 : ℕ) : ZMod 12) = 0 ∧ twistDedekindQ12 3 = 0) ∧
    (∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, (∀ f, Summable fun k => (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      (∀ f, (∀ n, isSingleSourceFlicker n = false → f n = 0) → dedekindQ12WeilFunctional N_cut α t₀ σ f = ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      ((RiemannHypothesisTarget ∧ (∀ s : ℂ, DirichletCharacter.LFunction (let _ := fact_prime3; oddPrimeQuadCharC 3) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
        (∀ s : ℂ, DirichletCharacter.LFunction char4C s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧ (∀ s : ℂ, DirichletCharacter.LFunction char12EvenC s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2)) →
        TrueWeilExplicitFormulaContract (dedekindQ12WeilFunctional N_cut α t₀ σ) (fun f => ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧ WeilExplicitPositivityContract (dedekindQ12WeilFunctional N_cut α t₀ σ))) := by
  let _ : Fact (Nat.Prime 3) := fact_prime3
  have h1 : ∀ r : ℕ, (1 : DirichletCharacter ℂ 1) (r : ZMod 1) = 1 := fun r => by rw [Subsingleton.elim (r : ZMod 1) 1, map_one]
  have h4 : ∀ r : ℕ, char4C (r : ZMod 4) = ((ZMod.χ₄ (r : ZMod 4) : ℤ) : ℂ) := fun r => by simpa only [Int.cast_natCast] using (char4_char8_primitive_and_lifts.1.2.2.2.1 (r : ℤ)).symm
  have h12 : ∀ r : ℕ, char12EvenC (r : ZMod 12) = (chi12Z (r : ℤ) : ℂ) := fun r => by simpa only [Int.cast_natCast] using (char12EvenC_primitive_and_lift.2.2.2.1 (r : ℤ)).symm
  have h3_2 : oddPrimeQuadCharC 3 ((2 : ℕ) : ZMod 3) = -1 := by rw [show ((2 : ℕ) : ZMod 3) = (-1 : ZMod 3) by rfl]; exact (oddPrimeQuadCharC_primitive_and_lift 3 (by norm_num)).2.2.2.1 rfl
  have h3_3 : oddPrimeQuadCharC 3 ((3 : ℕ) : ZMod 3) = 0 := by rw [show ((3 : ℕ) : ZMod 3) = 0 by rfl, MulChar.map_zero]
  have h4_2 : char4C ((2 : ℕ) : ZMod 4) = 0 := by rw [h4 2, show ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 from rfl]; norm_num
  have h4_3 : char4C ((3 : ℕ) : ZMod 4) = -1 := by rw [h4 3, show ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 from rfl]; norm_num
  have h12_2 : char12EvenC ((2 : ℕ) : ZMod 12) = 0 := by rw [h12 2, show chi12Z ((2 : ℕ) : ℤ) = 0 from rfl]; norm_num
  have h12_3 : char12EvenC ((3 : ℕ) : ZMod 12) = 0 := by rw [h12 3, show chi12Z ((3 : ℕ) : ℤ) = 0 from rfl]; norm_num
  obtain ⟨ρ₀, m₀, hρ₀, hs₀, hid₀⟩ := zeta_wall1_summable_discharge N_cut hα t₀ hσ
  obtain ⟨ρ₁, m₁, hρ₁, hs₁, hid₁⟩ := dirichlet_wall1_summable_discharge (by norm_num : 2 ≤ 3) (oddPrimeQuadCharC_primitive_and_lift 3 (by norm_num)).1 N_cut hα t₀ hσ
  obtain ⟨ρ₂, m₂, hρ₂, hs₂, hid₂⟩ := dirichlet_wall1_summable_discharge (by norm_num : 2 ≤ 4) char4_char8_primitive_and_lifts.1.1 N_cut hα t₀ hσ
  obtain ⟨ρ₃, m₃, hρ₃, hs₃, hid₃⟩ := dirichlet_wall1_summable_discharge (by norm_num : 2 ≤ 12) char12EvenC_primitive_and_lift.1 N_cut hα t₀ hσ
  let ρ : ℕ → ℂ := fun k => ![ρ₀, ρ₁, ρ₂, ρ₃] (e4.symm k).1 (e4.symm k).2; let m : ℕ → ℕ := fun k => ![m₀, m₁, m₂, m₃] (e4.symm k).1 (e4.symm k).2
  have hg : ∀ f, Summable (fun k => (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧ (∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) =
        (∑' n, (m₀ n : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ₀ n - (1 / 2 : ℂ))).re) + (∑' n, (m₁ n : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ₁ n - (1 / 2 : ℂ))).re) +
        (∑' n, (m₂ n : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ₂ n - (1 / 2 : ℂ))).re) + (∑' n, (m₃ n : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ₃ n - (1 / 2 : ℂ))).re) := fun f =>
    (interleave2_and_interleave4_tsum_eq_sum (fun _ _ => 0) (fun _ => summable_zero) (fun i n => (![m₀, m₁, m₂, m₃] i n : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (![ρ₀, ρ₁, ρ₂, ρ₃] i n - (1 / 2 : ℂ))).re) (fun | ⟨0, _⟩ => hs₀ f | ⟨1, _⟩ => hs₁ f | ⟨2, _⟩ => hs₂ f | ⟨3, _⟩ => hs₃ f)).2
  have hId : ∀ f, (∀ n, isSingleSourceFlicker n = false → f n = 0) → dedekindQ12WeilFunctional N_cut α t₀ σ f = ∑' k, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re := fun f _ => by
    unfold dedekindQ12WeilFunctional twistDedekindQ12; dsimp only
    rw [(primePowerWeilSum_add_and_quad_bounded (Finset.range N_cut) hα t₀ (fun n => Real.log (n : ℝ)) f (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) (fun n => oddPrimeQuadCharC 3 (n : ZMod 3))
      (fun n => char4C (n : ZMod 4)) (fun n => char12EvenC (n : ZMod 12)) (fun n => (1 : DirichletCharacter ℂ 1).norm_le_one _) (fun n => (oddPrimeQuadCharC 3).norm_le_one _)
      (fun n => char4C.norm_le_one _) (fun n => char12EvenC.norm_le_one _)).2, Complex.add_re, Complex.add_re, Complex.add_re, (hg f).2, ← hid₀ f, ← hid₁ f, ← hid₂ f, ← hid₃ f]; ring
  refine ⟨dirichletChar12_exhaustive, ⟨h1 2, h3_2, h4_2, h12_2, by unfold twistDedekindQ12; dsimp only; rw [h1 2, h3_2, h4_2, h12_2]; norm_num⟩,
    ⟨h1 3, h3_3, h4_3, h12_3, by unfold twistDedekindQ12; dsimp only; rw [h1 3, h3_3, h4_3, h12_3]; norm_num⟩,
    ρ, m, fun f => (hg f).1, hId, fun ⟨hRH, hG3, hG4, hG12⟩ => (guinandWeil_criticalLine_discharges_trueWeilExplicitFormulaContract N_cut hα t₀ ρ m _).1 (fun k => ?_) hId⟩
  dsimp only [ρ]; match (e4.symm k).1 with
  | ⟨0, _⟩ => exact (hρ₀ _).2.2.elim (fun h => by simp [h.2]) (fun hz => hRH _ hz (hρ₀ _).1 (hρ₀ _).2.1)
  | ⟨1, _⟩ => exact (hρ₁ _).2.2.elim (fun h => by simp [h.2]) (fun hz => hG3 _ hz (hρ₁ _).1 (hρ₁ _).2.1)
  | ⟨2, _⟩ => exact (hρ₂ _).2.2.elim (fun h => by simp [h.2]) (fun hz => hG4 _ hz (hρ₂ _).1 (hρ₂ _).2.1)
  | ⟨3, _⟩ => exact (hρ₃ _).2.2.elim (fun h => by simp [h.2]) (fun hz => hG12 _ hz (hρ₃ _).1 (hρ₃ _).2.1)

end

end ExactFlickerTheorem.RiemannHypothesis.Research.DedekindCyclotomic12WeilExplicitDischargeBridge
