module

public import RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge
public import RiemannHypothesis.Research.ERHThreeChannelDecoupledAlignmentBridge
public import RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge
public import RiemannHypothesis.Research.WeilDynamicAnchorGuard42AndSchurBridge
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.NodeTargetedWeilWitnessAndNewtonianTailBridge

open Complex Real Filter Topology Set Metric Matrix
open scoped Classical BigOperators Matrix
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge
  (u085 inOpenCrescent085 inOpenCrescent085_u085_iff u085_neg_nat_trivial_zero_exclusion
   erh_crescent_master_exclusion)
open ExactFlickerTheorem.RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge
  (newtonianDisk085 u085_re_gt_iff_disk u085_newtonian_exponent_pencil
   flickerCompress flickerParallax flickerCompress_strictMono flickerParallax_eq_sub_inv)
open ExactFlickerTheorem.RiemannHypothesis.Research.WeilDynamicAnchorGuard42AndSchurBridge
  (weilGramQuadForm weilSignedDiscrepancy vecNormSq signedWeilGram_positivity_and_rayleigh_split)
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHThreeChannelDecoupledAlignmentBridge
  (erh_channel3_rmhb_weil_jensen_crescent_alignment)

@[expose] public section

/-!
# Run 15 (`15-M4`) — Node-Targeted Off-Line Weil Witness (`C1`), Unconditional `k ≥ 2`
  Newtonian Prime-Power Euler Tail Bound (`C3`) & `#085` Flicker Parallax Sign-Flip

Quarantined `ℝ`/`ℂ` Stage-10 companion bridge (`LAW-5` `< 600` lines) proving three unconditional
theorems directly over `14A-M1`, `14A-M2`, `CTZ-1/2/3`, and `WeilDynamicAnchorGuard42`:
1. `node_targeted_simple_zero_offline_neg_witness`: for any `F : ℂ → ℂ` real on `ℝ` with a simple
   zero at `γ₁ ∈ ℝ` (`F γ₁ = 0`, `HasDerivAt F r γ₁`, `r ≠ 0`), every small `0 < δ < δ₀ ≤ 1/2`
   places `s_δ = (1/2 + δ) + i γ₁` strictly inside `inOpenCrescent085` (excluding all real and
   complex trivial zeros via `u085_neg_nat_trivial_zero_exclusion` and `erh_crescent_master_exclusion`),
   drives `Re(F(γ₁ + iδ) * conj(F(γ₁ - iδ))) < 0`, and produces a negative `weilSignedDiscrepancy`.
2. `newtonian_k_ge_2_euler_tail_abs_bound`: for `1/2 < σ`, `2 ≤ B`, `s.re = σ`, and any bounded
   `χ : ℕ → ℂ` (`∀ n, ‖χ n‖ ≤ 1`), every `k ≥ 2` maps `u085 (k * s)` strictly into
   `newtonianDisk085 k` and `‖u085 (k * s) - 1/2‖ < 1/2`, MVT telescoping proves
   `∑_{n = B+1}^N n^{-2σ} ≤ B^{1 - 2σ} / (2σ - 1)`, and the `k ≥ 2` prime-power Euler tail obeys the
   explicit `O(B^{1 - 2σ})` absolute bound `((1 / (2 * (1 - 2^{-σ}))) / (2σ - 1)) * B^{1 - 2σ}`.
3. `flickerParallax_sign_flip_and_decay`: proves exact sign reversal of `14A-M1`'s `flickerParallax`,
   the concrete `R14-GUARD-C3b` sign flip across `log 2, log 3, log 4`, and the `1 / (1 + r₁)` cap.

**Honest Scope Note:** Open Stage-10 closure walls (`C1`, `C2`, `C3` uniform `k = 1` prime tail on
`1/2 < Re(s) < 1`) remain explicitly separated and unassumed.
-/

-- ============================================================================
-- SECTION 1: NODE-TARGETED SIMPLE-ZERO OFF-LINE WEIL NEGATIVE WITNESS (`C1`)
-- ============================================================================

/-- **Node-Targeted Simple-Zero Off-Line Weil Witness (`15-M4` Theorem 1):**
    Any real-on-`ℝ` test transform `F` with a simple real zero `γ₁` (`F γ₁ = 0`, `F' γ₁ = r ≠ 0`)
    produces an open `#085`-crescent off-line perturbation band `0 < δ < δ₀ ≤ 1/2` excluding all
    trivial zeros, with strictly negative paired off-line real part
    `Re(F(γ₁ + iδ) * conj(F(γ₁ - iδ))) < 0` and negative `weilSignedDiscrepancy`. -/
theorem node_targeted_simple_zero_offline_neg_witness
    {F : ℂ → ℂ} {γ₁ r : ℝ}
    (hreal : ∀ x : ℝ, (F (x : ℂ)).im = 0)
    (hzero : F (γ₁ : ℂ) = 0)
    (hderiv : HasDerivAt F (r : ℂ) (γ₁ : ℂ))
    (hr : r ≠ 0) :
    (∀ x : ℝ, starRingEnd ℂ (F (x : ℂ)) = F (x : ℂ)) ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
        let s_δ : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + Complex.I * (γ₁ : ℂ)
        let zPair : ℂ :=
          F ((γ₁ : ℂ) + Complex.I * (δ : ℂ)) *
            starRingEnd ℂ (F ((γ₁ : ℂ) - Complex.I * (δ : ℂ)))
        let Gpos : Matrix (Fin 1) (Fin 1) ℂ := 0
        let Gneg : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of (fun _ _ => -zPair)
        let c : Fin 1 → ℂ := fun _ => 1
        inOpenCrescent085 (u085 s_δ) ∧
        1 / 2 < s_δ.re ∧ s_δ.re < 1 ∧
        (∀ n : ℕ, s_δ ≠ -((n + 1 : ℕ) : ℂ)) ∧
        zPair.re < 0 ∧
        weilSignedDiscrepancy Gpos Gneg c < 0 ∧
        (∀ lamMin lamNeg : ℝ,
          lamMin * vecNormSq c ≤ weilGramQuadForm Gpos c →
          weilGramQuadForm Gneg c ≤ lamNeg * vecNormSq c →
          lamMin < lamNeg) := by
  have hconj_real : ∀ x : ℝ, starRingEnd ℂ (F (x : ℂ)) = F (x : ℂ) := fun x =>
    Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, hreal x, neg_zero])
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hlim := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp hderiv)
    (|r| / 4) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlim
  refine ⟨hconj_real, min δ₁ (1 / 2), lt_min hδ₁_pos (by norm_num), min_le_right _ _,
    fun {δ} hδ_pos hδ_lt => ?_⟩
  dsimp only
  set s_δ : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + Complex.I * (γ₁ : ℂ)
  have hδ_lt_half : δ < 1 / 2 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have hδ_lt_δ₁ : δ < δ₁ := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hs_re : s_δ.re = 1 / 2 + δ := by
    dsimp only [s_δ]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hs_lo : 1 / 2 < s_δ.re := by linarith
  have hs_hi : s_δ.re < 1 := by linarith
  have hs_ne : s_δ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs_lo; linarith
  have hcr : inOpenCrescent085 (u085 s_δ) := (inOpenCrescent085_u085_iff hs_ne).mpr ⟨hs_lo, hs_hi⟩
  have hmaster : 1 / 2 < s_δ.re ∧ s_δ.re < 1 := erh_crescent_master_exclusion hs_ne hcr
  have hno_triv : ∀ n : ℕ, s_δ ≠ -((n + 1 : ℕ) : ℂ) := fun n heq =>
    (u085_neg_nat_trivial_zero_exclusion n).2.2 (heq ▸ hcr)
  set t₁ : ℂ := Complex.I * (δ : ℂ)
  set t₂ : ℂ := -(Complex.I * (δ : ℂ))
  have ht₁_ne : t₁ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
  have ht₂_ne : t₂ ≠ 0 := neg_ne_zero.mpr ht₁_ne
  have ht₁_dist : dist t₁ 0 < δ₁ := by
    rw [dist_zero_right]
    dsimp only [t₁]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact hδ_lt_δ₁
  have ht₂_dist : dist t₂ 0 < δ₁ := by
    rw [dist_zero_right]
    dsimp only [t₂]
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact hδ_lt_δ₁
  have h1_dist := hδ₁ (by simpa using ht₁_ne) ht₁_dist
  have h2_dist := hδ₁ (by simpa using ht₂_ne) ht₂_dist
  set e₁ : ℂ := t₁⁻¹ * F ((γ₁ : ℂ) + t₁) - (r : ℂ)
  set e₂ : ℂ := t₂⁻¹ * F ((γ₁ : ℂ) + t₂) - (r : ℂ)
  have he₁ : ‖e₁‖ < |r| / 4 := by
    simpa only [e₁, smul_eq_mul, hzero, sub_zero, dist_eq_norm] using h1_dist
  have he₂ : ‖e₂‖ < |r| / 4 := by
    simpa only [e₂, smul_eq_mul, hzero, sub_zero, dist_eq_norm] using h2_dist
  have hF₁ : F ((γ₁ : ℂ) + t₁) = t₁ * ((r : ℂ) + e₁) := by
    dsimp only [e₁]; rw [add_sub_cancel, mul_inv_cancel_left₀ ht₁_ne]
  have hF₂ : F ((γ₁ : ℂ) - Complex.I * (δ : ℂ)) = t₂ * ((r : ℂ) + e₂) := by
    rw [show (γ₁ : ℂ) - Complex.I * (δ : ℂ) = (γ₁ : ℂ) + t₂ by dsimp only [t₂]; ring]
    dsimp only [e₂]; rw [add_sub_cancel, mul_inv_cancel_left₀ ht₂_ne]
  have hconj_t₂ : starRingEnd ℂ t₂ = t₁ := by
    dsimp only [t₁, t₂]; rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have ht₁_sq : t₁ * t₁ = -((δ ^ 2 : ℝ) : ℂ) := by
    dsimp only [t₁]
    calc (Complex.I * (δ : ℂ)) * (Complex.I * (δ : ℂ))
        = (Complex.I * Complex.I) * ((δ : ℂ) * (δ : ℂ)) := by ring
      _ = (-1 : ℂ) * ((δ ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I, Complex.ofReal_pow, sq]
      _ = -((δ ^ 2 : ℝ) : ℂ) := by ring
  set E : ℂ := (r : ℂ) * (e₁ + starRingEnd ℂ e₂) + e₁ * starRingEnd ℂ e₂
  set zPair : ℂ :=
    F ((γ₁ : ℂ) + Complex.I * (δ : ℂ)) *
      starRingEnd ℂ (F ((γ₁ : ℂ) - Complex.I * (δ : ℂ)))
  have hprod : zPair = -((δ ^ 2 : ℝ) : ℂ) * (((r ^ 2 : ℝ) : ℂ) + E) := by
    dsimp only [zPair]
    rw [show (γ₁ : ℂ) + Complex.I * (δ : ℂ) = (γ₁ : ℂ) + t₁ from rfl, hF₁, hF₂,
      map_mul, map_add, hconj_t₂, Complex.conj_ofReal]
    calc t₁ * ((r : ℂ) + e₁) * (t₁ * ((r : ℂ) + starRingEnd ℂ e₂))
        = (t₁ * t₁) * (((r : ℂ) + e₁) * ((r : ℂ) + starRingEnd ℂ e₂)) := by ring
      _ = -((δ ^ 2 : ℝ) : ℂ) * (((r ^ 2 : ℝ) : ℂ) + E) := by
          rw [ht₁_sq]; dsimp only [E]; push_cast; ring
  have hE_norm : ‖E‖ < (9 / 16 : ℝ) * r ^ 2 := by
    have h1 : ‖E‖ ≤ ‖(r : ℂ) * (e₁ + starRingEnd ℂ e₂)‖ + ‖e₁ * starRingEnd ℂ e₂‖ :=
      norm_add_le _ _
    have h2 : ‖(r : ℂ) * (e₁ + starRingEnd ℂ e₂)‖ ≤ |r| * (‖e₁‖ + ‖e₂‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])) (abs_nonneg r)
    have h3 : ‖e₁ * starRingEnd ℂ e₂‖ = ‖e₁‖ * ‖e₂‖ := by rw [norm_mul, Complex.norm_conj]
    have h4 : ‖e₁‖ * ‖e₂‖ < (|r| / 4) * (|r| / 4) :=
      calc ‖e₁‖ * ‖e₂‖ ≤ ‖e₁‖ * (|r| / 4) := mul_le_mul_of_nonneg_left he₂.le (norm_nonneg e₁)
        _ < (|r| / 4) * (|r| / 4) := mul_lt_mul_of_pos_right he₁ (by positivity)
    have h2_lt : |r| * (‖e₁‖ + ‖e₂‖) < |r| * (|r| / 4 + |r| / 4) :=
      mul_lt_mul_of_pos_left (add_lt_add he₁ he₂) hr_pos
    have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
    have halg : |r| * (|r| / 4 + |r| / 4) + (|r| / 4) * (|r| / 4) = (9 / 16 : ℝ) * r ^ 2 := by
      rw [← hsq]; ring
    linarith
  have hE_re : -((9 / 16 : ℝ) * r ^ 2) < E.re := by
    have hre_abs : |E.re| < (9 / 16 : ℝ) * r ^ 2 := (Complex.abs_re_le_norm E).trans_lt hE_norm
    exact (abs_lt.mp hre_abs).1
  have hpair_re : zPair.re = -(δ ^ 2 * (r ^ 2 + E.re)) := by
    rw [hprod]
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, zero_mul, sub_zero]
  have hpair_neg : zPair.re < 0 := by
    rw [hpair_re]
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hfac_pos : 0 < r ^ 2 + E.re := by linarith
    linarith [mul_pos hδ2_pos hfac_pos]
  let Gpos : Matrix (Fin 1) (Fin 1) ℂ := 0
  let Gneg : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of (fun _ _ => -zPair)
  let c : Fin 1 → ℂ := fun _ => 1
  have hdisc_eq : weilSignedDiscrepancy Gpos Gneg c = zPair.re := by
    unfold weilSignedDiscrepancy weilGramQuadForm
    simp [Gpos, Gneg, c, dotProduct, Matrix.mulVec]
  have hdisc_neg : weilSignedDiscrepancy Gpos Gneg c < 0 := hdisc_eq.symm ▸ hpair_neg
  refine ⟨hcr, hmaster.1, hmaster.2, hno_triv, hpair_neg, hdisc_neg, fun lamMin lamNeg hlo hhi =>
    (signedWeilGram_positivity_and_rayleigh_split Gpos Gneg c lamMin lamNeg hlo hhi).2 hdisc_neg⟩

-- ============================================================================
-- SECTION 2: NEWTONIAN `k ≥ 2` EULER-TAIL ABSOLUTE BOUND VIA MVT TELESCOPING (`C3`)
-- ============================================================================

/-- Single higher-power (`k = m + 2 ≥ 2`) prime-power log-Euler tail term `χ(p^{m+2}) / ((m+2) p^{(m+2)s})`. -/
noncomputable def eulerTailHigherPowerTerm (χ : ℕ → ℂ) (s : ℂ) (p m : ℕ) : ℂ :=
  χ (p ^ (m + 2)) / (((m + 2 : ℕ) : ℂ) * (p : ℂ) ^ (((m + 2 : ℕ) : ℂ) * s))

/-- Complete `k ≥ 2` prime-power sum at prime `p`: `∑'_{m ≥ 0} χ(p^{m+2}) / ((m+2) p^{(m+2)s})`. -/
noncomputable def eulerTailHigherPowerPrimeSum (χ : ℕ → ℂ) (s : ℂ) (p : ℕ) : ℂ :=
  ∑' m : ℕ, eulerTailHigherPowerTerm χ s p m

/-- Shifted prime-indicator term at `n = B + 1 + j` for the full infinite `p > B` `k ≥ 2` tail. -/
noncomputable def eulerTailHigherPowerAt (χ : ℕ → ℂ) (s : ℂ) (B j : ℕ) : ℂ :=
  if (B + 1 + j).Prime then eulerTailHigherPowerPrimeSum χ s (B + 1 + j) else 0

private lemma mvt_rpow_step_le {σ : ℝ} (hσ : 1 / 2 < σ) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-2 * σ) ≤
      (m : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) - ((m + 1 : ℕ) : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
  have hden : 0 < 2 * σ - 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hab : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  let g : ℝ → ℝ := fun x => x ^ (1 - 2 * σ) / (2 * σ - 1)
  have hcont : ContinuousOn g (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := fun x hx =>
    ((Real.continuousAt_rpow_const x (1 - 2 * σ)
      (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).div continuousAt_const hden.ne').continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ), HasDerivAt g (-(x ^ (-2 * σ))) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_trans hm_pos hx.1).ne'
    have h1 : HasDerivAt (fun t : ℝ => t ^ (1 - 2 * σ))
        ((1 - 2 * σ) * x ^ ((1 - 2 * σ) - 1)) x := by
      simpa [one_mul] using Real.hasDerivAt_rpow_const (p := 1 - 2 * σ) (Or.inl hx0)
    refine (h1.div_const (2 * σ - 1)).congr_deriv ?_
    rw [show (1 - 2 * σ) - 1 = -2 * σ by ring,
      show (1 - 2 * σ) * x ^ (-2 * σ) = -(2 * σ - 1) * x ^ (-2 * σ) by ring,
      neg_mul, neg_div, mul_div_cancel_left₀ _ hden.ne']
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x => -(x ^ (-2 * σ))) hab hcont hderiv
  have hba : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  rw [hba, div_one] at hslope
  have hc_pos : 0 < c := lt_trans hm_pos hc.1
  have hmono : ((m + 1 : ℕ) : ℝ) ^ (-2 * σ) ≤ c ^ (-2 * σ) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  dsimp only [g] at hslope
  linarith

private lemma sum_Icc_rpow_neg_two_le {σ : ℝ} (hσ : 1 / 2 < σ) {B : ℕ} (hB : 1 ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.Icc (B + 1) N, (n : ℝ) ^ (-2 * σ) ≤ (B : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
  have htel : ∀ K : ℕ, ∑ n ∈ Finset.Icc (B + 1) (B + K), (n : ℝ) ^ (-2 * σ) ≤
      (B : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) - ((B + K : ℕ) : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
    intro K
    induction K with
    | zero =>
      have hemp : Finset.Icc (B + 1) (B + 0) = ∅ := by
        ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; intro h; linarith
      rw [hemp, Finset.sum_empty, Nat.add_zero, sub_self]
    | succ K ih =>
      have h_ins : Finset.Icc (B + 1) (B + (K + 1)) =
          insert (B + K + 1) (Finset.Icc (B + 1) (B + K)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨hlo, hhi⟩
          rcases Nat.lt_or_eq_of_le hhi with hlt | rfl
          · exact Or.inr ⟨hlo, Nat.le_of_lt_succ (by simpa [Nat.add_assoc] using hlt)⟩
          · exact Or.inl (by ring)
        · rintro (rfl | ⟨hlo, hhi⟩)
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨hlo, by linarith⟩
      have hnot : B + K + 1 ∉ Finset.Icc (B + 1) (B + K) := by
        simp only [Finset.mem_Icc, not_and, not_le]; intro _; linarith
      rw [h_ins, Finset.sum_insert hnot, show B + (K + 1) = B + K + 1 by ring]
      linarith [mvt_rpow_step_le hσ (m := B + K) (by linarith)]
  rcases le_or_gt N B with hle | hgt
  · have hemp : Finset.Icc (B + 1) N = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; intro h; linarith
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg B) _) (by linarith)
  · have hbound := htel (N - B)
    rw [Nat.add_sub_of_le hgt.le] at hbound
    have hnn : 0 ≤ (N : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) :=
      div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by linarith)
    linarith

private lemma sum_range_shift_eq_Icc (f : ℕ → ℝ) (B K : ℕ) :
    ∑ j ∈ Finset.range K, f (B + 1 + j) = ∑ n ∈ Finset.Icc (B + 1) (B + K), f n := by
  induction K with
  | zero =>
    have hemp : Finset.Icc (B + 1) (B + 0) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; intro h; linarith
    rw [Finset.sum_range_zero, hemp, Finset.sum_empty]
  | succ K ih =>
    have h_ins : Finset.Icc (B + 1) (B + (K + 1)) =
        insert (B + 1 + K) (Finset.Icc (B + 1) (B + K)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨hlo, hhi⟩
        rcases Nat.lt_or_eq_of_le hhi with hlt | rfl
        · exact Or.inr ⟨hlo, Nat.le_of_lt_succ (by simpa [Nat.add_assoc] using hlt)⟩
        · exact Or.inl (by ring)
      · rintro (rfl | ⟨hlo, hhi⟩)
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨hlo, by linarith⟩
    have hnot : B + 1 + K ∉ Finset.Icc (B + 1) (B + K) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; linarith
    rw [Finset.sum_range_succ, ih, h_ins, Finset.sum_insert hnot, add_comm]

private lemma norm_eulerTailHigherPowerPrimeSum_le {σ : ℝ} (hσ : 0 < σ)
    {s : ℂ} (hs_re : s.re = σ) {χ : ℕ → ℂ} (hχ : ∀ n : ℕ, ‖χ n‖ ≤ 1) {p : ℕ} (hp2 : 2 ≤ p) :
    Summable (eulerTailHigherPowerTerm χ s p) ∧
    ‖eulerTailHigherPowerPrimeSum χ s p‖ ≤
      (1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) * (p : ℝ) ^ (-2 * σ) := by
  have hp_pos : 0 < p := by linarith
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hp1_lt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 1 < p)
  have hq_pos : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hpR_pos _
  have hq_lt1 : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1_lt (by linarith)
  have h2_lt1 : (2 : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hterm_le : ∀ m : ℕ, ‖eulerTailHigherPowerTerm χ s p m‖ ≤
      ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * σ)) * ((p : ℝ) ^ (-σ)) ^ m := fun m => by
    unfold eulerTailHigherPowerTerm
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hp_pos]
    have hre : (((m + 2 : ℕ) : ℂ) * s).re = ((m + 2 : ℕ) : ℝ) * σ := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hs_re]
    rw [hre]
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpow_pos : 0 < (p : ℝ) ^ (((m + 2 : ℕ) : ℝ) * σ) := Real.rpow_pos_of_pos hpR_pos _
    have hden_le : 2 * (p : ℝ) ^ (((m + 2 : ℕ) : ℝ) * σ) ≤
        ((m + 2 : ℕ) : ℝ) * (p : ℝ) ^ (((m + 2 : ℕ) : ℝ) * σ) :=
      mul_le_mul_of_nonneg_right hm2 hpow_pos.le
    have hdiv_le : ‖χ (p ^ (m + 2))‖ / (((m + 2 : ℕ) : ℝ) * (p : ℝ) ^ (((m + 2 : ℕ) : ℝ) * σ)) ≤
        1 / (2 * (p : ℝ) ^ (((m + 2 : ℕ) : ℝ) * σ)) :=
      div_le_div₀ zero_le_one (hχ _) (mul_pos two_pos hpow_pos) hden_le
    refine hdiv_le.trans_eq ?_
    have hrpow : ((p : ℝ) ^ (((m + 2 : ℕ) : ℝ) * σ))⁻¹ =
        (p : ℝ) ^ (-2 * σ) * ((p : ℝ) ^ (-σ)) ^ m := by
      rw [← Real.rpow_neg hpR_pos.le,
        show -(((m + 2 : ℕ) : ℝ) * σ) = (-2 * σ) + (-σ) * (m : ℝ) by push_cast; ring,
        Real.rpow_add hpR_pos]
      congr 1
      rw [Real.rpow_mul hpR_pos.le, Real.rpow_natCast]
    simp only [one_div, mul_inv]
    rw [hrpow]; ring
  have hgeo := (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left
    ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * σ))
  have hsum_norm : Summable (fun m => ‖eulerTailHigherPowerTerm χ s p m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeo
  have hsum : Summable (eulerTailHigherPowerTerm χ s p) := hsum_norm.of_norm
  have htsum_le : ‖eulerTailHigherPowerPrimeSum χ s p‖ ≤
      ((1 / 2 : ℝ) * (p : ℝ) ^ (-2 * σ)) * (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ((Summable.tsum_le_tsum hterm_le hsum_norm hgeo).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
  have hp_le_2 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hp2) (by linarith)
  have hinv_le : (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  refine ⟨hsum, htsum_le.trans ((mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq ?_)⟩
  simp only [one_div, mul_inv]; ring

/-- **Newtonian `k ≥ 2` Prime-Power Euler Tail Absolute Bound (`15-M4` Theorem 2):**
    For `1/2 < σ`, `2 ≤ B`, `s.re = σ`, and bounded `χ` (`∀ n, ‖χ n‖ ≤ 1`):
    1. Every `k ≥ 2` maps `u085 (k * s)` strictly into `newtonianDisk085 k` and `‖u - 1/2‖ < 1/2`
       (linking directly to `u085_newtonian_exponent_pencil` inside `1/2 < σ < 1`);
    2. MVT telescoping bounds `∑_{n = B+1}^N n^{-2σ} ≤ B^{1 - 2σ} / (2σ - 1)` for all `N`;
    3. Both every finite prime cutoff `B < p ≤ N` and the full infinite `p > B` `k ≥ 2` Euler tail
       are bounded by `((1 / (2 * (1 - 2^{-σ}))) / (2σ - 1)) * B^{1 - 2σ}`. -/
theorem newtonian_k_ge_2_euler_tail_abs_bound
    {σ : ℝ} (hσ : 1 / 2 < σ) {B : ℕ} (hB : 2 ≤ B)
    {s : ℂ} (hs_re : s.re = σ) {χ : ℕ → ℂ} (hχ : ∀ n : ℕ, ‖χ n‖ ≤ 1) :
    (∀ {k : ℕ}, 2 ≤ k →
      newtonianDisk085 k (u085 ((k : ℂ) * s)) ∧
      ‖u085 ((k : ℂ) * s) - (1 / 2 : ℂ)‖ < 1 / 2) ∧
    (∀ N : ℕ, ∑ n ∈ Finset.Icc (B + 1) N, (n : ℝ) ^ (-2 * σ) ≤
      (B : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) ∧
    (∀ N : ℕ, ‖∑ p ∈ (Finset.Icc (B + 1) N).filter Nat.Prime,
        eulerTailHigherPowerPrimeSum χ s p‖ ≤
      ((1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) / (2 * σ - 1)) * (B : ℝ) ^ (1 - 2 * σ)) ∧
    (Summable (eulerTailHigherPowerAt χ s B) ∧
     ‖∑' j : ℕ, eulerTailHigherPowerAt χ s B j‖ ≤
      ((1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) / (2 * σ - 1)) * (B : ℝ) ^ (1 - 2 * σ)) := by
  have hσ_pos : 0 < σ := by linarith
  have hB1 : 1 ≤ B := by linarith
  have h2_lt1 : (2 : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hC_nn : 0 ≤ 1 / (2 * (1 - (2 : ℝ) ^ (-σ))) := by
    have : 0 < 1 - (2 : ℝ) ^ (-σ) := by linarith
    positivity
  have hdisk_all : ∀ {k : ℕ}, 2 ≤ k →
      newtonianDisk085 k (u085 ((k : ℂ) * s)) ∧ ‖u085 ((k : ℂ) * s) - (1 / 2 : ℂ)‖ < 1 / 2 := by
    intro k hk
    rcases lt_or_ge σ 1 with hσ1 | hσ1
    · have hp := (u085_newtonian_exponent_pencil.2 (hs_re ▸ hσ) (hs_re ▸ hσ1)).2 hk
      exact ⟨hp.1, hp.2.1⟩
    · have hs_ne : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs_re; linarith
      have hk_pos : 0 < k := by linarith
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hw : (k : ℂ) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne') hs_ne
      have hw_re : ((k : ℂ) * s).re = (k : ℝ) * σ := by
        rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hs_re]
      have hd : newtonianDisk085 k (u085 ((k : ℂ) * s)) := by
        have h := (u085_re_gt_iff_disk (by linarith : 0 < (k : ℝ) / 2) hw).mp (by rw [hw_re]; nlinarith)
        rw [show 2 * ((k : ℝ) / 2) = (k : ℝ) by ring,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] at h
        exact h
      have hd1 : ‖u085 ((k : ℂ) * s) - (1 / 2 : ℂ)‖ < 1 / 2 := by
        have h := (u085_re_gt_iff_disk one_pos hw).mp (by rw [hw_re]; nlinarith)
        rw [show (1 : ℝ) / (2 * 1) = 1 / 2 by ring,
          show (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; ring] at h
        exact h
      exact ⟨hd, hd1⟩
  have hfin : ∀ N : ℕ, ‖∑ p ∈ (Finset.Icc (B + 1) N).filter Nat.Prime,
        eulerTailHigherPowerPrimeSum χ s p‖ ≤
      ((1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) / (2 * σ - 1)) * (B : ℝ) ^ (1 - 2 * σ) := fun N => by
    calc ‖∑ p ∈ (Finset.Icc (B + 1) N).filter Nat.Prime, eulerTailHigherPowerPrimeSum χ s p‖
        ≤ ∑ p ∈ (Finset.Icc (B + 1) N).filter Nat.Prime,
            ‖eulerTailHigherPowerPrimeSum χ s p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (Finset.Icc (B + 1) N).filter Nat.Prime,
            (1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) * (p : ℝ) ^ (-2 * σ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
          exact (norm_eulerTailHigherPowerPrimeSum_le hσ_pos hs_re hχ hp2).2
      _ ≤ ∑ n ∈ Finset.Icc (B + 1) N,
            (1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) * (n : ℝ) ^ (-2 * σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg hC_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) * ∑ n ∈ Finset.Icc (B + 1) N, (n : ℝ) ^ (-2 * σ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) * ((B : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_two_le hσ hB1 N) hC_nn
      _ = ((1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) / (2 * σ - 1)) * (B : ℝ) ^ (1 - 2 * σ) := by ring
  have hpart_range : ∀ K : ℕ, ∑ j ∈ Finset.range K, ‖eulerTailHigherPowerAt χ s B j‖ ≤
      ((1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) / (2 * σ - 1)) * (B : ℝ) ^ (1 - 2 * σ) := fun K => by
    calc ∑ j ∈ Finset.range K, ‖eulerTailHigherPowerAt χ s B j‖
        ≤ ∑ j ∈ Finset.range K,
            (1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) * ((B + 1 + j : ℕ) : ℝ) ^ (-2 * σ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          unfold eulerTailHigherPowerAt
          split_ifs with hp
          · exact (norm_eulerTailHigherPowerPrimeSum_le hσ_pos hs_re hχ hp.two_le).2
          · rw [norm_zero]; exact mul_nonneg hC_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) *
            ∑ j ∈ Finset.range K, ((B + 1 + j : ℕ) : ℝ) ^ (-2 * σ) := (Finset.mul_sum _ _ _).symm
      _ = (1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) *
            ∑ n ∈ Finset.Icc (B + 1) (B + K), (n : ℝ) ^ (-2 * σ) := by
          rw [sum_range_shift_eq_Icc (fun n => (n : ℝ) ^ (-2 * σ)) B K]
      _ ≤ (1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) * ((B : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_two_le hσ hB1 (B + K)) hC_nn
      _ = ((1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) / (2 * σ - 1)) * (B : ℝ) ^ (1 - 2 * σ) := by ring
  have hsum_norm : Summable (fun j : ℕ => ‖eulerTailHigherPowerAt χ s B j‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hpart_range
  have hinf_bound : ‖∑' j : ℕ, eulerTailHigherPowerAt χ s B j‖ ≤
      ((1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) / (2 * σ - 1)) * (B : ℝ) ^ (1 - 2 * σ) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans
      (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart_range)
  exact ⟨hdisk_all, sum_Icc_rpow_neg_two_le hσ hB1, hfin, hsum_norm.of_norm, hinf_bound⟩

-- ============================================================================
-- SECTION 3: `#085` FLICKER PARALLAX SIGN-FLIP (`R14-GUARD-C3b`) & DECAY CAP
-- ============================================================================

/-- **`#085` Flicker Parallax Sign-Flip (`R14-GUARD-C3b`) & Decay Cap (`15-M4` Theorem 3):**
    Reuses `14A-M1`'s `flickerParallax` verbatim: proves exact negative/positive sign regions on
    `[0, ∞)`, the concrete `R14-GUARD-C3b` sign flip across `(log 2, 0)`, `(log 3, 1)`, `(log 4, 2)`
    using `Real.exp_one_lt_d9` and `Real.add_one_le_exp`, and the decay ceiling `< 1 / (1 + r₁)`. -/
theorem flickerParallax_sign_flip_and_decay :
    (∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₂ < r₁ → flickerParallax r₁ r₂ < 0) ∧
    (∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₁ < r₂ → 0 < flickerParallax r₁ r₂) ∧
    (flickerParallax (Real.log 2) 0 < 0 ∧
     flickerParallax (Real.log 3) 1 < 0 ∧
     0 < flickerParallax (Real.log 4) 2) ∧
    (∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ →
      0 ≤ flickerParallax r₁ r₂ ∧ flickerParallax r₁ r₂ < 1 / (1 + r₁)) := by
  have hneg : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₂ < r₁ → flickerParallax r₁ r₂ < 0 := by
    intro r₁ r₂ hr₁ hr₂ hlt
    have hmono := flickerCompress_strictMono (Set.mem_Ici.mpr hr₂) (Set.mem_Ici.mpr hr₁) hlt
    unfold flickerParallax; linarith
  have hpos : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₁ < r₂ → 0 < flickerParallax r₁ r₂ :=
    fun hr₁ hr₂ hlt => ((flickerParallax_eq_sub_inv hr₁ hr₂).2 hlt).1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_gt1 : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr
      (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hlog4_lt2 : Real.log 4 < 2 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hpow : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 2 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    have hexp2 : (Real.exp (1 / 2 : ℝ)) ^ 4 = Real.exp 2 := by
      have hs : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      calc (Real.exp (1 / 2 : ℝ)) ^ 4
          = (Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)) *
              (Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)) := by ring
        _ = Real.exp 1 * Real.exp 1 := by rw [hs]
        _ = Real.exp 2 := h2
    have h4_lt : (4 : ℝ) < Real.exp 2 := by linarith [show (4 : ℝ) < (3 / 2 : ℝ) ^ 4 by norm_num]
    exact (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4)).mpr h4_lt
  refine ⟨hneg, hpos,
    ⟨hneg hlog2_pos.le le_rfl hlog2_pos,
     hneg (by linarith) zero_le_one hlog3_gt1,
     hpos (Real.log_nonneg (by norm_num)) (by norm_num) hlog4_lt2⟩,
    fun {r₁ r₂} hr₁ hle => ?_⟩
  have hr₂ : 0 ≤ r₂ := le_trans hr₁ hle
  have heq := (flickerParallax_eq_sub_inv hr₁ hr₂).1
  have hinv_pos : 0 < 1 / (1 + r₂) := div_pos one_pos (by linarith)
  have hnn : 0 ≤ flickerParallax r₁ r₂ := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · unfold flickerParallax; linarith
    · exact (hpos hr₁ hr₂ hlt).le
  exact ⟨hnn, by rw [heq]; linarith⟩

/-- **Stage-10 Channel-3 Alignment Cross-Check (`15-M4` → `14A-M2`):**
    Pairs `14A-M2`'s Channel-3 alignment directly with `15-M4`'s Newtonian `k ≥ 2` tail & parallax. -/
theorem stage10_nodeTargeted_and_newtonian_alignment_summary :
    (∀ {σ : ℝ}, 1 / 2 < σ → ∀ {B : ℕ}, 2 ≤ B → ∀ {s : ℂ}, s.re = σ →
      ∀ {χ : ℕ → ℂ}, (∀ n : ℕ, ‖χ n‖ ≤ 1) →
      ‖∑' j : ℕ, eulerTailHigherPowerAt χ s B j‖ ≤
        ((1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) / (2 * σ - 1)) * (B : ℝ) ^ (1 - 2 * σ)) ∧
    (flickerParallax (Real.log 2) 0 < 0 ∧
     flickerParallax (Real.log 3) 1 < 0 ∧
     0 < flickerParallax (Real.log 4) 2) ∧
    (∀ {M : ℕ} (Gpos Gneg : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (lamMin lamNeg : ℝ),
      lamMin * vecNormSq c ≤ weilGramQuadForm Gpos c →
      weilGramQuadForm Gneg c ≤ lamNeg * vecNormSq c →
      (lamMin - lamNeg) * vecNormSq c ≤ weilSignedDiscrepancy Gpos Gneg c ∧
      (weilSignedDiscrepancy Gpos Gneg c < 0 → lamMin < lamNeg)) :=
  ⟨fun {_} hσ {_} hB {_} hs_re {_} hχ =>
     (newtonian_k_ge_2_euler_tail_abs_bound hσ hB hs_re hχ).2.2.2.2,
   flickerParallax_sign_flip_and_decay.2.2.1,
   erh_channel3_rmhb_weil_jensen_crescent_alignment.2.1⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.NodeTargetedWeilWitnessAndNewtonianTailBridge
