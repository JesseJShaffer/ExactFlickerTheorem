module

public import RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SmoothedLegendreL2VarianceAndPairCorrelation

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityShellEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity

@[expose] public section

/-!
# `GRH33` (Lane S2): Smoothed Legendre $L^2$ Variance, Pair Correlation & Almost-All Prime Shells

`LAW-5`-clean (`< 850` lines, `module` + `public section`, zero forbidden tokens or overrides):
1. **Exact $L^2$ Second-Moment Decomposition & Cauchy–Schwarz (`RH-GUARD-19a-L2-BYPASS`):**
   Conjugate symmetry of `fejerMellinTransform`, finite diagonal + off-diagonal decomposition of
   `‖fejerZeroShellSum Z a b‖ ^ 2`, paired conjugate-symmetric form `4 (Re z)^2 = 2 ‖z‖^2 + 2 Re(z^2)`,
   Cauchy–Schwarz separation between $L^1$ triangle sums and $L^2$ diagonal sums, and `shellMeanSq`.
2. **Unconditional Closed-Form `O(S * log S)` Diagonal Variance Envelope (`T_cut = 2 / δ`):**
   Squares `fejerMellinTransform_exact_and_quadratic_decay`, binds the dyadic tail both to `GRH28`'s
   `backlund_dyadic_inv_sq_summable_and_bound` and via exact `2^{-3j}`/`2^{-4j}` geometric series
   (`8/7, 8/49, 16/15, 16/225`), proving `fejerDiagL2Envelope S ≤ (31 / 10) * S * log S` and
   `2 * fejerDiagL2Envelope S < (S + 1/2)^2` for ALL `S ≥ 36`.
3. **Montgomery Pair Correlation (`1 - sinc^2`), Unphased GUE & Goldston–Montgomery vs Selberg:**
   Formalizes `sincPi`, `montgomeryPairKernel`, `montgomeryFormFactor α = min |α| 1`, exact
   non-aliasing symmetric-difference GUE linear-statistic variance identity and repulsion reduction,
   and `α = log M / log(γ / 2π)` main-band vs high-tail split against Selberg `1 + log S / (2π)`.
4. **Markov / Chebyshev Counting-to-Prime-Shell Theorem & `RH-GUARD-24`:**
   Bounds bad shells by `B / margin_min ^ 2`, proves `Nat.primeCounting` & prime existence on good
   shells, proves `Filter.Tendsto` prime-shell density `→ 1` (`100%`), and formalizes `RH-GUARD-24`
   (`(X + 1/2)^2 < (2/3) X^2 log X` for `X ≥ 6`, `< (1/3) X^2 log X` for `X ≥ 24`).
-/

-- ============================================================================
-- SECTION 1: EXACT L^2 SECOND-MOMENT DECOMPOSITION & CAUCHY-SCHWARZ VS L^1
-- ============================================================================

/-- Paired critical-line diagonal energy `2 * ∑_{ρ ∈ Z_pos} ‖fejerMellinTransform a b ρ‖^2`. -/
noncomputable def fejerPairedDiagEnergy (Z_pos : Finset ℂ) (a b : ℝ) : ℝ :=
  2 * ∑ ρ ∈ Z_pos, ‖fejerMellinTransform a b ρ‖ ^ 2

/-- Off-diagonal cross-correlation sum `∑_{ρ₁ ≠ ρ₂ ∈ Z} Re(w(ρ₁) * conj(w(ρ₂)))`. -/
noncomputable def fejerOffDiagComplexTerm (Z : Finset ℂ) (a b : ℝ) : ℝ :=
  ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z.erase ρ₁,
    (fejerMellinTransform a b ρ₁ * starRingEnd ℂ (fejerMellinTransform a b ρ₂)).re

/-- Off-diagonal term for conjugate-paired real sums `‖Z_pos ∪ conj(Z_pos)‖^2 = diag + offDiag`. -/
noncomputable def fejerPairedOffDiagTerm (Z_pos : Finset ℂ) (a b : ℝ) : ℝ :=
  2 * (∑ ρ ∈ Z_pos, ((fejerMellinTransform a b ρ) ^ 2).re) +
    4 * ∑ ρ₁ ∈ Z_pos, ∑ ρ₂ ∈ Z_pos.erase ρ₁,
      (fejerMellinTransform a b ρ₁).re * (fejerMellinTransform a b ρ₂).re

/-- Shell-averaged second moment `(∑_{S ∈ S_set} (err S)^2) / |S_set|` over a finite window. -/
noncomputable def shellMeanSq (S_set : Finset ℕ) (err : ℕ → ℝ) : ℝ :=
  (∑ S ∈ S_set, (err S) ^ 2) / (S_set.card : ℝ)

private theorem continuousOn_ofReal_cpow_l2 {u v : ℝ} (z : ℂ) (hu : 0 < u) (huv : u ≤ v) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ z) (Set.uIcc u v) := by
  by_cases hz : z = 0
  · subst hz; simp only [Complex.cpow_zero]; exact continuousOn_const
  · intro x hx; rw [Set.uIcc_of_le huv] at hx
    exact (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le hu hx.1).ne' hz).continuousAt.continuousWithinAt

private theorem ofReal_cpow_conj_l2 {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ (starRingEnd ℂ z) = starRingEnd ℂ ((x : ℂ) ^ z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

/-- **`GRH33.1a` (Conjugate Symmetry & Exact Paired Phase Identity for `fejerMellinTransform`):** -/
theorem fejerMellinTransform_conj_symmetry {a b : ℝ} (ha : 0 < a) (hab : a < b) (ρ : ℂ) :
    fejerMellinTransform a b (starRingEnd ℂ ρ) = starRingEnd ℂ (fejerMellinTransform a b ρ) ∧
    ‖fejerMellinTransform a b (starRingEnd ℂ ρ)‖ = ‖fejerMellinTransform a b ρ‖ ∧
    fejerMellinTransform a b ρ + fejerMellinTransform a b (starRingEnd ℂ ρ) =
      ((2 * (fejerMellinTransform a b ρ).re : ℝ) : ℂ) ∧
    (fejerMellinTransform a b ρ + fejerMellinTransform a b (starRingEnd ℂ ρ)).re ^ 2 =
      2 * ‖fejerMellinTransform a b ρ‖ ^ 2 + 2 * ((fejerMellinTransform a b ρ) ^ 2).re ∧
    (fejerMellinTransform a b ρ + fejerMellinTransform a b (starRingEnd ℂ ρ)).re ^ 2 ≤
      4 * ‖fejerMellinTransform a b ρ‖ ^ 2 := by
  have hcont : Continuous (fejerTent a b) := by
    unfold fejerTent; exact continuous_const.max (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const _))
  have hint : IntervalIntegrable (fun x : ℝ => ((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1)) volume a b :=
    ((Complex.continuous_ofReal.comp hcont).continuousOn.mul (continuousOn_ofReal_cpow_l2 (ρ - 1) ha hab.le)).intervalIntegrable
  have hconj : fejerMellinTransform a b (starRingEnd ℂ ρ) = starRingEnd ℂ (fejerMellinTransform a b ρ) := by
    unfold fejerMellinTransform
    have hcomm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint
    have hcon : ∫ x in a..b, ((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (starRingEnd ℂ ρ - 1) =
        ∫ x in a..b, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_; rw [Set.uIcc_of_le hab.le] at hx
      change ((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (starRingEnd ℂ ρ - 1) =
        starRingEnd ℂ (((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1))
      rw [map_mul, Complex.conj_ofReal, ← ofReal_cpow_conj_l2 (lt_of_lt_of_le ha hx.1) (ρ - 1), map_sub, map_one]
    exact hcon.trans hcomm
  set w := fejerMellinTransform a b ρ
  have hnorm : ‖fejerMellinTransform a b (starRingEnd ℂ ρ)‖ = ‖w‖ := by rw [hconj, Complex.norm_conj]
  have hsum : w + fejerMellinTransform a b (starRingEnd ℂ ρ) = ((2 * w.re : ℝ) : ℂ) := by rw [hconj, Complex.add_conj]
  have hsq_re : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by rw [sq, Complex.mul_re, ← sq, ← sq]
  have hphase : (w + fejerMellinTransform a b (starRingEnd ℂ ρ)).re ^ 2 = 2 * ‖w‖ ^ 2 + 2 * (w ^ 2).re := by
    rw [hsum, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsq_re]; ring
  have hle4 : (w + fejerMellinTransform a b (starRingEnd ℂ ρ)).re ^ 2 ≤ 4 * ‖w‖ ^ 2 := by
    rw [hsum, Complex.ofReal_re]
    linarith [show w.re ^ 2 ≤ ‖w‖ ^ 2 by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg w.re) (Complex.abs_re_le_norm w) 2]
  exact ⟨hconj, hnorm, hsum, hphase, hle4⟩

private theorem norm_sum_sq_eq_diag_add_offdiag_gen {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖∑ i ∈ s, g i‖ ^ 2 = (∑ i ∈ s, ‖g i‖ ^ 2) +
      ∑ i ∈ s, ∑ j ∈ s.erase i, (g i * starRingEnd ℂ (g j)).re := by
  have hmul : ‖∑ i ∈ s, g i‖ ^ 2 = ((∑ i ∈ s, g i) * starRingEnd ℂ (∑ j ∈ s, g j)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hmul, map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum, Complex.re_sum]
  have hsplit : ∀ i ∈ s, (∑ j ∈ s, (g i * starRingEnd ℂ (g j)).re) =
      ‖g i‖ ^ 2 + ∑ j ∈ s.erase i, (g i * starRingEnd ℂ (g j)).re := fun i hi => by
    rw [← Finset.add_sum_erase s (fun j => (g i * starRingEnd ℂ (g j)).re) hi,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

/-- **`GRH33.1b` (Exact $L^2$ Diagonal + Off-Diagonal Decomposition, Paired Form & Cauchy–Schwarz vs $L^1$):** -/
theorem fejerZeroShellSum_l2_diag_offdiag_and_cauchy_schwarz :
    (∀ (Z : Finset ℂ) (a b : ℝ),
      ‖fejerZeroShellSum Z a b‖ ^ 2 = (∑ ρ ∈ Z, ‖fejerMellinTransform a b ρ‖ ^ 2) + fejerOffDiagComplexTerm Z a b) ∧
    (∀ (Z : Finset ℂ) (a b : ℝ),
      (∑ ρ ∈ Z, ‖fejerMellinTransform a b ρ‖) ^ 2 ≤ (Z.card : ℝ) * ∑ ρ ∈ Z, ‖fejerMellinTransform a b ρ‖ ^ 2 ∧
      ‖fejerZeroShellSum Z a b‖ ^ 2 ≤ (Z.card : ℝ) * ∑ ρ ∈ Z, ‖fejerMellinTransform a b ρ‖ ^ 2) ∧
    (∀ (Z_pos : Finset ℂ) {a b : ℝ}, 0 < a → a < b → (∀ ρ ∈ Z_pos, 0 < ρ.im) →
      let Z_paired := Z_pos ∪ Z_pos.image (starRingEnd ℂ)
      Disjoint Z_pos (Z_pos.image (starRingEnd ℂ)) ∧
      fejerZeroShellSum Z_paired a b = ((2 * (fejerZeroShellSum Z_pos a b).re : ℝ) : ℂ) ∧
      fejerPairedDiagEnergy Z_pos a b = ∑ ρ ∈ Z_paired, ‖fejerMellinTransform a b ρ‖ ^ 2 ∧
      ‖fejerZeroShellSum Z_paired a b‖ ^ 2 = fejerPairedDiagEnergy Z_pos a b + fejerPairedOffDiagTerm Z_pos a b) ∧
    (∀ (S : ℕ) (Z : Finset ℂ), 1 ≤ S →
      let a : ℝ := ((S * S : ℕ) : ℝ); let b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
      let Z_low := Z.filter (fun ρ => ρ.re = 1 / 2 ∧ |ρ.im| ≤ (S : ℝ) / 4)
      (9 / 64 : ℝ) * (Z_low.card : ℝ) ≤ ∑ ρ ∈ Z_low, ‖fejerMellinTransform a b ρ‖ ^ 2 ∧
      (3 * S + 2 ≤ Z_low.card → ((S : ℝ) + 1 / 2) ^ 2 < (∑ ρ ∈ Z, ‖fejerMellinTransform a b ρ‖) ^ 2)) ∧
    (∀ (S_set : Finset ℕ) (Z : ℕ → Finset ℂ) (a b : ℕ → ℝ),
      shellMeanSq S_set (fun S => ‖fejerZeroShellSum (Z S) (a S) (b S)‖) =
        (∑ S ∈ S_set, ∑ ρ ∈ Z S, ‖fejerMellinTransform (a S) (b S) ρ‖ ^ 2) / (S_set.card : ℝ) +
        (∑ S ∈ S_set, fejerOffDiagComplexTerm (Z S) (a S) (b S)) / (S_set.card : ℝ)) := by
  refine ⟨fun Z a b => norm_sum_sq_eq_diag_add_offdiag_gen Z (fejerMellinTransform a b),
    fun Z a b => ?_, fun Z_pos a b ha hab him => ?_, fun S Z hS => ?_, fun S_set Z a b => ?_⟩
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z (fun _ => (1 : ℝ)) (fun ρ => ‖fejerMellinTransform a b ρ‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact ⟨hcs, (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Z (fejerMellinTransform a b)) 2).trans hcs⟩
  · dsimp only
    have hdisj : Disjoint Z_pos (Z_pos.image (starRingEnd ℂ)) :=
      Finset.disjoint_left.mpr fun _ hz1 hz2 => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz2
        have h1 := him (starRingEnd ℂ w) hz1; have h2 := him w hw; rw [Complex.conj_im] at h1; linarith
    have hinj : Set.InjOn (starRingEnd ℂ) (Z_pos : Set ℂ) := fun _ _ _ _ h => (starRingEnd ℂ).injective h
    have himg_sum : ∑ ρ ∈ Z_pos.image (starRingEnd ℂ), fejerMellinTransform a b ρ =
        ∑ ρ ∈ Z_pos, starRingEnd ℂ (fejerMellinTransform a b ρ) :=
      (Finset.sum_image hinj).trans (Finset.sum_congr rfl fun ρ _ => (fejerMellinTransform_conj_symmetry ha hab ρ).1)
    have hsum_eq : fejerZeroShellSum (Z_pos ∪ Z_pos.image (starRingEnd ℂ)) a b =
        ((2 * (fejerZeroShellSum Z_pos a b).re : ℝ) : ℂ) := by
      unfold fejerZeroShellSum; rw [Finset.sum_union hdisj, himg_sum, ← map_sum, Complex.add_conj]
    have hdiag_eq : fejerPairedDiagEnergy Z_pos a b =
        ∑ ρ ∈ Z_pos ∪ Z_pos.image (starRingEnd ℂ), ‖fejerMellinTransform a b ρ‖ ^ 2 := by
      have himg_sq : ∑ ρ ∈ Z_pos.image (starRingEnd ℂ), ‖fejerMellinTransform a b ρ‖ ^ 2 =
          ∑ ρ ∈ Z_pos, ‖fejerMellinTransform a b ρ‖ ^ 2 :=
        (Finset.sum_image hinj).trans (Finset.sum_congr rfl fun ρ _ => by rw [(fejerMellinTransform_conj_symmetry ha hab ρ).2.1])
      unfold fejerPairedDiagEnergy; rw [Finset.sum_union hdisj, himg_sq, two_mul]
    have hnorm_sq : ‖fejerZeroShellSum (Z_pos ∪ Z_pos.image (starRingEnd ℂ)) a b‖ ^ 2 =
        4 * (fejerZeroShellSum Z_pos a b).re ^ 2 := by
      rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hre_sum : (fejerZeroShellSum Z_pos a b).re = ∑ ρ ∈ Z_pos, (fejerMellinTransform a b ρ).re := by
      unfold fejerZeroShellSum; rw [Complex.re_sum]
    have h4sq : 4 * (∑ ρ ∈ Z_pos, (fejerMellinTransform a b ρ).re) ^ 2 =
        fejerPairedDiagEnergy Z_pos a b + fejerPairedOffDiagTerm Z_pos a b := by
      have hsq_exp : (∑ ρ ∈ Z_pos, (fejerMellinTransform a b ρ).re) ^ 2 =
          (∑ ρ ∈ Z_pos, (fejerMellinTransform a b ρ).re ^ 2) +
            ∑ ρ₁ ∈ Z_pos, ∑ ρ₂ ∈ Z_pos.erase ρ₁,
              (fejerMellinTransform a b ρ₁).re * (fejerMellinTransform a b ρ₂).re := by
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        have hsp : ∀ ρ₁ ∈ Z_pos,
            (∑ ρ₂ ∈ Z_pos, (fejerMellinTransform a b ρ₁).re * (fejerMellinTransform a b ρ₂).re) =
              (fejerMellinTransform a b ρ₁).re ^ 2 +
                ∑ ρ₂ ∈ Z_pos.erase ρ₁, (fejerMellinTransform a b ρ₁).re * (fejerMellinTransform a b ρ₂).re :=
          fun ρ₁ hρ₁ => by
            rw [← Finset.add_sum_erase Z_pos (fun ρ₂ => (fejerMellinTransform a b ρ₁).re * (fejerMellinTransform a b ρ₂).re) hρ₁, sq]
        rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
      have hdiag_split : ∀ ρ : ℂ, 4 * (fejerMellinTransform a b ρ).re ^ 2 =
          2 * ‖fejerMellinTransform a b ρ‖ ^ 2 + 2 * ((fejerMellinTransform a b ρ) ^ 2).re := fun ρ => by
        set w := fejerMellinTransform a b ρ
        have hsq_re : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by rw [sq, Complex.mul_re, ← sq, ← sq]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsq_re]; ring
      unfold fejerPairedDiagEnergy fejerPairedOffDiagTerm
      rw [hsq_exp, mul_add, Finset.mul_sum]; simp_rw [hdiag_split, Finset.sum_add_distrib, Finset.mul_sum]; ring
    exact ⟨hdisj, hsum_eq, hdiag_eq, by rw [hnorm_sq, hre_sum, h4sq]⟩
  · dsimp only; set a : ℝ := ((S * S : ℕ) : ℝ); set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
    set Z_low := Z.filter (fun ρ => ρ.re = 1 / 2 ∧ |ρ.im| ≤ (S : ℝ) / 4)
    have hlow := rh_guard19a_fejer_low_zero_barrier hS; dsimp only at hlow
    have hpt : ∀ ρ ∈ Z_low, (9 / 64 : ℝ) ≤ ‖fejerMellinTransform a b ρ‖ ^ 2 := fun ρ hρ =>
      (by norm_num : (9 / 64 : ℝ) = (3 / 8 : ℝ) ^ 2).trans_le
        (pow_le_pow_left₀ (by norm_num) (hlow.2.1 ρ (Finset.mem_filter.mp hρ).2.1 (Finset.mem_filter.mp hρ).2.2) 2)
    have hsum_lb : (9 / 64 : ℝ) * (Z_low.card : ℝ) ≤ ∑ ρ ∈ Z_low, ‖fejerMellinTransform a b ρ‖ ^ 2 :=
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring : (9 / 64 : ℝ) * (Z_low.card : ℝ) = ∑ _ρ ∈ Z_low, (9 / 64 : ℝ)).trans_le
        (Finset.sum_le_sum hpt)
    exact ⟨hsum_lb, fun hcard => pow_lt_pow_left₀ ((hlow.2.2 Z).2.1 hcard) (by positivity) (by norm_num)⟩
  · unfold shellMeanSq fejerZeroShellSum fejerOffDiagComplexTerm
    simp_rw [norm_sum_sq_eq_diag_add_offdiag_gen, Finset.sum_add_distrib, add_div]

-- ============================================================================
-- SECTION 2: UNCONDITIONAL CLOSED-FORM O(S log S) L^2 DIAGONAL ENVELOPE
-- ============================================================================

/-- Fejer shell relative width `δ(S) = (S + 1/2) / (S + 1)^2`. -/
noncomputable def fejerShellDelta (S : ℕ) : ℝ := ((S : ℝ) + 1 / 2) / (((S + 1 : ℕ) : ℝ) ^ 2)

/-- Exact Backlund $L^2$ dyadic cutoff `T_cut(S) = 2 / δ(S)`. -/
noncomputable def fejerCutoffT (S : ℕ) : ℝ := 2 / fejerShellDelta S

/-- `j`-th dyadic Backlund $L^2$ tail block term `(ΔN(T₀ 2^j) + rem) * 81 / (16 * 2^(4j))`. -/
noncomputable def backlundL2DyadicTerm (T₀ C_rem D_rem : ℝ) (j : ℕ) : ℝ :=
  (backlundDyadicInc (T₀ * (2 : ℝ) ^ j) + 2 * (C_rem * Real.log (2 * (T₀ * (2 : ℝ) ^ j)) + D_rem)) *
    (81 / (16 * (2 : ℝ) ^ (4 * j)))

/-- Exact closed-form Backlund $L^2$ tail sum `∑' j, backlundL2DyadicTerm T₀ C_rem D_rem j`. -/
noncomputable def backlundL2TailClosedBound (T₀ C_rem D_rem : ℝ) : ℝ :=
  (81 / 16 : ℝ) *
    ((8 / 7 : ℝ) * backlundDyadicInc T₀ + (8 / 49 : ℝ) * (T₀ / (2 * Real.pi)) * Real.log 2 +
     (16 / 15 : ℝ) * (2 * (C_rem * Real.log (2 * T₀) + D_rem)) + (16 / 225 : ℝ) * (2 * C_rem * Real.log 2))

/-- Unconditional closed-form critical-line $L^2$ diagonal envelope on `(S^2, (S+1)^2)`. -/
noncomputable def fejerDiagL2Envelope (S : ℕ) : ℝ :=
  (((S : ℝ) + 1 / 2) / (S : ℝ)) ^ 2 *
    ((backlundMainTerm (fejerCutoffT S) + (3 / 5 : ℝ) * Real.log (fejerCutoffT S) + 435 / 100) +
      backlundL2TailClosedBound (fejerCutoffT S) (3 / 5) (435 / 100))

private theorem fejerCutoffT_bounds_helper {S : ℕ} (hS : 1 ≤ S) :
    2 * ((S : ℝ) + 1) ≤ fejerCutoffT S ∧ fejerCutoffT S ≤ 3 * ((S : ℝ) + 1) := by
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  unfold fejerCutoffT fejerShellDelta
  have hden_pos : 0 < (S : ℝ) + 1 / 2 := by linarith
  rw [show ((S + 1 : ℕ) : ℝ) = (S : ℝ) + 1 by push_cast; ring, div_div_eq_mul_div]
  exact ⟨(le_div_iff₀ hden_pos).mpr (by nlinarith), (div_le_iff₀ hden_pos).mpr (by nlinarith)⟩

/-- **`GRH33.2a` (Fejer $L^2$ Pointwise Decay, Dyadic Block Bound & `T_cut = 2/δ` Geometry):** -/
theorem fejerMellin_l2_pointwise_and_dyadic_decay :
    (∀ {a b : ℝ}, 0 < a → a < b → ∀ {ρ : ℂ}, 0 < ρ.re → ρ.re ≤ 1 →
      let D := (b - a) / 2; let δ := D / b
      ‖fejerMellinTransform a b ρ‖ ^ 2 ≤ (D * a ^ (ρ.re - 1)) ^ 2 ∧
      ‖fejerMellinTransform a b ρ‖ ^ 2 ≤ 81 * (D * a ^ (ρ.re - 1)) ^ 2 / (1 + |ρ.im| * δ) ^ 4) ∧
    (∀ {S : ℕ}, 1 ≤ S → ∀ {ρ : ℂ}, ρ.re = 1 / 2 →
      let a : ℝ := ((S * S : ℕ) : ℝ); let b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
      ‖fejerMellinTransform a b ρ‖ ^ 2 ≤ (((S : ℝ) + 1 / 2) / (S : ℝ)) ^ 2 ∧
      (∀ j : ℕ, fejerCutoffT S * (2 : ℝ) ^ j ≤ |ρ.im| →
        ‖fejerMellinTransform a b ρ‖ ^ 2 ≤ (((S : ℝ) + 1 / 2) / (S : ℝ)) ^ 2 * (81 / (16 * (2 : ℝ) ^ (4 * j))))) ∧
    (∀ {S : ℕ}, 1 ≤ S → 2 * ((S : ℝ) + 1) ≤ fejerCutoffT S ∧ fejerCutoffT S ≤ 3 * ((S : ℝ) + 1)) ∧
    (∀ {S : ℕ}, 9 ≤ S → 2 * Real.pi * Real.exp 1 ≤ fejerCutoffT S) ∧
    (∀ {S : ℕ}, 36 ≤ S → fejerCutoffT S ≤ (21 / 10 : ℝ) * (S : ℝ) ∧ (((S : ℝ) + 1 / 2) / (S : ℝ)) ^ 2 ≤ (103 / 100 : ℝ)) := by
  refine ⟨fun {a b} ha hab {ρ} hρ0 hρ1 => ?_, fun {S} hS {ρ} hre => ?_,
    fun {S} hS => fejerCutoffT_bounds_helper hS, fun {S} hS => ?_, fun {S} hS => ?_⟩
  · dsimp only
    have hdec := fejerMellinTransform_exact_and_quadratic_decay ha hab hρ0 hρ1; dsimp only at hdec
    have hrew : (9 * ((b - a) / 2) * a ^ (ρ.re - 1) / (1 + |ρ.im| * (((b - a) / 2) / b)) ^ 2) ^ 2 =
        81 * (((b - a) / 2) * a ^ (ρ.re - 1)) ^ 2 / (1 + |ρ.im| * (((b - a) / 2) / b)) ^ 4 := by
      rw [div_pow, mul_pow, mul_pow, ← pow_mul]; norm_num; ring
    exact ⟨pow_le_pow_left₀ (norm_nonneg _) hdec.2.1 2, (pow_le_pow_left₀ (norm_nonneg _) hdec.2.2.2 2).trans_eq hrew⟩
  · dsimp only; set a : ℝ := ((S * S : ℕ) : ℝ); set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have ha_eq : a = (S : ℝ) ^ 2 := by dsimp only [a]; push_cast; ring
    have hb_eq : b = ((S : ℝ) + 1) ^ 2 := by dsimp only [b]; push_cast; ring
    have ha_pos : 0 < a := by rw [ha_eq]; positivity
    have hab : a < b := by rw [ha_eq, hb_eq]; nlinarith
    have hD_eq : (b - a) / 2 = (S : ℝ) + 1 / 2 := by rw [ha_eq, hb_eq]; ring
    have hδ_eq : ((b - a) / 2) / b = fejerShellDelta S := by unfold fejerShellDelta; rw [hD_eq, hb_eq]; push_cast; rfl
    have ha_half : a ^ (ρ.re - 1) = (S : ℝ)⁻¹ := by
      rw [hre, ha_eq, ← Real.rpow_natCast (S : ℝ) 2, ← Real.rpow_mul hS_pos.le]; norm_num; rw [Real.rpow_neg_one]
    have hbase_eq : ((b - a) / 2) * a ^ (ρ.re - 1) = ((S : ℝ) + 1 / 2) / (S : ℝ) := by rw [hD_eq, ha_half]; ring
    have hdec := fejerMellinTransform_exact_and_quadratic_decay ha_pos hab (by linarith) (by linarith); dsimp only at hdec
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hdec.2.1 2; rw [hbase_eq] at hsq1
    refine ⟨hsq1, fun j hj => ?_⟩
    have hsq2 := pow_le_pow_left₀ (norm_nonneg _) hdec.2.2.2 2; rw [mul_assoc (9 : ℝ), hbase_eq, hδ_eq] at hsq2
    have hδ_pos : 0 < fejerShellDelta S := by unfold fejerShellDelta; positivity
    have hprod_ge : 2 * (2 : ℝ) ^ j ≤ |ρ.im| * fejerShellDelta S :=
      (by unfold fejerCutoffT; field_simp [hδ_pos.ne'] : 2 * (2 : ℝ) ^ j = (fejerCutoffT S * (2 : ℝ) ^ j) * fejerShellDelta S).trans_le
        (mul_le_mul_of_nonneg_right hj hδ_pos.le)
    have hpow4 : (2 : ℝ) ^ (4 * j) * 16 ≤ (1 + |ρ.im| * fejerShellDelta S) ^ 4 :=
      (by rw [mul_pow, ← pow_mul, mul_comm j 4]; ring : (2 : ℝ) ^ (4 * j) * 16 = (2 * (2 : ℝ) ^ j) ^ 4).trans_le
        (pow_le_pow_left₀ (by positivity) (by linarith) 4)
    have hrew : (9 * (((S : ℝ) + 1 / 2) / (S : ℝ)) / (1 + |ρ.im| * fejerShellDelta S) ^ 2) ^ 2 =
        (((S : ℝ) + 1 / 2) / (S : ℝ)) ^ 2 * (81 / (1 + |ρ.im| * fejerShellDelta S) ^ 4) := by
      rw [div_pow, mul_pow, ← pow_mul]; ring
    rw [hrew] at hsq2
    exact hsq2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) (by positivity))
  · have hS9 : (9 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hlo := (fejerCutoffT_bounds_helper (le_trans (by norm_num) hS)).1
    have hpi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
    have hexp : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  · have hS36 : (36 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
    refine ⟨?_, ?_⟩
    · unfold fejerCutoffT fejerShellDelta
      rw [show ((S + 1 : ℕ) : ℝ) = (S : ℝ) + 1 by push_cast; ring, div_div_eq_mul_div]
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    · rw [div_pow]; exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

private theorem sum_biUnion_le_sum_l2 {ι α : Type*} (s : Finset ι) (Z : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion Z, f x ≤ ∑ k ∈ s, ∑ x ∈ Z k, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk _ =>
    rw [Finset.biUnion_insert, Finset.sum_insert hk]
    linarith [Finset.sum_union_inter (s₁ := Z k) (s₂ := t.biUnion Z) (f := f),
      Finset.sum_nonneg (s := Z k ∩ t.biUnion Z) fun x _ => hf x]

private theorem backlund_l2_dyadic_tail_core
    {T₀ C_rem D_rem : ℝ} (hT₀ : 2 * Real.pi * Real.exp 1 ≤ T₀) (hC : 0 ≤ C_rem) (hD : 0 ≤ D_rem) :
    (∀ j : ℕ, 0 ≤ backlundL2DyadicTerm T₀ C_rem D_rem j) ∧
    (∀ δ : ℝ, 0 < δ → T₀ * δ = 2 → ∀ j : ℕ, backlundL2DyadicTerm T₀ C_rem D_rem j ≤
      (81 / (4 * δ ^ 2)) * ((backlundDyadicInc (T₀ * (2 : ℝ) ^ j) +
        2 * (C_rem * Real.log (2 * (T₀ * (2 : ℝ) ^ j)) + D_rem)) / (T₀ * (2 : ℝ) ^ j) ^ 2)) ∧
    Summable (backlundL2DyadicTerm T₀ C_rem D_rem) ∧
    (∑' j : ℕ, backlundL2DyadicTerm T₀ C_rem D_rem j = backlundL2TailClosedBound T₀ C_rem D_rem) := by
  have hpi_pos := Real.pi_pos; have hpie_pos : 0 < Real.pi * Real.exp 1 := mul_pos hpi_pos (Real.exp_pos 1)
  have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hT₀_pos : 0 < T₀ := h2pie_pos.trans_le hT₀
  have hcnt_nn : ∀ j : ℕ, 0 ≤ backlundDyadicInc (T₀ * (2 : ℝ) ^ j) + 2 * (C_rem * Real.log (2 * (T₀ * (2 : ℝ) ^ j)) + D_rem) := fun j => by
    have hTj_ge : 2 * Real.pi * Real.exp 1 ≤ T₀ * (2 : ℝ) ^ j := hT₀.trans (le_mul_of_one_le_right hT₀_pos.le (one_le_pow₀ (by norm_num)))
    have hinc := (backlundMainTerm_dyadic_diff_and_bounds (h2pie_pos.trans_le hTj_ge)).2.2.1 hTj_ge
    have hlog2T : 0 ≤ Real.log (2 * (T₀ * (2 : ℝ) ^ j)) := Real.log_nonneg (by
      have : 1 ≤ 2 * Real.pi * Real.exp 1 := by have := Real.pi_gt_three; have := Real.exp_one_gt_d9; nlinarith
      linarith)
    nlinarith
  have hnn : ∀ j : ℕ, 0 ≤ backlundL2DyadicTerm T₀ C_rem D_rem j := fun j => mul_nonneg (hcnt_nn j) (by positivity)
  have hgrh28_cmp : ∀ δ : ℝ, 0 < δ → T₀ * δ = 2 → ∀ j : ℕ, backlundL2DyadicTerm T₀ C_rem D_rem j ≤
      (81 / (4 * δ ^ 2)) * ((backlundDyadicInc (T₀ * (2 : ℝ) ^ j) +
        2 * (C_rem * Real.log (2 * (T₀ * (2 : ℝ) ^ j)) + D_rem)) / (T₀ * (2 : ℝ) ^ j) ^ 2) := fun δ hδ hTδ j => by
    have hmul_eq : (T₀ * (2 : ℝ) ^ j) ^ 2 * δ ^ 2 = 4 * (2 : ℝ) ^ (2 * j) := by
      calc (T₀ * (2 : ℝ) ^ j) ^ 2 * δ ^ 2 = (T₀ * δ) ^ 2 * ((2 : ℝ) ^ j) ^ 2 := by ring
        _ = 4 * (2 : ℝ) ^ (2 * j) := by rw [hTδ, ← pow_mul, mul_comm j 2]; norm_num
    have hpow4_ge : 4 * (T₀ * (2 : ℝ) ^ j) ^ 2 * δ ^ 2 ≤ 16 * (2 : ℝ) ^ (4 * j) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * j) := one_le_pow₀ (by norm_num)
      have h4 : (2 : ℝ) ^ (4 * j) = (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ (2 * j) := by rw [← pow_add]; congr 1; ring
      nlinarith [show 4 * (T₀ * (2 : ℝ) ^ j) ^ 2 * δ ^ 2 = 16 * (2 : ℝ) ^ (2 * j) by linarith]
    have hfrac : (81 / (16 * (2 : ℝ) ^ (4 * j))) ≤ (81 / (4 * δ ^ 2)) / (T₀ * (2 : ℝ) ^ j) ^ 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 4 * δ ^ 2 * (T₀ * (2 : ℝ) ^ j) ^ 2 = 4 * (T₀ * (2 : ℝ) ^ j) ^ 2 * δ ^ 2 by ring]
    unfold backlundL2DyadicTerm; exact (mul_le_mul_of_nonneg_left hfrac (hcnt_nn j)).trans_eq (by ring)
  set A₁ := (81 / 16 : ℝ) * backlundDyadicInc T₀; set B₁ := (81 / 16 : ℝ) * ((T₀ / (2 * Real.pi)) * Real.log 2)
  set A₂ := (81 / 16 : ℝ) * (2 * (C_rem * Real.log (2 * T₀) + D_rem)); set B₂ := (81 / 16 : ℝ) * (2 * C_rem * Real.log 2)
  have hdecomp : ∀ j : ℕ, backlundL2DyadicTerm T₀ C_rem D_rem j =
      A₁ * (1 / 8 : ℝ) ^ j + B₁ * ((j : ℝ) * (1 / 8 : ℝ) ^ j) + A₂ * (1 / 16 : ℝ) ^ j + B₂ * ((j : ℝ) * (1 / 16 : ℝ) ^ j) := fun j => by
    have hpow2 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    have hpow4j : (2 : ℝ) ^ (4 * j) = (16 : ℝ) ^ j := by rw [pow_mul]; norm_num
    have h2_div : (2 : ℝ) ^ j / (16 : ℝ) ^ j = (1 / 8 : ℝ) ^ j := by rw [← div_pow]; norm_num
    have h1_div : ((16 : ℝ) ^ j)⁻¹ = (1 / 16 : ℝ) ^ j := by rw [one_div, inv_pow]
    have hlog1 : Real.log (2 * (T₀ * (2 : ℝ) ^ j) / (Real.pi * Real.exp 1)) = Real.log (2 * T₀ / (Real.pi * Real.exp 1)) + (j : ℝ) * Real.log 2 := by
      rw [show 2 * (T₀ * (2 : ℝ) ^ j) / (Real.pi * Real.exp 1) = (2 * T₀ / (Real.pi * Real.exp 1)) * (2 : ℝ) ^ j by ring,
        Real.log_mul (div_pos (by positivity) hpie_pos).ne' hpow2, Real.log_pow]
    have hlog2 : Real.log (2 * (T₀ * (2 : ℝ) ^ j)) = Real.log (2 * T₀) + (j : ℝ) * Real.log 2 := by
      rw [show 2 * (T₀ * (2 : ℝ) ^ j) = (2 * T₀) * (2 : ℝ) ^ j by ring, Real.log_mul (by positivity) hpow2, Real.log_pow]
    unfold backlundL2DyadicTerm backlundDyadicInc; rw [hlog1, hlog2, hpow4j]; dsimp only [A₁, B₁, A₂, B₂, backlundDyadicInc]
    rw [← h2_div, ← h1_div]; field_simp [hpow2, hpi_pos.ne']; ring
  have hs_g8 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
  have hs_jg8 := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 8 : ℝ)‖ < 1)).summable
  have hs_g16 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
  have hs_jg16 := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 16 : ℝ)‖ < 1)).summable
  have hsumm : Summable (backlundL2DyadicTerm T₀ C_rem D_rem) :=
    ((((hs_g8.mul_left A₁).add (hs_jg8.mul_left B₁)).add (hs_g16.mul_left A₂)).add (hs_jg16.mul_left B₂)).congr fun j => (hdecomp j).symm
  have htsum_eq : ∑' j : ℕ, backlundL2DyadicTerm T₀ C_rem D_rem j = backlundL2TailClosedBound T₀ C_rem D_rem := by
    rw [tsum_congr hdecomp,
      Summable.tsum_add (((hs_g8.mul_left A₁).add (hs_jg8.mul_left B₁)).add (hs_g16.mul_left A₂)) (hs_jg16.mul_left B₂),
      Summable.tsum_add ((hs_g8.mul_left A₁).add (hs_jg8.mul_left B₁)) (hs_g16.mul_left A₂),
      Summable.tsum_add (hs_g8.mul_left A₁) (hs_jg8.mul_left B₁),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num), tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 8 : ℝ)‖ < 1),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num), tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 16 : ℝ)‖ < 1)]
    unfold backlundL2TailClosedBound; dsimp only [A₁, B₁, A₂, B₂]; ring
  exact ⟨hnn, hgrh28_cmp, hsumm, htsum_eq⟩

/-- **`GRH33.2b` (Unconditional Backlund $L^2$ Dyadic Tail Convergence, `GRH28` Reduction & Finite-Block Bound):** -/
theorem backlund_l2_dyadic_tail_summable_and_bound
    {T₀ C_rem D_rem : ℝ} (hT₀ : 2 * Real.pi * Real.exp 1 ≤ T₀) (hC : 0 ≤ C_rem) (hD : 0 ≤ D_rem) :
    (∀ j : ℕ, 0 ≤ backlundL2DyadicTerm T₀ C_rem D_rem j) ∧
    (∀ δ : ℝ, 0 < δ → T₀ * δ = 2 → ∀ j : ℕ, backlundL2DyadicTerm T₀ C_rem D_rem j ≤
      (81 / (4 * δ ^ 2)) * ((backlundDyadicInc (T₀ * (2 : ℝ) ^ j) +
        2 * (C_rem * Real.log (2 * (T₀ * (2 : ℝ) ^ j)) + D_rem)) / (T₀ * (2 : ℝ) ^ j) ^ 2)) ∧
    Summable (backlundL2DyadicTerm T₀ C_rem D_rem) ∧
    (∑' j : ℕ, backlundL2DyadicTerm T₀ C_rem D_rem j = backlundL2TailClosedBound T₀ C_rem D_rem) ∧
    (∀ {S : ℕ}, 9 ≤ S → ∀ (Z_low : Finset ℂ) (J : ℕ) (Z_j : ℕ → Finset ℂ),
      let a : ℝ := ((S * S : ℕ) : ℝ); let b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
      (∀ ρ ∈ Z_low, ρ.re = 1 / 2) →
      (Z_low.card : ℝ) ≤ backlundMainTerm (fejerCutoffT S) + (3 / 5 : ℝ) * Real.log (fejerCutoffT S) + 435 / 100 →
      (∀ j < J, ∀ ρ ∈ Z_j j, ρ.re = 1 / 2 ∧ fejerCutoffT S * (2 : ℝ) ^ j ≤ |ρ.im|) →
      (∀ j < J, ((Z_j j).card : ℝ) ≤ backlundDyadicInc (fejerCutoffT S * (2 : ℝ) ^ j) +
        2 * ((3 / 5 : ℝ) * Real.log (2 * (fejerCutoffT S * (2 : ℝ) ^ j)) + 435 / 100)) →
      ∑ ρ ∈ Z_low ∪ (Finset.range J).biUnion Z_j, ‖fejerMellinTransform a b ρ‖ ^ 2 ≤ fejerDiagL2Envelope S) := by
  obtain ⟨hnn, hgrh28_cmp, hsumm, htsum_eq⟩ := backlund_l2_dyadic_tail_core hT₀ hC hD
  refine ⟨hnn, hgrh28_cmp, hsumm, htsum_eq, fun {S} hS9 Z_low J Z_j hlow_re hlow_card hj_mem hj_card => ?_⟩
  have hS1 : 1 ≤ S := le_trans (by norm_num) hS9
  have hTcut_ge : 2 * Real.pi * Real.exp 1 ≤ fejerCutoffT S := fejerMellin_l2_pointwise_and_dyadic_decay.2.2.2.1 hS9
  set a : ℝ := ((S * S : ℕ) : ℝ); set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
  set base : ℝ := (((S : ℝ) + 1 / 2) / (S : ℝ)) ^ 2; have hbase_nn : 0 ≤ base := by positivity
  have hlow_sum : ∑ ρ ∈ Z_low, ‖fejerMellinTransform a b ρ‖ ^ 2 ≤
      base * (backlundMainTerm (fejerCutoffT S) + (3 / 5 : ℝ) * Real.log (fejerCutoffT S) + 435 / 100) := by
    calc ∑ ρ ∈ Z_low, ‖fejerMellinTransform a b ρ‖ ^ 2 ≤ ∑ _ρ ∈ Z_low, base :=
          Finset.sum_le_sum fun ρ hρ => (fejerMellin_l2_pointwise_and_dyadic_decay.2.1 hS1 (hlow_re ρ hρ)).1
      _ = base * (Z_low.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow_card hbase_nn
  have htail_inst := backlund_l2_dyadic_tail_core hTcut_ge (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (0 : ℝ) ≤ 435 / 100)
  have htail_sum : ∑ ρ ∈ (Finset.range J).biUnion Z_j, ‖fejerMellinTransform a b ρ‖ ^ 2 ≤
      base * backlundL2TailClosedBound (fejerCutoffT S) (3 / 5) (435 / 100) := by
    have hblk : ∀ j ∈ Finset.range J, ∑ ρ ∈ Z_j j, ‖fejerMellinTransform a b ρ‖ ^ 2 ≤
        base * backlundL2DyadicTerm (fejerCutoffT S) (3 / 5) (435 / 100) j := fun j hj => by
      have hjlt : j < J := Finset.mem_range.mp hj
      calc ∑ ρ ∈ Z_j j, ‖fejerMellinTransform a b ρ‖ ^ 2 ≤ ∑ _ρ ∈ Z_j j, base * (81 / (16 * (2 : ℝ) ^ (4 * j))) :=
            Finset.sum_le_sum fun ρ hρ =>
              (fejerMellin_l2_pointwise_and_dyadic_decay.2.1 hS1 (hj_mem j hjlt ρ hρ).1).2 j (hj_mem j hjlt ρ hρ).2
        _ = base * (((Z_j j).card : ℝ) * (81 / (16 * (2 : ℝ) ^ (4 * j)))) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hj_card j hjlt) (by positivity)) hbase_nn
    have hrange_le : ∑ j ∈ Finset.range J, backlundL2DyadicTerm (fejerCutoffT S) (3 / 5) (435 / 100) j ≤
        backlundL2TailClosedBound (fejerCutoffT S) (3 / 5) (435 / 100) :=
      htail_inst.2.2.2 ▸ htail_inst.2.2.1.sum_le_tsum (Finset.range J) (fun j _ => htail_inst.1 j)
    calc ∑ ρ ∈ (Finset.range J).biUnion Z_j, ‖fejerMellinTransform a b ρ‖ ^ 2
        ≤ ∑ j ∈ Finset.range J, ∑ ρ ∈ Z_j j, ‖fejerMellinTransform a b ρ‖ ^ 2 :=
          sum_biUnion_le_sum_l2 (Finset.range J) Z_j _ (fun _ => sq_nonneg _)
      _ ≤ ∑ j ∈ Finset.range J, base * backlundL2DyadicTerm (fejerCutoffT S) (3 / 5) (435 / 100) j := Finset.sum_le_sum hblk
      _ = base * ∑ j ∈ Finset.range J, backlundL2DyadicTerm (fejerCutoffT S) (3 / 5) (435 / 100) j := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hrange_le hbase_nn
  have hun : ∑ ρ ∈ Z_low ∪ (Finset.range J).biUnion Z_j, ‖fejerMellinTransform a b ρ‖ ^ 2 ≤
      (∑ ρ ∈ Z_low, ‖fejerMellinTransform a b ρ‖ ^ 2) + ∑ ρ ∈ (Finset.range J).biUnion Z_j, ‖fejerMellinTransform a b ρ‖ ^ 2 := by
    have := Finset.sum_union_inter (s₁ := Z_low) (s₂ := (Finset.range J).biUnion Z_j) (f := fun ρ => ‖fejerMellinTransform a b ρ‖ ^ 2)
    linarith [Finset.sum_nonneg (s := Z_low ∩ (Finset.range J).biUnion Z_j) fun ρ _ => sq_nonneg ‖fejerMellinTransform a b ρ‖]
  unfold fejerDiagL2Envelope; rw [mul_add]; exact hun.trans (add_le_add hlow_sum htail_sum)

/-- **`GRH33.2c` (All-Scale `O(S * log S)` Diagonal $L^2$ Envelope Beats `(S + 1/2)^2` for ALL `S ≥ 36`):** -/
theorem fejerDiagL2Envelope_le_three_point_one_S_log_S_and_beats_mainSq {S : ℕ} (hS : 36 ≤ S) :
    0 < fejerDiagL2Envelope S ∧ fejerDiagL2Envelope S ≤ (31 / 10 : ℝ) * (S : ℝ) * Real.log (S : ℝ) ∧
    2 * fejerDiagL2Envelope S ≤ (31 / 5 : ℝ) * (S : ℝ) * Real.log (S : ℝ) ∧
    (31 / 5 : ℝ) * (S : ℝ) * Real.log (S : ℝ) < ((4 / 5 : ℝ) * (S : ℝ)) ^ 2 ∧
    2 * fejerDiagL2Envelope S < ((S : ℝ) + 1 / 2) ^ 2 := by
  have hS36 : (36 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hT₀_ge := fejerMellin_l2_pointwise_and_dyadic_decay.2.2.2.1 (le_trans (by norm_num) hS)
  obtain ⟨hT₀_le, hbase_le⟩ := fejerMellin_l2_pointwise_and_dyadic_decay.2.2.2.2 hS
  set T₀ := fejerCutoffT S
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpie_gt : (85094 / 10000 : ℝ) < Real.pi * Real.exp 1 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hpie_pos : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
  have hT₀_pos : 0 < T₀ := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hT₀_ge
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3_lt : Real.log 3 < (11 / 10 : ℝ) := by linarith [Real.log_three_lt_d9]
  have hlog3_gt : (1098 / 1000 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlog36_eq : Real.log (36 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have hlog36_lt : Real.log (36 : ℝ) < (359 / 100 : ℝ) := by linarith [hlog36_eq, Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hlogS_ge : (358 / 100 : ℝ) < Real.log (S : ℝ) := (by linarith : (358 / 100 : ℝ) < Real.log 36).trans_le (Real.log_le_log (by norm_num) hS36)
  have hlogS_pos : 0 < Real.log (S : ℝ) := by linarith
  have hlog_sub_bound : Real.log (S : ℝ) ≤ (359 / 100 : ℝ) + (S : ℝ) / 36 - 1 := by
    have hlog_div : Real.log (S : ℝ) = Real.log 36 + Real.log ((S : ℝ) / 36) := by
      conv_lhs => rw [show (S : ℝ) = 36 * ((S : ℝ) / 36) by ring]
      exact Real.log_mul (by norm_num) (by positivity)
    linarith [Real.log_le_sub_one_of_pos (show 0 < (S : ℝ) / 36 by positivity)]
  have hlog_T1 : 0 ≤ Real.log (T₀ / (2 * Real.pi * Real.exp 1)) ∧ Real.log (T₀ / (2 * Real.pi * Real.exp 1)) ≤ Real.log (S : ℝ) - 138 / 100 := by
    have hq : T₀ / (2 * Real.pi * Real.exp 1) ≤ (S : ℝ) / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 := Real.log_le_log (div_pos hT₀_pos (by positivity)) hq
    rw [Real.log_div hS_pos.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h2; norm_num at h2
    exact ⟨Real.log_nonneg ((one_le_div (by positivity : 0 < 2 * Real.pi * Real.exp 1)).mpr hT₀_ge), by linarith⟩
  have hlog_T2 : 0 ≤ Real.log (2 * T₀ / (Real.pi * Real.exp 1)) ∧ Real.log (2 * T₀ / (Real.pi * Real.exp 1)) ≤ Real.log (S : ℝ) - 69 / 100 := by
    have hq : 2 * T₀ / (Real.pi * Real.exp 1) ≤ (S : ℝ) / 2 := by rw [div_le_div_iff₀ hpie_pos (by norm_num)]; nlinarith
    have h2 := Real.log_le_log (div_pos (by positivity) hpie_pos) hq; rw [Real.log_div hS_pos.ne' (by norm_num)] at h2
    exact ⟨Real.log_nonneg ((one_le_div hpie_pos).mpr (by linarith)), by linarith⟩
  have hlog_T3 : Real.log T₀ ≤ Real.log (S : ℝ) + 11 / 10 := by
    have h2 := Real.log_le_log hT₀_pos (hT₀_le.trans (by linarith : (21 / 10 : ℝ) * (S : ℝ) ≤ 3 * (S : ℝ)))
    rw [Real.log_mul (by norm_num) hS_pos.ne'] at h2; linarith
  have hT_div_le : T₀ / (2 * Real.pi) ≤ (105 / 314 : ℝ) * (S : ℝ) := by
    calc T₀ / (2 * Real.pi) ≤ ((21 / 10 : ℝ) * (S : ℝ)) / (2 * (314 / 100 : ℝ)) :=
          div_le_div₀ (by positivity) hT₀_le (by norm_num) (by linarith)
      _ = (105 / 314 : ℝ) * (S : ℝ) := by ring
  set sL : ℝ := (S : ℝ) * Real.log (S : ℝ)
  have hmain_le : backlundMainTerm T₀ ≤ (105 / 314 : ℝ) * (sL - (138 / 100 : ℝ) * (S : ℝ)) + 7 / 8 := by
    unfold backlundMainTerm; have hmul := mul_le_mul hT_div_le hlog_T1.2 hlog_T1.1 (by positivity)
    linarith [show (105 / 314 : ℝ) * (S : ℝ) * (Real.log (S : ℝ) - 138 / 100) =
      (105 / 314 : ℝ) * (sL - (138 / 100 : ℝ) * (S : ℝ)) by dsimp only [sL]; ring]
  have hinc_le : backlundDyadicInc T₀ ≤ (105 / 314 : ℝ) * (sL - (69 / 100 : ℝ) * (S : ℝ)) := by
    unfold backlundDyadicInc; exact (mul_le_mul hT_div_le hlog_T2.2 hlog_T2.1 (by positivity)).trans_eq (by dsimp only [sL]; ring)
  have hT_log2_le : (8 / 49 : ℝ) * (T₀ / (2 * Real.pi)) * Real.log 2 ≤ (8 / 49 : ℝ) * ((105 / 314 : ℝ) * (S : ℝ) * (7 / 10 : ℝ)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul hT_div_le hlog2_lt.le (Real.log_nonneg (by norm_num)) (by positivity)) (by norm_num)
  have hlog_T4 : Real.log (2 * T₀) ≤ Real.log (S : ℝ) + 18 / 10 := by
    linarith [hlog_T3, hlog2_lt, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hT₀_pos.ne']
  have htail_le : backlundL2TailClosedBound T₀ (3 / 5) (435 / 100) ≤ (81 / 16 : ℝ) *
      ((8 / 7 : ℝ) * ((105 / 314 : ℝ) * (sL - (69 / 100 : ℝ) * (S : ℝ))) +
       (8 / 49 : ℝ) * ((105 / 314 : ℝ) * (S : ℝ) * (7 / 10 : ℝ)) +
       (16 / 15 : ℝ) * (2 * ((3 / 5 : ℝ) * (Real.log (S : ℝ) + 18 / 10) + 435 / 100)) +
       (16 / 225 : ℝ) * (2 * (3 / 5 : ℝ) * (7 / 10 : ℝ))) := by unfold backlundL2TailClosedBound; gcongr
  have hmain_pos := (backlundMainTerm_nonneg_and_strictMono.1 T₀ hT₀_ge).2; have hinc_pos := (backlundMainTerm_dyadic_diff_and_bounds hT₀_pos).2.2.1 hT₀_ge
  have hlogT₀_pos : 0 < Real.log T₀ := Real.log_pos (by have := Real.pi_gt_three; have := Real.exp_one_gt_d9; nlinarith)
  have hlog2T₀_pos : 0 < Real.log (2 * T₀) := hlogT₀_pos.trans (Real.log_lt_log hT₀_pos (by linarith))
  have htail_pos : 0 < backlundL2TailClosedBound T₀ (3 / 5) (435 / 100) := by unfold backlundL2TailClosedBound; positivity
  have henv_pos : 0 < fejerDiagL2Envelope S := by unfold fejerDiagL2Envelope; positivity
  have hSlogS_ge : 36 * (358 / 100 : ℝ) ≤ sL := mul_le_mul hS36 hlogS_ge.le (by norm_num) (by positivity)
  have hlogS_le_sL : 36 * Real.log (S : ℝ) ≤ sL := mul_le_mul_of_nonneg_right hS36 hlogS_pos.le
  have hinner_nn : 0 ≤ (backlundMainTerm T₀ + (3 / 5 : ℝ) * Real.log T₀ + 435 / 100) + backlundL2TailClosedBound T₀ (3 / 5) (435 / 100) := by positivity
  have hB : (backlundMainTerm T₀ + (3 / 5 : ℝ) * Real.log T₀ + 435 / 100) + backlundL2TailClosedBound T₀ (3 / 5) (435 / 100) ≤
      ((105 / 314 : ℝ) * (sL - (138 / 100 : ℝ) * (S : ℝ)) + 7 / 8 + (3 / 5 : ℝ) * (Real.log (S : ℝ) + 11 / 10) + 435 / 100) +
      (81 / 16 : ℝ) * ((8 / 7 : ℝ) * ((105 / 314 : ℝ) * (sL - (69 / 100 : ℝ) * (S : ℝ))) +
       (8 / 49 : ℝ) * ((105 / 314 : ℝ) * (S : ℝ) * (7 / 10 : ℝ)) +
       (16 / 15 : ℝ) * (2 * ((3 / 5 : ℝ) * (Real.log (S : ℝ) + 18 / 10) + 435 / 100)) +
       (16 / 225 : ℝ) * (2 * (3 / 5 : ℝ) * (7 / 10 : ℝ))) := add_le_add (by linarith only [hmain_le, hlog_T3]) htail_le
  have hinner_le : (103 / 100 : ℝ) * ((backlundMainTerm T₀ + (3 / 5 : ℝ) * Real.log T₀ + 435 / 100) +
      backlundL2TailClosedBound T₀ (3 / 5) (435 / 100)) ≤ (31 / 10 : ℝ) * sL := by linarith only [hB, hS_pos, hS36, hSlogS_ge, hlogS_le_sL]
  have henv_le : fejerDiagL2Envelope S ≤ (31 / 10 : ℝ) * (S : ℝ) * Real.log (S : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hbase_le hinner_nn; change fejerDiagL2Envelope S ≤ _ at hm; linarith only [hm, hinner_le]
  have h62_lt : (31 / 5 : ℝ) * (S : ℝ) * Real.log (S : ℝ) < ((4 / 5 : ℝ) * (S : ℝ)) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left (by linarith only [hlog_sub_bound, hS36] : (31 / 5 : ℝ) * Real.log (S : ℝ) < (16 / 25 : ℝ) * (S : ℝ)) hS_pos
    linarith only [hmul, show (S : ℝ) * ((31 / 5 : ℝ) * Real.log (S : ℝ)) = (31 / 5 : ℝ) * (S : ℝ) * Real.log (S : ℝ) by ring,
      show (S : ℝ) * ((16 / 25 : ℝ) * (S : ℝ)) = ((4 / 5 : ℝ) * (S : ℝ)) ^ 2 by ring]
  have h45_lt : ((4 / 5 : ℝ) * (S : ℝ)) ^ 2 < ((S : ℝ) + 1 / 2) ^ 2 := by nlinarith only [hS_pos]
  exact ⟨henv_pos, henv_le, by linarith only [henv_le], h62_lt, by linarith only [henv_le, h62_lt, h45_lt]⟩

-- ============================================================================
-- SECTION 3: MONTGOMERY PAIR CORRELATION, UNPHASED GUE & GOLDSTON-MONTGOMERY
-- ============================================================================

/-- Normalized sinc kernel `sinc(π u) = sin(π u) / (π u)` (`1` at `u = 0`). -/
noncomputable def sincPi (u : ℝ) : ℝ := if u = 0 then 1 else Real.sin (Real.pi * u) / (Real.pi * u)

/-- Montgomery GUE pair-correlation kernel `1 - (sin(π u) / (π u))^2`. -/
noncomputable def montgomeryPairKernel (u : ℝ) : ℝ := 1 - (sincPi u) ^ 2

/-- Montgomery form factor `F_GUE(α) = min(|α|, 1)`. -/
noncomputable def montgomeryFormFactor (α : ℝ) : ℝ := min |α| 1

/-- Finite-quadrature unphased GUE linear-statistic variance `∑ f_i^2 r_i - ∑_{i,j} f_i f_j K_{ij} r_i r_j`. -/
noncomputable def gueLinearStatVariance {ι : Type*} (s : Finset ι) (f r : ι → ℝ) (K : ι → ι → ℝ) : ℝ :=
  (∑ i ∈ s, (f i) ^ 2 * r i) - ∑ i ∈ s, ∑ j ∈ s, f i * f j * K i j * r i * r j

/-- Goldston–Montgomery frequency ratio `α(S, γ) = log(S^2 + S + 1/2) / log(γ / (2π))`. -/
noncomputable def goldstonMontgomeryAlpha (S : ℕ) (γ : ℝ) : ℝ :=
  Real.log ((S : ℝ) ^ 2 + (S : ℝ) + 1 / 2) / Real.log (γ / (2 * Real.pi))

/-- Selberg RH-only unit-bin clustering multiplier `1 + log S / (2π)`. -/
noncomputable def selbergClusterFactor (S : ℕ) : ℝ := 1 + Real.log (S : ℝ) / (2 * Real.pi)

/-- **`GRH33.3a` (Montgomery Pair-Correlation Kernel & Form-Factor Bounds):** -/
theorem montgomeryPairKernel_and_formFactor_bounds :
    (sincPi 0 = 1 ∧ (∀ u : ℝ, sincPi (-u) = sincPi u) ∧
      (∀ u : ℝ, 0 ≤ (sincPi u) ^ 2 ∧ (sincPi u) ^ 2 ≤ 1) ∧
      (∀ u : ℝ, u ≠ 0 → (sincPi u) ^ 2 ≤ 1 / (Real.pi * u) ^ 2)) ∧
    (montgomeryPairKernel 0 = 0 ∧ (∀ u : ℝ, montgomeryPairKernel (-u) = montgomeryPairKernel u) ∧
      (∀ u : ℝ, 0 ≤ montgomeryPairKernel u ∧ montgomeryPairKernel u ≤ 1)) ∧
    (∀ α : ℝ, 0 ≤ montgomeryFormFactor α ∧ montgomeryFormFactor α ≤ 1 ∧
      montgomeryFormFactor (-α) = montgomeryFormFactor α ∧
      (1 ≤ |α| → montgomeryFormFactor α = 1) ∧ (|α| < 1 → montgomeryFormFactor α < 1)) := by
  have hs0 : sincPi 0 = 1 := by unfold sincPi; simp
  have hs_even : ∀ u : ℝ, sincPi (-u) = sincPi u := fun u => by
    by_cases hu : u = 0
    · subst hu; simp [sincPi]
    · have hne : -u ≠ 0 := neg_ne_zero.mpr hu
      simp only [sincPi, hu, hne, ↓reduceIte, mul_neg, Real.sin_neg, neg_div_neg_eq]
  have hs_sq_le1 : ∀ u : ℝ, 0 ≤ (sincPi u) ^ 2 ∧ (sincPi u) ^ 2 ≤ 1 := fun u => by
    refine ⟨sq_nonneg _, ?_⟩; unfold sincPi; split_ifs with hu
    · norm_num
    · rw [div_pow]; refine (div_le_one (sq_pos_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu))).mpr ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := Real.pi * u)) 2
  have hs_decay : ∀ u : ℝ, u ≠ 0 → (sincPi u) ^ 2 ≤ 1 / (Real.pi * u) ^ 2 := fun u hu => by
    simp only [sincPi, hu, ↓reduceIte, div_pow]
    exact div_le_div_of_nonneg_right
      (by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (Real.pi * u)) 2) (sq_nonneg _)
  refine ⟨⟨hs0, hs_even, hs_sq_le1, hs_decay⟩, ?_, fun α => ?_⟩
  · exact ⟨by unfold montgomeryPairKernel; rw [hs0]; ring, fun u => by unfold montgomeryPairKernel; rw [hs_even],
      fun u => by unfold montgomeryPairKernel; exact ⟨by linarith [(hs_sq_le1 u).2], by linarith [(hs_sq_le1 u).1]⟩⟩
  · unfold montgomeryFormFactor
    exact ⟨le_min (abs_nonneg α) (by norm_num), min_le_right _ _, by rw [abs_neg],
      fun hge => min_eq_right hge, fun hlt => min_lt_of_left_lt hlt⟩

/-- **`GRH33.3b` (Non-Aliasing Symmetric-Difference GUE Variance Identity & Repulsion Reduction):** -/
theorem gueLinearStatVariance_non_aliasing_identity_and_reduction {ι : Type*}
    (s : Finset ι) (f r : ι → ℝ) (K : ι → ι → ℝ) (hK_symm : ∀ i j : ι, K i j = K j i) :
    gueLinearStatVariance s f r K =
      (∑ i ∈ s, (f i) ^ 2 * (1 - ∑ j ∈ s, K i j * r j) * r i) +
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 * K i j * r i * r j ∧
    ((∀ i ∈ s, 0 ≤ r i) → (∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j) → (∀ i ∈ s, ∑ j ∈ s, K i j * r j ≤ 1) →
      0 ≤ gueLinearStatVariance s f r K) ∧
    ((∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, 0 ≤ r i) → (∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j) →
      gueLinearStatVariance s f r K ≤ ∑ i ∈ s, (f i) ^ 2 * r i) := by
  have hid : gueLinearStatVariance s f r K =
      (∑ i ∈ s, (f i) ^ 2 * (1 - ∑ j ∈ s, K i j * r j) * r i) +
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 * K i j * r i * r j := by
    have hsplit : ∀ i j : ι, f i * f j * K i j * r i * r j = (1 / 2 : ℝ) * ((f i) ^ 2 * K i j * r i * r j) +
        (1 / 2 : ℝ) * ((f j) ^ 2 * K i j * r i * r j) - (1 / 2 : ℝ) * ((f i - f j) ^ 2 * K i j * r i * r j) := fun i j => by ring
    have hsum2 : (∑ i ∈ s, ∑ j ∈ s, (1 / 2 : ℝ) * ((f j) ^ 2 * K i j * r i * r j)) =
        ∑ i ∈ s, ∑ j ∈ s, (1 / 2 : ℝ) * ((f i) ^ 2 * K i j * r i * r j) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hK_symm j i]; ring
    have hdiag : (∑ i ∈ s, ∑ j ∈ s, (1 / 2 : ℝ) * ((f i) ^ 2 * K i j * r i * r j)) +
        (∑ i ∈ s, ∑ j ∈ s, (1 / 2 : ℝ) * ((f i) ^ 2 * K i j * r i * r j)) = ∑ i ∈ s, (f i) ^ 2 * (∑ j ∈ s, K i j * r j) * r i := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hp : (∑ i ∈ s, ∑ j ∈ s, (1 / 2 : ℝ) * ((f i - f j) ^ 2 * K i j * r i * r j)) =
        (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 * K i j * r i * r j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have hcov : ∑ i ∈ s, ∑ j ∈ s, f i * f j * K i j * r i * r j =
        (∑ i ∈ s, (f i) ^ 2 * (∑ j ∈ s, K i j * r j) * r i) - (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 * K i j * r i * r j := by
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]; rw [hsum2, hdiag, hp]
    unfold gueLinearStatVariance; rw [hcov]
    have hsub : (∑ i ∈ s, (f i) ^ 2 * r i) - (∑ i ∈ s, (f i) ^ 2 * (∑ j ∈ s, K i j * r j) * r i) =
        ∑ i ∈ s, (f i) ^ 2 * (1 - ∑ j ∈ s, K i j * r j) * r i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  refine ⟨hid, fun hr hK hmass => ?_, fun hf hr hK => ?_⟩
  · rw [hid]; exact add_nonneg
      (Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hmass i hi))) (hr i hi))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hK i hi j hj)) (hr i hi)) (hr j hj)))
  · unfold gueLinearStatVariance
    linarith [Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf i hi) (hf j hj)) (hK i hi j hj)) (hr i hi)) (hr j hj)]

/-- **`GRH33.3c` (Phased Goldston–Montgomery Main-Band vs High-Tail Split & Selberg RH-Only Comparison):** -/
theorem goldstonMontgomery_mainBand_highTail_vs_selberg {S : ℕ} (hS : 2 ≤ S) :
    let M : ℝ := (S : ℝ) ^ 2 + (S : ℝ) + 1 / 2
    (∀ {γ : ℝ}, 2 * Real.pi * Real.exp 1 ≤ γ → γ ≤ 2 * Real.pi * M →
      1 ≤ goldstonMontgomeryAlpha S γ ∧ montgomeryFormFactor (goldstonMontgomeryAlpha S γ) = 1) ∧
    (∀ {γ : ℝ}, 2 * Real.pi * M < γ → 0 < goldstonMontgomeryAlpha S γ ∧ goldstonMontgomeryAlpha S γ < 1 ∧
      montgomeryFormFactor (goldstonMontgomeryAlpha S γ) = goldstonMontgomeryAlpha S γ ∧
      montgomeryFormFactor (goldstonMontgomeryAlpha S γ) < 1) ∧
    1 < selbergClusterFactor S ∧ (S : ℝ) * Real.log (S : ℝ) < selbergClusterFactor S * ((S : ℝ) * Real.log (S : ℝ)) ∧
    ((S : ℝ) * (Real.log (S : ℝ)) ^ 2) / ((S : ℝ) * Real.log (S : ℝ)) = Real.log (S : ℝ) := by
  dsimp only; set M : ℝ := (S : ℝ) ^ 2 + (S : ℝ) + 1 / 2
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp_gt2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hM_ge6 : (65 / 10 : ℝ) ≤ M := by dsimp only [M]; nlinarith
  have hM_pos : 0 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlogS_pos : 0 < Real.log (S : ℝ) := Real.log_pos (by linarith)
  refine ⟨fun {γ} hlo hhi => ?_, fun {γ} hgt => ?_, ?_, ?_, ?_⟩
  · have hden_pos : 0 < Real.log (γ / (2 * Real.pi)) := Real.log_pos ((one_lt_div h2pi_pos).mpr (by nlinarith [Real.pi_pos]))
    have hγ_pos : 0 < γ := (by positivity : 0 < 2 * Real.pi * Real.exp 1).trans_le hlo
    have hge1 : 1 ≤ goldstonMontgomeryAlpha S γ := by
      unfold goldstonMontgomeryAlpha
      exact (one_le_div hden_pos).mpr (Real.log_le_log (div_pos hγ_pos h2pi_pos) ((div_le_iff₀ h2pi_pos).mpr (by dsimp only [M] at hhi; linarith)))
    exact ⟨hge1, (montgomeryPairKernel_and_formFactor_bounds.2.2 _).2.2.2.1 (by rw [abs_of_nonneg (by linarith)]; exact hge1)⟩
  · have hden_pos : 0 < Real.log (γ / (2 * Real.pi)) := Real.log_pos ((one_lt_div h2pi_pos).mpr (by nlinarith [Real.pi_pos]))
    have hα_pos : 0 < goldstonMontgomeryAlpha S γ := by unfold goldstonMontgomeryAlpha; exact div_pos hlogM_pos hden_pos
    have hα_lt1 : goldstonMontgomeryAlpha S γ < 1 := by
      unfold goldstonMontgomeryAlpha
      exact (div_lt_one hden_pos).mpr (Real.log_lt_log hM_pos ((lt_div_iff₀ h2pi_pos).mpr (by dsimp only [M] at hgt; linarith)))
    have hff_eq : montgomeryFormFactor (goldstonMontgomeryAlpha S γ) = goldstonMontgomeryAlpha S γ := by
      unfold montgomeryFormFactor; rw [abs_of_pos hα_pos]; exact min_eq_left hα_lt1.le
    exact ⟨hα_pos, hα_lt1, hff_eq, by linarith⟩
  · unfold selbergClusterFactor; linarith [div_pos hlogS_pos h2pi_pos]
  · unfold selbergClusterFactor; exact lt_mul_of_one_lt_left (mul_pos hS_pos hlogS_pos) (by linarith [div_pos hlogS_pos h2pi_pos])
  · field_simp [hS_pos.ne', hlogS_pos.ne']

-- ============================================================================
-- SECTION 4: MARKOV / CHEBYSHEV PRIME-SHELL THEOREM & RH-GUARD-24
-- ============================================================================

/-- **`GRH33.4a` (Abstract Finite-Window Markov / Chebyshev Exceptional-Shell Bound):** -/
theorem markov_chebyshev_exceptional_shells_bound (S_set : Finset ℕ) (err margin : ℕ → ℝ)
    {margin_min B : ℝ} (hm_pos : 0 < margin_min)
    (hm_le : ∀ S ∈ S_set, margin_min ≤ margin S) (hB : ∑ S ∈ S_set, (err S) ^ 2 ≤ B) :
    let Bad := S_set.filter (fun S => margin S ≤ |err S|)
    let Good := S_set.filter (fun S => |err S| < margin S)
    (Bad.card : ℝ) * margin_min ^ 2 ≤ B ∧ (Bad.card : ℝ) ≤ B / margin_min ^ 2 ∧
    Disjoint Good Bad ∧ Good.card + Bad.card = S_set.card ∧
    (S_set.Nonempty → 1 - B / ((S_set.card : ℝ) * margin_min ^ 2) ≤ (Good.card : ℝ) / (S_set.card : ℝ) ∧
      (Good.card : ℝ) / (S_set.card : ℝ) ≤ 1) := by
  dsimp only; set Bad := S_set.filter (fun S => margin S ≤ |err S|); set Good := S_set.filter (fun S => |err S| < margin S)
  have hBad_sq : (Bad.card : ℝ) * margin_min ^ 2 ≤ B := by
    have hterm : ∀ S ∈ Bad, margin_min ^ 2 ≤ (err S) ^ 2 := fun S hS => by
      simpa only [sq_abs] using pow_le_pow_left₀ hm_pos.le ((hm_le S (Finset.mem_filter.mp hS).1).trans (Finset.mem_filter.mp hS).2) 2
    calc (Bad.card : ℝ) * margin_min ^ 2 = ∑ _S ∈ Bad, margin_min ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ Bad, (err S) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ S ∈ S_set, (err S) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ B := hB
  have hdisj : Disjoint Good Bad := Finset.disjoint_left.mpr fun S hG hB' => by
    linarith [(Finset.mem_filter.mp hG).2, (Finset.mem_filter.mp hB').2]
  have hcard : Good.card + Bad.card = S_set.card := by
    rw [show Good = S_set.filter (fun S => ¬ (margin S ≤ |err S|)) by ext S; simp only [Good, Finset.mem_filter, not_le],
      add_comm]; exact Finset.card_filter_add_card_filter_not _
  refine ⟨hBad_sq, (le_div_iff₀ (sq_pos_of_pos hm_pos)).mpr hBad_sq, hdisj, hcard, fun hne => ?_⟩
  have hN_pos : (0 : ℝ) < (S_set.card : ℝ) := by exact_mod_cast hne.card_pos
  have hGood_eq : (Good.card : ℝ) = (S_set.card : ℝ) - (Bad.card : ℝ) := by
    have h1 : (Good.card : ℝ) + (Bad.card : ℝ) = (S_set.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hfrac_lb : 1 - B / ((S_set.card : ℝ) * margin_min ^ 2) ≤ (Good.card : ℝ) / (S_set.card : ℝ) := by
    rw [hGood_eq, sub_div, div_self hN_pos.ne']
    have hdiv_le : (Bad.card : ℝ) / (S_set.card : ℝ) ≤ B / ((S_set.card : ℝ) * margin_min ^ 2) := by
      rw [div_le_div_iff₀ hN_pos (mul_pos hN_pos (sq_pos_of_pos hm_pos))]; nlinarith
    linarith
  exact ⟨hfrac_lb, (div_le_one hN_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) Bad.card])⟩

private theorem tendsto_log_div_nat_atTop_zero :
    Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h_upper : Filter.Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_eq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
      rw [Real.log_pow]; norm_num
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hsq_pos]
    have hrew : 2 * Real.sqrt (n : ℝ) / (n : ℝ) = (2 : ℝ) / Real.sqrt (n : ℝ) := by
      have hsq := Real.mul_self_sqrt hn_pos.le; field_simp [hsq_pos.ne', hn_pos.ne']; linarith [hsq]
    exact (div_le_div_of_nonneg_right hlog_le hn_pos.le).trans_eq hrew

private theorem smoothedShell_prime_single_loc {S : ℕ} {oddCap : ℝ} (_hS : 1 ≤ S)
    (hodd : smoothedShellPsiSum S - smoothedShellThetaSum S ≤ oddCap)
    (hErr : |smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)| < (S : ℝ) + 1 / 2 - oddCap) :
    0 < smoothedShellThetaSum S ∧ 0 < smoothedShellPrimeCountSum S ∧
    Nat.primeCounting (S * S) < Nat.primeCounting ((S + 1) * (S + 1) - 1) ∧
    ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime := by
  have htheta_pos : 0 < smoothedShellThetaSum S := by linarith [(abs_sub_lt_iff.mp hErr).2]
  obtain ⟨hcnt, hpc, p, hp1, hp2, hp3⟩ := (smoothedShellPrimeCountSum_le_primeCounting S).2.2.2.2.1 htheta_pos
  exact ⟨htheta_pos, hcnt, hpc, p, hp1, hp2, hp3⟩

private theorem smoothedShell_window_loc {X Y : ℕ} (oddCap : ℕ → ℝ) {margin_min B : ℝ}
    (hX : 1 ≤ X) (hXY : X < Y) (hm_pos : 0 < margin_min)
    (hm_le : ∀ S ∈ Finset.Ico X Y, margin_min ≤ (S : ℝ) + 1 / 2 - oddCap S)
    (hodd : ∀ S ∈ Finset.Ico X Y, smoothedShellPsiSum S - smoothedShellThetaSum S ≤ oddCap S)
    (hB : ∑ S ∈ Finset.Ico X Y, (smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)) ^ 2 ≤ B) :
    let PrimeShells := (Finset.Ico X Y).filter (fun S => ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime)
    ((Y - X : ℕ) : ℝ) - B / margin_min ^ 2 ≤ (PrimeShells.card : ℝ) ∧
    1 - B / (((Y - X : ℕ) : ℝ) * margin_min ^ 2) ≤ (PrimeShells.card : ℝ) / ((Y - X : ℕ) : ℝ) ∧
    (PrimeShells.card : ℝ) / ((Y - X : ℕ) : ℝ) ≤ 1 := by
  dsimp only; set S_set := Finset.Ico X Y
  have hne : S_set.Nonempty := ⟨X, Finset.mem_Ico.mpr ⟨le_rfl, hXY⟩⟩
  have hmk := markov_chebyshev_exceptional_shells_bound S_set
    (fun S => smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)) (fun S => (S : ℝ) + 1 / 2 - oddCap S) hm_pos hm_le hB
  have hsub : S_set.filter (fun S => |smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)| < (S : ℝ) + 1 / 2 - oddCap S) ⊆
      S_set.filter (fun S => ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) := fun S hS => by
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨hmem, (smoothedShell_prime_single_loc (hX.trans (Finset.mem_Ico.mp hmem).1) (hodd S hmem) hlt).2.2.2⟩
  have hcard_S : S_set.card = Y - X := Nat.card_Ico X Y
  have hN_pos : (0 : ℝ) < ((Y - X : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hXY
  have hGood_le : ((S_set.filter (fun S => |smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)| < (S : ℝ) + 1 / 2 - oddCap S)).card : ℝ) ≤
      ((S_set.filter (fun S => ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hPrime_le : ((S_set.filter (fun S => ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime)).card : ℝ) ≤ ((Y - X : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq hcard_S
  obtain ⟨hlb, _⟩ := hmk.2.2.2.2 hne; rw [hcard_S] at hlb
  have hdiv_le := hlb.trans (div_le_div_of_nonneg_right hGood_le hN_pos.le)
  have hmul_lb := mul_le_mul_of_nonneg_right hdiv_le hN_pos.le
  rw [show (1 - B / (((Y - X : ℕ) : ℝ) * margin_min ^ 2)) * ((Y - X : ℕ) : ℝ) = ((Y - X : ℕ) : ℝ) - B / margin_min ^ 2 by
      field_simp [hN_pos.ne', hm_pos.ne'],
    show ((S_set.filter (fun S => ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime)).card : ℝ) /
      ((Y - X : ℕ) : ℝ) * ((Y - X : ℕ) : ℝ) =
      ((S_set.filter (fun S => ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime)).card : ℝ) by field_simp [hN_pos.ne']] at hmul_lb
  exact ⟨hmul_lb, hdiv_le, (div_le_one hN_pos).mpr hPrime_le⟩

/-- **`GRH33.4b` (Smoothed Markov / Chebyshev Prime-Shell Transfer & `100%` Almost-All Density Limit):** -/
theorem smoothedShell_prime_of_err_lt_margin_and_almost_all_density :
    (∀ {S : ℕ} {oddCap : ℝ}, 1 ≤ S → smoothedShellPsiSum S - smoothedShellThetaSum S ≤ oddCap →
      |smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)| < (S : ℝ) + 1 / 2 - oddCap →
      0 < smoothedShellThetaSum S ∧ 0 < smoothedShellPrimeCountSum S ∧
      Nat.primeCounting (S * S) < Nat.primeCounting ((S + 1) * (S + 1) - 1) ∧
      ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) ∧
    (∀ {X Y : ℕ} (oddCap : ℕ → ℝ) {margin_min B : ℝ}, 1 ≤ X → X < Y → 0 < margin_min →
      (∀ S ∈ Finset.Ico X Y, margin_min ≤ (S : ℝ) + 1 / 2 - oddCap S) →
      (∀ S ∈ Finset.Ico X Y, smoothedShellPsiSum S - smoothedShellThetaSum S ≤ oddCap S) →
      ∑ S ∈ Finset.Ico X Y, (smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)) ^ 2 ≤ B →
      let PrimeShells := (Finset.Ico X Y).filter (fun S => ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime)
      ((Y - X : ℕ) : ℝ) - B / margin_min ^ 2 ≤ (PrimeShells.card : ℝ) ∧
      1 - B / (((Y - X : ℕ) : ℝ) * margin_min ^ 2) ≤ (PrimeShells.card : ℝ) / ((Y - X : ℕ) : ℝ) ∧
      (PrimeShells.card : ℝ) / ((Y - X : ℕ) : ℝ) ≤ 1) ∧
    (∀ (X Y : ℕ → ℕ) (oddCap : ℕ → ℝ) (margin_min B : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ X n ∧ X n < Y n ∧ 0 < margin_min n) →
      (∀ n : ℕ, ∀ S ∈ Finset.Ico (X n) (Y n), margin_min n ≤ (S : ℝ) + 1 / 2 - oddCap S) →
      (∀ n : ℕ, ∀ S ∈ Finset.Ico (X n) (Y n), smoothedShellPsiSum S - smoothedShellThetaSum S ≤ oddCap S) →
      (∀ n : ℕ, ∑ S ∈ Finset.Ico (X n) (Y n), (smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)) ^ 2 ≤ B n) →
      Filter.Tendsto (fun n : ℕ => B n / (((Y n - X n : ℕ) : ℝ) * (margin_min n) ^ 2)) atTop (nhds 0) →
      Filter.Tendsto (fun n : ℕ => (((Finset.Ico (X n) (Y n)).filter
        (fun S => ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime)).card : ℝ) / ((Y n - X n : ℕ) : ℝ)) atTop (nhds 1)) ∧
    (∀ {C c : ℝ}, 0 < c → Filter.Tendsto (fun X : ℕ => (C * (X : ℝ) ^ 2 * Real.log (X : ℝ)) /
      (((2 * X - X : ℕ) : ℝ) * (c * (X : ℝ)) ^ 2)) atTop (nhds 0)) := by
  refine ⟨fun hS hodd hErr => smoothedShell_prime_single_loc hS hodd hErr,
    fun {X Y} oddCap {margin_min B} hX hXY hm_pos hm_le hodd hB =>
      smoothedShell_window_loc oddCap hX hXY hm_pos hm_le hodd hB,
    fun X Y oddCap margin_min B hXY hm_le hodd hB htend => ?_, fun {C c} hc => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using tendsto_const_nhds.sub htend) tendsto_const_nhds
      (Filter.Eventually.of_forall fun n =>
        (smoothedShell_window_loc oddCap (hXY n).1 (hXY n).2.1 (hXY n).2.2 (hm_le n) (hodd n) (hB n)).2.1)
      (Filter.Eventually.of_forall fun n =>
        (smoothedShell_window_loc oddCap (hXY n).1 (hXY n).2.1 (hXY n).2.2 (hm_le n) (hodd n) (hB n)).2.2)
  · have hev : (fun X : ℕ => (C * (X : ℝ) ^ 2 * Real.log (X : ℝ)) / (((2 * X - X : ℕ) : ℝ) * (c * (X : ℝ)) ^ 2)) =ᶠ[atTop]
        (fun X : ℕ => (C / c ^ 2) * (Real.log (X : ℝ) / (X : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      rw [show 2 * X - X = X by exact Nat.sub_eq_of_eq_add (two_mul X)]; field_simp [hX_pos.ne', hc.ne']
    have ht0 : Filter.Tendsto (fun X : ℕ => (C / c ^ 2) * (Real.log (X : ℝ) / (X : ℝ))) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_log_div_nat_atTop_zero
    exact ht0.congr' hev.symm

/-- **`RH-GUARD-24` (Worst-Case Single-Shell $L^2$ Markov/Chebyshev Barrier):** -/
theorem rh_guard24_dyadic_l2_energy_exceeds_single_shell_margin :
    (∀ X : ℕ, 6 ≤ X → ((X : ℝ) + 1 / 2) ^ 2 < (2 / 3 : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ)) ∧
    (∀ X : ℕ, 24 ≤ X → ((X : ℝ) + 1 / 2) ^ 2 < (1 / 3 : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ) ∧
      (X : ℝ) + 1 / 2 < (1 / 3 : ℝ) * (X : ℝ) * Real.log (X : ℝ)) ∧
    (∀ {X : ℕ} {c : ℝ}, 24 ≤ X → (1 / 3 : ℝ) ≤ c →
      1 < (c * (X : ℝ) ^ 2 * Real.log (X : ℝ)) / ((X : ℝ) + 1 / 2) ^ 2) := by
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3_gt : (1098 / 1000 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have h6 : ∀ X : ℕ, 6 ≤ X → ((X : ℝ) + 1 / 2) ^ 2 < (2 / 3 : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ) := fun X hX => by
    have hX6 : (6 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hlogX : (1791 / 1000 : ℝ) < Real.log (X : ℝ) :=
      (by linarith : (1791 / 1000 : ℝ) < Real.log 6).trans_le (Real.log_le_log (by norm_num) hX6)
    have hsq_le : ((X : ℝ) + 1 / 2) ^ 2 ≤ (169 / 144 : ℝ) * (X : ℝ) ^ 2 := by nlinarith
    linarith [show (169 / 144 : ℝ) * (X : ℝ) ^ 2 < (2 / 3 : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ) by
      nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < (X : ℝ))]]
  have h24 : ∀ X : ℕ, 24 ≤ X → ((X : ℝ) + 1 / 2) ^ 2 < (1 / 3 : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ) ∧
      (X : ℝ) + 1 / 2 < (1 / 3 : ℝ) * (X : ℝ) * Real.log (X : ℝ) := fun X hX => by
    have hX24 : (24 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hlog24 : Real.log (24 : ℝ) = 3 * Real.log 2 + Real.log 3 := by
      rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    have hlogX : (3177 / 1000 : ℝ) < Real.log (X : ℝ) :=
      (by linarith : (3177 / 1000 : ℝ) < Real.log 24).trans_le (Real.log_le_log (by norm_num) hX24)
    have hsq_le : ((X : ℝ) + 1 / 2) ^ 2 ≤ (2401 / 2304 : ℝ) * (X : ℝ) ^ 2 := by nlinarith
    have hlin_le : (X : ℝ) + 1 / 2 ≤ (49 / 48 : ℝ) * (X : ℝ) := by linarith
    exact ⟨by nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < (X : ℝ))], by nlinarith [show (0 : ℝ) < (X : ℝ) by linarith]⟩
  refine ⟨h6, h24, fun {X c} hX hc => ?_⟩
  have hX24 : (24 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  exact (one_lt_div (by positivity)).mpr (lt_of_lt_of_le (h24 X hX).1 (by gcongr))

end

#print axioms fejerMellinTransform_conj_symmetry
#print axioms fejerZeroShellSum_l2_diag_offdiag_and_cauchy_schwarz
#print axioms fejerMellin_l2_pointwise_and_dyadic_decay
#print axioms backlund_l2_dyadic_tail_summable_and_bound
#print axioms fejerDiagL2Envelope_le_three_point_one_S_log_S_and_beats_mainSq
#print axioms montgomeryPairKernel_and_formFactor_bounds
#print axioms gueLinearStatVariance_non_aliasing_identity_and_reduction
#print axioms goldstonMontgomery_mainBand_highTail_vs_selberg
#print axioms markov_chebyshev_exceptional_shells_bound
#print axioms smoothedShell_prime_of_err_lt_margin_and_almost_all_density
#print axioms rh_guard24_dyadic_l2_energy_exceeds_single_shell_margin

end ExactFlickerTheorem.RiemannHypothesis.Research.SmoothedLegendreL2VarianceAndPairCorrelation
