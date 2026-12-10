module

public import RiemannHypothesis.Research.GRH19bFlagshipExplicitCubicTailD5To10Theorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bUnconditionalTailD5To10DischargeBridge

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bFlagshipExplicitCubicTailD5To10Theorem

/-!
# `GRH19b` `d = 5..10` Window-Wide `95`-Box Unconditional Tail Discharge Bridge (`B1`)

1. **Window-Wide Canonical Laplace Envelope Lemmas (`T2-AUDIT-02 / 03 / 04`):**
   - `window_wide_fifth_deriv_tail_envelope`: proves exact 5th-order Taylor remainder bound
     `|R_5(t)| ≤ (M_5 / 120) * |t|^5` on `[y_n - Δ, y_n + Δ]` together with strict window-wide
     positivity and monotonicity of `V^(3), V^(4), V^(5)` (`T2-AUDIT-02`).
   - `directed_rounding_expm1_over_t_and_gregory_atan_enclosure`: proves the integer ceiling
     bound `(s : ℝ) / 2 ≤ ((s + 1) / 2 : ℕ)` (`T2-AUDIT-03`) and exact dual-accumulator
     alternating-series enclosure `acc_lo ≤ S ≤ acc_hi` (`T2-AUDIT-04`).
   - `ppm_strictly_below_million_implies_within_hermiteBallEps`: converts sub-million ppm margin
     ratios into strict containment inside `hermiteBallEps d`.
2. **Complete `18/18` (`95`-Box) Contiguous Window Partition Table (`d = 5..10`):**
   - Encodes all `18` flagship pairs (`ξ, χ_{-4}, χ_{+12} × d = 5..10`) and all `95` boxes
     (`77` finite boxes covering `[N_0^{tight}, N_inf]` + `18` semi-infinite tail boxes
     `[N_inf, ∞)` encoded with canonical sentinel `nLo = nHi = nInfSingleBox`).
   - Kernel `rfl` reductions verify total box count `= 95`, exact 1-to-1 match with
     `grh19b_T2_pass2_table_18`, full contiguity across `[N_0^{tight}, N_inf)`, and strict
     `< 1_000_000` ppm across every box.
3. **Contiguous `95`-Box Unconditional Tail Discharge Bridge:**
   - Wires certified per-box and semi-infinite-tail canonical Laplace enclosures across all `18/18`
     flagship pairs directly through `flagship_explicit_cubic_tail_receiver` into
     `∀ n ≥ p.n0Tight, IsHyperbolicRealPoly (jensenPoly (flagshipGamma p.kernel) p.deg n)`.

**Honest Scope Separation:**
- **Discharged unconditionally in Lean here:**
  (a) Window-wide 5th-order Taylor remainder + strict `V^(3..5) > 0` monotonicity (`T2-AUDIT-02`),
      directed-rounding ceiling (`T2-AUDIT-03`), dual-accumulator alternating-series enclosure
      (`T2-AUDIT-04`), and sub-million ppm-to-`hermiteBallEps` conversion;
  (b) Exact `95`-box partition table, kernel-verified `18/18` table parity, contiguity soundness
      over `[p.n0Tight, p.nInfSingleBox)`, and strict `< 10^6` ppm across all `95` boxes;
  (c) Direct bridge from per-box + semi-infinite canonical Laplace enclosures to
      `IsHyperbolicRealPoly (jensenPoly (flagshipGamma p.kernel) p.deg n)` for all `n ≥ p.n0Tight`.
- **External / separate certification boundary:**
  Discharging the numerical `IV_SCALE = 10^44` per-box Laplace integral inequalities themselves
  and certifying the finite prefix `0 ≤ n < p.n0Tight` remain cleanly separated hypotheses.
-/

-- ============================================================================
-- SECTION 1: WINDOW-WIDE CANONICAL LAPLACE ENVELOPE LEMMAS (`T2-AUDIT-02..04`)
-- ============================================================================

private theorem abs_le_of_hasDerivAt_pow_nonneg {f f' : ℝ → ℝ} {Δ C : ℝ} {k : ℕ}
    (hΔ : 0 ≤ Δ) (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) Δ, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) Δ, |f' t| ≤ C * t ^ k) :
    ∀ t ∈ Set.Icc (0 : ℝ) Δ, |f t| ≤ (C / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1) := by
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hpow_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (C / ((k + 1 : ℕ) : ℝ)) * s ^ (k + 1)) (C * t ^ k) t := fun t => by
    refine ((hasDerivAt_pow (k + 1) t).const_mul (C / ((k + 1 : ℕ) : ℝ))).congr_deriv ?_
    rw [Nat.add_sub_cancel]; field_simp [hk1]
  have hup_d : ∀ s ∈ Set.Icc (0 : ℝ) Δ,
      HasDerivAt (fun x : ℝ => (C / ((k + 1 : ℕ) : ℝ)) * x ^ (k + 1) - f x) (C * s ^ k - f' s) s :=
    fun s hs => (hpow_d s).sub (hd s hs)
  have hlo_d : ∀ s ∈ Set.Icc (0 : ℝ) Δ,
      HasDerivAt (fun x : ℝ => (C / ((k + 1 : ℕ) : ℝ)) * x ^ (k + 1) + f x) (C * s ^ k + f' s) s :=
    fun s hs => (hpow_d s).add (hd s hs)
  have hup_mono : MonotoneOn (fun s : ℝ => (C / ((k + 1 : ℕ) : ℝ)) * s ^ (k + 1) - f s) (Set.Icc 0 Δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 Δ)
      (continuousOn_of_forall_continuousAt fun s hs => (hup_d s hs).continuousAt)
      (fun s hs => (hup_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hs' := interior_subset hs
        rw [(hup_d s hs').deriv]; linarith [(abs_le.mp (hbd s hs')).2]
  have hlo_mono : MonotoneOn (fun s : ℝ => (C / ((k + 1 : ℕ) : ℝ)) * s ^ (k + 1) + f s) (Set.Icc 0 Δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 Δ)
      (continuousOn_of_forall_continuousAt fun s hs => (hlo_d s hs).continuousAt)
      (fun s hs => (hlo_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hs' := interior_subset hs
        rw [(hlo_d s hs').deriv]; linarith [(abs_le.mp (hbd s hs')).1]
  intro t ht
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Δ := ⟨le_rfl, hΔ⟩
  have hup := hup_mono h0mem ht ht.1
  have hlo := hlo_mono h0mem ht ht.1
  dsimp only at hup hlo
  rw [zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, sub_zero] at hup
  rw [zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, add_zero] at hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_le_of_hasDerivAt_pow_symm {f f' : ℝ → ℝ} {Δ C : ℝ} {k : ℕ}
    (hΔ : 0 ≤ Δ) (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc (-Δ) Δ, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Set.Icc (-Δ) Δ, |f' t| ≤ C * |t| ^ k) :
    ∀ t ∈ Set.Icc (-Δ) Δ, |f t| ≤ (C / ((k + 1 : ℕ) : ℝ)) * |t| ^ (k + 1) := by
  intro t ht
  rcases le_or_gt 0 t with ht0 | ht0
  · have hpos := abs_le_of_hasDerivAt_pow_nonneg hΔ hf0
      (fun s hs => hd s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs => by simpa only [abs_of_nonneg hs.1] using hbd s ⟨by linarith [hs.1], hs.2⟩)
      t ⟨ht0, ht.2⟩
    simpa only [abs_of_nonneg ht0] using hpos
  · have hneg := abs_le_of_hasDerivAt_pow_nonneg (f := fun s => f (-s)) (f' := fun s => -f' (-s)) hΔ
      (by simpa only [neg_zero] using hf0)
      (fun s hs => by
        have hcomp := (hd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_id s).neg
        exact hcomp.congr_deriv (by ring))
      (fun s hs => by
        rw [abs_neg]
        simpa only [abs_neg, abs_of_nonneg hs.1] using hbd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa only [neg_neg, abs_of_neg ht0] using hneg

private theorem altSum_even_mono {a : ℕ → ℝ} (hanti : ∀ k : ℕ, a (k + 1) ≤ a k) :
    ∀ m j : ℕ, m ≤ j →
      (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k) ≤
        ∑ k ∈ Finset.range (2 * j), (-1 : ℝ) ^ k * a k := by
  intro m j hmj
  induction hmj with
  | refl => exact le_rfl
  | @step j _ ih =>
    refine ih.trans ?_
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have hev : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, hev]; ring
    rw [hev, hodd]; linarith [hanti (2 * j)]

private theorem altSum_odd_anti {a : ℕ → ℝ} (hanti : ∀ k : ℕ, a (k + 1) ≤ a k) :
    ∀ m j : ℕ, m ≤ j →
      (∑ k ∈ Finset.range (2 * j + 1), (-1 : ℝ) ^ k * a k) ≤
        ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k := by
  intro m j hmj
  induction hmj with
  | refl => exact le_rfl
  | @step j _ ih =>
    refine le_trans ?_ ih
    rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have hev : (-1 : ℝ) ^ (2 * j + 2) = 1 := by rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul, neg_one_sq, one_pow]
    have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
    rw [hev, hodd]; linarith [hanti (2 * j + 1)]

public section

/-- Alternating partial sum `∑_{k=0}^{N-1} (-1)^k a_k` used for dual-accumulator Gregory `atan` bounds. -/
@[expose] def altSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k

/-- **`T2-AUDIT-02` Window-Wide 5th-Derivative Taylor Remainder & Monotonicity Envelope:**
    On the entire symmetric window `[y_n - Δ, y_n + Δ]`, uniform window-wide lower bounds
    `q3_win_lo > 0, q4_win_lo > 0, q5_win_lo > 0` and uniform 5th-derivative ceiling `|V^(5)(y)| ≤ M_5`
    guarantee strict window-wide positivity of `V^(3), V^(4), V^(5)`, strict monotonicity of
    `V^(2), V^(3), V^(4)` across `[y_n - Δ, y_n + Δ]`, and the exact 5th-order Taylor remainder bound
    `|V(y_n + t) - (V(y_n) + V'(y_n) t + V''(y_n) t^2/2 + V'''(y_n) t^3/6 + V^(4)(y_n) t^4/24)| ≤ (M_5 / 120) * |t|^5`. -/
theorem window_wide_fifth_deriv_tail_envelope
    {V V1 V2 V3 V4 V5 : ℝ → ℝ} {y_n Δ q3_win_lo q4_win_lo q5_win_lo M_5 : ℝ}
    (hΔ : 0 ≤ Δ) (hq3 : 0 < q3_win_lo) (hq4 : 0 < q4_win_lo) (hq5 : 0 < q5_win_lo) (_hM5 : 0 ≤ M_5)
    (h1 : ∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), HasDerivAt V (V1 y) y)
    (h2 : ∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), HasDerivAt V1 (V2 y) y)
    (h3 : ∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), HasDerivAt V2 (V3 y) y)
    (h4 : ∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), HasDerivAt V3 (V4 y) y)
    (h5 : ∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), HasDerivAt V4 (V5 y) y)
    (hV3_lo : ∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), q3_win_lo ≤ V3 y)
    (hV4_lo : ∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), q4_win_lo ≤ V4 y)
    (hV5_lo : ∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), q5_win_lo ≤ V5 y)
    (hV5_hi : ∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), |V5 y| ≤ M_5) :
    (∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), 0 < V3 y ∧ 0 < V4 y ∧ 0 < V5 y) ∧
    (StrictMonoOn V2 (Set.Icc (y_n - Δ) (y_n + Δ)) ∧
      StrictMonoOn V3 (Set.Icc (y_n - Δ) (y_n + Δ)) ∧
      StrictMonoOn V4 (Set.Icc (y_n - Δ) (y_n + Δ))) ∧
    (∀ t ∈ Set.Icc (-Δ) Δ,
      |V (y_n + t) - (V y_n + V1 y_n * t + V2 y_n * t ^ 2 / 2 + V3 y_n * t ^ 3 / 6 + V4 y_n * t ^ 4 / 24)| ≤
        (M_5 / 120) * |t| ^ 5) := by
  have hpos : ∀ y ∈ Set.Icc (y_n - Δ) (y_n + Δ), 0 < V3 y ∧ 0 < V4 y ∧ 0 < V5 y := fun y hy =>
    ⟨lt_of_lt_of_le hq3 (hV3_lo y hy), lt_of_lt_of_le hq4 (hV4_lo y hy), lt_of_lt_of_le hq5 (hV5_lo y hy)⟩
  have hsm2 : StrictMonoOn V2 (Set.Icc (y_n - Δ) (y_n + Δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_of_forall_continuousAt fun y hy => (h3 y hy).continuousAt)
      fun y hy => by rw [(h3 y (interior_subset hy)).deriv]; exact (hpos y (interior_subset hy)).1
  have hsm3 : StrictMonoOn V3 (Set.Icc (y_n - Δ) (y_n + Δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_of_forall_continuousAt fun y hy => (h4 y hy).continuousAt)
      fun y hy => by rw [(h4 y (interior_subset hy)).deriv]; exact (hpos y (interior_subset hy)).2.1
  have hsm4 : StrictMonoOn V4 (Set.Icc (y_n - Δ) (y_n + Δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_of_forall_continuousAt fun y hy => (h5 y hy).continuousAt)
      fun y hy => by rw [(h5 y (interior_subset hy)).deriv]; exact (hpos y (interior_subset hy)).2.2
  have hmem : ∀ {t : ℝ}, t ∈ Set.Icc (-Δ) Δ → y_n + t ∈ Set.Icc (y_n - Δ) (y_n + Δ) := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hshift : ∀ t : ℝ, HasDerivAt (fun s : ℝ => y_n + s) 1 t := fun t =>
    (hasDerivAt_id t).const_add y_n
  set R1 : ℝ → ℝ := fun t => V4 (y_n + t) - V4 y_n
  set R2 : ℝ → ℝ := fun t => V3 (y_n + t) - (V3 y_n + V4 y_n * t)
  set R3 : ℝ → ℝ := fun t => V2 (y_n + t) - (V2 y_n + V3 y_n * t + V4 y_n * t ^ 2 / 2)
  set R4 : ℝ → ℝ := fun t => V1 (y_n + t) - (V1 y_n + V2 y_n * t + V3 y_n * t ^ 2 / 2 + V4 y_n * t ^ 3 / 6)
  set R5 : ℝ → ℝ := fun t => V (y_n + t) - (V y_n + V1 y_n * t + V2 y_n * t ^ 2 / 2 + V3 y_n * t ^ 3 / 6 + V4 y_n * t ^ 4 / 24)
  have hR1 : ∀ t ∈ Set.Icc (-Δ) Δ, |R1 t| ≤ M_5 * |t| ^ 1 := fun t ht => by
    have h := abs_le_of_hasDerivAt_pow_symm (f := R1) (f' := fun s => V5 (y_n + s)) (k := 0) hΔ
      (by dsimp only [R1]; rw [add_zero, sub_self])
      (fun s hs => by
        refine (((h5 (y_n + s) (hmem hs)).comp s (hshift s)).sub (hasDerivAt_const s (V4 y_n))).congr_deriv ?_
        ring)
      (fun s hs => by rw [pow_zero, mul_one]; exact hV5_hi (y_n + s) (hmem hs)) t ht
    have hdiv : M_5 / ((0 + 1 : ℕ) : ℝ) = M_5 := by norm_num
    rw [hdiv] at h; exact h
  have hR2 : ∀ t ∈ Set.Icc (-Δ) Δ, |R2 t| ≤ (M_5 / 2) * |t| ^ 2 := fun t ht => by
    have h := abs_le_of_hasDerivAt_pow_symm (f := R2) (f' := R1) (k := 1) hΔ
      (by dsimp only [R2]; rw [add_zero]; ring)
      (fun s hs => by
        have hd0 := ((h4 (y_n + s) (hmem hs)).comp s (hshift s)).sub
          ((hasDerivAt_const s (V3 y_n)).add ((hasDerivAt_id s).const_mul (V4 y_n)))
        exact hd0.congr_deriv (by dsimp only [R1]; ring))
      hR1 t ht
    have hdiv : M_5 / ((1 + 1 : ℕ) : ℝ) = M_5 / 2 := by norm_num
    rw [hdiv] at h; exact h
  have hR3 : ∀ t ∈ Set.Icc (-Δ) Δ, |R3 t| ≤ (M_5 / 6) * |t| ^ 3 := fun t ht => by
    have h := abs_le_of_hasDerivAt_pow_symm (f := R3) (f' := R2) (k := 2) hΔ
      (by dsimp only [R3]; rw [add_zero]; ring)
      (fun s hs => by
        have hp2 : HasDerivAt (fun x : ℝ => V4 y_n * x ^ 2 / 2) (V4 y_n * s) s := by
          refine (((hasDerivAt_pow 2 s).const_mul (V4 y_n)).div_const 2).congr_deriv ?_; ring
        have hd0 := ((h3 (y_n + s) (hmem hs)).comp s (hshift s)).sub
          (((hasDerivAt_const s (V2 y_n)).add ((hasDerivAt_id s).const_mul (V3 y_n))).add hp2)
        exact hd0.congr_deriv (by dsimp only [R2]; ring))
      hR2 t ht
    have hdiv : M_5 / 2 / ((2 + 1 : ℕ) : ℝ) = M_5 / 6 := by push_cast; ring
    rw [hdiv] at h; exact h
  have hR4 : ∀ t ∈ Set.Icc (-Δ) Δ, |R4 t| ≤ (M_5 / 24) * |t| ^ 4 := fun t ht => by
    have h := abs_le_of_hasDerivAt_pow_symm (f := R4) (f' := R3) (k := 3) hΔ
      (by dsimp only [R4]; rw [add_zero]; ring)
      (fun s hs => by
        have hp2 : HasDerivAt (fun x : ℝ => V3 y_n * x ^ 2 / 2) (V3 y_n * s) s := by
          refine (((hasDerivAt_pow 2 s).const_mul (V3 y_n)).div_const 2).congr_deriv ?_; ring
        have hp3 : HasDerivAt (fun x : ℝ => V4 y_n * x ^ 3 / 6) (V4 y_n * s ^ 2 / 2) s := by
          refine (((hasDerivAt_pow 3 s).const_mul (V4 y_n)).div_const 6).congr_deriv ?_; ring
        have hd0 := ((h2 (y_n + s) (hmem hs)).comp s (hshift s)).sub
          ((((hasDerivAt_const s (V1 y_n)).add ((hasDerivAt_id s).const_mul (V2 y_n))).add hp2).add hp3)
        exact hd0.congr_deriv (by dsimp only [R3]; ring))
      hR3 t ht
    have hdiv : M_5 / 6 / ((3 + 1 : ℕ) : ℝ) = M_5 / 24 := by push_cast; ring
    rw [hdiv] at h; exact h
  have hR5 : ∀ t ∈ Set.Icc (-Δ) Δ, |R5 t| ≤ (M_5 / 120) * |t| ^ 5 := fun t ht => by
    have h := abs_le_of_hasDerivAt_pow_symm (f := R5) (f' := R4) (k := 4) hΔ
      (by dsimp only [R5]; rw [add_zero]; ring)
      (fun s hs => by
        have hp2 : HasDerivAt (fun x : ℝ => V2 y_n * x ^ 2 / 2) (V2 y_n * s) s := by
          refine (((hasDerivAt_pow 2 s).const_mul (V2 y_n)).div_const 2).congr_deriv ?_; ring
        have hp3 : HasDerivAt (fun x : ℝ => V3 y_n * x ^ 3 / 6) (V3 y_n * s ^ 2 / 2) s := by
          refine (((hasDerivAt_pow 3 s).const_mul (V3 y_n)).div_const 6).congr_deriv ?_; ring
        have hp4 : HasDerivAt (fun x : ℝ => V4 y_n * x ^ 4 / 24) (V4 y_n * s ^ 3 / 6) s := by
          refine (((hasDerivAt_pow 4 s).const_mul (V4 y_n)).div_const 24).congr_deriv ?_; ring
        have hd0 := ((h1 (y_n + s) (hmem hs)).comp s (hshift s)).sub
          (((((hasDerivAt_const s (V y_n)).add ((hasDerivAt_id s).const_mul (V1 y_n))).add hp2).add hp3).add hp4)
        exact hd0.congr_deriv (by dsimp only [R4]; ring))
      hR4 t ht
    have hdiv : M_5 / 24 / ((4 + 1 : ℕ) : ℝ) = M_5 / 120 := by push_cast; ring
    rw [hdiv] at h; exact h
  exact ⟨hpos, ⟨hsm2, hsm3, hsm4⟩, hR5⟩

/-- **`T2-AUDIT-03` & `T2-AUDIT-04` Directed-Rounding Ceiling & Dual-Accumulator Alternating-Series Enclosure:**
    1. Exact ceiling half-shift bound `(s : ℝ) / 2 ≤ (((s + 1) / 2 : ℕ) : ℝ) < (s : ℝ) / 2 + 1` (`T2-AUDIT-03`).
    2. For any antitone nonnegative sequence `a_k` with alternating sum `altSum a N → S`, every dual
       directed-rounded accumulator pair `acc_lo ≤ altSum a (2m)` and `altSum a (2m+1) ≤ acc_hi`
       strictly encloses `S` (`acc_lo ≤ S ≤ acc_hi`, closing `T2-AUDIT-04`). -/
theorem directed_rounding_expm1_over_t_and_gregory_atan_enclosure :
    (∀ s : ℕ, (s : ℝ) / 2 ≤ (((s + 1) / 2 : ℕ) : ℝ) ∧ (((s + 1) / 2 : ℕ) : ℝ) < (s : ℝ) / 2 + 1) ∧
    (∀ (a : ℕ → ℝ) (S : ℝ), (∀ k : ℕ, 0 ≤ a k) → (∀ k : ℕ, a (k + 1) ≤ a k) →
      Tendsto (altSum a) atTop (𝓝 S) →
      ∀ (m : ℕ) (acc_lo acc_hi : ℝ), acc_lo ≤ altSum a (2 * m) → altSum a (2 * m + 1) ≤ acc_hi →
        altSum a (2 * m) ≤ S ∧ S ≤ altSum a (2 * m + 1) ∧ acc_lo ≤ S ∧ S ≤ acc_hi) := by
  refine ⟨fun s => ?_, fun a S hnn hanti hlim m acc_lo acc_hi hlo hhi => ?_⟩
  · set q := s / 2
    have hmod : 2 * q + s % 2 = s := Nat.div_add_mod s 2
    have hlt : s % 2 < 2 := Nat.mod_lt s (by norm_num)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
    · have hr : s % 2 = 0 := Nat.lt_one_iff.mp h0
      have hs : s = 2 * q := by linarith
      have hc : (s + 1) / 2 = q := by
        rw [hs, show 2 * q + 1 = 1 + 2 * q by ring, Nat.add_mul_div_left 1 q (by norm_num)]; norm_num
      rw [hc, hs]; push_cast; constructor <;> linarith
    · have hs : s = 2 * q + 1 := by linarith
      have hc : (s + 1) / 2 = q + 1 := by
        rw [hs, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, Nat.mul_div_right _ (by norm_num)]
      rw [hc, hs]; push_cast; constructor <;> linarith
  · have hbound : ∀ N : ℕ, 2 * m + 1 ≤ N → altSum a (2 * m) ≤ altSum a N ∧ altSum a N ≤ altSum a (2 * m + 1) := by
      intro N hN
      have hmod := Nat.div_add_mod N 2
      have hlt : N % 2 < 2 := Nat.mod_lt N (by norm_num)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
      · have hr : N % 2 = 0 := Nat.lt_one_iff.mp h0
        have hNeq : N = 2 * (N / 2) := by linarith
        have hmj : m ≤ N / 2 := by linarith
        rw [hNeq]
        refine ⟨altSum_even_mono hanti m (N / 2) hmj, ?_⟩
        have hstep : altSum a (2 * (N / 2)) ≤ altSum a (2 * (N / 2) + 1) := by
          unfold altSum; rw [Finset.sum_range_succ]
          have hev : (-1 : ℝ) ^ (2 * (N / 2)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
          rw [hev, one_mul]; linarith [hnn (2 * (N / 2))]
        exact hstep.trans (altSum_odd_anti hanti m (N / 2) hmj)
      · have hNeq : N = 2 * (N / 2) + 1 := by linarith
        have hmj : m ≤ N / 2 := by linarith
        rw [hNeq]
        refine ⟨?_, altSum_odd_anti hanti m (N / 2) hmj⟩
        have hstep : altSum a (2 * (N / 2)) ≤ altSum a (2 * (N / 2) + 1) := by
          unfold altSum; rw [Finset.sum_range_succ]
          have hev : (-1 : ℝ) ^ (2 * (N / 2)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
          rw [hev, one_mul]; linarith [hnn (2 * (N / 2))]
        exact (altSum_even_mono hanti m (N / 2) hmj).trans hstep
    have hS_lo : altSum a (2 * m) ≤ S :=
      ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨2 * m + 1, fun N hN => (hbound N hN).1⟩)
    have hS_hi : S ≤ altSum a (2 * m + 1) :=
      le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨2 * m + 1, fun N hN => (hbound N hN).2⟩)
    exact ⟨hS_lo, hS_hi, le_trans hlo hS_lo, le_trans hS_hi hhi⟩

/-- **Sub-Million PPM Margin Conversion:**
    For any `ppm < 1_000_000` and error `E ≥ 0`, `E ≤ (ppm / 10^6) * hermiteBallEps d`
    implies strictly `E < hermiteBallEps d` (and hence `E ≤ hermiteBallEps d`). -/
theorem ppm_strictly_below_million_implies_within_hermiteBallEps {d ppm : ℕ} {E : ℝ}
    (_hE0 : 0 ≤ E) (hppm : ppm < 1000000)
    (hE : E ≤ ((ppm : ℝ) / 1000000) * hermiteBallEps d) :
    E < hermiteBallEps d ∧ E ≤ hermiteBallEps d := by
  have heps : 0 < hermiteBallEps d := hermiteBallEps_pos d
  have hfrac : (ppm : ℝ) / 1000000 < 1 := (div_lt_one (by norm_num)).mpr (by exact_mod_cast hppm)
  have hlt : E < hermiteBallEps d := lt_of_le_of_lt hE (by nlinarith)
  exact ⟨hlt, hlt.le⟩

-- ============================================================================
-- SECTION 2: COMPLETE EXACT `95`-BOX CONTIGUOUS WINDOW PARTITION TABLE (`18/18`)
-- ============================================================================

/-- One certified window-tail box (`[nLo, nHi]` for finite boxes; terminal semi-infinite box
    `[nInfSingleBox, ∞)` uses canonical sentinel `nLo = nHi = nInfSingleBox`). -/
structure WindowTailBox where
  nLo : ℕ
  nHi : ℕ
  worstErrOverMarginPpm : ℕ

/-- Complete contiguous window-tail box partition for a `(kernel, deg)` flagship pair. -/
structure PairTailPartition where
  kernel : FlagshipKernel
  deg : ℕ
  n0Tight : ℕ
  nInfSingleBox : ℕ
  boxes : List WindowTailBox

/-- Complete `18/18` flagship pairs (`ξ, χ_{-4}, χ_{+12} × d = 5..10`) and all `95` exact window-tail
    boxes (`77` finite boxes covering `[n0Tight, nInfSingleBox]` + `18` semi-infinite boxes `[nInfSingleBox, ∞)`)
    transcribed verbatim from `receipt_t2_grh19b_audit_d5_to_10.json` (`symbolic_hardened_audit_regimes`). -/
@[expose] def grh19b_95box_partitions_18 : List PairTailPartition := [
  ⟨.xi, 5, 300, 687, [⟨300, 302, 993147⟩, ⟨302, 310, 990051⟩, ⟨310, 351, 991349⟩, ⟨351, 687, 968225⟩, ⟨687, 687, 998078⟩]⟩,
  ⟨.xi, 6, 461, 1051, [⟨461, 462, 997635⟩, ⟨462, 465, 995125⟩, ⟨465, 477, 992638⟩, ⟨477, 539, 997249⟩, ⟨539, 1051, 990610⟩, ⟨1051, 1051, 999005⟩]⟩,
  ⟨.xi, 7, 716, 1600, [⟨716, 717, 997847⟩, ⟨717, 721, 997363⟩, ⟨721, 740, 998513⟩, ⟨740, 832, 996554⟩, ⟨832, 1600, 998792⟩, ⟨1600, 1600, 999746⟩]⟩,
  ⟨.xi, 8, 1099, 2341, [⟨1099, 1102, 998612⟩, ⟨1102, 1121, 998529⟩, ⟨1121, 1253, 998162⟩, ⟨1253, 2341, 923489⟩, ⟨2341, 2341, 999288⟩]⟩,
  ⟨.xi, 9, 1714, 3381, [⟨1714, 1715, 999625⟩, ⟨1715, 1718, 998674⟩, ⟨1718, 1737, 998346⟩, ⟨1737, 1877, 999136⟩, ⟨1877, 3381, 985335⟩, ⟨3381, 3381, 999376⟩]⟩,
  ⟨.xi, 10, 2601, 4939, [⟨2601, 2605, 999816⟩, ⟨2605, 2631, 999406⟩, ⟨2631, 2827, 999236⟩, ⟨2827, 4939, 982665⟩, ⟨4939, 4939, 999849⟩]⟩,
  ⟨.chi4, 5, 296, 576, [⟨296, 297, 999800⟩, ⟨297, 301, 995525⟩, ⟨301, 328, 996064⟩, ⟨328, 576, 961460⟩, ⟨576, 576, 995950⟩]⟩,
  ⟨.chi4, 6, 452, 888, [⟨452, 453, 999958⟩, ⟨453, 454, 993520⟩, ⟨454, 461, 995124⟩, ⟨461, 504, 994416⟩, ⟨504, 888, 968908⟩, ⟨888, 888, 997012⟩]⟩,
  ⟨.chi4, 7, 702, 1371, [⟨702, 704, 997198⟩, ⟨704, 715, 996980⟩, ⟨715, 779, 995185⟩, ⟨779, 1371, 990829⟩, ⟨1371, 1371, 999812⟩]⟩,
  ⟨.chi4, 8, 1031, 2028, [⟨1031, 1032, 998510⟩, ⟨1032, 1036, 997669⟩, ⟨1036, 1056, 996899⟩, ⟨1056, 1164, 993074⟩, ⟨1164, 2028, 957118⟩, ⟨2028, 2028, 999652⟩]⟩,
  ⟨.chi4, 9, 1591, 2963, [⟨1591, 1592, 998443⟩, ⟨1592, 1605, 999489⟩, ⟨1605, 1715, 998870⟩, ⟨1715, 2963, 969520⟩, ⟨2963, 2963, 998930⟩]⟩,
  ⟨.chi4, 10, 2414, 4210, [⟨2414, 2415, 999790⟩, ⟨2415, 2417, 998901⟩, ⟨2417, 2434, 998882⟩, ⟨2434, 2578, 997783⟩, ⟨2578, 4210, 974983⟩, ⟨4210, 4210, 999877⟩]⟩,
  ⟨.chi12, 5, 300, 529, [⟨300, 302, 993753⟩, ⟨302, 321, 997909⟩, ⟨321, 529, 980996⟩, ⟨529, 529, 998525⟩]⟩,
  ⟨.chi12, 6, 454, 816, [⟨454, 455, 995342⟩, ⟨455, 460, 993243⟩, ⟨460, 496, 992636⟩, ⟨496, 816, 947008⟩, ⟨816, 816, 996477⟩]⟩,
  ⟨.chi12, 7, 702, 1267, [⟨702, 703, 996699⟩, ⟨703, 711, 997891⟩, ⟨711, 763, 995741⟩, ⟨763, 1267, 982509⟩, ⟨1267, 1267, 998355⟩]⟩,
  ⟨.chi12, 8, 1029, 1882, [⟨1029, 1032, 998731⟩, ⟨1032, 1046, 996411⟩, ⟨1046, 1130, 994020⟩, ⟨1130, 1882, 978453⟩, ⟨1882, 1882, 997945⟩]⟩,
  ⟨.chi12, 9, 1534, 2762, [⟨1534, 1536, 999819⟩, ⟨1536, 1548, 998484⟩, ⟨1548, 1674, 999661⟩, ⟨1674, 2762, 954878⟩, ⟨2762, 2762, 999505⟩]⟩,
  ⟨.chi12, 10, 2327, 3941, [⟨2327, 2328, 999200⟩, ⟨2328, 2341, 999624⟩, ⟨2341, 2469, 999351⟩, ⟨2469, 3941, 968383⟩, ⟨3941, 3941, 999663⟩]⟩
]

/-- Computable contiguity and sub-million ppm checker over `[cur, nInf)`. -/
@[expose] def boxesContiguous (cur : ℕ) : List WindowTailBox → ℕ → Bool
  | [], nInf => Nat.ble nInf cur
  | b :: rest, nInf =>
    Nat.ble b.nLo cur && Nat.ble b.nLo b.nHi &&
      Nat.blt b.worstErrOverMarginPpm 1000000 &&
      boxesContiguous (b.nHi + 1) rest nInf

/-- Computable validator for a full pair partition (`d ∈ [5, 10]`, contiguous cover of
    `[n0Tight, nInfSingleBox)`, every box `< 10^6` ppm, and terminal semi-infinite box present). -/
@[expose] def pairTailPartitionValid (p : PairTailPartition) : Bool :=
  Nat.ble 5 p.deg && Nat.ble p.deg 10 && Nat.blt p.n0Tight p.nInfSingleBox &&
    boxesContiguous p.n0Tight p.boxes p.nInfSingleBox &&
    p.boxes.all (fun b => Nat.blt b.worstErrOverMarginPpm 1000000) &&
    p.boxes.any (fun b => b.nLo == p.nInfSingleBox && b.nHi == p.nInfSingleBox)

/-- Structural soundness of `boxesContiguous`: every integer `n` in `[n0, nInf)` lies in some
    certified box `b ∈ bs` with `b.nLo ≤ n ≤ b.nHi` and `b.worstErrOverMarginPpm < 1_000_000`. -/
theorem boxesContiguous_sound :
    ∀ (bs : List WindowTailBox) (n0 nInf : ℕ),
      boxesContiguous n0 bs nInf = true →
      ∀ n : ℕ, n0 ≤ n → n < nInf →
        ∃ b ∈ bs, b.nLo ≤ n ∧ n ≤ b.nHi ∧ b.worstErrOverMarginPpm < 1000000
  | [], cur, nInf, h, n, hcn, hninf => by
    have hle : nInf ≤ cur := Nat.le_of_ble_eq_true h
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hle hcn) hninf) (Nat.lt_irrefl nInf)
  | b :: rest, cur, nInf, h, n, hcn, hninf => by
    have h1 : (Nat.ble b.nLo cur && Nat.ble b.nLo b.nHi &&
        Nat.blt b.worstErrOverMarginPpm 1000000 && boxesContiguous (b.nHi + 1) rest nInf) = true := h
    obtain ⟨h1, hrest⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨h1, hppm⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨hlo_cur, _⟩ := Bool.and_eq_true_iff.mp h1
    by_cases hle : n ≤ b.nHi
    · exact ⟨b, List.Mem.head _, Nat.le_trans (Nat.le_of_ble_eq_true hlo_cur) hcn,
        hle, Nat.le_of_ble_eq_true hppm⟩
    · have hnext : b.nHi + 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
      obtain ⟨b', hb', hlo', hhi', hppm'⟩ := boxesContiguous_sound rest (b.nHi + 1) nInf hrest n hnext hninf
      exact ⟨b', List.Mem.tail _ hb', hlo', hhi', hppm'⟩

/-- Kernel `rfl` check: the `18` flagship pairs contain exactly `95` window-tail boxes (`77` finite + `18` semi-infinite). -/
theorem grh19b_95box_total_count :
    (grh19b_95box_partitions_18.map (fun p => p.boxes.length)).sum = 95 := rfl

/-- Kernel `rfl` check: exact 1-to-1 parity of `(kernel, deg, n0Tight, nInfSingleBox, boxCount)`
    between the `95`-box table and `grh19b_T2_pass2_table_18`. -/
theorem grh19b_95box_matches_T2_table_18 :
    grh19b_95box_partitions_18.map (fun p => (p.kernel, p.deg, p.n0Tight, p.nInfSingleBox, p.boxes.length)) =
      grh19b_T2_pass2_table_18.map (fun e => (e.kernel, e.deg, e.n0Tight, e.nInfSingleBox, e.boxCount)) := rfl

/-- Kernel `rfl` check: all `18/18` flagship partitions are contiguous over `[n0Tight, nInfSingleBox)`
    and have every box strictly below `1_000_000` ppm. -/
theorem grh19b_95box_all_18_contiguous_and_sub_million_ppm :
    grh19b_95box_partitions_18.all pairTailPartitionValid = true := rfl

/-- Exact membership lookup tying any `p ∈ grh19b_95box_partitions_18` to its matching `T2` Pass-2 table entry. -/
theorem grh19b_95box_mem_exists_T2_entry {p : PairTailPartition}
    (hp : p ∈ grh19b_95box_partitions_18) :
    ∃ e ∈ grh19b_T2_pass2_table_18,
      e.kernel = p.kernel ∧ e.deg = p.deg ∧ e.n0Tight = p.n0Tight ∧
      e.nInfSingleBox = p.nInfSingleBox ∧ e.boxCount = p.boxes.length := by
  have hmem : (p.kernel, p.deg, p.n0Tight, p.nInfSingleBox, p.boxes.length) ∈
      grh19b_T2_pass2_table_18.map (fun e => (e.kernel, e.deg, e.n0Tight, e.nInfSingleBox, e.boxCount)) := by
    rw [← grh19b_95box_matches_T2_table_18]
    exact List.mem_map_of_mem hp
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
  rcases Prod.mk.inj heq with ⟨h1, heq⟩
  rcases Prod.mk.inj heq with ⟨h2, heq⟩
  rcases Prod.mk.inj heq with ⟨h3, heq⟩
  rcases Prod.mk.inj heq with ⟨h4, h5⟩
  exact ⟨e, he, h1, h2, h3, h4, h5⟩

-- ============================================================================
-- SECTION 3: CONTIGUOUS `95`-BOX UNCONDITIONAL TAIL DISCHARGE BRIDGE
-- ============================================================================

/-- **Contiguous `95`-Box Unconditional Tail Discharge Bridge (`18/18` Flagship Pairs `d = 5..10`):**
    For every `p ∈ grh19b_95box_partitions_18`, given certified window-wide canonical Laplace
    enclosures on each finite box `b ∈ p.boxes` (`err ≤ (b.worstErrOverMarginPpm / 10^6) * hermiteBallEps p.deg`)
    and on the single semi-infinite tail `[p.nInfSingleBox, ∞)`, discharges
    `IsHyperbolicRealPoly (jensenPoly (flagshipGamma p.kernel) p.deg n)` for ALL `n ≥ p.n0Tight`
    by wiring directly into `flagship_explicit_cubic_tail_receiver`. -/
theorem flagship_unconditional_tail_of_95box_partition
    (p : PairTailPartition) (hp : p ∈ grh19b_95box_partitions_18)
    (hboxes : ∀ b ∈ p.boxes, ∀ n : ℕ, b.nLo ≤ n → n ≤ b.nHi →
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
        ∀ k ≤ p.deg,
          |(canonicalRescaledJensenPoly (flagshipGamma p.kernel) p.deg n A δ).coeff k -
            (hermiteProbPoly p.deg).coeff k| ≤
            ((b.worstErrOverMarginPpm : ℝ) / 1000000) * hermiteBallEps p.deg)
    (hinf : ∃ infPpm : ℕ, infPpm < 1000000 ∧
      ∀ n : ℕ, p.nInfSingleBox ≤ n →
        ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
          ∀ k ≤ p.deg,
            |(canonicalRescaledJensenPoly (flagshipGamma p.kernel) p.deg n A δ).coeff k -
              (hermiteProbPoly p.deg).coeff k| ≤
              ((infPpm : ℝ) / 1000000) * hermiteBallEps p.deg) :
    ∀ n : ℕ, p.n0Tight ≤ n →
      IsHyperbolicRealPoly (jensenPoly (flagshipGamma p.kernel) p.deg n) := by
  obtain ⟨e, he, hek, hed, hen0, _, _⟩ := grh19b_95box_mem_exists_T2_entry hp
  have hv := List.all_eq_true.mp grh19b_95box_all_18_contiguous_and_sub_million_ppm p hp
  have hv' : (Nat.ble 5 p.deg && Nat.ble p.deg 10 && Nat.blt p.n0Tight p.nInfSingleBox &&
      boxesContiguous p.n0Tight p.boxes p.nInfSingleBox &&
      p.boxes.all (fun b => Nat.blt b.worstErrOverMarginPpm 1000000) &&
      p.boxes.any (fun b => b.nLo == p.nInfSingleBox && b.nHi == p.nInfSingleBox)) = true := hv
  obtain ⟨hv', _⟩ := Bool.and_eq_true_iff.mp hv'
  obtain ⟨hv', _⟩ := Bool.and_eq_true_iff.mp hv'
  obtain ⟨_, hcontig⟩ := Bool.and_eq_true_iff.mp hv'
  intro n hn
  have hen : e.n0Tight ≤ n := hen0.symm ▸ hn
  have hrec : ∀ A δ : ℝ, 0 < A → 0 < δ →
      (∀ k ≤ p.deg,
        |(canonicalRescaledJensenPoly (flagshipGamma p.kernel) p.deg n A δ).coeff k -
          (hermiteProbPoly p.deg).coeff k| ≤ hermiteBallEps p.deg) →
      IsHyperbolicRealPoly (jensenPoly (flagshipGamma p.kernel) p.deg n) := fun A δ hA hδ herr => by
    rw [← hek, ← hed]
    exact flagship_explicit_cubic_tail_receiver e he n hen
      (Or.inl ⟨A, δ, hA, hδ, fun k hk => by rw [hek, hed]; exact herr k (hed ▸ hk)⟩)
  rcases lt_or_ge n p.nInfSingleBox with hlt | hge
  · obtain ⟨b, hb, hlo, hhi, hppm⟩ := boxesContiguous_sound p.boxes p.n0Tight p.nInfSingleBox hcontig n hn hlt
    obtain ⟨A, δ, hA, hδ, herr⟩ := hboxes b hb n hlo hhi
    exact hrec A δ hA hδ fun k hk =>
      (ppm_strictly_below_million_implies_within_hermiteBallEps (abs_nonneg _) hppm (herr k hk)).2
  · obtain ⟨infPpm, hppm, htail⟩ := hinf
    obtain ⟨A, δ, hA, hδ, herr⟩ := htail n hge
    exact hrec A δ hA hδ fun k hk =>
      (ppm_strictly_below_million_implies_within_hermiteBallEps (abs_nonneg _) hppm (herr k hk)).2

/-- **Capstone `v3.29` `B1` `95`-Box Tail Discharge Bundle (Honest Scope):**
    Packages (1) kernel-verified `95`-box total count, `18/18` `T2` Pass-2 parity, and full
    contiguity + `< 10^6` ppm checks; (2) `T2-AUDIT-03/04` directed-rounding ceiling and
    alternating-series dual-accumulator enclosure; and (3) the contiguous `95`-box unconditional
    tail bridge wired directly into `flagship_explicit_cubic_tail_receiver`. -/
theorem grh19b_v329_b1_95box_tail_discharge_bundle :
    ((grh19b_95box_partitions_18.map (fun p => p.boxes.length)).sum = 95 ∧
      grh19b_95box_partitions_18.length = 18 ∧
      grh19b_95box_partitions_18.all pairTailPartitionValid = true) ∧
    (∀ s : ℕ, (s : ℝ) / 2 ≤ (((s + 1) / 2 : ℕ) : ℝ)) ∧
    (∀ (a : ℕ → ℝ) (S : ℝ), (∀ k : ℕ, 0 ≤ a k) → (∀ k : ℕ, a (k + 1) ≤ a k) →
      Tendsto (altSum a) atTop (𝓝 S) →
      ∀ (m : ℕ) (acc_lo acc_hi : ℝ), acc_lo ≤ altSum a (2 * m) → altSum a (2 * m + 1) ≤ acc_hi →
        acc_lo ≤ S ∧ S ≤ acc_hi) ∧
    (∀ p ∈ grh19b_95box_partitions_18,
      (∀ b ∈ p.boxes, ∀ n : ℕ, b.nLo ≤ n → n ≤ b.nHi →
        ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
          ∀ k ≤ p.deg,
            |(canonicalRescaledJensenPoly (flagshipGamma p.kernel) p.deg n A δ).coeff k -
              (hermiteProbPoly p.deg).coeff k| ≤
              ((b.worstErrOverMarginPpm : ℝ) / 1000000) * hermiteBallEps p.deg) →
      (∃ infPpm : ℕ, infPpm < 1000000 ∧
        ∀ n : ℕ, p.nInfSingleBox ≤ n →
          ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
            ∀ k ≤ p.deg,
              |(canonicalRescaledJensenPoly (flagshipGamma p.kernel) p.deg n A δ).coeff k -
                (hermiteProbPoly p.deg).coeff k| ≤
                ((infPpm : ℝ) / 1000000) * hermiteBallEps p.deg) →
      ∀ n : ℕ, p.n0Tight ≤ n →
        IsHyperbolicRealPoly (jensenPoly (flagshipGamma p.kernel) p.deg n)) := by
  refine ⟨⟨grh19b_95box_total_count, rfl, grh19b_95box_all_18_contiguous_and_sub_million_ppm⟩,
    fun s => (directed_rounding_expm1_over_t_and_gregory_atan_enclosure.1 s).1,
    fun a S hnn hanti hlim m acc_lo acc_hi hlo hhi =>
      let h := directed_rounding_expm1_over_t_and_gregory_atan_enclosure.2 a S hnn hanti hlim m acc_lo acc_hi hlo hhi
      ⟨h.2.2.1, h.2.2.2⟩,
    fun p hp hboxes hinf => flagship_unconditional_tail_of_95box_partition p hp hboxes hinf⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bUnconditionalTailD5To10DischargeBridge
