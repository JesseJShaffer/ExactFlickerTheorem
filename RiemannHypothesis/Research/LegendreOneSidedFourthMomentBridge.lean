module

public import RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
public import RiemannHypothesis.Research.HemisphereZeroDensityToLegendreBridge
public import RiemannHypothesis.Research.ZeroCountingSmoothedToLegendreBridge
public import RiemannHypothesis.Research.SmoothedLegendreL2VarianceAndPairCorrelation
public import LegendreClosure.LegendreSingleSquareShellCapstone

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LegendreOneSidedFourthMomentBridge

open MeasureTheory Filter Set
open scoped Classical BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.PrimePulseGeneratorSource
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityToLegendreBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
open ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingSmoothedToLegendreBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothedLegendreL2VarianceAndPairCorrelation
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone

@[expose] public section

/-!
# `R6` (Legendre One-Sided Fourth-Moment Bridge): `C¹` Hann Cap, Normalized `L⁴` & `R5-GUARD-L1-L4`

`LAW-5`-clean (`< 650` lines, `module` + `public section`, zero forbidden tokens or overrides):
1. **`C¹` Hann Shell Kernel, `oddPowerCap` Bound & Sharp One-Sided Jump:**
   Defines `hannShellWeight`, `hannShellPrimeCountSum`, `hannShellThetaSum`, `hannShellPsiSum`
   mirroring `ZeroCountingAndSmoothedLegendreDensity`, proves `0 ≤ w ≤ 1` with support inside
   `(S², (S+1)²)`, integral `S + 1/2`, `hannShellPsiSum S - hannShellThetaSum S ≤ oddPowerCap S`,
   and both Fejér and Hann sharp one-sided `-(Ψ_S - (S + 1/2)) < S + 1/2 - oddPowerCap S`
   prime-existence and `lcmAnchor` strict-jump theorems.
2. **Sharper One-Sided Normalized-Deficit Fourth-Moment Criterion & `ShellIndexSlack` Bridge:**
   Defines `shellMargin S := (S : ℝ) + 1 / 2 - oddPowerCap S > 0`, proves the general criterion
   `∑ s ∈ I, (max 0 (-(Δ s)) / shellMargin s) ^ 4 < 1 ⇒ ∀ s ∈ I, ∃ p ∈ (s², (s+1)²), Prime p`,
   specializes to Fejér, Hann, two-sided uniform-minimum-margin, and inclusive dyadic `[S₀, 2 * S₀]`,
   and proves a `ShellIndexSlack`-compatible occupied-shell window theorem (`Bad.card < W.card`)
   together with the `d^20 < S` predecessor-gap transfer.
3. **Formal `R5-GUARD-L1-L4` & All-Scale `DyadicFourPointZeroCorrelationContract`:**
   Proves the coherent short-window barrier `(M : ℝ) * c ^ 4 ≤ ∑ (max 0 (-Δ s) / shellMargin s) ^ 4`,
   defines `DyadicFourPointZeroCorrelationContract` (`S₀ ≥ 33` on `Finset.Icc S₀ (2 * S₀)`), and
   proves unconditionally that it implies `LegendreConjectureTarget`, bypassing `RH-GUARD-24` and `R5-GUARD-L1`.
-/

-- ============================================================================
-- SECTION 1: C¹ HANN KERNEL, ODD-POWER CAP & ONE-SIDED PRIME / ANCHOR JUMP
-- ============================================================================

/-- `C¹` Hann tent weight specialized to the open Legendre shell `(S², (S + 1)²)`. -/
noncomputable def hannShellWeight (S : ℕ) (x : ℝ) : ℝ :=
  hannTent ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ) x

/-- Hann-smoothed prime counting sum on `(S², (S + 1)²)`. -/
noncomputable def hannShellPrimeCountSum (S : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, hannShellWeight S (p : ℝ)

/-- Hann-smoothed Chebyshev `θ` sum on `(S², (S + 1)²)`. -/
noncomputable def hannShellThetaSum (S : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime,
    hannShellWeight S (p : ℝ) * Real.log (p : ℝ)

/-- Hann-smoothed Chebyshev `ψ` sum on `(S², (S + 1)²)`. -/
noncomputable def hannShellPsiSum (S : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioo (S * S) ((S + 1) * (S + 1)),
    hannShellWeight S (n : ℝ) * ArithmeticFunction.vonMangoldt n

private theorem hannTent_props (a b x : ℝ) (hab : a < b) :
    0 ≤ hannTent a b x ∧ hannTent a b x ≤ 1 ∧ (x ≤ a → hannTent a b x = 0) ∧
    (b ≤ x → hannTent a b x = 0) ∧ (a < x → x < b → 0 < hannTent a b x) ∧
    ∫ t in a..b, hannTent a b t = (b - a) / 2 := by
  set M := (a + b) / 2; set D := (b - a) / 2
  have hD : 0 < D := by dsimp only [D]; linarith
  have hba : b - a ≠ 0 := by linarith
  have hnn : 0 ≤ hannTent a b x := by
    unfold hannTent; split_ifs
    · have hc := Real.neg_one_le_cos (Real.pi * (x - (a + b) / 2) / ((b - a) / 2))
      linarith
    · exact le_rfl
  have hle1 : hannTent a b x ≤ 1 := by
    unfold hannTent; split_ifs
    · have hc := Real.cos_le_one (Real.pi * (x - (a + b) / 2) / ((b - a) / 2))
      linarith
    · norm_num
  refine ⟨hnn, hle1,
    fun hxa => by
      unfold hannTent; split_ifs with hx
      · have harg : Real.pi * (x - (a + b) / 2) / ((b - a) / 2) = -Real.pi := by
          rw [le_antisymm hxa hx.1]; field_simp [hba]; ring
        rw [harg, Real.cos_neg, Real.cos_pi]; ring
      · rfl,
    fun hbx => by
      unfold hannTent; split_ifs with hx
      · have harg : Real.pi * (x - (a + b) / 2) / ((b - a) / 2) = Real.pi := by
          rw [le_antisymm hx.2 hbx]; field_simp [hba]; ring
        rw [harg, Real.cos_pi]; ring
      · rfl,
    fun hax hxb => by
      unfold hannTent; simp only [hax.le, hxb.le, and_self, ite_true]; set θ := Real.pi * (x - M) / D
      have hdiv_lt : |x - M| / D < 1 :=
        (div_lt_one hD).mpr (abs_lt.mpr ⟨by dsimp only [M, D]; linarith, by dsimp only [M, D]; linarith⟩)
      have ht_abs : |θ| < Real.pi := by
        dsimp only [θ]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hD, mul_div_assoc]
        exact (mul_lt_mul_of_pos_left hdiv_lt Real.pi_pos).trans_eq (mul_one _)
      have hcos_lt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨abs_nonneg θ, ht_abs.le⟩)
        (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) ht_abs
      rw [Real.cos_abs, Real.cos_pi] at hcos_lt; linarith,
    ?_⟩
  have hcon : ∫ t in a..b, hannTent a b t = ∫ t in a..b, (1 + Real.cos (Real.pi * (t - M) / D)) / 2 :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hab.le] at ht; unfold hannTent; simp only [ht.1, ht.2, and_self, ↓reduceIte]; rfl
  set c_th : ℝ := Real.pi / D
  have hθ_deriv : ∀ t : ℝ, HasDerivAt (fun y => Real.pi * (y - M) / D) c_th t := fun t =>
    ((((hasDerivAt_id t).sub_const M).const_mul Real.pi).div_const D).congr_deriv (by dsimp only [c_th]; ring)
  set F : ℝ → ℝ := fun y => y / 2 + (D / (2 * Real.pi)) * Real.sin (Real.pi * (y - M) / D)
  have hF_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt F ((1 + Real.cos (Real.pi * (t - M) / D)) / 2) t := fun t _ =>
    (((hasDerivAt_id t).div_const (2 : ℝ)).add
      (((Real.hasDerivAt_sin (Real.pi * (t - M) / D)).comp t (hθ_deriv t)).const_mul (D / (2 * Real.pi)))).congr_deriv
      (by dsimp only [c_th, id]; field_simp [hD.ne', Real.pi_ne_zero])
  have hint_f := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (Continuous.intervalIntegrable (by continuity) a b)
  have hθa : Real.pi * (a - M) / D = -Real.pi := by dsimp only [M, D]; field_simp [hD.ne']; ring
  have hθb : Real.pi * (b - M) / D = Real.pi := by dsimp only [M, D]; field_simp [hD.ne']; ring
  have hFa : F a = a / 2 := by dsimp only [F]; rw [hθa, Real.sin_neg, Real.sin_pi]; ring
  have hFb : F b = b / 2 := by dsimp only [F]; rw [hθb, Real.sin_pi]; ring
  rw [hcon, hint_f, hFb, hFa]; ring

/-- **`R6.1a` (`C¹` Hann Support, Endpoint Vanishing, Strict Sub-Indicator & Main Term `S + 1/2`):** -/
theorem hannShellWeight_bounds_and_support :
    (∀ a b x : ℝ, a < b →
      0 ≤ hannTent a b x ∧ hannTent a b x ≤ 1 ∧ (x ≤ a → hannTent a b x = 0) ∧
      (b ≤ x → hannTent a b x = 0) ∧ (a < x → x < b → 0 < hannTent a b x) ∧
      ∫ t in a..b, hannTent a b t = (b - a) / 2) ∧
    (∀ S : ℕ, 1 ≤ S → hannShellWeight S ((S * S : ℕ) : ℝ) = 0 ∧
      hannShellWeight S (((S + 1) * (S + 1) : ℕ) : ℝ) = 0 ∧
      (∀ n : ℕ, hannShellWeight S (n : ℝ) < 1) ∧
      ∫ t in ((S * S : ℕ) : ℝ)..(((S + 1) * (S + 1) : ℕ) : ℝ), hannShellWeight S t = (S : ℝ) + 1 / 2) := by
  refine ⟨fun a b x hab => hannTent_props a b x hab, fun S _ => ?_⟩
  set a : ℝ := ((S * S : ℕ) : ℝ); set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
  have ha_eq : a = (S : ℝ) ^ 2 := by dsimp only [a]; push_cast; ring
  have hb_eq : b = (S : ℝ) ^ 2 + 2 * (S : ℝ) + 1 := by dsimp only [b]; push_cast; ring
  have hab : a < b := by rw [ha_eq, hb_eq]; linarith [Nat.cast_nonneg (α := ℝ) S]
  have hM_half : ∀ n : ℕ, (n : ℝ) ≠ (a + b) / 2 := fun n heq => by
    have hnat : 2 * n = 2 * S * S + 2 * S + 1 := by
      exact_mod_cast (by rw [ha_eq, hb_eq] at heq; push_cast; nlinarith :
        ((2 * n : ℕ) : ℝ) = ((2 * S * S + 2 * S + 1 : ℕ) : ℝ))
    have hmod := congrArg (· % 2) hnat
    rw [Nat.mul_mod_right, show 2 * S * S + 2 * S + 1 = 2 * (S * S + S) + 1 by ring, Nat.mul_add_mod] at hmod
    linarith
  have hlt1 : ∀ n : ℕ, hannShellWeight S (n : ℝ) < 1 := fun n => by
    unfold hannShellWeight hannTent; split_ifs with hx
    · set D := (b - a) / 2; have hD : 0 < D := by dsimp only [D]; linarith
      set θ := Real.pi * ((n : ℝ) - (a + b) / 2) / D
      have hθ_pos : 0 < |θ| := abs_pos.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr (hM_half n))) hD.ne')
      have hdiv_le : |(n : ℝ) - (a + b) / 2| / D ≤ 1 :=
        (div_le_one hD).mpr (abs_le.mpr ⟨by dsimp only [D]; linarith [hx.1], by dsimp only [D]; linarith [hx.2]⟩)
      have hθ_le : |θ| ≤ Real.pi := by
        dsimp only [θ]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hD, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hdiv_le Real.pi_pos.le).trans_eq (mul_one _)
      have hcos_lt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩) (Set.mem_Icc.mpr ⟨abs_nonneg θ, hθ_le⟩) hθ_pos
      rw [Real.cos_zero, Real.cos_abs] at hcos_lt; linarith
    · norm_num
  have hintS : ∫ t in a..b, hannShellWeight S t = (S : ℝ) + 1 / 2 := by
    change ∫ t in a..b, hannTent a b t = (S : ℝ) + 1 / 2
    rw [(hannTent_props a b a hab).2.2.2.2.2, ha_eq, hb_eq]; ring
  exact ⟨(hannTent_props a b a hab).2.2.1 le_rfl, (hannTent_props a b b hab).2.2.2.1 le_rfl, hlt1, hintS⟩

private theorem chebyshev_shell_diff_eq (S : ℕ) :
    let hi := (S + 1) * (S + 1) - 1
    let S_all := Finset.Ioo (S * S) ((S + 1) * (S + 1))
    Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) =
      ∑ p ∈ S_all.filter Nat.Prime, Real.log (p : ℝ) ∧
    Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) =
      ∑ n ∈ S_all, ArithmeticFunction.vonMangoldt n := by
  dsimp only; set hi := (S + 1) * (S + 1) - 1; set S_all := Finset.Ioo (S * S) ((S + 1) * (S + 1))
  have hhi_add : hi + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have hIoc_split : Finset.Ioc 0 hi = Finset.Ioc 0 (S * S) ∪ S_all := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_union, S_all, Finset.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ => by by_cases hle : m ≤ S * S; exact Or.inl ⟨h1, hle⟩; exact Or.inr ⟨Nat.lt_of_not_ge hle, by linarith⟩,
      fun hm => by rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨by nlinarith, by linarith⟩⟩
  have hdisj : Disjoint (Finset.Ioc 0 (S * S)) S_all :=
    Finset.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt (Finset.mem_Ioo.mp h2).1 (Finset.mem_Ioc.mp h1).2
  refine ⟨?_, ?_⟩
  · unfold Chebyshev.theta; rw [Nat.floor_natCast, Nat.floor_natCast, hIoc_split, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter hdisj), add_sub_cancel_left]
  · unfold Chebyshev.psi; rw [Nat.floor_natCast, Nat.floor_natCast, hIoc_split, Finset.sum_union hdisj, add_sub_cancel_left]

/-- **`R6.1b` (Unconditional Hann `Nat.primeCounting` Upper Bound & Chebyshev Comparison):** -/
theorem hannShellPrimeCountSum_le_primeCounting (S : ℕ) :
    let P_set := (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime
    (P_set.card : ℝ) = ((Nat.primeCounting ((S + 1) * (S + 1) - 1) - Nat.primeCounting (S * S) : ℕ) : ℝ) ∧
    hannShellPrimeCountSum S ≤ ((Nat.primeCounting ((S + 1) * (S + 1) - 1) - Nat.primeCounting (S * S) : ℕ) : ℝ) ∧
    ((∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) →
      hannShellPrimeCountSum S < ((Nat.primeCounting ((S + 1) * (S + 1) - 1) - Nat.primeCounting (S * S) : ℕ) : ℝ)) ∧
    hannShellThetaSum S ≤ Real.log (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) * hannShellPrimeCountSum S ∧
    (0 < hannShellThetaSum S → 0 < hannShellPrimeCountSum S ∧
      Nat.primeCounting (S * S) < Nat.primeCounting ((S + 1) * (S + 1) - 1) ∧
      ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) ∧
    hannShellThetaSum S ≤ Chebyshev.theta (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) ∧
    hannShellPsiSum S ≤ Chebyshev.psi (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) := by
  dsimp only; set hi := (S + 1) * (S + 1) - 1
  set P_set := (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime
  have hS2_le_hi : S * S ≤ hi := by nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ (S + 1) * (S + 1))]
  have hab : ((S * S : ℕ) : ℝ) < (((S + 1) * (S + 1) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : S * S < (S + 1) * (S + 1))
  have hcard : (P_set.card : ℝ) = ((Nat.primeCounting hi - Nat.primeCounting (S * S) : ℕ) : ℝ) :=
    (smoothedShellPrimeCountSum_le_primeCounting S).1
  have hw_nn : ∀ n : ℕ, 0 ≤ hannShellWeight S (n : ℝ) := fun n => (hannTent_props _ _ (n : ℝ) hab).1
  have hw_le1 : ∀ n : ℕ, hannShellWeight S (n : ℝ) ≤ 1 := fun n => (hannTent_props _ _ (n : ℝ) hab).2.1
  have hle_card : hannShellPrimeCountSum S ≤ (P_set.card : ℝ) :=
    (Finset.sum_le_sum fun p _ => hw_le1 p).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
  have hstrict : (∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) → hannShellPrimeCountSum S < (P_set.card : ℝ) := by
    rintro ⟨p, hlo, hhi, hp⟩
    have hw_lt1 : hannShellWeight S (p : ℝ) < 1 := by
      rcases eq_or_ne S 0 with rfl | hS0
      · exact False.elim (by linarith [hp.two_le, hhi])
      · exact (hannShellWeight_bounds_and_support.2 S (Nat.pos_of_ne_zero hS0)).2.2.1 p
    simpa [hannShellPrimeCountSum, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum (fun q _ => hw_le1 q) ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, hhi⟩, hp⟩, hw_lt1⟩
  have htheta_log : hannShellThetaSum S ≤ Real.log (hi : ℝ) * hannShellPrimeCountSum S := by
    unfold hannShellThetaSum hannShellPrimeCountSum; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_; obtain ⟨hioo, hpr⟩ := Finset.mem_filter.mp hp
    rw [mul_comm (Real.log (hi : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast Nat.le_pred_of_lt (Finset.mem_Ioo.mp hioo).2)) (hw_nn p)
  have hpos_imp : 0 < hannShellThetaSum S → 0 < hannShellPrimeCountSum S ∧
      Nat.primeCounting (S * S) < Nat.primeCounting hi ∧ ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime := fun hth => by
    have hPne : P_set.Nonempty := by
      by_contra hemp; have he := Finset.not_nonempty_iff_eq_empty.mp hemp
      unfold hannShellThetaSum at hth; change ∑ p ∈ P_set, _ > 0 at hth; rw [he, Finset.sum_empty] at hth; linarith
    obtain ⟨p, hp⟩ := hPne; obtain ⟨hioo, hpr⟩ := Finset.mem_filter.mp hp
    have hcnt_pos : 0 < P_set.card := Finset.card_pos.mpr ⟨p, hp⟩
    have hnat_card : P_set.card = Nat.primeCounting hi - Nat.primeCounting (S * S) := by exact_mod_cast hcard
    have hlt_cnt : Nat.primeCounting (S * S) < Nat.primeCounting hi := by
      have hm := Nat.monotone_primeCounting hS2_le_hi; rw [hnat_card] at hcnt_pos; linarith [Nat.sub_add_cancel hm]
    refine ⟨Finset.sum_pos' (fun q _ => hw_nn q) ⟨p, hp, (hannTent_props _ _ (p : ℝ) hab).2.2.2.2.1
      (by exact_mod_cast (Finset.mem_Ioo.mp hioo).1) (by exact_mod_cast (Finset.mem_Ioo.mp hioo).2)⟩,
      hlt_cnt, p, (Finset.mem_Ioo.mp hioo).1, (Finset.mem_Ioo.mp hioo).2, hpr⟩
  have hcheb := chebyshev_shell_diff_eq S
  have htheta_le : hannShellThetaSum S ≤ Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) := by
    rw [hcheb.1]; exact Finset.sum_le_sum fun p hp => by
      simpa using mul_le_mul_of_nonneg_right (hw_le1 p) (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
  have hpsi_le : hannShellPsiSum S ≤ Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) := by
    rw [hcheb.2]; exact Finset.sum_le_sum fun n _ => by simpa using mul_le_mul_of_nonneg_right (hw_le1 n) ArithmeticFunction.vonMangoldt_nonneg
  exact ⟨hcard, by rw [← hcard]; exact hle_card, fun hex => by rw [← hcard]; exact hstrict hex,
    htheta_log, hpos_imp, htheta_le, hpsi_le⟩

/-- **`R6.1c` (`GRH8` `C¹` Hann Odd-Power Shell Identity & `oddPowerCap` Bound):** -/
theorem hannShellPsiSum_sub_theta_le_oddPowerCap {S : ℕ} (hS : 1 ≤ S) :
    let hi := (S + 1) * (S + 1) - 1
    let S_all := Finset.Ioo (S * S) ((S + 1) * (S + 1))
    hannShellPsiSum S = hannShellThetaSum S +
      ∑ n ∈ S_all.filter (fun n => ¬ Nat.Prime n),
        hannShellWeight S (n : ℝ) * ArithmeticFunction.vonMangoldt n ∧
    0 ≤ hannShellPsiSum S - hannShellThetaSum S ∧
    hannShellPsiSum S - hannShellThetaSum S ≤
      (Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ)) -
        (Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ)) ∧
    hannShellPsiSum S - hannShellThetaSum S ≤ oddPowerCap S := by
  dsimp only; set hi := (S + 1) * (S + 1) - 1; set S_all := Finset.Ioo (S * S) ((S + 1) * (S + 1))
  have hab : ((S * S : ℕ) : ℝ) < (((S + 1) * (S + 1) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : S * S < (S + 1) * (S + 1))
  have hw_nn : ∀ n : ℕ, 0 ≤ hannShellWeight S (n : ℝ) := fun n => (hannTent_props _ _ (n : ℝ) hab).1
  have hw_le1 : ∀ n : ℕ, hannShellWeight S (n : ℝ) ≤ 1 := fun n => (hannTent_props _ _ (n : ℝ) hab).2.1
  have hsm_split : hannShellPsiSum S = hannShellThetaSum S +
      ∑ n ∈ S_all.filter (fun n => ¬ Nat.Prime n), hannShellWeight S (n : ℝ) * ArithmeticFunction.vonMangoldt n := by
    unfold hannShellPsiSum hannShellThetaSum; rw [← Finset.sum_filter_add_sum_filter_not S_all Nat.Prime]
    congr 1; exact Finset.sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hdiff_nn : 0 ≤ hannShellPsiSum S - hannShellThetaSum S := by
    rw [hsm_split, add_sub_cancel_left]
    exact Finset.sum_nonneg fun n _ => mul_nonneg (hw_nn n) ArithmeticFunction.vonMangoldt_nonneg
  have hcheb := chebyshev_shell_diff_eq S
  have hunw_diff : (Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ)) -
      (Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ)) =
      ∑ n ∈ S_all.filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n := by
    rw [hcheb.2, hcheb.1, ← Finset.sum_filter_add_sum_filter_not S_all Nat.Prime]
    have hpr_eq : ∑ p ∈ S_all.filter Nat.Prime, ArithmeticFunction.vonMangoldt p = ∑ p ∈ S_all.filter Nat.Prime, Real.log (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    rw [hpr_eq]; ring
  have hle_unw : hannShellPsiSum S - hannShellThetaSum S ≤
      (Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ)) -
        (Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ)) := by
    rw [hsm_split, add_sub_cancel_left, hunw_diff]
    exact Finset.sum_le_sum fun n _ => by simpa using mul_le_mul_of_nonneg_right (hw_le1 n) ArithmeticFunction.vonMangoldt_nonneg
  have hle_cap : (Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ)) -
      (Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ)) ≤ oddPowerCap S := by
    linarith [(chebyshev_psi_theta_grh8_grh14_shell_identity hS).1, (oddDepthGeThree_shell_le_oddPowerCap hS).2]
  exact ⟨hsm_split, hdiff_nn, hle_unw, hle_unw.trans hle_cap⟩

private theorem lcmAnchor_strict_jump_of_prime {S p : ℕ}
    (hp_lo : S * S < p) (hp_hi : p < (S + 1) * (S + 1)) (hp_pr : Nat.Prime p) :
    lcmAnchor (S * S) *
      (∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac) <
      lcmAnchor ((S + 1) * (S + 1) - 1) ∧
    lcmAnchor (S * S) < lcmAnchor ((S + 1) * (S + 1) - 1) := by
  have hgrh14 := (lcmAnchor_legendre_shell_even_cancellation_and_jump S).2.2.1
  set P_shell := ∏ q ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, q
  set M_shell := ∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac
  have hP_pos : 0 < P_shell := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  have hP_ge2 : 2 ≤ P_shell := hp_pr.two_le.trans (Nat.le_of_dvd hP_pos
    (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp_lo, hp_hi⟩, hp_pr⟩)))
  have hM_pos : 0 < M_shell := Finset.prod_pos fun n hn => by
    obtain ⟨_, r, k, hr, hk, _, rfl⟩ := Finset.mem_filter.mp hn
    exact (Nat.minFac_prime (by have : 2 ≤ r ^ k := le_trans hr.two_le (Nat.le_self_pow (by linarith) r); linarith)).pos
  have hmul_pos : 0 < lcmAnchor (S * S) * M_shell := mul_pos (lcmAnchor_pos (S * S)) hM_pos
  have heq : lcmAnchor ((S + 1) * (S + 1) - 1) = (lcmAnchor (S * S) * M_shell) * P_shell := by
    change lcmAnchor ((S + 1) * (S + 1) - 1) = lcmAnchor (S * S) * P_shell * M_shell at hgrh14; rw [hgrh14]; ring
  have hlt1 : lcmAnchor (S * S) * M_shell < lcmAnchor ((S + 1) * (S + 1) - 1) := by
    rw [heq]; exact lt_mul_of_one_lt_right hmul_pos (by linarith)
  exact ⟨hlt1, lt_of_le_of_lt (by nlinarith) hlt1⟩

/-- **`R6.1d` (Sharp One-Sided Fejér Prime Existence & `GRH14` `lcmAnchor` Jump):** -/
theorem fejer_one_sided_legendre_prime_and_lcmAnchor_jump {S : ℕ} (hS : 1 ≤ S)
    (hDef : -(smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)) < (S : ℝ) + 1 / 2 - oddPowerCap S) :
    (∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p) ∧
    0 < smoothedShellThetaSum S ∧ 0 < smoothedShellPrimeCountSum S ∧
    Nat.primeCounting (S * S) < Nat.primeCounting ((S + 1) * (S + 1) - 1) ∧
    lcmAnchor (S * S) *
      (∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac) <
      lcmAnchor ((S + 1) * (S + 1) - 1) ∧
    lcmAnchor (S * S) < lcmAnchor ((S + 1) * (S + 1) - 1) := by
  have hodd := (smoothedShellPsiSum_sub_theta_le_oddPowerCap hS).2.2.2
  have htheta_pos : 0 < smoothedShellThetaSum S := by linarith
  obtain ⟨hcnt_pos, hprime_lt, p, hp_lo, hp_hi, hp_pr⟩ := (smoothedShellPrimeCountSum_le_primeCounting S).2.2.2.2.1 htheta_pos
  obtain ⟨hlcm_M, hlcm_lt⟩ := lcmAnchor_strict_jump_of_prime hp_lo hp_hi hp_pr
  exact ⟨⟨p, hp_lo, hp_hi, hp_pr⟩, htheta_pos, hcnt_pos, hprime_lt, hlcm_M, hlcm_lt⟩

/-- **`R6.1e` (`C¹` Hann Prime Existence & `GRH14` `lcmAnchor` Jump — Two-Sided OR Sharp One-Sided):** -/
theorem hann_legendre_prime_and_lcmAnchor_jump {S : ℕ} (hS : 1 ≤ S)
    (hErr : |hannShellPsiSum S - ((S : ℝ) + 1 / 2)| < (S : ℝ) + 1 / 2 - oddPowerCap S ∨
      -(hannShellPsiSum S - ((S : ℝ) + 1 / 2)) < (S : ℝ) + 1 / 2 - oddPowerCap S) :
    (∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p) ∧
    0 < hannShellThetaSum S ∧ 0 < hannShellPrimeCountSum S ∧
    Nat.primeCounting (S * S) < Nat.primeCounting ((S + 1) * (S + 1) - 1) ∧
    lcmAnchor (S * S) *
      (∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac) <
      lcmAnchor ((S + 1) * (S + 1) - 1) ∧
    lcmAnchor (S * S) < lcmAnchor ((S + 1) * (S + 1) - 1) := by
  have hOneSided : -(hannShellPsiSum S - ((S : ℝ) + 1 / 2)) < (S : ℝ) + 1 / 2 - oddPowerCap S :=
    hErr.elim (fun hAbs => lt_of_le_of_lt (neg_le_abs _) hAbs) id
  have hodd := (hannShellPsiSum_sub_theta_le_oddPowerCap hS).2.2.2
  have htheta_pos : 0 < hannShellThetaSum S := by linarith
  obtain ⟨hcnt_pos, hprime_lt, p, hp_lo, hp_hi, hp_pr⟩ := (hannShellPrimeCountSum_le_primeCounting S).2.2.2.2.1 htheta_pos
  obtain ⟨hlcm_M, hlcm_lt⟩ := lcmAnchor_strict_jump_of_prime hp_lo hp_hi hp_pr
  exact ⟨⟨p, hp_lo, hp_hi, hp_pr⟩, htheta_pos, hcnt_pos, hprime_lt, hlcm_M, hlcm_lt⟩

-- ============================================================================
-- SECTION 2: ONE-SIDED NORMALIZED-DEFICIT L⁴ CRITERION & SHELL SLACK BRIDGE
-- ============================================================================

/-- Exact positive smoothed Legendre shell margin `T_S = S + 1/2 - oddPowerCap S`. -/
noncomputable def shellMargin (S : ℕ) : ℝ := (S : ℝ) + 1 / 2 - oddPowerCap S

theorem shellMargin_pos {S : ℕ} (hS : 1 ≤ S) : 0 < shellMargin S := by
  unfold shellMargin; linarith [oddPowerCap_lt_S_add_half hS]

private theorem one_sided_l4_deficit_lt_margin_of_sum_lt_one (I : Finset ℕ) (Δ : ℕ → ℝ)
    (hI : ∀ s ∈ I, 1 ≤ s) (hL4 : ∑ s ∈ I, (max 0 (-(Δ s)) / shellMargin s) ^ 4 < 1) :
    ∀ s ∈ I, -(Δ s) < shellMargin s := by
  intro s hs; have hms_pos : 0 < shellMargin s := shellMargin_pos (hI s hs)
  have hnn : ∀ t ∈ I, 0 ≤ (max 0 (-(Δ t)) / shellMargin t) ^ 4 := fun t ht =>
    pow_nonneg (div_nonneg (le_max_left _ _) (shellMargin_pos (hI t ht)).le) 4
  have hsingle : (max 0 (-(Δ s)) / shellMargin s) ^ 4 < 1 := (Finset.single_le_sum hnn hs).trans_lt hL4
  by_contra hnot
  have hdiv : 1 ≤ max 0 (-(Δ s)) / shellMargin s := (one_le_div hms_pos).mpr ((le_of_not_gt hnot).trans (le_max_right 0 _))
  have hpow : (1 : ℝ) ≤ (max 0 (-(Δ s)) / shellMargin s) ^ 4 := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num) hdiv 4
  linarith

/-- **`R6.2a` (General One-Sided Normalized-Deficit Fourth-Moment Criterion):** -/
theorem one_sided_l4_criterion (I : Finset ℕ) (Δ : ℕ → ℝ)
    (hPrem : ∀ s ∈ I, 1 ≤ s ∧ (-(Δ s) < shellMargin s → ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p))
    (hL4 : ∑ s ∈ I, (max 0 (-(Δ s)) / shellMargin s) ^ 4 < 1) :
    ∀ s ∈ I, ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p := fun s hs =>
  (hPrem s hs).2 (one_sided_l4_deficit_lt_margin_of_sum_lt_one I Δ (fun t ht => (hPrem t ht).1) hL4 s hs)

/-- **`R6.2b` (Fejér Specialization of the One-Sided Normalized-Deficit `L⁴` Criterion):** -/
theorem fejer_one_sided_l4_criterion (I : Finset ℕ) (hI : ∀ s ∈ I, 1 ≤ s)
    (hL4 : ∑ s ∈ I, (max 0 (-(smoothedShellPsiSum s - ((s : ℝ) + 1 / 2))) / shellMargin s) ^ 4 < 1) :
    ∀ s ∈ I, (∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p) ∧
      Nat.primeCounting (s * s) < Nat.primeCounting ((s + 1) * (s + 1) - 1) ∧
      lcmAnchor (s * s) < lcmAnchor ((s + 1) * (s + 1) - 1) := fun s hs => by
  have hj := fejer_one_sided_legendre_prime_and_lcmAnchor_jump (hI s hs)
    (one_sided_l4_deficit_lt_margin_of_sum_lt_one I (fun t => smoothedShellPsiSum t - ((t : ℝ) + 1 / 2)) hI hL4 s hs)
  exact ⟨hj.1, hj.2.2.2.1, hj.2.2.2.2.2⟩

/-- **`R6.2c` (`C¹` Hann Specialization of the One-Sided Normalized-Deficit `L⁴` Criterion):** -/
theorem hann_one_sided_l4_criterion (I : Finset ℕ) (hI : ∀ s ∈ I, 1 ≤ s)
    (hL4 : ∑ s ∈ I, (max 0 (-(hannShellPsiSum s - ((s : ℝ) + 1 / 2))) / shellMargin s) ^ 4 < 1) :
    ∀ s ∈ I, (∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p) ∧
      Nat.primeCounting (s * s) < Nat.primeCounting ((s + 1) * (s + 1) - 1) ∧
      lcmAnchor (s * s) < lcmAnchor ((s + 1) * (s + 1) - 1) := fun s hs => by
  have hj := hann_legendre_prime_and_lcmAnchor_jump (hI s hs) (Or.inr
    (one_sided_l4_deficit_lt_margin_of_sum_lt_one I (fun t => hannShellPsiSum t - ((t : ℝ) + 1 / 2)) hI hL4 s hs))
  exact ⟨hj.1, hj.2.2.2.1, hj.2.2.2.2.2⟩

/-- **`R6.2d` (Two-Sided Uniform-Minimum-Margin Fourth-Moment Corollary):** -/
theorem two_sided_uniform_margin_l4_corollary (I : Finset ℕ) (Δ : ℕ → ℝ) {T_min : ℝ}
    (hT_pos : 0 < T_min)
    (hPrem : ∀ s ∈ I, 1 ≤ s ∧ T_min ≤ shellMargin s ∧
      (-(Δ s) < shellMargin s → ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p))
    (hAbsL4 : ∑ s ∈ I, |Δ s| ^ 4 < T_min ^ 4) :
    ∑ s ∈ I, (max 0 (-(Δ s)) / shellMargin s) ^ 4 < 1 ∧
    ∀ s ∈ I, ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p := by
  have hterm : ∀ s ∈ I, (max 0 (-(Δ s)) / shellMargin s) ^ 4 ≤ |Δ s| ^ 4 / T_min ^ 4 := fun s hs => by
    have hms_pos : 0 < shellMargin s := lt_of_lt_of_le hT_pos (hPrem s hs).2.1
    have hratio : max 0 (-(Δ s)) / shellMargin s ≤ |Δ s| / T_min :=
      (div_le_div_of_nonneg_right (max_le (abs_nonneg _) (neg_le_abs _)) hms_pos.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hT_pos (hPrem s hs).2.1)
    exact (pow_le_pow_left₀ (div_nonneg (le_max_left _ _) hms_pos.le) hratio 4).trans_eq (div_pow _ _ 4)
  have hsum_le : ∑ s ∈ I, (max 0 (-(Δ s)) / shellMargin s) ^ 4 ≤ (∑ s ∈ I, |Δ s| ^ 4) / T_min ^ 4 := by
    rw [Finset.sum_div]; exact Finset.sum_le_sum hterm
  have hlt1 : ∑ s ∈ I, (max 0 (-(Δ s)) / shellMargin s) ^ 4 < 1 :=
    hsum_le.trans_lt ((div_lt_one (pow_pos hT_pos 4)).mpr hAbsL4)
  exact ⟨hlt1, one_sided_l4_criterion I Δ (fun s hs => ⟨(hPrem s hs).1, (hPrem s hs).2.2⟩) hlt1⟩

/-- **`R6.2e` (Inclusive Dyadic `[S₀, 2 * S₀]` Specialization for Both Fejér & `C¹` Hann):** -/
theorem dyadic_inclusive_one_sided_l4_legendre {S₀ : ℕ} (hS₀ : 1 ≤ S₀) :
    (∑ s ∈ Finset.Icc S₀ (2 * S₀),
      (max 0 (-(smoothedShellPsiSum s - ((s : ℝ) + 1 / 2))) / shellMargin s) ^ 4 < 1 →
      ∀ s ∈ Finset.Icc S₀ (2 * S₀), ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p) ∧
    (∑ s ∈ Finset.Icc S₀ (2 * S₀),
      (max 0 (-(hannShellPsiSum s - ((s : ℝ) + 1 / 2))) / shellMargin s) ^ 4 < 1 →
      ∀ s ∈ Finset.Icc S₀ (2 * S₀), ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p) :=
  let hI : ∀ s ∈ Finset.Icc S₀ (2 * S₀), 1 ≤ s := fun _ hs => hS₀.trans (Finset.mem_Icc.mp hs).1
  ⟨fun hL4 s hs => (fejer_one_sided_l4_criterion _ hI hL4 s hs).1,
   fun hL4 s hs => (hann_one_sided_l4_criterion _ hI hL4 s hs).1⟩

/-- **`R6.2f` (`ShellIndexSlack`-Compatible Occupied-Shell Window Corollary, Pure-`ℕ` Tactic Clean):** -/
theorem occupied_shell_window_of_one_sided_l4_lt_card (W : Finset ℕ) (Δ : ℕ → ℝ)
    (hPrem : ∀ s ∈ W, 1 ≤ s ∧ (-(Δ s) < shellMargin s → ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p))
    (hL4 : ∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4 < (W.card : ℝ)) :
    let Bad := W.filter (fun s => shellMargin s ≤ -(Δ s))
    (Bad.card : ℝ) ≤ ∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4 ∧
    Bad.card < W.card ∧
    ∃ s ∈ W, ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p := by
  dsimp only; set Bad := W.filter (fun s => shellMargin s ≤ -(Δ s)); set Good := W.filter (fun s => -(Δ s) < shellMargin s)
  have hnn : ∀ s ∈ W, 0 ≤ (max 0 (-(Δ s)) / shellMargin s) ^ 4 := fun s hs =>
    pow_nonneg (div_nonneg (le_max_left _ _) (shellMargin_pos (hPrem s hs).1).le) 4
  have hBad_le : (Bad.card : ℝ) ≤ ∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4 := by
    have hpt : ∀ s ∈ Bad, (1 : ℝ) ≤ (max 0 (-(Δ s)) / shellMargin s) ^ 4 := fun s hs => by
      obtain ⟨hsW, hge⟩ := Finset.mem_filter.mp hs
      have hdiv : 1 ≤ max 0 (-(Δ s)) / shellMargin s := (one_le_div (shellMargin_pos (hPrem s hsW).1)).mpr (hge.trans (le_max_right 0 _))
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num) hdiv 4
    calc (Bad.card : ℝ) = ∑ _s ∈ Bad, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ s ∈ Bad, (max 0 (-(Δ s)) / shellMargin s) ^ 4 := Finset.sum_le_sum hpt
      _ ≤ ∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s hs _ => hnn s hs
  have hBad_lt : Bad.card < W.card := by exact_mod_cast hBad_le.trans_lt hL4
  have hcard : Good.card + Bad.card = W.card := by
    rw [show Good = W.filter (fun s => ¬ (shellMargin s ≤ -(Δ s))) by ext s; simp only [Good, Finset.mem_filter, not_le], add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hGood_pos : 0 < Good.card := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_add] at hcard; linarith
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hGood_pos; obtain ⟨hsW, hlt⟩ := Finset.mem_filter.mp hs
  exact ⟨hBad_le, hBad_lt, s, hsW, (hPrem s hsW).2 hlt⟩

/-- Last physical integer strictly below `(S + 1)²`, matching `ShellIndexSlack.shellTop`. -/
def shellTopNat (S : ℕ) : ℕ := S * (S + 2)

/-- Largest prime `≤ S * (S + 2)`, matching `floorPrime (shellTop S)` without non-`module` imports. -/
def shellFloorPrime (S : ℕ) : ℕ := Nat.findGreatest Nat.Prime (shellTopNat S)

theorem shellFloorPrime_spec {S : ℕ} (hS : 1 ≤ S) :
    (shellFloorPrime S).Prime ∧ 3 ≤ shellFloorPrime S ∧ shellFloorPrime S ≤ shellTopNat S ∧
    ∀ r : ℕ, r.Prime → r ≤ shellTopNat S → r ≤ shellFloorPrime S :=
  have h3 : 3 ≤ shellTopNat S := Nat.mul_le_mul hS (Nat.add_le_add_right hS 2)
  ⟨Nat.findGreatest_spec h3 Nat.prime_three, Nat.le_findGreatest h3 Nat.prime_three,
   Nat.findGreatest_le _, fun _ hr hle => Nat.le_findGreatest hle hr⟩

/-- **`R6.2g` (`ShellIndexSlack`-Compatible `d^20 < S` Gap Transfer & Window Binding):** -/
theorem shell_slack_twentieth_power_and_window_of_gap {S p_prev : ℕ} (hS : 1 ≤ S)
    (hp_pr : Nat.Prime p_prev) (hp_top : p_prev ≤ shellTopNat S)
    (hp_max : ∀ r : ℕ, Nat.Prime r → r ≤ shellTopNat S → r ≤ p_prev) :
    let t := Nat.sqrt p_prev; let d := S - t
    1 ≤ t ∧ t ≤ S ∧ t * t < p_prev ∧ p_prev < (t + 1) * (t + 1) ∧
    (∀ u : ℕ, u ≤ S → (∃ r : ℕ, r.Prime ∧ u * u < r ∧ r < (u + 1) * (u + 1)) → u ≤ t) ∧
    d * (S + t + 2) ≤ shellTopNat S - p_prev ∧
    ((shellTopNat S - p_prev) ^ 40 ≤ (shellTopNat S) ^ 21 → d ^ 20 < S ∧
      ∀ M : ℕ, 1 ≤ M → M ≤ S → S ≤ M ^ 20 →
        t ∈ Finset.Icc (S + 1 - M) S ∧ t * t < p_prev ∧ p_prev < (t + 1) * (t + 1)) ∧
    (∀ (a : ℕ) (Δ : ℕ → ℝ), 1 ≤ a → a ≤ S →
      (∀ s ∈ Finset.Icc a S, -(Δ s) < shellMargin s → ∃ r : ℕ, s * s < r ∧ r < (s + 1) * (s + 1) ∧ Nat.Prime r) →
      ∑ s ∈ Finset.Icc a S, (max 0 (-(Δ s)) / shellMargin s) ^ 4 < ((Finset.Icc a S).card : ℝ) →
      d < (Finset.Icc a S).card ∧ d ^ 20 < (Finset.Icc a S).card ^ 20) := by
  dsimp only; set t := Nat.sqrt p_prev; set d := S - t
  have htop_succ : shellTopNat S + 1 = (S + 1) * (S + 1) := by unfold shellTopNat; ring
  have hp_ge3 : 3 ≤ p_prev := hp_max 3 Nat.prime_three (Nat.mul_le_mul hS (Nat.add_le_add_right hS 2))
  have ht_le_S : t ≤ S := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by linarith))
  have ht_sq_lt : t * t < p_prev := lt_of_le_of_ne (Nat.sqrt_le p_prev) fun hsq => by
    rcases hp_pr.eq_one_or_self_of_dvd t ⟨t, hsq.symm⟩ with h1 | hself
    · rw [h1, one_mul] at hsq; linarith
    · rw [hself] at hsq; nlinarith
  have hp_lt_t1 : p_prev < (t + 1) * (t + 1) := Nat.lt_succ_sqrt p_prev
  have ht_ge1 : 1 ≤ t := by by_contra h0; have : t = 0 := Nat.eq_zero_of_not_pos h0; rw [this] at hp_lt_t1; linarith
  have hmax_u : ∀ u : ℕ, u ≤ S → (∃ r : ℕ, r.Prime ∧ u * u < r ∧ r < (u + 1) * (u + 1)) → u ≤ t := by
    rintro u hu ⟨r, hr_pr, hr_lo, hr_hi⟩
    have hlim : (u + 1) * (u + 1) ≤ shellTopNat S + 1 := by
      rw [htop_succ]; exact Nat.mul_le_mul (Nat.add_le_add_right hu 1) (Nat.add_le_add_right hu 1)
    exact Nat.le_sqrt.mpr (by linarith [hp_max r hr_pr (by linarith)])
  have hcost : d * (S + t + 2) ≤ shellTopNat S - p_prev := by
    have hadd : d + t = S := Nat.sub_add_cancel ht_le_S
    have heq : (t + 1) * (t + 1) + d * (S + t + 2) = shellTopNat S + 1 := by rw [htop_succ, ← hadd]; ring
    have hsum_le : p_prev + d * (S + t + 2) ≤ (shellTopNat S - p_prev) + p_prev := by rw [Nat.sub_add_cancel hp_top]; linarith
    linarith
  have htw : (shellTopNat S - p_prev) ^ 40 ≤ (shellTopNat S) ^ 21 → d ^ 20 < S ∧
      ∀ M : ℕ, 1 ≤ M → M ≤ S → S ≤ M ^ 20 →
        t ∈ Finset.Icc (S + 1 - M) S ∧ t * t < p_prev ∧ p_prev < (t + 1) * (t + 1) := fun hgap => by
    have hd20 : d ^ 20 < S := by
      have hcost2 : d * (S + 2) ≤ shellTopNat S - p_prev := (Nat.mul_le_mul_left d (by linarith)).trans hcost
      by_contra hlarge
      have hsq : S ^ 2 ≤ d ^ 40 := by simpa only [← pow_mul] using Nat.pow_le_pow_left (Nat.le_of_not_lt hlarge) 2
      have hgrow : S ^ 19 < (S + 2) ^ 19 := Nat.pow_lt_pow_left (by linarith) (by norm_num)
      have hstrict : (shellTopNat S) ^ 21 < (shellTopNat S) ^ 21 := calc
        (shellTopNat S) ^ 21 = (S ^ 2 * S ^ 19) * (S + 2) ^ 21 := by unfold shellTopNat; rw [mul_pow, ← pow_add]
        _ < (S ^ 2 * (S + 2) ^ 19) * (S + 2) ^ 21 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hgrow (pow_pos (by linarith) 2)) (pow_pos (by linarith) 21)
        _ ≤ (d ^ 40 * (S + 2) ^ 19) * (S + 2) ^ 21 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsq)
        _ = (d * (S + 2)) ^ 40 := by rw [mul_pow, mul_assoc, ← pow_add]
        _ ≤ (shellTopNat S - p_prev) ^ 40 := Nat.pow_le_pow_left hcost2 40
        _ ≤ (shellTopNat S) ^ 21 := hgap
      exact lt_irrefl _ hstrict
    refine ⟨hd20, fun M _hM1 hMS hSM => ?_⟩
    have hd_lt_M : d < M := by
      by_contra hM_le; have := Nat.pow_le_pow_left (Nat.le_of_not_gt hM_le) 20; linarith
    have hadd : d + t = S := Nat.sub_add_cancel ht_le_S
    have hsub := Nat.sub_add_cancel (by linarith : M ≤ S + 1)
    exact ⟨Finset.mem_Icc.mpr ⟨by linarith, ht_le_S⟩, ht_sq_lt, hp_lt_t1⟩
  refine ⟨ht_ge1, ht_le_S, ht_sq_lt, hp_lt_t1, hmax_u, hcost, htw, fun a Δ ha1 _haS hP hL4 => ?_⟩
  obtain ⟨_, _, u, hu_mem, r, hr_lo, hr_hi, hr_pr⟩ :=
    occupied_shell_window_of_one_sided_l4_lt_card (Finset.Icc a S) Δ
      (fun s hs => ⟨ha1.trans (Finset.mem_Icc.mp hs).1, hP s hs⟩) hL4
  have ha_le_t : a ≤ t := (Finset.mem_Icc.mp hu_mem).1.trans (hmax_u u (Finset.mem_Icc.mp hu_mem).2 ⟨r, hr_pr, hr_lo, hr_hi⟩)
  have hs1 : d + t = S := Nat.sub_add_cancel ht_le_S
  have hs2 : (S + 1 - a) + a = S + 1 := Nat.sub_add_cancel (by linarith)
  have hd_lt_card : d < (Finset.Icc a S).card := by rw [Nat.card_Icc a S]; linarith
  exact ⟨hd_lt_card, Nat.pow_lt_pow_left hd_lt_card (by norm_num)⟩

-- ============================================================================
-- SECTION 3: R5-GUARD-L1-L4, DYADIC 4-POINT CONTRACT & MASTER SUMMARY
-- ============================================================================

/-- **`R5-GUARD-L1-L4` (Coherent Short-Window `L⁴` Barrier):**
    On any finite window `W` of cardinality `M ≥ 1` where every shell `s ∈ W` sustains a coherent
    one-sided deficit `Δ s ≤ -(c * shellMargin s)` (`0 ≤ c`), the normalized `L⁴` sum satisfies
    `M * c^4 ≤ ∑_{s ∈ W} (max 0 (-Δ s) / shellMargin s)^4`. Thus whenever `1 ≤ M * c^4`
    (the `θ < 1/3` uncancelled coherent-bin barrier), the `L⁴ < 1` threshold cannot hold. -/
theorem r5_guard_l1_l4_coherent_short_window_barrier (W : Finset ℕ) (Δ : ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (_hW_pos : 1 ≤ W.card) (hI : ∀ s ∈ W, 1 ≤ s)
    (hCoh : ∀ s ∈ W, Δ s ≤ -(c * shellMargin s)) :
    (W.card : ℝ) * c ^ 4 ≤ ∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4 ∧
    (1 ≤ (W.card : ℝ) * c ^ 4 →
      1 ≤ ∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4 ∧
      ¬ (∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4 < 1)) := by
  have hlb : (W.card : ℝ) * c ^ 4 ≤ ∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4 := by
    have hpt : ∀ s ∈ W, c ^ 4 ≤ (max 0 (-(Δ s)) / shellMargin s) ^ 4 := fun s hs => by
      have hms_pos : 0 < shellMargin s := shellMargin_pos (hI s hs)
      have hcm : c * shellMargin s ≤ max 0 (-(Δ s)) := (by linarith [hCoh s hs] : c * shellMargin s ≤ -(Δ s)).trans (le_max_right 0 _)
      exact pow_le_pow_left₀ hc ((le_div_iff₀ hms_pos).mpr hcm) 4
    calc (W.card : ℝ) * c ^ 4 = ∑ _s ∈ W, c ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4 := Finset.sum_le_sum hpt
  exact ⟨hlb, fun h1 => ⟨h1.trans hlb, not_lt_of_ge (h1.trans hlb)⟩⟩

/-- **All-Scale Dyadic 4-Point Zero-Correlation Contract (`S₀ ≥ 33`):**
    On every inclusive dyadic block `Finset.Icc S₀ (2 * S₀)` (`S₀ ≥ 33`), the one-sided
    normalized-deficit fourth moment for EITHER Fejér OR `C¹` Hann is strictly `< 1`. -/
def DyadicFourPointZeroCorrelationContract : Prop :=
  (∀ S₀ : ℕ, 33 ≤ S₀ →
    ∑ s ∈ Finset.Icc S₀ (2 * S₀),
      (max 0 (-(smoothedShellPsiSum s - ((s : ℝ) + 1 / 2))) / shellMargin s) ^ 4 < 1) ∨
  (∀ S₀ : ℕ, 33 ≤ S₀ →
    ∑ s ∈ Finset.Icc S₀ (2 * S₀),
      (max 0 (-(hannShellPsiSum s - ((s : ℝ) + 1 / 2))) / shellMargin s) ^ 4 < 1)

/-- **`R6.3a` (Unconditional Closure of `LegendreConjectureTarget` from `DyadicFourPointZeroCorrelationContract`):** -/
theorem legendreConjectureTarget_of_dyadicFourPointZeroCorrelationContract
    (hContract : DyadicFourPointZeroCorrelationContract) :
    LegendreConjectureTarget ∧
    (∀ {p : ℕ}, p.Prime →
      (∃ q : ℕ, p < q ∧ q < 2 * p ∧ q ≤ p + 4 * Nat.sqrt p + 2 ∧ q.Prime) ∧
      (∀ primes : List ℕ, (∀ r ∈ primes, 2 ≤ r ∧ r ≤ p) →
        nextPrimeGapNat primes p ≤ 4 * Nat.sqrt p + 2 ∧
        nextPrimeNat primes p ≤ p + 4 * Nat.sqrt p + 2)) ∧
    (∀ {g : ℕ}, 3 ≤ g → FirstIncidenceFloor g (((g - 3) / 4 + 1) ^ 2 + 1)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime →
      p₁ ≤ N * N → (N + 1) * (N + 1) ≤ p₂ → ∃ q : ℕ, p₁ < q ∧ q < p₂ ∧ q.Prime) ∧
    (∀ S : ℕ, 33 ≤ S → lcmAnchor (S * S) < lcmAnchor ((S + 1) * (S + 1) - 1)) ∧
    (∀ S₀ : ℕ, 33 ≤ S₀ → ((S₀ : ℝ) + 1 / 2) ^ 2 < (1 / 3 : ℝ) * (S₀ : ℝ) ^ 2 * Real.log (S₀ : ℝ)) := by
  have hLeg : LegendreConjectureTarget := fun S hS1 => by
    by_cases hle32 : S ≤ 32
    · exact legendre_finite_prefix_verified S hS1 hle32
    · have hge33 : 33 ≤ S := Nat.lt_of_not_ge hle32
      have hS_mem : S ∈ Finset.Icc S (2 * S) := Finset.mem_Icc.mpr ⟨le_rfl, by linarith⟩
      rcases hContract with hFej | hHan
      · exact (dyadic_inclusive_one_sided_l4_legendre (by linarith : 1 ≤ S)).1 (hFej S hge33) S hS_mem
      · exact (dyadic_inclusive_one_sided_l4_legendre (by linarith : 1 ≤ S)).2 (hHan S hge33) S hS_mem
  have hlcm : ∀ S : ℕ, 33 ≤ S → lcmAnchor (S * S) < lcmAnchor ((S + 1) * (S + 1) - 1) := fun S hS33 => by
    obtain ⟨p, hp_lo, hp_hi, hp_pr⟩ := hLeg S (by linarith)
    exact (lcmAnchor_strict_jump_of_prime hp_lo hp_hi hp_pr).2
  have hguard24 : ∀ S₀ : ℕ, 33 ≤ S₀ →
      ((S₀ : ℝ) + 1 / 2) ^ 2 < (1 / 3 : ℝ) * (S₀ : ℝ) ^ 2 * Real.log (S₀ : ℝ) := fun S₀ hS₀ =>
    (rh_guard24_dyadic_l2_energy_exceeds_single_shell_margin.2.1 S₀ (by linarith)).1
  exact ⟨hLeg, fun {p} hp => nextPrime_gap_le_four_sqrt_add_two_of_legendre hLeg hp,
    fun {g} hg => firstIncidenceFloor_of_legendre hLeg hg,
    (legendre_iff_firstIncidenceFloor_twoN.2.1.mp hLeg), hlcm, hguard24⟩

/-- **Master Summary (`R6`): One-Sided Normalized-Deficit `L⁴` Bridge (`C¹` Hann, `ShellIndexSlack` & `R5-GUARD-L1-L4`):** -/
theorem legendre_one_sided_fourth_moment_summary :
    (∀ S : ℕ, 1 ≤ S → 0 < shellMargin S ∧
      smoothedShellPsiSum S - smoothedShellThetaSum S ≤ oddPowerCap S ∧
      hannShellPsiSum S - hannShellThetaSum S ≤ oddPowerCap S) ∧
    (∀ {S : ℕ}, 1 ≤ S → -(smoothedShellPsiSum S - ((S : ℝ) + 1 / 2)) < shellMargin S →
      (∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p) ∧
      lcmAnchor (S * S) < lcmAnchor ((S + 1) * (S + 1) - 1)) ∧
    (∀ {S : ℕ}, 1 ≤ S →
      (|hannShellPsiSum S - ((S : ℝ) + 1 / 2)| < shellMargin S ∨
        -(hannShellPsiSum S - ((S : ℝ) + 1 / 2)) < shellMargin S) →
      (∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ Nat.Prime p) ∧
      lcmAnchor (S * S) < lcmAnchor ((S + 1) * (S + 1) - 1)) ∧
    (∀ (I : Finset ℕ) (Δ : ℕ → ℝ),
      (∀ s ∈ I, 1 ≤ s ∧ (-(Δ s) < shellMargin s → ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p)) →
      ∑ s ∈ I, (max 0 (-(Δ s)) / shellMargin s) ^ 4 < 1 →
      ∀ s ∈ I, ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p) ∧
    (∀ (W : Finset ℕ) (Δ : ℕ → ℝ),
      (∀ s ∈ W, 1 ≤ s ∧ (-(Δ s) < shellMargin s → ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p)) →
      ∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4 < (W.card : ℝ) →
      (W.filter (fun s => shellMargin s ≤ -(Δ s))).card < W.card ∧
      ∃ s ∈ W, ∃ p : ℕ, s * s < p ∧ p < (s + 1) * (s + 1) ∧ Nat.Prime p) ∧
    (∀ (W : Finset ℕ) (Δ : ℕ → ℝ) {c : ℝ}, 0 ≤ c → 1 ≤ W.card → (∀ s ∈ W, 1 ≤ s) →
      (∀ s ∈ W, Δ s ≤ -(c * shellMargin s)) →
      (W.card : ℝ) * c ^ 4 ≤ ∑ s ∈ W, (max 0 (-(Δ s)) / shellMargin s) ^ 4) ∧
    (DyadicFourPointZeroCorrelationContract → LegendreConjectureTarget) :=
  ⟨fun _S hS => ⟨shellMargin_pos hS,
      (smoothedShellPsiSum_sub_theta_le_oddPowerCap hS).2.2.2,
      (hannShellPsiSum_sub_theta_le_oddPowerCap hS).2.2.2⟩,
    fun hS hDef => let h := fejer_one_sided_legendre_prime_and_lcmAnchor_jump hS hDef; ⟨h.1, h.2.2.2.2.2⟩,
    fun hS hErr => let h := hann_legendre_prime_and_lcmAnchor_jump hS hErr; ⟨h.1, h.2.2.2.2.2⟩,
    one_sided_l4_criterion,
    fun W Δ hPrem hL4 => let h := occupied_shell_window_of_one_sided_l4_lt_card W Δ hPrem hL4; ⟨h.2.1, h.2.2⟩,
    fun W Δ {_c} hc hW hI hCoh => (r5_guard_l1_l4_coherent_short_window_barrier W Δ hc hW hI hCoh).1,
    fun hC => (legendreConjectureTarget_of_dyadicFourPointZeroCorrelationContract hC).1⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.LegendreOneSidedFourthMomentBridge
