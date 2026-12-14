module

public import RiemannHypothesis.Research.MeromorphicGammaPrimeStepAndTraceBridge
public import RiemannHypothesis.Research.FlattenedDiskAndGaussianComplexGammaAnchorBridge
public import RiemannHypothesis.Research.UniversalEpsteinComplexGammaAnchorBridge
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AnalyticGamorialContinuanceBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.MeromorphicGammaPrimeStepAndTraceBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FlattenedDiskAndGaussianComplexGammaAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalEpsteinComplexGammaAnchorBridge

/-! # Analytic Gamorial Continuance, Parametric `S_W^{(v)}`, Eq. (7) & `GAM-GUARD-1..3`
1. **Decoupled `(w, W)` Axis Continuance** (`gammaAnchorCenter`, `offsetTransport`, `#05` `gammaSamplingRadius`).
2. **Parametric `stageTraceS_param v W R` & `GAM-GUARD-1`** (2-term collapses, zero weight-sum, Euler slope).
3. **Sharp Square-Window Sign Flip vs. Smooth `D_P` & Eq. (7)** (with honest RH gate on signed prefix).
4. **`GAM-GUARD-2` & Astra-Refined `GAM-GUARD-3`** (`jacobiTheta1Gauss`, `1+2i` vs `2+i`, `dirPrefixH` scope). -/

-- ============================================================================
-- SECTION 1: DECOUPLED (w, W) AXIS CONTINUANCE
-- ============================================================================

/-- Complex factorial-continuance center `A(w) = Γ(1 + w)`. -/
noncomputable def gammaAnchorCenter (w : ℂ) : ℂ := Complex.Gamma (1 + w)

theorem gammaAnchorCenter_add_one {w : ℂ} (hw : 1 + w ≠ 0) :
    gammaAnchorCenter (w + 1) = (w + 1) * gammaAnchorCenter w := by
  unfold gammaAnchorCenter
  rw [show (1 : ℂ) + (w + 1) = (1 + w) + 1 by ring, Complex.Gamma_add_one (1 + w) hw]; ring

theorem gammaAnchorCenter_nat (N : ℕ) : gammaAnchorCenter (N : ℂ) = (N.factorial : ℂ) := by
  unfold gammaAnchorCenter; rw [add_comm]; exact Complex.Gamma_nat_eq_factorial N

theorem gammaAnchorCenter_conj (w : ℂ) : gammaAnchorCenter (star w) = star (gammaAnchorCenter w) := by
  unfold gammaAnchorCenter
  change Complex.Gamma (1 + starRingEnd ℂ w) = starRingEnd ℂ (Complex.Gamma (1 + w))
  rw [show (1 : ℂ) + starRingEnd ℂ w = starRingEnd ℂ (1 + w) by simp, Complex.Gamma_conj]

/-- Physical-address offset transport across `w ↦ w + 1`: `u' = u + A(w) - A(w + 1)`. -/
noncomputable def offsetTransport (w u : ℂ) : ℂ := u + gammaAnchorCenter w - gammaAnchorCenter (w + 1)

theorem offsetTransport_spec {w u : ℂ} (hw : 1 + w ≠ 0) :
    offsetTransport w u = u - w * gammaAnchorCenter w ∧
    gammaAnchorCenter (w + 1) + offsetTransport w u = gammaAnchorCenter w + u :=
  ⟨by unfold offsetTransport; rw [gammaAnchorCenter_add_one hw]; ring, by unfold offsetTransport; ring⟩

/-- Bundled decoupled `(w, W)` center continuance, offset transport, and `#05` sampling spine. -/
theorem decoupled_w_W_continuance_and_spine :
    (∀ w : ℂ, 1 + w ≠ 0 → gammaAnchorCenter (w + 1) = (w + 1) * gammaAnchorCenter w) ∧
    (∀ N : ℕ, gammaAnchorCenter (N : ℂ) = (N.factorial : ℂ)) ∧
    (∀ w : ℂ, gammaAnchorCenter (star w) = star (gammaAnchorCenter w)) ∧
    (∀ w u : ℂ, 1 + w ≠ 0 →
      offsetTransport w u = u - w * gammaAnchorCenter w ∧
      gammaAnchorCenter (w + 1) + offsetTransport w u = gammaAnchorCenter w + u) ∧
    (∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ 4 / ((m : ℝ) + 1 / 2) ^ 2 ≤ gammaSamplingRadius m ∧ gammaSamplingRadius m ≤ (m : ℝ) ^ 2 ∧
      gammaSamplingRadius (m + 1) / gammaSamplingRadius m = (1 + 1 / (2 * (m : ℝ))) ^ 4) :=
  ⟨fun _ hw => gammaAnchorCenter_add_one hw, gammaAnchorCenter_nat, gammaAnchorCenter_conj,
    fun _ _ hw => offsetTransport_spec hw,
    fun _ hm => ⟨(gammaSamplingRadius_bounds hm).1, (gammaSamplingRadius_bounds hm).2, gammaSamplingRadius_ratio hm⟩⟩

-- ============================================================================
-- SECTION 2: PARAMETRIC TRACE S_W^{(v)}(R), 2-TERM COLLAPSES & GAM-GUARD-1
-- ============================================================================

private lemma sum_divisors_mul_coprime_local {R : Type*} [AddCommMonoid R]
    {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : Nat.Coprime A B) (g : ℕ → R) :
    ∑ d ∈ (A * B).divisors, g d = ∑ d₁ ∈ A.divisors, ∑ d₂ ∈ B.divisors, g (d₁ * d₂) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2)
    (fun p hp => by rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp; exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hA hB⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp₁ hp₂
      have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm
        (((hAB.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _))
        (((hAB.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right _ _))
      exact Prod.ext hfst (Nat.mul_left_cancel (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp₁.1)) (hfst ▸ heq)))
    (fun d hd => ⟨(Nat.gcd d A, Nat.gcd d B), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d A, hA⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d B, hB⟩⟩, (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hAB).mpr (Nat.mem_divisors.mp hd).1⟩)
    (fun _ _ => rfl)

private lemma sum_divisors_mul_prime_sq_local {R : Type*} [AddCommGroup R]
    {A p : ℕ} (hA : A ≠ 0) (hp : Nat.Prime p) (hpA : ¬ p ∣ A) (g : ℕ → R) :
    ∑ d ∈ (A * p ^ 2).divisors, g d = ∑ d₁ ∈ A.divisors, (g d₁ + g (d₁ * p) + g (d₁ * p ^ 2)) := by
  rw [sum_divisors_mul_coprime_local hA (pow_ne_zero 2 hp.ne_zero) ((hp.coprime_iff_not_dvd.mpr hpA).symm.pow_right 2)]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one]

/-- Parametric imaginary-axis trace `S_W^{(v)}(R)` with weight `primeStepWeight v d`. -/
noncomputable def stageTraceS_param (v : ℤ) (W : ℕ) (R : ℝ) : ℝ :=
  ∑ d ∈ (W ^ 2).divisors, (primeStepWeight v d : ℝ) * baseTraceS1 (R / (d : ℝ))

theorem stageTraceS_param_mul_prime (v : ℤ) {W p : ℕ}
    (hp : Nat.Prime p) (hpW : ¬ p ∣ W) (hW : 1 ≤ W) (R : ℝ) :
    stageTraceS_param v (W * p) R =
      stageTraceS_param v W R + (v - 1 : ℝ) * stageTraceS_param v W (R / (p : ℝ)) -
        (v : ℝ) * stageTraceS_param v W (R / (p : ℝ) ^ 2) := by
  have hpW2 : ¬ p ∣ W ^ 2 := fun h => hpW (hp.dvd_of_dvd_pow h)
  unfold stageTraceS_param; rw [mul_pow, sum_divisors_mul_prime_sq_local (pow_ne_zero 2 (Nat.ne_of_gt hW)) hp hpW2]
  have hsplit : ∀ d₁ ∈ (W ^ 2).divisors,
      (primeStepWeight v d₁ : ℝ) * baseTraceS1 (R / (d₁ : ℝ)) +
      (primeStepWeight v (d₁ * p) : ℝ) * baseTraceS1 (R / ((d₁ * p : ℕ) : ℝ)) +
      (primeStepWeight v (d₁ * p ^ 2) : ℝ) * baseTraceS1 (R / ((d₁ * p ^ 2 : ℕ) : ℝ)) =
      (primeStepWeight v d₁ : ℝ) * baseTraceS1 (R / (d₁ : ℝ)) +
      (v - 1 : ℝ) * ((primeStepWeight v d₁ : ℝ) * baseTraceS1 ((R / (p : ℝ)) / (d₁ : ℝ))) -
      (v : ℝ) * ((primeStepWeight v d₁ : ℝ) * baseTraceS1 ((R / (p : ℝ) ^ 2) / (d₁ : ℝ))) := fun d₁ hd₁ => by
    have hcd : Nat.Coprime d₁ p := (hp.coprime_iff_not_dvd.mpr fun h => hpW2 (dvd_trans h (Nat.mem_divisors.mp hd₁).1)).symm
    rw [primeStepWeight_mul_coprime v hcd, primeStepWeight_mul_coprime v (hcd.pow_right 2),
      primeStepWeight_prime v hp, primeStepWeight_prime_sq v hp]
    push_cast; rw [div_div, div_div, mul_comm (p : ℝ) (d₁ : ℝ), mul_comm ((p : ℝ) ^ 2) (d₁ : ℝ)]; ring
  rw [Finset.sum_congr rfl hsplit]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem stageTraceS_param_v0_two_term_collapse {W p : ℕ} (hp : Nat.Prime p) (hpW : ¬ p ∣ W) (hW : 1 ≤ W) (R : ℝ) :
    stageTraceS_param 0 (W * p) R = stageTraceS_param 0 W R - stageTraceS_param 0 W (R / (p : ℝ)) := by
  rw [stageTraceS_param_mul_prime 0 hp hpW hW R]; norm_num; ring

theorem stageTraceS_param_v1_two_term_collapse {W p : ℕ} (hp : Nat.Prime p) (hpW : ¬ p ∣ W) (hW : 1 ≤ W) (R : ℝ) :
    stageTraceS_param 1 (W * p) R = stageTraceS_param 1 W R - stageTraceS_param 1 W (R / (p : ℝ) ^ 2) := by
  rw [stageTraceS_param_mul_prime 1 hp hpW hW R]; norm_num

theorem stageTraceS_param_neg_one_eq_stageTraceS (W : ℕ) (R : ℝ) : stageTraceS_param (-1) W R = stageTraceS W R := rfl

private lemma sum_primeStepWeight_eq_zero (v : ℤ) {W : ℕ} (hW : 1 < W) :
    ∑ d ∈ (W ^ 2).divisors, primeStepWeight v d = 0 := by
  set p := W.minFac; have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
  have hW2 : W ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hk2 : 2 ≤ (W ^ 2).factorization p := (hp.pow_dvd_iff_le_factorization hW2).mp (pow_dvd_pow_of_dvd (Nat.minFac_dvd W) 2)
  set A := W ^ 2 / p ^ (W ^ 2).factorization p
  have hAW2 : A * p ^ ((W ^ 2).factorization p) = W ^ 2 := mul_comm _ A ▸ Nat.ordProj_mul_ordCompl_eq_self (W ^ 2) p
  have hpA : ¬ p ∣ A := (hp.coprime_iff_not_dvd).mp (Nat.coprime_ordCompl hp hW2)
  rw [← hAW2, sum_divisors_mul_coprime_local (fun h => hW2 (by rw [← hAW2, h, zero_mul]))
    (pow_ne_zero _ hp.ne_zero) ((hp.coprime_iff_not_dvd.mpr hpA).symm.pow_right _)]
  refine Finset.sum_eq_zero fun d₁ hd₁ => ?_
  have hcd : Nat.Coprime d₁ p := (hp.coprime_iff_not_dvd.mpr fun h => hpA (dvd_trans h (Nat.mem_divisors.mp hd₁).1)).symm
  have hpow_sp : (W ^ 2).factorization p + 1 = 3 + ((W ^ 2).factorization p - 2) := by linarith [Nat.sub_add_cancel hk2]
  rw [Nat.sum_divisors_prime_pow hp, hpow_sp, Finset.sum_range_add, add_comm (∑ x ∈ Finset.range 3, _),
    Finset.sum_eq_zero (fun j _ => by
      have hpf : (p ^ (3 + j)).primeFactors = {p} := by rw [Nat.primeFactors_pow p (by positivity), hp.primeFactors]
      have hfac : (p ^ (3 + j)).factorization p = 3 + j := by rw [hp.factorization_pow, Finsupp.single_eq_same]
      have hpj : primeStepWeight v (p ^ (3 + j)) = 0 := by
        simp only [primeStepWeight, pow_ne_zero (3 + j) hp.ne_zero, hpf, Finset.prod_singleton,
          hfac, show 3 + j ≠ 1 by linarith, show 3 + j ≠ 2 by linarith, ↓reduceIte]
      rw [primeStepWeight_mul_coprime v (hcd.pow_right _), hpj, mul_zero]),
    zero_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one, primeStepWeight_mul_coprime v hcd,
    primeStepWeight_mul_coprime v (hcd.pow_right 2), primeStepWeight_prime v hp, primeStepWeight_prime_sq v hp]; ring

private lemma sum_primeStepWeight_div_eq_prod (v : ℤ) :
    ∀ W : ℕ, 1 ≤ W → Squarefree W →
      ∑ d ∈ (W ^ 2).divisors, (primeStepWeight v d : ℝ) / (d : ℝ) =
        ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) * (1 + (v : ℝ) / (p : ℝ)) := by
  intro W; induction W using Nat.strongRecOn with
  | _ W ih =>
    intro hW hsq; rcases eq_or_lt_of_le hW with rfl | hW1; · simp
    set p := W.minFac; have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
    have hpW : p ∣ W := Nat.minFac_dvd W
    have hp2 : ¬ p ^ 2 ∣ W := fun h => hp.ne_one (Nat.isUnit_iff.mp (hsq p (pow_two p ▸ h)))
    set M := W / p; have hMp : M * p = W := Nat.div_mul_cancel hpW
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hMp; linarith
    have hpM : ¬ p ∣ M := fun h => hp2 (by rw [← hMp, pow_two]; exact mul_dvd_mul_right h p)
    have hpM2 : ¬ p ∣ M ^ 2 := fun h => hpM (hp.dvd_of_dvd_pow h)
    rw [← hMp, mul_pow, sum_divisors_mul_prime_sq_local (pow_ne_zero 2 (Nat.ne_of_gt hM1)) hp hpM2]
    have hsplit : ∀ d₁ ∈ (M ^ 2).divisors,
        (primeStepWeight v d₁ : ℝ) / (d₁ : ℝ) + (primeStepWeight v (d₁ * p) : ℝ) / ((d₁ * p : ℕ) : ℝ) +
        (primeStepWeight v (d₁ * p ^ 2) : ℝ) / ((d₁ * p ^ 2 : ℕ) : ℝ) =
        ((primeStepWeight v d₁ : ℝ) / (d₁ : ℝ)) * ((1 - 1 / (p : ℝ)) * (1 + (v : ℝ) / (p : ℝ))) := fun d₁ hd₁ => by
      have hd₁0 : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd₁).ne'
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hcd : Nat.Coprime d₁ p := (hp.coprime_iff_not_dvd.mpr fun h => hpM2 (dvd_trans h (Nat.mem_divisors.mp hd₁).1)).symm
      rw [primeStepWeight_mul_coprime v hcd, primeStepWeight_mul_coprime v (hcd.pow_right 2),
        primeStepWeight_prime v hp, primeStepWeight_prime_sq v hp]; push_cast; field_simp [hd₁0, hp0]; ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul,
      ih M (Nat.div_lt_self (by linarith) hp.one_lt) hM1 (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpW)),
      Nat.primeFactors_mul (Nat.ne_of_gt hM1) hp.ne_zero, hp.primeFactors, Finset.union_comm, Finset.singleton_union,
      Finset.prod_insert (fun h => hpM (Nat.dvd_of_mem_primeFactors h)), mul_comm]

private lemma tendsto_baseTraceS1_div_atTop :
    Tendsto (fun R : ℝ => baseTraceS1 R / R) atTop (𝓝 (Real.pi / 2)) := by
  have hexp : Tendsto (fun R : ℝ => Real.exp (-(2 * Real.pi) * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  have hinv : Tendsto (fun R : ℝ => (1 : ℝ) / (2 * R)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).congr
      fun R => by simp [one_div]
  have hden0 : (1 : ℝ) - 0 ≠ 0 := by norm_num
  have hfrac : Tendsto (fun R : ℝ => (Real.pi / 2) * ((1 + Real.exp (-(2 * Real.pi) * R)) /
      (1 - Real.exp (-(2 * Real.pi) * R))) - 1 / (2 * R)) atTop (𝓝 (Real.pi / 2)) := by
    have ht := (((tendsto_const_nhds (x := (1 : ℝ))).add hexp).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp) hden0).const_mul (Real.pi / 2) |>.sub hinv
    simpa using ht
  refine hfrac.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hexp_pos : 0 < Real.exp (-(Real.pi * R)) := Real.exp_pos _
  have hden1 : Real.exp (Real.pi * R) - Real.exp (-(Real.pi * R)) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_exp.mpr (by linarith [mul_pos Real.pi_pos hR])))
  have hcoth : Real.cosh (Real.pi * R) / Real.sinh (Real.pi * R) =
      (1 + Real.exp (-(2 * Real.pi) * R)) / (1 - Real.exp (-(2 * Real.pi) * R)) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    calc (Real.exp (Real.pi * R) + Real.exp (-(Real.pi * R))) / 2 / ((Real.exp (Real.pi * R) - Real.exp (-(Real.pi * R))) / 2)
        = ((Real.exp (Real.pi * R) + Real.exp (-(Real.pi * R))) * Real.exp (-(Real.pi * R))) /
            ((Real.exp (Real.pi * R) - Real.exp (-(Real.pi * R))) * Real.exp (-(Real.pi * R))) := by field_simp [hexp_pos.ne', hden1]
      _ = _ := by rw [add_mul, sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← Real.exp_add,
            show -(Real.pi * R) + -(Real.pi * R) = -(2 * Real.pi) * R by ring]
  unfold baseTraceS1; rw [hcoth]; field_simp [hR.ne']

/-- **`GAM-GUARD-1`:** For `W > 1`, `∑ a_v(d) = 0` cancels the `-1/2` constant term, and
    on squarefree `W`, `S_W^{(v)}(R) / R → (π/2) ∏_{p∣W} (1 - 1/p)(1 + v/p)`. -/
theorem gam_guard_1_zero_weight_sum_and_asymptotic_slope :
    (∀ v : ℤ, ∀ W : ℕ, 1 < W → ∑ d ∈ (W ^ 2).divisors, primeStepWeight v d = 0) ∧
    (∀ v : ℤ, ∀ W : ℕ, 1 ≤ W → Squarefree W →
      ∑ d ∈ (W ^ 2).divisors, (primeStepWeight v d : ℝ) / (d : ℝ) =
        ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) * (1 + (v : ℝ) / (p : ℝ))) ∧
    (∀ v : ℤ, ∀ W : ℕ, 1 < W → Squarefree W →
      Tendsto (fun R => stageTraceS_param v W R / R) atTop
        (𝓝 ((Real.pi / 2) * ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) * (1 + (v : ℝ) / (p : ℝ))))) := by
  refine ⟨fun v W hW => sum_primeStepWeight_eq_zero v hW,
    fun v W hW hsq => sum_primeStepWeight_div_eq_prod v W hW hsq, fun v W hW hsq => ?_⟩
  rw [show (Real.pi / 2) * ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) * (1 + (v : ℝ) / (p : ℝ)) =
      ∑ d ∈ (W ^ 2).divisors, ((primeStepWeight v d : ℝ) * ((Real.pi / 2) / (d : ℝ))) by
    rw [← sum_primeStepWeight_div_eq_prod v W hW.le hsq, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring]
  have hterm : ∀ d ∈ (W ^ 2).divisors,
      Tendsto (fun R : ℝ => (primeStepWeight v d : ℝ) * (baseTraceS1 (R / (d : ℝ)) / R))
        atTop (𝓝 ((primeStepWeight v d : ℝ) * ((Real.pi / 2) / (d : ℝ)))) := fun d hd => by
    have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    refine (((tendsto_baseTraceS1_div_atTop.comp (tendsto_id.atTop_div_const hd0)).div_const (d : ℝ)).congr' ?_).const_mul _
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp only [Function.comp_def, id_eq]; field_simp [hR.ne', hd0.ne']
  have hfin : ∀ S : Finset ℕ, (∀ d ∈ S, Tendsto (fun R : ℝ => (primeStepWeight v d : ℝ) * (baseTraceS1 (R / (d : ℝ)) / R))
      atTop (𝓝 ((primeStepWeight v d : ℝ) * ((Real.pi / 2) / (d : ℝ))))) →
      Tendsto (fun R : ℝ => ∑ d ∈ S, (primeStepWeight v d : ℝ) * (baseTraceS1 (R / (d : ℝ)) / R)) atTop
        (𝓝 (∑ d ∈ S, (primeStepWeight v d : ℝ) * ((Real.pi / 2) / (d : ℝ)))) := fun S => by
    induction S using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | insert a s ha ih =>
      intro hS; simp only [Finset.sum_insert ha]
      exact (hS a (Finset.mem_insert_self a s)).add (ih fun d hd => hS d (Finset.mem_insert_of_mem hd))
  refine (hfin _ hterm).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
  unfold stageTraceS_param; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring

-- ============================================================================
-- SECTION 3: SHARP SQUARE-WINDOW SIGN FLIP VS. SMOOTH D_P & EQ. (7)
-- ============================================================================

private lemma smoothPart_props {n : ℕ} (hn : n ≠ 0) :
    ∀ {ps : List ℕ}, ps.Nodup → (∀ p ∈ ps, Nat.Prime p) →
      1 ≤ smoothPart ps n ∧ smoothPart ps n ∣ n ∧
      (∀ p ∈ ps, ¬ p ∣ n / smoothPart ps n) ∧ (∀ r : ℕ, Nat.Prime r → r ∣ smoothPart ps n → r ∈ ps)
  | [], _, _ => ⟨by simp [smoothPart, hn], by simp [smoothPart, hn], fun _ h => by simp at h,
      fun r hr hd => by simp [smoothPart, hn] at hd; exact absurd hd hr.ne_one⟩
  | p :: qs, hnodup, hprimes => by
    have hp : Nat.Prime p := hprimes p (by simp)
    obtain ⟨hs1, hsdvd, hndvd, hmem⟩ := smoothPart_props hn (List.nodup_cons.mp hnodup).2 fun r hr => hprimes r (by simp [hr])
    have hsp : smoothPart (p :: qs) n = p ^ n.factorization p * smoothPart qs n := by simp [smoothPart, hn]
    have hcop : Nat.Coprime (p ^ n.factorization p) (smoothPart qs n) :=
      (hp.coprime_iff_not_dvd.mpr fun hd => (List.nodup_cons.mp hnodup).1 (hmem p hp hd)).pow_left _
    have hdvd : smoothPart (p :: qs) n ∣ n := hsp ▸ hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p) hsdvd
    refine ⟨hsp ▸ Nat.mul_pos (pow_pos hp.pos _) hs1, hdvd, fun r hr hrc => ?_, fun r hr hrd => ?_⟩
    · have hmul : smoothPart (p :: qs) n * (n / smoothPart (p :: qs) n) = n := Nat.mul_div_cancel' hdvd
      rcases List.mem_cons.mp hr with rfl | hr_qs
      · have hd_pow : r ^ (n.factorization r + 1) ∣ n := by
          rw [pow_succ]; calc r ^ n.factorization r * r ∣ r ^ n.factorization r * (smoothPart qs n * (n / smoothPart (r :: qs) n)) :=
              mul_dvd_mul_left _ (dvd_mul_of_dvd_right hrc _)
            _ = n := by rw [← mul_assoc, ← hsp, hmul]
        exact Nat.pow_succ_factorization_not_dvd hn hp hd_pow
      · have hquot : p ^ n.factorization p * (n / smoothPart (p :: qs) n) = n / smoothPart qs n := Nat.mul_left_cancel hs1 (by
          calc smoothPart qs n * (p ^ n.factorization p * (n / smoothPart (p :: qs) n)) = smoothPart (p :: qs) n * (n / smoothPart (p :: qs) n) := by rw [hsp]; ring
            _ = n := hmul
            _ = smoothPart qs n * (n / smoothPart qs n) := (Nat.mul_div_cancel' hsdvd).symm)
        exact hndvd r hr_qs (dvd_trans hrc ⟨p ^ n.factorization p, by rw [mul_comm, hquot]⟩)
    · rw [hsp] at hrd; rcases hr.dvd_mul.mp hrd with h1 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)]; simp
      · exact List.mem_cons_of_mem p (hmem r hr h2)

/-- Sharp square-window cofactor dichotomy (`c = 1` or prime `c ≥ q`) and exact Möbius flip. -/
theorem sharpSquareWindow_cofactor_and_moebius_sign_flip
    {ps : List ℕ} {q n : ℕ} (hnodup : ps.Nodup) (hprimes : ∀ p ∈ ps, Nat.Prime p)
    (_hq : 2 ≤ q) (hcover : ∀ p < q, Nat.Prime p → p ∈ ps)
    (hn1 : 1 ≤ n) (hnq : n < q ^ 2) :
    let c := n / smoothPart ps n
    smoothPart ps n * c = n ∧ (c = 1 ∨ (Nat.Prime c ∧ q ≤ c)) ∧
    (ArithmeticFunction.moebius n : ℤ) =
      if c = 1 then ArithmeticFunction.moebius (smoothPart ps n)
      else -(ArithmeticFunction.moebius (smoothPart ps n)) := by
  intro c
  obtain ⟨_, hsdvd, hndvd, hmem⟩ := smoothPart_props (Nat.ne_of_gt hn1) hnodup hprimes
  have hsc : smoothPart ps n * c = n := Nat.mul_div_cancel' hsdvd
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hsc; linarith
  have hcop : Nat.Coprime (smoothPart ps n) c := Nat.coprime_of_dvd fun k hk hks hkc => hndvd k (hmem k hk hks) hkc
  have hc_prime_of : c ≠ 1 → Nat.Prime c := fun hne => by
    by_contra hnp
    have hmin_q : q ≤ c.minFac := by
      by_contra hlt; exact hndvd c.minFac (hcover c.minFac (not_le.mp hlt) (Nat.minFac_prime hne)) (Nat.minFac_dvd c)
    have hq2 : q ^ 2 ≤ c := (Nat.pow_le_pow_left hmin_q 2).trans (Nat.minFac_sq_le_self hc1 hnp)
    have hcn : c ≤ n := Nat.div_le_self n _; linarith
  refine ⟨hsc, ?_, ?_⟩
  · rcases eq_or_ne c 1 with h1 | hne; · exact Or.inl h1
    exact Or.inr ⟨hc_prime_of hne, by by_contra hlt; exact hndvd c (hcover c (not_le.mp hlt) (hc_prime_of hne)) dvd_rfl⟩
  · by_cases hce : c = 1
    · simp only [hce, ↓reduceIte]; conv_lhs => rw [← hsc, hce, mul_one]
    · simp only [hce, ↓reduceIte]
      conv_lhs => rw [← hsc]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime (hc_prime_of hce)]; ring

/-- Smooth missing-prime bias `D_P = (π^2 / 6) ∏_{p ∈ ps} (1 - p^{-2})^2 - 6 / π^2`. -/
noncomputable def tailBiasD (ps : List ℕ) : ℝ :=
  (Real.pi ^ 2 / 6) * (ps.map (fun (p : ℕ) => (1 - 1 / ((p : ℝ) ^ 2)) ^ 2)).prod - 6 / Real.pi ^ 2

theorem tailBiasD_euler_descent_and_pos_decrease :
    (∀ (ps : List ℕ) (q : ℕ), 2 ≤ q → (∀ p ∈ ps, 2 ≤ p) →
      tailBiasD ps - tailBiasD (q :: ps) =
        (tailBiasD ps + 6 / Real.pi ^ 2) * (2 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 4) ∧
      0 < tailBiasD ps - tailBiasD (q :: ps) ∧ 0 < tailBiasD ps + 6 / Real.pi ^ 2) ∧
    (∀ ps : List ℕ, (6 / Real.pi ^ 2) ^ 2 < (ps.map (fun (p : ℕ) => (1 - 1 / ((p : ℝ) ^ 2)) ^ 2)).prod →
      0 < tailBiasD ps) := by
  refine ⟨fun ps q hq hps => ?_, fun ps hprod => ?_⟩
  · have hprod_pos : ∀ ls : List ℕ, (∀ p ∈ ls, 2 ≤ p) → 0 < (ls.map (fun (p : ℕ) => (1 - 1 / ((p : ℝ) ^ 2)) ^ 2)).prod := by
      intro ls; induction ls with
      | nil => intro _; norm_num
      | cons r rs ih =>
        intro hls; have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hls r List.mem_cons_self
        simp only [List.map_cons, List.prod_cons]
        exact mul_pos (sq_pos_of_pos (sub_pos.mpr ((div_lt_one (by nlinarith)).mpr (by nlinarith)))) (ih fun x hx => hls x (List.mem_cons_of_mem r hx))
    have heq : tailBiasD ps - tailBiasD (q :: ps) = (tailBiasD ps + 6 / Real.pi ^ 2) * (2 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 4) := by
      unfold tailBiasD; rw [List.map_cons, List.prod_cons]; ring
    have hadd_pos : 0 < tailBiasD ps + 6 / Real.pi ^ 2 := by
      unfold tailBiasD; rw [sub_add_cancel]; exact mul_pos (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)) (hprod_pos ps hps)
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_fac : 0 < 2 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 4 := by
      rw [show 2 / (q : ℝ) ^ 2 - 1 / (q : ℝ) ^ 4 = (2 * (q : ℝ) ^ 2 - 1) / (q : ℝ) ^ 4 by field_simp [show (q : ℝ) ^ 4 ≠ 0 by positivity]]
      exact div_pos (by nlinarith) (by positivity)
    exact ⟨heq, heq ▸ mul_pos hadd_pos hq_fac, hadd_pos⟩
  · unfold tailBiasD
    have hm := mul_lt_mul_of_pos_left hprod (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num) : 0 < Real.pi ^ 2 / 6)
    have h6 : (Real.pi ^ 2 / 6) * (6 / Real.pi ^ 2) ^ 2 = 6 / Real.pi ^ 2 := by field_simp [Real.pi_ne_zero]
    linarith

private lemma log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.log (1 + u) ∧ u - Real.log (1 + u) ≤ u ^ 2 / 2 := by
  refine ⟨by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)], ?_⟩
  let g : ℝ → ℝ := fun x => x ^ 2 / 2 - (x - Real.log (1 + x))
  have hg_cont : ContinuousOn g (Set.Ici 0) := ((continuous_pow 2).div_const 2).continuousOn.sub
    (continuousOn_id.sub (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      fun x hx => ne_of_gt (by linarith [Set.mem_Ici.mp hx])))
  have hg_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), HasDerivWithinAt g (x ^ 2 / (1 + x)) (interior (Set.Ici 0)) x := fun x hx => by
    have h1x : 1 + x ≠ 0 := by linarith [show 0 ≤ x from interior_subset hx]
    have hlog : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x :=
      (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1x).congr_deriv (by simp)
    exact ((((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)).sub ((hasDerivAt_id x).sub hlog)).congr_deriv
      (by field_simp [h1x]; ring) |>.hasDerivWithinAt
  have hgu := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont hg_deriv
    fun x hx => div_nonneg (sq_nonneg x) (by linarith [Set.mem_Ici.mp (interior_subset hx)])) (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  dsimp only [g] at hgu; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, Real.log_one, sub_self] at hgu; linarith

private lemma tsum_inv_pow_four_tail_le {P : ℕ} (hP : 1 ≤ P) :
    ∑' k : ℕ, (if P < k then ((k : ℝ) ^ 4)⁻¹ else 0) ≤ 1 / (3 * (P : ℝ) ^ 3) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  refine Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity) fun N => ?_
  rcases le_or_gt N (P + 1) with hNP | hPN
  · rw [Finset.sum_eq_zero fun k hk => ite_eq_right_iff.mpr fun h =>
        absurd h (not_lt.mpr (Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp hk) hNP)))]; positivity
  · set M := N - (P + 1)
    rw [(Nat.add_sub_of_le hPN.le).symm, Finset.sum_range_add, Finset.sum_eq_zero fun k hk =>
      ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))), zero_add]
    let a : ℕ → ℝ := fun j => ((P + j : ℕ) : ℝ); let F : ℕ → ℝ := fun j => 1 / (3 * (a j) ^ 3)
    have hstep : ∀ j : ℕ, (if P < P + 1 + j then (((P + 1 + j : ℕ) : ℝ) ^ 4)⁻¹ else 0) ≤ F j - F (j + 1) := fun j => by
      simp only [show P < P + 1 + j by linarith, ↓reduceIte]
      have haj : 0 < a j := Nat.cast_pos.mpr (by linarith); have ha_le : a j ≤ a (j + 1) := by dsimp only [a]; push_cast; linarith
      have hcont : ContinuousOn (fun t : ℝ => (t ^ 4)⁻¹) (Set.uIcc (a j) (a (j + 1))) :=
        ContinuousOn.inv₀ (continuousOn_pow 4) fun t ht => ne_of_gt (pow_pos (lt_of_lt_of_le haj (Set.uIcc_of_le ha_le ▸ ht).1) 4)
      have hic := intervalIntegral.integral_mono_on ha_le (intervalIntegrable_const (μ := volume)) hcont.intervalIntegrable
        fun t ht => inv_anti₀ (pow_pos (lt_of_lt_of_le haj ht.1) 4) (pow_le_pow_left₀ (le_trans haj.le ht.1) ht.2 4)
      rw [intervalIntegral.integral_const, show a (j + 1) - a j = 1 by dsimp only [a]; push_cast; ring, smul_eq_mul, one_mul] at hic
      have hd : ∀ t ∈ Set.uIcc (a j) (a (j + 1)), HasDerivAt (fun x : ℝ => -(3 * x ^ 3)⁻¹) ((t ^ 4)⁻¹) t := fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le haj (Set.uIcc_of_le ha_le ▸ ht).1
        refine (((hasDerivAt_pow 3 t).const_mul 3).inv (by positivity)).neg.congr_deriv ?_; field_simp [ht0.ne']; ring
      rw [show ((P + 1 + j : ℕ) : ℝ) = a (j + 1) by dsimp only [a]; push_cast; ring]
      exact hic.trans_eq ((intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable).trans (by dsimp only [F]; ring))
    have hFM : 0 ≤ F M := by dsimp only [F, a]; positivity
    calc ∑ j ∈ Finset.range M, (if P < P + 1 + j then (((P + 1 + j : ℕ) : ℝ) ^ 4)⁻¹ else 0) ≤ ∑ j ∈ Finset.range M, (F j - F (j + 1)) := Finset.sum_le_sum fun j _ => hstep j
      _ = F 0 - F M := Finset.sum_range_sub' F M
      _ ≤ 1 / (3 * (P : ℝ) ^ 3) := by simp only [F, a, add_zero]; linarith

/-- **Eq. (7) Log/Tail Remainder & Honest RH Boundary:** `0 ≤ u - log(1 + u) ≤ u^2 / 2`,
    `1 / (3 P^3)` missing-prime tail bound, `ζ(4) = π^4 / 90`, and eq. (7) remainder;
    bounding the signed corrected prefix remains the open RH gate. -/
theorem eq7_log_tail_remainder_and_honest_rh_boundary :
    (∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.log (1 + u) ∧ u - Real.log (1 + u) ≤ u ^ 2 / 2) ∧
    (∀ P : ℕ, 1 ≤ P → ∑' k : ℕ, (if P < k then ((k : ℝ) ^ 4)⁻¹ else 0) ≤ 1 / (3 * (P : ℝ) ^ 3)) ∧
    (∑' n : ℕ, (if 1 ≤ n then ((n : ℝ) ^ 4)⁻¹ else 0) = Real.pi ^ 4 / 90 ∧
      riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90) ∧
    (∀ (P : ℕ) (R : ℝ), 1 ≤ P → 0 ≤ R →
      |(R ^ 4 / 2) * ∑' p : ℕ, (if P < p ∧ Nat.Prime p then
          ∑' m : ℕ, (if 1 ≤ m then (((p : ℝ) * (m : ℝ)) ^ 4)⁻¹ else 0) else 0)| ≤
        (Real.pi ^ 4 / 90) * R ^ 4 / (3 * (P : ℝ) ^ 3)) := by
  have heq4 : (fun n : ℕ => if 1 ≤ n then ((n : ℝ) ^ 4)⁻¹ else 0) = fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4 := by
    ext n; rcases eq_or_ne n 0 with rfl | hn <;> simp [Nat.one_le_iff_ne_zero, one_div, *]
  have hz4_tsum : ∑' n : ℕ, (if 1 ≤ n then ((n : ℝ) ^ 4)⁻¹ else 0) = Real.pi ^ 4 / 90 := heq4 ▸ hasSum_zeta_four.tsum_eq
  have hsum4 : Summable (fun n : ℕ => if 1 ≤ n then ((n : ℝ) ^ 4)⁻¹ else 0) := heq4 ▸ hasSum_zeta_four.summable
  refine ⟨fun _ hu => log_one_add_bounds hu, fun _ hP => tsum_inv_pow_four_tail_le hP, ⟨hz4_tsum, riemannZeta_four⟩, fun P R hP hR => ?_⟩
  have hsum_all : Summable (fun p : ℕ => if P < p then ((p : ℝ) ^ 4)⁻¹ else 0) :=
    hsum4.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      fun p => by split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (le_trans hP h1.le) h2; positivity; exact le_rfl]
  have hsum_pr : Summable (fun p : ℕ => if P < p ∧ Nat.Prime p then ((p : ℝ) ^ 4)⁻¹ else 0) :=
    hsum_all.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      fun p => by split_ifs with h1 h2 <;> [exact le_rfl; exact absurd h1.1 h2; positivity; exact le_rfl]
  have houter_eq : ∑' p : ℕ, (if P < p ∧ Nat.Prime p then ∑' m : ℕ, (if 1 ≤ m then (((p : ℝ) * (m : ℝ)) ^ 4)⁻¹ else 0) else 0) =
      (Real.pi ^ 4 / 90) * ∑' p : ℕ, (if P < p ∧ Nat.Prime p then ((p : ℝ) ^ 4)⁻¹ else 0) := by
    rw [show (fun p : ℕ => if P < p ∧ Nat.Prime p then ∑' m : ℕ, (if 1 ≤ m then (((p : ℝ) * (m : ℝ)) ^ 4)⁻¹ else 0) else 0) =
        fun p : ℕ => (Real.pi ^ 4 / 90) * (if P < p ∧ Nat.Prime p then ((p : ℝ) ^ 4)⁻¹ else 0) from funext fun p => by
      split_ifs <;> [ (rw [show (fun m : ℕ => if 1 ≤ m then (((p : ℝ) * (m : ℝ)) ^ 4)⁻¹ else 0) =
        fun m : ℕ => ((p : ℝ) ^ 4)⁻¹ * (if 1 ≤ m then ((m : ℝ) ^ 4)⁻¹ else 0) from funext fun m => by
          split_ifs <;> [rw [mul_pow, mul_inv]; rw [mul_zero]], tsum_mul_left, hz4_tsum, mul_comm]); rw [mul_zero]], tsum_mul_left]
  have hpr_le := (hsum_pr.tsum_le_tsum (fun p => by
    split_ifs with h1 h2 <;> [exact le_rfl; exact absurd h1.1 h2; positivity; exact le_rfl]) hsum_all).trans (tsum_inv_pow_four_tail_le hP)
  rw [abs_of_nonneg (by rw [houter_eq]; positivity), houter_eq]
  have hhalf : (R ^ 4 / 2) * ((Real.pi ^ 4 / 90) * (1 / (3 * (P : ℝ) ^ 3))) ≤ (Real.pi ^ 4 / 90) * R ^ 4 / (3 * (P : ℝ) ^ 3) := by
    have ht : 0 ≤ (Real.pi ^ 4 / 90) * R ^ 4 / (3 * (P : ℝ) ^ 3) := by positivity
    linarith [show (R ^ 4 / 2) * ((Real.pi ^ 4 / 90) * (1 / (3 * (P : ℝ) ^ 3))) = ((Real.pi ^ 4 / 90) * R ^ 4 / (3 * (P : ℝ) ^ 3)) / 2 by ring]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpr_le (by positivity)) (by positivity)).trans hhalf

-- ============================================================================
-- SECTION 4: GAM-GUARD-2 & ASTRA-REFINED GAM-GUARD-3
-- ============================================================================

noncomputable def theta1Term (z : ℂ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * Complex.exp (-(Real.pi : ℂ) * ((k : ℂ) + 1 / 2) ^ 2 + (2 * (k : ℂ) + 1) * Real.pi * Complex.I * z)

/-- 2D directional Jacobi `θ₁(π z; i)` vanishing identically on `ℤ[i]`. -/
noncomputable def jacobiTheta1Gauss (z : ℂ) : ℂ := (-Complex.I) * ∑' k : ℤ, theta1Term z k

private lemma theta1Term_norm (z : ℂ) (k : ℤ) :
    ‖theta1Term z k‖ = Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2 - (2 * (k : ℝ) + 1) * Real.pi * z.im) := by
  unfold theta1Term; rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]; congr 1
  have hre : (-(Real.pi : ℂ) * ((k : ℂ) + 1 / 2) ^ 2 + (2 * (k : ℂ) + 1) * Real.pi * Complex.I * z).re =
      ((((-Real.pi * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ)) +
        ((((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ)) * (Complex.I * z)).re := by
    congr 1; push_cast; ring
  rw [hre, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_mul_re, zero_mul, sub_zero]; ring

private lemma theta1Term_summable (z : ℂ) : Summable (theta1Term z) := by
  have hgeom := summable_geometric_of_lt_one (Real.exp_pos (-Real.pi)).le (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hbranch : ∀ (a : ℝ) (f : ℕ → ℤ), (∀ n : ℕ, (((f n : ℤ) : ℝ) + 1 / 2 + z.im) ^ 2 = ((n : ℝ) + a) ^ 2) →
      Summable (fun n : ℕ => theta1Term z (f n)) := fun a f hf => by
    refine Summable.of_norm_bounded (hgeom.mul_left (Real.exp (Real.pi * (|a| + 1 / 4 + z.im ^ 2)))) fun n => ?_
    rw [theta1Term_norm, show -Real.pi * (((f n : ℤ) : ℝ) + 1 / 2) ^ 2 - (2 * ((f n : ℤ) : ℝ) + 1) * Real.pi * z.im =
        Real.pi * (z.im ^ 2 - ((n : ℝ) + a) ^ 2) by have hfn := hf n; linear_combination -Real.pi * hfn,
      show (Real.exp (-Real.pi)) ^ n = Real.exp (-(n : ℝ) * Real.pi) by rw [← Real.exp_natCast_mul]; congr 1; ring, ← Real.exp_add]
    have hsq : |(n : ℝ) + a| - 1 / 4 ≤ ((n : ℝ) + a) ^ 2 := by
      nlinarith [sq_nonneg (|(n : ℝ) + a| - 1 / 2), abs_mul_abs_self ((n : ℝ) + a)]
    have htri : (n : ℝ) - |a| ≤ |(n : ℝ) + a| := by
      have h1 : |(n : ℝ)| ≤ |(n : ℝ) + a| + |(-a)| := by
        simpa [add_neg_cancel_right] using abs_add_le ((n : ℝ) + a) (-a)
      rw [abs_of_nonneg (Nat.cast_nonneg n), abs_neg] at h1; linarith
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  exact Summable.of_add_one_of_neg_add_one (hbranch (3 / 2 + z.im) (fun n => (n + 1 : ℤ)) fun n => by push_cast; ring)
    (hbranch (1 / 2 - z.im) (fun n => -(n + 1 : ℤ)) fun n => by push_cast; ring)

private lemma neg_one_zpow_flip (k : ℤ) : (-1 : ℂ) ^ (-1 - k) = -((-1 : ℂ) ^ k) := by
  have h1 : (-1 : ℂ) ^ (-1 - k) * (-1 : ℂ) ^ k = -1 := by rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), sub_add_cancel]; norm_num
  have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]; norm_num
  calc (-1 : ℂ) ^ (-1 - k) = (-1 : ℂ) ^ (-1 - k) * ((-1 : ℂ) ^ k) ^ 2 := by rw [hsq, mul_one]
    _ = ((-1 : ℂ) ^ (-1 - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
    _ = -((-1 : ℂ) ^ k) := by rw [h1]; ring

theorem jacobiTheta1Gauss_gaussInt_eq_zero (a b : ℤ) : jacobiTheta1Gauss ((a : ℂ) + (b : ℂ) * Complex.I) = 0 := by
  have hsum0 : ∑' m : ℤ, theta1Term 0 m = 0 := by
    let e : ℤ ≃ ℤ := ⟨fun m => -1 - m, fun m => -1 - m, fun m => by ring, fun m => by ring⟩
    have heq : ∑' m : ℤ, theta1Term 0 m = -(∑' m : ℤ, theta1Term 0 m) := by
      calc ∑' m : ℤ, theta1Term 0 m = ∑' m : ℤ, theta1Term 0 (e m) := (e.tsum_eq _).symm
        _ = ∑' m : ℤ, -(theta1Term 0 m) := tsum_congr fun m => by
            dsimp only [e, theta1Term, Equiv.coe_fn_mk]; rw [neg_one_zpow_flip m,
              show -(Real.pi : ℂ) * ((((-1 - m : ℤ) : ℤ) : ℂ) + 1 / 2) ^ 2 +
                (2 * ((((-1 - m : ℤ) : ℤ) : ℂ)) + 1) * Real.pi * Complex.I * 0 =
              -(Real.pi : ℂ) * ((m : ℂ) + 1 / 2) ^ 2 + (2 * (m : ℂ) + 1) * Real.pi * Complex.I * 0 by push_cast; ring]; ring
        _ = -(∑' m : ℤ, theta1Term 0 m) := tsum_neg
    exact (mul_eq_zero.mp (by linear_combination heq : 2 * (∑' m : ℤ, theta1Term 0 m) = 0)).resolve_left (by norm_num)
  have hshift : ∀ k : ℤ, theta1Term ((a : ℂ) + (b : ℂ) * Complex.I) k =
      ((-1 : ℂ) ^ (-b) * (-1 : ℂ) ^ a * Complex.exp ((Real.pi : ℂ) * (b : ℂ) ^ 2)) * theta1Term 0 (k + b) := fun k => by
    unfold theta1Term
    rw [show -(Real.pi : ℂ) * ((k : ℂ) + 1 / 2) ^ 2 + (2 * (k : ℂ) + 1) * Real.pi * Complex.I * ((a : ℂ) + (b : ℂ) * Complex.I) =
        ((Real.pi : ℂ) * (b : ℂ) ^ 2 + (-(Real.pi : ℂ) * (((k + b : ℤ) : ℂ) + 1 / 2) ^ 2 + (2 * ((k + b : ℤ) : ℂ) + 1) * Real.pi * Complex.I * 0)) +
          (((a : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) + (k * a : ℤ) * (2 * Real.pi * Complex.I)) by push_cast; ring_nf; rw [Complex.I_sq]; ring]
    simp only [Complex.exp_add]
    rw [show Complex.exp ((k * a : ℤ) * (2 * Real.pi * Complex.I)) = 1 from Complex.exp_int_mul_two_pi_mul_I (k * a),
      Complex.exp_intCast_mul, Complex.exp_pi_mul_I, mul_one,
      show (-1 : ℂ) ^ k = (-1 : ℂ) ^ (-b) * (-1 : ℂ) ^ (k + b) by rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show (-b : ℤ) + (k + b) = k by ring]]; ring
  unfold jacobiTheta1Gauss
  rw [tsum_congr hshift, tsum_mul_left, show (∑' k : ℤ, theta1Term 0 (k + b)) = ∑' m : ℤ, theta1Term 0 m from (Equiv.addRight b).tsum_eq (theta1Term 0), hsum0, mul_zero, mul_zero]

theorem jacobiTheta1Gauss_conj (z : ℂ) : jacobiTheta1Gauss (star z) = star (jacobiTheta1Gauss z) := by
  have htsum_star : star (∑' k : ℤ, theta1Term z k) = ∑' k : ℤ, star (theta1Term z k) :=
    ((theta1Term_summable z).hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq.symm
  let e : ℤ ≃ ℤ := ⟨fun k => -1 - k, fun k => -1 - k, fun k => by ring, fun k => by ring⟩
  have hterm : ∀ k : ℤ, theta1Term (star z) (e k) = -(star (theta1Term z k)) := fun k => by
    dsimp only [e, theta1Term, Equiv.coe_fn_mk]; rw [neg_one_zpow_flip k]
    change _ = -(starRingEnd ℂ ((-1 : ℂ) ^ k * Complex.exp _))
    rw [map_mul, map_zpow₀ (starRingEnd ℂ) (-1 : ℂ) k, map_neg, map_one, ← Complex.exp_conj,
      show -(Real.pi : ℂ) * ((((-1 - k : ℤ) : ℂ) + 1 / 2) ^ 2) + (2 * (((-1 - k : ℤ) : ℂ)) + 1) * Real.pi * Complex.I * star z =
        starRingEnd ℂ (-(Real.pi : ℂ) * ((k : ℂ) + 1 / 2) ^ 2 + (2 * (k : ℂ) + 1) * Real.pi * Complex.I * z) by
        simp only [map_add, map_neg, map_mul, map_pow, map_div₀, map_one, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I, ← Complex.star_def]; push_cast; ring]; ring
  unfold jacobiTheta1Gauss
  rw [show ∑' k : ℤ, theta1Term (star z) k = -star (∑' k : ℤ, theta1Term z k) by rw [htsum_star, ← e.tsum_eq (theta1Term (star z)), tsum_congr hterm, tsum_neg]]
  change (-Complex.I) * (-starRingEnd ℂ (∑' k : ℤ, theta1Term z k)) = starRingEnd ℂ ((-Complex.I) * ∑' k : ℤ, theta1Term z k)
  rw [map_mul, map_neg, Complex.conj_I]; ring

private lemma jacobiTheta1Gauss_fourFifths_sub_threeFifths_I_ne_zero :
    jacobiTheta1Gauss ((4 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I) ≠ 0 := by
  let z0 : ℂ := (4 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I
  have hz0_im : z0.im = -(3 / 5 : ℝ) := by simp [z0]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hinv_exp : ∀ x y : ℝ, 0 < y → y ≤ 1 + x → Real.exp (-x) ≤ y⁻¹ := fun x y hy hxy => by
    rw [Real.exp_neg]; exact inv_anti₀ hy (hxy.trans (by linarith [Real.add_one_le_exp x]))
  have hr_lt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : ∑' m : ℕ, Real.exp (-Real.pi) ^ m ≤ 4 / 3 := by
    have hrexp : Real.exp (-Real.pi) ≤ 1 / 4 := (hinv_exp Real.pi 4 (by norm_num) (by linarith)).trans_eq (by norm_num)
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt, ← one_div, div_le_iff₀ (by linarith)]; linarith
  have hsum_z0 := theta1Term_summable z0
  have htail_bd : ∀ (f : ℕ → ℤ) (c : ℝ), Function.Injective f →
      (∀ m : ℕ, ‖theta1Term z0 (f m)‖ ≤ Real.exp c * (Real.exp (-Real.pi)) ^ m) →
      ‖∑' m : ℕ, theta1Term z0 (f m)‖ ≤ Real.exp c * (4 / 3) := fun f c hinj hle => by
    have hsm := hsum_z0.comp_injective hinj
    calc ‖∑' m : ℕ, theta1Term z0 (f m)‖ ≤ ∑' m : ℕ, ‖theta1Term z0 (f m)‖ := norm_tsum_le_tsum_norm hsm.norm
      _ ≤ ∑' m : ℕ, Real.exp c * (Real.exp (-Real.pi)) ^ m := hsm.norm.tsum_le_tsum hle ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _)
      _ = Real.exp c * ∑' m : ℕ, (Real.exp (-Real.pi)) ^ m := tsum_mul_left
      _ ≤ Real.exp c * (4 / 3) := mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
  have hpos_bd : ‖∑' m : ℕ, theta1Term z0 (m + 1 : ℤ)‖ ≤ 80 / 141 := by
    refine (htail_bd (fun m => (m + 1 : ℤ)) (-(9 * Real.pi / 20)) (fun _ _ h => by linarith) fun m => ?_).trans
      (by linarith [hinv_exp (9 * Real.pi / 20) (47 / 20) (by norm_num) (by linarith)])
    rw [theta1Term_norm, hz0_im, show -Real.pi * (((m + 1 : ℤ) : ℝ) + 1 / 2) ^ 2 - (2 * ((m + 1 : ℤ) : ℝ) + 1) * Real.pi * -(3 / 5) =
        -(Real.pi * ((m : ℝ) ^ 2 + 9 / 5 * (m : ℝ) + 9 / 20)) by push_cast; ring,
      show (Real.exp (-Real.pi)) ^ m = Real.exp (-(m : ℝ) * Real.pi) by rw [← Real.exp_natCast_mul]; congr 1; ring, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (m : ℝ), Real.pi_pos, show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
  have hneg_bd : ‖∑' m : ℕ, theta1Term z0 (-(m + 2 : ℤ))‖ ≤ 16 / 93 := by
    refine (htail_bd (fun m => -(m + 2 : ℤ)) (-(9 * Real.pi / 4)) (fun _ _ h => by linarith) fun m => ?_).trans
      (by linarith [hinv_exp (9 * Real.pi / 4) (31 / 4) (by norm_num) (by linarith)])
    rw [theta1Term_norm, hz0_im]; push_cast
    rw [show -Real.pi * (-((m : ℝ) + 2) + 1 / 2) ^ 2 - (2 * -((m : ℝ) + 2) + 1) * Real.pi * -(3 / 5) =
        -(Real.pi * ((m : ℝ) ^ 2 + 21 / 5 * (m : ℝ) + 81 / 20)) by ring,
      show (Real.exp (-Real.pi)) ^ m = Real.exp (-(m : ℝ) * Real.pi) by rw [← Real.exp_natCast_mul]; congr 1; ring, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (m : ℝ), Real.pi_pos, show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
  have h0_norm : 41 / 20 ≤ ‖theta1Term z0 0‖ := by
    rw [theta1Term_norm, hz0_im]; simp only [Int.cast_zero]
    rw [show -Real.pi * ((0 : ℝ) + 1 / 2) ^ 2 - (2 * (0 : ℝ) + 1) * Real.pi * -(3 / 5) = 7 * Real.pi / 20 by ring]
    linarith [Real.add_one_le_exp (7 * Real.pi / 20)]
  have hm1_norm : ‖theta1Term z0 (-1 : ℤ)‖ ≤ 1 / 3 := by
    rw [theta1Term_norm, hz0_im, show -Real.pi * (((-1 : ℤ) : ℝ) + 1 / 2) ^ 2 - (2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi * -(3 / 5) = -(17 * Real.pi / 20) by norm_num; ring]
    linarith [hinv_exp (17 * Real.pi / 20) 3 (by norm_num) (by linarith)]
  have hpos : Summable (fun n : ℕ => theta1Term z0 (n + 1 : ℤ)) :=
    hsum_z0.comp_injective fun (a b : ℕ) (h : (a + 1 : ℤ) = (b + 1 : ℤ)) => Nat.cast_injective (add_right_cancel h)
  have hneg : Summable (fun n : ℕ => theta1Term z0 (-(n + 1 : ℤ))) :=
    hsum_z0.comp_injective fun (a b : ℕ) (h : -(a + 1 : ℤ) = -(b + 1 : ℤ)) => Nat.cast_injective (add_right_cancel (neg_inj.mp h))
  have hsplit : ∑' k : ℤ, theta1Term z0 k = (∑' m : ℕ, theta1Term z0 (m + 1 : ℤ)) + theta1Term z0 0 +
      (theta1Term z0 (-1 : ℤ) + ∑' m : ℕ, theta1Term z0 (-(m + 2 : ℤ))) := by
    rw [tsum_of_add_one_of_neg_add_one hpos hneg, hneg.tsum_eq_zero_add]; simp only [Nat.cast_zero, zero_add]
    exact congrArg (fun t => _ + t) (congrArg (fun s => theta1Term z0 (-1 : ℤ) + s) (tsum_congr fun m => congrArg (theta1Term z0) (by push_cast; ring)))
  have hsum_ne : ∑' k : ℤ, theta1Term z0 k ≠ 0 := fun hzero => by
    rw [hsplit] at hzero
    have h0eq : theta1Term z0 0 = -((∑' m : ℕ, theta1Term z0 (m + 1 : ℤ)) + (theta1Term z0 (-1 : ℤ) + ∑' m : ℕ, theta1Term z0 (-(m + 2 : ℤ)))) := by linear_combination hzero
    have hup : ‖theta1Term z0 0‖ ≤ 80 / 141 + (1 / 3 + 16 / 93) := by
      rw [h0eq, norm_neg]; exact (norm_add_le _ _).trans (add_le_add hpos_bd ((norm_add_le _ _).trans (add_le_add hm1_norm hneg_bd)))
    linarith
  unfold jacobiTheta1Gauss; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hsum_ne

/-- **`GAM-GUARD-2`:** Off-axis rotation `i R / (1 + 2i) = ((2 + i) R) / 5`, norm-only
    collapse of Run 1's `gaussLatticeTheta`, and 2D directional `jacobiTheta1Gauss`
    discrimination between `1 + 2i` (canceled at `z / (1 + 2i) = 1`) and `2 + i` (`4/5 - 3/5 i`). -/
theorem gam_guard_2_off_axis_rotation_and_directional_theta :
    (∀ R : ℝ, Complex.I * (R : ℂ) / (1 + 2 * Complex.I) = ((2 + Complex.I) * (R : ℂ)) / 5) ∧
    (∀ A : ℂ, Complex.normSq (1 + 2 * Complex.I) = 5 ∧ Complex.normSq (2 + Complex.I) = 5 ∧
      Complex.normSq (1 - 2 * Complex.I) = 5 ∧
      gaussLatticeTheta (A / (Complex.normSq (1 + 2 * Complex.I) : ℂ)) =
        gaussLatticeTheta (A / (Complex.normSq (2 + Complex.I) : ℂ)) ∧
      gaussLatticeTheta (A / (Complex.normSq (1 + 2 * Complex.I) : ℂ)) =
        gaussLatticeTheta (A / (Complex.normSq (1 - 2 * Complex.I) : ℂ))) ∧
    ((1 + 2 * Complex.I) / (1 + 2 * Complex.I) = 1 ∧
      jacobiTheta1Gauss ((1 + 2 * Complex.I) / (1 + 2 * Complex.I)) = 0) ∧
    ((2 + Complex.I) / (1 + 2 * Complex.I) = (4 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I ∧
      jacobiTheta1Gauss ((2 + Complex.I) / (1 + 2 * Complex.I)) ≠ 0) := by
  have h12_ne : (1 : ℂ) + 2 * Complex.I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
  have hdiv1 : (1 + 2 * Complex.I) / (1 + 2 * Complex.I) = 1 := div_self h12_ne
  have hdiv2 : (2 + Complex.I) / (1 + 2 * Complex.I) = (4 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I := by
    rw [div_eq_iff h12_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hns1 : Complex.normSq (1 + 2 * Complex.I) = 5 := by simp [Complex.normSq_apply]; norm_num
  have hns2 : Complex.normSq (2 + Complex.I) = 5 := by simp [Complex.normSq_apply]; norm_num
  have hns3 : Complex.normSq (1 - 2 * Complex.I) = 5 := by simp [Complex.normSq_apply]; norm_num
  refine ⟨fun R => by rw [div_eq_iff h12_ne]; ring_nf; rw [Complex.I_sq]; ring,
    fun A => ⟨hns1, hns2, hns3, by rw [hns1, hns2], by rw [hns1, hns3]⟩,
    ⟨hdiv1, by rw [hdiv1]; simpa using jacobiTheta1Gauss_gaussInt_eq_zero 1 0⟩,
    ⟨hdiv2, by rw [hdiv2]; exact jacobiTheta1Gauss_fourFifths_sub_threeFifths_I_ne_zero⟩⟩

/-- Directional prime-ratio factor (`π` at `z = 0`, `θ₁(z) / θ₁(z / π)` away from `0`). -/
noncomputable def dirPrimeRatio (π z : ℂ) : ℂ := if z = 0 then π else jacobiTheta1Gauss z / jacobiTheta1Gauss (z / π)

/-- Finite directional prime-prefix product `H_S(z)`. -/
noncomputable def dirPrefixH (S : Finset ℂ) (z : ℂ) : ℂ := ∏ π ∈ S, dirPrimeRatio π z

private lemma dirPrimeRatio_conj (π z : ℂ) : dirPrimeRatio (star π) (star z) = star (dirPrimeRatio π z) := by
  by_cases hz : z = 0
  · subst hz; simp [dirPrimeRatio]
  · have hsz : star z ≠ 0 := star_ne_zero.mpr hz
    simp only [dirPrimeRatio, hz, hsz, ↓reduceIte]
    change jacobiTheta1Gauss (star z) / jacobiTheta1Gauss (starRingEnd ℂ z / starRingEnd ℂ π) =
      starRingEnd ℂ (jacobiTheta1Gauss z / jacobiTheta1Gauss (z / π))
    rw [← map_div₀ (starRingEnd ℂ) z π, jacobiTheta1Gauss_conj,
      show starRingEnd ℂ (z / π) = star (z / π) by rfl, jacobiTheta1Gauss_conj, map_div₀ (starRingEnd ℂ)]; rfl

/-- **`GAM-GUARD-3` (Astra Refinement):** All finite directional prefixes `S` obey
    conjugate-prefix duality `H_{S̄}(A(w̄) + ū) = star (H_S(A(w) + u))`; same-prefix Schwarz
    reflection holds when `S̄ = S`, and fails explicitly for `S = {1 + i}` at `w = 0, u = -1`. -/
theorem gam_guard_3_schwarz_conjugation_scope_and_one_add_I_counterexample :
    (∀ (S : Finset ℂ) (w u : ℂ),
      dirPrefixH (S.image star) (gammaAnchorCenter (star w) + star u) =
        star (dirPrefixH S (gammaAnchorCenter w + u))) ∧
    (∀ (S : Finset ℂ), S.image star = S → ∀ w u : ℂ,
      dirPrefixH S (gammaAnchorCenter (star w) + star u) =
        star (dirPrefixH S (gammaAnchorCenter w + u))) ∧
    (gammaAnchorCenter 0 = 1 ∧
      dirPrefixH ({1 + Complex.I} : Finset ℂ) 0 = 1 + Complex.I ∧
      dirPrefixH ({1 + Complex.I} : Finset ℂ) (gammaAnchorCenter (star 0) + star (-1)) ≠
        star (dirPrefixH ({1 + Complex.I} : Finset ℂ) (gammaAnchorCenter 0 + (-1)))) := by
  have hdual : ∀ (S : Finset ℂ) (z : ℂ), dirPrefixH (S.image star) (star z) = star (dirPrefixH S z) := fun S z => by
    unfold dirPrefixH; rw [Finset.prod_image (fun x _ y _ h => star_injective h)]
    change ∏ π ∈ S, dirPrimeRatio (star π) (star z) = starRingEnd ℂ (∏ π ∈ S, dirPrimeRatio π z)
    rw [map_prod (starRingEnd ℂ)]; exact Finset.prod_congr rfl fun π _ => dirPrimeRatio_conj π z
  have hgam0 : gammaAnchorCenter 0 = 1 := by simpa using gammaAnchorCenter_nat 0
  have hS0 : dirPrefixH ({1 + Complex.I} : Finset ℂ) 0 = 1 + Complex.I := by simp [dirPrefixH, dirPrimeRatio]
  refine ⟨fun S w u => by rw [gammaAnchorCenter_conj w, ← star_add]; exact hdual S _,
    fun S hS w u => by nth_rw 1 [← hS]; rw [gammaAnchorCenter_conj w, ← star_add]; exact hdual S _,
    hgam0, hS0, ?_⟩
  rw [show gammaAnchorCenter (star (0 : ℂ)) + star (-1 : ℂ) = 0 by rw [star_zero, hgam0, star_neg, star_one]; ring,
    show gammaAnchorCenter (0 : ℂ) + (-1 : ℂ) = 0 by rw [hgam0]; ring, hS0]
  intro heq; have him := congrArg Complex.im heq
  change (1 + Complex.I).im = (starRingEnd ℂ (1 + Complex.I)).im at him; simp at him; norm_num at him

end

end ExactFlickerTheorem.RiemannHypothesis.Research.AnalyticGamorialContinuanceBridge