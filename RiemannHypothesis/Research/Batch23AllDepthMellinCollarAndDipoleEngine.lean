module

public import RiemannHypothesis.Research.Batch23MellinCollarAndTonelliPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Batch23AllDepthMellinCollarAndDipoleEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveDepthStirlingAndKernelPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveDepthDebitScalingEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveTonelliMellinPoleAndOrder4Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExMonotoneCollarContinuationAndAbelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.AllEvenOrderSiegelCertAndNormalizedCollarEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.Batch23MellinCollarAndTonelliPrelims

@[expose] public section

/-!
# `GRH60c` — Batch 21–23 All-Depth Mellin Collar, `#010`/`#013` Dipole Conservation, Order-8 Gate & Split-`t` Tonelli

Formalizes the Batch 21–23 Pillar 1 analytic closures atop `Batch23MellinCollarAndTonelliPrelims`:
1. **`reindexedCollar_zeroOrdinary_and_universalNegativePole`:**
   - Reindexed normalized one-sided collar
     `C_{A,k}(σ) = c_σ - (P(2σ) / P(2)) * T_{o,k}(σ - 1/2) + T_{A,k}(σ - 1/2)`;
   - Exact vanishing `C_{o,k}(σ) = 0` for the ordinary operator (`P ≡ 1`);
   - **Strict pole negativity `c_σ < 0` for ALL `σ ∈ (1/2, 1)`** across BOTH every nonempty
     finite Pven wheel `∏_{p ∈ W} (1 - p^{-s})` and complete PrimeEX `1 / ζ(s)` (`ζ(2) < ζ(2σ)`).
2. **`batch23_allDepth_collar_negativity_and_order8_cert`:**
   - Exact inverse-kernel bound `f_j(y) ≤ (2^{j+1} y)^{-1}` (`∀ j : ℕ, y > 0`) and one-sided collar
     integral bound `I_k(α, y) ≤ ((1 - α) * 2^{k+1} * y)^{-1}`;
   - Universal Batch 23 geometric collar bound `C_{A,k}(σ) ≤ c_σ + K_A / ((1 - α) * 2^k)` (`α = σ - 1/2`)
     forcing strict negativity `C_{A,k}(σ) < 0` for **ALL integers `k ≥ k₀`** once `K_A < (-c_σ) * (1 - α) * 2^{k₀}`;
   - Batch 23 **Order-8 (`K = 4`)** champion `D = 1,500,000,000,922,987` (`h = 2,953,640`)
     `Order2KRectCert 4` instantiation + `orderFourContinuumGate → GRH48a` (`√π < 2 ∧ 2 < exp 1`).
3. **`anchored_waveBlock_dipole_conservation_010_013`:**
   - `#010`/`#013` wave-block dipole conservation for arbitrary `(D, W, t)` (`A = Nat.lcm D W`):
     `∑_{r < A} (t A + r) χ(t A + r) = (A / D) ∑_{r < D} r χ(r) = -(A / D) D h(-D)`,
     plus automatic period-zero discharge from `IsRealCharLift D χ χZ` + `χ.Odd`.
4. **`batch21_splitT_twoSided_adaptiveTonelli_commonOrder`:**
   - For `c > 1/4`, `0 < δ < 4c - 1`, `t_split = exp(δ T)`, proves `(1 + δ) T < 2 (k + 1)` (`k = ⌈c log D⌉`),
     `[0, t_split]` matching `B_{A,k+1}` / `D^{ψ(c)} / √(log D)`, super-polynomial `exp(-exp(δ T))` decay on
     `[t_split, ∞)`, and common two-sided order `ψ(c) = -1/4 + c (1 - log(4c)) < 0`.
-/

-- ============================================================================
-- SECTION 1: REINDEXED COLLAR, ZERO ORDINARY COLLAR & UNIVERSAL `c_σ < 0`
-- ============================================================================

/-- **Reindexed Normalized One-Sided Collar, Zero Ordinary Collar & Universal `c_σ < 0` (`GRH60c.1`):** -/
theorem reindexedCollar_zeroOrdinary_and_universalNegativePole :
    (∀ (k : ℕ) (x L σ : ℝ) (a_o : ℕ → ℝ),
      reindexedNormCollar k x L 1 1 σ a_o a_o = 0) ∧
    (∀ (W : Finset ℕ), W.Nonempty → (∀ p ∈ W, 2 ≤ p) →
      ∀ {σ : ℝ}, 1 / 2 < σ → σ < 1 →
      0 < wheelPoleMult W (2 * σ) ∧
      wheelPoleMult W (2 * σ) < wheelPoleMult W 2 ∧
      collarPoleCoeff (wheelPoleMult W 2) (wheelPoleMult W (2 * σ)) σ < 0) ∧
    (∀ {σ : ℝ}, 1 / 2 < σ → σ < 1 →
      0 < primeExPoleMult (2 * σ) ∧
      primeExPoleMult (2 * σ) < primeExPoleMult 2 ∧
      collarPoleCoeff (primeExPoleMult 2) (primeExPoleMult (2 * σ)) σ < 0) ∧
    (∀ (k b : ℕ), 1 ≤ b → ∀ {α y : ℝ}, 0 < y → α < 1 / 2 →
      (∫ t in Set.Ioc (0 : ℝ) (2 * Real.log (b : ℝ)), Real.exp (α * t) * normScalarF k (y * Real.exp t)) =
        oneSidedCollarInt k α y - ((b : ℝ) ^ (2 * α)) * oneSidedCollarInt k α ((b : ℝ) ^ 2 * y)) ∧
    (∀ (b : ℕ), 1 ≤ b → ∀ (σ : ℝ),
      ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ (2 * σ)) * (b : ℝ) ^ (2 * (σ - 1 / 2)) =
        (ArithmeticFunction.moebius b : ℝ) / (b : ℝ)) := by
  refine ⟨fun k x L σ a_o => ?_, fun W hWne hW2 {σ} hσ0 hσ1 => ?_, fun {σ} hσ0 hσ1 => ?_,
    normalized_oneSided_collar_series_and_clipped_moebius_identity.2.2.1,
    normalized_oneSided_collar_series_and_clipped_moebius_identity.2.2.2.1⟩
  · simp [reindexedNormCollar, collarPoleCoeff]
  · have hpos_sig : ∀ p ∈ W, 0 < 1 - (p : ℝ) ^ (-(2 * σ)) := fun p hp => by
      have hp2 := hW2 p hp
      have h1p : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by lia : 1 < p)
      have hlt : (p : ℝ) ^ (-(2 * σ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1p (by linarith)
      linarith
    have hlt_pow : ∀ p ∈ W, 1 - (p : ℝ) ^ (-(2 * σ)) < 1 - (p : ℝ) ^ (-(2 : ℝ)) := fun p hp => by
      have hp2 := hW2 p hp
      have h1p : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by lia : 1 < p)
      have hlt := Real.rpow_lt_rpow_of_exponent_lt h1p (by linarith : -(2 : ℝ) < -(2 * σ))
      linarith
    have hP_pos : 0 < wheelPoleMult W (2 * σ) := Finset.prod_pos hpos_sig
    have hP_lt : wheelPoleMult W (2 * σ) < wheelPoleMult W 2 :=
      finset_prod_lt_prod_of_nonempty hWne hpos_sig hlt_pow
    have hP2_pos : 0 < wheelPoleMult W 2 := lt_trans hP_pos hP_lt
    have hden_pos : 0 < (1 - σ) * wheelPoleMult W 2 := mul_pos (by linarith) hP2_pos
    exact ⟨hP_pos, hP_lt, div_neg_of_neg_of_pos (by linarith) hden_pos⟩
  · have hz_sig := zeta_real_eq_tsum (by linarith : 1 < 2 * σ)
    have hz_2 := zeta_real_eq_tsum (by norm_num : (1 : ℝ) < 2)
    have hs_sig := summable_one_div_succ_rpow (by linarith : 1 < 2 * σ)
    have hs_2 := summable_one_div_succ_rpow (by norm_num : (1 : ℝ) < 2)
    have hZ_lt : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) <
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ)) := by
      have hsp_2 := (hs_2.sum_add_tsum_nat_add 2).symm
      have hsp_sig := (hs_sig.sum_add_tsum_nat_add 2).symm
      have hpref_2 : ∑ n ∈ Finset.range 2, ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) = 1 + (2 : ℝ) ^ (-(2 : ℝ)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
      have hpref_sig : ∑ n ∈ Finset.range 2, ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ)) = 1 + (2 : ℝ) ^ (-(2 * σ)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
      have h1_lt : (2 : ℝ) ^ (-(2 : ℝ)) < (2 : ℝ) ^ (-(2 * σ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -(2 : ℝ) < -(2 * σ))
      have htail_le : (∑' k : ℕ, ((k + 2 + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) ≤
          ∑' k : ℕ, ((k + 2 + 1 : ℕ) : ℝ) ^ (-(2 * σ)) := by
        refine ((summable_nat_add_iff 2).mpr hs_2).tsum_le_tsum (fun k => ?_)
          ((summable_nat_add_iff 2).mpr hs_sig)
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by lia : 1 ≤ k + 2 + 1)) (by linarith)
      linarith
    have hZ2_pos : 0 < ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := lt_trans zero_lt_one hz_2.2.1
    have hZsig_pos : 0 < ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ)) := lt_trans hZ2_pos hZ_lt
    have hP_pos : 0 < primeExPoleMult (2 * σ) := by
      unfold primeExPoleMult; rw [hz_sig.2.2]; positivity
    have hP_lt : primeExPoleMult (2 * σ) < primeExPoleMult 2 := by
      unfold primeExPoleMult
      rw [hz_sig.2.2, hz_2.2.2]
      exact (inv_lt_inv₀ hZsig_pos hZ2_pos).mpr hZ_lt
    have hP2_pos : 0 < primeExPoleMult 2 := lt_trans hP_pos hP_lt
    have hden_pos : 0 < (1 - σ) * primeExPoleMult 2 := mul_pos (by linarith) hP2_pos
    exact ⟨hP_pos, hP_lt, div_neg_of_neg_of_pos (by linarith) hden_pos⟩

-- ============================================================================
-- SECTION 2: BATCH 23 ALL-DEPTH COLLAR NEGATIVITY, ORDER-8 & `GRH48a` GATE
-- ============================================================================

/-- Batch 23 Order-8 (`K = 4`) verified champion certificate `D = 1,500,000,000,922,987`, `h = 2,953,640`. -/
def batch23Order8ChampCert : Order2KRectCert 4 where
  D := 1500000000922987
  h_D := 2953640
  mesh := 8192
  scale := 2 ^ 84
  xlo := 162231
  lowers := fun j => match j.1 with
    | 0 => 13969137404453166470186360780
    | 1 => 2553957507004530491893718041694
    | 2 => 94857764145371361497069091462082
    | 3 => 1506592928158901002793763058784101
    | _ => 13636595007655229924559246851605564

/-- **Batch 23 All-Depth Geometric Collar Negativity (`∀ k ≥ k₀`), Order-8 Champion & `GRH48a` Gate (`GRH60c.2`):** -/
theorem batch23_allDepth_collar_negativity_and_order8_cert :
    (∀ (j : ℕ) {y : ℝ}, 0 < y → normScalarF j y ≤ 1 / ((2 : ℝ) ^ (j + 1) * y)) ∧
    (∀ (k : ℕ) {α y : ℝ}, 0 < y → α < 1 →
      0 ≤ oneSidedCollarInt k α y ∧ oneSidedCollarInt k α y ≤ 1 / ((1 - α) * (2 : ℝ) ^ (k + 1) * y)) ∧
    (∀ (k : ℕ) {x L P2 P2sig σ : ℝ} {a_o a_A : ℕ → ℝ},
      0 < x → 0 < L → 0 < P2 → 0 ≤ P2sig → 1 / 2 < σ → σ < 1 →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ a_o n) →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ a_A n ∧ a_A n ≤ (n.divisors.card : ℝ)) →
      reindexedNormCollar k x L P2 P2sig σ a_o a_A ≤
        collarPoleCoeff P2 P2sig σ + collarEnvelopeK x L P2 / ((1 - (σ - 1 / 2)) * (2 : ℝ) ^ k)) ∧
    (∀ (k₀ : ℕ) {x L P2 P2sig σ : ℝ} {a_o a_A : ℕ → ℝ},
      0 < x → 0 < L → 0 < P2 → 0 ≤ P2sig → 1 / 2 < σ → σ < 1 →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ a_o n) →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ a_A n ∧ a_A n ≤ (n.divisors.card : ℝ)) →
      collarEnvelopeK x L P2 < (-collarPoleCoeff P2 P2sig σ) * (1 - (σ - 1 / 2)) * (2 : ℝ) ^ k₀ →
      ∀ k : ℕ, k₀ ≤ k → reindexedNormCollar k x L P2 P2sig σ a_o a_A < 0) ∧
    (2 ≤ batch23Order8ChampCert.D ∧ 1 ≤ batch23Order8ChampCert.mesh ∧ 0 < batch23Order8ChampCert.scale ∧
      (∀ j : Fin 5, 0 < batch23Order8ChampCert.lowers j) ∧
      (let S : ℕ := 2 ^ 84
       let h : ℕ := 2953640
       let mult : ℕ := 170238368467053230345793881400
       let tail : ℕ := 3309299696710894
       (2 * h * (2 ^ 0) * S ^ 2 - mult * (2 ^ 0) * (12981243076286926902717164669 + tail)) / S =
         batch23Order8ChampCert.lowers 0 ∧
       (2 * h * (2 ^ 2) * S ^ 2 - mult * (2 ^ 2) * (12910283877228181118712983284 + tail)) / S =
         batch23Order8ChampCert.lowers 1 ∧
       (2 * h * (2 ^ 4) * S ^ 2 - mult * (2 ^ 4) * (12309210097574376760936744061 + tail)) / S =
         batch23Order8ChampCert.lowers 2 ∧
       (2 * h * (2 ^ 6) * S ^ 2 - mult * (2 ^ 6) * (10308111429710314373813753036 + tail)) / S =
         batch23Order8ChampCert.lowers 3 ∧
       (2 * h * (2 ^ 8) * S ^ 2 - mult * (2 ^ 8) * (6930422722830140630039611870 + tail)) / S =
         batch23Order8ChampCert.lowers 4 ∧
       (-5806006539769086444461863 : ℤ) < 0 ∧
       (0 : ℤ) < 1297000787056665205225893852) ∧
      (∀ {D : ℕ} [NeZero D], batch23Order8ChampCert.D = D →
        ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
        χ.IsPrimitive → χ.Odd → χ⁻¹ = χ → χ.rootNumber = 1 → IsRealCharLift D χ χZ →
        ∀ {wD : ℝ}, 0 < wD → 0 < (DirichletCharacter.LFunction χ 1).re →
        let h_D := epsteinClassNumberH D wD χZ
        batch23Order8ChampCert.IsSound h_D wD χZ →
        (∀ j : ℕ, 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) ∧
        (∀ s : ℝ, (1 / 2 : ℝ) ≤ s → s ≤ 1 → DirichletCharacter.LFunction χ (s : ℂ) ≠ 0))) ∧
    ((Real.sqrt Real.pi < 2 ∧ 2 < Real.exp 1) ∧
      ∀ {D : ℕ} [NeZero D], 2 ≤ D →
      ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
        χ.IsPrimitive → χ.Odd → χ⁻¹ = χ → χ.rootNumber = 1 → IsRealCharLift D χ χZ →
        ∀ {wD : ℝ}, 0 < wD → 0 < (DirichletCharacter.LFunction χ 1).re →
        ∀ {K L root : ℕ}, 0 < L → 0 < root →
        (L : ℝ) ≤ (DirichletCharacter.LFunction χ 1).re →
        (root : ℝ) ≤ Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) →
        orderFourContinuumGate K L root →
        let h_D := epsteinClassNumberH D wD χZ
        0 < exactFlickerMD D h_D wD χZ 1 →
        (∀ j ∈ Finset.range (K + 1), 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) →
        ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
          0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) := by
  have hcol_ub : ∀ (k : ℕ) {x L P2 P2sig σ : ℝ} {a_o a_A : ℕ → ℝ},
      0 < x → 0 < L → 0 < P2 → 0 ≤ P2sig → 1 / 2 < σ → σ < 1 →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ a_o n) →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ a_A n ∧ a_A n ≤ (n.divisors.card : ℝ)) →
      reindexedNormCollar k x L P2 P2sig σ a_o a_A ≤
        collarPoleCoeff P2 P2sig σ + collarEnvelopeK x L P2 / ((1 - (σ - 1 / 2)) * (2 : ℝ) ^ k) := by
    intro k x L P2 P2sig σ a_o a_A hx hL hP2 hP2sig hσ0 hσ1 ha_o ha_A
    set α : ℝ := σ - 1 / 2
    have hα1 : α < 1 := by dsimp only [α]; linarith
    have h1mα : 0 < 1 - α := by dsimp only [α]; linarith
    have hTo_nn : 0 ≤ normCollarTower k x L 1 a_o α := by
      unfold normCollarTower
      refine mul_nonneg (by positivity) (tsum_nonneg fun n => ?_)
      have hI := (oneSidedCollarInt_nonneg_and_le_inv k (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * x) hα1).1
      exact mul_nonneg (div_nonneg (ha_o (n + 1) (Nat.succ_pos n)) (Real.sqrt_nonneg _)) hI
    have htau := tsum_tau_div_rpow_le_sq (by norm_num : (1 : ℝ) < 3 / 2)
    have hz32 := zeta_real_eq_tsum (by norm_num : (1 : ℝ) < 3 / 2)
    have hzeta_sq : (∑' n : ℕ, ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        ((riemannZeta (3 / 2 : ℂ)).re) ^ 2 := by
      have hz_re : (riemannZeta (3 / 2 : ℂ)).re = ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have := congrArg Complex.re hz32.1
        simpa [Complex.ofReal_re] using this
      rw [hz_re]
      exact htau.2
    set pref_int : ℝ := 1 / ((1 - α) * (2 : ℝ) ^ (k + 1) * x)
    have hpref_nn : 0 ≤ pref_int := by dsimp only [pref_int]; positivity
    have hterm_le : ∀ n : ℕ,
        (a_A (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * oneSidedCollarInt k α (((n + 1 : ℕ) : ℝ) * x) ≤
          pref_int * (((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := fun n => by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hI := (oneSidedCollarInt_nonneg_and_le_inv k (mul_pos hn_pos hx) hα1).2
      have ha_ub := (ha_A (n + 1) (Nat.succ_pos n)).2
      have hsr_eq : (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (1 / ((n + 1 : ℕ) : ℝ)) =
          ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [one_div, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le,
          ← Real.rpow_neg_one ((n + 1 : ℕ) : ℝ), ← Real.rpow_add hn_pos]
        congr 1; norm_num
      calc (a_A (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * oneSidedCollarInt k α (((n + 1 : ℕ) : ℝ) * x)
          ≤ ((n + 1).divisors.card / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
              (1 / ((1 - α) * (2 : ℝ) ^ (k + 1) * (((n + 1 : ℕ) : ℝ) * x))) :=
            mul_le_mul (div_le_div_of_nonneg_right ha_ub (Real.sqrt_nonneg _)) hI
              (oneSidedCollarInt_nonneg_and_le_inv k (mul_pos hn_pos hx) hα1).1 (by positivity)
        _ = pref_int * (((n + 1).divisors.card : ℝ) *
              ((1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (1 / ((n + 1 : ℕ) : ℝ)))) := by
            dsimp only [pref_int]
            field_simp [hn_pos.ne', h1mα.ne', hx.ne', (pow_ne_zero (k + 1) (by norm_num : (2 : ℝ) ≠ 0))]
        _ = pref_int * (((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
            rw [hsr_eq]
    have hsum_A : Summable (fun n : ℕ =>
        (a_A (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * oneSidedCollarInt k α (((n + 1 : ℕ) : ℝ) * x)) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg
        (div_nonneg (ha_A (n + 1) (Nat.succ_pos n)).1 (Real.sqrt_nonneg _))
        (oneSidedCollarInt_nonneg_and_le_inv k (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * x) hα1).1)
        hterm_le (htau.1.mul_left pref_int)
    have hts_le : ∑' n : ℕ, (a_A (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          oneSidedCollarInt k α (((n + 1 : ℕ) : ℝ) * x) ≤
        pref_int * ((riemannZeta (3 / 2 : ℂ)).re) ^ 2 := by
      have h1 := hsum_A.tsum_le_tsum hterm_le (htau.1.mul_left pref_int)
      rw [tsum_mul_left] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hzeta_sq hpref_nn)
    have hTA_le : normCollarTower k x L P2 a_A α ≤
        collarEnvelopeK x L P2 / ((1 - α) * (2 : ℝ) ^ k) := by
      unfold normCollarTower collarEnvelopeK
      have hmul := mul_le_mul_of_nonneg_left hts_le (by positivity : 0 ≤ Real.sqrt (Real.pi * x) / (2 * L * P2))
      have hsqx : Real.sqrt (Real.pi * x) = Real.sqrt Real.pi * Real.sqrt x :=
        Real.sqrt_mul Real.pi_pos.le x
      have hsrx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hx_div : Real.sqrt x / x = 1 / Real.sqrt x := by
        rw [div_eq_div_iff hx.ne' hsrx_ne, one_mul, Real.mul_self_sqrt hx.le]
      refine hmul.trans_eq ?_
      calc (Real.sqrt (Real.pi * x) / (2 * L * P2)) * (pref_int * ((riemannZeta (3 / 2 : ℂ)).re) ^ 2)
          = (Real.sqrt Real.pi / (2 * L * P2)) * (Real.sqrt x / x) *
              (((riemannZeta (3 / 2 : ℂ)).re) ^ 2 / ((1 - α) * ((2 : ℝ) ^ k * 2))) := by
              dsimp only [pref_int]; rw [hsqx, pow_succ]
              field_simp [h1mα.ne', hx.ne', hL.ne', hP2.ne', (pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0))]
        _ = (Real.sqrt Real.pi / (2 * L * P2)) * (1 / Real.sqrt x) *
              (((riemannZeta (3 / 2 : ℂ)).re) ^ 2 / ((1 - α) * ((2 : ℝ) ^ k * 2))) := by
              rw [hx_div]
        _ = Real.sqrt Real.pi * ((riemannZeta (3 / 2 : ℂ)).re) ^ 2 / (4 * Real.sqrt x * L * P2) /
              ((1 - α) * (2 : ℝ) ^ k) := by
              field_simp [hL.ne', hP2.ne', h1mα.ne', hsrx_ne, (pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0))]
              ring
    have hsub_np : -(P2sig / P2) * normCollarTower k x L 1 a_o α ≤ 0 := by
      have h1 : 0 ≤ (P2sig / P2) * normCollarTower k x L 1 a_o α :=
        mul_nonneg (div_nonneg hP2sig hP2.le) hTo_nn
      linarith
    unfold reindexedNormCollar
    linarith
  have hpi_lt2 : Real.sqrt Real.pi < 2 := by
    have h1 := Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  refine ⟨fun j {y} hy => normScalarF_le_inv_twoPow j hy,
    fun k {α y} hy hα => oneSidedCollarInt_nonneg_and_le_inv k hy hα, hcol_ub, ?_, ?_, ⟨⟨hpi_lt2, h2_lt_e⟩, ?_⟩⟩
  · intro k₀ x L P2 P2sig σ a_o a_A hx hL hP2 hP2sig hσ0 hσ1 ha_o ha_A hKA k hk
    have hbound := hcol_ub k hx hL hP2 hP2sig hσ0 hσ1 ha_o ha_A
    have h1mα : 0 < 1 - (σ - 1 / 2) := by linarith
    have h2k_le : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    have hden_le : (1 - (σ - 1 / 2)) * (2 : ℝ) ^ k₀ ≤ (1 - (σ - 1 / 2)) * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left h2k_le h1mα.le
    have hKA_nn : 0 ≤ collarEnvelopeK x L P2 := by unfold collarEnvelopeK; positivity
    have hfrac_le : collarEnvelopeK x L P2 / ((1 - (σ - 1 / 2)) * (2 : ℝ) ^ k) ≤
        collarEnvelopeK x L P2 / ((1 - (σ - 1 / 2)) * (2 : ℝ) ^ k₀) :=
      div_le_div_of_nonneg_left hKA_nn (by positivity) hden_le
    have hlt_neg : collarEnvelopeK x L P2 / ((1 - (σ - 1 / 2)) * (2 : ℝ) ^ k₀) <
        -collarPoleCoeff P2 P2sig σ := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  · refine ⟨by norm_num [batch23Order8ChampCert], by norm_num [batch23Order8ChampCert],
      by norm_num [batch23Order8ChampCert], fun j => ?_, ?_, ?_⟩
    · rcases j with ⟨j, hj⟩
      rcases j with _ | _ | _ | _ | _ | j <;> [norm_num [batch23Order8ChampCert];
        norm_num [batch23Order8ChampCert]; norm_num [batch23Order8ChampCert];
        norm_num [batch23Order8ChampCert]; norm_num [batch23Order8ChampCert]; lia]
    · dsimp only
      norm_num [batch23Order8ChampCert]
    · intro D _ hD χ χZ hprim hodd hinv hroot hlift wD hwD hL1 h_D hsound
      exact allEvenOrder_rectCert_sound_and_batch22_order6_bridge.1 batch23Order8ChampCert hD
        hprim hodd hinv hroot hlift hwD hL1 hsound
  · intro D _ hD2 χ χZ hprim hodd hinv hroot hlift wD hwD hL1 K L root hL hrt hL_le hrt_le hgate h_D hMD1 hpts σ hσ0 hσ1
    have hgate_real : (9 : ℝ) / (2 * (L : ℝ) * (root : ℝ)) < (2 : ℝ) ^ (2 * K + 1) :=
      batch21_orderFourRemainder_exactLaw_and_118Packets.2.1 hL hrt hgate
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hrt_pos : (0 : ℝ) < (root : ℝ) := by exact_mod_cast hrt
    have hxD_pos : 0 < Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) := by positivity
    have hnum_lt : 9 * (Real.sqrt Real.pi / 2) < 9 := by linarith
    have hden_ge : 2 * (L : ℝ) * (root : ℝ) ≤
        Real.exp 1 * (DirichletCharacter.LFunction χ 1).re * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) := by
      have h1 : (L : ℝ) * (root : ℝ) ≤
          (DirichletCharacter.LFunction χ 1).re * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) :=
        mul_le_mul hL_le hrt_le hrt_pos.le (lt_of_lt_of_le hL_pos hL_le).le
      nlinarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2),
        mul_le_mul_of_nonneg_right h2_lt_e.le (mul_pos hL_pos hrt_pos).le,
        mul_pos (lt_of_lt_of_le hL_pos hL_le) hxD_pos]
    have h48_cond : 9 * (Real.sqrt Real.pi / 2) /
        (Real.exp 1 * (DirichletCharacter.LFunction χ 1).re * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) <
        (2 : ℝ) ^ (2 * K + 1) := by
      have hfrac_lt : 9 * (Real.sqrt Real.pi / 2) /
          (Real.exp 1 * (DirichletCharacter.LFunction χ 1).re * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) <
          9 / (2 * (L : ℝ) * (root : ℝ)) := by
        have h1 : 9 * (Real.sqrt Real.pi / 2) /
            (Real.exp 1 * (DirichletCharacter.LFunction χ 1).re * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) ≤
            9 * (Real.sqrt Real.pi / 2) / (2 * (L : ℝ) * (root : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        have h2 : 9 * (Real.sqrt Real.pi / 2) / (2 * (L : ℝ) * (root : ℝ)) < 9 / (2 * (L : ℝ) * (root : ℝ)) :=
          div_lt_div_of_pos_right hnum_lt (by positivity)
        exact lt_of_le_of_lt h1 h2
      exact lt_trans hfrac_lt hgate_real
    exact (universal_siegel_zero_finite_point_reduction_all_D hD2 hprim hodd hinv hroot hlift hwD hL1).1
      K (Or.inl h48_cond) hMD1 hpts σ hσ0 hσ1

-- ============================================================================
-- SECTION 3: `#010`/`#013` ANCHORED WAVE-BLOCK DIPOLE CONSERVATION (`∀ t ≥ 0`)
-- ============================================================================

/-- **`#010`/`#013` Anchored Wave-Block Dipole Conservation (`∀ t ≥ 0`, `GRH60c.3`):** -/
theorem anchored_waveBlock_dipole_conservation_010_013 :
    (∀ (D W : ℕ), 1 ≤ D → 1 ≤ W → ∀ (χZ : ℤ → ℤ),
      (∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) →
      (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0 →
      let A := Nat.lcm D W
      ∀ t : ℤ,
        ∑ r ∈ Finset.range A, ((t * (A : ℤ) + (r : ℤ)) * χZ (t * (A : ℤ) + (r : ℤ))) =
          ((A / D : ℕ) : ℤ) * ∑ r ∈ Finset.range D, (r : ℤ) * χZ (r : ℤ)) ∧
    (∀ (D W : ℕ), 1 ≤ D → 1 ≤ W → ∀ (χZ : ℤ → ℤ) (h_D : ℤ),
      (∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) →
      (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0 →
      (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D →
      let A := Nat.lcm D W
      ∀ t : ℤ,
        ∑ r ∈ Finset.range A, ((t * (A : ℤ) + (r : ℤ)) * χZ (t * (A : ℤ) + (r : ℤ))) =
          -((A / D : ℕ) : ℤ) * (D : ℤ) * h_D) ∧
    (∀ {D : ℕ}, 2 ≤ D → ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      χ.Odd → IsRealCharLift D χ χZ →
      (∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) ∧
      (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0) := by
  have hmain : ∀ (D W : ℕ), 1 ≤ D → 1 ≤ W → ∀ (χZ : ℤ → ℤ),
      (∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) →
      (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0 →
      let A := Nat.lcm D W
      ∀ t : ℤ,
        ∑ r ∈ Finset.range A, ((t * (A : ℤ) + (r : ℤ)) * χZ (t * (A : ℤ) + (r : ℤ))) =
          ((A / D : ℕ) : ℤ) * ∑ r ∈ Finset.range D, (r : ℤ) * χZ (r : ℤ) := by
    intro D W hD hW χZ hper hzero A t
    set m : ℕ := A / D
    have hmD : m * D = A := Nat.div_mul_cancel (Nat.dvd_lcm_left D W)
    have hbij : ∑ r ∈ Finset.range A, ((t * (A : ℤ) + (r : ℤ)) * χZ (t * (A : ℤ) + (r : ℤ))) =
        ∑ p ∈ (Finset.range m) ×ˢ (Finset.range D),
          ((t * (A : ℤ) + ((p.1 * D + p.2 : ℕ) : ℤ)) *
            χZ (t * (A : ℤ) + ((p.1 * D + p.2 : ℕ) : ℤ))) := by
      refine (Finset.sum_bij (fun p _ => p.1 * D + p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2 ⊢
        nlinarith
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨_, h12⟩
        rcases Finset.mem_product.mp hp₂ with ⟨_, h22⟩
        rw [Finset.mem_range] at h12 h22
        have hq : p₁.1 = p₂.1 := by nlinarith
        have hr : p₁.2 = p₂.2 := by lia
        exact Prod.ext hq hr
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨(r / D, r % D), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
          Finset.mem_range.mpr (Nat.mod_lt r (by lia))⟩, by rw [mul_comm]; exact Nat.div_add_mod r D⟩
        exact (Nat.div_lt_iff_lt_mul (by lia : 0 < D)).mpr (hmD ▸ hr)
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hA_Z : (A : ℤ) = (m : ℤ) * (D : ℤ) := by exact_mod_cast hmD.symm
    have hinner : ∀ q ∈ Finset.range m,
        ∑ s ∈ Finset.range D,
          ((t * (A : ℤ) + ((q * D + s : ℕ) : ℤ)) *
            χZ (t * (A : ℤ) + ((q * D + s : ℕ) : ℤ))) =
          ∑ s ∈ Finset.range D, (s : ℤ) * χZ (s : ℤ) := fun q _ => by
      have hterm : ∀ s ∈ Finset.range D,
          (t * (A : ℤ) + ((q * D + s : ℕ) : ℤ)) * χZ (t * (A : ℤ) + ((q * D + s : ℕ) : ℤ)) =
            (s : ℤ) * χZ (s : ℤ) + (t * (m : ℤ) + (q : ℤ)) * (D : ℤ) * χZ (s : ℤ) := fun s _ => by
        have harg : t * (A : ℤ) + ((q * D + s : ℕ) : ℤ) = (s : ℤ) + (t * (m : ℤ) + (q : ℤ)) * (D : ℤ) := by
          rw [hA_Z]; push_cast; ring
        rw [harg, periodic_add_mul_int D χZ hper]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨hmain, fun D W hD hW χZ h_D hper hzero hW0 t => ?_, fun {D} hD2 {χ χZ} hodd hlift => ?_⟩
  · rw [hmain D W hD hW χZ hper hzero t]
    have hrng : Finset.range D = insert 0 (Finset.Ico 1 D) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; lia
    have h0mem : (0 : ℕ) ∉ Finset.Ico 1 D := by simp
    have hsum_eq : ∑ r ∈ Finset.range D, (r : ℤ) * χZ (r : ℤ) =
        ∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ (r : ℤ) := by
      rw [hrng, Finset.sum_insert h0mem]
      simp
    rw [hsum_eq, hW0]
    ring
  · have hprops := isRealCharLift_props hD2 hlift
    have hper : ∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x := fun x => Int.cast_injective (α := ℂ) (by
      rw [hlift.1 (x + (D : ℤ)), hlift.1 x, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero])
    have hneg : ∀ n : ℤ, χZ (-n) = -χZ n := hprops.2.2.2.2.1 hodd
    have hsum_neg : ∑ r ∈ Finset.Ico 1 D, χZ (r : ℤ) = -∑ r ∈ Finset.Ico 1 D, χZ (r : ℤ) := by
      have hbij : ∑ r ∈ Finset.Ico 1 D, χZ (r : ℤ) = ∑ r ∈ Finset.Ico 1 D, χZ ((D - r : ℕ) : ℤ) := by
        refine Finset.sum_bij (fun r _ => D - r) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; lia
        · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_Ico] at hr₁ hr₂; lia
        · intro s hs; simp only [Finset.mem_Ico] at hs
          exact ⟨D - s, Finset.mem_Ico.mpr ⟨by lia, by lia⟩, by lia⟩
        · intro r hr; have := (Finset.mem_Ico.mp hr).2; congr 2; lia
      nth_rw 1 [hbij]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrD : r ≤ D := (Finset.mem_Ico.mp hr).2.le
      have hrew : ((D - r : ℕ) : ℤ) = -(r : ℤ) + (D : ℤ) := by
        rw [Nat.cast_sub hrD]; ring
      rw [hrew, hper, hneg]
    have hrng : Finset.range D = insert 0 (Finset.Ico 1 D) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; lia
    have h0mem : (0 : ℕ) ∉ Finset.Ico 1 D := by simp
    have hIco0 : ∑ r ∈ Finset.Ico 1 D, χZ (r : ℤ) = 0 := by linarith
    refine ⟨hper, ?_⟩
    rw [hrng, Finset.sum_insert h0mem, Nat.cast_zero, hprops.1, zero_add, hIco0]

-- ============================================================================
-- SECTION 4: BATCH 21 SPLIT-`t = exp(δ T)` TWO-SIDED ADAPTIVE TONELLI THEOREM
-- ============================================================================

/-- **Batch 21 Split-`t = exp(δ T)` Two-Sided Adaptive Tonelli Common-Order Theorem (`GRH60c.4`):** -/
theorem batch21_splitT_twoSided_adaptiveTonelli_commonOrder :
    (∀ {c δ : ℝ}, 1 / 4 < c → 0 < δ → δ < 4 * c - 1 → ∀ D : ℕ, 1 ≤ D →
      let T := Real.log (1 / (2 * Real.pi / Real.sqrt (D : ℝ)))
      let k := adaptiveDepthK c D
      (1 + δ) * T < 2 * ((k + 1 : ℕ) : ℝ) ∧
      (4 * Real.pi ^ 2 ≤ (D : ℝ) → 1 ≤ splitTonelliTime δ T)) ∧
    (∀ (k : ℕ) (B : ℝ → ℝ) {M : ℝ} (t_split : ℝ), 0 ≤ t_split →
      ContinuousOn B (Set.Ici 0) → (∀ t : ℝ, 0 ≤ t → 0 ≤ B t ∧ B t ≤ M) → IntegrableOn B (Set.Ioi 0) →
      (∫ t in Set.Ioc (0 : ℝ) t_split, normalizedDebitTower (k + 1) B t) ≤
        ∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (k + 1) B t ∧
      (∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower (k + 1) B t) ≤
        ∫ t in Set.Ioi (0 : ℝ), normalizedDebitTower k B t) ∧
    (∀ (k : ℕ) {α y t_split : ℝ}, 0 < y → α < 1 → 0 ≤ t_split →
      (∫ t in Set.Ioi t_split, Real.exp (α * t) * normScalarF k (y * Real.exp t)) ≤
        (1 / ((1 - α) * (2 : ℝ) ^ (k + 1) * y)) * Real.exp (-(1 - α) * t_split)) ∧
    (∀ {δ lam_val M : ℝ}, 0 < δ → 0 < lam_val →
      Tendsto (fun D : ℕ =>
        (D : ℝ) ^ M * Real.exp (-lam_val * splitTonelliTime δ (Real.log (1 / (2 * Real.pi / Real.sqrt (D : ℝ))))))
        atTop (𝓝 0)) ∧
    (∀ {C_a c δ : ℝ} (a : ℕ → ℝ), 0 < C_a → 1 / 4 < c → 0 < δ → δ < 4 * c - 1 →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ a n ∧ a n ≤ (n.divisors.card : ℝ)) →
      psiAdaptive c = -(1 / 4 : ℝ) + c * (1 - Real.log (4 * c)) ∧ psiAdaptive c < 0 ∧
      ∃ C_two : ℝ, 0 < C_two ∧
        ∀ᶠ D : ℕ in atTop,
          let x := 2 * Real.pi / Real.sqrt (D : ℝ)
          let T := Real.log (1 / x)
          let k := adaptiveDepthK c D
          normalizedAdaptiveDebit C_a x a (k + 1) + Real.exp (-splitTonelliTime δ T) ≤
            C_two * ((D : ℝ) ^ psiAdaptive c / Real.sqrt (Real.log (D : ℝ)))) := by
  refine ⟨fun {c δ} hc hδ0 hδ1 D hD => ?_, fun k B {M} t_split hts hc hbd hint => ?_,
    fun k {α y t_split} hy hα hts => ?_,
    fun {δ lam_val M} hδ hlam => splitTonelli_exp_superpoly_tendsto hδ hlam,
    fun {C_a c δ} a hCa hc hδ0 hδ1 ha_bd => ?_⟩
  · dsimp only
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
    set T := Real.log (1 / (2 * Real.pi / Real.sqrt (D : ℝ)))
    set k := adaptiveDepthK c D
    have hT_eq : T = (1 / 2 : ℝ) * Real.log (D : ℝ) - Real.log (2 * Real.pi) := by
      dsimp only [T]
      rw [one_div_div, Real.log_div (Real.sqrt_pos.mpr hD_pos).ne' (by positivity [Real.pi_pos]),
        Real.sqrt_eq_rpow, Real.log_rpow hD_pos]
    have hpi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    have hT_lt : T < (1 / 2 : ℝ) * Real.log (D : ℝ) := by rw [hT_eq]; linarith
    have hk_ge : c * Real.log (D : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hbisect : (1 + δ) * T < 2 * ((k + 1 : ℕ) : ℝ) := by
      rcases le_or_gt 0 T with hT0 | hT0
      · calc (1 + δ) * T ≤ (4 * c) * T := mul_le_mul_of_nonneg_right (by linarith) hT0
          _ < (4 * c) * ((1 / 2 : ℝ) * Real.log (D : ℝ)) := mul_lt_mul_of_pos_left hT_lt (by linarith)
          _ = 2 * (c * Real.log (D : ℝ)) := by ring
          _ ≤ 2 * (k : ℝ) := by linarith
          _ < 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      · have h1 : (1 + δ) * T < 0 := mul_neg_of_pos_of_neg (by linarith) hT0
        have h2 : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
    refine ⟨hbisect, fun h4pi => ?_⟩
    unfold splitTonelliTime
    rw [Real.one_le_exp_iff]
    refine mul_nonneg hδ0.le ?_
    dsimp only [T]
    refine Real.log_nonneg ?_
    rw [one_div_div, le_div_iff₀ (by positivity [Real.pi_pos]), one_mul,
      Real.le_sqrt (by positivity [Real.pi_pos]) hD_pos.le]
    nlinarith
  · have hstep := normalizedDebit_step_recurrence_and_tonelli_mass_decay.1 k 1 B hc hbd hint
    have hint_k1 : IntegrableOn (normalizedDebitTower (k + 1) B) (Set.Ioi 0) := hstep.2.1
    have hsub : (Set.Ioc (0 : ℝ) t_split : Set ℝ) ≤ᵐ[volume] Set.Ioi 0 :=
      Eventually.of_forall fun _ ht => Set.Ioc_subset_Ioi_self ht
    have hmono := setIntegral_mono_set hint_k1 ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      (hstep.1 t (Set.mem_Ioi.mp ht).le).1) hsub
    exact ⟨hmono, hstep.2.2.2⟩
  · have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (α * t) * normScalarF k (y * Real.exp t))
        (volume.restrict (Set.Ioi t_split)) := by
      unfold normScalarF
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((scalarKernelF_continuousOn.comp (continuous_const.mul Real.continuous_exp).continuousOn
          (fun t _ => Set.mem_Ioi.mpr (mul_pos hy (Real.exp_pos t)))).div_const _)).aestronglyMeasurable
        measurableSet_Ioi
    have hdom : IntegrableOn (fun t : ℝ => (1 / ((2 : ℝ) ^ (k + 1) * y)) * Real.exp ((α - 1) * t))
        (Set.Ioi t_split) := (integrableOn_exp_mul_Ioi (by linarith : α - 1 < 0) t_split).const_mul _
    have hpt : ∀ t ∈ Set.Ioi t_split,
        Real.exp (α * t) * normScalarF k (y * Real.exp t) ≤
          (1 / ((2 : ℝ) ^ (k + 1) * y)) * Real.exp ((α - 1) * t) := fun t _ => by
      have h1 := normScalarF_le_inv_twoPow k (mul_pos hy (Real.exp_pos t))
      calc Real.exp (α * t) * normScalarF k (y * Real.exp t)
          ≤ Real.exp (α * t) * (1 / ((2 : ℝ) ^ (k + 1) * (y * Real.exp t))) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (1 / ((2 : ℝ) ^ (k + 1) * y)) * Real.exp ((α - 1) * t) := by
            rw [show (α - 1) * t = α * t + (-t) by ring, Real.exp_add, Real.exp_neg]
            field_simp [hy.ne', (Real.exp_pos t).ne']
    have hint_f : IntegrableOn (fun t : ℝ => Real.exp (α * t) * normScalarF k (y * Real.exp t))
        (Set.Ioi t_split) :=
      hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        dsimp only [normScalarF]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (scalarKernelF_nonneg (mul_pos hy (Real.exp_pos t))) (by positivity)))]
        exact hpt t ht)
    have hmono := setIntegral_mono_on hint_f hdom measurableSet_Ioi hpt
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : α - 1 < 0) t_split] at hmono
    refine hmono.trans_eq ?_
    have hne1 : α - 1 ≠ 0 := by linarith
    have hne2 : 1 - α ≠ 0 := by linarith
    rw [show (α - 1) * t_split = -(1 - α) * t_split by ring]
    field_simp [hne1, hne2, hy.ne', (pow_ne_zero (k + 1) (by norm_num : (2 : ℝ) ≠ 0))]
    ring
  · refine ⟨rfl, psiAdaptive_properties.2.1 c hc, ?_⟩
    obtain ⟨c_hi', _, hmain_ev⟩ := adaptiveDebit_succ_upper C_a a c δ hCa hc hδ0 hδ1 ha_bd
    have htail_ev : ∀ᶠ D : ℕ in atTop,
        Real.exp (-splitTonelliTime δ (Real.log (1 / (2 * Real.pi / Real.sqrt (D : ℝ))))) ≤
          1 * ((D : ℝ) ^ psiAdaptive c / Real.sqrt (Real.log (D : ℝ))) := by
      have hM := splitTonelli_exp_superpoly_tendsto (δ := δ) (lam_val := 1) (M := -psiAdaptive c + 1)
        hδ0 one_pos
      have hlt1 := hM.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
      have hD_ev : ∀ᶠ D : ℕ in atTop, (D : ℝ) ≥ Real.exp 1 ∧ Real.sqrt (Real.log (D : ℝ)) ≤ (D : ℝ) := by
        obtain ⟨D₀, hD₀⟩ := exists_nat_gt (Real.exp 1)
        refine eventually_atTop.mpr ⟨max D₀ 4, fun D hD => ?_⟩
        have hDe : Real.exp 1 ≤ (D : ℝ) := lt_of_lt_of_le hD₀ (by exact_mod_cast le_trans (le_max_left _ _) hD) |>.le
        have hD4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hD
        have hlog_le : Real.log (D : ℝ) ≤ (D : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (D : ℝ))]
        have hsr_le : Real.sqrt (Real.log (D : ℝ)) ≤ (D : ℝ) := by
          calc Real.sqrt (Real.log (D : ℝ)) ≤ Real.sqrt (D : ℝ) := Real.sqrt_le_sqrt hlog_le
            _ ≤ (D : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
        exact ⟨hDe, hsr_le⟩
      filter_upwards [hlt1, hD_ev] with D hD_sup ⟨hDe, hsr_le⟩
      have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hDe
      have hlog_ge1 : 1 ≤ Real.log (D : ℝ) := (Real.le_log_iff_exp_le hD_pos).mpr hDe
      have hsr_pos : 0 < Real.sqrt (Real.log (D : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have h1 : (D : ℝ) ^ (-psiAdaptive c + 1) *
          Real.exp (-splitTonelliTime δ (Real.log (1 / (2 * Real.pi / Real.sqrt (D : ℝ))))) ≤ 1 := by
        simpa [one_mul] using hD_sup
      have hexp_inv : ((D : ℝ) ^ (-psiAdaptive c + 1))⁻¹ = (D : ℝ) ^ psiAdaptive c / (D : ℝ) := by
        rw [← Real.rpow_neg hD_pos.le, show -(-psiAdaptive c + 1) = psiAdaptive c + (-1 : ℝ) by ring,
          Real.rpow_add hD_pos, Real.rpow_neg_one, div_eq_mul_inv]
      have h2 : Real.exp (-splitTonelliTime δ (Real.log (1 / (2 * Real.pi / Real.sqrt (D : ℝ))))) ≤
          (D : ℝ) ^ psiAdaptive c / (D : ℝ) := by
        calc Real.exp (-splitTonelliTime δ (Real.log (1 / (2 * Real.pi / Real.sqrt (D : ℝ)))))
            ≤ 1 / (D : ℝ) ^ (-psiAdaptive c + 1) := by
              rw [le_div_iff₀ (Real.rpow_pos_of_pos hD_pos _)]
              linarith
          _ = ((D : ℝ) ^ (-psiAdaptive c + 1))⁻¹ := one_div _
          _ = (D : ℝ) ^ psiAdaptive c / (D : ℝ) := hexp_inv
      have h3 : (D : ℝ) ^ psiAdaptive c / (D : ℝ) ≤ (D : ℝ) ^ psiAdaptive c / Real.sqrt (Real.log (D : ℝ)) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hD_pos.le _) hsr_pos hsr_le
      linarith
    refine ⟨c_hi' + 1, by positivity, ?_⟩
    filter_upwards [hmain_ev, htail_ev] with D h1 h2
    dsimp only
    linarith

end

#print axioms reindexedCollar_zeroOrdinary_and_universalNegativePole
#print axioms batch23_allDepth_collar_negativity_and_order8_cert
#print axioms anchored_waveBlock_dipole_conservation_010_013
#print axioms batch21_splitT_twoSided_adaptiveTonelli_commonOrder

end ExactFlickerTheorem.RiemannHypothesis.Research.Batch23AllDepthMellinCollarAndDipoleEngine
