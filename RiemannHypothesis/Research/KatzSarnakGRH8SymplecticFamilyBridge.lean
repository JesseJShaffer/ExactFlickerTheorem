module

public import RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
public import RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims
public import RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims
public import RiemannHypothesis.Research.HeckeAllKThreeFourOneZeroFreeBridge
public import RiemannHypothesis.Research.GuinandWeilHorizontalCapDecayBridge
public import RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
public import RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.KatzSarnakGRH8SymplecticFamilyBridge

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau (isSingleSourceFlicker)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge (gaussPrimaryPart)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKThreeFourOneZeroFreeBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilFiniteRectContourBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilHorizontalCapDecayBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding

@[expose] public section

/-!
# Katz–Sarnak `USp` Symplectic Family (`{L(s, ψ_k)}`) & `GRH8` / `GRH43b` Bridge (`R6-GUARD-KS1`)

1. **Exact 3-Channel `-L'/L(s, ψ_k)` Prime-Power Decomposition (`Re(s) > 1`):**
   Public derivation of `hecke_neg_logDeriv_eq_tsum` and exact prime-by-prime classification:
   - `p = 2` (ramified): `(-1)^((m+1)k) * log 2 / 2^((m+1)s)` channel;
   - `p % 4 = 1` (split pair `π, conj π`): `2 cos(4 k (m+1) θ_p) * log p / p^((m+1)s)` `FPSK` channel;
   - `p % 4 = 3` (inert): `+2 log q / q^(2(m+1)s)` channel identically independent of `k ≥ 1`,
   wired directly to `GRH43b` (`allK_powerAbsorber_euler_decoupling_on_re_gt_one`) and
   `GRH8` (`psiChi_exact_three_way_even_depth_split`).
2. **Dirichlet Kernel, Smooth Hann Family Weight & `R6-GUARD-KS1`:**
   Proves the exact Dirichlet kernel telescoping law, `0 ≤ hannFamilyWeight K k`, exact
   normalization `∑_{k=1}^K hannFamilyWeight K k = 1`, the sharp boxcar `-1/K` trivial-character
   pole sidelobe witness, and exact `-1` cancellation plus `O(1/(K+1)^2)` decay under Hann weighting.
3. **Symplectic `USp` Baseline (`α ≤ 1`, Waxman Thm 1.2) & Beyond-Waxman (`α > 1`) `FPSK` Interface:**
   Formalizes `fejerTestHat`, `uspOneLevelDensity`, the exact `(α - 1)^2 / (2 α)` excess past `α = 1`,
   and `BeyondWaxmanFPSKRestorationContract` wired to Run 5 `D1` and `H1`.
-/

-- ============================================================================
-- SECTION 1: EXACT 3-CHANNEL `-L'/L(s, ψ_k)` DECOMPOSITION (`Re(s) > 1`)
-- ============================================================================

private lemma heckeLogTermDeriv_bound_eps_local {m : ℕ} {s₀ : ℝ} (hs₀ : 1 < s₀)
    {y : ℂ} (hy : s₀ ≤ y.re) (p : Nat.Primes) :
    let ε := (s₀ - 1) / 2
    ‖heckeLogTermDeriv m p y‖ ≤ (4 / (1 - (2 : ℝ) ^ (-s₀))) * ((1 / ε) * ((p.1 : ℝ) ^ (1 + ε))⁻¹) := by
  set ε := (s₀ - 1) / 2; have hε : 0 < ε := by positivity
  obtain ⟨hlen, hmem, _⟩ := heckePrimeFactors_specs m p
  have h2_lt : (2 : ℝ) ^ (-s₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 : 1 < y.re := hs₀.trans_le hy; have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
  have hbd1 : ‖heckeLogTermDeriv m p y‖ ≤ (4 / (1 - (2 : ℝ) ^ (-s₀))) * (Real.log (p.1 : ℝ) * (p.1 : ℝ) ^ (-s₀)) := by
    refine (list_map_norm_sum_le _ _ (2 * Real.log (p.1 : ℝ) * (p.1 : ℝ) ^ (-s₀) / (1 - (2 : ℝ) ^ (-s₀))) fun cq hcq => ?_).trans ?_
    · obtain ⟨hc1, hq2, hpq, hqp2⟩ := hmem cq hcq
      have hlog_le : Real.log (cq.2 : ℝ) ≤ 2 * Real.log (p.1 : ℝ) :=
        (Real.log_le_log (by exact_mod_cast (by linarith : 0 < cq.2)) (by exact_mod_cast hqp2 : (cq.2 : ℝ) ≤ (p.1 : ℝ) ^ 2)).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
      have hpow_le : (cq.2 : ℝ) ^ (-s₀) ≤ (p.1 : ℝ) ^ (-s₀) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast p.2.pos) (by exact_mod_cast hpq) (by linarith)
      refine ((negLogTerm_props hc1 hq2 h1).2.2.2.2.2.2 hs₀ hy).trans (div_le_div_of_nonneg_right ?_ (by linarith))
      exact (mul_le_mul hlog_le hpow_le (by positivity) (by positivity)).trans_eq (by ring)
    · have hnn : 0 ≤ 2 * Real.log (p.1 : ℝ) * (p.1 : ℝ) ^ (-s₀) / (1 - (2 : ℝ) ^ (-s₀)) := by
        have := Real.log_nonneg (by exact_mod_cast p.2.one_lt.le : (1 : ℝ) ≤ p.1); positivity
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen : ((heckePrimeFactors m p).length : ℝ) ≤ 2) hnn).trans_eq (by ring)
  have hlog : Real.log (p.1 : ℝ) ≤ (1 / ε) * (p.1 : ℝ) ^ ε := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp_pos ε); rw [Real.log_rpow hp_pos] at h
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]; linarith
  have hpow : (p.1 : ℝ) ^ ε * (p.1 : ℝ) ^ (-s₀) = ((p.1 : ℝ) ^ (1 + ε))⁻¹ := by
    rw [← Real.rpow_add hp_pos, ← Real.rpow_neg hp_pos.le]; congr 1; ring
  have hC0 : 0 ≤ 4 / (1 - (2 : ℝ) ^ (-s₀)) := div_nonneg (by norm_num) (by linarith)
  exact hbd1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (by positivity)) hC0).trans_eq (by rw [mul_assoc _ ((p.1 : ℝ) ^ ε), hpow]))

/-- **Public All-`k` Hecke Logarithmic Derivative Series (`k ≥ 1`, `Re(s) > 1`):**
    `-L'(s, ψ_k) / L(s, ψ_k) = -∑' p : Nat.Primes, heckeLogTermDeriv k p s`. -/
theorem hecke_neg_logDeriv_eq_tsum {k : ℕ} (_hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    -deriv (heckeLFunction k) s / heckeLFunction k s =
      -∑' p : Nat.Primes, heckeLogTermDeriv k p s := by
  let s₀ : ℝ := (1 + s.re) / 2; have hs₀_def : s₀ = (1 + s.re) / 2 := rfl
  have hs₀ : 1 < s₀ := by linarith [hs₀_def]
  have hs₀_s : s₀ < s.re := by linarith [hs₀_def]
  let ε : ℝ := (s₀ - 1) / 2; have hε_def : ε = (s₀ - 1) / 2 := rfl
  have hu : Summable (fun p : Nat.Primes => (4 / (1 - (2 : ℝ) ^ (-s₀))) * ((1 / ε) * ((p.1 : ℝ) ^ (1 + ε))⁻¹)) :=
    (((Real.summable_nat_rpow_inv.mpr (by linarith [hs₀, hε_def] : 1 < 1 + ε)).subtype Nat.Prime).mul_left (1 / ε)).mul_left _
  have hhas : HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, heckeLogTerm k p z)
      (∑' p : Nat.Primes, heckeLogTermDeriv k p s) s :=
    hasDerivAt_tsum_of_isPreconnected hu (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt s₀).isPreconnected
      (fun p y hy => by
        have hhd : ∀ (l : List (ℂ × ℕ)), (∀ cq ∈ l, ‖cq.1‖ = 1 ∧ 2 ≤ cq.2) →
            HasDerivAt (fun z => (l.map fun cq => negLogTerm cq.1 cq.2 z).sum)
              ((l.map fun cq => negLogTermDeriv cq.1 cq.2 y).sum) y := fun l hl => by
          induction l with | nil => simp [hasDerivAt_const] | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (negLogTerm_props (hl x List.mem_cons_self).1 (hl x List.mem_cons_self).2 (hs₀.trans hy)).2.2.2.2.1.add
              (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
        exact hhd _ fun cq hcq => let ⟨hc1, hq2, _⟩ := (heckePrimeFactors_specs k p).2.1 cq hcq; ⟨hc1, hq2⟩)
      (fun p y hy => heckeLogTermDeriv_bound_eps_local hs₀ (hy : s₀ < y.re).le p) hs₀_s (heckeLogTerm_summable hs) hs₀_s
  have hop : {z : ℂ | 1 < z.re} ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hd := (hhas.cexp).congr_of_eventuallyEq (Filter.eventually_of_mem hop fun _ hz => heckeLFunction_eq_exp_tsum_of_one_lt_re k hz)
  rw [hd.deriv, ← heckeLFunction_eq_exp_tsum_of_one_lt_re k hs]
  have hnz : heckeLFunction k s ≠ 0 := by rw [heckeLFunction_eq_exp_tsum_of_one_lt_re k hs]; exact Complex.exp_ne_zero _
  field_simp [hnz]

/-- Ramified prime `p = 2` Grössencharakter value `ψ_k(1 + i) = (-1)^k`. -/
lemma heckePsi_ramified_two (k : ℕ) : heckePsi k ⟨1, 1⟩ = (-1 : ℂ) ^ k := by
  unfold heckePsi; rw [g2c_eq, show gaussNormSq ⟨1, 1⟩ = 2 by norm_num [gaussNormSq]]; push_cast
  have hsq : ((1 : ℂ) + Complex.I * 1) ^ 2 = 2 * Complex.I := by linear_combination Complex.I_sq
  have h4 : ((1 : ℂ) + Complex.I * 1) ^ 4 = (-4 : ℂ) := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; linear_combination 4 * Complex.I_sq
  rw [pow_mul, h4, show (-4 : ℂ) = (-1 : ℂ) * (2 : ℂ) ^ 2 by norm_num, mul_pow, ← pow_mul, mul_comm 2 k]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))

/-- Conjugation law `ψ_k(conj α) = conj (ψ_k(α))` on `ℤ[i]`. -/
lemma heckePsi_gaussConj (k : ℕ) (α : GaussInt) :
    heckePsi k (gaussConj α) = starRingEnd ℂ (heckePsi k α) := by
  have hgc : gaussIntToComplex (gaussConj α) = starRingEnd ℂ (gaussIntToComplex α) := by
    rw [g2c_eq, g2c_eq]; unfold gaussConj; dsimp only
    simp only [map_add, map_mul, Complex.conj_I, map_intCast, Int.cast_neg]; ring
  have hgns : gaussNormSq (gaussConj α) = gaussNormSq α := by unfold gaussNormSq gaussConj; dsimp only; ring
  unfold heckePsi; rw [hgc, hgns, map_div₀, map_pow, map_pow, Complex.conj_ofReal]

/-- Exact split-prime phase representation `ψ_k(π₁) = exp(4 k θ_p i)` with `θ_p = arg(π₁)`. -/
lemma heckePsi_split_eq_exp (k : ℕ) {p : Nat.Primes} (hp1 : p.1 % 4 = 1) :
    let pr := splitPrimePair p.1 p.2 hp1
    let θ_p := (gaussIntToComplex pr.1).arg
    heckePsi k pr.1 = Complex.exp ((4 * (k : ℝ) * θ_p : ℝ) * Complex.I) ∧
    heckePsi k pr.2 = starRingEnd ℂ (heckePsi k pr.1) ∧
    (∀ m : ℕ, (heckePsi k pr.1) ^ m + (heckePsi k pr.2) ^ m =
      ((2 * Real.cos (4 * (k : ℝ) * (m : ℝ) * θ_p) : ℝ) : ℂ)) := by
  dsimp only; set pr := splitPrimePair p.1 p.2 hp1; set θ_p := (gaussIntToComplex pr.1).arg
  have hsp := splitPrimePair_spec p.2 hp1
  have hnorm_sq : (‖gaussIntToComplex pr.1‖ : ℂ) ^ 2 = ((gaussNormSq pr.1 : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, g2c_norm_sq]
  have hden_ne : ((gaussNormSq pr.1 : ℝ) : ℂ) ^ (2 * k) ≠ 0 := by rw [hsp.2.2.1]; exact pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  have hpsi1 : heckePsi k pr.1 = Complex.exp ((4 * (k : ℝ) * θ_p : ℝ) * Complex.I) := by
    unfold heckePsi; conv_lhs => arg 1; arg 1; rw [← Complex.norm_mul_exp_arg_mul_I (gaussIntToComplex pr.1)]
    rw [mul_pow, ← Complex.exp_natCast_mul, show 4 * k = 2 * (2 * k) by ring, pow_mul, hnorm_sq, mul_div_cancel_left₀ _ hden_ne]
    congr 1; push_cast; ring
  have hπc_ne : gaussConj pr.1 ≠ 0 := fun h0 => by
    have h0ns := congrArg gaussNormSq h0
    rw [show gaussNormSq (gaussConj pr.1) = gaussNormSq pr.1 by unfold gaussNormSq gaussConj; ring, hsp.2.2.1] at h0ns
    have hp0z : (p.1 : ℤ) = 0 := by simpa [gaussNormSq] using h0ns
    exact p.2.ne_zero (Int.ofNat.inj hp0z)
  have hpsi2 : heckePsi k pr.2 = starRingEnd ℂ (heckePsi k pr.1) := by
    change heckePsi k (gaussPrimaryPart (gaussConj pr.1)) = _; rw [heckePsi_primaryPart k hπc_ne, heckePsi_gaussConj]
  refine ⟨hpsi1, hpsi2, fun m => ?_⟩; rw [hpsi2, ← map_pow]
  have hpow1 : (heckePsi k pr.1) ^ m = Complex.exp (((4 * (k : ℝ) * (m : ℝ) * θ_p : ℝ) : ℂ) * Complex.I) := by
    rw [hpsi1, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hadd_conj : ∀ w : ℂ, w + starRingEnd ℂ w = ((2 * w.re : ℝ) : ℂ) := fun w => Complex.ext (by simp; ring) (by simp)
  rw [hadd_conj, hpow1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
  congr 2; ring

/-- **Exact 3-Channel Prime-Power Classification of `-L'/L(s, ψ_k)` (`k ≥ 1`, `Re(s) > 1`):**
    Wired directly to `GRH43b` (`allK_powerAbsorber_euler_decoupling_on_re_gt_one`) and
    `GRH8` (`psiChi_exact_three_way_even_depth_split`). -/
theorem hecke_threeChannel_logDeriv_and_grh43b_grh8_wiring {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    (-deriv (heckeLFunction k) s / heckeLFunction k s = -∑' p : Nat.Primes, heckeLogTermDeriv k p s) ∧
    (∀ p : Nat.Primes,
      (p.1 = 2 → HasSum (fun m : ℕ => (-1 : ℂ) ^ ((m + 1) * k) * (Real.log (2 : ℝ) : ℂ) *
          (2 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) (-heckeLogTermDeriv k p s)) ∧
      (∀ hp1 : p.1 % 4 = 1,
        let pr := splitPrimePair p.1 p.2 hp1
        let θ_p := (gaussIntToComplex pr.1).arg
        HasSum (fun m : ℕ => ((2 * Real.cos (4 * (k : ℝ) * ((m + 1 : ℕ) : ℝ) * θ_p) : ℝ) : ℂ) *
            (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) (-heckeLogTermDeriv k p s)) ∧
      (p.1 % 4 = 3 →
        (∀ k' : ℕ, -heckeLogTermDeriv k p s = -heckeLogTermDeriv k' p s) ∧
        HasSum (fun m : ℕ => (2 : ℂ) * (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(2 * ((m + 1 : ℕ) : ℂ) * s)))
          (-heckeLogTermDeriv k p s))) ∧
    (LSeries (fun n => if isKPowerFree k n then (1 : ℂ) else 0) s * riemannZeta ((k : ℂ) * s) = riemannZeta s ∧
      ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
        LSeries (fun n => if isKPowerFree k n then χ (n : ZMod N) else 0) s *
          DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) = DirichletCharacter.LFunction χ s) ∧
    (∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ),
      psiChi χ x = thetaDepthOneChi χ x + psiChi (χ ^ 2) (Nat.sqrt x) + oddDepthGeThreeChi χ x) := by
  refine ⟨hecke_neg_logDeriv_eq_tsum hk hs, fun p => ⟨fun hp2 => ?_, fun hp1 => ?_, fun hp3 => ?_⟩,
    (allK_powerAbsorber_euler_decoupling_on_re_gt_one hk hs).2, fun χ x => (psiChi_exact_three_way_even_depth_split χ x).1⟩
  · have htd : heckeLogTermDeriv k p s = negLogTermDeriv ((-1 : ℂ) ^ k) 2 s := by
      unfold heckeLogTermDeriv heckePrimeFactors; simp only [hp2, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, heckePsi_ramified_two]
    rw [htd]
    refine (negLogTerm_props (by rw [norm_pow, norm_neg, norm_one, one_pow] : ‖(-1 : ℂ) ^ k‖ = 1) (le_refl 2) hs).2.2.2.2.2.1.congr_fun fun m => ?_
    rw [mul_pow, ← pow_mul, mul_comm k (m + 1), ← Complex.cpow_nat_mul,
      show ((m + 1 : ℕ) : ℂ) * (-s) = -(((m + 1 : ℕ) : ℂ) * s) by ring]
    push_cast; ring
  · dsimp only; set pr := splitPrimePair p.1 p.2 hp1; set θ_p := (gaussIntToComplex pr.1).arg
    have hne2 : p.1 ≠ 2 := fun h => by rw [h] at hp1; norm_num at hp1
    have htd : -heckeLogTermDeriv k p s = (-negLogTermDeriv (heckePsi k pr.1) p.1 s) + (-negLogTermDeriv (heckePsi k pr.2) p.1 s) := by
      unfold heckeLogTermDeriv heckePrimeFactors
      split_ifs with h2
      · exact absurd h2 hne2
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_add]; rfl
    rw [htd]; have hsp := splitPrimePair_spec p.2 hp1
    have h1 := (negLogTerm_props (heckePsi_norm (k := k) (q1_ne_zero hsp.1.1)) p.2.two_le hs).2.2.2.2.2.1
    have h2 := (negLogTerm_props (heckePsi_norm (k := k) (q1_ne_zero hsp.2.1.1)) p.2.two_le hs).2.2.2.2.2.1
    have hcos := (heckePsi_split_eq_exp k hp1).2.2
    refine (h1.add h2).congr_fun fun m => ?_
    rw [mul_pow, mul_pow, ← Complex.cpow_nat_mul, show ((m + 1 : ℕ) : ℂ) * (-s) = -(((m + 1 : ℕ) : ℂ) * s) by ring]
    symm
    calc (Real.log (p.1 : ℝ) : ℂ) * (heckePsi k pr.1 ^ (m + 1) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) +
          (Real.log (p.1 : ℝ) : ℂ) * (heckePsi k pr.2 ^ (m + 1) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s)))
        = (heckePsi k pr.1 ^ (m + 1) + heckePsi k pr.2 ^ (m + 1)) * (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s)) := by ring
      _ = ((2 * Real.cos (4 * (k : ℝ) * ((m + 1 : ℕ) : ℝ) * θ_p) : ℝ) : ℂ) * (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s)) := by rw [hcos (m + 1)]
  · have hne2 : p.1 ≠ 2 := fun h => by rw [h] at hp3; norm_num at hp3
    have hne1 : p.1 % 4 ≠ 1 := fun h => by rw [h] at hp3; norm_num at hp3
    have htd : ∀ m : ℕ, -heckeLogTermDeriv m p s = -negLogTermDeriv 1 (p.1 ^ 2) s := fun m => by
      unfold heckeLogTermDeriv heckePrimeFactors
      simp only [hne2, ite_false, hne1, dite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine ⟨fun k' => (htd k).trans (htd k').symm, ?_⟩; rw [htd k]
    have hp0 : ((p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    have hp2s : ((p.1 ^ 2 : ℕ) : ℂ) ^ (-s) = (p.1 : ℂ) ^ (-(2 : ℂ) * s) := by
      rw [Nat.cast_pow, sq]
      change (((p.1 : ℝ) : ℂ) * ((p.1 : ℝ) : ℂ)) ^ (-s) = ((p.1 : ℝ) : ℂ) ^ (-(2 : ℂ) * s)
      rw [Complex.ofReal_mul_cpow (Nat.cast_nonneg p.1), ← Complex.cpow_add _ _ hp0]
      congr 1; ring
    refine (negLogTerm_props (norm_one : ‖(1 : ℂ)‖ = 1) (by nlinarith [p.2.two_le]) hs).2.2.2.2.2.1.congr_fun fun m => ?_
    rw [one_mul, hp2s, ← Complex.cpow_nat_mul, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have hexp : ((m + 1 : ℕ) : ℂ) * (-(2 : ℂ) * s) = -(2 * ((m + 1 : ℕ) : ℂ) * s) := by ring
    rw [hexp]; push_cast; ring

-- ============================================================================
-- SECTION 2: DIRICHLET KERNEL, HANN WEIGHTS & `R6-GUARD-KS1`
-- ============================================================================

/-- Dirichlet cosine sum `∑_{k=1}^K 2 cos(k φ)`. -/
noncomputable def dirichletCosSum (K : ℕ) (φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, 2 * Real.cos ((k : ℝ) * φ)

/-- Smooth Hann family weight `(2 / (K + 1)) sin^2(π k / (K + 1))` vanishing at `k = 0`. -/
noncomputable def hannFamilyWeight (K k : ℕ) : ℝ :=
  (2 / ((K : ℝ) + 1)) * (Real.sin (Real.pi * (k : ℝ) / ((K : ℝ) + 1))) ^ 2

/-- Sharp boxcar family average `(1 / K) ∑_{k=1}^K 2 cos(k φ)`. -/
noncomputable def boxcarFamilyAvg (K : ℕ) (φ : ℝ) : ℝ :=
  dirichletCosSum K φ / (K : ℝ)

/-- Smooth Hann family average `∑_{k=1}^K hannFamilyWeight K k * 2 cos(k φ)`. -/
noncomputable def hannFamilyAvg (K : ℕ) (φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, hannFamilyWeight K k * (2 * Real.cos ((k : ℝ) * φ))

private lemma icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim Or.inl fun hlt => Or.inr ⟨h1, Nat.lt_succ_iff.mp hlt⟩,
    fun h => h.elim (fun h => by rw [h]; exact ⟨Nat.succ_le_succ (Nat.zero_le n), le_rfl⟩) fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩⟩

private lemma succ_not_mem_icc_one (n : ℕ) : n + 1 ∉ Finset.Icc 1 n := fun h =>
  Nat.not_succ_le_self n (Finset.mem_Icc.mp h).2

/-- Exact Dirichlet kernel telescoping identity:
    `(∑_{k=1}^K 2 cos(k φ)) * sin(φ/2) = sin((K + 1/2) φ) - sin(φ/2)`. -/
theorem dirichletCosSum_mul_sin_half (K : ℕ) (φ : ℝ) :
    dirichletCosSum K φ * Real.sin (φ / 2) =
      Real.sin (((K : ℝ) + 1 / 2) * φ) - Real.sin (φ / 2) := by
  induction K with
  | zero =>
    simp [dirichletCosSum, show (2⁻¹ : ℝ) * φ = φ / 2 by ring]
  | succ n ih =>
    unfold dirichletCosSum at ih ⊢; rw [icc_one_succ n, Finset.sum_insert (succ_not_mem_icc_one n), add_mul, ih]
    have hstep : 2 * Real.cos (((n + 1 : ℕ) : ℝ) * φ) * Real.sin (φ / 2) =
        Real.sin (((n + 1 : ℕ) : ℝ) * φ + φ / 2) - Real.sin (((n + 1 : ℕ) : ℝ) * φ - φ / 2) := by rw [Real.sin_add, Real.sin_sub]; ring
    rw [show (((n + 1 : ℕ) : ℝ) * φ + φ / 2) = (((n + 1 : ℕ) : ℝ) + 1 / 2) * φ by ring,
      show (((n + 1 : ℕ) : ℝ) * φ - φ / 2) = ((n : ℝ) + 1 / 2) * φ by push_cast; ring] at hstep
    linarith

/-- Closed-form Dirichlet kernel whenever `sin(φ / 2) ≠ 0`. -/
theorem dirichletCosSum_eq_of_sin_ne_zero {K : ℕ} {φ : ℝ} (hsin : Real.sin (φ / 2) ≠ 0) :
    dirichletCosSum K φ = Real.sin (((K : ℝ) + 1 / 2) * φ) / Real.sin (φ / 2) - 1 := by
  have htel := dirichletCosSum_mul_sin_half K φ
  calc dirichletCosSum K φ = (dirichletCosSum K φ * Real.sin (φ / 2)) / Real.sin (φ / 2) := (mul_div_cancel_right₀ _ hsin).symm
    _ = (Real.sin (((K : ℝ) + 1 / 2) * φ) - Real.sin (φ / 2)) / Real.sin (φ / 2) := by rw [htel]
    _ = Real.sin (((K : ℝ) + 1 / 2) * φ) / Real.sin (φ / 2) - 1 := by rw [sub_div, div_self hsin]

/-- Nonnegativity and exact normalization `∑_{k=1}^K hannFamilyWeight K k = 1` (`K ≥ 1`). -/
theorem hannFamilyWeight_nonneg_and_sum_eq_one :
    (∀ K k : ℕ, 0 ≤ hannFamilyWeight K k) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∑ k ∈ Finset.Icc 1 K, hannFamilyWeight K k = 1) := by
  refine ⟨fun K k => by unfold hannFamilyWeight; positivity, fun {K} hK => ?_⟩
  let N : ℝ := (K : ℝ) + 1; have hN_ge2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast Nat.succ_le_succ hK
  have hN_pos : 0 < N := by linarith
  let φ : ℝ := 2 * Real.pi / N; have hφ_half : φ / 2 = Real.pi / N := by dsimp only [φ]; ring
  have hsin_ne : Real.sin (φ / 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi
    (by rw [hφ_half]; exact div_pos Real.pi_pos hN_pos) (by rw [hφ_half]; exact div_lt_self Real.pi_pos (by linarith)))
  have htop : Real.sin (((K : ℝ) + 1 / 2) * φ) = -Real.sin (φ / 2) := by
    rw [show ((K : ℝ) + 1 / 2) * φ = 2 * Real.pi - φ / 2 by dsimp only [φ, N]; field_simp [hN_pos.ne']; ring, Real.sin_two_pi_sub]
  have hd_val : dirichletCosSum K φ = -2 := by rw [dirichletCosSum_eq_of_sin_ne_zero hsin_ne, htop, neg_div, div_self hsin_ne]; norm_num
  have hterm : ∀ k ∈ Finset.Icc 1 K, hannFamilyWeight K k = (1 / N) - (2 * Real.cos ((k : ℝ) * φ)) / (2 * N) := fun k _ => by
    unfold hannFamilyWeight; rw [Real.sin_sq_eq_half_sub, show 2 * (Real.pi * (k : ℝ) / N) = (k : ℝ) * φ by dsimp only [φ]; ring]
    field_simp [hN_pos.ne']; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.sum_div]
  change (K : ℝ) * (1 / N) - dirichletCosSum K φ / (2 * N) = 1
  rw [hd_val]; dsimp only [N]; field_simp [hN_pos.ne']; ring

/-- Exact algebraic shift formula for `hannFamilyAvg K φ` in terms of `dirichletCosSum`. -/
theorem hannFamilyAvg_eq_dirichletCosSum_diff (K : ℕ) (φ : ℝ) :
    hannFamilyAvg K φ =
      (dirichletCosSum K φ -
        (dirichletCosSum K (φ + 2 * Real.pi / ((K : ℝ) + 1)) +
          dirichletCosSum K (φ - 2 * Real.pi / ((K : ℝ) + 1))) / 2) / ((K : ℝ) + 1) := by
  let N : ℝ := (K : ℝ) + 1; let δ : ℝ := 2 * Real.pi / N; have hN_pos : 0 < N := by positivity
  have hterm : ∀ k ∈ Finset.Icc 1 K, hannFamilyWeight K k * (2 * Real.cos ((k : ℝ) * φ)) =
      (2 * Real.cos ((k : ℝ) * φ) - (2 * Real.cos ((k : ℝ) * (φ + δ)) + 2 * Real.cos ((k : ℝ) * (φ - δ))) / 2) / N := fun k _ => by
    unfold hannFamilyWeight; rw [Real.sin_sq_eq_half_sub, show 2 * (Real.pi * (k : ℝ) / N) = (k : ℝ) * δ by dsimp only [δ]; ring]
    have hmul := Real.two_mul_cos_mul_cos ((k : ℝ) * φ) ((k : ℝ) * δ)
    rw [show (k : ℝ) * φ - (k : ℝ) * δ = (k : ℝ) * (φ - δ) by ring, show (k : ℝ) * φ + (k : ℝ) * δ = (k : ℝ) * (φ + δ) by ring] at hmul
    have hstep : (2 / N) * (1 / 2 - Real.cos ((k : ℝ) * δ) / 2) * (2 * Real.cos ((k : ℝ) * φ)) =
        (2 * Real.cos ((k : ℝ) * φ) - (2 * Real.cos ((k : ℝ) * φ) * Real.cos ((k : ℝ) * δ))) / N := by field_simp [hN_pos.ne']
    rw [hstep, hmul]; ring
  unfold hannFamilyAvg; rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]; rfl

/-- **`R6-GUARD-KS1` (Boxcar `-1/K` Sidelobe vs. Smooth Hann Trivial-Pole Cancellation & `O(1/(K+1)^2)` Decay):**
    1. Sharp boxcar averaging retains `-1/K`, witnessed explicitly at `φ₀ = 2π/(2K + 1)` (`= -1/K ≠ 0`);
    2. Under smooth Hann weighting, when all three shifted `sin` denominators are nonzero, the `-1`
       trivial-character constants cancel identically to `0`, leaving a `sin^2(π/(K+1)) / (K+1)` core;
    3. Whenever `0 < c ≤ |sin(φ/2)|` and `2π/c ≤ K + 1`, `|hannFamilyAvg K φ| ≤ (4π^2 / c^3) / (K+1)^2`. -/
theorem r6_guard_ks1_boxcar_sidelobe_and_hann_cancellation :
    (∀ {K : ℕ}, 1 ≤ K → ∀ {φ : ℝ}, Real.sin (φ / 2) ≠ 0 →
      boxcarFamilyAvg K φ = Real.sin (((K : ℝ) + 1 / 2) * φ) / ((K : ℝ) * Real.sin (φ / 2)) - 1 / (K : ℝ)) ∧
    (∀ {K : ℕ}, 1 ≤ K →
      let φ₀ := 2 * Real.pi / (2 * (K : ℝ) + 1)
      Real.sin (φ₀ / 2) ≠ 0 ∧ boxcarFamilyAvg K φ₀ = -(1 / (K : ℝ)) ∧ boxcarFamilyAvg K φ₀ ≠ 0) ∧
    (∀ (K : ℕ) {φ : ℝ},
      let δ := 2 * Real.pi / ((K : ℝ) + 1)
      Real.sin (φ / 2) ≠ 0 → Real.sin ((φ + δ) / 2) ≠ 0 → Real.sin ((φ - δ) / 2) ≠ 0 →
      hannFamilyAvg K φ =
        ((Real.sin (((K : ℝ) + 1 / 2) * φ) / Real.sin (φ / 2)) -
          (Real.sin (((K : ℝ) + 1 / 2) * (φ + δ)) / Real.sin ((φ + δ) / 2) +
            Real.sin (((K : ℝ) + 1 / 2) * (φ - δ)) / Real.sin ((φ - δ) / 2)) / 2) / ((K : ℝ) + 1) ∧
      hannFamilyAvg K φ =
        -(Real.sin (Real.pi / ((K : ℝ) + 1)) ^ 2 * Real.cos (φ / 2) * Real.sin (((K : ℝ) + 1) * φ)) /
          (((K : ℝ) + 1) * Real.sin (φ / 2) * Real.sin ((φ + δ) / 2) * Real.sin ((φ - δ) / 2))) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {φ : ℝ}, c ≤ |Real.sin (φ / 2)| → ∀ {K : ℕ}, 2 * Real.pi / c ≤ (K : ℝ) + 1 →
      |hannFamilyAvg K φ| ≤ (4 * Real.pi ^ 2 / c ^ 3) / ((K : ℝ) + 1) ^ 2) := by
  have hbox : ∀ {K : ℕ}, 1 ≤ K → ∀ {φ : ℝ}, Real.sin (φ / 2) ≠ 0 →
      boxcarFamilyAvg K φ = Real.sin (((K : ℝ) + 1 / 2) * φ) / ((K : ℝ) * Real.sin (φ / 2)) - 1 / (K : ℝ) := by
    intro K hK φ hsin; have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    unfold boxcarFamilyAvg; rw [dirichletCosSum_eq_of_sin_ne_zero hsin]; field_simp [hK0, hsin]
  have hwit : ∀ {K : ℕ}, 1 ≤ K →
      let φ₀ := 2 * Real.pi / (2 * (K : ℝ) + 1)
      Real.sin (φ₀ / 2) ≠ 0 ∧ boxcarFamilyAvg K φ₀ = -(1 / (K : ℝ)) ∧ boxcarFamilyAvg K φ₀ ≠ 0 := by
    intro K hK; dsimp only; set φ₀ : ℝ := 2 * Real.pi / (2 * (K : ℝ) + 1)
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hden_ge : 3 ≤ 2 * (K : ℝ) + 1 := by linarith
    have hsin_ne : Real.sin (φ₀ / 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi
      (by rw [show φ₀ / 2 = Real.pi / (2 * (K : ℝ) + 1) by dsimp only [φ₀]; ring]; exact div_pos Real.pi_pos (by linarith))
      (by rw [show φ₀ / 2 = Real.pi / (2 * (K : ℝ) + 1) by dsimp only [φ₀]; ring]; exact div_lt_self Real.pi_pos (by linarith)))
    have hpi_eq : ((K : ℝ) + 1 / 2) * φ₀ = Real.pi := by dsimp only [φ₀]; field_simp [show (2 * (K : ℝ) + 1) ≠ 0 by linarith]
    have hval : boxcarFamilyAvg K φ₀ = -(1 / (K : ℝ)) := by rw [hbox hK hsin_ne, hpi_eq, Real.sin_pi, zero_div, zero_sub]
    refine ⟨hsin_ne, hval, ?_⟩; rw [hval, neg_ne_zero]; exact div_ne_zero one_ne_zero (by linarith)
  have hhann_id : ∀ (K : ℕ) {φ : ℝ},
      let δ := 2 * Real.pi / ((K : ℝ) + 1)
      Real.sin (φ / 2) ≠ 0 → Real.sin ((φ + δ) / 2) ≠ 0 → Real.sin ((φ - δ) / 2) ≠ 0 →
      hannFamilyAvg K φ =
        ((Real.sin (((K : ℝ) + 1 / 2) * φ) / Real.sin (φ / 2)) -
          (Real.sin (((K : ℝ) + 1 / 2) * (φ + δ)) / Real.sin ((φ + δ) / 2) +
            Real.sin (((K : ℝ) + 1 / 2) * (φ - δ)) / Real.sin ((φ - δ) / 2)) / 2) / ((K : ℝ) + 1) ∧
      hannFamilyAvg K φ =
        -(Real.sin (Real.pi / ((K : ℝ) + 1)) ^ 2 * Real.cos (φ / 2) * Real.sin (((K : ℝ) + 1) * φ)) /
          (((K : ℝ) + 1) * Real.sin (φ / 2) * Real.sin ((φ + δ) / 2) * Real.sin ((φ - δ) / 2)) := by
    intro K φ δ h0 hp hm; have hN_pos : 0 < (K : ℝ) + 1 := by positivity
    have h1 : hannFamilyAvg K φ =
        ((Real.sin (((K : ℝ) + 1 / 2) * φ) / Real.sin (φ / 2)) -
          (Real.sin (((K : ℝ) + 1 / 2) * (φ + δ)) / Real.sin ((φ + δ) / 2) +
            Real.sin (((K : ℝ) + 1 / 2) * (φ - δ)) / Real.sin ((φ - δ) / 2)) / 2) / ((K : ℝ) + 1) := by
      rw [hannFamilyAvg_eq_dirichletCosSum_diff, dirichletCosSum_eq_of_sin_ne_zero h0,
        dirichletCosSum_eq_of_sin_ne_zero hp, dirichletCosSum_eq_of_sin_ne_zero hm]; ring
    refine ⟨h1, ?_⟩; rw [h1]; set A : ℝ := ((K : ℝ) + 1 / 2) * φ; set N : ℝ := (K : ℝ) + 1
    have hδ_half : δ / 2 = Real.pi / N := by dsimp only [δ, N]; ring
    have hsin_p : Real.sin (((K : ℝ) + 1 / 2) * (φ + δ)) = Real.sin A * Real.cos (Real.pi / N) - Real.cos A * Real.sin (Real.pi / N) := by
      rw [show ((K : ℝ) + 1 / 2) * (φ + δ) = (A - Real.pi / N) + 2 * Real.pi by dsimp only [A, δ, N]; field_simp [hN_pos.ne']; ring, Real.sin_add_two_pi, Real.sin_sub]
    have hsin_m : Real.sin (((K : ℝ) + 1 / 2) * (φ - δ)) = Real.sin A * Real.cos (Real.pi / N) + Real.cos A * Real.sin (Real.pi / N) := by
      rw [show ((K : ℝ) + 1 / 2) * (φ - δ) = (A + Real.pi / N) - 2 * Real.pi by dsimp only [A, δ, N]; field_simp [hN_pos.ne']; ring, Real.sin_sub_two_pi, Real.sin_add]
    have hden_p : Real.sin ((φ + δ) / 2) = Real.sin (φ / 2) * Real.cos (Real.pi / N) + Real.cos (φ / 2) * Real.sin (Real.pi / N) := by
      rw [show (φ + δ) / 2 = φ / 2 + Real.pi / N by linarith [hδ_half], Real.sin_add]
    have hden_m : Real.sin ((φ - δ) / 2) = Real.sin (φ / 2) * Real.cos (Real.pi / N) - Real.cos (φ / 2) * Real.sin (Real.pi / N) := by
      rw [show (φ - δ) / 2 = φ / 2 - Real.pi / N by linarith [hδ_half], Real.sin_sub]
    have hsin_N : Real.sin (N * φ) = Real.sin A * Real.cos (φ / 2) + Real.cos A * Real.sin (φ / 2) := by
      rw [show N * φ = A + φ / 2 by dsimp only [A, N]; ring, Real.sin_add]
    rw [hsin_p, hsin_m, hsin_N]
    dsimp only [N] at *
    change (Real.sin A / Real.sin (φ / 2) -
        ((Real.sin A * Real.cos (Real.pi / ((K : ℝ) + 1)) - Real.cos A * Real.sin (Real.pi / ((K : ℝ) + 1))) / Real.sin ((φ + δ) / 2) +
            (Real.sin A * Real.cos (Real.pi / ((K : ℝ) + 1)) + Real.cos A * Real.sin (Real.pi / ((K : ℝ) + 1))) / Real.sin ((φ - δ) / 2)) / 2) /
      ((K : ℝ) + 1) = _
    field_simp [hN_pos.ne', h0, hp, hm]; rw [hden_p, hden_m]; ring
  refine ⟨hbox, hwit, hhann_id, fun {c} hc {φ} hφ {K} hK => ?_⟩
  let N : ℝ := (K : ℝ) + 1; let δ : ℝ := 2 * Real.pi / N
  have hN_ge1 : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hN_pos : 0 < N := by linarith
  have hδ_half_le : δ / 2 ≤ c / 2 := by
    dsimp only [δ]; rw [show 2 * Real.pi / N / 2 = Real.pi / N by ring, div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
    rw [div_le_iff₀ hc] at hK; linarith
  have hsin_p_ge : c / 2 ≤ |Real.sin ((φ + δ) / 2)| := by
    have hlip : |Real.sin ((φ + δ) / 2) - Real.sin (φ / 2)| ≤ δ / 2 :=
      (Real.abs_sin_sub_sin_le _ _).trans_eq (by rw [show (φ + δ) / 2 - φ / 2 = δ / 2 by ring, abs_of_nonneg (by dsimp only [δ]; positivity)])
    have htri : |Real.sin (φ / 2)| - |Real.sin ((φ + δ) / 2)| ≤ |Real.sin ((φ + δ) / 2) - Real.sin (φ / 2)| := by
      rw [abs_sub_comm (Real.sin ((φ + δ) / 2))]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hsin_m_ge : c / 2 ≤ |Real.sin ((φ - δ) / 2)| := by
    have hlip : |Real.sin ((φ - δ) / 2) - Real.sin (φ / 2)| ≤ δ / 2 :=
      (Real.abs_sin_sub_sin_le _ _).trans_eq (by rw [show (φ - δ) / 2 - φ / 2 = -(δ / 2) by ring, abs_neg, abs_of_nonneg (by dsimp only [δ]; positivity)])
    have htri : |Real.sin (φ / 2)| - |Real.sin ((φ - δ) / 2)| ≤ |Real.sin ((φ - δ) / 2) - Real.sin (φ / 2)| := by
      rw [abs_sub_comm (Real.sin ((φ - δ) / 2))]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  have h0 : Real.sin (φ / 2) ≠ 0 := abs_pos.mp (by linarith)
  have hp : Real.sin ((φ + δ) / 2) ≠ 0 := abs_pos.mp (by linarith)
  have hm : Real.sin ((φ - δ) / 2) ≠ 0 := abs_pos.mp (by linarith)
  rw [(hhann_id K h0 hp hm).2, abs_div, abs_neg]
  have hnum_le : |Real.sin (Real.pi / N) ^ 2 * Real.cos (φ / 2) * Real.sin (N * φ)| ≤ Real.pi ^ 2 / N ^ 2 := by
    rw [abs_mul, abs_mul, abs_pow]
    have hs1 : |Real.sin (Real.pi / N)| ^ 2 ≤ (Real.pi / N) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (div_nonneg Real.pi_pos.le hN_pos.le))) 2
    calc |Real.sin (Real.pi / N)| ^ 2 * |Real.cos (φ / 2)| * |Real.sin (N * φ)|
        ≤ (Real.pi / N) ^ 2 * 1 * 1 := mul_le_mul (mul_le_mul hs1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = Real.pi ^ 2 / N ^ 2 := by rw [div_pow]; ring
  have hden_ge : N * (c ^ 3 / 4) ≤ |N * Real.sin (φ / 2) * Real.sin ((φ + δ) / 2) * Real.sin ((φ - δ) / 2)| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hN_pos]
    calc N * (c ^ 3 / 4) = N * c * (c / 2) * (c / 2) := by ring
      _ ≤ N * |Real.sin (φ / 2)| * |Real.sin ((φ + δ) / 2)| * |Real.sin ((φ - δ) / 2)| := by gcongr
  have hcub_le : (Real.pi ^ 2 / N ^ 2) / (N * (c ^ 3 / 4)) ≤ (4 * Real.pi ^ 2 / c ^ 3) / N ^ 2 := by
    rw [show (Real.pi ^ 2 / N ^ 2) / (N * (c ^ 3 / 4)) = (4 * Real.pi ^ 2 / c ^ 3) / N ^ 3 by field_simp [hN_pos.ne', hc.ne']]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  change |Real.sin (Real.pi / N) ^ 2 * Real.cos (φ / 2) * Real.sin (N * φ)| /
      |N * Real.sin (φ / 2) * Real.sin ((φ + δ) / 2) * Real.sin ((φ - δ) / 2)| ≤
    (4 * Real.pi ^ 2 / c ^ 3) / N ^ 2
  exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans hcub_le

-- ============================================================================
-- SECTION 3: SYMPLECTIC `USp` BASELINE (`α ≤ 1`) & BEYOND-WAXMAN (`α > 1`)
-- ============================================================================

/-- Fejér / triangle frequency test function `f_hat_α(u) = max(0, 1 - |u| / α)`. -/
noncomputable def fejerTestHat (α u : ℝ) : ℝ := max 0 (1 - |u| / α)

/-- Katz–Sarnak `USp` symplectic 1-level density prediction `1 - α / 2` (`α ≤ 1`) and `1 / (2 α)` (`α > 1`). -/
noncomputable def uspOneLevelDensity (α : ℝ) : ℝ :=
  if α ≤ 1 then 1 - α / 2 else 1 / (2 * α)

/-- Basic normalization, parity, and support properties of `fejerTestHat`. -/
theorem fejerTestHat_props (α u : ℝ) :
    0 ≤ fejerTestHat α u ∧ fejerTestHat α (-u) = fejerTestHat α u ∧ fejerTestHat α 0 = 1 ∧
    (0 < α → fejerTestHat α u ≤ 1 ∧ (0 < fejerTestHat α u ↔ |u| < α) ∧ (fejerTestHat α u = 0 ↔ α ≤ |u|)) := by
  refine ⟨le_max_left _ _, ?_, ?_, fun hα => ⟨?_, ?_⟩⟩
  · unfold fejerTestHat; rw [abs_neg]
  · unfold fejerTestHat; simp
  · unfold fejerTestHat; have hnn : 0 ≤ |u| / α := div_nonneg (abs_nonneg u) hα.le; exact max_le (by norm_num) (by linarith)
  · unfold fejerTestHat
    have hlt_iff : 0 < 1 - |u| / α ↔ |u| < α := by rw [sub_pos, div_lt_one hα]
    have hle_iff : 1 - |u| / α ≤ 0 ↔ α ≤ |u| := by rw [sub_nonpos, one_le_div hα]
    exact ⟨⟨fun h => hlt_iff.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl 0)), fun h => lt_max_of_lt_right (hlt_iff.mpr h)⟩,
      ⟨fun h => hle_iff.mp (max_eq_left_iff.mp h), fun h => max_eq_left (hle_iff.mpr h)⟩⟩

/-- Exact `USp` phase-transition identities at `α = 1` and excess `(α - 1)^2 / (2 α)` for `α > 1`. -/
theorem uspOneLevelDensity_identities :
    (∀ α : ℝ, α ≤ 1 → uspOneLevelDensity α = 1 - α / 2) ∧
    (∀ α : ℝ, 1 < α → uspOneLevelDensity α = 1 / (2 * α)) ∧
    (∀ α : ℝ, 1 < α → uspOneLevelDensity α - (1 - α / 2) = (α - 1) ^ 2 / (2 * α) ∧ 0 < (α - 1) ^ 2 / (2 * α)) ∧
    (uspOneLevelDensity 1 = 1 / 2 ∧ (1 - (1 : ℝ) / 2 = 1 / (2 * (1 : ℝ)))) ∧
    (∀ α : ℝ, 0 < α → α < 2 → 0 < uspOneLevelDensity α) := by
  refine ⟨fun α hα => by unfold uspOneLevelDensity; simp only [hα, ite_true],
    fun α hα => by unfold uspOneLevelDensity; simp only [not_le.mpr hα, ite_false],
    fun α hα => ?_, ⟨by norm_num [uspOneLevelDensity], by norm_num⟩, fun α hα0 hα2 => ?_⟩
  · unfold uspOneLevelDensity; simp only [not_le.mpr hα, ite_false]
    refine ⟨?_, div_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)⟩
    field_simp [show α ≠ 0 by linarith]; ring
  · by_cases h1 : α ≤ 1
    · unfold uspOneLevelDensity; simp only [h1, ite_true]; linarith
    · unfold uspOneLevelDensity; simp only [h1, ite_false]; exact div_pos one_pos (by linarith)

/-- Symplectic 1-level density channels for the Hecke Grössencharakter family `{L(s, ψ_k) : 1 ≤ k ≤ K}`. -/
structure SymplecticOneLevelDensityChannels where
  /-- Smooth Hann-averaged split-prime (`p % 4 = 1`) `FPSK` off-diagonal channel at `(K, α)`. -/
  splitOffDiagHann : ℕ → ℝ → ℝ
  /-- `GRH8` inert `q^2` (`p % 4 = 3`) + ramified/higher-power diagonal channel at `(K, α)`. -/
  inertAndPowDiag : ℕ → ℝ → ℝ

/-- **Beyond-Waxman `α > 1` `FPSK` Split-Prime Off-Diagonal Restoration Contract:**
    Inside `0 < α ≤ 1`, the `R6-GUARD-KS1` Hann-averaged split-prime channel vanishes and
    `1 + inertAndPowDiag → 1 - α/2 = uspOneLevelDensity α` (Waxman Thm 1.2); past `α = 1`,
    the split-prime `FPSK` phase-lock channel restores the exact `(α - 1)^2 / (2 α)` excess. -/
def BeyondWaxmanFPSKRestorationContract (C : SymplecticOneLevelDensityChannels) : Prop :=
  (∀ α : ℝ, 0 < α → α ≤ 1 →
    Tendsto (fun K : ℕ => C.splitOffDiagHann K α) atTop (𝓝 0) ∧
    Tendsto (fun K : ℕ => 1 + C.inertAndPowDiag K α) atTop (𝓝 (uspOneLevelDensity α))) ∧
  (∀ α : ℝ, 1 < α →
    Tendsto (fun K : ℕ => C.splitOffDiagHann K α) atTop (𝓝 ((α - 1) ^ 2 / (2 * α))) ∧
    Tendsto (fun K : ℕ => 1 + C.inertAndPowDiag K α + C.splitOffDiagHann K α) atTop (𝓝 (uspOneLevelDensity α)))

/-- Equivalence under the `GRH8` inert baseline `1 + inertAndPowDiag → 1 - α / 2`, plus
    explicit wiring to Run 5 `D1` (`riemannZeta` & primitive Dirichlet Weil explicit formulas)
    and Run 5 `H1` (`heckeLFunction` `Re(s) = 1` non-vanishing & zero-free strip). -/
theorem beyond_waxman_fpsk_explicit_formula_and_zero_free_wiring :
    (∀ (C : SymplecticOneLevelDensityChannels),
      (∀ α : ℝ, 0 < α → Tendsto (fun K : ℕ => 1 + C.inertAndPowDiag K α) atTop (𝓝 (1 - α / 2))) →
      (BeyondWaxmanFPSKRestorationContract C ↔
        (∀ α : ℝ, 0 < α → α ≤ 1 → Tendsto (fun K : ℕ => C.splitOffDiagHann K α) atTop (𝓝 0)) ∧
        (∀ α : ℝ, 1 < α → Tendsto (fun K : ℕ => C.splitOffDiagHann K α) atTop (𝓝 ((α - 1) ^ 2 / (2 * α)))) ∧
        (∀ α : ℝ, 0 < α → Tendsto (fun K : ℕ => 1 + C.inertAndPowDiag K α + C.splitOffDiagHann K α) atTop (𝓝 (uspOneLevelDensity α))))) ∧
    (∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) {σ : ℝ}, 1 < σ →
      ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, (∀ k : ℕ, 0 < (ρ k).re ∧ (ρ k).re < 1 ∧ (m k = 0 ∨ xiZeta (ρ k) = 0)) ∧
        let Q := fun f => zetaArchAndPoleSide N_cut α t₀ σ f + (primePowerWeilSum (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re
        let Z := fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re
        (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q f = Z f) ∧
        ((∀ k : ℕ, (ρ k).re = 1 / 2) → TrueWeilExplicitFormulaContract Q Z ∧ WeilExplicitPositivityContract Q)) ∧
    (∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
      ∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) {σ : ℝ}, 1 < σ →
        ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, (∀ k : ℕ, 0 < (ρ k).re ∧ (ρ k).re < 1 ∧ (m k = 0 ∨ DirichletCharacter.completedLFunction χ (ρ k) = 0)) ∧
          let Q := fun f => dirichletArchAndPoleSide χ N_cut α t₀ σ f + (primePowerWeilSum (fun n => χ (n : ZMod N)) (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re
          let Z := fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re
          (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q f = Z f) ∧
          ((∀ k : ℕ, (ρ k).re = 1 / 2) → TrueWeilExplicitFormulaContract Q Z ∧ WeilExplicitPositivityContract Q)) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ t : ℝ, heckeLFunction k ((1 : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ {s : ℂ}, 1 - c / Real.log ((k : ℝ) + |s.im| + 3) ≤ s.re → heckeLFunction k s ≠ 0) := by
  refine ⟨fun C hbase => ?_,
    fun N_cut _ hα t₀ _ hσ => riemannZeta_weilExplicitFormula_unconditional_discharge N_cut hα t₀ hσ,
    fun hN2 _ h_prim N_cut _ hα t₀ _ hσ => primitive_dirichlet_weilExplicitFormula_unconditional_discharge hN2 h_prim N_cut hα t₀ hσ,
    fun hk t => heckeLFunction_ne_zero_of_re_eq_one hk t, heckeLFunction_deLaValleePoussin_zero_free⟩
  constructor
  · rintro ⟨hwax, hbey⟩
    refine ⟨fun α hα0 hα1 => (hwax α hα0 hα1).1, fun α hα => (hbey α hα).1, fun α hα0 => ?_⟩
    by_cases hα1 : α ≤ 1
    · simpa only [add_zero] using (hwax α hα0 hα1).2.add (hwax α hα0 hα1).1
    · exact (hbey α (not_le.mp hα1)).2
  · rintro ⟨h0, h1, _⟩
    refine ⟨fun α hα0 hα1 => ⟨h0 α hα0 hα1, ?_⟩, fun α hα => ⟨h1 α hα, ?_⟩⟩
    · rw [uspOneLevelDensity_identities.1 α hα1]; exact hbase α hα0
    · have hsum := (hbase α (by linarith)).add (h1 α hα)
      have hex := (uspOneLevelDensity_identities.2.2.1 α hα).1
      rw [show (1 - α / 2) + (α - 1) ^ 2 / (2 * α) = uspOneLevelDensity α by linarith] at hsum; exact hsum

-- ============================================================================
-- SECTION 4: MASTER SUMMARY THEOREM (`katz_sarnak_grh8_symplectic_family_summary`)
-- ============================================================================

/-- **Master Summary Theorem (`KatzSarnakGRH8SymplecticFamilyBridge`):**
    Unifies the exact 3-channel `-L'/L(s, ψ_k)` prime-power decomposition + `GRH43b` / `GRH8`
    channel wiring, Dirichlet kernel & smooth Hann `R6-GUARD-KS1` trivial-character sidelobe
    cancellation, and the symplectic `USp` Waxman / beyond-Waxman `FPSK` explicit-formula interface. -/
theorem katz_sarnak_grh8_symplectic_family_summary :
    (∀ {k : ℕ}, 1 ≤ k → ∀ {s : ℂ}, 1 < s.re →
      (-deriv (heckeLFunction k) s / heckeLFunction k s = -∑' p : Nat.Primes, heckeLogTermDeriv k p s) ∧
      (∀ p : Nat.Primes,
        (p.1 = 2 → HasSum (fun m : ℕ => (-1 : ℂ) ^ ((m + 1) * k) * (Real.log (2 : ℝ) : ℂ) *
            (2 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) (-heckeLogTermDeriv k p s)) ∧
        (∀ hp1 : p.1 % 4 = 1,
          let pr := splitPrimePair p.1 p.2 hp1
          let θ_p := (gaussIntToComplex pr.1).arg
          HasSum (fun m : ℕ => ((2 * Real.cos (4 * (k : ℝ) * ((m + 1 : ℕ) : ℝ) * θ_p) : ℝ) : ℂ) *
              (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(((m + 1 : ℕ) : ℂ) * s))) (-heckeLogTermDeriv k p s)) ∧
        (p.1 % 4 = 3 →
          (∀ k' : ℕ, -heckeLogTermDeriv k p s = -heckeLogTermDeriv k' p s) ∧
          HasSum (fun m : ℕ => (2 : ℂ) * (Real.log (p.1 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-(2 * ((m + 1 : ℕ) : ℂ) * s)))
            (-heckeLogTermDeriv k p s)))) ∧
    (∀ K k : ℕ, 0 ≤ hannFamilyWeight K k) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∑ k ∈ Finset.Icc 1 K, hannFamilyWeight K k = 1) ∧
    (∀ {K : ℕ}, 1 ≤ K →
      let φ₀ := 2 * Real.pi / (2 * (K : ℝ) + 1)
      Real.sin (φ₀ / 2) ≠ 0 ∧ boxcarFamilyAvg K φ₀ = -(1 / (K : ℝ)) ∧ boxcarFamilyAvg K φ₀ ≠ 0) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {φ : ℝ}, c ≤ |Real.sin (φ / 2)| → ∀ {K : ℕ}, 2 * Real.pi / c ≤ (K : ℝ) + 1 →
      |hannFamilyAvg K φ| ≤ (4 * Real.pi ^ 2 / c ^ 3) / ((K : ℝ) + 1) ^ 2) ∧
    (∀ α : ℝ, 1 < α → uspOneLevelDensity α - (1 - α / 2) = (α - 1) ^ 2 / (2 * α) ∧ 0 < (α - 1) ^ 2 / (2 * α)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ {s : ℂ}, 1 - c / Real.log ((k : ℝ) + |s.im| + 3) ≤ s.re → heckeLFunction k s ≠ 0) :=
  ⟨fun hk _ hs => ⟨(hecke_threeChannel_logDeriv_and_grh43b_grh8_wiring hk hs).1,
      (hecke_threeChannel_logDeriv_and_grh43b_grh8_wiring hk hs).2.1⟩,
    hannFamilyWeight_nonneg_and_sum_eq_one.1, hannFamilyWeight_nonneg_and_sum_eq_one.2,
    r6_guard_ks1_boxcar_sidelobe_and_hann_cancellation.2.1,
    r6_guard_ks1_boxcar_sidelobe_and_hann_cancellation.2.2.2,
    uspOneLevelDensity_identities.2.2.1, heckeLFunction_deLaValleePoussin_zero_free⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.KatzSarnakGRH8SymplecticFamilyBridge
