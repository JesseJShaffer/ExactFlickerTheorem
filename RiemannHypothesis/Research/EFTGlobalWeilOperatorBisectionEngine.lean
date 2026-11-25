module

public import Operations.OMC.NegativePseudoPrimeParityBridge
public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
public import RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
public import RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
public import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
public import RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
public import RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
public import RiemannHypothesis.Research.EFTGlobalWeilBasisAndTailEngine
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilOperatorBisectionEngine

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilBasisAndTailEngine

@[expose] public section

/-!
# `GRH26` (Lane G4, Part 2): Schur Overlap, `lcmAnchor`, `GRH8` Split & Quartet Countercase
Completes Lane G4 on top of `EFTGlobalWeilBasisAndTailEngine`: Schur overlap `schurRowBound` & tail
transfer (Thm 4), `lcmAnchorB` Abel-Stieltjes + `PosDef` transfer + `GRH5.5` contract (Thm 5),
`GRH8` 3-way depth split + `Z/4Z` quarter-turn + `#140` parity immunity (Thm 6), and off-line
quartet dipole refutation + global finite-window critical-line `iff` (Thm 7).
-/

-- ============================================================================
-- SECTION 3: SCHUR OVERLAP MATRIX & RAYLEIGH-QUOTIENT MARGIN TRANSFER
-- ============================================================================

/-- Symmetric overlap matrix `A_{j,k} = exp(-(t_j - t_k)^2 / (8 alpha))`. -/
noncomputable def gaussOverlapMatrix (N : ℕ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k => Real.exp (-((t j - t k) ^ 2) / (8 * α))

/-- Row `j` sum of `gaussOverlapMatrix`. -/
noncomputable def schurRowSum {N : ℕ} (α : ℝ) (t : Fin N → ℝ) (j : Fin N) : ℝ :=
  ∑ k : Fin N, Real.exp (-((t j - t k) ^ 2) / (8 * α))

/-- Schur max row-sum bound `max_j sum_k A_{j,k}` (with `0` for `N = 0`). -/
noncomputable def schurRowBound {N : ℕ} (α : ℝ) (t : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.sup' h (schurRowSum α t)
  else 0

/-- **Theorem 4 (`GRH26.4` — Schur Overlap `l2` Bound & Multi-Frequency Tail Transfer):** -/
theorem multiFreqGaussianConv_l2_schur_bound {N : ℕ} {α : ℝ} (hα : 0 < α) (t : Fin N → ℝ) :
    (0 ≤ schurRowBound α t ∧
      schurRowBound α t ≤ ∑ j : Fin N, ∑ k : Fin N, Real.exp (-((t j - t k) ^ 2) / (8 * α))) ∧
    (∀ (c : Fin N → ℂ) (y : ℝ),
      ‖multiFreqGaussianConv Finset.univ α t c y‖ ≤
        Real.sqrt (Real.pi / (2 * α)) * schurRowBound α t * Real.exp (-(α / 2) * y ^ 2) *
          (∑ j : Fin N, ‖c j‖ ^ 2)) ∧
    (∀ (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) → ∀ {B : ℕ}, 2 ≤ B → 1 / 2 < α * Real.log (B : ℝ) →
      ∀ c : Fin N → ℂ,
        Summable (fun n : ℕ => ‖primePowerWeilTerm χZ (multiFreqGaussianConv Finset.univ α t c) n‖) ∧
        ‖primePowerWeilTail B χZ (multiFreqGaussianConv Finset.univ α t c)‖ ≤
          weilTailChebyshevAbelBound α (schurRowBound α t) B * (∑ j : Fin N, ‖c j‖ ^ 2)) := by
  have hS_nn : 0 ≤ schurRowBound α t := by
    unfold schurRowBound; split_ifs with hne
    · obtain ⟨j₀, hj₀⟩ := hne
      exact (Finset.sum_nonneg fun k _ => (Real.exp_pos _).le).trans (Finset.le_sup' (schurRowSum α t) hj₀)
    · exact le_rfl
  have hS_sum : schurRowBound α t ≤ ∑ j : Fin N, ∑ k : Fin N, Real.exp (-((t j - t k) ^ 2) / (8 * α)) := by
    unfold schurRowBound; split_ifs with hne
    · refine Finset.sup'_le hne (schurRowSum α t) fun j _ => ?_
      unfold schurRowSum
      exact Finset.single_le_sum (f := fun i : Fin N => ∑ k : Fin N, Real.exp (-((t i - t k) ^ 2) / (8 * α)))
        (fun i _ => Finset.sum_nonneg fun k _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hL2 : ∀ (c : Fin N → ℂ) (y : ℝ),
      ‖multiFreqGaussianConv Finset.univ α t c y‖ ≤
        Real.sqrt (Real.pi / (2 * α)) * schurRowBound α t * Real.exp (-(α / 2) * y ^ 2) *
          (∑ j : Fin N, ‖c j‖ ^ 2) := by
    intro c y
    let A : Fin N → Fin N → ℝ := fun j k => Real.exp (-((t j - t k) ^ 2) / (8 * α))
    have hA_symm : ∀ j k : Fin N, A j k = A k j := fun j k => by dsimp only [A]; congr 2; ring
    have hnorm_sum : ‖multiFreqGaussianConv Finset.univ α t c y‖ ≤
        Real.sqrt (Real.pi / (2 * α)) * Real.exp (-(α / 2) * y ^ 2) *
          (∑ j : Fin N, ∑ k : Fin N, ‖c j‖ * ‖c k‖ * A j k) := by
      unfold multiFreqGaussianConv weilBasisConvPair
      refine (norm_sum_le Finset.univ _).trans ?_
      have hsub : ∀ j : Fin N, ‖∑ k : Fin N, c j * starRingEnd ℂ (c k) *
          (((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) *
            Complex.exp (-(((t j - t k : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ))) *
            Complex.exp (-(((α / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) -
              Complex.I * (((t j + t k) / 2 : ℝ) : ℂ) * (y : ℂ)))‖ ≤
          Real.sqrt (Real.pi / (2 * α)) * Real.exp (-(α / 2) * y ^ 2) *
            ∑ k : Fin N, ‖c j‖ * ‖c k‖ * A j k := fun j => by
        refine (norm_sum_le Finset.univ _).trans ?_; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, Complex.norm_exp]
        have hre1 : (-(((t j - t k : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ))).re = -((t j - t k) ^ 2) / (8 * α) := by
          rw [show -(((t j - t k : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ)) =
            ((-((t j - t k) ^ 2) / (8 * α) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
        have hre2 : (-(((α / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) -
            Complex.I * (((t j + t k) / 2 : ℝ) : ℂ) * (y : ℂ)).re = -(α / 2) * y ^ 2 := by
          simp [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, sq]
        rw [hre1, hre2]; dsimp only [A]; exact le_of_eq (by ring)
      calc ∑ j : Fin N, ‖∑ k : Fin N, _‖
          ≤ ∑ j : Fin N, Real.sqrt (Real.pi / (2 * α)) * Real.exp (-(α / 2) * y ^ 2) *
              ∑ k : Fin N, ‖c j‖ * ‖c k‖ * A j k := Finset.sum_le_sum fun j _ => hsub j
        _ = _ := by rw [← Finset.mul_sum]
    have hschur : ∑ j : Fin N, ∑ k : Fin N, ‖c j‖ * ‖c k‖ * A j k ≤ schurRowBound α t * (∑ j : Fin N, ‖c j‖ ^ 2) := by
      have h1 : ∑ j : Fin N, ∑ k : Fin N, ‖c j‖ * ‖c k‖ * A j k ≤
          (∑ j : Fin N, ∑ k : Fin N, ‖c j‖ ^ 2 * A j k) / 2 +
            (∑ j : Fin N, ∑ k : Fin N, ‖c k‖ ^ 2 * A j k) / 2 := by
        rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_le_sum fun k _ => ?_
        have hsq : 0 ≤ (‖c j‖ - ‖c k‖) ^ 2 := sq_nonneg _
        have hAjk : 0 ≤ A j k := (Real.exp_pos _).le
        nlinarith
      have hswap : ∑ j : Fin N, ∑ k : Fin N, ‖c k‖ ^ 2 * A j k = ∑ j : Fin N, ∑ k : Fin N, ‖c j‖ ^ 2 * A j k := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hA_symm]
      have hsum_row : ∑ j : Fin N, ∑ k : Fin N, ‖c j‖ ^ 2 * A j k ≤ schurRowBound α t * (∑ j : Fin N, ‖c j‖ ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.mul_sum, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        unfold schurRowBound; split_ifs with hne
        · exact Finset.le_sup' (schurRowSum α t) (Finset.mem_univ j)
        · exact False.elim (hne ⟨j, Finset.mem_univ j⟩)
      linarith
    refine hnorm_sum.trans ((mul_le_mul_of_nonneg_left hschur
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).trans_eq (by ring))
  refine ⟨⟨hS_nn, hS_sum⟩, hL2, fun χZ hχ {B} hB hcond c => ?_⟩
  set A_norm : ℝ := schurRowBound α t * (∑ j : Fin N, ‖c j‖ ^ 2)
  have hA_nn : 0 ≤ A_norm := mul_nonneg hS_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hgb : ∀ n : ℕ, B + 1 ≤ n →
      ‖multiFreqGaussianConv Finset.univ α t c (Real.log (n : ℝ))‖ ≤
        Real.sqrt (Real.pi / (2 * α)) * A_norm * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧
      ‖multiFreqGaussianConv Finset.univ α t c (-Real.log (n : ℝ))‖ ≤
        Real.sqrt (Real.pi / (2 * α)) * A_norm * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) := fun n _ => by
    refine ⟨(hL2 c (Real.log (n : ℝ))).trans_eq (by dsimp only [A_norm]; ring), ?_⟩
    have h2 := hL2 c (-Real.log (n : ℝ)); rw [neg_sq] at h2
    exact h2.trans_eq (by dsimp only [A_norm]; ring)
  have hres := (primePowerWeilTail_elem_and_chebyshev_abel_bounds hα χZ hχ _ hB).2.1 A_norm hA_nn hgb hcond
  refine ⟨hres.1, hres.2.2.trans_eq ?_⟩
  unfold weilTailChebyshevAbelBound; dsimp only [A_norm]; ring

private theorem hermitian_dotProduct_im_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (c : Fin N → ℂ) : (star c ⬝ᵥ M.mulVec c).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change (starRingEnd ℂ) (∑ i : Fin N, star c i * ∑ j : Fin N, M i j * c j) =
    ∑ i : Fin N, star c i * ∑ j : Fin N, M i j * c j
  simp only [map_sum, map_mul, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hij : starRingEnd ℂ (M k j) = M j k := congrFun (congrFun hM.eq j) k
  have hc : starRingEnd ℂ (star (c k)) = c k := star_star (c k)
  have hj : star (c j) = starRingEnd ℂ (c j) := rfl
  rw [hij, hc, hj]; ring

/-- **Theorem 5 (`GRH26.5` — `lcmAnchorB` Abel-Stieltjes Identity & Rayleigh Margin Transfer):** -/
theorem rayleigh_margin_transfer_from_lcmAnchor_prefix :
    (∀ {B : ℕ}, 2 ≤ B → ∀ (H : ℕ → ℂ),
      (∑ n ∈ Finset.Icc 2 B, ((singleSourceVonMangoldtR n : ℝ) : ℂ) * H n) =
        ((Real.log (lcmAnchorB B : ℝ) : ℝ) : ℂ) * H B -
        ∑ n ∈ Finset.Icc 2 (B - 1), ((Real.log (lcmAnchorB n : ℝ) : ℝ) : ℂ) * (H (n + 1) - H n)) ∧
    (∀ n : ℕ, ((Real.log (lcmAnchorB n : ℝ) : ℝ) : ℂ) =
      thetaDepthOneChi (1 : DirichletCharacter ℂ 1) n +
      ((Real.log (lcmAnchorB (Nat.sqrt n) : ℝ) : ℝ) : ℂ) +
      oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) n) ∧
    (∀ {N : ℕ} (W_prefix W_tail : Matrix (Fin N) (Fin N) ℂ) (hHerm : (W_prefix + W_tail).IsHermitian)
      {lmin C_tail : ℝ}, 0 < lmin → C_tail < lmin →
      (∀ c : Fin N → ℂ, lmin * (∑ j : Fin N, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ W_prefix.mulVec c).re) →
      (∀ c : Fin N → ℂ, ‖star c ⬝ᵥ W_tail.mulVec c‖ ≤ C_tail * (∑ j : Fin N, ‖c j‖ ^ 2)) →
      (∀ c : Fin N → ℂ, (lmin - C_tail) * (∑ j : Fin N, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ (W_prefix + W_tail).mulVec c).re) ∧
      (W_prefix + W_tail).PosDef ∧ ∀ i : Fin N, 0 < hHerm.eigenvalues i) ∧
    (∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (ρ : ℕ → ℂ) (m : ℕ → ℕ) (Q_weil : (ℕ → ℂ) → ℝ),
      (∀ k : ℕ, (ρ k).re = 1 / 2) →
      (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) →
        Q_weil f = ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) →
      TrueWeilExplicitFormulaContract Q_weil
        (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      WeilExplicitPositivityContract Q_weil) := by
  have hlog_psi : ∀ n : ℕ, Real.log (lcmAnchorB n : ℝ) = Chebyshev.psi (n : ℝ) := fun n => by
    unfold lcmAnchorB; exact (Chebyshev.psi_eq_log_lcmUpto n).symm
  have hlog_psiC : ∀ n : ℕ, ((Real.log (lcmAnchorB n : ℝ) : ℝ) : ℂ) = psiChi (1 : DirichletCharacter ℂ 1) n := by
    intro n; rw [hlog_psi n, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia),
      show ArithmeticFunction.vonMangoldt 0 = 0 by simp, zero_add, Complex.ofReal_sum]
    unfold psiChi; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subsingleton.elim (k : ZMod 1) 1, map_one, one_mul, singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]
  have h_abel : ∀ {B : ℕ}, 2 ≤ B → ∀ (H : ℕ → ℂ),
      (∑ n ∈ Finset.Icc 2 B, ((singleSourceVonMangoldtR n : ℝ) : ℂ) * H n) =
        ((Real.log (lcmAnchorB B : ℝ) : ℝ) : ℂ) * H B -
        ∑ n ∈ Finset.Icc 2 (B - 1), ((Real.log (lcmAnchorB n : ℝ) : ℝ) : ℂ) * (H (n + 1) - H n) := by
    intro B hB H
    induction B, hB using Nat.le_induction with
    | base =>
      have h1 : Real.log (lcmAnchorB 1 : ℝ) = 0 := by
        rw [hlog_psi 1, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        have hset : Finset.Icc 0 1 = {0, 1} := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; lia
        rw [hset, Finset.sum_pair (by norm_num)]; simp
      have hstep : ((singleSourceVonMangoldtR 2 : ℝ) : ℂ) = ((Real.log (lcmAnchorB 2 : ℝ) : ℝ) : ℂ) := by
        have hs := psi_step_eq_vm (n := 2) (by norm_num)
        rw [← hlog_psi 2, show (2 - 1 : ℕ) = 1 by norm_num, ← hlog_psi 1, h1, sub_zero] at hs
        rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1, hs]
      rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, sub_zero, hstep]
    | succ m hm ih =>
      have hsplit1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hsplit2 : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      rw [hsplit1, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), ih,
        Nat.add_sub_cancel, hsplit2, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia)]
      have hs := psi_step_eq_vm (n := m + 1) (by lia)
      rw [Nat.add_sub_cancel, ← hlog_psi (m + 1), ← hlog_psi m] at hs
      rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1, ← hs]; push_cast; ring
  have h_split3 : ∀ n : ℕ, ((Real.log (lcmAnchorB n : ℝ) : ℝ) : ℂ) =
      thetaDepthOneChi (1 : DirichletCharacter ℂ 1) n +
      ((Real.log (lcmAnchorB (Nat.sqrt n) : ℝ) : ℝ) : ℂ) +
      oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) n := fun n => by
    have h8 := (psiChi_exact_three_way_even_depth_split (1 : DirichletCharacter ℂ 1) n).1
    rw [one_pow] at h8; rwa [← hlog_psiC n, ← hlog_psiC (Nat.sqrt n)] at h8
  refine ⟨h_abel, h_split3, ?_, fun N_cut {α} hα t₀ ρ m Q_weil hcrit hid => ?_⟩
  · intro N W_prefix W_tail hHerm lmin C_tail hl_pos h_gap h_pref h_tail
    have hray : ∀ c : Fin N → ℂ, (lmin - C_tail) * (∑ j : Fin N, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ (W_prefix + W_tail).mulVec c).re := fun c => by
      have hadd : (star c ⬝ᵥ (W_prefix + W_tail).mulVec c).re =
          (star c ⬝ᵥ W_prefix.mulVec c).re + (star c ⬝ᵥ W_tail.mulVec c).re := by
        rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      have hre_ge : -‖star c ⬝ᵥ W_tail.mulVec c‖ ≤ (star c ⬝ᵥ W_tail.mulVec c).re := by
        have := Complex.re_le_norm (-(star c ⬝ᵥ W_tail.mulVec c))
        rw [Complex.neg_re, norm_neg] at this; linarith
      linarith [h_pref c, h_tail c]
    have hPos : (W_prefix + W_tail).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun c hc => ?_
      have hc_sum_pos : 0 < ∑ j : Fin N, ‖c j‖ ^ 2 := by
        by_contra hle; push Not at hle
        have h0 : ∀ j : Fin N, ‖c j‖ ^ 2 = 0 := fun j =>
          le_antisymm (le_trans (Finset.single_le_sum (f := fun x : Fin N => ‖c x‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hle) (sq_nonneg _)
        exact hc (funext fun j => norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 j)))
      have hre_pos : 0 < (star c ⬝ᵥ (W_prefix + W_tail).mulVec c).re :=
        lt_of_lt_of_le (mul_pos (sub_pos.mpr h_gap) hc_sum_pos) (hray c)
      rw [Complex.lt_def]; exact ⟨hre_pos, (hermitian_dotProduct_im_zero hHerm c).symm⟩
    exact ⟨hray, hPos, hHerm.posDef_iff_eigenvalues_pos.mp hPos⟩
  · exact (guinandWeil_criticalLine_discharges_trueWeilExplicitFormulaContract N_cut hα t₀ ρ m Q_weil).1 hcrit hid

-- ============================================================================
-- SECTION 4: `GRH8` 3-WAY DEPTH MATRIX SPLIT & `#140`/`#148`/`GRH6` BRIDGE
-- ============================================================================

/-- Entry `(j, k)` of the `N x N` prime-power Weil matrix (`none`: full sum; `some B`: prefix `[0, B)`). -/
noncomputable def weilPrimeGramEntry (B_opt : Option ℕ) (χZ : ℕ → ℂ) (α tj tk : ℝ) : ℂ :=
  match B_opt with
  | none => primePowerWeilSum χZ (weilBasisConvPair α tj tk)
  | some B => ∑ n ∈ Finset.range B, primePowerWeilTerm χZ (weilBasisConvPair α tj tk) n

/-- Full prime-power Weil Gram matrix on `Fin N x Fin N`. -/
noncomputable def weilGramPrimeMatrix (N : ℕ) (χZ : ℕ → ℂ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => primePowerWeilSum χZ (weilBasisConvPair α (t j) (t k))

/-- `GRH8` Depth-1 primary-prime Weil Gram matrix (`n.Prime`). -/
noncomputable def weilGramDepth1Matrix (N : ℕ) (χZ : ℕ → ℂ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => ∑' n : ℕ, if n.Prime then primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n else 0

/-- `GRH8` Even-depth prime-square Weil Gram matrix (`isEvenPrimePow n`). -/
noncomputable def weilGramEvenSqMatrix (N : ℕ) (χZ : ℕ → ℂ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => ∑' n : ℕ, if isEvenPrimePow n then primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n else 0

/-- `GRH8` Odd-depth `>= 3` Weil Gram matrix (`isOddPrimePowGeThree n`). -/
noncomputable def weilGramOddGe3Matrix (N : ℕ) (χZ : ℕ → ℂ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => ∑' n : ℕ, if isOddPrimePowGeThree n then primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n else 0

/-- `Z/4Z` quarter-turn filtered Weil Gram matrix (`Big-Omega(n) = r mod 4`). -/
noncomputable def weilGramZ4Matrix (r N : ℕ) (χZ : ℕ → ℂ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => primePowerWeilSum (quarterTurnChannelFilter r χZ) (weilBasisConvPair α (t j) (t k))

/-- Reindexed `1 / m`-damped squared-character double-frequency term for the even-depth Weil wave. -/
noncomputable def weilEvenSquareTerm (χZ : ℕ → ℂ) (g : ℝ → ℂ) (m : ℕ) : ℂ :=
  if isSingleSourceFlicker m then
    -((singleSourceVonMangoldtR m : ℝ) : ℂ) / ((m : ℝ) : ℂ) *
      (χZ m ^ 2 * g (2 * Real.log (m : ℝ)) + starRingEnd ℂ (χZ m ^ 2) * g (-(2 * Real.log (m : ℝ))))
  else 0

private theorem basisPair_summable {α : ℝ} (hα : 0 < α) (tj tk : ℝ) (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1) :
    Summable (fun n : ℕ => ‖primePowerWeilTerm χZ (weilBasisConvPair α tj tk) n‖) := by
  let u : ℂ := Complex.exp (-(((tj - tk : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ)))
  let g₀ := shiftedGaussianConv ({()} : Finset Unit) α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1)
  have hbase := (primePowerWeilSum_summable_and_6fact_bisection ({()} : Finset Unit) hα ((tj + tk) / 2)
    (fun _ => 0) (fun _ => 1) χZ hχ).2.1
  have hrel : ∀ y : ℝ, weilBasisConvPair α tj tk y = u * g₀ y := fun y => by
    unfold weilBasisConvPair g₀ shiftedGaussianConv u
    simp only [Finset.sum_singleton, map_one, one_mul, sub_self, sub_zero]; ring
  refine (hbase.mul_left ‖u‖).congr fun n => ?_
  unfold primePowerWeilTerm; split_ifs with hss
  · have h1 := hrel (Real.log (n : ℝ)); have h2 := hrel (-Real.log (n : ℝ))
    dsimp only [g₀] at h1 h2; rw [h1, h2]
    have hfac : -((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (χZ n * (u * shiftedGaussianConv ({()} : Finset Unit) α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (Real.log (n : ℝ))) +
         starRingEnd ℂ (χZ n) * (u * shiftedGaussianConv ({()} : Finset Unit) α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (-Real.log (n : ℝ)))) =
        u * (-((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (χZ n * shiftedGaussianConv ({()} : Finset Unit) α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (Real.log (n : ℝ)) +
           starRingEnd ℂ (χZ n) * shiftedGaussianConv ({()} : Finset Unit) α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (-Real.log (n : ℝ)))) := by ring
    simp only [hfac, norm_mul]
  · simp

private theorem prime_pow_inj_loc2 {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 1 ≤ a) (h : p ^ a = q ^ b) : p = q ∧ a = b := by
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (by rw [← h]; exact dvd_pow_self p (by lia)))
  subst hpq; exact ⟨rfl, Nat.pow_right_injective hp.two_le h⟩

private theorem primePow_trichotomy_loc2 {n : ℕ} (hn : IsPrimePow n) :
    (n.Prime ∧ ¬ isEvenPrimePow n ∧ ¬ isOddPrimePowGeThree n) ∨
    (¬ n.Prime ∧ isEvenPrimePow n ∧ ¬ isOddPrimePowGeThree n) ∨
    (¬ n.Prime ∧ ¬ isEvenPrimePow n ∧ isOddPrimePowGeThree n) := by
  rw [isPrimePow_nat_iff] at hn; obtain ⟨p, k, hp, hk_pos, rfl⟩ := hn
  by_cases hk1 : k = 1
  · subst hk1; rw [pow_one]; left
    refine ⟨hp, fun ⟨q, m, hq, _, hEq⟩ => by have := (prime_pow_inj_loc2 hp hq le_rfl (by simpa using hEq)).2; lia,
      fun ⟨q, m, hq, _, _, hEq⟩ => by have := (prime_pow_inj_loc2 hp hq le_rfl (by simpa using hEq)).2; lia⟩
  · by_cases hev : k % 2 = 0
    · right; left
      refine ⟨fun hpr => by have := (prime_pow_inj_loc2 hp hpr (by lia) (show p ^ k = (p ^ k) ^ 1 by simp)).2; lia,
        ⟨p, k / 2, hp, by lia, by rw [show 2 * (k / 2) = k by lia]⟩,
        fun ⟨q, m, hq, _, hmod, hEq⟩ => by have := (prime_pow_inj_loc2 hp hq (by lia) hEq).2; lia⟩
    · right; right
      refine ⟨fun hpr => by have := (prime_pow_inj_loc2 hp hpr (by lia) (show p ^ k = (p ^ k) ^ 1 by simp)).2; lia,
        fun ⟨q, m, hq, _, hEq⟩ => by have := (prime_pow_inj_loc2 hp hq (by lia) hEq).2; lia,
        ⟨p, k, hp, by lia, by lia, rfl⟩⟩

/-- **Theorem 6 (`GRH26.6` — `GRH8` 3-Way Depth Matrix Split + `#140`/`#148`/`GRH6` Parity & Quarter-Turn Bridge):** -/
theorem weil_gram_matrix_grh8_depth_split_and_z4_parity_bridge
    {N : ℕ} {α : ℝ} (hα : 0 < α) (t : Fin N → ℝ) (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1) :
    (weilGramPrimeMatrix N χZ α t).IsHermitian ∧
    (∀ c : Fin N → ℂ, star c ⬝ᵥ (weilGramPrimeMatrix N χZ α t).mulVec c =
      primePowerWeilSum χZ (multiFreqGaussianConv Finset.univ α t c)) ∧
    weilGramPrimeMatrix N χZ α t =
      weilGramDepth1Matrix N χZ α t + weilGramEvenSqMatrix N χZ α t + weilGramOddGe3Matrix N χZ α t ∧
    ((∀ m : ℕ, χZ (m * m) = χZ m ^ 2) → ∀ j k : Fin N,
      weilGramEvenSqMatrix N χZ α t j k = ∑' m : ℕ, weilEvenSquareTerm χZ (weilBasisConvPair α (t j) (t k)) m) ∧
    weilGramPrimeMatrix N χZ α t = ∑ r ∈ Finset.range 4, weilGramZ4Matrix r N χZ α t ∧
    (∀ (w : ℕ → ℂ), (∀ n : ℕ, ‖w n‖ ≤ 1) → ∀ {s : ℂ}, (1 / 3 : ℝ) < s.re →
      Summable (fun n : ℕ => ‖quarterTurnCriticalStripRemainderTerm w s n‖)) ∧
    (∀ (T : ℕ) (E : ℤ), T % 2 ≠ 0 → T % 3 ≠ 0 →
      (-((T * T : ℕ) : ℤ)) % 6 = 5 ∧
      (E % 6 = 4 → signedOMCComplement E ((T * T : ℕ) : ℤ) % 3 = 0 ∧
        (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card = 8)) := by
  have hterm_conj : ∀ (tj tk y : ℝ), starRingEnd ℂ (weilBasisConvPair α tj tk y) = weilBasisConvPair α tj tk (-y) := fun tj tk y => by
    unfold weilBasisConvPair
    simp only [map_mul, map_div₀, map_neg, map_pow, map_sub, map_ofNat, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  have hterm_symm : ∀ (tj tk y : ℝ), weilBasisConvPair α tk tj y = weilBasisConvPair α tj tk y := fun tj tk y => by
    unfold weilBasisConvPair; congr 2 <;> [congr 2; congr 1] <;> push_cast <;> ring
  have h_herm : (weilGramPrimeMatrix N χZ α t).IsHermitian := by
    ext j k; simp only [Matrix.conjTranspose_apply, weilGramPrimeMatrix, Matrix.of_apply]
    change starRingEnd ℂ (primePowerWeilSum χZ (weilBasisConvPair α (t k) (t j))) =
      primePowerWeilSum χZ (weilBasisConvPair α (t j) (t k))
    unfold primePowerWeilSum; rw [Complex.conj_tsum]
    refine tsum_congr fun n => ?_; unfold primePowerWeilTerm; split_ifs with hss
    · rw [map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, map_add, map_mul, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, hterm_conj, hterm_conj, neg_neg,
        hterm_symm (t k) (t j) (-Real.log (n : ℝ)), hterm_symm (t k) (t j) (Real.log (n : ℝ))]
      ring
    · simp
  have h_quad : ∀ c : Fin N → ℂ, star c ⬝ᵥ (weilGramPrimeMatrix N χZ α t).mulVec c =
      primePowerWeilSum χZ (multiFreqGaussianConv Finset.univ α t c) := by
    intro c
    have hs_jk : ∀ j k : Fin N, Summable (fun n : ℕ => c j * starRingEnd ℂ (c k) *
        primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n) := fun j k =>
      (Summable.of_norm (basisPair_summable hα (t j) (t k) χZ hχ)).mul_left _
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : (∑ k : Fin N, ∑ j : Fin N, star (c j) * (weilGramPrimeMatrix N χZ α t j k * c k)) =
        ∑ k : Fin N, ∑ j : Fin N, ∑' n : ℕ, c k * starRingEnd ℂ (c j) *
          primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) n := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      unfold weilGramPrimeMatrix primePowerWeilSum; simp only [Matrix.of_apply]
      rw [← tsum_mul_right, ← tsum_mul_left]; refine tsum_congr fun n => ?_
      have hsymm : primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n =
          primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) n := by
        unfold primePowerWeilTerm; split_ifs <;> simp [hterm_symm]
      have hsc : star (c j) = starRingEnd ℂ (c j) := rfl
      rw [hsymm, hsc]; ring
    rw [h1]
    have h2 : (∑ k : Fin N, ∑ j : Fin N, ∑' n : ℕ, c k * starRingEnd ℂ (c j) *
          primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) n) =
        ∑' n : ℕ, ∑ k : Fin N, ∑ j : Fin N, c k * starRingEnd ℂ (c j) *
          primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) n := by
      simp_rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => hs_jk _ j)]
      exact (Summable.tsum_finsetSum (s := Finset.univ) fun k _ => summable_sum fun j _ => hs_jk k j).symm
    rw [h2]; unfold primePowerWeilSum; refine tsum_congr fun n => ?_
    unfold primePowerWeilTerm multiFreqGaussianConv; split_ifs with hss
    · simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;>
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    · simp
  have h_split3 : weilGramPrimeMatrix N χZ α t =
      weilGramDepth1Matrix N χZ α t + weilGramEvenSqMatrix N χZ α t + weilGramOddGe3Matrix N χZ α t := by
    ext j k
    simp only [Matrix.add_apply, weilGramPrimeMatrix, weilGramDepth1Matrix, weilGramEvenSqMatrix,
      weilGramOddGe3Matrix, Matrix.of_apply]
    have hnorm_sum := basisPair_summable hα (t j) (t k) χZ hχ
    have hsub : ∀ {P : ℕ → Prop} [DecidablePred P],
        Summable (fun n : ℕ => if P n then primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n else 0) :=
      fun {P} _ => Summable.of_norm_bounded hnorm_sum fun n => by split_ifs <;> simp
    unfold primePowerWeilSum
    rw [← (hsub (P := Nat.Prime)).tsum_add (hsub (P := isEvenPrimePow)),
      ← ((hsub (P := Nat.Prime)).add (hsub (P := isEvenPrimePow))).tsum_add (hsub (P := isOddPrimePowGeThree))]
    refine tsum_congr fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; have h0 : primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) 0 = 0 := by
        unfold primePowerWeilTerm; simp [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]
      simp [h0]
    · by_cases hss : isSingleSourceFlicker n = true
      · have hpp : IsPrimePow n := by
          obtain ⟨p, e, hp, he, rfl⟩ := (isSingleSourceFlicker_iff_primePow (Nat.pos_of_ne_zero hn0)).mp hss
          exact hp.isPrimePow.pow (by lia)
        rcases primePow_trichotomy_loc2 hpp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
      · have h0 : primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n = 0 := by
          unfold primePowerWeilTerm; simp [Bool.eq_false_iff.mpr hss]
        simp [h0]
  have h_even : (∀ m : ℕ, χZ (m * m) = χZ m ^ 2) → ∀ j k : Fin N,
      weilGramEvenSqMatrix N χZ α t j k = ∑' m : ℕ, weilEvenSquareTerm χZ (weilBasisConvPair α (t j) (t k)) m := by
    intro hsq j k; unfold weilGramEvenSqMatrix; simp only [Matrix.of_apply]
    have hinj : Function.Injective (fun m : ℕ => m ^ 2) := fun a b hab => by
      have : a * a = b * b := by simpa [sq] using hab
      nlinarith
    have hsurj : ∀ n : ℕ, (if isEvenPrimePow n then primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n else 0) ≠ 0 →
        ∃ m : ℕ, m ^ 2 = n := fun n hne => by
      by_cases hev : isEvenPrimePow n
      · obtain ⟨p, m, _, _, rfl⟩ := hev; exact ⟨p ^ m, by rw [← pow_mul, mul_comm]⟩
      · exact False.elim (hne (by simp [hev]))
    rw [← Function.Injective.tsum_eq
      (f := fun n : ℕ => if isEvenPrimePow n then primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n else 0)
      hinj hsurj]
    refine tsum_congr fun m => ?_; unfold weilEvenSquareTerm primePowerWeilTerm
    by_cases hm0 : m = 0
    · subst hm0; simp [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]
    · by_cases hss : isSingleSourceFlicker m = true
      · obtain ⟨p, e, hp, he, rfl⟩ := (isSingleSourceFlicker_iff_primePow (Nat.pos_of_ne_zero hm0)).mp hss
        have hsq_pow : (p ^ e) ^ 2 = p ^ (2 * e) := by rw [← pow_mul, mul_comm]
        have hev : isEvenPrimePow ((p ^ e) ^ 2) := ⟨p, e, hp, he, hsq_pow⟩
        have hss2 : isSingleSourceFlicker ((p ^ e) ^ 2) = true :=
          (isSingleSourceFlicker_iff_primePow (by rw [hsq_pow]; exact Nat.one_le_pow _ _ hp.pos)).mpr
            ⟨p, 2 * e, hp, by lia, hsq_pow⟩
        have hvm : singleSourceVonMangoldtR ((p ^ e) ^ 2) = singleSourceVonMangoldtR (p ^ e) := by
          rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1,
            singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1, hsq_pow,
            ArithmeticFunction.vonMangoldt_apply_pow (by lia), ArithmeticFunction.vonMangoldt_apply_pow (by lia)]
        have hsqrt : Real.sqrt (((p ^ e) ^ 2 : ℕ) : ℝ) = ((p ^ e : ℕ) : ℝ) := by push_cast; exact Real.sqrt_sq (by positivity)
        have hlog : Real.log (((p ^ e) ^ 2 : ℕ) : ℝ) = 2 * Real.log ((p ^ e : ℕ) : ℝ) := by push_cast; rw [Real.log_pow]; norm_num
        have hchi : χZ ((p ^ e) ^ 2) = χZ (p ^ e) ^ 2 := by rw [sq]; exact hsq (p ^ e)
        simp only [hev, hss, hss2, ↓reduceIte]; rw [hvm, hsqrt, hlog, hchi]
      · have hfalse : isSingleSourceFlicker m = false := Bool.eq_false_iff.mpr hss
        have hnev : ¬ isEvenPrimePow (m ^ 2) := fun ⟨p, e, hp, he, hEq⟩ =>
          hss ((isSingleSourceFlicker_iff_primePow (Nat.pos_of_ne_zero hm0)).mpr
            ⟨p, e, hp, he, hinj (by dsimp only; rw [hEq, ← pow_mul, mul_comm])⟩)
        simp [hfalse, hnev]
  have h_z4 : weilGramPrimeMatrix N χZ α t = ∑ r ∈ Finset.range 4, weilGramZ4Matrix r N χZ α t := by
    ext j k; simp only [Matrix.sum_apply, weilGramPrimeMatrix, weilGramZ4Matrix, Matrix.of_apply]
    have hχ_f : ∀ r n : ℕ, ‖quarterTurnChannelFilter r χZ n‖ ≤ 1 := fun r n => by
      unfold quarterTurnChannelFilter; split_ifs <;> [exact hχ n; simp]
    have hs_f : ∀ r : ℕ, Summable (fun n : ℕ => primePowerWeilTerm (quarterTurnChannelFilter r χZ)
        (weilBasisConvPair α (t j) (t k)) n) :=
      fun r => Summable.of_norm (basisPair_summable hα (t j) (t k) _ (hχ_f r))
    unfold primePowerWeilSum; rw [← Summable.tsum_finsetSum (s := Finset.range 4) (fun r _ => hs_f r)]
    refine tsum_congr fun n => ?_; unfold primePowerWeilTerm; split_ifs with hss
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← map_sum, z4_quarterTurn_dft_indicator_and_unitary_toeplitz_psd.2.2.2.1 χZ n]
    · simp
  refine ⟨h_herm, h_quad, h_split3, h_even, h_z4,
    fun w hw s hs => (quarterTurn_criticalStrip_remainder_summable w hw hs).2, fun T E h2 h3 =>
      ⟨neg_rough_pseudosquare_mod_six_eq_five T h2 h3, fun hE =>
        ⟨omc_upper_pseudosquare_absorbed_by_threevens_of_mod6_eq_four E hE T h2 h3,
         mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four E hE⟩⟩⟩

-- ============================================================================
-- SECTION 5: COUNTERCASE-PROVES-FORWARD-CASE OFF-LINE QUARTET REFUTATION
-- ============================================================================

private theorem dipole_upper_eval (α σ γ₀ δ : ℝ) (hα : 0 < α) (w : ℂ) (hw_re : w.re ^ 2 = σ ^ 2)
    (hw_im : w.im = γ₀) :
    multiFreqGaussianWeilKernel Finset.univ α ![γ₀ - δ / 2, γ₀ + δ / 2] ![1, -1] w =
      ((-(4 * Real.pi / α) * Real.exp ((4 * σ ^ 2 - δ ^ 2) / (8 * α)) *
        Real.sin (σ * δ / (4 * α)) ^ 2 : ℝ) : ℂ) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [weilKernel_factor, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul, map_one, map_neg, ← sub_eq_add_neg]
  set A : ℝ := (4 * σ ^ 2 - δ ^ 2) / (16 * α)
  set θ : ℝ := w.re * δ / (4 * α)
  have hreC : (w.re : ℂ) ^ 2 = (σ : ℂ) ^ 2 := by exact_mod_cast hw_re
  have hz0 : (w - Complex.I * ((γ₀ - δ / 2 : ℝ) : ℂ)) ^ 2 / (4 * (α : ℂ)) = (A : ℂ) + (θ : ℂ) * Complex.I := by
    rw [show w - Complex.I * ((γ₀ - δ / 2 : ℝ) : ℂ) = (w.re : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ) from by
      apply Complex.ext <;> simp [hw_im]]
    dsimp only [A, θ]; push_cast
    calc ((w.re : ℂ) + Complex.I * ((δ : ℂ) / 2)) ^ 2 / (4 * (α : ℂ))
        = ((w.re : ℂ) ^ 2 + Complex.I ^ 2 * ((δ : ℂ) / 2) ^ 2 + (w.re : ℂ) * (δ : ℂ) * Complex.I) / (4 * (α : ℂ)) := by ring
      _ = ((σ : ℂ) ^ 2 - ((δ : ℂ) / 2) ^ 2 + (w.re : ℂ) * (δ : ℂ) * Complex.I) / (4 * (α : ℂ)) := by rw [Complex.I_sq, hreC]; ring
      _ = _ := by field_simp [hαC]; ring
  have hz1 : (w - Complex.I * ((γ₀ + δ / 2 : ℝ) : ℂ)) ^ 2 / (4 * (α : ℂ)) = (A : ℂ) - (θ : ℂ) * Complex.I := by
    rw [show w - Complex.I * ((γ₀ + δ / 2 : ℝ) : ℂ) = (w.re : ℂ) - Complex.I * ((δ / 2 : ℝ) : ℂ) from by
      apply Complex.ext <;> simp [hw_im]]
    dsimp only [A, θ]; push_cast
    calc ((w.re : ℂ) - Complex.I * ((δ : ℂ) / 2)) ^ 2 / (4 * (α : ℂ))
        = ((w.re : ℂ) ^ 2 + Complex.I ^ 2 * ((δ : ℂ) / 2) ^ 2 - (w.re : ℂ) * (δ : ℂ) * Complex.I) / (4 * (α : ℂ)) := by ring
      _ = ((σ : ℂ) ^ 2 - ((δ : ℂ) / 2) ^ 2 - (w.re : ℂ) * (δ : ℂ) * Complex.I) / (4 * (α : ℂ)) := by rw [Complex.I_sq, hreC]; ring
      _ = _ := by field_simp [hαC]; ring
  rw [hz0, hz1, Complex.exp_add, Complex.exp_sub, Complex.exp_ofReal_mul_I]
  have hunit : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
      ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) = 1 := by
    rw [show ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]
    exact_mod_cast show Real.cos θ ^ 2 - Real.sin θ ^ 2 * (-1) = 1 by linarith [Real.cos_sq_add_sin_sq θ]
  have hdiff_sin : Complex.exp (A : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) -
      Complex.exp (A : ℂ) / ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
      2 * Complex.I * Complex.exp (A : ℂ) * (Real.sin θ : ℂ) := by
    rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hunit]; ring
  rw [hdiff_sin]
  have hsq_sin : Real.sin θ ^ 2 = Real.sin (σ * δ / (4 * α)) ^ 2 := by
    rcases mul_self_eq_mul_self_iff.mp (by simpa [sq] using hw_re) with h1 | h2
    · dsimp only [θ]; rw [h1]
    · dsimp only [θ]; rw [h2, show -σ * δ / (4 * α) = -(σ * δ / (4 * α)) by ring, Real.sin_neg, neg_sq]
  have hA2 : Real.exp A * Real.exp A = Real.exp ((4 * σ ^ 2 - δ ^ 2) / (8 * α)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [A]; ring
  calc (((Real.pi / α : ℝ) : ℂ)) * (2 * Complex.I * Complex.exp (A : ℂ) * (Real.sin θ : ℂ)) *
        (2 * Complex.I * Complex.exp (A : ℂ) * (Real.sin θ : ℂ))
      = ((Real.pi / α : ℝ) : ℂ) * (4 * Complex.I ^ 2 * (Complex.exp (A : ℂ) * Complex.exp (A : ℂ)) *
          ((Real.sin θ : ℂ) ^ 2)) := by ring
    _ = ((-(4 * Real.pi / α) * (Real.exp A * Real.exp A) * Real.sin θ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.I_sq]; push_cast; ring
    _ = _ := by rw [hA2, hsq_sin]

private theorem dipole_kernel_norm_le {α : ℝ} (hα : 0 < α) (t₀ δ M_exp : ℝ) (w : ℂ)
    (hm : (w.re ^ 2 - (w.im - (t₀ - δ / 2)) ^ 2) / (4 * α) ≤ M_exp)
    (hp : (w.re ^ 2 - (w.im - (t₀ + δ / 2)) ^ 2) / (4 * α) ≤ M_exp) :
    (multiFreqGaussianWeilKernel Finset.univ α ![t₀ - δ / 2, t₀ + δ / 2] ![1, -1] w).re ≤
      (4 * Real.pi / α) * Real.exp (2 * M_exp) := by
  refine (Complex.re_le_norm _).trans ?_
  rw [weilKernel_factor, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul, map_one, map_neg,
    ← sub_eq_add_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos hα)]
  have hre_e : ∀ u : ℝ, ((w - Complex.I * (u : ℂ)) ^ 2 / (4 * (α : ℂ))).re = (w.re ^ 2 - (w.im - u) ^ 2) / (4 * α) := fun u => by
    have hd : (w - Complex.I * (u : ℂ)) ^ 2 =
        ((w.re ^ 2 - (w.im - u) ^ 2 : ℝ) : ℂ) + ((2 * w.re * (w.im - u) : ℝ) : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im w]
      push_cast; linear_combination ((w.im - u : ℂ) ^ 2) * Complex.I_sq
    rw [hd, show (4 : ℂ) * (α : ℂ) = ((4 * α : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have hdiff : ‖Complex.exp ((w - Complex.I * ((t₀ - δ / 2 : ℝ) : ℂ)) ^ 2 / (4 * (α : ℂ))) -
      Complex.exp ((w - Complex.I * ((t₀ + δ / 2 : ℝ) : ℂ)) ^ 2 / (4 * (α : ℂ)))‖ ≤ 2 * Real.exp M_exp := by
    have h1 : ‖Complex.exp ((w - Complex.I * ((t₀ - δ / 2 : ℝ) : ℂ)) ^ 2 / (4 * (α : ℂ)))‖ ≤ Real.exp M_exp := by
      rw [Complex.norm_exp, hre_e]; exact Real.exp_le_exp.mpr hm
    have h2 : ‖Complex.exp ((w - Complex.I * ((t₀ + δ / 2 : ℝ) : ℂ)) ^ 2 / (4 * (α : ℂ)))‖ ≤ Real.exp M_exp := by
      rw [Complex.norm_exp, hre_e]; exact Real.exp_le_exp.mpr hp
    exact (norm_sub_le _ _).trans (by linarith)
  have hsq : ‖Complex.exp ((w - Complex.I * ((t₀ - δ / 2 : ℝ) : ℂ)) ^ 2 / (4 * (α : ℂ))) -
      Complex.exp ((w - Complex.I * ((t₀ + δ / 2 : ℝ) : ℂ)) ^ 2 / (4 * (α : ℂ)))‖ ^ 2 ≤ (2 * Real.exp M_exp) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  rw [mul_assoc (Real.pi / α), ← sq]
  refine (mul_le_mul_of_nonneg_left hsq (div_pos Real.pi_pos hα).le).trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul]; norm_num; ring

/-- **Theorem 7 (`GRH26.7` — Countercase-Proves-Forward-Case Off-Line Quartet Refutation & Global Weil `iff`):** -/
theorem multiFreq_dipole_quartet_refutation_and_global_weil_iff :
    (∀ (z : ℂ) {α δ : ℝ}, 0 < α → 0 < δ → z.re ≠ 0 → |z.re| * δ < 4 * Real.pi * α →
      let σ := z.re
      let γ₀ := z.im
      let t : Fin 2 → ℝ := ![γ₀ - δ / 2, γ₀ + δ / 2]
      let c : Fin 2 → ℂ := ![1, -1]
      let val : ℝ := -(4 * Real.pi / α) * Real.exp ((4 * σ ^ 2 - δ ^ 2) / (8 * α)) *
        Real.sin (σ * δ / (4 * α)) ^ 2
      val < 0 ∧
      multiFreqGaussianWeilKernel Finset.univ α t c z = (val : ℂ) ∧
      multiFreqGaussianWeilKernel Finset.univ α t c (-starRingEnd ℂ z) = (val : ℂ) ∧
      (γ₀ = 0 →
        multiFreqGaussianWeilKernel Finset.univ α t c (-z) = (val : ℂ) ∧
        multiFreqGaussianWeilKernel Finset.univ α t c (starRingEnd ℂ z) = (val : ℂ) ∧
        (multiFreqGaussianWeilKernel Finset.univ α t c z +
         multiFreqGaussianWeilKernel Finset.univ α t c (-z) +
         multiFreqGaussianWeilKernel Finset.univ α t c (starRingEnd ℂ z) +
         multiFreqGaussianWeilKernel Finset.univ α t c (-starRingEnd ℂ z)) = ((4 * val : ℝ) : ℂ))) ∧
    (∀ z : ℂ, z.re ≠ 0 → ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧
      (multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] z +
       multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] (-z) +
       multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] (starRingEnd ℂ z) +
       multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] (-starRingEnd ℂ z)).re < 0) ∧
    (∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 0 ∧ (z.im ≠ 0 → (spectralAbsorberA z).im = 0 ∧ (1 / 4 : ℝ) < (spectralAbsorberA z).re)) ↔
      (∀ (α : ℝ), 0 < α → ∀ (t : Fin 2 → ℝ) (c : Fin 2 → ℂ),
        0 ≤ (∑ z ∈ Z, multiFreqGaussianWeilKernel Finset.univ α t c z).re)) := by
  have hpart1 : ∀ (z : ℂ) {α δ : ℝ}, 0 < α → 0 < δ → z.re ≠ 0 → |z.re| * δ < 4 * Real.pi * α →
      let σ := z.re
      let γ₀ := z.im
      let t : Fin 2 → ℝ := ![γ₀ - δ / 2, γ₀ + δ / 2]
      let c : Fin 2 → ℂ := ![1, -1]
      let val : ℝ := -(4 * Real.pi / α) * Real.exp ((4 * σ ^ 2 - δ ^ 2) / (8 * α)) *
        Real.sin (σ * δ / (4 * α)) ^ 2
      val < 0 ∧
      multiFreqGaussianWeilKernel Finset.univ α t c z = (val : ℂ) ∧
      multiFreqGaussianWeilKernel Finset.univ α t c (-starRingEnd ℂ z) = (val : ℂ) ∧
      (γ₀ = 0 →
        multiFreqGaussianWeilKernel Finset.univ α t c (-z) = (val : ℂ) ∧
        multiFreqGaussianWeilKernel Finset.univ α t c (starRingEnd ℂ z) = (val : ℂ) ∧
        (multiFreqGaussianWeilKernel Finset.univ α t c z +
         multiFreqGaussianWeilKernel Finset.univ α t c (-z) +
         multiFreqGaussianWeilKernel Finset.univ α t c (starRingEnd ℂ z) +
         multiFreqGaussianWeilKernel Finset.univ α t c (-starRingEnd ℂ z)) = ((4 * val : ℝ) : ℂ)) := by
    intro z α δ hα hδ hre hbd; dsimp only
    have hsin : 0 < Real.sin (z.re * δ / (4 * α)) ^ 2 := by
      have habs : 0 < |z.re| * δ / (4 * α) ∧ |z.re| * δ / (4 * α) < Real.pi :=
        ⟨div_pos (mul_pos (abs_pos.mpr hre) hδ) (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
      have hsq : Real.sin (z.re * δ / (4 * α)) ^ 2 = Real.sin (|z.re| * δ / (4 * α)) ^ 2 := by
        rcases lt_or_gt_of_ne hre with hlt | hgt
        · rw [abs_of_neg hlt, show -z.re * δ / (4 * α) = -(z.re * δ / (4 * α)) by ring, Real.sin_neg, neg_sq]
        · rw [abs_of_pos hgt]
      rw [hsq]; exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi habs.1 habs.2)
    have hval_neg : -(4 * Real.pi / α) * Real.exp ((4 * z.re ^ 2 - δ ^ 2) / (8 * α)) *
        Real.sin (z.re * δ / (4 * α)) ^ 2 < 0 := by
      have h1 : 0 < (4 * Real.pi / α) * Real.exp ((4 * z.re ^ 2 - δ ^ 2) / (8 * α)) *
          Real.sin (z.re * δ / (4 * α)) ^ 2 :=
        mul_pos (mul_pos (div_pos (by positivity [Real.pi_pos]) hα) (Real.exp_pos _)) hsin
      linarith
    have hz1 := dipole_upper_eval α z.re z.im δ hα z rfl rfl
    have hz2 := dipole_upper_eval α z.re z.im δ hα (-starRingEnd ℂ z) (by simp) (by simp)
    refine ⟨hval_neg, hz1, hz2, fun h0 => ?_⟩
    have hz3 := dipole_upper_eval α z.re z.im δ hα (-z) (by simp) (by simp [h0])
    have hz4 := dipole_upper_eval α z.re z.im δ hα (starRingEnd ℂ z) (by simp) (by simp [h0])
    refine ⟨hz3, hz4, ?_⟩; rw [hz1, hz2, hz3, hz4]; push_cast; ring
  have hpart2 : ∀ z : ℂ, z.re ≠ 0 → ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧
      (multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] z +
       multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] (-z) +
       multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] (starRingEnd ℂ z) +
       multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] (-starRingEnd ℂ z)).re < 0 := by
    intro z hre
    by_cases him0 : z.im = 0
    · set α : ℝ := 1; set δ : ℝ := 2 * Real.pi / (|z.re| + 1)
      have hbd : |z.re| * δ < 4 * Real.pi * α := by
        dsimp only [α, δ]; rw [mul_one, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos, abs_nonneg z.re]
      obtain ⟨hvn, _, _, hrest0⟩ := hpart1 z one_pos (by positivity [Real.pi_pos]) hre hbd
      obtain ⟨_, _, hsum⟩ := hrest0 him0
      refine ⟨α, δ, one_pos, by positivity [Real.pi_pos], ?_⟩; rw [hsum, Complex.ofReal_re]; linarith
    · set σ : ℝ := |z.re|; have hσ_pos : 0 < σ := abs_pos.mpr hre
      set α : ℝ := σ * |z.im| / (2 * Real.pi); have hα_pos : 0 < α := by positivity [Real.pi_pos]
      set δ : ℝ := |z.im|; have hδ_pos : 0 < δ := abs_pos.mpr him0
      have hδ_eq : δ = 2 * Real.pi * α / σ := by dsimp only [α, δ]; field_simp [hσ_pos.ne', Real.pi_ne_zero]
      have hbd : σ * δ < 4 * Real.pi * α := by rw [hδ_eq, mul_div_cancel₀ _ hσ_pos.ne']; linarith [mul_pos Real.pi_pos hα_pos]
      obtain ⟨_, hz1, hz2, _⟩ := hpart1 z hα_pos hδ_pos hre hbd
      have hsin1 : Real.sin (z.re * δ / (4 * α)) ^ 2 = 1 := by
        have harg : σ * δ / (4 * α) = Real.pi / 2 := by rw [hδ_eq]; field_simp [hσ_pos.ne', hα_pos.ne']; norm_num
        have hsq : Real.sin (z.re * δ / (4 * α)) ^ 2 = Real.sin (σ * δ / (4 * α)) ^ 2 := by
          rcases lt_or_gt_of_ne hre with hlt | hgt
          · rw [show σ = -z.re from abs_of_neg hlt, show -z.re * δ / (4 * α) = -(z.re * δ / (4 * α)) by ring, Real.sin_neg, neg_sq]
          · rw [show σ = z.re from abs_of_pos hgt]
        rw [hsq, harg, Real.sin_pi_div_two, one_pow]
      have hpair_eq : (multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] z +
          multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] (-starRingEnd ℂ z)).re =
          -(8 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-δ ^ 2 / (8 * α)) := by
        rw [hz1, hz2, hsin1, mul_one, ← Complex.ofReal_add, Complex.ofReal_re,
          show (4 * z.re ^ 2 - δ ^ 2) / (8 * α) = σ ^ 2 / (2 * α) + (-δ ^ 2 / (8 * α)) by
            rw [show z.re ^ 2 = σ ^ 2 by rw [sq_abs]]; ring, Real.exp_add]; ring
      have hbound_other : ∀ w : ℂ, w.re ^ 2 = σ ^ 2 → w.im = -z.im →
          (multiFreqGaussianWeilKernel Finset.univ α ![z.im - δ / 2, z.im + δ / 2] ![1, -1] w).re ≤
            (4 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-(9 / 8) * δ ^ 2 / α) := fun w hwr hwi => by
        have him_b : ∀ sgn : ℝ, |sgn| = 1 → (w.re ^ 2 - (w.im - (z.im + sgn * (δ / 2))) ^ 2) / (4 * α) ≤
            (σ ^ 2 - (9 / 4) * δ ^ 2) / (4 * α) := fun sgn hsgn => by
          rw [hwr, hwi]
          have htri : (3 / 2) * δ ≤ |-z.im - (z.im + sgn * (δ / 2))| := by
            have h1 : |-z.im - (z.im + sgn * (δ / 2))| = |2 * z.im - (-(sgn * (δ / 2)))| := by
              rw [show -z.im - (z.im + sgn * (δ / 2)) = -(2 * z.im - (-(sgn * (δ / 2)))) by ring, abs_neg]
            have h2 := abs_sub_abs_le_abs_sub (2 * z.im) (-(sgn * (δ / 2)))
            simp only [abs_neg, abs_mul, hsgn, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
              abs_of_pos (by positivity : 0 < δ / 2)] at h2
            linarith [show |z.im| = δ from rfl, h1]
          have hsq : (9 / 4) * δ ^ 2 ≤ (-z.im - (z.im + sgn * (δ / 2))) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) htri 2; rw [sq_abs] at this; linarith
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        refine (dipole_kernel_norm_le hα_pos z.im δ ((σ ^ 2 - (9 / 4) * δ ^ 2) / (4 * α)) w
          (by simpa [sub_eq_add_neg] using him_b (-1) (by norm_num))
          (by simpa using him_b 1 (by norm_num))).trans_eq ?_
        rw [show 2 * ((σ ^ 2 - (9 / 4) * δ ^ 2) / (4 * α)) = σ ^ 2 / (2 * α) + -(9 / 8) * δ ^ 2 / α by ring,
          Real.exp_add]; ring
      have ho1 := hbound_other (-z) (by simp [σ]) (by simp)
      have ho2 := hbound_other (starRingEnd ℂ z) (by simp [σ]) (by simp)
      have hexp_lt : Real.exp (-(9 / 8) * δ ^ 2 / α) < Real.exp (-δ ^ 2 / (8 * α)) :=
        Real.exp_lt_exp.mpr (by rw [show -δ ^ 2 / (8 * α) = -(1 / 8) * δ ^ 2 / α by ring]
                                exact div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos hδ_pos]) hα_pos)
      have hlt_o : 2 * (4 * Real.pi / α * Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-(9 / 8) * δ ^ 2 / α)) <
          (8 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-δ ^ 2 / (8 * α)) := by
        have hpref : 0 < (8 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) :=
          mul_pos (div_pos (by positivity [Real.pi_pos]) hα_pos) (Real.exp_pos _)
        have hm := mul_lt_mul_of_pos_left hexp_lt hpref
        linarith [show 2 * (4 * Real.pi / α * Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-(9 / 8) * δ ^ 2 / α)) =
          (8 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-(9 / 8) * δ ^ 2 / α) by ring]
      refine ⟨α, δ, hα_pos, hδ_pos, ?_⟩
      rw [Complex.add_re, Complex.add_re, Complex.add_re]
      rw [Complex.add_re] at hpair_eq; linarith
  refine ⟨hpart1, hpart2, fun Z => ⟨fun hZ α hα t c => ?_, fun hpos z hz => ?_⟩⟩
  · rw [Complex.re_sum]
    exact Finset.sum_nonneg fun z hz => (weilKernel_criticalLine_nonneg Finset.univ hα t c (hZ z hz).1).2.2
  · have hre0 : z.re = 0 := by
      by_contra hne
      obtain ⟨zStar, hzStar_mem, hzStar_max⟩ := Finset.exists_max_image Z (fun w => |w.re|) ⟨z, hz⟩
      set σ : ℝ := |zStar.re|; have hσ_pos : 0 < σ := lt_of_lt_of_le (abs_pos.mpr hne) (hzStar_max z hz)
      set t₀ : ℝ := zStar.im
      set Z_max : Finset ℂ := Z.filter (fun w => |w.re| = σ ∧ w.im = t₀)
      set Z_rest : Finset ℂ := Z.filter (fun w => ¬ (|w.re| = σ ∧ w.im = t₀))
      have hcard_ge1 : (1 : ℝ) ≤ (Z_max.card : ℝ) :=
        Nat.one_le_cast.mpr (Finset.one_le_card.mpr ⟨zStar, Finset.mem_filter.mpr ⟨hzStar_mem, rfl, rfl⟩⟩)
      have hsplit : ∀ α : ℝ, (∑ w ∈ Z, multiFreqGaussianWeilKernel Finset.univ α
            ![t₀ - (2 * Real.pi * α / σ) / 2, t₀ + (2 * Real.pi * α / σ) / 2] ![1, -1] w).re =
          (∑ w ∈ Z_max, (multiFreqGaussianWeilKernel Finset.univ α
            ![t₀ - (2 * Real.pi * α / σ) / 2, t₀ + (2 * Real.pi * α / σ) / 2] ![1, -1] w).re) +
          (∑ w ∈ Z_rest, (multiFreqGaussianWeilKernel Finset.univ α
            ![t₀ - (2 * Real.pi * α / σ) / 2, t₀ + (2 * Real.pi * α / σ) / 2] ![1, -1] w).re) := fun α => by
        rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not Z (fun w => |w.re| = σ ∧ w.im = t₀)]
      have hmax_eval : ∀ (α : ℝ), 0 < α → ∀ w ∈ Z_max,
          (multiFreqGaussianWeilKernel Finset.univ α
            ![t₀ - (2 * Real.pi * α / σ) / 2, t₀ + (2 * Real.pi * α / σ) / 2] ![1, -1] w).re =
            -(4 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-(Real.pi ^ 2 * α / (2 * σ ^ 2))) := fun α hα w hw => by
        have hwp := (Finset.mem_filter.mp hw).2
        have hwre : w.re ^ 2 = σ ^ 2 := by rw [← sq_abs w.re, hwp.1]
        rw [dipole_upper_eval α σ t₀ (2 * Real.pi * α / σ) hα w hwre hwp.2, Complex.ofReal_re]
        have hsin1 : Real.sin (σ * (2 * Real.pi * α / σ) / (4 * α)) ^ 2 = 1 := by
          rw [show σ * (2 * Real.pi * α / σ) / (4 * α) = Real.pi / 2 by
            field_simp [hσ_pos.ne', hα.ne']; norm_num, Real.sin_pi_div_two, one_pow]
        rw [hsin1, mul_one, show (4 * σ ^ 2 - (2 * Real.pi * α / σ) ^ 2) / (8 * α) =
          σ ^ 2 / (2 * α) + -(Real.pi ^ 2 * α / (2 * σ ^ 2)) by field_simp [hσ_pos.ne', hα.ne']; ring, Real.exp_add]; ring
      by_cases hrem : Z_rest.Nonempty
      · have hrest_lt : ∀ w ∈ Z_rest, 0 < σ ^ 2 - (w.re ^ 2 - (w.im - t₀) ^ 2) := fun w hw => by
          rcases lt_or_eq_of_le (hzStar_max w (Finset.mem_filter.mp hw).1) with hlt | heq
          · have : w.re ^ 2 < σ ^ 2 := by rw [← sq_abs w.re]; nlinarith [abs_nonneg w.re]
            nlinarith [sq_nonneg (w.im - t₀)]
          · have him_ne : w.im ≠ t₀ := fun him => (Finset.mem_filter.mp hw).2 ⟨heq, him⟩
            have : w.re ^ 2 = σ ^ 2 := by rw [← sq_abs w.re, heq]
            nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr him_ne)]
        obtain ⟨w_min, hw_min_mem, hw_min_le⟩ :=
          Finset.exists_min_image Z_rest (fun w => σ ^ 2 - (w.re ^ 2 - (w.im - t₀) ^ 2)) hrem
        set Δ_min : ℝ := σ ^ 2 - (w_min.re ^ 2 - (w_min.im - t₀) ^ 2)
        have hΔ_pos : 0 < Δ_min := hrest_lt w_min hw_min_mem
        set M_rest : ℝ := ∑ w ∈ Z_rest, Real.exp ((Real.pi / σ) * |w.im - t₀|)
        have hM_nn : 0 ≤ M_rest := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
        set α : ℝ := min (σ ^ 2 / Real.pi ^ 2) (Δ_min / (4 * (M_rest + 1)))
        have hα_pos : 0 < α := lt_min (by positivity [Real.pi_pos]) (by positivity)
        have hexp_half : (1 / 2 : ℝ) < Real.exp (-(Real.pi ^ 2 * α / (2 * σ ^ 2))) := by
          have h12 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(Real.pi ^ 2 * α / (2 * σ ^ 2))) := by
            refine Real.exp_le_exp.mpr ?_
            have hpi_a : Real.pi ^ 2 * α ≤ σ ^ 2 := by
              rw [mul_comm]; exact (le_div_iff₀ (by positivity [Real.pi_pos])).mp (min_le_left _ _)
            rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 4 := by
              rw [← Real.exp_natCast_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have hinv : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
            rw [Real.exp_neg, one_div]; exact ((inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hlt2).trans_eq (by norm_num)
          exact lt_of_lt_of_le hinv h12
        set δ : ℝ := 2 * Real.pi * α / σ; have hδ_pos : 0 < δ := by positivity [Real.pi_pos]
        have hrest_bd : ∀ w ∈ Z_rest,
            (multiFreqGaussianWeilKernel Finset.univ α ![t₀ - δ / 2, t₀ + δ / 2] ![1, -1] w).re ≤
              (4 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) *
                Real.exp (-Δ_min / (2 * α)) * Real.exp ((Real.pi / σ) * |w.im - t₀|) := fun w hw => by
          have him_b : ∀ sgn : ℝ, |sgn| = 1 →
              (w.re ^ 2 - (w.im - (t₀ + sgn * (δ / 2))) ^ 2) / (4 * α) ≤
                (σ ^ 2 - Δ_min) / (4 * α) + (Real.pi / (2 * σ)) * |w.im - t₀| := fun sgn hsgn => by
            have him_low : (w.im - t₀) ^ 2 - |w.im - t₀| * δ ≤ (w.im - (t₀ + sgn * (δ / 2))) ^ 2 := by
              have hle_ab : sgn * (w.im - t₀) * δ ≤ |w.im - t₀| * δ :=
                (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos])
              have hsq_nn : 0 ≤ (δ / 2) ^ 2 := sq_nonneg _
              nlinarith [show (w.im - (t₀ + sgn * (δ / 2))) ^ 2 =
                (w.im - t₀) ^ 2 - sgn * (w.im - t₀) * δ + (sgn ^ 2) * (δ / 2) ^ 2 by ring,
                show sgn ^ 2 = 1 by rw [← sq_abs, hsgn, one_pow]]
            have hnum : w.re ^ 2 - (w.im - (t₀ + sgn * (δ / 2))) ^ 2 ≤ (σ ^ 2 - Δ_min) + |w.im - t₀| * δ := by
              linarith [hw_min_le w hw]
            refine (div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 4 * α)).trans_eq ?_
            dsimp only [δ]; field_simp [hσ_pos.ne', hα_pos.ne']; ring
          refine (dipole_kernel_norm_le hα_pos t₀ δ ((σ ^ 2 - Δ_min) / (4 * α) + (Real.pi / (2 * σ)) * |w.im - t₀|) w
            (by simpa [sub_eq_add_neg] using him_b (-1) (by norm_num))
            (by simpa using him_b 1 (by norm_num))).trans_eq ?_
          rw [show 2 * ((σ ^ 2 - Δ_min) / (4 * α) + (Real.pi / (2 * σ)) * |w.im - t₀|) =
            (σ ^ 2 / (2 * α) + -Δ_min / (2 * α)) + (Real.pi / σ) * |w.im - t₀| by ring, Real.exp_add, Real.exp_add]; ring
        have hpos_e : 0 < (4 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) :=
          mul_pos (div_pos (by positivity [Real.pi_pos]) hα_pos) (Real.exp_pos _)
        have hhalf_eq : (4 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * (1 / 2) =
            (2 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) := by ring
        have hmax_sum : (∑ w ∈ Z_max, (multiFreqGaussianWeilKernel Finset.univ α ![t₀ - δ / 2, t₀ + δ / 2] ![1, -1] w).re) <
            -(2 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) := by
          rw [Finset.sum_congr rfl fun w hw => hmax_eval α hα_pos w hw, Finset.sum_const, nsmul_eq_mul]
          have h1 := mul_lt_mul_of_pos_left hexp_half hpos_e
          have h2 : 1 * ((4 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * (1 / 2)) <
              (Z_max.card : ℝ) * ((4 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-(Real.pi ^ 2 * α / (2 * σ ^ 2)))) :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hcard_ge1 h1 (by positivity) (by linarith)
          linarith [hhalf_eq]
        have hrest_sum : (∑ w ∈ Z_rest, (multiFreqGaussianWeilKernel Finset.univ α ![t₀ - δ / 2, t₀ + δ / 2] ![1, -1] w).re) <
            (2 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) := by
          have hs1 : (∑ w ∈ Z_rest, (multiFreqGaussianWeilKernel Finset.univ α ![t₀ - δ / 2, t₀ + δ / 2] ![1, -1] w).re) ≤
              (4 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * (Real.exp (-Δ_min / (2 * α)) * M_rest) :=
            (Finset.sum_le_sum hrest_bd).trans_eq (by rw [← Finset.mul_sum]; dsimp only [M_rest]; ring)
          have hexp_sm : Real.exp (-Δ_min / (2 * α)) * M_rest < 1 / 2 := by
            have hinv : Real.exp (-Δ_min / (2 * α)) < 2 * α / Δ_min := by
              rw [show -Δ_min / (2 * α) = -(Δ_min / (2 * α)) by ring, Real.exp_neg,
                show 2 * α / Δ_min = (Δ_min / (2 * α))⁻¹ by field_simp [hΔ_pos.ne', hα_pos.ne']]
              exact (inv_lt_inv₀ (Real.exp_pos _) (by positivity)).mpr (by linarith [Real.add_one_le_exp (Δ_min / (2 * α))])
            have hle2 : α ≤ Δ_min / (4 * (M_rest + 1)) := min_le_right _ _
            have h4 : 4 * α * (M_rest + 1) ≤ Δ_min := by
              linarith [(le_div_iff₀ (by positivity : 0 < 4 * (M_rest + 1))).mp hle2]
            have h1 : 2 * α / Δ_min ≤ 1 / (2 * (M_rest + 1)) := by rw [div_le_div_iff₀ hΔ_pos (by linarith)]; linarith
            have h2 : M_rest / (2 * (M_rest + 1)) < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
            have h3 : 1 / (2 * (M_rest + 1)) * M_rest = M_rest / (2 * (M_rest + 1)) := by ring
            exact (mul_le_mul_of_nonneg_right hinv.le hM_nn).trans_lt (((mul_le_mul_of_nonneg_right h1 hM_nn).trans_eq h3).trans_lt h2)
          have hlt_s := mul_lt_mul_of_pos_left hexp_sm hpos_e
          linarith [hhalf_eq]
        have htot_neg : (∑ w ∈ Z, multiFreqGaussianWeilKernel Finset.univ α ![t₀ - δ / 2, t₀ + δ / 2] ![1, -1] w).re < 0 := by
          rw [hsplit α]; linarith
        linarith [hpos α hα_pos ![t₀ - δ / 2, t₀ + δ / 2] ![1, -1]]
      · set α : ℝ := σ ^ 2 / Real.pi ^ 2; have hα_pos : 0 < α := by positivity [Real.pi_pos]
        have htot_neg : (∑ w ∈ Z, multiFreqGaussianWeilKernel Finset.univ α
              ![t₀ - (2 * Real.pi * α / σ) / 2, t₀ + (2 * Real.pi * α / σ) / 2] ![1, -1] w).re < 0 := by
          rw [hsplit α, Finset.not_nonempty_iff_eq_empty.mp hrem, Finset.sum_empty, add_zero,
            Finset.sum_congr rfl fun w hw => hmax_eval α hα_pos w hw, Finset.sum_const, nsmul_eq_mul]
          have hpos_m : 0 < (4 * Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-(Real.pi ^ 2 * α / (2 * σ ^ 2))) :=
            mul_pos (mul_pos (div_pos (by positivity [Real.pi_pos]) hα_pos) (Real.exp_pos _)) (Real.exp_pos _)
          linarith [mul_le_mul_of_nonneg_right hcard_ge1 hpos_m.le]
        linarith [hpos α hα_pos ![t₀ - (2 * Real.pi * α / σ) / 2, t₀ + (2 * Real.pi * α / σ) / 2] ![1, -1]]
    exact ⟨hre0, fun him => (spectralAbsorberA_critical_line_isomorphism z).mpr ⟨hre0, him⟩⟩

end

#print axioms multiFreqGaussianConv_l2_schur_bound
#print axioms rayleigh_margin_transfer_from_lcmAnchor_prefix
#print axioms weil_gram_matrix_grh8_depth_split_and_z4_parity_bridge
#print axioms multiFreq_dipole_quartet_refutation_and_global_weil_iff

end ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilOperatorBisectionEngine
