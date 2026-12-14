module

public import RiemannHypothesis.Research.PhysicalThetaJensenEquivalenceBridge
public import RiemannHypothesis.Research.JensenWedgeExactMuCutoffAndGuard43Bridge
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Complex2DLatticeThetaPositivityBridge

open Real Matrix Filter Topology
open scoped Classical BigOperators Matrix
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
  (jensenPoly AllJensenHyperbolicContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge (Family)
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge (jensenLimitFn)
open ExactFlickerTheorem.RiemannHypothesis.Research.KimLeeBesselPhaseConcentrationEngine
  (kimLeeRadius kimLeeDiscRadius)
open ExactFlickerTheorem.RiemannHypothesis.Research.PhysicalThetaJensenEquivalenceBridge
  (all_jensen_iff_real_zeros)
open ExactFlickerTheorem.RiemannHypothesis.Research.JensenWedgeExactMuCutoffAndGuard43Bridge
  (jensenPoly_derivative_eq_mul_shift exactMu_kimLeeRadius_compression_and_d64_witness)

@[expose] public section

/-!
# Run 15 (`15-M3`) — Strictly Positive 2D Lattice Theta Kernels (`K_{ℚ(i)}`, `K_{ℚ(ω)}`),
  Pole-Clearing Differential Identity & General Jacobi / Hermite Flexponent Christoffel–Darboux

Quarantined `ℝ`/`ℂ` Stage-10 companion bridge (`LAW-5` `< 600` lines):
1. `lattice2d_kernel_term_pos`: `2 < π`, `2 < 2π / √3`, and strict positivity of every `n ≥ 1`, `u ≥ 0` mode.
2. `lattice2d_pole_clearing_differential_identity`: exact `(∂_u^2 - 1/4)` mode identity & `c = 0` origin annihilation.
3. `lattice2d_theta_kernel_pos_and_even_contract`: summability, evenness, strict positivity, and finite-cutoff
   dominance for `K_{ℚ(i)}` (`r_2(n)/4`) & `K_{ℚ(ω)}` (`r_3(n)/6`), wired with `R14-GUARD-C2a`/`C2b` scope hooks
   to `jensenPoly_derivative_eq_mul_shift`, `exactMu_kimLeeRadius_compression_and_d64_witness`, and
   `all_jensen_iff_real_zeros`.
4. `jacobi_and_hermite_christoffel_darboux_flexponent`: general finite-degree Jacobi Christoffel–Darboux
   (`∀ a b, (∀ n, 0 < a n)`, zero Carleman or `b_n = 0` restriction), probabilists' Hermite `1/k!` Flexponent
   specialization, and Bezoutiant quadratic-form congruence signature preservation for every invertible `C`
   (`IsUnit C`, including all lower-triangular `C` with nonzero diagonal).

**Honest Scope Note (`R14-GUARD-C2a`/`C2b`):** Kernel positivity yields positive even moments and interlacing
hooks while leaving the open Stage-10 `C2` low-shift Jensen wedge (`0 ≤ n < N_*(d)`) unassumed.
-/

-- ============================================================================
-- SECTION 1: SINGLE-TERM POSITIVITY & POLE-CLEARING DIFFERENTIAL IDENTITY
-- ============================================================================

private lemma two_lt_two_pi_div_sqrt_three : 2 < 2 * Real.pi / Real.sqrt 3 := by
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_lt2 : Real.sqrt 3 < 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  rw [lt_div_iff₀ hsq3_pos]
  linarith [Real.pi_gt_three]

private lemma lattice2d_kernel_term_pos_of_two_lt {c_K u : ℝ} {n : ℕ}
    (hc : 2 < c_K) (hu : 0 ≤ u) (hn : 1 ≤ n) :
    0 < c_K * (n : ℝ) * Real.exp u * (c_K * (n : ℝ) * Real.exp u - 2) *
      Real.exp (-(c_K * (n : ℝ) * Real.exp u)) := by
  have hcn : c_K ≤ c_K * (n : ℝ) := le_mul_of_one_le_right (by linarith) (by exact_mod_cast hn)
  have hcne : c_K * (n : ℝ) ≤ c_K * (n : ℝ) * Real.exp u :=
    le_mul_of_one_le_right (by linarith) (Real.one_le_exp hu)
  have hgt2 : 2 < c_K * (n : ℝ) * Real.exp u := by linarith
  exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.exp_pos _)

/-- **2D Lattice Kernel Single-Term Positivity (`15-M3` Theorem 1):** -/
theorem lattice2d_kernel_term_pos :
    2 < Real.pi ∧
    2 < 2 * Real.pi / Real.sqrt 3 ∧
    ∀ {c_K u : ℝ} {n : ℕ},
      (c_K = Real.pi ∨ c_K = 2 * Real.pi / Real.sqrt 3) → 0 ≤ u → 1 ≤ n →
      0 < c_K * (n : ℝ) * Real.exp u * (c_K * (n : ℝ) * Real.exp u - 2) *
        Real.exp (-(c_K * (n : ℝ) * Real.exp u)) := by
  have hpi2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hqw2 : 2 < 2 * Real.pi / Real.sqrt 3 := two_lt_two_pi_div_sqrt_three
  refine ⟨hpi2, hqw2, fun {c_K u n} hc hu hn => ?_⟩
  rcases hc with rfl | rfl
  · exact lattice2d_kernel_term_pos_of_two_lt hpi2 hu hn
  · exact lattice2d_kernel_term_pos_of_two_lt hqw2 hu hn

private lemma hasDerivAt_lattice2D_mode_first (c t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (s / 2) * Real.exp (-c * Real.exp s))
      ((1 / 2 - c * Real.exp t) * (Real.exp (t / 2) * Real.exp (-c * Real.exp t))) t := by
  have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have hce : HasDerivAt (fun s : ℝ => -c * Real.exp s) (-c * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul (-c)
  exact (hhalf.exp.mul hce.exp).congr_deriv (by ring)

private lemma hasDerivAt_lattice2D_mode_second (c u : ℝ) :
    HasDerivAt (deriv (fun t : ℝ => Real.exp (t / 2) * Real.exp (-c * Real.exp t)))
      (((1 / 4 : ℝ) + c * Real.exp u * (c * Real.exp u - 2)) *
        (Real.exp (u / 2) * Real.exp (-c * Real.exp u))) u := by
  have hfun : deriv (fun t : ℝ => Real.exp (t / 2) * Real.exp (-c * Real.exp t)) =
      fun t : ℝ => (1 / 2 - c * Real.exp t) * (Real.exp (t / 2) * Real.exp (-c * Real.exp t)) :=
    funext fun t => (hasDerivAt_lattice2D_mode_first c t).deriv
  rw [hfun]
  have hpref : HasDerivAt (fun t : ℝ => 1 / 2 - c * Real.exp t) (-(c * Real.exp u)) u :=
    ((hasDerivAt_const u (1 / 2 : ℝ)).sub ((Real.hasDerivAt_exp u).const_mul c)).congr_deriv (by ring)
  exact (hpref.mul (hasDerivAt_lattice2D_mode_first c u)).congr_deriv (by ring)

/-- **Pole-Clearing Differential Operator Identity (`15-M3` Theorem 2):**
    `(∂_u^2 - 1/4)(exp(u/2) exp(-c exp u)) = exp(u/2) * (c exp u * (c exp u - 2) * exp(-c exp u))`,
    annihilating the `(0, 0)` origin mode (`c = 0`) identically. -/
theorem lattice2d_pole_clearing_differential_identity (c u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t / 2) * Real.exp (-c * Real.exp t))
      ((1 / 2 - c * Real.exp u) * (Real.exp (u / 2) * Real.exp (-c * Real.exp u))) u ∧
    HasDerivAt (deriv (fun t : ℝ => Real.exp (t / 2) * Real.exp (-c * Real.exp t)))
      (((1 / 4 : ℝ) + c * Real.exp u * (c * Real.exp u - 2)) *
        (Real.exp (u / 2) * Real.exp (-c * Real.exp u))) u ∧
    (deriv (deriv (fun t : ℝ => Real.exp (t / 2) * Real.exp (-c * Real.exp t))) u) -
      (1 / 4 : ℝ) * (Real.exp (u / 2) * Real.exp (-c * Real.exp u)) =
      Real.exp (u / 2) * (c * Real.exp u * (c * Real.exp u - 2) * Real.exp (-c * Real.exp u)) ∧
    (deriv (deriv (fun t : ℝ => Real.exp (t / 2) * Real.exp (-(0 : ℝ) * Real.exp t))) u) -
      (1 / 4 : ℝ) * (Real.exp (u / 2) * Real.exp (-(0 : ℝ) * Real.exp u)) = 0 := by
  have hd1 := hasDerivAt_lattice2D_mode_first c u
  have hd2 := hasDerivAt_lattice2D_mode_second c u
  refine ⟨hd1, hd2, ?_, ?_⟩
  · rw [hd2.deriv]; ring
  · rw [(hasDerivAt_lattice2D_mode_second 0 u).deriv]; ring

-- ============================================================================
-- SECTION 2: 2D LATTICE THETA KERNELS `K_{ℚ(i)}`, `K_{ℚ(ω)}` & `C2` SCOPE HOOKS
-- ============================================================================

/-- Fundamental-sector Gaussian norm multiplicity `r_2(n) / 4` on `a ≥ 1, b ≥ 0`. -/
def normMultQi (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 0 n).filter (fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2 = n)).card

/-- Fundamental-sector Eisenstein norm multiplicity `r_3(n) / 6` on `a ≥ 1, b ≥ 0`. -/
def normMultQw (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 0 n).filter
    (fun p : ℕ × ℕ => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = n)).card

private lemma normMultQi_one : normMultQi 1 = 1 := by
  unfold normMultQi
  have hset : (Finset.Icc 1 1 ×ˢ Finset.Icc 0 1).filter
      (fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2 = 1) = {(1, 0)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨⟨ha1, ha2⟩, _⟩, hsq⟩ => ?_, fun h => by subst h; exact ⟨⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, Nat.zero_le 1⟩⟩, by norm_num⟩⟩
    have ha : p.1 = 1 := le_antisymm ha2 ha1
    rw [ha, one_pow] at hsq
    have hsq0 : p.2 * p.2 = 0 := by rw [← sq]; exact Nat.add_left_cancel (hsq.trans (add_zero 1).symm)
    exact Prod.ext ha ((Nat.mul_eq_zero.mp hsq0).elim id id)
  rw [hset, Finset.card_singleton]

private lemma normMultQw_one : normMultQw 1 = 1 := by
  unfold normMultQw
  have hset : (Finset.Icc 1 1 ×ˢ Finset.Icc 0 1).filter
      (fun p : ℕ × ℕ => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1) = {(1, 0)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨⟨ha1, ha2⟩, _⟩, hsq⟩ => ?_, fun h => by subst h; exact ⟨⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, Nat.zero_le 1⟩⟩, by norm_num⟩⟩
    have ha : p.1 = 1 := le_antisymm ha2 ha1
    rw [ha, one_pow, one_mul] at hsq
    refine Prod.ext ha (Nat.eq_zero_or_pos p.2 |>.elim id fun hpos => False.elim ?_)
    have hgt : 1 < 1 + p.2 + p.2 ^ 2 := by linarith [Nat.zero_le (p.2 ^ 2)]
    linarith
  rw [hset, Finset.card_singleton]

private lemma normMultQi_le (n : ℕ) : normMultQi n ≤ n * (n + 1) :=
  (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product]; simp [Nat.card_Icc])

private lemma normMultQw_le (n : ℕ) : normMultQw n ≤ n * (n + 1) :=
  (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product]; simp [Nat.card_Icc])

/-- Single `k`-th shell contribution (`n = k + 1`) to a 2D lattice theta kernel, even via `|u|`. -/
noncomputable def lattice2DKernelTermAt (c : ℝ) (mult : ℕ → ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  let n : ℕ := k + 1
  let x : ℝ := c * (n : ℝ) * Real.exp |u|
  (mult n : ℝ) * Real.exp (|u| / 2) * (x * (x - 2) * Real.exp (-x))

/-- Even 2D lattice theta kernel `∑_{k ≥ 0} lattice2DKernelTermAt c mult u k`. -/
noncomputable def lattice2DThetaKernel (c : ℝ) (mult : ℕ → ℕ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, lattice2DKernelTermAt c mult u k

/-- Gaussian 2D lattice theta kernel `K_{ℚ(i)}(u)` (`c = π`, multiplicity `r_2(n)/4`). -/
noncomputable def lattice2DThetaKernelQi (u : ℝ) : ℝ :=
  lattice2DThetaKernel Real.pi normMultQi u

/-- Eisenstein 2D lattice theta kernel `K_{ℚ(ω)}(u)` (`c = 2π/√3`, multiplicity `r_3(n)/6`). -/
noncomputable def lattice2DThetaKernelQw (u : ℝ) : ℝ :=
  lattice2DThetaKernel (2 * Real.pi / Real.sqrt 3) normMultQw u

private lemma lattice2DKernelTermAt_nonneg {c : ℝ} (hc : 2 < c) (mult : ℕ → ℕ) (u : ℝ) (k : ℕ) :
    0 ≤ lattice2DKernelTermAt c mult u k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (lattice2d_kernel_term_pos_of_two_lt hc (abs_nonneg u) (Nat.succ_pos k)).le

private lemma lattice2DKernelTermAt_summable {c : ℝ} (hc : 2 < c) {mult : ℕ → ℕ}
    (hmult : ∀ n : ℕ, mult n ≤ n * (n + 1)) (u : ℝ) :
    Summable (lattice2DKernelTermAt c mult u) := by
  set y : ℝ := c * Real.exp |u|
  have hy2 : 2 < y :=
    lt_of_lt_of_le hc (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (abs_nonneg u)))
  have hgeo : Summable (fun k : ℕ =>
      (48 * Real.exp (|u| / 2) * y ^ 2 * Real.exp (-(y / 2))) * (Real.exp (-(y / 2))) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  refine Summable.of_nonneg_of_le (lattice2DKernelTermAt_nonneg hc mult u) (fun k => ?_) hgeo
  unfold lattice2DKernelTermAt; dsimp only
  set n : ℕ := k + 1
  set nr : ℝ := (n : ℝ)
  set x : ℝ := c * nr * Real.exp |u|
  have hnr1 : (1 : ℝ) ≤ nr := by dsimp only [nr, n]; exact_mod_cast Nat.succ_pos k
  have hx_eq : x = y * nr := by dsimp only [x, y]; ring
  have hmult_le : (mult n : ℝ) ≤ 2 * nr ^ 2 := by
    have h1 : (mult n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hmult n
    change (mult n : ℝ) ≤ nr * (nr + 1) at h1; nlinarith
  have hx_quad : x * (x - 2) ≤ y ^ 2 * nr ^ 2 := by
    rw [hx_eq]; have : 0 < y * nr := mul_pos (by linarith) (by linarith); nlinarith
  have hpow4 : nr ^ 4 * Real.exp (-(y / 2) * nr) ≤ 24 := by
    have hfac := Real.pow_div_factorial_le_exp nr (by linarith) 4
    have h4 : Nat.factorial 4 = 24 := rfl
    rw [h4] at hfac
    have hfac' : nr ^ 4 / (24 : ℝ) ≤ Real.exp nr := by simpa using hfac
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at hfac'
    have hnr4_le : nr ^ 4 ≤ 24 * Real.exp ((y / 2) * nr) :=
      by linarith [Real.exp_le_exp.mpr (show nr ≤ (y / 2) * nr by nlinarith)]
    have hcancel : Real.exp ((y / 2) * nr) * Real.exp (-(y / 2) * nr) = 1 := by
      rw [← Real.exp_add, show (y / 2) * nr + -(y / 2) * nr = 0 by ring, Real.exp_zero]
    calc nr ^ 4 * Real.exp (-(y / 2) * nr)
        ≤ (24 * Real.exp ((y / 2) * nr)) * Real.exp (-(y / 2) * nr) :=
          mul_le_mul_of_nonneg_right hnr4_le (Real.exp_pos _).le
      _ = 24 * (Real.exp ((y / 2) * nr) * Real.exp (-(y / 2) * nr)) := by ring
      _ = 24 := by rw [hcancel, mul_one]
  have hexp_split : Real.exp (-x) = Real.exp (-(y / 2) * nr) * Real.exp (-(y / 2) * nr) := by
    rw [← Real.exp_add, hx_eq]; congr 1; ring
  have hexp_pow : Real.exp (-(y / 2) * nr) = Real.exp (-(y / 2)) * (Real.exp (-(y / 2))) ^ k := by
    rw [show (-(y / 2)) * nr = -(y / 2) + (k : ℝ) * (-(y / 2)) by dsimp only [nr, n]; push_cast; ring,
      Real.exp_add, Real.exp_natCast_mul]
  have hmode_nn : 0 ≤ x * (x - 2) * Real.exp (-x) :=
    (lattice2d_kernel_term_pos_of_two_lt hc (abs_nonneg u) (Nat.succ_pos k)).le
  calc (mult n : ℝ) * Real.exp (|u| / 2) * (x * (x - 2) * Real.exp (-x))
      ≤ (2 * nr ^ 2) * Real.exp (|u| / 2) * (y ^ 2 * nr ^ 2 * Real.exp (-x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hmult_le (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right hx_quad (Real.exp_pos _).le) hmode_nn (by positivity)
    _ = 2 * Real.exp (|u| / 2) * y ^ 2 * (nr ^ 4 * Real.exp (-(y / 2) * nr)) *
          Real.exp (-(y / 2) * nr) := by rw [hexp_split]; ring
    _ ≤ 2 * Real.exp (|u| / 2) * y ^ 2 * 24 * Real.exp (-(y / 2) * nr) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 (by positivity)) (Real.exp_pos _).le
    _ = (48 * Real.exp (|u| / 2) * y ^ 2 * Real.exp (-(y / 2))) * (Real.exp (-(y / 2))) ^ k := by
        rw [hexp_pow]; ring

private lemma lattice2DThetaKernel_pos_and_cutoff {c : ℝ} (hc : 2 < c) {mult : ℕ → ℕ}
    (hmult1 : mult 1 = 1) (hmult : ∀ n : ℕ, mult n ≤ n * (n + 1)) (u : ℝ) :
    Summable (lattice2DKernelTermAt c mult u) ∧
    lattice2DThetaKernel c mult (-u) = lattice2DThetaKernel c mult u ∧
    0 < lattice2DThetaKernel c mult u ∧
    ∀ N : ℕ, ∑ k ∈ Finset.range N, lattice2DKernelTermAt c mult u k ≤
      lattice2DThetaKernel c mult u := by
  have hsum := lattice2DKernelTermAt_summable hc hmult u
  have hcut : ∀ N : ℕ, ∑ k ∈ Finset.range N, lattice2DKernelTermAt c mult u k ≤
      lattice2DThetaKernel c mult u := fun N =>
    hsum.sum_le_tsum (Finset.range N) (fun k _ => lattice2DKernelTermAt_nonneg hc mult u k)
  have hterm0 : 0 < lattice2DKernelTermAt c mult u 0 := by
    unfold lattice2DKernelTermAt; dsimp only; rw [hmult1, Nat.cast_one, one_mul]
    have h0 := lattice2d_kernel_term_pos_of_two_lt hc (abs_nonneg u) le_rfl
    simp only [Nat.cast_one] at h0
    exact mul_pos (Real.exp_pos _) h0
  exact ⟨hsum, by simp only [lattice2DThetaKernel, lattice2DKernelTermAt, abs_neg],
    lt_of_lt_of_le hterm0 (by simpa only [Finset.sum_range_one] using hcut 1), hcut⟩

/-- **2D Lattice Theta Kernel Positivity, Evenness, Cutoff Dominance & `R14-GUARD-C2a`/`C2b` Contract
    (`15-M3` Theorem 3):** -/
theorem lattice2d_theta_kernel_pos_and_even_contract :
    (∀ u : ℝ,
      Summable (lattice2DKernelTermAt Real.pi normMultQi u) ∧
      lattice2DThetaKernelQi (-u) = lattice2DThetaKernelQi u ∧
      (0 ≤ u → 0 < lattice2DThetaKernelQi u) ∧
      ∀ N : ℕ, ∑ k ∈ Finset.range N, lattice2DKernelTermAt Real.pi normMultQi u k ≤
        lattice2DThetaKernelQi u) ∧
    (∀ u : ℝ,
      Summable (lattice2DKernelTermAt (2 * Real.pi / Real.sqrt 3) normMultQw u) ∧
      lattice2DThetaKernelQw (-u) = lattice2DThetaKernelQw u ∧
      (0 ≤ u → 0 < lattice2DThetaKernelQw u) ∧
      ∀ N : ℕ, ∑ k ∈ Finset.range N,
        lattice2DKernelTermAt (2 * Real.pi / Real.sqrt 3) normMultQw u k ≤
        lattice2DThetaKernelQw u) ∧
    (∀ (γ : ℕ → ℝ) (d n : ℕ),
      Polynomial.derivative (jensenPoly γ (d + 1) n) =
        Polynomial.C ((d + 1 : ℝ)) * jensenPoly γ d (n + 1)) ∧
    (∀ {n d : ℕ} {U : ℝ}, 2 ≤ n → 0 < U →
      4 * (d : ℝ) * U ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) →
      (d : ℝ) ≤ kimLeeRadius n U ∧
      (d : ℝ) ≤ kimLeeDiscRadius (8 * d * Nat.ceil (U ^ 2) + 1) U) ∧
    (∀ f : Family, AllJensenHyperbolicContract f.gamma ↔
      ∀ z : ℂ, jensenLimitFn f.gamma z = 0 → z.im = 0) := by
  have hpi2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hqw2 : 2 < 2 * Real.pi / Real.sqrt 3 := two_lt_two_pi_div_sqrt_three
  refine ⟨fun u => ?_, fun u => ?_, jensenPoly_derivative_eq_mul_shift,
    fun {_ _ _} hn2 hU hcut => exactMu_kimLeeRadius_compression_and_d64_witness hn2 hU hcut,
    all_jensen_iff_real_zeros⟩
  · obtain ⟨hs, hev, hp, hc⟩ := lattice2DThetaKernel_pos_and_cutoff hpi2 normMultQi_one normMultQi_le u
    exact ⟨hs, hev, fun _ => hp, hc⟩
  · obtain ⟨hs, hev, hp, hc⟩ := lattice2DThetaKernel_pos_and_cutoff hqw2 normMultQw_one normMultQw_le u
    exact ⟨hs, hev, fun _ => hp, hc⟩

-- ============================================================================
-- SECTION 3: GENERAL JACOBI & HERMITE FLEXPONENT CHRISTOFFEL–DARBOUX + BEZOUTIANT
-- ============================================================================

/-- General three-term orthonormal Jacobi polynomial recurrence for arbitrary `(a, b)` (`a_n > 0`).
    Requires zero Carleman divergence hypothesis and allows arbitrary non-zero diagonal `b_n`. -/
noncomputable def jacobiPoly (a b : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => (x - b 0) / a 0
  | n + 2, x => ((x - b (n + 1)) * jacobiPoly a b (n + 1) x - a n * jacobiPoly a b n x) / a (n + 1)

/-- Probabilists' Hermite polynomials `He_n(x)` (`He_0 = 1`, `He_1 = x`, `He_{n+2} = x He_{n+1} - (n+1) He_n`). -/
noncomputable def probHermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => x * probHermite (n + 1) x - ((n + 1 : ℕ) : ℝ) * probHermite n x

/-- **General Finite-Degree Jacobi Christoffel–Darboux Identity (`∀ a b`, `∀ n, 0 < a n`):** -/
theorem jacobiPoly_christoffel_darboux (a b : ℕ → ℝ) (ha : ∀ n : ℕ, 0 < a n)
    (d : ℕ) (x y : ℝ) :
    a d * (jacobiPoly a b (d + 1) x * jacobiPoly a b d y -
        jacobiPoly a b (d + 1) y * jacobiPoly a b d x) =
      (x - y) * ∑ k ∈ Finset.range (d + 1), jacobiPoly a b k x * jacobiPoly a b k y := by
  induction d with
  | zero =>
    rw [Nat.zero_add, Finset.sum_range_one]
    simp only [jacobiPoly]
    have ha0 : a 0 ≠ 0 := (ha 0).ne'
    rw [mul_one, mul_one, mul_sub, mul_div_cancel₀ _ ha0, mul_div_cancel₀ _ ha0]; ring
  | succ m ih =>
    have hm1 : a (m + 1) ≠ 0 := (ha (m + 1)).ne'
    have hrx : a (m + 1) * jacobiPoly a b (m + 2) x =
        (x - b (m + 1)) * jacobiPoly a b (m + 1) x - a m * jacobiPoly a b m x := by
      rw [jacobiPoly, mul_div_cancel₀ _ hm1]
    have hry : a (m + 1) * jacobiPoly a b (m + 2) y =
        (y - b (m + 1)) * jacobiPoly a b (m + 1) y - a m * jacobiPoly a b m y := by
      rw [jacobiPoly, mul_div_cancel₀ _ hm1]
    calc a (m + 1) * (jacobiPoly a b (m + 2) x * jacobiPoly a b (m + 1) y -
            jacobiPoly a b (m + 2) y * jacobiPoly a b (m + 1) x)
        = (a (m + 1) * jacobiPoly a b (m + 2) x) * jacobiPoly a b (m + 1) y -
          (a (m + 1) * jacobiPoly a b (m + 2) y) * jacobiPoly a b (m + 1) x := by ring
      _ = ((x - b (m + 1)) * jacobiPoly a b (m + 1) x - a m * jacobiPoly a b m x) *
            jacobiPoly a b (m + 1) y -
          ((y - b (m + 1)) * jacobiPoly a b (m + 1) y - a m * jacobiPoly a b m y) *
            jacobiPoly a b (m + 1) x := by rw [hrx, hry]
      _ = (x - y) * (jacobiPoly a b (m + 1) x * jacobiPoly a b (m + 1) y) +
          a m * (jacobiPoly a b (m + 1) x * jacobiPoly a b m y -
            jacobiPoly a b (m + 1) y * jacobiPoly a b m x) := by ring
      _ = (x - y) * ((∑ k ∈ Finset.range (m + 1), jacobiPoly a b k x * jacobiPoly a b k y) +
            jacobiPoly a b (m + 1) x * jacobiPoly a b (m + 1) y) := by rw [ih]; ring
      _ = (x - y) * ∑ k ∈ Finset.range (m + 2), jacobiPoly a b k x * jacobiPoly a b k y := by
            rw [← Finset.sum_range_succ]

private lemma sqrt_factorial_succ (n : ℕ) :
    Real.sqrt ((Nat.factorial (n + 1) : ℕ) : ℝ) =
      Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial n : ℕ) : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]

private lemma mul_div_mul_div_cancel {p q c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    c * ((p / (c * d)) * (q / d)) * (d * d) = p * q := by
  have h1 : p / (c * d) * (c * d) = p := div_mul_cancel₀ p (mul_ne_zero hc hd)
  have h2 : q / d * d = q := div_mul_cancel₀ q hd
  linear_combination (q / d) * d * h1 + p * h2

/-- Exact normalization bridge between `jacobiPoly (√(n+1)) 0` and probabilists' Hermite `He_k / √(k!)`. -/
theorem jacobiPoly_hermite_eq (k : ℕ) (x : ℝ) :
    jacobiPoly (fun n => Real.sqrt ((n + 1 : ℕ) : ℝ)) (fun _ => 0) k x =
      probHermite k x / Real.sqrt ((Nat.factorial k : ℕ) : ℝ) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    rcases k with _ | _ | n
    · simp [jacobiPoly, probHermite]
    · simp [jacobiPoly, probHermite]
    · rw [jacobiPoly, probHermite, ih (n + 1) (Nat.lt_succ_self _),
        ih n (Nat.lt_succ_of_lt (Nat.lt_succ_self n))]
      have hsn : Real.sqrt ((Nat.factorial n : ℕ) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
      have hs1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))).ne'
      have hsq1 : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hnum :
          (x - 0) * (probHermite (n + 1) x / (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial n : ℕ) : ℝ))) -
            Real.sqrt ((n + 1 : ℕ) : ℝ) * (probHermite n x / Real.sqrt ((Nat.factorial n : ℕ) : ℝ)) =
          (x * probHermite (n + 1) x - ((n + 1 : ℕ) : ℝ) * probHermite n x) /
            (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial n : ℕ) : ℝ)) := by
        rw [sub_zero, eq_div_iff (mul_ne_zero hs1 hsn)]
        have h1 := div_mul_cancel₀ (probHermite (n + 1) x) (mul_ne_zero hs1 hsn)
        have h2 := div_mul_cancel₀ (probHermite n x) hsn
        linear_combination x * h1 - Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) * h2 -
          probHermite n x * hsq1
      rw [sqrt_factorial_succ (n + 1), sqrt_factorial_succ n, hnum, div_div,
        mul_comm (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial n : ℕ) : ℝ))]

/-- **Probabilists' Hermite Flexponent (`1/k!`) Christoffel–Darboux Specialization:** -/
theorem probHermite_christoffel_darboux_flexponent (d : ℕ) (x y : ℝ) :
    probHermite (d + 1) x * probHermite d y - probHermite (d + 1) y * probHermite d x =
      (x - y) * ((Nat.factorial d : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (d + 1),
          (probHermite k x * probHermite k y / ((Nat.factorial k : ℕ) : ℝ)) := by
  let aH : ℕ → ℝ := fun n => Real.sqrt ((n + 1 : ℕ) : ℝ)
  have haH : ∀ n : ℕ, 0 < aH n := fun n => Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hcd := jacobiPoly_christoffel_darboux aH (fun _ => 0) haH d x y
  have hrhs : ∑ k ∈ Finset.range (d + 1), jacobiPoly aH (fun _ => 0) k x * jacobiPoly aH (fun _ => 0) k y =
      ∑ k ∈ Finset.range (d + 1), (probHermite k x * probHermite k y / ((Nat.factorial k : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun k _ => by
      rw [jacobiPoly_hermite_eq k x, jacobiPoly_hermite_eq k y, div_mul_div_comm,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hsd : Real.sqrt ((Nat.factorial d : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos d))).ne'
  have hfd_ne : ((Nat.factorial d : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos d)).ne'
  have hlhs : aH d * (jacobiPoly aH (fun _ => 0) (d + 1) x * jacobiPoly aH (fun _ => 0) d y -
        jacobiPoly aH (fun _ => 0) (d + 1) y * jacobiPoly aH (fun _ => 0) d x) =
      (probHermite (d + 1) x * probHermite d y - probHermite (d + 1) y * probHermite d x) /
        ((Nat.factorial d : ℕ) : ℝ) := by
    rw [jacobiPoly_hermite_eq (d + 1) x, jacobiPoly_hermite_eq d y,
      jacobiPoly_hermite_eq (d + 1) y, jacobiPoly_hermite_eq d x, sqrt_factorial_succ d,
      eq_div_iff hfd_ne]
    dsimp only [aH]
    have hsd2 : Real.sqrt ((Nat.factorial d : ℕ) : ℝ) * Real.sqrt ((Nat.factorial d : ℕ) : ℝ) =
        ((Nat.factorial d : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    conv_lhs => rhs; rw [← hsd2]
    linear_combination
      mul_div_mul_div_cancel (p := probHermite (d + 1) x) (q := probHermite d y) (haH d).ne' hsd -
      mul_div_mul_div_cancel (p := probHermite (d + 1) y) (q := probHermite d x) (haH d).ne' hsd
  rw [hlhs, hrhs] at hcd
  rw [(div_eq_iff hfd_ne).mp hcd]; ring

private lemma quadForm_congruence_eq {d : ℕ} (B C : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ (Cᵀ * B * C).mulVec u = (C.mulVec u) ⬝ᵥ B.mulVec (C.mulVec u) := by
  have hvec : Matrix.vecMul u Cᵀ = C.mulVec u := by
    ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]

/-- Every lower-triangular real matrix with nonzero diagonal entries is invertible (`IsUnit C`). -/
theorem lowerTriangular_isUnit {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (hlo : ∀ i j : Fin d, i < j → C i j = 0) (hdiag : ∀ i : Fin d, C i i ≠ 0) :
    IsUnit C := by
  have h_inj : ∀ w : Fin d → ℝ, C.mulVec w = 0 → w = 0 := by
    intro w hCw
    have hstep : ∀ n : ℕ, ∀ i : Fin d, i.1 = n → w i = 0 := fun n => by
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro i hi
        have hrow : ∑ k : Fin d, C i k * w k = 0 := congrFun hCw i
        rw [← Finset.add_sum_erase Finset.univ (fun k => C i k * w k) (Finset.mem_univ i)] at hrow
        have hrest : ∑ k ∈ Finset.univ.erase i, C i k * w k = 0 :=
          Finset.sum_eq_zero fun k hk => by
            rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with hlt | hgt
            · rw [ih k.1 (hi ▸ hlt) k rfl, mul_zero]
            · rw [hlo i k hgt, zero_mul]
        rw [hrest, add_zero] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hdiag i)
    exact funext fun i => hstep i.1 i rfl
  have h_surj : ∀ b : Fin d → ℝ, ∃ x : Fin d → ℝ, C.mulVec x = b := fun b => by
    have hstep : ∀ m : ℕ, m ≤ d → ∃ x : Fin d → ℝ, ∀ i : Fin d, i.1 < m → (C.mulVec x) i = b i := by
      intro m; induction m with
      | zero => exact fun _ => ⟨0, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
      | succ m ih =>
        intro hm
        obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hm)
        let i₀ : Fin d := ⟨m, hm⟩
        let F : Finset (Fin d) := Finset.univ.filter (fun k : Fin d => k < i₀)
        let s : ℝ := ∑ k ∈ F, C i₀ k * x k
        let x' : Fin d → ℝ := fun k => if k = i₀ then (b i₀ - s) / C i₀ i₀ else x k
        refine ⟨x', fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · rw [← hx i hlt]
          change ∑ k : Fin d, C i k * x' k = ∑ k : Fin d, C i k * x k
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hki : k = i₀
          · subst hki; rw [hlo i i₀ hlt, zero_mul, zero_mul]
          · simp [x', hki]
        · have hi_eq : i = i₀ := Fin.ext heq; subst hi_eq
          change ∑ k : Fin d, C i₀ k * x' k = b i₀
          rw [← Finset.add_sum_erase Finset.univ (fun k => C i₀ k * x' k) (Finset.mem_univ i₀)]
          have hdiag_t : C i₀ i₀ * x' i₀ = b i₀ - s := by
            simp only [x', ↓reduceIte, mul_div_cancel₀ _ (hdiag i₀)]
          have hsub : F ⊆ Finset.univ.erase i₀ := fun k hk =>
            Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hk).2, Finset.mem_univ k⟩
          have herase : ∑ k ∈ Finset.univ.erase i₀, C i₀ k * x' k = s := by
            have h1 : ∑ k ∈ F, C i₀ k * x' k = ∑ k ∈ Finset.univ.erase i₀, C i₀ k * x' k :=
              Finset.sum_subset hsub fun k hk hnot => by
                have hgt : i₀ < k := lt_of_le_of_ne
                  (not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩))
                  (Finset.mem_erase.mp hk).1.symm
                rw [hlo i₀ k hgt, zero_mul]
            rw [← h1]
            exact Finset.sum_congr rfl fun k hk => by
              have hne : k ≠ i₀ := ne_of_lt (Finset.mem_filter.mp hk).2
              simp [x', hne]
          rw [hdiag_t, herase]; ring
    obtain ⟨x, hx⟩ := hstep d le_rfl; exact ⟨x, funext fun i => hx i i.2⟩
  let e : Fin d → Fin d → ℝ := fun j k => if k = j then 1 else 0
  have hmulVec_e : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d), (M.mulVec (e j)) i = M i j := by
    intro M i j; simp only [Matrix.mulVec, dotProduct, e]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  let col : Fin d → Fin d → ℝ := fun j => Classical.choose (h_surj (e j))
  have hcol : ∀ j : Fin d, C.mulVec (col j) = e j := fun j => Classical.choose_spec (h_surj (e j))
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => col j i)
  have hCD : C * D = 1 := by
    ext i j
    change ∑ k : Fin d, C i k * col j k = (1 : Matrix (Fin d) (Fin d) ℝ) i j
    rw [Matrix.one_apply]; simpa [Matrix.mulVec, dotProduct, e] using congrFun (hcol j) i
  have hDC : D * C = 1 := by
    ext i j
    have hCw0 : C.mulVec ((D * C).mulVec (e j) - e j) = 0 := by
      have hsub : ∀ u v : Fin d → ℝ, C.mulVec (u - v) = C.mulVec u - C.mulVec v := fun u v => by
        funext r; simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsub, Matrix.mulVec_mulVec, ← mul_assoc, hCD, one_mul, sub_self]
    have h1 := congrFun (sub_eq_zero.mp (h_inj _ hCw0)) i
    rw [hmulVec_e (D * C) i j] at h1; rw [h1, Matrix.one_apply]
  exact ⟨⟨C, D, hCD, hDC⟩, rfl⟩

/-- **Bezoutiant Quadratic-Form Congruence Signature Preservation (`IsUnit C`):** -/
theorem bezoutiant_congruence_posDef_iff {d : ℕ} (B C : Matrix (Fin d) (Fin d) ℝ)
    (hC : IsUnit C) :
    (∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ B.mulVec v) ↔
    (∀ u : Fin d → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Cᵀ * B * C).mulVec u) := by
  obtain ⟨uC, huC⟩ := hC
  have hinvL : (↑uC⁻¹ : Matrix (Fin d) (Fin d) ℝ) * C = 1 := by rw [← huC]; exact uC.inv_mul
  have hinvR : C * (↑uC⁻¹ : Matrix (Fin d) (Fin d) ℝ) = 1 := by rw [← huC]; exact uC.mul_inv
  refine ⟨fun hB u hu => ?_, fun hCBC v hv => ?_⟩
  · rw [quadForm_congruence_eq]
    apply hB; intro hCu0; apply hu
    calc u = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec u := (Matrix.one_mulVec u).symm
      _ = ((↑uC⁻¹ : Matrix (Fin d) (Fin d) ℝ) * C).mulVec u := by rw [hinvL]
      _ = (↑uC⁻¹ : Matrix (Fin d) (Fin d) ℝ).mulVec (C.mulVec u) := (Matrix.mulVec_mulVec u _ _).symm
      _ = 0 := by rw [hCu0, Matrix.mulVec_zero]
  · let u : Fin d → ℝ := (↑uC⁻¹ : Matrix (Fin d) (Fin d) ℝ).mulVec v
    have hu_ne : u ≠ 0 := fun hu0 => hv <|
      calc v = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (C * (↑uC⁻¹ : Matrix (Fin d) (Fin d) ℝ)).mulVec v := by rw [hinvR]
        _ = C.mulVec u := (Matrix.mulVec_mulVec v _ _).symm
        _ = 0 := by rw [hu0, Matrix.mulVec_zero]
    have hCu : C.mulVec u = v := by dsimp only [u]; rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec]
    simpa only [quadForm_congruence_eq, hCu] using hCBC u hu_ne

/-- **General Jacobi & Hermite Flexponent Christoffel–Darboux + Bezoutiant Congruence (`15-M3` Theorem 4):** -/
theorem jacobi_and_hermite_christoffel_darboux_flexponent :
    (∀ (a b : ℕ → ℝ), (∀ n : ℕ, 0 < a n) → ∀ (d : ℕ) (x y : ℝ),
      a d * (jacobiPoly a b (d + 1) x * jacobiPoly a b d y -
          jacobiPoly a b (d + 1) y * jacobiPoly a b d x) =
        (x - y) * ∑ k ∈ Finset.range (d + 1), jacobiPoly a b k x * jacobiPoly a b k y) ∧
    (∀ (k : ℕ) (x : ℝ),
      jacobiPoly (fun n => Real.sqrt ((n + 1 : ℕ) : ℝ)) (fun _ => 0) k x =
        probHermite k x / Real.sqrt ((Nat.factorial k : ℕ) : ℝ)) ∧
    (∀ (d : ℕ) (x y : ℝ),
      probHermite (d + 1) x * probHermite d y - probHermite (d + 1) y * probHermite d x =
        (x - y) * ((Nat.factorial d : ℕ) : ℝ) *
          ∑ k ∈ Finset.range (d + 1),
            (probHermite k x * probHermite k y / ((Nat.factorial k : ℕ) : ℝ))) ∧
    (∀ {d : ℕ} (B C : Matrix (Fin d) (Fin d) ℝ), IsUnit C →
      ((∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ B.mulVec v) ↔
       (∀ u : Fin d → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Cᵀ * B * C).mulVec u))) ∧
    (∀ {d : ℕ} (B C : Matrix (Fin d) (Fin d) ℝ),
      (∀ i j : Fin d, i < j → C i j = 0) → (∀ i : Fin d, C i i ≠ 0) →
      ((∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ B.mulVec v) ↔
       (∀ u : Fin d → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Cᵀ * B * C).mulVec u))) :=
  ⟨jacobiPoly_christoffel_darboux, jacobiPoly_hermite_eq,
   probHermite_christoffel_darboux_flexponent,
   fun {_} B C hC => bezoutiant_congruence_posDef_iff B C hC,
   fun {_} B C hlo hdiag => bezoutiant_congruence_posDef_iff B C (lowerTriangular_isUnit C hlo hdiag)⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.Complex2DLatticeThetaPositivityBridge
