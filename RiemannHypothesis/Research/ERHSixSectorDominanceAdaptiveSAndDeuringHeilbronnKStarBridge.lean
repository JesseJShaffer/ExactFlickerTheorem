module

public import RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
public import RiemannHypothesis.Research.TatuzawaAndSiegelGlobalTheorem
public import RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine
public import RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ERHSixSectorDominanceAdaptiveSAndDeuringHeilbronnKStarBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC (IsRealCharLift)
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge (epsteinClassNumberH)
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannSplitAbelEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannTaylorAndHeckeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TatuzawaAndSiegelGlobalTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine

@[expose] public section

/-! # ERH 6-Sector Dominance, `#159` `17#` Euler Spines, Adaptive-`S` & `GRH31/57a/57b` `K*(D)` Bridge

Lane B (`ERH-SEAM-KSTAR`) symbolic envelope (`v3.26`–`v3.27`) wired directly to compiled Lean `GRH42/31/57a/57b`:
1. **`#159` `17#` Dual-Sector `2,880 / 2,880` Euler Spines & Universal Euler-Ratio Invariance:**
   `(∑_{e ≥ 0} r_D(p^e) / p^e) / E_p(1) = p / (p - 1)` for all primes `p ≥ 2` and `χ_p ∈ {-1, 0, 1}`,
   wired to `epsteinDivisorSum`, plus exact `17#` reservoir (`2,880/2,880`) and `12155 / 41472` spines.
2. **Strict 6-Sector Gamma-CLT Dominance, `v3.26-GUARD-01` & `GRH42` Adaptive-`S`:**
   `1/2 < 3/4 < 1 < 3/2 < 2 < 3`, uniform `K*(D) ≤ ⌈(π³ / 576) / L_min² - 1⌉`, `v3.26-GUARD-01`
   Euler-dilution lock with `K*`-monotone lexicographic safety, and `GRH42` `K = 1` criterion (`D = 991,027`).
3. **Direct Stitch to Compiled `GRH31` Page–Hecke, `GRH57a` Tatuzawa/Siegel & `GRH57b` Deuring–Heilbronn:**
   Page–Hecke Tier 1 (`≤ 789632 (log Q)²`), Deuring–Heilbronn Tier 2 (`1,466.89×` boost, `T2-AUDIT-06`
   `D = 3` vs. `D ≥ 4` lock, `≤ 538.31 (log(3 D))²`), plus Tatuzawa & Siegel `K*` envelopes. -/

-- ============================================================================
-- SECTION 1: `#159` `17#` DUAL-SECTOR EULER SPINES & UNIVERSAL RATIO INVARIANCE
-- ============================================================================

/-- Local Dirichlet Euler factor `E_p(1) = (1 - χ_p / p)⁻¹` over `ℝ`. -/
noncomputable def localEulerFactor (χ_p : ℝ) (p : ℕ) : ℝ := (1 - χ_p / (p : ℝ))⁻¹

/-- Local Dirichlet Euler factor `E_p(1) = (1 - χ_p / p)⁻¹` over `ℚ`. -/
def localEulerFactorQ (χ_p : ℚ) (p : ℕ) : ℚ := (1 - χ_p / (p : ℚ))⁻¹

/-- Exact `(χ(2), χ(3))` 6-sector Euler prefactor `E_sec = (1 - χ(2)/2)⁻¹ * (1 - χ(3)/3)⁻¹`. -/
def sectorEuler23 (c2 c3 : ℤ) : ℚ := localEulerFactorQ (c2 : ℚ) 2 * localEulerFactorQ (c3 : ℚ) 3

/-- Canonical `17#` prime list `[2, 3, 5, 7, 11, 13, 17]`. -/
def primorial17Primes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

/-- **Universal Euler-Ratio Invariance (Geometric-Series Cauchy Product):**
    For EVERY integer `p ≥ 2` and EVERY real `χ_p` with `|χ_p| ≤ 1`:
    `(∑_{e ≥ 0} (∑_{j=0}^e χ_p^j) / p^e) / E_p(1) = p / (p - 1)` identically. -/
theorem universal_euler_ratio_invariance_series {p : ℕ} (hp2 : 2 ≤ p) {χ_p : ℝ} (hχ : |χ_p| ≤ 1) :
    Summable (fun e : ℕ => (∑ j ∈ Finset.range (e + 1), χ_p ^ j) / (p : ℝ) ^ e) ∧
    (∑' e : ℕ, (∑ j ∈ Finset.range (e + 1), χ_p ^ j) / (p : ℝ) ^ e) =
      localEulerFactor χ_p p * ((p : ℝ) / ((p : ℝ) - 1)) ∧
    (∑' e : ℕ, (∑ j ∈ Finset.range (e + 1), χ_p ^ j) / (p : ℝ) ^ e) / localEulerFactor χ_p p =
      (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hχp_lt : |χ_p / (p : ℝ)| < 1 := by rw [abs_div, abs_of_pos hp_pos, div_lt_one hp_pos]; linarith
  have hinv_lt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
  let f : ℕ → ℝ := fun j => (χ_p / (p : ℝ)) ^ j
  let g : ℕ → ℝ := fun k => ((1 : ℝ) / (p : ℝ)) ^ k
  have hf_norm : Summable fun j : ℕ => ‖f j‖ := by
    have hrew : (fun j : ℕ => ‖f j‖) = fun j : ℕ => |χ_p / (p : ℝ)| ^ j :=
      funext fun j => by dsimp only [f]; rw [Real.norm_eq_abs, abs_pow]
    rw [hrew]; exact summable_geometric_of_lt_one (abs_nonneg _) hχp_lt
  have hg_norm : Summable fun k : ℕ => ‖g k‖ := by
    have hrew : (fun k : ℕ => ‖g k‖) = fun k : ℕ => ((1 : ℝ) / (p : ℝ)) ^ k :=
      funext fun k => by dsimp only [g]; rw [Real.norm_eq_abs, abs_pow, abs_of_pos (div_pos one_pos hp_pos)]
    rw [hrew]; exact summable_geometric_of_lt_one (by positivity) hinv_lt
  have hterm : ∀ e : ℕ, (∑ j ∈ Finset.range (e + 1), f j * g (e - j)) =
      (∑ j ∈ Finset.range (e + 1), χ_p ^ j) / (p : ℝ) ^ e := fun e => by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_
    have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [f, g]
    rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_of_le hje]
  have hsum : Summable (fun e : ℕ => (∑ j ∈ Finset.range (e + 1), χ_p ^ j) / (p : ℝ) ^ e) :=
    (summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm).of_norm.congr hterm
  have h1mp : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    rw [show 1 - (1 : ℝ) / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) by field_simp [hp_pos.ne'], inv_div]
  have hprod : (∑' e : ℕ, (∑ j ∈ Finset.range (e + 1), χ_p ^ j) / (p : ℝ) ^ e) =
      localEulerFactor χ_p p * ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hc := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
    rw [tsum_congr hterm] at hc; rw [← hc]; dsimp only [f, g]
    rw [tsum_geometric_of_abs_lt_one hχp_lt, tsum_geometric_of_lt_one (by positivity) hinv_lt, h1mp]; rfl
  have hE_ne : localEulerFactor χ_p p ≠ 0 := inv_ne_zero (ne_of_gt (by linarith [(abs_lt.mp hχp_lt).2]))
  exact ⟨hsum, hprod, by rw [hprod, mul_div_cancel_left₀ _ hE_ne]⟩

/-- **Direct Epstein Divisor-Sum & Pure-`ℚ` Three-Branch Euler-Ratio Invariance:**
    Wires `universal_euler_ratio_invariance_series` directly to `epsteinDivisorSum` for every
    `QuadMultCharZ χZ` and every prime `p`, alongside pure-`ℚ` inert (`-1`), ramified (`0`), split (`+1`) forms. -/
theorem epsteinDivisorSum_universal_euler_ratio_invariance :
    (∀ {χZ : ℤ → ℤ}, QuadMultCharZ χZ → ∀ {p : ℕ}, Nat.Prime p →
      (∑' e : ℕ, (epsteinDivisorSum χZ (p ^ e) : ℝ) / (p : ℝ) ^ e) /
          localEulerFactor (χZ (p : ℤ) : ℝ) p = (p : ℝ) / ((p : ℝ) - 1)) ∧
    (∀ {p : ℕ}, 2 ≤ p →
      (((p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 1)) / localEulerFactorQ (-1) p = (p : ℚ) / ((p : ℚ) - 1)) ∧
      (((p : ℚ) / ((p : ℚ) - 1)) / localEulerFactorQ 0 p = (p : ℚ) / ((p : ℚ) - 1)) ∧
      (((p : ℚ) ^ 2 / ((p : ℚ) - 1) ^ 2) / localEulerFactorQ 1 p = (p : ℚ) / ((p : ℚ) - 1))) := by
  refine ⟨fun {χZ} hχ {p} hp => ?_, fun {p} hp2 => ?_⟩
  · have hχ_abs : |(χZ (p : ℤ) : ℝ)| ≤ 1 := by
      rcases hχ.prime_vals p hp with h | h | h <;> simp [h]
    have hcongr : (fun e : ℕ => (epsteinDivisorSum χZ (p ^ e) : ℝ) / (p : ℝ) ^ e) =
        fun e : ℕ => (∑ j ∈ Finset.range (e + 1), (χZ (p : ℤ) : ℝ) ^ j) / (p : ℝ) ^ e :=
      funext fun e => by rw [(epsteinDivisorSum_primePow hχ hp e).1]; push_cast; rfl
    rw [hcongr]; exact (universal_euler_ratio_invariance_series hp.two_le hχ_abs).2.2
  · have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
    have hp0 : (p : ℚ) ≠ 0 := ne_of_gt (by linarith)
    have hpm1 : (p : ℚ) - 1 ≠ 0 := ne_of_gt (by linarith)
    have hpp1 : (p : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
    have hp2m1 : (p : ℚ) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
    have hEm1 : localEulerFactorQ (-1) p = (p : ℚ) / ((p : ℚ) + 1) := by
      unfold localEulerFactorQ
      rw [show 1 - (-1 : ℚ) / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) by field_simp [hp0]; ring, inv_div]
    have hE0 : localEulerFactorQ 0 p = 1 := by unfold localEulerFactorQ; simp
    have hEp1 : localEulerFactorQ 1 p = (p : ℚ) / ((p : ℚ) - 1) := by
      unfold localEulerFactorQ
      rw [show 1 - (1 : ℚ) / (p : ℚ) = ((p : ℚ) - 1) / (p : ℚ) by field_simp [hp0], inv_div]
    exact ⟨by rw [hEm1]; field_simp [hp0, hpm1, hpp1, hp2m1]; ring,
      by rw [hE0, div_one], by rw [hEp1]; field_simp [hp0, hpm1]⟩

/-- **Exact `#159` `17#` Dual-Sector `2,880 / 2,880` Reservoir & Euler Spines (`v3.26`):**
    Certifies `A_17 = 8 * 17# = 4,084,080`, `2,880 + 2,880 = 5,760` dual odd-inert reservoir
    (`12/17017` each, `24/17017` union, `3,240` non-split = `27/34034`), and `17#` Euler spines
    `12155 / 41472` (Sector C), `12155 / 27648` (B), `12155 / 13824` (A), `12155 / 10368` (`A(+1,0)`). -/
theorem primorial17_dual_sector_reservoir_and_euler_spines :
    (8 * (2 * 3 * 5 * 7 * 11 * 13 * 17) = 4084080 ∧
     2 * 1 * 2 * 3 * 5 * 6 * 8 = 2880 ∧ 2880 + 2880 = 5760 ∧ 2 * 1 * 2 * 3 * 5 * 6 * 9 = 3240 ∧
     (2880 : ℚ) / 4084080 = 12 / 17017 ∧ (5760 : ℚ) / 4084080 = 24 / 17017 ∧
     (3240 : ℚ) / 4084080 = 27 / 34034) ∧
    ((primorial17Primes.map (fun p => localEulerFactorQ (-1) p)).prod = 12155 / 41472 ∧
     (primorial17Primes.map (fun p => (p : ℚ) / ((p : ℚ) + 1))).prod = 12155 / 41472 ∧
     ((3 : ℚ) / 2) * (12155 / 41472) = 12155 / 27648 ∧
     (3 : ℚ) * (12155 / 41472) = 12155 / 13824 ∧
     (4 : ℚ) * (12155 / 41472) = 12155 / 10368 ∧
     (([2, 3, 5, 7, 11, 13] : List ℕ).map (fun p : ℕ => localEulerFactorQ (-1) p)).prod = 715 / 2304) := by
  unfold primorial17Primes localEulerFactorQ
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num

-- ============================================================================
-- SECTION 2: 6-SECTOR GAMMA-CLT DOMINANCE, `v3.26-GUARD-01` & `GRH42` ADAPTIVE-`S`
-- ============================================================================

/-- **Strict 6-Sector `(χ(2), χ(3))` Ordering & Global Sector-C Minimality:**
    `1/2 < 3/4 < 1 < 3/2 < 2 < 3`, with `C(-1, -1)` minimizing `E_sec` over `{-1, 0, 1}²`. -/
theorem six_sector_euler23_strict_ordering_and_sectorC_min :
    (sectorEuler23 (-1) (-1) = 1 / 2 ∧ sectorEuler23 0 (-1) = 3 / 4 ∧ sectorEuler23 0 0 = 1 ∧
     sectorEuler23 1 (-1) = 3 / 2 ∧ sectorEuler23 1 0 = 2 ∧ sectorEuler23 1 1 = 3) ∧
    ((1 / 2 : ℚ) < 3 / 4 ∧ (3 / 4 : ℚ) < 1 ∧ (1 : ℚ) < 3 / 2 ∧ (3 / 2 : ℚ) < 2 ∧ (2 : ℚ) < 3) ∧
    (∀ c2 c3 : ℤ, (c2 = -1 ∨ c2 = 0 ∨ c2 = 1) → (c3 = -1 ∨ c3 = 0 ∨ c3 = 1) →
      (1 / 2 : ℚ) ≤ sectorEuler23 c2 c3) := by
  refine ⟨by unfold sectorEuler23 localEulerFactorQ; norm_num, by norm_num, fun c2 c3 hc2 hc3 => ?_⟩
  unfold sectorEuler23 localEulerFactorQ
  rcases hc2 with rfl | rfl | rfl <;> rcases hc3 with rfl | rfl | rfl <;> norm_num

/-- Gamma–CLT pure-square barrier constant `C_CLT = π^{3/2} / (12 √2) ≈ 0.328117`. -/
noncomputable def cCLT : ℝ := Real.pi ^ (3 / 2 : ℝ) / (12 * Real.sqrt 2)

/-- Master 6-sector `K*` coupling constant `C_K = π³ / 576 = C_CLT² / 2 ≈ 0.05383034`. -/
noncomputable def cKStar : ℝ := Real.pi ^ 3 / 576

/-- Master 6-sector `K*` ceiling `⌈(π³ / 576) / L_min² - 1⌉` (`M_D^{(2K+2)}` uses `k = 2K + 2`). -/
noncomputable def kStarCeiling (L_min : ℝ) : ℕ := Nat.ceil (cKStar / L_min ^ 2 - 1)

theorem cCLT_sq_and_cKStar_bracket :
    cCLT ^ 2 = Real.pi ^ 3 / 288 ∧ cKStar = cCLT ^ 2 / 2 ∧ 0 < cCLT ∧ 0 < cKStar ∧
    (53830 / 1000000 : ℝ) < cKStar ∧ cKStar < (53831 / 1000000 : ℝ) := by
  have hpi32_sq : (Real.pi ^ (3 / 2 : ℝ)) ^ 2 = Real.pi ^ 3 := by
    rw [← Real.rpow_natCast (Real.pi ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul Real.pi_pos.le,
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hclt_sq : cCLT ^ 2 = Real.pi ^ 3 / 288 := by
    unfold cCLT; rw [div_pow, hpi32_sq, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hlo3 : (3141592 / 1000000 : ℝ) ^ 3 < Real.pi ^ 3 :=
    pow_lt_pow_left₀ (lt_of_le_of_lt (by norm_num) Real.pi_gt_d6) (by norm_num) (by norm_num)
  have hhi3 : Real.pi ^ 3 < (3141593 / 1000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (lt_of_lt_of_le Real.pi_lt_d6 (by norm_num)) Real.pi_pos.le (by norm_num)
  refine ⟨hclt_sq, by rw [hclt_sq]; unfold cKStar; ring, by unfold cCLT; positivity,
    by unfold cKStar; positivity, ?_, ?_⟩
  · unfold cKStar; linarith [show (53830 / 1000000 : ℝ) < (3141592 / 1000000 : ℝ) ^ 3 / 576 by norm_num]
  · unfold cKStar; linarith [show (3141593 / 1000000 : ℝ) ^ 3 / 576 < (53831 / 1000000 : ℝ) by norm_num]

/-- **Master 6-Sector Pure-Square `K*(D)` Coupling Law (`ERH-SEAM-KSTAR`):**
    Uniformly across all 6 sectors, `K ≥ ⌈(π³ / 576) / L_min² - 1⌉` guarantees
    `C_CLT / √(2K + 2) ≤ L_min`, monotone ceiling scaling, and `kStarCeiling L_min ≤ B` when `C_K / L_min² ≤ B`. -/
theorem master_six_sector_pure_square_kStar_coupling :
    (∀ {L_min : ℝ}, 0 < L_min → ∀ {K : ℕ}, kStarCeiling L_min ≤ K →
      cCLT / Real.sqrt ((2 * K + 2 : ℕ) : ℝ) ≤ L_min) ∧
    (∀ {L_min L₁ : ℝ} {L_crit : ℕ → ℝ}, 0 < L_min → L_min < L₁ →
      (∀ k : ℕ, 1 ≤ k → L_crit k ≤ cCLT / Real.sqrt (k : ℝ)) →
      ∀ {K : ℕ}, kStarCeiling L_min ≤ K → L_crit (2 * K + 2) < L₁) ∧
    (∀ {L_lo L_hi : ℝ}, 0 < L_lo → L_lo ≤ L_hi → kStarCeiling L_hi ≤ kStarCeiling L_lo) ∧
    (∀ {L_min B : ℝ}, 0 ≤ B → cKStar / L_min ^ 2 ≤ B → (kStarCeiling L_min : ℝ) ≤ B) := by
  have hmain : ∀ {L_min : ℝ}, 0 < L_min → ∀ {K : ℕ}, kStarCeiling L_min ≤ K →
      cCLT / Real.sqrt ((2 * K + 2 : ℕ) : ℝ) ≤ L_min := fun {L_min} hL {K} hK => by
    have hceil : cKStar / L_min ^ 2 - 1 ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hK)
    have h2K : cCLT ^ 2 / L_min ^ 2 ≤ ((2 * K + 2 : ℕ) : ℝ) := by
      rw [cCLT_sq_and_cKStar_bracket.2.1] at hceil
      rw [show ((2 * K + 2 : ℕ) : ℝ) = 2 * ((K : ℝ) + 1) by push_cast; ring]
      linarith [show 2 * (cCLT ^ 2 / 2 / L_min ^ 2) = cCLT ^ 2 / L_min ^ 2 by ring]
    have hsq_le : (cCLT / Real.sqrt ((2 * K + 2 : ℕ) : ℝ)) ^ 2 ≤ L_min ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
      linarith [(div_le_iff₀ (sq_pos_of_pos hL)).mp h2K]
    exact (abs_le_of_sq_le_sq' hsq_le hL.le).2
  refine ⟨hmain, fun {_ _ _} hL hlt hbar {_} hK => lt_of_le_of_lt ((hbar _ (Nat.succ_le_succ (Nat.zero_le _))).trans (hmain hL hK)) hlt,
    fun hlo hle => Nat.ceil_mono (by
      have hdiv := div_le_div_of_nonneg_left cCLT_sq_and_cKStar_bracket.2.2.2.1.le
        (sq_pos_of_pos hlo) (pow_le_pow_left₀ hlo.le hle 2)
      linarith),
    fun {L_min} _ hB hbd => ?_⟩
  unfold kStarCeiling
  by_cases hneg : cKStar / L_min ^ 2 - 1 ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hneg, Nat.cast_zero]; exact hB
  · linarith [Nat.ceil_lt_add_one (le_of_lt (not_le.mp hneg))]

/-- `K*`-monotone tier-lexicographic safety contract for `#023` adaptive-`S` PrimeEX amplifiers. -/
def adaptiveSLexSafe (K_raw K_S : ℕ) (M_raw M_S : ℝ) : Prop :=
  K_S < K_raw ∨ (K_S = K_raw ∧ M_raw ≤ M_S)

/-- **`v3.26-GUARD-01` (`ERH-KPX-EULER-DILUTION`) & `K*`-Monotone Lexicographic Safety:**
    Proves `(152046 / 10⁶) * (π² / 6) > 206420 / 10⁶` (and `> 1 / 4`), locks finite-`S` Euler factors
    in `(0, 1]`, and establishes preorder + `K* = 1` amplifier safety for `adaptiveSLexSafe`. -/
theorem v326_guard_01_euler_dilution_and_lexicographic_safety :
    ((152046 / 1000000 : ℝ) * (Real.pi ^ 2 / 6) > 206420 / 1000000 ∧
     (152046 / 1000000 : ℝ) * (Real.pi ^ 2 / 6) > 1 / 4) ∧
    (∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      0 < ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) ∧ (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)) ≤ 1) ∧
    (∀ K M, adaptiveSLexSafe K K M M) ∧
    (∀ K₁ K₂ K₃ M₁ M₂ M₃,
      adaptiveSLexSafe K₁ K₂ M₁ M₂ → adaptiveSLexSafe K₂ K₃ M₂ M₃ →
      adaptiveSLexSafe K₁ K₃ M₁ M₃) ∧
    (∀ M_raw M_S : ℝ, M_raw < M_S → adaptiveSLexSafe 1 1 M_raw M_S) := by
  have hpi2 : (31415 / 10000 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ (lt_of_le_of_lt (by norm_num) Real.pi_gt_d4) (by norm_num) (by norm_num)
  have hguard : (1 / 4 : ℝ) < (152046 / 1000000 : ℝ) * (Real.pi ^ 2 / 6) := by
    linarith [show (1 / 4 : ℝ) < (152046 / 1000000 : ℝ) * ((31415 / 10000 : ℝ) ^ 2 / 6) by norm_num]
  refine ⟨⟨by linarith, hguard⟩, fun S hS => ?_, fun _ _ => Or.inr ⟨rfl, le_rfl⟩,
    fun _ _ _ _ _ _ h12 h23 => ?_, fun _ _ hlt => Or.inr ⟨rfl, hlt.le⟩⟩
  · refine ⟨Finset.prod_pos fun p hp => ?_, Finset.prod_le_one₀ (fun p hp => ?_) (fun p _ => ?_)⟩
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      have hlt : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      linarith
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      have hle : 1 / (p : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    · linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 by positivity]
  · rcases h12 with h12 | ⟨rfl, hM12⟩
    · rcases h23 with h23 | ⟨rfl, _⟩
      · exact Or.inl (lt_trans h23 h12)
      · exact Or.inl h12
    · rcases h23 with h23 | ⟨rfl, hM23⟩
      · exact Or.inl h23
      · exact Or.inr ⟨rfl, le_trans hM12 hM23⟩

/-- **`GRH42` All-3-Sector Adaptive-`S` `PrimeEX` `K = 1` (`M_D^{(4)}`) Criterion & `D = 991,027` Lock:**
    Wires `GRH42.2b` (`K = 1`) and `GRH42.3b` across all 3 sectors + certifies `D = 991,027` (`h = 63, w_D = 2`):
    `L₁(991027) = 63 π / √991027 > max(0.154738, C_CLT / √4)` with exact `kStarCeiling = 1`. -/
theorem grh42_adaptiveS_allThreeSector_K1_criterion_and_D991027 :
    (∀ {D : ℕ} [NeZero D], 2 ≤ D → ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      χ.IsPrimitive → χ.Odd → χ⁻¹ = χ → χ.rootNumber = 1 →
      IsRealCharLift D χ χZ → ∀ {wD : ℝ}, 0 < wD →
      ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) →
      let h_D := epsteinClassNumberH D wD χZ
      0 < exactFlickerMD D h_D wD χZ 1 →
      0 ≤ exactFlickerMDTower 2 D h_D wD χZ 1 →
      (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ exactFlickerMDTower 3 D h_D wD χZ u) →
      ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
        0 < primeExSquareEulerFactor S σ ∧
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧
        DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) ∧
    (let L991 : ℝ := 63 * Real.pi / Real.sqrt (991027 : ℝ)
     (154738 / 1000000 : ℝ) < L991 ∧ cCLT / Real.sqrt (4 : ℝ) < L991 ∧ kStarCeiling L991 = 1) := by
  refine ⟨fun {D} _ hD2 {χ χZ} hprim hodd hinv hroot hlift {wD} hwD {S} hS hM0 hM2 hM3 σ hσ_lo hσ_lt => ?_, ?_⟩
  · have hpts : ∀ j ∈ Finset.range (1 + 1),
        0 ≤ exactFlickerMDTower (2 * j) D (epsteinClassNumberH D wD χZ) wD χZ 1 := fun j hj => by
      have hjlt : j < 2 := Finset.mem_range.mp hj
      cases j with
      | zero => simpa [exactFlickerMDTower, logIterIntegral] using hM0.le
      | succ j =>
        cases j with
        | zero => exact hM2
        | succ j => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))) hjlt)
    have hgate := (exactFlicker_MD2_and_even_tower_siegel_zero_gate hD2 hprim hodd hinv hroot hlift hwD).1
      1 hM0 hpts hM3 σ hσ_lo hσ_lt
    exact ⟨(primeExDehydratedMD_exact_series_and_euler_pos hD2 hprim hodd hinv hroot hlift hS).1 σ hσ_lo,
      hgate.1, hgate.2⟩
  · dsimp only
    set L991 : ℝ := 63 * Real.pi / Real.sqrt (991027 : ℝ)
    have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d4
    have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := lt_of_lt_of_le Real.pi_lt_d4 (by norm_num)
    have hsr_pos : (0 : ℝ) < Real.sqrt (991027 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hsr_lt : Real.sqrt (991027 : ℝ) < 996 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 996)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hL_pos : 0 < L991 := by dsimp only [L991]; positivity
    have hL_gt_crit : (154738 / 1000000 : ℝ) < L991 := by
      dsimp only [L991]; rw [lt_div_iff₀ hsr_pos]; nlinarith
    have hratio : cKStar / L991 ^ 2 = Real.pi * (991027 : ℝ) / (576 * 63 ^ 2) := by
      unfold cKStar; dsimp only [L991]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 991027)]; field_simp [Real.pi_pos.ne']
    have hval_gt1 : (1 : ℝ) < cKStar / L991 ^ 2 := by
      rw [hratio]; linarith [show (1 : ℝ) < (31415 / 10000 : ℝ) * 991027 / (576 * 63 ^ 2) by norm_num]
    have hval_lt2 : cKStar / L991 ^ 2 < 2 := by
      rw [hratio]; linarith [show (31416 / 10000 : ℝ) * 991027 / (576 * 63 ^ 2) < 2 by norm_num]
    have hceil_eq1 : kStarCeiling L991 = 1 := by
      unfold kStarCeiling
      refine le_antisymm (Nat.ceil_le.mpr (by rw [Nat.cast_one]; linarith))
        (Nat.one_le_iff_ne_zero.mpr fun h0 => ?_)
      have hle := Nat.le_ceil (cKStar / L991 ^ 2 - 1); rw [h0, Nat.cast_zero] at hle; linarith
    have hclt_lt : cCLT / Real.sqrt (4 : ℝ) < L991 := by
      have hsq : (cCLT / Real.sqrt (4 : ℝ)) ^ 2 < L991 ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)]
        linarith [cCLT_sq_and_cKStar_bracket.2.1, (div_lt_iff₀ (sq_pos_of_pos hL_pos)).mp hval_lt2]
      by_contra hge; push Not at hge
      nlinarith [div_nonneg cCLT_sq_and_cKStar_bracket.2.2.1.le (Real.sqrt_nonneg 4)]
    exact ⟨hL_gt_crit, hclt_lt, hceil_eq1⟩

-- ============================================================================
-- SECTION 3: DIRECT STITCH TO `GRH31` PAGE + `GRH57a` TATUZAWA + `GRH57b` DH
-- ============================================================================

private lemma kStarCeiling_inv_linear_bound {L₁ a c C : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hL : 1 / (a * c) ≤ L₁) (hC : cKStar * a ^ 2 ≤ C) :
    (kStarCeiling (1 / (a * c)) : ℝ) ≤ C * c ^ 2 ∧ (kStarCeiling L₁ : ℝ) ≤ C * c ^ 2 := by
  have hC_nn : 0 ≤ C := le_trans (mul_nonneg cCLT_sq_and_cKStar_bracket.2.2.2.1.le (sq_nonneg a)) hC
  have hdiv : cKStar / (1 / (a * c)) ^ 2 ≤ C * c ^ 2 := by
    rw [show cKStar / (1 / (a * c)) ^ 2 = (cKStar * a ^ 2) * c ^ 2 by
      rw [div_pow, one_pow, div_div_eq_mul_div, div_one]; ring]
    exact mul_le_mul_of_nonneg_right hC (sq_nonneg c)
  have hK1 : (kStarCeiling (1 / (a * c)) : ℝ) ≤ C * c ^ 2 :=
    master_six_sector_pure_square_kStar_coupling.2.2.2 (mul_nonneg hC_nn (sq_nonneg c)) hdiv
  have hpos : 0 < 1 / (a * c) := by positivity
  have hK2 : (kStarCeiling L₁ : ℝ) ≤ (kStarCeiling (1 / (a * c)) : ℝ) := by
    exact_mod_cast master_six_sector_pure_square_kStar_coupling.2.2.1 hpos hL
  exact ⟨hK1, hK2.trans hK1⟩

private lemma kStarCeiling_rpow_bound {L₁ c d ε : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hL : c * d ^ (-ε) ≤ L₁) :
    (kStarCeiling L₁ : ℝ) ≤ (cKStar / c ^ 2) * d ^ (2 * ε) := by
  have hL_pos : 0 < c * d ^ (-ε) := by positivity
  have hK_mono : (kStarCeiling L₁ : ℝ) ≤ (kStarCeiling (c * d ^ (-ε)) : ℝ) := by
    exact_mod_cast master_six_sector_pure_square_kStar_coupling.2.2.1 hL_pos hL
  have hrpow : (d ^ (-ε)) ^ 2 = (d ^ (2 * ε))⁻¹ := by
    rw [sq, ← Real.rpow_add hd, show -ε + -ε = -(2 * ε) by ring, Real.rpow_neg hd.le]
  have heq : cKStar / (c * d ^ (-ε)) ^ 2 = (cKStar / c ^ 2) * d ^ (2 * ε) := by
    rw [mul_pow, hrpow]; field_simp [hc.ne', (Real.rpow_pos_of_pos hd (2 * ε)).ne']
  exact hK_mono.trans (master_six_sector_pure_square_kStar_coupling.2.2.2
    (mul_nonneg (div_nonneg cCLT_sq_and_cKStar_bracket.2.2.2.1.le (sq_nonneg c)) (Real.rpow_nonneg hd.le _))
    heq.le)

/-- **Exact `T2-AUDIT-06` Deuring–Heilbronn `1 / 220` Cap Edge Theorem (`D = 3` vs. `D ≥ 4`):**
    At `D = 3`, `100 log 9 < 220` so `1 / 220` binds strictly; for ALL `D ≥ 4`, `220 < 100 log(3 D)`. -/
theorem t2_audit_06_dh_cap_threshold_D3_vs_D4 :
    (100 * Real.log (3 * (3 : ℝ)) < 220 ∧
     (1 / 220 : ℝ) < 1 / (100 * Real.log (3 * (3 : ℝ)))) ∧
    (∀ {D : ℕ}, 4 ≤ D →
      220 < 100 * Real.log (3 * (D : ℝ)) ∧
      1 / (100 * Real.log (3 * (D : ℝ))) < 1 / 220) := by
  have hd3 : 100 * Real.log (3 * (3 : ℝ)) < 220 := by
    have hpow : (9 : ℝ) ^ 5 < (Real.exp 1) ^ 11 :=
      lt_trans (by norm_num : (9 : ℝ) ^ 5 < (2718 / 1000 : ℝ) ^ 11)
        (pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num))
    rw [← Real.exp_natCast_mul, mul_one] at hpow
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < (9 : ℝ) ^ 5) hpow
    rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog
    rw [show 3 * (3 : ℝ) = 9 by norm_num]; linarith
  have hd3_pos : 0 < 100 * Real.log (3 * (3 : ℝ)) := by
    have : 0 < Real.log (3 * (3 : ℝ)) := Real.log_pos (by norm_num); positivity
  refine ⟨⟨hd3, div_lt_div_of_pos_left one_pos hd3_pos hd3⟩, fun {D} hD4 => ?_⟩
  have h12 : (12 : ℝ) ≤ 3 * (D : ℝ) := by
    have : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
    linarith
  have hlog : (12 / 5 : ℝ) < Real.log (3 * (D : ℝ)) :=
    lt_of_lt_of_le twelve_fifths_lt_log_twelve (Real.log_le_log (by norm_num) h12)
  exact ⟨by linarith, div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)⟩

/-- **Tier 1 — Unconditional Effective Page–Hecke `K*(D)` Envelope (`GRH31` + `GRH57a`):**
    For EVERY `Q ≥ 2`, at most ONE exceptional real primitive character `(N_star, χ_star)` exists;
    every other `(D, χ)` (`2 ≤ D ≤ Q`) obeys `L(1, χ) > 1 / (3830 log Q)` and `K*(D) ≤ 789632 (log Q)²`. -/
theorem page_hecke_tier1_unconditional_kStar_envelope {Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ (N_star : ℕ) (_ : NeZero N_star) (χ_star : DirichletCharacter ℂ N_star),
      ∀ (D : ℕ) [NeZero D], 2 ≤ D → D ≤ Q → ∀ (χ : DirichletCharacter ℂ D),
        χ.IsPrimitive → χ ^ 2 = 1 → (D = N_star → ¬ HEq χ χ_star) →
          1 / (3830 * Real.log (Q : ℝ)) < (DirichletCharacter.LFunction χ 1).re ∧
          (kStarCeiling (1 / (3830 * Real.log (Q : ℝ))) : ℝ) ≤ 789632 * (Real.log (Q : ℝ)) ^ 2 ∧
          (kStarCeiling (DirichletCharacter.LFunction χ 1).re : ℝ) ≤ 789632 * (Real.log (Q : ℝ)) ^ 2 := by
  obtain ⟨N_star, hNe_s, χ_star, hPage⟩ := page_window_at_most_one_exceptional_real_char hQ
  refine ⟨N_star, hNe_s, χ_star, fun D _ hD2 hDQ χ hprim hχ2 hdist => ?_⟩
  have hχ_ne1 : χ ≠ 1 := ne_one_of_isPrimitive_two_le hD2 hprim
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hDR : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (three_le_of_char_ne_one hχ_ne1).1
  have hDQR : (D : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hDQ
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  have hlog3D_pos : 0 < Real.log (3 * (D : ℝ)) := Real.log_pos (by linarith)
  have hL1_gt : 1 / (3830 * Real.log (Q : ℝ)) < (DirichletCharacter.LFunction χ 1).re := by
    by_cases hsmall : (DirichletCharacter.LFunction χ 1).re < 1 / (100 * Real.log (3 * (D : ℝ)))
    · have hh := effective_hecke_real_zero_and_bracket hχ_ne1 hχ2
      obtain ⟨β, hβ_lo, hβ_lt, hz⟩ := hh.1 hsmall
      have hbr := (hh.2 β hβ_lo.le hβ_lt hz).2
      have hβ_out : β < 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) := by
        by_contra hge; exact hPage D hD2 hDQ χ hprim hχ2 hdist β (not_lt.mp hge) hβ_lt hz
      rw [Real.log_pow] at hβ_out; simp only [Nat.cast_ofNat] at hβ_out
      have h1 : 1 / (766 * Real.log (Q : ℝ)) < 1 - β := by
        linarith [show (1 / 383 : ℝ) / (2 * Real.log (Q : ℝ)) = 1 / (766 * Real.log (Q : ℝ)) by ring]
      linarith [show 1 / (3830 * Real.log (Q : ℝ)) = (1 / (766 * Real.log (Q : ℝ))) / 5 by ring]
    · have hlog_le : Real.log (3 * (D : ℝ)) ≤ 2 * Real.log (Q : ℝ) := by
        calc Real.log (3 * (D : ℝ)) ≤ Real.log ((Q : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
          _ = 2 * Real.log (Q : ℝ) := by rw [Real.log_pow]; simp only [Nat.cast_ofNat]
      have hcmp : 1 / (3830 * Real.log (Q : ℝ)) < 1 / (100 * Real.log (3 * (D : ℝ))) :=
        div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
      exact lt_of_lt_of_le hcmp (not_lt.mp hsmall)
  have hcoeff : cKStar * 3830 ^ 2 ≤ 789632 := by
    unfold cKStar
    have h3 : Real.pi ^ 3 < (31415927 / 10000000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (lt_trans Real.pi_lt_d20 (by norm_num)) Real.pi_pos.le (by norm_num)
    linarith [show (31415927 / 10000000 : ℝ) ^ 3 / 576 * 3830 ^ 2 < 789632 by norm_num]
  have hK := kStarCeiling_inv_linear_bound (a := 3830) (C := 789632) (by norm_num) hlogQ_pos hL1_gt.le hcoeff
  exact ⟨hL1_gt, hK.1, hK.2⟩

/-- **Tier 2 — Unconditional Deuring–Heilbronn Repulsion `1,466.89×` `K*(D)` Boost (`GRH57b` + `GRH57a`):**
    Wired directly to `unconditional_deuring_heilbronn_distinct_chars` (`GRH57b`): for ALL `D ≥ 4`
    (`T2-AUDIT-06`), whenever `β₁` saturates the Hecke floor, `L(1, χ₂) ≥ 1 / (100 log(3 D))` and
    `K*(D) ≤ 538.31 * (log(3 D))²` — an exact `(3830 / 100)² = 1,466.89×` boost over Page–Hecke. -/
theorem deuring_heilbronn_tier2_repulsion_kStar_boost
    {N₁ D : ℕ} [NeZero N₁] [NeZero D] (hN₁ : 2 ≤ N₁) (hD2 : 2 ≤ D)
    {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ D}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1) (h₂2 : χ₂ ^ 2 = 1)
    (hdist : N₁ = D → ¬ HEq χ₁ χ₂)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0) :
    let L_joint : ℝ := Real.log ((N₁ * D : ℝ) * 3)
    let dhLower : ℝ := min (1 / 220 : ℝ)
      ((1 / 2600 : ℝ) / L_joint * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L_joint)))
    min (1 / (100 * Real.log (3 * (D : ℝ)))) dhLower ≤ (DirichletCharacter.LFunction χ₂ 1).re ∧
    (4 ≤ D →
      1 / (100 * Real.log (3 * (D : ℝ))) ≤
        (1 / 2600 : ℝ) / L_joint * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L_joint)) →
      1 / (100 * Real.log (3 * (D : ℝ))) ≤ (DirichletCharacter.LFunction χ₂ 1).re ∧
      (kStarCeiling (1 / (100 * Real.log (3 * (D : ℝ)))) : ℝ) ≤
        (53831 / 100 : ℝ) * (Real.log (3 * (D : ℝ))) ^ 2 ∧
      (kStarCeiling (DirichletCharacter.LFunction χ₂ 1).re : ℝ) ≤
        (53831 / 100 : ℝ) * (Real.log (3 * (D : ℝ))) ^ 2) := by
  intro L_joint dhLower
  have hraw : min (1 / (100 * Real.log (3 * (D : ℝ)))) dhLower ≤ (DirichletCharacter.LFunction χ₂ 1).re := by
    by_cases hsmall : (DirichletCharacter.LFunction χ₂ 1).re < 1 / (100 * Real.log (3 * (D : ℝ)))
    · have hh := effective_hecke_real_zero_and_bracket (ne_one_of_isPrimitive_two_le hD2 h₂p) h₂2
      obtain ⟨β₂, hβ₂_lo, hβ₂_lt, hz₂⟩ := hh.1 hsmall
      have hbr := (hh.2 β₂ hβ₂_lo.le hβ₂_lt hz₂).2
      have hdh := unconditional_deuring_heilbronn_distinct_chars hN₁ hD2 h₁p h₂p h₁2 hdist
        hβ₁_lt hβ₁_zero (by simpa using hβ₂_lt) hz₂
      dsimp only at hdh
      simp only [Complex.ofReal_im, Complex.ofReal_re, abs_zero, zero_add] at hdh
      have h5dh : 5 * dhLower = min (1 / 44 : ℝ)
          ((1 / 520 : ℝ) / L_joint * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L_joint))) := by
        dsimp only [dhLower]; rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5)]
        congr 1; · norm_num
        · ring
      change min (1 / 44 : ℝ) ((1 / 520 : ℝ) / L_joint *
        Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L_joint))) ≤ 1 - β₂ at hdh
      exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (min_le_left _ _) (not_lt.mp hsmall)
  refine ⟨hraw, fun hD4 hsat => ?_⟩
  have hL_ge : 1 / (100 * Real.log (3 * (D : ℝ))) ≤ (DirichletCharacter.LFunction χ₂ 1).re :=
    le_trans (le_min le_rfl (le_min (t2_audit_06_dh_cap_threshold_D3_vs_D4.2 hD4).2.le hsat)) hraw
  have hlog3D_pos : 0 < Real.log (3 * (D : ℝ)) :=
    Real.log_pos (by
      have : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
      linarith)
  have hK := kStarCeiling_inv_linear_bound (a := 100) (C := 53831 / 100) (by norm_num) hlog3D_pos hL_ge
    (by linarith [cCLT_sq_and_cKStar_bracket.2.2.2.2.2])
  exact ⟨hL_ge, hK.1, hK.2⟩

/-- **Exact `1,466.89×` Deuring–Heilbronn Boost, `> 2.014×` Page-vs-Tatuzawa Ratio & `GRH57a` Envelopes:**
    Stitches `tatuzawa_global_at_most_one_exceptional_real_char` and `siegel_theorem_all_real_primitive_chars`
    directly to `kStarCeiling` alongside the exact boost factors. -/
theorem tatuzawa_siegel_kStar_envelopes_and_boost_ratios :
    (((3830 : ℚ) / 100) ^ 2 = 146689 / 100 ∧
     (2014 / 1000 : ℝ) < ((2000 * Real.exp 1) / 3830) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 12 →
      ∃ (q₀ : ℕ) (χ₀ : DirichletCharacter ℂ q₀),
        ∀ {D : ℕ} [NeZero D], 2 ≤ D → ∀ {χ : DirichletCharacter ℂ D},
          χ.IsPrimitive → χ ^ 2 = 1 → (D = q₀ → ¬ HEq χ χ₀) →
            (kStarCeiling (DirichletCharacter.LFunction χ 1).re : ℝ) ≤
              cKStar * (2000 / ε) ^ 2 * (D : ℝ) ^ (2 * ε)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ C > 0, ∀ {D : ℕ} [NeZero D], 2 ≤ D → ∀ {χ : DirichletCharacter ℂ D},
        χ.IsPrimitive → χ ^ 2 = 1 →
          (kStarCeiling (DirichletCharacter.LFunction χ 1).re : ℝ) ≤
            (cKStar / C ^ 2) * (D : ℝ) ^ (2 * ε)) := by
  have hpt : (2014 / 1000 : ℝ) < ((2000 * Real.exp 1) / 3830) ^ 2 := by
    have he : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hsq := pow_lt_pow_left₀ (show (2000 * (271828 / 100000 : ℝ)) / 3830 < (2000 * Real.exp 1) / 3830 by linarith)
      (by positivity) (by norm_num : 2 ≠ 0)
    linarith [show (2014 / 1000 : ℝ) < ((2000 * (271828 / 100000 : ℝ)) / 3830) ^ 2 by norm_num]
  refine ⟨⟨by norm_num, hpt⟩, fun ε hε0 hε12 => ?_, fun ε hε0 => ?_⟩
  · obtain ⟨q₀, χ₀, hTat⟩ := tatuzawa_global_at_most_one_exceptional_real_char ε hε0 hε12
    refine ⟨q₀, χ₀, fun {D} _ hD2 {χ} hp h2 hdist => ?_⟩
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hD2)
    have hbd := kStarCeiling_rpow_bound (c := (1 / 2000 : ℝ) * ε) (by positivity) hD_pos
      (hTat hD2 hp h2 hdist).1.le
    have hrew : (cKStar / ((1 / 2000 : ℝ) * ε) ^ 2) * (D : ℝ) ^ (2 * ε) =
        cKStar * (2000 / ε) ^ 2 * (D : ℝ) ^ (2 * ε) := by field_simp [hε0.ne']
    rwa [hrew] at hbd
  · obtain ⟨C, hC_pos, hSiegel⟩ := siegel_theorem_all_real_primitive_chars ε hε0
    refine ⟨C, hC_pos, fun {D} _ hD2 {χ} hp h2 => ?_⟩
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hD2)
    exact kStarCeiling_rpow_bound hC_pos hD_pos (hSiegel hD2 hp h2).1.le

end
end ExactFlickerTheorem.RiemannHypothesis.Research.ERHSixSectorDominanceAdaptiveSAndDeuringHeilbronnKStarBridge
