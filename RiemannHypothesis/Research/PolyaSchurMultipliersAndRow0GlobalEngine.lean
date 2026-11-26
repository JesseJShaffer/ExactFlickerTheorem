module

public import RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers
public import RiemannHypothesis.Research.HeatFlowDeg2TuranBridge
public import RiemannHypothesis.Research.HemisphereHermiteBiehlerAndDeBruijnNewmanBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PolyaSchurMultipliersAndRow0GlobalEngine

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PickNevanlinnaAndCaratheodoryBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharPolyaGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.DeBruijnNewmanHeatFlowOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.HeatFlowDeg2TuranBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereHermiteBiehlerAndDeBruijnNewmanBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers

@[expose] public section

/-!
# `GRH30` (Lane R3): Pólya–Schur Multipliers, Hutchinson Turán-4, Simple-Root Separation & Global Row-0 Engine

Implements Stage 10 `GRH30` (Lane R3) on top of `EulerLaguerreDifferentialMultipliers`,
`HeatFlowDeg2TuranBridge`, and `HemisphereHermiteBiehlerAndDeBruijnNewmanBridge`:
1. **Theorem 1:** Universal all-degree Hutchinson Turán ≥ 4 hyperbolicity (`∀ d ≥ 1`),
   Jensen / partial-Taylor corollaries, and `c ≥ log 2` Gaussian Turán-4 lift of any log-concave sequence.
2. **Theorem 2:** Simple-root immunity (`hermitePoulainStep` / `heatFlowStep`), root-variance
   separation `+ 4 a d^2 (d - 1)` under `P - a P''`, and unified differential operator stability.
3. **Theorem 3:** All-degree `a^k exp(-c k^2)` `AllJensenHyperbolicContract`, all-`t` Xi heat-flow
   `c ≥ log 2` lift, and global Row-0 Jensen → Hermite–Biehler / Schur-Pick / DBN `Λ ≤ 0` / RH & GRH bridge.
4. **Formal `RH-GUARD-21` Counterexamples:** Turán `> 1` below 4 failing `d = 3`, `M = 2` Taylor truncation,
   sub-threshold Euler-Laguerre (`N = 2 ≤ c d^2`), and cosine `1/(2k)!` degree-3 Taylor truncation `T_3`.
-/

-- ============================================================================
-- SECTION 1: UNIVERSAL ALL-DEGREE HUTCHINSON TURÁN-4 & JENSEN COROLLARIES
-- ============================================================================

private theorem alt_sum_bounds_of_strict_dec {f : ℕ → ℝ} :
    ∀ N : ℕ, 1 ≤ N → (∀ j < N, 0 < f j) → (∀ j, j + 1 < N → f (j + 1) < f j) →
      0 < ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * f j ∧
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * f j ≤ f 0 ∧
      (2 ≤ N → ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * f j < f 0)
  | 0, h1, _, _ => absurd h1 (Nat.not_succ_le_zero 0)
  | 1, _, hpos, _ => by
    simp only [Finset.sum_range_one, pow_zero, one_mul]
    exact ⟨hpos 0 zero_lt_one, le_rfl, fun h2 => by linarith⟩
  | n + 2, _, hpos, hdec => by
    let g : ℕ → ℝ := fun j => f (j + 1)
    have ih := alt_sum_bounds_of_strict_dec (n + 1) (Nat.succ_pos n)
      (fun j hj => hpos (j + 1) (Nat.succ_lt_succ hj)) (fun j hj => hdec (j + 1) (Nat.succ_lt_succ hj))
    have hsum_eq : ∑ j ∈ Finset.range (n + 2), (-1 : ℝ) ^ j * f j =
        f 0 - ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * g j := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, pow_succ', neg_mul, Finset.sum_neg_distrib]
      dsimp only [g]; ring
    have hf1_lt : f 1 < f 0 := hdec 0 (Nat.succ_lt_succ (Nat.succ_pos n))
    rw [hsum_eq]
    exact ⟨by linarith [ih.2.1], by linarith [ih.1], fun _ => by linarith [ih.1]⟩

private theorem turan4_ratio_mono {p : ℕ → ℝ} {d : ℕ} (hp_pos : ∀ k ≤ d, 0 < p k)
    (hturan : ∀ k, 1 ≤ k → k < d → 4 * p (k - 1) * p (k + 1) ≤ p k ^ 2) :
    ∀ a b : ℕ, a ≤ b → b < d → p a / p (a + 1) ≤ p b / p (b + 1) := by
  intro a b hab hbd
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    have htur := hturan (c + 1) (Nat.succ_pos c) hbd
    simp only [Nat.add_sub_cancel] at htur
    have h1 : 0 < p (c + 1) := hp_pos (c + 1) hbd.le
    have h2 : 0 < p (c + 2) := hp_pos (c + 2) hbd
    have hle : p c / p (c + 1) ≤ p (c + 1) / p (c + 2) := by
      rw [div_le_div_iff₀ h1 h2]; nlinarith [mul_pos (hp_pos c (by linarith)) h2]
    exact (ih (Nat.lt_of_succ_lt hbd)).trans hle

/-- **Theorem 1a (Universal All-Degree Hutchinson Sign-Alternation Hyperbolicity Theorem):**
    For EVERY degree `d ≥ 1` and ANY positive sequence `p : ℕ → ℝ` (`∀ k ≤ d, 0 < p k`)
    satisfying Hutchinson's Turán-4 condition `4 * p(k - 1) * p(k + 1) ≤ p(k)^2` (`1 ≤ k < d`),
    the polynomial `∑ k ∈ Finset.range (d + 1), C (p k) * X^k` is hyperbolic (`IsHyperbolicRealPoly`)! -/
theorem hutchinson_all_deg_hyperbolic {p : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hp_pos : ∀ k : ℕ, k ≤ d → 0 < p k)
    (hturan : ∀ k : ℕ, 1 ≤ k → k < d → 4 * p (k - 1) * p (k + 1) ≤ p k ^ 2) :
    IsHyperbolicRealPoly (∑ k ∈ Finset.range (d + 1), Polynomial.C (p k) * Polynomial.X ^ k) := by
  set P : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (p k) * Polynomial.X ^ k
  have hP_coeff : ∀ k : ℕ, P.coeff k = if k ≤ d then p k else 0 := fun k => by
    dsimp only [P]
    change Polynomial.lcoeff ℝ k (∑ j ∈ Finset.range (d + 1),
      Polynomial.C (p j) * (Polynomial.X : Polynomial ℝ) ^ j) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hkd : k ≤ d
    · simp only [hkd, ↓reduceIte]
      rw [Finset.sum_eq_single k (fun _ _ hbk => by simp [Ne.symm hbk])
        (fun hk => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) hk)]; simp
    · simp only [hkd, ↓reduceIte]
      exact Finset.sum_eq_zero fun b hb => by
        simp [show k ≠ b from fun heq => hkd (heq ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
  rcases Nat.eq_or_lt_of_le hd with rfl | hd_ge2
  · intro z hz
    have hev : Polynomial.aeval z P = (p 0 : ℂ) + (p 1 : ℂ) * z := by
      dsimp only [P]; rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hev] at hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, Complex.zero_im] at him
    exact (mul_eq_zero.mp him).resolve_left (hp_pos 1 le_rfl).ne'
  · rcases Nat.eq_or_lt_of_le hd_ge2 with rfl | hd_ge3
    · have hp0 := hp_pos 0 (by norm_num)
      have hp2 := hp_pos 2 le_rfl
      have htur := hturan 1 le_rfl (by norm_num)
      intro z hz
      have hev : Polynomial.aeval z P = (p 0 : ℂ) + (p 1 : ℂ) * z + (p 2 : ℂ) * z ^ 2 := by
        dsimp only [P]; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp [Polynomial.aeval_C, Polynomial.aeval_X]
      rw [hev] at hz
      let w : ℂ := 2 * (p 2 : ℂ) * z + (p 1 : ℂ)
      have hw_sq : w ^ 2 = ((p 1 ^ 2 - 4 * p 0 * p 2 : ℝ) : ℂ) := by
        dsimp only [w]; push_cast; linear_combination 4 * (p 2 : ℂ) * hz
      have h_im : (w ^ 2).im = 0 := by rw [hw_sq, Complex.ofReal_im]
      have h_re : 0 ≤ (w ^ 2).re := by rw [hw_sq, Complex.ofReal_re]; linarith
      rw [sq, Complex.mul_im] at h_im; rw [sq, Complex.mul_re] at h_re
      have hw_im0 : w.im = 0 := by
        by_contra hne
        have hw_re0 : w.re = 0 := by
          have := (mul_eq_zero.mp (show (2 * w.re) * w.im = 0 by linarith)).resolve_right hne; linarith
        rw [hw_re0] at h_re; linarith [mul_self_pos.mpr hne]
      have hwim : w.im = 2 * p 2 * z.im := by dsimp only [w]; simp
      rw [hwim] at hw_im0
      exact (mul_eq_zero.mp hw_im0).resolve_left (by linarith)
    · have hd3 : 3 ≤ d := hd_ge3
      have hcd : P.coeff d ≠ 0 := by rw [hP_coeff d]; simp [hp_pos d le_rfl |>.ne']
      have hP_ne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hcd; exact hcd rfl
      have hP_deg : P.natDegree = d := le_antisymm
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
          rw [hP_coeff m]; simp [not_le.mpr hm])
        (Polynomial.le_natDegree_of_ne_zero hcd)
      let s : ℕ → ℝ := fun m => if m = 0 then 0 else 2 * p (m - 1) / p m
      have hs_pos : ∀ m : ℕ, 1 ≤ m → m ≤ d → 0 < s m := fun m hm1 hmd => by
        have hm0 : m ≠ 0 := by linarith
        dsimp only [s]; simp only [hm0, ↓reduceIte]
        exact div_pos (mul_pos zero_lt_two (hp_pos (m - 1) (le_trans (Nat.sub_le m 1) hmd))) (hp_pos m hmd)
      have hs_mono : ∀ m : ℕ, m < d → s m < s (m + 1) := fun m hm => by
        by_cases hm0 : m = 0
        · subst hm0; dsimp only [s]; simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          exact div_pos (mul_pos zero_lt_two (hp_pos 0 (Nat.zero_le d))) (hp_pos 1 hm)
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          dsimp only [s]; simp only [hm0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          have hpm0 : 0 < p (m - 1) := hp_pos (m - 1) (le_trans (Nat.sub_le m 1) hm.le)
          have hpm : 0 < p m := hp_pos m hm.le
          have hpm1 : 0 < p (m + 1) := hp_pos (m + 1) hm
          rw [div_lt_div_iff₀ hpm hpm1]; nlinarith [hturan m hm1 hm, mul_pos hpm0 hpm1]
      have hs_le_div : ∀ k m : ℕ, 1 ≤ m → k < m → m ≤ d → p k / p (k + 1) < s m := fun k m hm1 hkm hmd => by
        have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
        have hle := turan4_ratio_mono hp_pos hturan k (m - 1) (Nat.le_sub_one_of_lt hkm) (by linarith)
        rw [hm_sub] at hle
        have hsm : s m = 2 * (p (m - 1) / p m) := by dsimp only [s]; simp [show m ≠ 0 by linarith]; ring
        have hpos_r : 0 < p (m - 1) / p m := div_pos (hp_pos (m - 1) (by linarith)) (hp_pos m hmd)
        linarith
      have hsign_s : ∀ m : ℕ, m ≤ d → 0 < (-1 : ℝ) ^ m * P.eval (-s m) := fun m hm => by
        by_cases hm0 : m = 0
        · subst hm0; dsimp only [s, P]
          simp only [↓reduceIte, neg_zero, pow_zero, one_mul]
          rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 0
            (fun b _ hb0 => by change (Polynomial.C (p b) * Polynomial.X ^ b).eval 0 = 0; simp [hb0])
            (fun h0 => absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0)]
          change 0 < (Polynomial.C (p 0) * Polynomial.X ^ 0).eval 0; simp [hp_pos 0 (Nat.zero_le d)]
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
          have hsm_pos : 0 < s m := hs_pos m hm1 hm
          let a : ℕ → ℝ := fun k => p k * s m ^ k
          have ha_pos : ∀ k ≤ d, 0 < a k := fun k hkd => mul_pos (hp_pos k hkd) (pow_pos hsm_pos k)
          have ha_eval : (-1 : ℝ) ^ m * P.eval (-s m) =
              a m - (∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * a (m - 1 - j)) -
                (∑ j ∈ Finset.range (d - m), (-1 : ℝ) ^ j * a (m + 1 + j)) := by
            have hev : (-1 : ℝ) ^ m * P.eval (-s m) = ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ (m + k) * a k := by
              dsimp only [P, a]; rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              change (-1 : ℝ) ^ m * (Polynomial.C (p k) * Polynomial.X ^ k).eval (-s m) = _
              rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                neg_eq_neg_one_mul, mul_pow, pow_add]; ring
            rw [hev, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt (Nat.lt_succ_of_le hm)), Finset.sum_range_succ]
            have hm_term : (-1 : ℝ) ^ (m + m) * a m = a m := by rw [← two_mul, pow_mul]; norm_num
            have hL : ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (m + k) * a k =
                -(∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * a (m - 1 - j)) := by
              rw [← Finset.sum_range_reflect (fun k => (-1 : ℝ) ^ (m + k) * a k) m, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_lt : j < m := Finset.mem_range.mp hj
              have h1 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj_lt)
              have hk_eq : m + (m - 1 - j) = 2 * (m - 1 - j) + 1 + j := by linarith
              rw [hk_eq, pow_add, pow_add, pow_mul]; norm_num
            have hR : ∑ k ∈ Finset.Ico (m + 1) (d + 1), (-1 : ℝ) ^ (m + k) * a k =
                -(∑ j ∈ Finset.range (d - m), (-1 : ℝ) ^ j * a (m + 1 + j)) := by
              have hdm : d - m + m = d := Nat.sub_add_cancel hm
              have hico : Finset.Ico (m + 1) (d + 1) = (Finset.range (d - m)).image (fun j => m + 1 + j) := by
                ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]; constructor
                · rintro ⟨hk1, hk2⟩; have := Nat.sub_add_cancel hk1; exact ⟨k - (m + 1), by linarith, by linarith⟩
                · rintro ⟨j, hj, rfl⟩; exact ⟨by linarith, by linarith⟩
              rw [hico, Finset.sum_image (fun j₁ _ j₂ _ h => by linarith), ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [show m + (m + 1 + j) = 2 * m + 1 + j by ring, pow_add, pow_add, pow_mul]; norm_num
            rw [hm_term, hL, hR]; ring
          have hb_dec : ∀ j, j + 1 < m → a (m - 1 - (j + 1)) < a (m - 1 - j) := fun j hj => by
            set k := m - 1 - (j + 1)
            have hjm : j + 1 ≤ m - 1 := Nat.le_sub_one_of_lt hj
            have h1 := Nat.sub_add_cancel hjm; have h2 := Nat.sub_add_cancel (Nat.le_of_succ_le hjm)
            have hk_eq : m - 1 - j = k + 1 := by dsimp only [k]; linarith
            have hkd : k < m := by dsimp only [k]; linarith
            have hdiv : p k < s m * p (k + 1) := (div_lt_iff₀ (hp_pos (k + 1) (by linarith))).mp (hs_le_div k m hm1 hkd hm)
            rw [hk_eq]; dsimp only [a]; rw [pow_succ']; nlinarith [pow_pos hsm_pos k]
          have hL_bd := alt_sum_bounds_of_strict_dec m hm1
            (fun j hj => ha_pos (m - 1 - j) (le_trans (Nat.sub_le (m - 1) j) (le_trans (Nat.sub_le m 1) hm))) hb_dec
          have ha_m1 : a (m - 1) = (1 / 2 : ℝ) * a m := by
            set t := m - 1; have hm_eq : m = t + 1 := hm_sub.symm
            have hsm_eq : s m = 2 * p t / p (t + 1) := by dsimp only [s]; simp only [hm0, ↓reduceIte, ← hm_eq]; rfl
            dsimp only [a]
            calc p t * s m ^ t = (1 / 2 : ℝ) * (p (t + 1) * (s m ^ t * s m)) := by
                  rw [hsm_eq]; field_simp [(hp_pos (t + 1) (hm_eq ▸ hm)).ne']
              _ = (1 / 2 : ℝ) * (p m * s m ^ m) := by rw [hm_eq, pow_succ]
          have hL_le : ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * a (m - 1 - j) ≤ (1 / 2 : ℝ) * a m := by
            simpa only [Nat.sub_zero, ha_m1] using hL_bd.2.1
          rw [ha_eval]
          rcases eq_or_lt_of_le hm with rfl | hm_lt
          · simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero]
            have hL_lt := hL_bd.2.2 (by linarith); simp only [Nat.sub_zero, ha_m1] at hL_lt; linarith [ha_pos m le_rfl]
          · have hdm_eq : d - m + m = d := Nat.sub_add_cancel hm
            have hdm1 : 1 ≤ d - m := by linarith
            have hc_dec : ∀ j, j + 1 < d - m → a (m + 1 + (j + 1)) < a (m + 1 + j) := fun j hj => by
              set k := m + 1 + j
              rw [show m + 1 + (j + 1) = k + 1 by dsimp only [k]; ring]; dsimp only [a]; rw [pow_succ']
              have h2sm : 2 * s m ≤ p m / p (m + 1) := by
                have hsm_eq : s m = 2 * p (m - 1) / p m := by dsimp only [s]; simp [hm0]
                have htur := hturan m hm1 hm_lt
                rw [hsm_eq, mul_div_assoc', div_le_div_iff₀ (hp_pos m hm_lt.le) (hp_pos (m + 1) hm_lt)]; nlinarith
              have hle_k : p m / p (m + 1) ≤ p k / p (k + 1) :=
                turan4_ratio_mono hp_pos hturan m k (by dsimp only [k]; linarith) (by dsimp only [k]; linarith)
              have hpk1 : 0 < p (k + 1) := hp_pos (k + 1) (by dsimp only [k]; linarith)
              have h1 : s m * p (k + 1) < p k := (lt_div_iff₀ hpk1).mp (by linarith : s m < p k / p (k + 1))
              nlinarith [pow_pos hsm_pos k]
            have hR_bd := alt_sum_bounds_of_strict_dec (d - m) hdm1
              (fun j hj => ha_pos (m + 1 + j) (by linarith)) hc_dec
            have ha_mp1 : a (m + 1) ≤ (1 / 2 : ℝ) * a m := by
              have hsm_eq : s m = 2 * p (m - 1) / p m := by dsimp only [s]; simp [hm0]
              have htur := hturan m hm1 hm_lt
              have hle_p : p (m + 1) * s m ≤ (1 / 2 : ℝ) * p m := by
                rw [hsm_eq, mul_div_assoc', div_le_iff₀ (hp_pos m hm_lt.le)]; nlinarith
              calc a (m + 1) = (p (m + 1) * s m) * s m ^ m := by dsimp only [a]; rw [pow_succ']; ring
                _ ≤ ((1 / 2 : ℝ) * p m) * s m ^ m := mul_le_mul_of_nonneg_right hle_p (pow_nonneg hsm_pos.le m)
                _ = (1 / 2 : ℝ) * a m := by dsimp only [a]; ring
            have hR_le : ∑ j ∈ Finset.range (d - m), (-1 : ℝ) ^ j * a (m + 1 + j) ≤ (1 / 2 : ℝ) * a m := by
              have h1 := hR_bd.2.1; simp only [add_zero] at h1; exact h1.trans ha_mp1
            rcases eq_or_lt_of_le hm1 with rfl | hm2
            · have hR_lt := hR_bd.2.2 (by linarith); simp only [add_zero] at hR_lt
              have hR_lt' : ∑ j ∈ Finset.range (d - 1), (-1 : ℝ) ^ j * a (1 + 1 + j) < (1 / 2 : ℝ) * a 1 :=
                lt_of_lt_of_le hR_lt ha_mp1
              linarith
            · have hL_lt := hL_bd.2.2 hm2; simp only [Nat.sub_zero, ha_m1] at hL_lt; linarith
      let x : ℕ → ℝ := fun j => -s (d - j)
      refine isHyperbolicRealPoly_of_strict_sign_alternation hP_ne hP_deg x (fun i hi => ?_) (fun j hj => ?_)
      · have h1 := Nat.sub_add_cancel hi; have h2 := Nat.sub_add_cancel hi.le
        have hlt := hs_mono (d - (i + 1)) (by linarith)
        rw [show d - (i + 1) + 1 = d - i by linarith] at hlt; exact neg_lt_neg hlt
      · have hss := hsign_s (d - j) (Nat.sub_le d j)
        rcases Nat.mod_two_eq_zero_or_one (d - j) with hev | hodd
        · obtain ⟨t, ht⟩ : ∃ t, d - j = 2 * t := ⟨(d - j) / 2, by linarith [Nat.div_add_mod (d - j) 2]⟩
          have hp1 : (-1 : ℝ) ^ (d - j) = 1 := by rw [ht, pow_mul]; norm_num
          rw [hp1, one_mul] at hss; exact ⟨fun _ => hss, fun hne => absurd hev hne⟩
        · obtain ⟨t, ht⟩ : ∃ t, d - j = 2 * t + 1 := ⟨(d - j) / 2, by linarith [Nat.div_add_mod (d - j) 2]⟩
          have hp1 : (-1 : ℝ) ^ (d - j) = -1 := by rw [ht, pow_succ, pow_mul]; norm_num
          rw [hp1, neg_one_mul] at hss; exact ⟨fun hev => absurd hev (by linarith), fun _ => by dsimp only [x]; linarith⟩

/-- **Theorem 1b (Jensen Turán ≥ 4 Hyperbolicity Corollary):** -/
theorem jensenPoly_hyperbolic_of_turan_ge_four {γ : ℕ → ℝ} {d n : ℕ} (hd : 1 ≤ d)
    (hpos : ∀ k : ℕ, k ≤ d → 0 < γ (n + k))
    (hturan : ∀ k : ℕ, 1 ≤ k → k < d → 4 * γ (n + k - 1) * γ (n + k + 1) ≤ γ (n + k) ^ 2) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  unfold jensenPoly
  refine hutchinson_all_deg_hyperbolic hd (fun k hkd => mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkd)) (hpos k hkd))
    (fun k hk1 hkd => ?_)
  have hch_step : ∀ j : ℕ, (Nat.choose d (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (Nat.choose d j : ℝ) * ((d - j : ℕ) : ℝ) := fun j => by
    have h1 : Nat.descFactorial d (j + 1) = (j + 1) * Nat.factorial j * Nat.choose d (j + 1) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
    have h2 : Nat.descFactorial d (j + 1) = (d - j) * (Nat.factorial j * Nat.choose d j) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast Nat.mul_left_cancel (Nat.factorial_pos j) (by linarith [h1, h2])
  have hch_le : (Nat.choose d (k - 1) : ℝ) * (Nat.choose d (k + 1) : ℝ) ≤ (Nat.choose d k : ℝ) ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
    rw [Nat.add_sub_cancel]; have h1 := hch_step m; have h2 := hch_step (m + 1)
    have hdm_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_of_succ_lt hkd))
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hid : ((m + 2 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ) * ((Nat.choose d m : ℝ) * (Nat.choose d (m + 2) : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * ((d - (m + 1) : ℕ) : ℝ) * (Nat.choose d (m + 1) : ℝ) ^ 2 := by
      calc _ = ((Nat.choose d m : ℝ) * ((d - m : ℕ) : ℝ)) * ((Nat.choose d (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by ring
        _ = ((Nat.choose d (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
              ((Nat.choose d (m + 1) : ℝ) * ((d - (m + 1) : ℕ) : ℝ)) := by rw [← h1, h2]
        _ = _ := by ring
    have hmul_lt : ((m + 1 : ℕ) : ℝ) * ((d - (m + 1) : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ) :=
      mul_le_mul (by exact_mod_cast Nat.le_succ (m + 1)) (by exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ m) d)
        (Nat.cast_nonneg _) (by positivity)
    have hRHS_le : ((m + 1 : ℕ) : ℝ) * ((d - (m + 1) : ℕ) : ℝ) * (Nat.choose d (m + 1) : ℝ) ^ 2 ≤
        ((m + 2 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ) * (Nat.choose d (m + 1) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hmul_lt (sq_nonneg _)
    nlinarith [mul_pos hm2_pos hdm_pos]
  have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hnk_sub : n + k - 1 + 1 = n + k := Nat.sub_add_cancel (by linarith)
  have hadd : n + (k - 1) = n + k - 1 := by linarith
  have htur' : 4 * γ (n + k - 1) * γ (n + k + 1) ≤ γ (n + k) ^ 2 := by simpa [Nat.add_assoc] using hturan k hk1 hkd
  have hgm := mul_le_mul_of_nonneg_left htur' (sq_nonneg (Nat.choose d k : ℝ))
  have h4nn : 0 ≤ 4 * γ (n + k - 1) * γ (n + k + 1) := by
    rw [← hadd, Nat.add_assoc]
    exact (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (hpos (k - 1) (by linarith))) (hpos (k + 1) hkd)).le
  simp only [← Nat.add_assoc] at hgm h4nn ⊢; rw [hadd]
  linarith [show 4 * (↑(d.choose (k - 1)) * γ (n + k - 1)) * (↑(d.choose (k + 1)) * γ (n + k + 1)) =
      (↑(d.choose (k - 1)) * ↑(d.choose (k + 1))) * (4 * γ (n + k - 1) * γ (n + k + 1)) by ring,
    (by linarith [hgm] : 4 * (↑(d.choose k) ^ 2 * (γ (n + k - 1) * γ (n + k + 1))) ≤ ↑(d.choose k) ^ 2 * γ (n + k) ^ 2),
    show (↑(d.choose k) * γ (n + k)) ^ 2 = ↑(d.choose k) ^ 2 * γ (n + k) ^ 2 by ring,
    mul_le_mul_of_nonneg_right hch_le h4nn]

/-- **Theorem 1c (Taylor-Coefficient Turán ≥ 4 → Partial Taylor & Jensen Hyperbolicity):** -/
theorem jensenPoly_and_taylor_hyperbolic_of_coeff_turan_ge_four {γ : ℕ → ℝ} {d n : ℕ} (hd : 1 ≤ d)
    (hc_pos : ∀ k : ℕ, k ≤ d → 0 < γ (n + k) / (Nat.factorial k : ℝ))
    (hc_turan : ∀ k : ℕ, 1 ≤ k → k < d →
      4 * (γ (n + k - 1) / (Nat.factorial (k - 1) : ℝ)) * (γ (n + k + 1) / (Nat.factorial (k + 1) : ℝ)) ≤
        (γ (n + k) / (Nat.factorial k : ℝ)) ^ 2) :
    IsHyperbolicRealPoly (∑ k ∈ Finset.range (d + 1), Polynomial.C (γ (n + k) / (Nat.factorial k : ℝ)) * Polynomial.X ^ k) ∧
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  let c : ℕ → ℝ := fun k => γ (n + k) / (Nat.factorial k : ℝ)
  have hc_tur' : ∀ k : ℕ, 1 ≤ k → k < d → 4 * c (k - 1) * c (k + 1) ≤ c k ^ 2 := fun k hk1 hkd => by
    have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hnk_sub : n + k - 1 + 1 = n + k := Nat.sub_add_cancel (by linarith)
    have hadd : n + (k - 1) = n + k - 1 := by linarith
    simpa [c, hadd, Nat.add_assoc] using hc_turan k hk1 hkd
  refine ⟨hutchinson_all_deg_hyperbolic hd hc_pos hc_tur', ?_⟩
  have hj_eq : jensenPoly γ d n =
      ∑ k ∈ Finset.range (d + 1), Polynomial.C ((Nat.descFactorial d k : ℝ) * c k) * Polynomial.X ^ k := by
    unfold jensenPoly; refine Finset.sum_congr rfl fun k _ => ?_; congr 2; dsimp only [c]
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hdesc : (Nat.descFactorial d k : ℝ) = (Nat.choose d k : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose d k).trans (mul_comm _ _)
    rw [hdesc]; field_simp [hfac_ne]
  rw [hj_eq]
  refine hutchinson_all_deg_hyperbolic hd
    (fun k hkd => mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkd)) (hc_pos k hkd)) (fun k hk1 hkd => ?_)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  rw [Nat.add_sub_cancel]
  have hd1 : (Nat.descFactorial d (m + 1) : ℝ) = ((d - m : ℕ) : ℝ) * (Nat.descFactorial d m : ℝ) := by
    exact_mod_cast Nat.descFactorial_succ d m
  have hd2 : (Nat.descFactorial d (m + 2) : ℝ) = ((d - (m + 1) : ℕ) : ℝ) * (Nat.descFactorial d (m + 1) : ℝ) := by
    exact_mod_cast Nat.descFactorial_succ d (m + 1)
  have hdesc_le : (Nat.descFactorial d m : ℝ) * (Nat.descFactorial d (m + 2) : ℝ) ≤
      (Nat.descFactorial d (m + 1) : ℝ) ^ 2 := by
    have hdm : ((d - (m + 1) : ℕ) : ℝ) ≤ ((d - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ m) d
    calc (Nat.descFactorial d m : ℝ) * (Nat.descFactorial d (m + 2) : ℝ)
        = ((d - (m + 1) : ℕ) : ℝ) * ((Nat.descFactorial d m : ℝ) * (Nat.descFactorial d (m + 1) : ℝ)) := by rw [hd2]; ring
      _ ≤ ((d - m : ℕ) : ℝ) * ((Nat.descFactorial d m : ℝ) * (Nat.descFactorial d (m + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right hdm (by positivity)
      _ = (Nat.descFactorial d (m + 1) : ℝ) ^ 2 := by rw [hd1, sq]; ring
  have htur := hc_tur' (m + 1) hk1 hkd
  rw [Nat.add_sub_cancel] at htur
  nlinarith [mul_pos (hc_pos m (by linarith)) (hc_pos (m + 2) hkd)]

/-- **Theorem 1d (`c ≥ log 2` Gaussian Turán-4 Lift of ANY Log-Concave Sequence):** -/
theorem gaussian_turan_lift_ge_four {g : ℕ → ℝ} (hg_pos : ∀ k : ℕ, 0 < g k)
    (hg_lc : ∀ k : ℕ, g k * g (k + 2) ≤ g (k + 1) ^ 2) {c : ℝ} (hc : Real.log 2 ≤ c) :
    AllJensenHyperbolicContract (fun k => Real.exp (-c * (k : ℝ) ^ 2) * g k) := by
  intro d n hd
  refine jensenPoly_hyperbolic_of_turan_ge_four hd (fun k _ => mul_pos (Real.exp_pos _) (hg_pos (n + k))) ?_
  intro k hk1 _
  set m : ℕ := n + k - 1
  have hm1 : n + k = m + 1 := (Nat.sub_add_cancel (by linarith : 1 ≤ n + k)).symm
  have hm2 : n + k + 1 = m + 2 := by linarith
  rw [hm2, hm1]
  have hexp_2c : (4 : ℝ) ≤ Real.exp (2 * c) := by
    have h2 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
      rw [two_mul, Real.exp_add, Real.exp_log zero_lt_two]; norm_num
    rw [h2]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_sq : Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 =
      Real.exp (2 * c) * (Real.exp (-c * (m : ℝ) ^ 2) * Real.exp (-c * ((m + 2 : ℕ) : ℝ) ^ 2)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hexp_nn : 0 ≤ Real.exp (-c * (m : ℝ) ^ 2) * Real.exp (-c * ((m + 2 : ℕ) : ℝ) ^ 2) := by positivity
  calc 4 * (Real.exp (-c * (m : ℝ) ^ 2) * g m) * (Real.exp (-c * ((m + 2 : ℕ) : ℝ) ^ 2) * g (m + 2))
      = (4 * (Real.exp (-c * (m : ℝ) ^ 2) * Real.exp (-c * ((m + 2 : ℕ) : ℝ) ^ 2))) * (g m * g (m + 2)) := by ring
    _ ≤ (Real.exp (2 * c) * (Real.exp (-c * (m : ℝ) ^ 2) * Real.exp (-c * ((m + 2 : ℕ) : ℝ) ^ 2))) *
          (g m * g (m + 2)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_2c hexp_nn)
            (mul_pos (hg_pos m) (hg_pos (m + 2))).le
    _ = Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 * (g m * g (m + 2)) := by rw [hexp_sq]
    _ ≤ Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 * g (m + 1) ^ 2 := mul_le_mul_of_nonneg_left (hg_lc m) (sq_nonneg _)
    _ = (Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2) * g (m + 1)) ^ 2 := by ring

-- ============================================================================
-- SECTION 2: SIMPLE-ROOT IMMUNITY, HEAT-FLOW SEPARATION & OPERATOR STABILITY
-- ============================================================================

private theorem prod_linear_coeffs_sum_and_sq (s : Multiset ℝ) :
    (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.Monic ∧
    (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.natDegree = s.card ∧
    (1 ≤ s.card → (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff (s.card - 1) = -s.sum) ∧
    (2 ≤ s.card → 2 * (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff (s.card - 2) =
      s.sum ^ 2 - (s.map (fun r => r ^ 2)).sum) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨by simp, by simp, fun h => by simp at h, fun h => by simp at h⟩
  | @cons a t ih =>
    obtain ⟨hm_t, hd_t, hc1_t, hc2_t⟩ := ih
    have hm_a : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hm : ((a ::ₘ t).map (fun r => Polynomial.X - Polynomial.C r)).prod.Monic := by
      rw [Multiset.map_cons, Multiset.prod_cons]; exact hm_a.mul hm_t
    have hd : ((a ::ₘ t).map (fun r => Polynomial.X - Polynomial.C r)).prod.natDegree = (a ::ₘ t).card := by
      rw [Multiset.map_cons, Multiset.prod_cons, hm_a.natDegree_mul' hm_t.ne_zero,
        Polynomial.natDegree_X_sub_C, hd_t, Multiset.card_cons]; ring
    have hmul_coeff : ∀ k : ℕ, ((a ::ₘ t).map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff k =
          (if 1 ≤ k then (t.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff (k - 1) else 0) -
          a * (t.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff k := fun k => by
      rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with | zero => simp | succ _ => simp [Polynomial.coeff_X_mul]
    refine ⟨hm, hd, fun _ => ?_, fun hc2 => ?_⟩
    · rw [Multiset.card_cons, Nat.add_sub_cancel, hmul_coeff t.card]
      rcases Nat.eq_zero_or_pos t.card with ht0 | ht_pos
      · have ht_emp : t = 0 := Multiset.card_eq_zero.mp ht0; subst ht_emp; simp
      · have hc_top : (t.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff t.card = 1 := by
          rw [← hd_t]; exact hm_t.leadingCoeff
        rw [hc_top, hc1_t ht_pos]; simp [Nat.succ_le_of_lt ht_pos]; ring
    · rw [Multiset.card_cons] at hc2 ⊢
      have ht1 : 1 ≤ t.card := by linarith
      have ht_sub : t.card - 1 + 1 = t.card := Nat.sub_add_cancel ht1
      have hsub1 : t.card + 1 - 2 = t.card - 1 := by
        have h' : t.card + 1 = t.card - 1 + 2 := by linarith [ht_sub]
        rw [h', Nat.add_sub_cancel]
      rw [hsub1, hmul_coeff (t.card - 1)]
      rcases Nat.eq_or_lt_of_le ht1 with ht_eq1 | ht_ge2
      · obtain ⟨b, ht_eq⟩ := Multiset.card_eq_one.mp ht_eq1.symm; subst ht_eq
        simp only [Multiset.card_singleton, Nat.sub_self, show ¬ (1 : ℕ) ≤ 0 by simp, ↓reduceIte, zero_sub,
          Multiset.map_singleton, Multiset.prod_singleton, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_zero, mul_neg, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_cons]; ring
      · have h1_le : 1 ≤ t.card - 1 := by linarith [ht_sub]
        have ht_sub1 : t.card - 1 - 1 + 1 = t.card - 1 := Nat.sub_add_cancel h1_le
        have ht2 : t.card - 2 + 2 = t.card := Nat.sub_add_cancel ht_ge2
        have hsub2 : t.card - 1 - 1 = t.card - 2 := by linarith
        simp only [h1_le, ↓reduceIte, hsub2, Multiset.sum_cons, Multiset.map_cons]
        have h2 := hc2_t ht_ge2; have h1 := hc1_t ht1; rw [h1]; linarith [h2]

private theorem multiset_pair_sq_identity (s : Multiset ℝ) :
    (s.map (fun x => (s.map (fun y => (x - y) ^ 2)).sum)).sum =
      2 * ((s.card : ℝ) * (s.map (fun x => x ^ 2)).sum - s.sum ^ 2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have hsplit : ((a ::ₘ t).map (fun x => ((a ::ₘ t).map (fun y => (x - y) ^ 2)).sum)).sum =
        (t.map (fun y => (a - y) ^ 2)).sum + (t.map (fun x => (x - a) ^ 2 + (t.map (fun y => (x - y) ^ 2)).sum)).sum := by
      simp only [Multiset.map_cons, Multiset.sum_cons, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hsum_add : (t.map (fun x => (x - a) ^ 2 + (t.map (fun y => (x - y) ^ 2)).sum)).sum =
        (t.map (fun x => (x - a) ^ 2)).sum + (t.map (fun x => (t.map (fun y => (x - y) ^ 2)).sum)).sum := by
      rw [← Multiset.sum_map_add]
    have hsymm : (t.map (fun y => (a - y) ^ 2)).sum = (t.map (fun x => (x - a) ^ 2)).sum :=
      congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => by ring)
    have hexpand : (t.map (fun y => (a - y) ^ 2)).sum = (t.card : ℝ) * a ^ 2 - 2 * a * t.sum + (t.map (fun y => y ^ 2)).sum := by
      clear ih hsplit hsum_add hsymm
      induction t using Multiset.induction_on with
      | empty => simp
      | @cons b u ihu => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]; linarith [ihu]
    rw [hsplit, hsum_add, ← hsymm, ih, hexpand]
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]; ring

private theorem real_splits_of_hyperbolic {R : Polynomial ℝ} (hR : IsHyperbolicRealPoly R) : R.Splits :=
  Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _) fun a ha =>
    ⟨a.re, by apply Complex.ext <;> simp [hR a (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact Polynomial.isRoot_of_mem_roots ha)]⟩

private theorem real_hyperbolic_root_sums {R : Polynomial ℝ} (hR : IsHyperbolicRealPoly R) (_hR0 : R ≠ 0) :
    R.roots.card = R.natDegree ∧
    (1 ≤ R.natDegree → R.leadingCoeff * (-R.roots.sum) = R.coeff (R.natDegree - 1)) ∧
    (2 ≤ R.natDegree → R.leadingCoeff * (R.roots.sum ^ 2 - (R.roots.map (fun r => r ^ 2)).sum) = 2 * R.coeff (R.natDegree - 2)) := by
  have hspl := real_splits_of_hyperbolic hR; have hcard : R.roots.card = R.natDegree := hspl.natDegree_eq_card_roots.symm
  have hprod := hspl.eq_prod_roots; have hP := prod_linear_coeffs_sum_and_sq R.roots
  refine ⟨hcard, fun h1 => ?_, fun h2 => ?_⟩
  · have hc1 : R.coeff (R.natDegree - 1) =
        R.leadingCoeff * (R.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff (R.roots.card - 1) := by
      nth_rw 1 [hprod]; rw [Polynomial.coeff_C_mul, hcard]
    rw [hc1, hP.2.2.1 (hcard ▸ h1)]
  · have hc2 : R.coeff (R.natDegree - 2) =
        R.leadingCoeff * (R.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff (R.roots.card - 2) := by
      nth_rw 1 [hprod]; rw [Polynomial.coeff_C_mul, hcard]
    rw [hc2, mul_left_comm, hP.2.2.2 (hcard ▸ h2)]

/-- **Theorem 2b (Heat-Flow Root-Variance Separation Law `Q = P - a P''`, `0 ≤ a`, `2 ≤ deg P`):** -/
theorem heatFlowStep_root_variance_separation {P : Polynomial ℝ} (hP : IsHyperbolicRealPoly P)
    (hP0 : P ≠ 0) (hd : 2 ≤ P.natDegree) {a : ℝ} (ha : 0 ≤ a) :
    let Q := P - Polynomial.C a * Polynomial.derivative (Polynomial.derivative P)
    IsHyperbolicRealPoly Q ∧ Q ≠ 0 ∧ Q.natDegree = P.natDegree ∧ Q.roots.sum = P.roots.sum ∧
    (Q.roots.map (fun r => r ^ 2)).sum = (P.roots.map (fun r => r ^ 2)).sum + 2 * a * (P.natDegree : ℝ) * ((P.natDegree : ℝ) - 1) ∧
    (Q.roots.map (fun x => (Q.roots.map (fun y => (x - y) ^ 2)).sum)).sum =
      (P.roots.map (fun x => (P.roots.map (fun y => (x - y) ^ 2)).sum)).sum + 4 * a * (P.natDegree : ℝ) ^ 2 * ((P.natDegree : ℝ) - 1) := by
  dsimp only; set Q := P - Polynomial.C a * Polynomial.derivative (Polynomial.derivative P); set d : ℕ := P.natDegree
  have hQ_hyp : IsHyperbolicRealPoly Q := by
    have heq : Q = (fun R : Polynomial ℝ => R - Polynomial.C (a / ((0 + 1 : ℕ) : ℝ)) *
        Polynomial.derivative (Polynomial.derivative R))^[1] P := by simp [Q]
    rw [heq]; exact heatFlowStep_preserves_hyperbolic ha 0 1 hP
  have hd_sub2 : d - 2 + 2 = d := Nat.sub_add_cancel hd; have hd_sub1 : d - 1 + 1 = d := Nat.sub_add_cancel (by linarith)
  have hder2_le : (Polynomial.C a * Polynomial.derivative (Polynomial.derivative P)).natDegree ≤ d - 2 := by
    refine (Polynomial.natDegree_C_mul_le a _).trans ?_
    have h1 := (Polynomial.natDegree_derivative_le (Polynomial.derivative P)).trans (Nat.sub_le_sub_right (Polynomial.natDegree_derivative_le P) 1)
    dsimp only [d]; rwa [Nat.sub_sub] at h1
  have hder2_lt : (Polynomial.C a * Polynomial.derivative (Polynomial.derivative P)).natDegree < d := lt_of_le_of_lt hder2_le (by linarith)
  have hQ_deg : Q.natDegree = d := Polynomial.natDegree_sub_eq_left_of_natDegree_lt hder2_lt
  have hQ0 : Q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hQ_deg; linarith
  have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hlc_Q : Q.leadingCoeff = P.leadingCoeff := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hQ_deg]
    dsimp only [Q]; rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hder2_lt, sub_zero]
  have hP_rs := real_hyperbolic_root_sums hP hP0; have hQ_rs := real_hyperbolic_root_sums hQ_hyp hQ0
  have hQc1 : Q.coeff (d - 1) = P.coeff (d - 1) := by
    dsimp only [Q]; rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hder2_le (by linarith)), sub_zero]
  have hsum_eq : Q.roots.sum = P.roots.sum := by
    have h1 := hQ_rs.2.1 (by linarith); have h2 := hP_rs.2.1 (by linarith)
    rw [hQ_deg, hlc_Q, hQc1] at h1; exact neg_inj.mp (mul_left_cancel₀ hlc0 (h1.trans h2.symm))
  have hP2c : (Polynomial.derivative (Polynomial.derivative P)).coeff (d - 2) = (d : ℝ) * ((d : ℝ) - 1) * P.leadingCoeff := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    have hidx : d - 2 + 1 + 1 = d := by linarith
    have hcd : ((d - 2 : ℕ) : ℝ) + 2 = (d : ℝ) := by exact_mod_cast hd_sub2
    rw [hidx, ← Polynomial.leadingCoeff]; push_cast; rw [show ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 by linarith]; ring
  have hQc2 : Q.coeff (d - 2) = P.coeff (d - 2) - a * ((d : ℝ) * ((d : ℝ) - 1) * P.leadingCoeff) := by
    dsimp only [Q]; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hP2c]
  have hsq_eq : (Q.roots.map (fun r => r ^ 2)).sum = (P.roots.map (fun r => r ^ 2)).sum + 2 * a * (d : ℝ) * ((d : ℝ) - 1) := by
    have h1 := hQ_rs.2.2 (by linarith); have h2 := hP_rs.2.2 hd; rw [hQ_deg, hlc_Q, hsum_eq, hQc2] at h1
    have hdiff : P.leadingCoeff * ((P.roots.sum ^ 2 - (Q.roots.map (fun r => r ^ 2)).sum) -
        (P.roots.sum ^ 2 - (P.roots.map (fun r => r ^ 2)).sum)) = P.leadingCoeff * (-(2 * a * (d : ℝ) * ((d : ℝ) - 1))) := by linarith
    linarith [mul_left_cancel₀ hlc0 hdiff]
  refine ⟨hQ_hyp, hQ0, hQ_deg, hsum_eq, hsq_eq, ?_⟩
  rw [multiset_pair_sq_identity Q.roots, multiset_pair_sq_identity P.roots, hQ_rs.1, hP_rs.1, hQ_deg, hsum_eq, hsq_eq]; ring

/-- **Theorem 2c (Unified All-Degree Pólya–Schur & Differential Operator Stability Package):** -/
theorem allDeg_polyaSchur_differential_operator_stability :
    (∀ {c : ℝ}, c ≠ 0 → ∀ {P : Polynomial ℝ}, HasSimpleRealRoots P →
      HasSimpleRealRoots (hermitePoulainStep c P) ∧ (hermitePoulainStep c P).natDegree = P.natDegree) ∧
    (∀ {s : ℝ}, 0 ≤ s → ∀ (N m : ℕ) {P : Polynomial ℝ}, HasSimpleRealRoots P →
      HasSimpleRealRoots ((fun Q : Polynomial ℝ => Q - Polynomial.C (s / ((N + 1 : ℕ) : ℝ)) *
        Polynomial.derivative (Polynomial.derivative Q))^[m] P) ∧
      ((fun Q : Polynomial ℝ => Q - Polynomial.C (s / ((N + 1 : ℕ) : ℝ)) *
        Polynomial.derivative (Polynomial.derivative Q))^[m] P).natDegree = P.natDegree) ∧
    (∀ {r : ℝ}, 0 ≤ r → ∀ {P : Polynomial ℝ}, IsHyperbolicRealPoly P →
      IsHyperbolicRealPoly (eulerShiftPos r P) ∧ (eulerShiftPos r P).natDegree = P.natDegree) ∧
    (∀ {s : ℝ}, 0 ≤ s → ∀ {P : Polynomial ℝ}, (1 ≤ P.natDegree → s < 1 / (P.natDegree : ℝ)) →
      IsHyperbolicRealPoly P → IsHyperbolicRealPoly (eulerShiftNeg s P) ∧ (eulerShiftNeg s P).natDegree = P.natDegree) ∧
    (∀ {c : ℝ}, 0 ≤ c → ∀ (N m : ℕ) {P : Polynomial ℝ}, 1 ≤ N →
      (1 ≤ P.natDegree → c * (P.natDegree : ℝ) ^ 2 < (N : ℝ)) → IsHyperbolicRealPoly P →
      IsHyperbolicRealPoly (polyApplySeq (fun k => (1 - (c / (N : ℝ)) * (k : ℝ) ^ 2) ^ m) P)) ∧
    (∀ {c : ℝ}, 0 ≤ c → ∀ {P : Polynomial ℝ}, IsHyperbolicRealPoly P →
      IsHyperbolicRealPoly (polyApplySeq (fun k => Real.exp (-c * (k : ℝ) ^ 2)) P) ∧
      (polyApplySeq (fun k => Real.exp (-c * (k : ℝ) ^ 2)) P).natDegree = P.natDegree) :=
  ⟨hermitePoulainStep_and_heatFlowStep_preserve_simpleRealRoots.1,
   hermitePoulainStep_and_heatFlowStep_preserve_simpleRealRoots.2,
   @eulerShiftPos_preserves_hyperbolic, @eulerShiftNeg_preserves_hyperbolic,
   fun {_c} hc {_N} m {_P} hN hbi hP => (eulerQuadStep_iterate_preserves_hyperbolic hc m hN hbi hP).1,
   @gaussianMultiplier_preserves_hyperbolic⟩

-- ============================================================================
-- SECTION 3: GLOBAL ROW-0 REFERENCE HYPERBOLICITY, ALL-t LIFT & HB/DBN/GRH
-- ============================================================================

private theorem binomial_deg_hyperbolic (b : ℝ) (hb : b ≠ 0) (d : ℕ) :
    IsHyperbolicRealPoly ((1 + Polynomial.C b * Polynomial.X) ^ d) := by
  intro z hz
  rw [map_pow, map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
  cases d with
  | zero => simp at hz
  | succ d' =>
    have h1 : (1 : ℂ) + (b : ℂ) * z = 0 := (pow_eq_zero_iff (Nat.succ_ne_zero d')).mp hz
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    have hz_eq : z = ((-1 / b : ℝ) : ℂ) := by
      push_cast; apply mul_left_cancel₀ hbC
      calc (b : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h1
        _ = (b : ℂ) * (-1 / (b : ℂ)) := by field_simp [hbC]
    rw [hz_eq, Complex.ofReal_im]

private theorem binomial_expansion (b : ℝ) (d : ℕ) :
    (1 + Polynomial.C b * Polynomial.X) ^ d =
      ∑ j ∈ Finset.range (d + 1), Polynomial.C ((d.choose j : ℝ) * b ^ j) * Polynomial.X ^ j := by
  rw [show 1 + Polynomial.C b * Polynomial.X = Polynomial.C b * Polynomial.X + 1 from add_comm _ _, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
  rw [mul_right_comm _ (Polynomial.X ^ j), ← Polynomial.C_mul, mul_comm (b ^ j)]

/-- All-degree hyperbolicity of `jensenPoly (fun k => a^k) d n` for `a ≠ 0` (`(1 + a X)^d`). -/
theorem jensenPoly_pow_hyperbolic (a : ℝ) (ha : a ≠ 0) (d n : ℕ) (hd : 1 ≤ d) :
    IsHyperbolicRealPoly (jensenPoly (fun k => a ^ k) d n) ∧
    (jensenPoly (fun k => a ^ k) d n).natDegree = d := by
  have heq : jensenPoly (fun k => a ^ k) d n = Polynomial.C (a ^ n) * (1 + Polynomial.C a * Polynomial.X) ^ d := by
    unfold jensenPoly; rw [binomial_expansion, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only; rw [← mul_assoc, ← Polynomial.C_mul, pow_add]; congr 2; ring
  have _ := hd
  refine ⟨fun z hz => ?_, (jensenPoly_ne_zero_and_natDegree (γ := fun k => a ^ k) (pow_ne_zero _ ha)).2⟩
  rw [heq, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
  exact binomial_deg_hyperbolic a ha d z ((mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ ha)))

/-- **Theorem 3a (All-Degree Binomial–Gaussian `AllJensenHyperbolicContract`):** -/
theorem binomial_gaussian_all_deg_hyperbolic (a c : ℝ) (ha : a ≠ 0) (hc : 0 ≤ c) :
    AllJensenHyperbolicContract (fun k => a ^ k * Real.exp (-c * (k : ℝ) ^ 2)) := by
  intro d n _; set b : ℝ := a * Real.exp (-2 * c * (n : ℝ))
  have hb : b ≠ 0 := mul_ne_zero ha (Real.exp_pos _).ne'
  have hcoeff_b : ∀ j : ℕ, ((1 + Polynomial.C b * Polynomial.X) ^ d).coeff j = if j ≤ d then (d.choose j : ℝ) * b ^ j else 0 := fun j => by
    rw [binomial_expansion]; change Polynomial.lcoeff ℝ j (∑ i ∈ Finset.range (d + 1),
      Polynomial.C ((d.choose i : ℝ) * b ^ i) * (Polynomial.X : Polynomial ℝ) ^ i) = _
    rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hjd : j ≤ d
    · simp only [hjd, ↓reduceIte]; rw [Finset.sum_eq_single j (fun _ _ h => by simp [Ne.symm h])
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd)) h)]; simp
    · simp only [hjd, ↓reduceIte]; exact Finset.sum_eq_zero fun i hi => by
        simp [show j ≠ i from fun heq => hjd (heq ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have hdeg_b : ((1 + Polynomial.C b * Polynomial.X) ^ d).natDegree = d := by
    have hcd : ((1 + Polynomial.C b * Polynomial.X) ^ d).coeff d ≠ 0 := by rw [hcoeff_b d]; simp [pow_ne_zero d hb]
    exact le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by rw [hcoeff_b m]; simp [not_le.mpr hm])
      (Polynomial.le_natDegree_of_ne_zero hcd)
  have hpoly_eq : jensenPoly (fun k => a ^ k * Real.exp (-c * (k : ℝ) ^ 2)) d n =
      Polynomial.C (Real.exp (-c * (n : ℝ) ^ 2) * a ^ n) * polyApplySeq (fun j => Real.exp (-c * (j : ℝ) ^ 2)) ((1 + Polynomial.C b * Polynomial.X) ^ d) := by
    unfold jensenPoly; rw [polyApplySeq, hdeg_b, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hcoeff_b j]; simp only [hjd, ↓reduceIte]; rw [← mul_assoc _ (Polynomial.C _), ← Polynomial.C_mul]; congr 1; congr 1
    dsimp only [b]; rw [mul_pow, ← Real.exp_natCast_mul]
    rw [show Real.exp (-c * ((n + j : ℕ) : ℝ) ^ 2) = Real.exp (-c * (n : ℝ) ^ 2) * Real.exp (-c * (j : ℝ) ^ 2) *
        Real.exp ((j : ℝ) * (-2 * c * (n : ℝ))) by rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring, pow_add]; ring
  rw [hpoly_eq]; have hG := (gaussianMultiplier_preserves_hyperbolic hc (binomial_deg_hyperbolic b hb d)).1
  intro z hz; rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
  exact hG z ((mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ ha))))

/-- **Theorem 3b (All-`t`, All-Degree Xi Heat-Flow `c ≥ log 2` Gaussian Lift):** -/
theorem xi_heatFlow_gaussian_lift_all_t_all_deg (t : ℝ) {c : ℝ} (hc : Real.log 2 ≤ c) :
    AllJensenHyperbolicContract (fun k => Real.exp (-c * (k : ℝ) ^ 2) * heatFlowGamma polyaKernelPhi t k) ∧
    (∀ k : ℕ, 0 < heatFlowGamma polyaKernelPhi t k ∧
      heatFlowGamma polyaKernelPhi t k * heatFlowGamma polyaKernelPhi t (k + 2) ≤ heatFlowGamma polyaKernelPhi t (k + 1) ^ 2) :=
  ⟨gaussian_turan_lift_ge_four
    (fun k => (polyaKernelPhi_heatFlow_all_t_deg2_turan t k).1)
    (fun k => (polyaKernelPhi_heatFlow_all_t_deg2_turan t k).2.1) hc,
   fun k => ⟨(polyaKernelPhi_heatFlow_all_t_deg2_turan t k).1, (polyaKernelPhi_heatFlow_all_t_deg2_turan t k).2.1⟩⟩

/-- **Theorem 3c (Global Row-0 Jensen ⇒ Hermite–Biehler / Schur-Pick / DBN `Λ ≤ 0` / RH & GRH Bridge):** -/
theorem row0_jensen_global_rh_dbn_hb_and_grh_bridge :
    ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d 0)) →
      (∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB xiZ δ) ∧
        (∀ z : ℂ, 0 < z.im → shiftedHB xiZ δ z ≠ 0) ∧
        AnalyticOnNhd ℂ (hbSchurDisk (shiftedHB xiZ δ)) (ball (0 : ℂ) 1) ∧
        IsKernelHermitianPSD (schurPickKernel (hbSchurDisk (shiftedHB xiZ δ))) (ball (0 : ℂ) 1)) ∧
      AllZerosReal xiZ ∧ AllZerosReal (heatFlowPolyaTransform polyaKernelPhi 0) ∧ RiemannHypothesisTarget ∧
      (BddBelow {t : ℝ | AllZerosReal (heatFlowPolyaTransform polyaKernelPhi t)} →
        HeatFlowMonotonicityContract polyaKernelPhi → deBruijnNewmanLambda polyaKernelPhi ≤ 0)) ∧
    (∀ {D : ℕ} [NeZero D], 2 ≤ D → ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      CertifiedNoSiegelZero D χ χZ →
      (∀ d : ℕ, 1 ≤ d →
        IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma D χZ (if χ.Even then .even0 else .odd1)) d 0)) →
      ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
    (∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
      (∀ σ : ℝ, 1 / 2 < σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) →
      (∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (complexCharSelfDualGamma q χ) d 0)) →
      AllZerosReal (charZ q χ) ∧
      ((∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB (charZ q χ) δ)) ↔
        ∀ δ : ℝ, 0 < δ → (∀ z : ℂ, 0 < z.im → shiftedHB (charZ q χ) δ z ≠ 0) ∧
          AnalyticOnNhd ℂ (hbSchurDisk (shiftedHB (charZ q χ) δ)) (ball (0 : ℂ) 1) ∧
          IsKernelHermitianPSD (schurPickKernel (hbSchurDisk (shiftedHB (charZ q χ) δ))) (ball (0 : ℂ) 1)) ∧
      ((∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB (charZ q χ) δ)) → AllZerosReal (charZ q χ)) ∧
      ((∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
       (∀ s : ℂ, DirichletCharacter.LFunction χ⁻¹ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2))) := by
  refine ⟨fun hrow0 => ?_, fun {D} _ hD2 {χ} {χZ} hcert hrow0 =>
      dirichlet_polya_jensen_and_siegel_implies_char_grh hD2 hcert hrow0,
    fun {q} _ hq2 {χ} hprim hnz hrow0 => ?_⟩
  · have hall := allJensenHyperbolic_implies_xiZ_hermiteBiehler hrow0
    have hweb := hemisphere_hb_deBruijnNewman_polya_li_weil_riemann_web.{0}
    have h0 : AllZerosReal (heatFlowPolyaTransform polyaKernelPhi 0) := hweb.2.1.mp hall.2.1
    refine ⟨hall.1, hall.2.1, h0, hall.2.2, fun hbdd hmono => ?_⟩
    exact (hweb.2.2.2.2.2.2.2.2.2.1 ⟨0, h0⟩ hbdd hmono).mpr hall.2.2
  · have hgrh := complex_char_polya_jensen_implies_grh hq2 hprim hnz hrow0
    have hweb := hemisphere_hb_deBruijnNewman_dirichlet_grh_web.{0}.2.2.2.1 q hq2 χ hprim
    exact ⟨hweb.2.1.mpr hgrh, hweb.2.2.1, hweb.2.2.2.1, hgrh⟩

-- ============================================================================
-- SECTION 4: FORMAL `RH-GUARD-21` COUNTEREXAMPLES & BISECTION BARRIERS
-- ============================================================================

private theorem not_hyperbolic_of_deg_pos_of_forall_pos {P : Polynomial ℝ} (hdeg : 1 ≤ P.natDegree)
    (hpos : ∀ x : ℝ, 0 < P.eval x) : ¬ IsHyperbolicRealPoly P := fun hP => by
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; linarith
  have hcard : P.roots.card = P.natDegree := (real_splits_of_hyperbolic hP).natDegree_eq_card_roots.symm
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (by linarith : 0 < P.roots.card)
  exact (hpos r).ne' ((Polynomial.mem_roots hP0).mp hr)

private theorem not_hyperbolic_of_deg_ge_two_of_cutoff {P : Polynomial ℝ} (hdeg : 2 ≤ P.natDegree)
    (B : ℝ) (hpos : ∀ x : ℝ, B ≤ x → 0 < P.eval x)
    (hder : ∀ x : ℝ, x < B → 0 < (Polynomial.derivative P).eval x) : ¬ IsHyperbolicRealPoly P := fun hP => by
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; linarith
  have hcard : P.roots.card = P.natDegree := (real_splits_of_hyperbolic hP).natDegree_eq_card_roots.symm
  have hr_lt : ∀ r ∈ P.roots, r < B := fun r hr => by
    by_contra hle; exact (hpos r (not_lt.mp hle)).ne' ((Polynomial.mem_roots hP0).mp hr)
  by_cases hdist : ∃ r₁ ∈ P.roots, ∃ r₂ ∈ P.roots, r₁ < r₂
  · obtain ⟨r₁, hr1, r₂, hr2, h12⟩ := hdist
    obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_hasDerivAt_eq_zero h12 P.continuous.continuousOn
      (by rw [(Polynomial.mem_roots hP0).mp hr1, (Polynomial.mem_roots hP0).mp hr2]) (fun x _ => P.hasDerivAt x)
    exact (hder ξ (lt_trans hξ_mem.2 (hr_lt r₂ hr2))).ne' hξ_d
  · obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (by linarith : 0 < P.roots.card)
    have hall : ∀ s ∈ P.roots, r = s := fun s hs => by
      rcases lt_trichotomy r s with hlt | heq | hgt
      · exact False.elim (hdist ⟨r, hr, s, hs, hlt⟩)
      · exact heq
      · exact False.elim (hdist ⟨s, hs, r, hr, hgt⟩)
    have hmult : 2 ≤ P.rootMultiplicity r := by rw [← Polynomial.count_roots P, Multiset.count_eq_card.mpr hall, hcard]; exact hdeg
    have hdvd1 : (Polynomial.X - Polynomial.C r) ^ (2 - 1) ∣ Polynomial.derivative P :=
      dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right hmult 1))
        (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd (Polynomial.pow_rootMultiplicity_dvd P r))
    rw [show 2 - 1 = 1 by rfl, pow_one] at hdvd1
    exact (hder r (hr_lt r hr)).ne' (Polynomial.dvd_iff_isRoot.mp hdvd1)

/-- Explicit positive sequence with Turán ratio `τ_k ≥ 5/4 > 1` ∀ `k ≥ 1` failing degree-3 row-0 Jensen. -/
noncomputable def guardGamma21a : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 4 / 5
  | k + 3 => guardGamma21a (k + 2) ^ 2 / ((if k = 0 then (640 : ℝ) else 2) * guardGamma21a (k + 1))

private theorem guardGamma21a_pos : ∀ k : ℕ, 0 < guardGamma21a k := fun k => by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · norm_num [guardGamma21a]
    · norm_num [guardGamma21a]
    · norm_num [guardGamma21a]
    · simp only [guardGamma21a]
      have hc : (0 : ℝ) < (if k = 0 then (640 : ℝ) else 2) := by split_ifs <;> norm_num
      exact div_pos (sq_pos_of_pos (ih (k + 2) (by linarith))) (mul_pos hc (ih (k + 1) (by linarith)))

private theorem quad_pos_not_hyp {a : ℝ} (ha : a ^ 2 < 4) :
    ¬ IsHyperbolicRealPoly (Polynomial.C 1 + Polynomial.C a * Polynomial.X + Polynomial.X ^ 2) := by
  set Q := Polynomial.C 1 + Polynomial.C a * Polynomial.X + Polynomial.X ^ 2
  have hc2 : Q.coeff 2 = 1 := by
    dsimp only [Q]; simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
  have hdeg : 1 ≤ Q.natDegree :=
    le_trans (by norm_num : (1 : ℕ) ≤ 2) (Polynomial.le_natDegree_of_ne_zero (p := Q) (by rw [hc2]; norm_num))
  refine not_hyperbolic_of_deg_pos_of_forall_pos hdeg fun x => ?_
  dsimp only [Q]; simp; nlinarith [sq_nonneg (x + a / 2)]

/-- **`RH-GUARD-21a` (Turán `> 1` Below 4 Fails Finite-Degree Row-0 Jensen):** -/
theorem rh_guard_21a_turan_below_4_fails_jensen_deg3 :
    (∀ k : ℕ, 0 < guardGamma21a k) ∧
    (∀ k : ℕ, 5 / 4 * (guardGamma21a k * guardGamma21a (k + 2)) ≤ guardGamma21a (k + 1) ^ 2) ∧
    ¬ IsHyperbolicRealPoly (jensenPoly guardGamma21a 3 0) := by
  refine ⟨guardGamma21a_pos, fun k => ?_, ?_⟩
  · rcases k with _ | _ | m
    · norm_num [guardGamma21a]
    · norm_num [guardGamma21a]
    · have hrec : guardGamma21a (m + 4) = guardGamma21a (m + 3) ^ 2 / (2 * guardGamma21a (m + 2)) := by simp [guardGamma21a]
      have h2 := guardGamma21a_pos (m + 2); have hne : (2 : ℝ) * guardGamma21a (m + 2) ≠ 0 := by positivity
      rw [hrec]; field_simp [hne]; nlinarith [sq_nonneg (guardGamma21a (m + 3))]
  · set Q := jensenPoly guardGamma21a 3 0
    have hQ_eq : Q = Polynomial.C 1 + Polynomial.C 3 * Polynomial.X + Polynomial.C (12 / 5) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 1000) * Polynomial.X ^ 3 := by
      dsimp only [Q]; unfold jensenPoly
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [guardGamma21a, Nat.choose]
    have hQ_deg : 2 ≤ Q.natDegree := by
      have hc3 : Q.coeff 3 = 1 / 1000 := by
        rw [hQ_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
      exact le_trans (by norm_num : (2 : ℕ) ≤ 3) (Polynomial.le_natDegree_of_ne_zero (p := Q) (by rw [hc3]; norm_num))
    refine not_hyperbolic_of_deg_ge_two_of_cutoff hQ_deg (-2000) (fun x hx => ?_) (fun x hx => ?_)
    · rw [hQ_eq]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      rcases le_or_gt (-2 : ℝ) x with h1 | h1
      · nlinarith [sq_nonneg (x + 5 / 8), mul_nonneg (by linarith : 0 ≤ x + 2) (by nlinarith [sq_nonneg (x - 1)] : 0 ≤ 4 + x ^ 2 - 2 * x)]
      · rcases le_or_gt (-100 : ℝ) x with h2 | h2
        · nlinarith [sq_nonneg (x + 15 / 23), mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ x + 100)]
        · nlinarith [sq_nonneg (x + 15 / 4), mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ x + 2000)]
    · rw [hQ_eq]; simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, zero_mul, Polynomial.derivative_X_pow, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      nlinarith [mul_pos (by linarith : 0 < -(x + 2000)) (by linarith : 0 < -(x - 400))]

/-- **`RH-GUARD-21b` (Partial Taylor Truncations & Sub-Threshold Euler-Laguerre Failures):** -/
theorem rh_guard_21b_partial_taylor_and_subthreshold_euler_fail :
    ¬ IsHyperbolicRealPoly (polyApplySeq (fun k => 1 - (1 / 2 : ℝ) * (k : ℝ) ^ 2 + (1 / 8 : ℝ) * (k : ℝ) ^ 4)
        ((1 + Polynomial.X) ^ 2)) ∧
    ¬ IsHyperbolicRealPoly (polyApplySeq (fun k => (1 - (1 / (2 : ℝ)) * (k : ℝ) ^ 2) ^ 2)
        ((1 + Polynomial.X) ^ 2)) ∧
    ¬ IsHyperbolicRealPoly (∑ k ∈ Finset.range 4, Polynomial.C (1 / (Nat.factorial (2 * k) : ℝ)) * Polynomial.X ^ k) := by
  have h12 : (1 + (Polynomial.X : Polynomial ℝ)) ^ 2 = (1 : Polynomial ℝ) + Polynomial.X + Polynomial.X + Polynomial.X ^ 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hP₁ : polyApplySeq (fun k => 1 - (1 / 2 : ℝ) * (k : ℝ) ^ 2 + (1 / 8 : ℝ) * (k : ℝ) ^ 4) ((1 + Polynomial.X) ^ 2) =
        Polynomial.C 1 + Polynomial.C (5 / 4) * Polynomial.X + Polynomial.X ^ 2 := by
      ext k; rw [polyApplySeq_coeff, h12]; simp only [Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      rcases k with _ | _ | _ | k <;> simp <;> norm_num
    rw [hP₁]; exact quad_pos_not_hyp (by norm_num)
  · have hP₂ : polyApplySeq (fun k => (1 - (1 / (2 : ℝ)) * (k : ℝ) ^ 2) ^ 2) ((1 + Polynomial.X) ^ 2) =
        Polynomial.C 1 + Polynomial.C (1 / 2) * Polynomial.X + Polynomial.X ^ 2 := by
      ext k; rw [polyApplySeq_coeff, h12]; simp only [Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      rcases k with _ | _ | _ | k <;> simp <;> norm_num
    rw [hP₂]; exact quad_pos_not_hyp (by norm_num)
  · set T₃ : Polynomial ℝ := ∑ k ∈ Finset.range 4, Polynomial.C (1 / (Nat.factorial (2 * k) : ℝ)) * Polynomial.X ^ k
    have hT_eq : T₃ = Polynomial.C 1 + Polynomial.C (1 / 2) * Polynomial.X +
        Polynomial.C (1 / 24) * Polynomial.X ^ 2 + Polynomial.C (1 / 720) * Polynomial.X ^ 3 := by
      dsimp only [T₃]; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.factorial]
    have hdeg3 : 2 ≤ T₃.natDegree := by
      have hc : T₃.coeff 3 = 1 / 720 := by
        rw [hT_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
      exact le_trans (by norm_num : (2 : ℕ) ≤ 3) (Polynomial.le_natDegree_of_ne_zero (p := T₃) (by rw [hc]; norm_num))
    refine not_hyperbolic_of_deg_ge_two_of_cutoff hdeg3 0 (fun x hx => ?_) (fun x _ => ?_)
    · rw [hT_eq]; simp; nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]
    · rw [hT_eq]; simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, zero_mul, Polynomial.derivative_X_pow, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      nlinarith [sq_nonneg (x + 10)]

/-- Combined `RH-GUARD-21` formal obstruction package. -/
theorem rh_guard_21_master_guardrails :
    ((∀ k : ℕ, 0 < guardGamma21a k) ∧
     (∀ k : ℕ, 5 / 4 * (guardGamma21a k * guardGamma21a (k + 2)) ≤ guardGamma21a (k + 1) ^ 2) ∧
     ¬ IsHyperbolicRealPoly (jensenPoly guardGamma21a 3 0)) ∧
    ¬ IsHyperbolicRealPoly (polyApplySeq (fun k => 1 - (1 / 2 : ℝ) * (k : ℝ) ^ 2 + (1 / 8 : ℝ) * (k : ℝ) ^ 4)
        ((1 + Polynomial.X) ^ 2)) ∧
    ¬ IsHyperbolicRealPoly (polyApplySeq (fun k => (1 - (1 / (2 : ℝ)) * (k : ℝ) ^ 2) ^ 2)
        ((1 + Polynomial.X) ^ 2)) ∧
    ¬ IsHyperbolicRealPoly (∑ k ∈ Finset.range 4, Polynomial.C (1 / (Nat.factorial (2 * k) : ℝ)) * Polynomial.X ^ k) :=
  ⟨rh_guard_21a_turan_below_4_fails_jensen_deg3, rh_guard_21b_partial_taylor_and_subthreshold_euler_fail⟩

end

#print axioms hutchinson_all_deg_hyperbolic
#print axioms jensenPoly_hyperbolic_of_turan_ge_four
#print axioms jensenPoly_and_taylor_hyperbolic_of_coeff_turan_ge_four
#print axioms gaussian_turan_lift_ge_four
#print axioms heatFlowStep_root_variance_separation
#print axioms allDeg_polyaSchur_differential_operator_stability
#print axioms jensenPoly_pow_hyperbolic
#print axioms binomial_gaussian_all_deg_hyperbolic
#print axioms xi_heatFlow_gaussian_lift_all_t_all_deg
#print axioms row0_jensen_global_rh_dbn_hb_and_grh_bridge
#print axioms rh_guard_21a_turan_below_4_fails_jensen_deg3
#print axioms rh_guard_21b_partial_taylor_and_subthreshold_euler_fail
#print axioms rh_guard_21_master_guardrails

end ExactFlickerTheorem.RiemannHypothesis.Research.PolyaSchurMultipliersAndRow0GlobalEngine