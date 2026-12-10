module

public import Operations.ReciprocityRules.ComplexReciprocalRules
public import Topologies.Domains.SignedIntegerDomains
public import RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge
public import RiemannHypothesis.Research.CertifiedBoolePeanoWeilAndERHDepthSignGuardBridge
public import Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Crescent085PencilBeltramiHNFAndFLogBooleBridge

open Complex Matrix MeasureTheory Set
open scoped Matrix BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  (mobiusUnitInversion mobiusUnitDiskU_neg_and_absorber_eq mobiusUnitInversion_kRoot_normSq_sub)
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt gaussI gaussNormSq gaussNormSq_mul)
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge (u085 glogRecip)
open ExactFlickerTheorem.RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge
  (flickerParallax flickerParallax_eq_sub_inv beltramiTensor)
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedBoolePeanoWeilAndERHDepthSignGuardBridge
  (boole_kernel_mass cauchy_half_factor)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
  (flexp flog pexp plog)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
  (binDepth binDepth_pos pexp_flexp_integer_sandwich primorial_ge_succ_factorial plog_lt_flog flexp_eq_factorial)

@[expose] public section

/-! # Continuous `Glog`/`fLog`/`pLog` Parallax, `C^6` Boole–Cauchy Transfer, `#085` Pencil & Beltrami / `C34-G6`/`C34-G9` Guards
Stage-10 opt-in `ℝ`/`ℂ` bridge uniting deferred `45-M2b` (`v3.20`) and non-moment-basis `47-M3` (`Run 50` + `Saito v34/v35` + `v3.25`):
1. `glogReal x = (Γ x)⁻¹ - 1`, `glogReal 1 = glogReal 2 = 0`, shift recurrence, `log((n+1)!) ≤ log(pexp n)`, and `1/20^n .. 8^n` `L_i` log sandwich.
2. Continuous Boole–Cauchy `C^6` transfer via 6-fold FTC: `|∫ f - Boole(f)| ≤ (8/945) h^7 M_6` wired to `45-M2a` (`-8/945`, `46080`).
3. `#085` Normalized Defect Pencil `D_r(u(s)) = (1 - 2rσ)R`, `D_o + 2D_i = R`, height-invariant `D_o/(D_o + 2D_i) = 2σ - 1`, `k`-dilation, `R` recovery.
4. `SL(2, ℝ)` Beltrami factorization `A(u(s)) = L(-2t) diag(y⁻¹, y) L(-2t)ᵀ` (`det = 1`), Schur aggregate `det = S·P + 4(S·V - M^2) > 0`, & `C34-G9` `det = -1/6 < 0`.
5. `C34-G6` Gaussian HNF tie-break guard `5 = (1 + 2i)(2 + i)(-i)` in `GaussInt` (`ℤ[i]`), proving `1 + 2i` and `2 + i` are non-associate primes of norm `5`. -/

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, Fin.forall_iff_succ.mpr ⟨h1, fun i => i.elim0⟩⟩

-- SECTION 1: CONTINUOUS `glogReal` & REAL-LOG `fLog`/`pLog` PARALLAX (`45-M2b`)

/-- Continuous real Gamorial reciprocal shift `glogReal x = (Real.Gamma x)⁻¹ - 1`. -/
noncomputable def glogReal (x : ℝ) : ℝ := (Real.Gamma x)⁻¹ - 1

theorem glogReal_one : glogReal 1 = 0 := by
  have h1 := Real.Gamma_nat_eq_factorial 0
  simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one] at h1
  unfold glogReal; rw [h1]; norm_num

theorem glogReal_two : glogReal 2 = 0 := by
  have h2 := Real.Gamma_nat_eq_factorial 1
  rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, Nat.factorial_one, Nat.cast_one] at h2
  unfold glogReal; rw [h2]; norm_num

theorem glogReal_nat_succ (n : ℕ) : 1 + glogReal ((n : ℝ) + 1) = ((Nat.factorial n : ℝ))⁻¹ := by
  unfold glogReal; rw [Real.Gamma_nat_eq_factorial n]; ring

theorem glogReal_recurrence {x : ℝ} (hx : 0 < x) : (1 + glogReal (x + 1)) * x = 1 + glogReal x := by
  unfold glogReal; rw [Real.Gamma_add_one hx.ne', show 1 + ((x * Real.Gamma x)⁻¹ - 1) = (x * Real.Gamma x)⁻¹ by ring,
    show 1 + ((Real.Gamma x)⁻¹ - 1) = (Real.Gamma x)⁻¹ by ring, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]

theorem glogReal_eq_glogRecip_ofReal (x : ℝ) : ((glogReal (x + 1) : ℝ) : ℂ) = glogRecip (x : ℂ) := by
  unfold glogReal glogRecip
  rw [show (1 : ℂ) + (x : ℂ) = ((x + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]; push_cast; rfl

private lemma finset_prod_pos_and_log {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    0 < ∏ i ∈ s, f i ∧ Real.log (∏ i ∈ s, f i) = ∑ i ∈ s, Real.log (f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a t ha ih =>
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_pos, ht_log⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.log_mul ha_pos.ne' ht_pos.ne', ht_log]
    exact ⟨mul_pos ha_pos ht_pos, rfl⟩

/-- **Continuous `Real.log` `fLog`/`pLog` Asymptotic Parallax & `1/20^n .. 8^n` `L_i` Log Sandwich:** -/
theorem flog_plog_real_log_parallax_and_sandwich (n : ℕ) :
    Real.log ((Nat.factorial (n + 1) : ℕ) : ℝ) ≤ Real.log ((pexp n : ℕ) : ℝ) ∧
    ((flexp n : ℝ) * ∏ i ∈ Finset.Icc 1 n, (binDepth i : ℝ)) / (20 : ℝ) ^ n ≤ (pexp n : ℝ) ∧
    (pexp n : ℝ) ≤ (8 : ℝ) ^ n * ((flexp n : ℝ) * ∏ i ∈ Finset.Icc 1 n, (binDepth i : ℝ)) ∧
    Real.log (flexp n : ℝ) + (∑ i ∈ Finset.Icc 1 n, Real.log (binDepth i : ℝ)) - (n : ℝ) * Real.log 20 ≤ Real.log (pexp n : ℝ) ∧
    Real.log (flexp n : ℝ) + (∑ i ∈ Finset.Icc 1 n, Real.log (binDepth i : ℝ)) - (n : ℝ) * Real.log 10 ≤ Real.log (pexp n : ℝ) ∧
    Real.log (pexp n : ℝ) ≤ Real.log (flexp n : ℝ) + (∑ i ∈ Finset.Icc 1 n, Real.log (binDepth i : ℝ)) + (n : ℝ) * Real.log 8 := by
  have hfac1_pos : (0 : ℝ) < ((Nat.factorial (n + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hfac_pos : (0 : ℝ) < (flexp n : ℝ) := by rw [flexp_eq_factorial]; exact_mod_cast Nat.factorial_pos n
  have hpexp_ge : ((Nat.factorial (n + 1) : ℕ) : ℝ) ≤ (pexp n : ℝ) := by exact_mod_cast primorial_ge_succ_factorial n
  have hpexp_pos : (0 : ℝ) < (pexp n : ℝ) := lt_of_lt_of_le hfac1_pos hpexp_ge
  obtain ⟨hprod_pos, hprod_log⟩ := finset_prod_pos_and_log (Finset.Icc 1 n) (fun i => (binDepth i : ℝ))
    fun i _ => by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (binDepth_pos i)
  have hfp_pos : (0 : ℝ) < (flexp n : ℝ) * ∏ i ∈ Finset.Icc 1 n, (binDepth i : ℝ) := mul_pos hfac_pos hprod_pos
  obtain ⟨hlo10_n, h10_20_n, hhi8_n⟩ := pexp_flexp_integer_sandwich n
  have hlo10 : (flexp n : ℝ) * ∏ i ∈ Finset.Icc 1 n, (binDepth i : ℝ) ≤ (10 : ℝ) ^ n * (pexp n : ℝ) := by
    have hc : (((flexp n * ∏ i ∈ Finset.Icc 1 n, binDepth i : ℕ) : ℝ)) ≤ (((10 ^ n * pexp n : ℕ) : ℝ)) := by exact_mod_cast hlo10_n
    push_cast at hc; exact hc
  have hlo20 : (flexp n : ℝ) * ∏ i ∈ Finset.Icc 1 n, (binDepth i : ℝ) ≤ (20 : ℝ) ^ n * (pexp n : ℝ) := by
    have hc : (((flexp n * ∏ i ∈ Finset.Icc 1 n, binDepth i : ℕ) : ℝ)) ≤ (((20 ^ n * pexp n : ℕ) : ℝ)) := by exact_mod_cast hlo10_n.trans h10_20_n
    push_cast at hc; exact hc
  have hhi8 : (pexp n : ℝ) ≤ (8 : ℝ) ^ n * ((flexp n : ℝ) * ∏ i ∈ Finset.Icc 1 n, (binDepth i : ℝ)) := by
    have hc : ((pexp n : ℕ) : ℝ) ≤ (((8 ^ n * (flexp n * ∏ i ∈ Finset.Icc 1 n, binDepth i) : ℕ) : ℝ)) := by exact_mod_cast hhi8_n
    push_cast at hc; exact hc
  have hlog_lhs : Real.log ((flexp n : ℝ) * ∏ i ∈ Finset.Icc 1 n, (binDepth i : ℝ)) =
      Real.log (flexp n : ℝ) + ∑ i ∈ Finset.Icc 1 n, Real.log (binDepth i : ℝ) := by rw [Real.log_mul hfac_pos.ne' hprod_pos.ne', hprod_log]
  have hlog10 := Real.log_le_log hfp_pos hlo10
  rw [Real.log_mul (pow_ne_zero n (by norm_num : (10 : ℝ) ≠ 0)) hpexp_pos.ne', Real.log_pow, hlog_lhs] at hlog10
  have hlog20 := Real.log_le_log hfp_pos hlo20
  rw [Real.log_mul (pow_ne_zero n (by norm_num : (20 : ℝ) ≠ 0)) hpexp_pos.ne', Real.log_pow, hlog_lhs] at hlog20
  have hlog8 := Real.log_le_log hpexp_pos hhi8
  rw [Real.log_mul (pow_ne_zero n (by norm_num : (8 : ℝ) ≠ 0)) hfp_pos.ne', Real.log_pow, hlog_lhs] at hlog8
  exact ⟨Real.log_le_log hfac1_pos hpexp_ge,
    (div_le_iff₀ (by positivity : (0 : ℝ) < (20 : ℝ) ^ n)).mpr (by rw [mul_comm (pexp n : ℝ)]; exact hlo20),
    hhi8, by linarith, by linarith, by linarith⟩

/-- Strictly positive `#085` real `flickerParallax` between `plog X` and `flog X` (`1 ≤ X`). -/
theorem flog_plog_flickerParallax_pos {X : ℕ} (hX : 1 ≤ X) :
    0 < flickerParallax (plog X : ℝ) (flog X : ℝ) ∧ flickerParallax (plog X : ℝ) (flog X : ℝ) < 1 :=
  (flickerParallax_eq_sub_inv (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2 (by exact_mod_cast Nat.lt_of_succ_le (plog_lt_flog hX))

-- SECTION 2: CONTINUOUS BOOLE–CAUCHY `C^6` TRANSFER (`45-M2b`)

/-- Continuous 5-node Boole quadrature panel on `[a, a + 4h]`. -/
noncomputable def boolePanel (f : ℝ → ℝ) (a h : ℝ) : ℝ :=
  (2 * h / 45) * (7 * f a + 32 * f (a + h) + 12 * f (a + 2 * h) + 32 * f (a + 3 * h) + 7 * f (a + 4 * h))

/-- Outer Boole–Peano kernel `K_0(t) = (15 t^6 - 28 t^5) / 10800` on `[0, 1]`. -/
noncomputable def peanoK0 (t : ℝ) : ℝ := (15 * t ^ 6 - 28 * t ^ 5) / 10800

/-- Middle Boole–Peano kernel `K_1(t)` on `[1, 2]` (in `u = t - 1`). -/
noncomputable def peanoK1 (t : ℝ) : ℝ :=
  (-13 - 50 * (t - 1) - 55 * (t - 1) ^ 2 + 20 * (t - 1) ^ 3 + 85 * (t - 1) ^ 4 - 66 * (t - 1) ^ 5 + 15 * (t - 1) ^ 6) / 10800

/-- Degree-6 Peano spline piece with derivatives `p0 .. p5`, `p5' = 1`, and antiderivative `pAnti`. -/
structure BoolePeanoPiece where
  p0 : ℝ → ℝ
  p1 : ℝ → ℝ
  p2 : ℝ → ℝ
  p3 : ℝ → ℝ
  p4 : ℝ → ℝ
  p5 : ℝ → ℝ
  pAnti : ℝ → ℝ
  hd0 : ∀ t, HasDerivAt p0 (p1 t) t
  hd1 : ∀ t, HasDerivAt p1 (p2 t) t
  hd2 : ∀ t, HasDerivAt p2 (p3 t) t
  hd3 : ∀ t, HasDerivAt p3 (p4 t) t
  hd4 : ∀ t, HasDerivAt p4 (p5 t) t
  hd5 : ∀ t, HasDerivAt p5 1 t
  hdA : ∀ t, HasDerivAt pAnti (p0 t) t

lemma four_sub_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => 4 - s) (-1) t :=
  ((hasDerivAt_const t (4 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)

private lemma sub_one_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1

/-- Panel reflection `t ↦ 4 - t` sending `[0, 1] → [3, 4]` and `[1, 2] → [2, 3]`. -/
def BoolePeanoPiece.reflect4 (P : BoolePeanoPiece) : BoolePeanoPiece where
  p0 t := P.p0 (4 - t)
  p1 t := -P.p1 (4 - t)
  p2 t := P.p2 (4 - t)
  p3 t := -P.p3 (4 - t)
  p4 t := P.p4 (4 - t)
  p5 t := -P.p5 (4 - t)
  pAnti t := -P.pAnti (4 - t)
  hd0 t := ((P.hd0 (4 - t)).comp t (four_sub_deriv t)).congr_deriv (by ring)
  hd1 t := (((P.hd1 (4 - t)).comp t (four_sub_deriv t)).neg).congr_deriv (by ring)
  hd2 t := ((P.hd2 (4 - t)).comp t (four_sub_deriv t)).congr_deriv (by ring)
  hd3 t := (((P.hd3 (4 - t)).comp t (four_sub_deriv t)).neg).congr_deriv (by ring)
  hd4 t := ((P.hd4 (4 - t)).comp t (four_sub_deriv t)).congr_deriv (by ring)
  hd5 t := (((P.hd5 (4 - t)).comp t (four_sub_deriv t)).neg).congr_deriv (by ring)
  hdA t := (((P.hdA (4 - t)).comp t (four_sub_deriv t)).neg).congr_deriv (by ring)

private noncomputable def peanoPiece0 : BoolePeanoPiece where
  p0 := peanoK0
  p1 t := (90 * t ^ 5 - 140 * t ^ 4) / 10800
  p2 t := (450 * t ^ 4 - 560 * t ^ 3) / 10800
  p3 t := (1800 * t ^ 3 - 1680 * t ^ 2) / 10800
  p4 t := (5400 * t ^ 2 - 3360 * t) / 10800
  p5 t := (10800 * t - 3360) / 10800
  pAnti t := (15 * t ^ 7 / 7 - 28 * t ^ 6 / 6) / 10800
  hd0 t := ((((hasDerivAt_pow 6 t).const_mul 15).sub ((hasDerivAt_pow 5 t).const_mul 28)).div_const 10800).congr_deriv (by norm_num; ring)
  hd1 t := ((((hasDerivAt_pow 5 t).const_mul 90).sub ((hasDerivAt_pow 4 t).const_mul 140)).div_const 10800).congr_deriv (by norm_num; ring)
  hd2 t := ((((hasDerivAt_pow 4 t).const_mul 450).sub ((hasDerivAt_pow 3 t).const_mul 560)).div_const 10800).congr_deriv (by norm_num; ring)
  hd3 t := ((((hasDerivAt_pow 3 t).const_mul 1800).sub ((hasDerivAt_pow 2 t).const_mul 1680)).div_const 10800).congr_deriv (by norm_num; ring)
  hd4 t := ((((hasDerivAt_pow 2 t).const_mul 5400).sub ((hasDerivAt_id t).const_mul 3360)).div_const 10800).congr_deriv (by norm_num; ring)
  hd5 t := ((((hasDerivAt_id t).const_mul 10800).sub_const 3360).div_const 10800).congr_deriv (by norm_num)
  hdA t := (((((hasDerivAt_pow 7 t).const_mul 15).div_const 7).sub (((hasDerivAt_pow 6 t).const_mul 28).div_const 6)).div_const 10800).congr_deriv (by unfold peanoK0; norm_num; ring)

private noncomputable def peanoPiece1 : BoolePeanoPiece where
  p0 := peanoK1
  p1 t := (-50 - 110 * (t - 1) + 60 * (t - 1) ^ 2 + 340 * (t - 1) ^ 3 - 330 * (t - 1) ^ 4 + 90 * (t - 1) ^ 5) / 10800
  p2 t := (-110 + 120 * (t - 1) + 1020 * (t - 1) ^ 2 - 1320 * (t - 1) ^ 3 + 450 * (t - 1) ^ 4) / 10800
  p3 t := (120 + 2040 * (t - 1) - 3960 * (t - 1) ^ 2 + 1800 * (t - 1) ^ 3) / 10800
  p4 t := (2040 - 7920 * (t - 1) + 5400 * (t - 1) ^ 2) / 10800
  p5 t := (-7920 + 10800 * (t - 1)) / 10800
  pAnti t := ((-13 : ℝ) * (t - 1) - 50 * (t - 1) ^ 2 / 2 - 55 * (t - 1) ^ 3 / 3 + 20 * (t - 1) ^ 4 / 4 +
    85 * (t - 1) ^ 5 / 5 - 66 * (t - 1) ^ 6 / 6 + 15 * (t - 1) ^ 7 / 7) / 10800
  hd0 t := ((((((((hasDerivAt_const t (-13 : ℝ)).sub ((sub_one_deriv t).const_mul 50)).sub (((sub_one_deriv t).pow 2).const_mul 55)).add
    (((sub_one_deriv t).pow 3).const_mul 20)).add (((sub_one_deriv t).pow 4).const_mul 85)).sub
    (((sub_one_deriv t).pow 5).const_mul 66)).add (((sub_one_deriv t).pow 6).const_mul 15)).div_const 10800).congr_deriv (by norm_num; ring)
  hd1 t := (((((((hasDerivAt_const t (-50 : ℝ)).sub ((sub_one_deriv t).const_mul 110)).add (((sub_one_deriv t).pow 2).const_mul 60)).add
    (((sub_one_deriv t).pow 3).const_mul 340)).sub (((sub_one_deriv t).pow 4).const_mul 330)).add
    (((sub_one_deriv t).pow 5).const_mul 90)).div_const 10800).congr_deriv (by norm_num; ring)
  hd2 t := ((((((hasDerivAt_const t (-110 : ℝ)).add ((sub_one_deriv t).const_mul 120)).add (((sub_one_deriv t).pow 2).const_mul 1020)).sub
    (((sub_one_deriv t).pow 3).const_mul 1320)).add (((sub_one_deriv t).pow 4).const_mul 450)).div_const 10800).congr_deriv (by norm_num; ring)
  hd3 t := (((((hasDerivAt_const t (120 : ℝ)).add ((sub_one_deriv t).const_mul 2040)).sub (((sub_one_deriv t).pow 2).const_mul 3960)).add
    (((sub_one_deriv t).pow 3).const_mul 1800)).div_const 10800).congr_deriv (by norm_num; ring)
  hd4 t := ((((hasDerivAt_const t (2040 : ℝ)).sub ((sub_one_deriv t).const_mul 7920)).add (((sub_one_deriv t).pow 2).const_mul 5400)).div_const 10800).congr_deriv (by norm_num; ring)
  hd5 t := (((hasDerivAt_const t (-7920 : ℝ)).add ((sub_one_deriv t).const_mul 10800)).div_const 10800).congr_deriv (by norm_num)
  hdA t := (((((((((sub_one_deriv t).const_mul (-13 : ℝ)).sub ((((sub_one_deriv t).pow 2).const_mul 50).div_const 2)).sub
    ((((sub_one_deriv t).pow 3).const_mul 55).div_const 3)).add ((((sub_one_deriv t).pow 4).const_mul 20).div_const 4)).add
    ((((sub_one_deriv t).pow 5).const_mul 85).div_const 5)).sub ((((sub_one_deriv t).pow 6).const_mul 66).div_const 6)).add
    ((((sub_one_deriv t).pow 7).const_mul 15).div_const 7)).div_const 10800).congr_deriv (by unfold peanoK1; norm_num; ring)

/-- Elementary nonpositivity of `peanoK0` on `[0, 1]` and `peanoK1` on `[1, 2]` over `ℝ`. -/
theorem peanoK0_and_peanoK1_nonpos :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → peanoK0 t ≤ 0) ∧ (∀ t : ℝ, 1 ≤ t → t ≤ 2 → peanoK1 t ≤ 0) := by
  refine ⟨fun t h0 h1 => ?_, fun t h1 h2 => ?_⟩
  · unfold peanoK0; rw [show 15 * t ^ 6 - 28 * t ^ 5 = t ^ 5 * (15 * t - 28) by ring]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 5) (by linarith)) (by norm_num)
  · set u : ℝ := t - 1
    have hu0 : 0 ≤ u := by linarith
    have hu1 : 0 ≤ 1 - u := by linarith
    have hnn : 0 ≤ 13 + 20 * (u * (1 - u) * (1 + u)) + 30 * (u * (1 - u) * (1 + u + u ^ 2)) +
        55 * (u ^ 2 * (1 - u) * (1 + u)) + 51 * u ^ 5 + 15 * (u ^ 5 * (1 - u)) := by
      have t1 : 0 ≤ u * (1 - u) * (1 + u) := mul_nonneg (mul_nonneg hu0 hu1) (by linarith)
      have t2 : 0 ≤ u * (1 - u) * (1 + u + u ^ 2) := mul_nonneg (mul_nonneg hu0 hu1) (by nlinarith)
      have t3 : 0 ≤ u ^ 2 * (1 - u) * (1 + u) := mul_nonneg (mul_nonneg (sq_nonneg u) hu1) (by linarith)
      have t4 : 0 ≤ u ^ 5 := pow_nonneg hu0 5; have t5 : 0 ≤ u ^ 5 * (1 - u) := mul_nonneg t4 hu1; linarith
    unfold peanoK1
    change (-13 - 50 * u - 55 * u ^ 2 + 20 * u ^ 3 + 85 * u ^ 4 - 66 * u ^ 5 + 15 * u ^ 6) / 10800 ≤ 0
    rw [show -13 - 50 * u - 55 * u ^ 2 + 20 * u ^ 3 + 85 * u ^ 4 - 66 * u ^ 5 + 15 * u ^ 6 =
      -(13 + 20 * (u * (1 - u) * (1 + u)) + 30 * (u * (1 - u) * (1 + u + u ^ 2)) +
        55 * (u ^ 2 * (1 - u) * (1 + u)) + 51 * u ^ 5 + 15 * (u ^ 5 * (1 - u))) by ring]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnn) (by norm_num)

private noncomputable def peanoAntiTerm (P : BoolePeanoPiece) (a h : ℝ) (f0 f1 f2 f3 f4 f5 : ℝ → ℝ) (x : ℝ) : ℝ :=
  h ^ 6 * P.p0 ((x - a) / h) * f5 x - h ^ 5 * P.p1 ((x - a) / h) * f4 x + h ^ 4 * P.p2 ((x - a) / h) * f3 x -
  h ^ 3 * P.p3 ((x - a) / h) * f2 x + h ^ 2 * P.p4 ((x - a) / h) * f1 x - h * P.p5 ((x - a) / h) * f0 x

private lemma peano_subinterval_ibp_and_bound (P : BoolePeanoPiece) {a h M6 : ℝ} (u0 u1 : ℝ)
    (hh : 0 < h) (hu0 : 0 ≤ u0) (hu01 : u0 ≤ u1) (hu1 : u1 ≤ 4)
    (hnonpos : ∀ t ∈ Set.Icc u0 u1, P.p0 t ≤ 0) {f0 f1 f2 f3 f4 f5 f6 : ℝ → ℝ}
    (hf0 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f0 (f1 x) x) (hf1 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f2 (f3 x) x) (hf3 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f3 (f4 x) x)
    (hf4 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f4 (f5 x) x) (hf5 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f5 (f6 x) x)
    (hf6 : ContinuousOn f6 (Set.Icc a (a + 4 * h))) (hM : ∀ x ∈ Set.Icc a (a + 4 * h), |f6 x| ≤ M6) :
    ((∫ x in (a + u0 * h)..(a + u1 * h), h ^ 6 * P.p0 ((x - a) / h) * f6 x) - (∫ x in (a + u0 * h)..(a + u1 * h), f0 x) =
      peanoAntiTerm P a h f0 f1 f2 f3 f4 f5 (a + u1 * h) - peanoAntiTerm P a h f0 f1 f2 f3 f4 f5 (a + u0 * h)) ∧
    -(h ^ 7 * M6 * (P.pAnti u0 - P.pAnti u1)) ≤ ∫ x in (a + u0 * h)..(a + u1 * h), h ^ 6 * P.p0 ((x - a) / h) * f6 x ∧
    ∫ x in (a + u0 * h)..(a + u1 * h), h ^ 6 * P.p0 ((x - a) / h) * f6 x ≤ h ^ 7 * M6 * (P.pAnti u0 - P.pAnti u1) := by
  set c := a + u0 * h; set d := a + u1 * h; have hcd : c ≤ d := by dsimp only [c, d]; nlinarith
  have hsub : Set.Icc c d ⊆ Set.Icc a (a + 4 * h) := fun x hx => ⟨by dsimp only [c] at hx; nlinarith [hx.1], by dsimp only [d] at hx; nlinarith [hx.2]⟩
  have hcomp_cont : Continuous (fun x : ℝ => h ^ 6 * P.p0 ((x - a) / h)) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr fun t => (P.hd0 t).continuousAt).comp ((continuous_id.sub continuous_const).div_const h))
  have hint_f : IntervalIntegrable (fun x : ℝ => h ^ 6 * P.p0 ((x - a) / h) * f6 x) volume c d :=
    (hcomp_cont.continuousOn.mul (hf6.mono hsub)).intervalIntegrable_of_Icc hcd
  have hcont_f0 : ContinuousOn f0 (Set.Icc c d) := fun x hx => (hf0 x (hsub hx)).continuousAt.continuousWithinAt
  have hint_f0 : IntervalIntegrable f0 volume c d := hcont_f0.intervalIntegrable_of_Icc hcd
  have hibp : (∫ x in c..d, h ^ 6 * P.p0 ((x - a) / h) * f6 x) - (∫ x in c..d, f0 x) =
      peanoAntiTerm P a h f0 f1 f2 f3 f4 f5 d - peanoAntiTerm P a h f0 f1 f2 f3 f4 f5 c := by
    have hd : ∀ x ∈ Set.uIcc c d, HasDerivAt (peanoAntiTerm P a h f0 f1 f2 f3 f4 f5) (h ^ 6 * P.p0 ((x - a) / h) * f6 x - f0 x) x := by
      intro x hx; rw [Set.uIcc_of_le hcd] at hx; have hxm := hsub hx
      have hu : HasDerivAt (fun y : ℝ => (y - a) / h) (1 / h) x := ((hasDerivAt_id x).sub_const a).div_const h
      refine (((((((((P.hd0 _).comp x hu).const_mul (h ^ 6)).mul (hf5 x hxm)).sub ((((P.hd1 _).comp x hu).const_mul (h ^ 5)).mul (hf4 x hxm))).add
        ((((P.hd2 _).comp x hu).const_mul (h ^ 4)).mul (hf3 x hxm))).sub ((((P.hd3 _).comp x hu).const_mul (h ^ 3)).mul (hf2 x hxm))).add
        ((((P.hd4 _).comp x hu).const_mul (h ^ 2)).mul (hf1 x hxm))).sub ((((P.hd5 _).comp x hu).const_mul h).mul (hf0 x hxm))).congr_deriv ?_
      dsimp only [Function.comp_apply]; field_simp [hh.ne']; ring
    rw [← intervalIntegral.integral_sub hint_f hint_f0]; exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_f.sub hint_f0)
  have hint_lo : IntervalIntegrable (fun x : ℝ => h ^ 6 * P.p0 ((x - a) / h) * M6) volume c d := (hcomp_cont.mul continuous_const).intervalIntegrable c d
  have hint_up : IntervalIntegrable (fun x : ℝ => -(h ^ 6 * P.p0 ((x - a) / h) * M6)) volume c d := ((hcomp_cont.mul continuous_const).neg).intervalIntegrable c d
  have hval_up : ∫ x in c..d, -(h ^ 6 * P.p0 ((x - a) / h) * M6) = h ^ 7 * M6 * (P.pAnti u0 - P.pAnti u1) := by
    have hd : ∀ x ∈ Set.uIcc c d, HasDerivAt (fun y : ℝ => (-(h ^ 7 * M6)) * P.pAnti ((y - a) / h)) (-(h ^ 6 * P.p0 ((x - a) / h) * M6)) x := fun x _ => by
      have hu : HasDerivAt (fun y : ℝ => (y - a) / h) (1 / h) x := ((hasDerivAt_id x).sub_const a).div_const h
      refine (((P.hdA _).comp x hu).const_mul (-(h ^ 7 * M6))).congr_deriv ?_; field_simp [hh.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_up,
      show (c - a) / h = u0 by dsimp only [c]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne'],
      show (d - a) / h = u1 by dsimp only [d]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne']]; ring
  have hval_lo : ∫ x in c..d, h ^ 6 * P.p0 ((x - a) / h) * M6 = -(h ^ 7 * M6 * (P.pAnti u0 - P.pAnti u1)) := by
    rw [show (fun x : ℝ => h ^ 6 * P.p0 ((x - a) / h) * M6) = fun x : ℝ => -(-(h ^ 6 * P.p0 ((x - a) / h) * M6)) by funext x; ring,
      intervalIntegral.integral_neg, hval_up]
  have hpt : ∀ x ∈ Set.Icc c d, h ^ 6 * P.p0 ((x - a) / h) * M6 ≤ h ^ 6 * P.p0 ((x - a) / h) * f6 x ∧
      h ^ 6 * P.p0 ((x - a) / h) * f6 x ≤ -(h ^ 6 * P.p0 ((x - a) / h) * M6) := fun x hx => by
    have hxu : (x - a) / h ∈ Set.Icc u0 u1 := ⟨(le_div_iff₀ hh).mpr (by dsimp only [c] at hx; linarith [hx.1]), (div_le_iff₀ hh).mpr (by dsimp only [d] at hx; linarith [hx.2])⟩
    have hkp : h ^ 6 * P.p0 ((x - a) / h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hh.le 6) (hnonpos _ hxu)
    obtain ⟨hMlo, hMhi⟩ := abs_le.mp (hM x (hsub hx))
    exact ⟨mul_le_mul_of_nonpos_left hMhi hkp, by have h1 := mul_le_mul_of_nonpos_left hMlo hkp; rwa [mul_neg] at h1⟩
  exact ⟨hibp, hval_lo ▸ intervalIntegral.integral_mono_on hcd hint_lo hint_f fun x hx => (hpt x hx).1,
    hval_up ▸ intervalIntegral.integral_mono_on hcd hint_f hint_up fun x hx => (hpt x hx).2⟩

/-- **Continuous Boole–Peano Exact Integral Remainder & `(8/945) h^7 M_6` Error Bound (`45-M2b`):** -/
theorem boole_panel_c6_peano_and_cauchy_transfer {a h M6 : ℝ} (hh : 0 < h)
    {f0 f1 f2 f3 f4 f5 f6 : ℝ → ℝ}
    (hf0 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f0 (f1 x) x) (hf1 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f2 (f3 x) x) (hf3 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f3 (f4 x) x)
    (hf4 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f4 (f5 x) x) (hf5 : ∀ x ∈ Set.Icc a (a + 4 * h), HasDerivAt f5 (f6 x) x)
    (hf6 : ContinuousOn f6 (Set.Icc a (a + 4 * h))) (hM : ∀ x ∈ Set.Icc a (a + 4 * h), |f6 x| ≤ M6) :
    (∫ x in a..(a + 4 * h), f0 x) - boolePanel f0 a h =
      (∫ x in a..(a + h), h ^ 6 * peanoK0 ((x - a) / h) * f6 x) + (∫ x in (a + h)..(a + 2 * h), h ^ 6 * peanoK1 ((x - a) / h) * f6 x) +
      (∫ x in (a + 2 * h)..(a + 3 * h), h ^ 6 * peanoK1 (4 - (x - a) / h) * f6 x) + (∫ x in (a + 3 * h)..(a + 4 * h), h ^ 6 * peanoK0 (4 - (x - a) / h) * f6 x) ∧
    |(∫ x in a..(a + 4 * h), f0 x) - boolePanel f0 a h| ≤ (8 / 945 : ℝ) * h ^ 7 * M6 ∧
    (∀ M_disk : ℝ, M6 = ((720 : ℝ) * 2 ^ 6) * M_disk →
      |(∫ x in a..(a + 4 * h), f0 x) - boolePanel f0 a h| ≤ (8192 / 21 : ℝ) * h ^ 7 * M_disk) := by
  have hP0 := peano_subinterval_ibp_and_bound peanoPiece0 0 1 hh (by norm_num) (by norm_num) (by norm_num) (fun t ht => peanoK0_and_peanoK1_nonpos.1 t ht.1 ht.2) hf0 hf1 hf2 hf3 hf4 hf5 hf6 hM
  have hP1 := peano_subinterval_ibp_and_bound peanoPiece1 1 2 hh (by norm_num) (by norm_num) (by norm_num) (fun t ht => peanoK0_and_peanoK1_nonpos.2 t ht.1 ht.2) hf0 hf1 hf2 hf3 hf4 hf5 hf6 hM
  have hP2 := peano_subinterval_ibp_and_bound peanoPiece1.reflect4 2 3 hh (by norm_num) (by norm_num) (by norm_num) (fun t ht => by dsimp only [BoolePeanoPiece.reflect4, peanoPiece1]; exact peanoK0_and_peanoK1_nonpos.2 (4 - t) (by linarith [ht.2]) (by linarith [ht.1])) hf0 hf1 hf2 hf3 hf4 hf5 hf6 hM
  have hP3 := peano_subinterval_ibp_and_bound peanoPiece0.reflect4 3 4 hh (by norm_num) (by norm_num) (by norm_num) (fun t ht => by dsimp only [BoolePeanoPiece.reflect4, peanoPiece0]; exact peanoK0_and_peanoK1_nonpos.1 (4 - t) (by linarith [ht.2]) (by linarith [ht.1])) hf0 hf1 hf2 hf3 hf4 hf5 hf6 hM
  simp only [zero_mul, add_zero, one_mul] at hP0 hP1
  have hf0_cont : ContinuousOn f0 (Set.Icc a (a + 4 * h)) := fun x hx => (hf0 x hx).continuousAt.continuousWithinAt
  have hfi : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 4 → IntervalIntegrable f0 volume (a + u * h) (a + v * h) := fun u v hu huv hv =>
    (hf0_cont.mono fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩).intervalIntegrable_of_Icc (by nlinarith)
  have hsplit_f0 : ∫ x in a..(a + 4 * h), f0 x = (∫ x in a..(a + h), f0 x) + (∫ x in (a + h)..(a + 2 * h), f0 x) +
      (∫ x in (a + 2 * h)..(a + 3 * h), f0 x) + (∫ x in (a + 3 * h)..(a + 4 * h), f0 x) := by
    have h01 := intervalIntegral.integral_add_adjacent_intervals (hfi 0 1 (by norm_num) (by norm_num) (by norm_num)) (hfi 1 2 (by norm_num) (by norm_num) (by norm_num))
    have h02 := intervalIntegral.integral_add_adjacent_intervals (hfi 0 2 (by norm_num) (by norm_num) (by norm_num)) (hfi 2 3 (by norm_num) (by norm_num) (by norm_num))
    have h03 := intervalIntegral.integral_add_adjacent_intervals (hfi 0 3 (by norm_num) (by norm_num) (by norm_num)) (hfi 3 4 (by norm_num) (by norm_num) (by norm_num))
    simp only [zero_mul, add_zero, one_mul] at h01 h02 h03; linarith
  have htele : (peanoAntiTerm peanoPiece0 a h f0 f1 f2 f3 f4 f5 (a + h) - peanoAntiTerm peanoPiece0 a h f0 f1 f2 f3 f4 f5 a) +
      (peanoAntiTerm peanoPiece1 a h f0 f1 f2 f3 f4 f5 (a + 2 * h) - peanoAntiTerm peanoPiece1 a h f0 f1 f2 f3 f4 f5 (a + h)) +
      (peanoAntiTerm peanoPiece1.reflect4 a h f0 f1 f2 f3 f4 f5 (a + 3 * h) - peanoAntiTerm peanoPiece1.reflect4 a h f0 f1 f2 f3 f4 f5 (a + 2 * h)) +
      (peanoAntiTerm peanoPiece0.reflect4 a h f0 f1 f2 f3 f4 f5 (a + 4 * h) - peanoAntiTerm peanoPiece0.reflect4 a h f0 f1 f2 f3 f4 f5 (a + 3 * h)) =
      -boolePanel f0 a h := by
    have hu : ∀ k : ℝ, (a + k * h - a) / h = k := fun k => by rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne']
    have hu0 : (a - a) / h = 0 := by rw [sub_self, zero_div]
    have hu1 : (a + h - a) / h = 1 := by rw [add_sub_cancel_left, div_self hh.ne']
    have h00 : peanoPiece0.p0 0 = 0 ∧ peanoPiece0.p1 0 = 0 ∧ peanoPiece0.p2 0 = 0 ∧ peanoPiece0.p3 0 = 0 ∧ peanoPiece0.p4 0 = 0 ∧ peanoPiece0.p5 0 = -14 / 45 := by
      dsimp only [peanoPiece0, peanoK0]; norm_num
    have h01 : peanoPiece0.p0 1 = -13 / 10800 ∧ peanoPiece0.p1 1 = -50 / 10800 ∧ peanoPiece0.p2 1 = -110 / 10800 ∧
        peanoPiece0.p3 1 = 120 / 10800 ∧ peanoPiece0.p4 1 = 2040 / 10800 ∧ peanoPiece0.p5 1 = 7440 / 10800 := by
      dsimp only [peanoPiece0, peanoK0]; norm_num
    have h11 : peanoPiece1.p0 1 = -13 / 10800 ∧ peanoPiece1.p1 1 = -50 / 10800 ∧ peanoPiece1.p2 1 = -110 / 10800 ∧
        peanoPiece1.p3 1 = 120 / 10800 ∧ peanoPiece1.p4 1 = 2040 / 10800 ∧ peanoPiece1.p5 1 = -7920 / 10800 := by
      dsimp only [peanoPiece1, peanoK1]; norm_num
    have h12 : peanoPiece1.p0 2 = -64 / 10800 ∧ peanoPiece1.p1 2 = 0 ∧ peanoPiece1.p2 2 = 160 / 10800 ∧
        peanoPiece1.p3 2 = 0 ∧ peanoPiece1.p4 2 = -480 / 10800 ∧ peanoPiece1.p5 2 = 2880 / 10800 := by
      dsimp only [peanoPiece1, peanoK1]; norm_num
    have hr12 : peanoPiece1.reflect4.p0 2 = peanoPiece1.p0 2 ∧ peanoPiece1.reflect4.p1 2 = -peanoPiece1.p1 2 ∧
        peanoPiece1.reflect4.p2 2 = peanoPiece1.p2 2 ∧ peanoPiece1.reflect4.p3 2 = -peanoPiece1.p3 2 ∧
        peanoPiece1.reflect4.p4 2 = peanoPiece1.p4 2 ∧ peanoPiece1.reflect4.p5 2 = -peanoPiece1.p5 2 := by
      dsimp only [BoolePeanoPiece.reflect4]; norm_num
    have hr13 : peanoPiece1.reflect4.p0 3 = peanoPiece1.p0 1 ∧ peanoPiece1.reflect4.p1 3 = -peanoPiece1.p1 1 ∧
        peanoPiece1.reflect4.p2 3 = peanoPiece1.p2 1 ∧ peanoPiece1.reflect4.p3 3 = -peanoPiece1.p3 1 ∧
        peanoPiece1.reflect4.p4 3 = peanoPiece1.p4 1 ∧ peanoPiece1.reflect4.p5 3 = -peanoPiece1.p5 1 := by
      dsimp only [BoolePeanoPiece.reflect4]; norm_num
    have hr03 : peanoPiece0.reflect4.p0 3 = peanoPiece0.p0 1 ∧ peanoPiece0.reflect4.p1 3 = -peanoPiece0.p1 1 ∧
        peanoPiece0.reflect4.p2 3 = peanoPiece0.p2 1 ∧ peanoPiece0.reflect4.p3 3 = -peanoPiece0.p3 1 ∧
        peanoPiece0.reflect4.p4 3 = peanoPiece0.p4 1 ∧ peanoPiece0.reflect4.p5 3 = -peanoPiece0.p5 1 := by
      dsimp only [BoolePeanoPiece.reflect4]; norm_num
    have hr04 : peanoPiece0.reflect4.p0 4 = peanoPiece0.p0 0 ∧ peanoPiece0.reflect4.p1 4 = -peanoPiece0.p1 0 ∧
        peanoPiece0.reflect4.p2 4 = peanoPiece0.p2 0 ∧ peanoPiece0.reflect4.p3 4 = -peanoPiece0.p3 0 ∧
        peanoPiece0.reflect4.p4 4 = peanoPiece0.p4 0 ∧ peanoPiece0.reflect4.p5 4 = -peanoPiece0.p5 0 := by
      dsimp only [BoolePeanoPiece.reflect4]; norm_num
    unfold peanoAntiTerm boolePanel
    rw [hu0, hu1, hu 2, hu 3, hu 4, hr12.1, hr12.2.1, hr12.2.2.1, hr12.2.2.2.1, hr12.2.2.2.2.1, hr12.2.2.2.2.2,
      hr13.1, hr13.2.1, hr13.2.2.1, hr13.2.2.2.1, hr13.2.2.2.2.1, hr13.2.2.2.2.2,
      hr03.1, hr03.2.1, hr03.2.2.1, hr03.2.2.2.1, hr03.2.2.2.2.1, hr03.2.2.2.2.2,
      hr04.1, hr04.2.1, hr04.2.2.1, hr04.2.2.2.1, hr04.2.2.2.2.1, hr04.2.2.2.2.2,
      h00.1, h00.2.1, h00.2.2.1, h00.2.2.2.1, h00.2.2.2.2.1, h00.2.2.2.2.2,
      h01.1, h01.2.1, h01.2.2.1, h01.2.2.2.1, h01.2.2.2.2.1, h01.2.2.2.2.2,
      h11.1, h11.2.1, h11.2.2.1, h11.2.2.2.1, h11.2.2.2.2.1, h11.2.2.2.2.2,
      h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2.1, h12.2.2.2.2.2]
    ring
  have hrem_p : (∫ x in a..(a + 4 * h), f0 x) - boolePanel f0 a h =
      (∫ x in a..(a + h), h ^ 6 * peanoPiece0.p0 ((x - a) / h) * f6 x) + (∫ x in (a + h)..(a + 2 * h), h ^ 6 * peanoPiece1.p0 ((x - a) / h) * f6 x) +
      (∫ x in (a + 2 * h)..(a + 3 * h), h ^ 6 * peanoPiece1.reflect4.p0 ((x - a) / h) * f6 x) + (∫ x in (a + 3 * h)..(a + 4 * h), h ^ 6 * peanoPiece0.reflect4.p0 ((x - a) / h) * f6 x) := by
    linarith [hP0.1, hP1.1, hP2.1, hP3.1, hsplit_f0, htele]
  have hmass_sum : (peanoPiece0.pAnti 0 - peanoPiece0.pAnti 1) + (peanoPiece1.pAnti 1 - peanoPiece1.pAnti 2) +
      (peanoPiece1.reflect4.pAnti 2 - peanoPiece1.reflect4.pAnti 3) + (peanoPiece0.reflect4.pAnti 3 - peanoPiece0.reflect4.pAnti 4) = 8 / 945 := by
    have hq_real : (2 : ℝ) / 10800 * (15 / 7 - 28 / 6 - 13 - 50 / 2 - 55 / 3 + 20 / 4 + 85 / 5 - 66 / 6 + 15 / 7) = -8 / 945 := by
      have h := congrArg (Rat.cast (K := ℝ)) boole_kernel_mass; push_cast at h; exact h
    have ha00 : peanoPiece0.pAnti 0 = 0 := by dsimp only [peanoPiece0]; norm_num
    have ha01 : peanoPiece0.pAnti 1 = (15 / 7 - 28 / 6) / 10800 := by dsimp only [peanoPiece0]; norm_num
    have ha11 : peanoPiece1.pAnti 1 = 0 := by dsimp only [peanoPiece1]; norm_num
    have ha12 : peanoPiece1.pAnti 2 = (-13 - 50 / 2 - 55 / 3 + 20 / 4 + 85 / 5 - 66 / 6 + 15 / 7) / 10800 := by dsimp only [peanoPiece1]; norm_num
    have har12 : peanoPiece1.reflect4.pAnti 2 = -peanoPiece1.pAnti 2 := by dsimp only [BoolePeanoPiece.reflect4]; norm_num
    have har13 : peanoPiece1.reflect4.pAnti 3 = -peanoPiece1.pAnti 1 := by dsimp only [BoolePeanoPiece.reflect4]; norm_num
    have har03 : peanoPiece0.reflect4.pAnti 3 = -peanoPiece0.pAnti 1 := by dsimp only [BoolePeanoPiece.reflect4]; norm_num
    have har04 : peanoPiece0.reflect4.pAnti 4 = -peanoPiece0.pAnti 0 := by dsimp only [BoolePeanoPiece.reflect4]; norm_num
    rw [har12, har13, har03, har04, ha00, ha01, ha11, ha12]
    linarith [hq_real]
  have htot_eq : h ^ 7 * M6 * (peanoPiece0.pAnti 0 - peanoPiece0.pAnti 1) + h ^ 7 * M6 * (peanoPiece1.pAnti 1 - peanoPiece1.pAnti 2) +
      h ^ 7 * M6 * (peanoPiece1.reflect4.pAnti 2 - peanoPiece1.reflect4.pAnti 3) + h ^ 7 * M6 * (peanoPiece0.reflect4.pAnti 3 - peanoPiece0.reflect4.pAnti 4) = (8 / 945 : ℝ) * h ^ 7 * M6 := by
    calc _ = h ^ 7 * M6 * ((peanoPiece0.pAnti 0 - peanoPiece0.pAnti 1) + (peanoPiece1.pAnti 1 - peanoPiece1.pAnti 2) +
              (peanoPiece1.reflect4.pAnti 2 - peanoPiece1.reflect4.pAnti 3) + (peanoPiece0.reflect4.pAnti 3 - peanoPiece0.reflect4.pAnti 4)) := by ring
      _ = (8 / 945 : ℝ) * h ^ 7 * M6 := by rw [hmass_sum]; ring
  have hbound : |(∫ x in a..(a + 4 * h), f0 x) - boolePanel f0 a h| ≤ (8 / 945 : ℝ) * h ^ 7 * M6 := by
    rw [hrem_p, abs_le]; exact ⟨by linarith [hP0.2.1, hP1.2.1, hP2.2.1, hP3.2.1, htot_eq], by linarith [hP0.2.2, hP1.2.2, hP2.2.2, hP3.2.2, htot_eq]⟩
  refine ⟨hrem_p, hbound, fun M_disk hMd => ?_⟩
  have hcauchy : (720 : ℝ) * 2 ^ 6 = 46080 := by exact_mod_cast cauchy_half_factor
  rw [hMd, hcauchy, show (8 / 945 : ℝ) * h ^ 7 * (46080 * M_disk) = (8192 / 21 : ℝ) * h ^ 7 * M_disk by ring] at hbound; exact hbound

-- SECTION 3: `#085` NORMALIZED DEFECT PENCIL, `k`-DILATION & `R` RECOVERY (`47-M3`)

noncomputable def pencilScaleR (s : ℂ) : ℝ := 1 / Complex.normSq s
noncomputable def circleDefect085 (r : ℝ) (u : ℂ) : ℝ := Complex.normSq (u - (1 - (r : ℂ))) - r ^ 2
noncomputable def outerDefect085 (u : ℂ) : ℝ := -circleDefect085 1 u
noncomputable def innerDefect085 (u : ℂ) : ℝ := circleDefect085 (1 / 2) u

theorem pencilScaleR_eq_normSq_one_sub_u085 (s : ℂ) :
    pencilScaleR s = Complex.normSq (1 - u085 s) ∧ pencilScaleR s = 1 / (s.re ^ 2 + s.im ^ 2) :=
  ⟨by rw [show 1 - u085 s = 1 / s by unfold u085; ring, map_div₀, map_one]; rfl,
   by unfold pencilScaleR; rw [Complex.normSq_apply]; ring⟩

theorem circleDefect085_u085_eq (r : ℝ) {s : ℂ} (hs : s ≠ 0) :
    circleDefect085 r (u085 s) = (1 - 2 * r * s.re) * pencilScaleR s := by
  have hu : u085 s = -mobiusUnitInversion s := (@mobiusUnitDiskU_neg_and_absorber_eq s 0).1 hs
  unfold circleDefect085 pencilScaleR
  rw [show u085 s - (1 - (r : ℂ)) = -(mobiusUnitInversion s - ((r : ℂ) - 1)) by rw [hu]; ring,
    Complex.normSq_neg, mobiusUnitInversion_kRoot_normSq_sub r hs]; ring

theorem outer_inner_defect085_and_height_invariant_ratio {s : ℂ} (hs : s ≠ 0) :
    outerDefect085 (u085 s) = (2 * s.re - 1) * pencilScaleR s ∧ innerDefect085 (u085 s) = (1 - s.re) * pencilScaleR s ∧
    outerDefect085 (u085 s) + 2 * innerDefect085 (u085 s) = pencilScaleR s ∧
    outerDefect085 (u085 s) / (outerDefect085 (u085 s) + 2 * innerDefect085 (u085 s)) = 2 * s.re - 1 := by
  have hDo : outerDefect085 (u085 s) = (2 * s.re - 1) * pencilScaleR s := by unfold outerDefect085; rw [circleDefect085_u085_eq 1 hs]; ring
  have hDi : innerDefect085 (u085 s) = (1 - s.re) * pencilScaleR s := by unfold innerDefect085; rw [circleDefect085_u085_eq (1 / 2) hs]; ring
  have hsum : outerDefect085 (u085 s) + 2 * innerDefect085 (u085 s) = pencilScaleR s := by rw [hDo, hDi]; ring
  have hR_ne : pencilScaleR s ≠ 0 := by unfold pencilScaleR; exact div_ne_zero one_ne_zero (Complex.normSq_pos.mpr hs).ne'
  exact ⟨hDo, hDi, hsum, by rw [hsum, hDo, mul_div_cancel_right₀ _ hR_ne]⟩

theorem circleDefect085_k_dilation_and_two_radius_recovery {s : ℂ} (hs : s ≠ 0) :
    (∀ r k : ℝ, k ≠ 0 → k ^ 2 * circleDefect085 (r / k) (u085 ((k : ℂ) * s)) = circleDefect085 r (u085 s)) ∧
    (∀ r₁ r₂ : ℝ, r₂ * circleDefect085 r₁ (u085 s) - r₁ * circleDefect085 r₂ (u085 s) = (r₂ - r₁) * pencilScaleR s) ∧
    (∀ r₁ r₂ : ℝ, r₁ ≠ r₂ → (r₂ * circleDefect085 r₁ (u085 s) - r₁ * circleDefect085 r₂ (u085 s)) / (r₂ - r₁) = pencilScaleR s) := by
  refine ⟨fun r k hk => ?_, fun r₁ r₂ => by rw [circleDefect085_u085_eq r₁ hs, circleDefect085_u085_eq r₂ hs]; ring, fun r₁ r₂ hne => ?_⟩
  · have hks : (k : ℂ) * s ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) hs
    rw [circleDefect085_u085_eq (r / k) hks, circleDefect085_u085_eq r hs]; unfold pencilScaleR
    rw [show ((k : ℂ) * s).re = k * s.re by simp, show Complex.normSq ((k : ℂ) * s) = k ^ 2 * Complex.normSq s by rw [map_mul, Complex.normSq_ofReal, sq]]
    have hns0 : Complex.normSq s ≠ 0 := (Complex.normSq_pos.mpr hs).ne'; field_simp [hk, hns0]
  · rw [circleDefect085_u085_eq r₁ hs, circleDefect085_u085_eq r₂ hs]
    rw [show r₂ * ((1 - 2 * r₁ * s.re) * pencilScaleR s) - r₁ * ((1 - 2 * r₂ * s.re) * pencilScaleR s) =
      (r₂ - r₁) * pencilScaleR s by ring, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne.symm)]

-- SECTION 4: `SL(2, ℝ)` BELTRAMI FACTORIZATION, SCHUR AGGREGATE & `C34-G9` (`47-M3`)

def beltramiShearL (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; c, 1]
noncomputable def beltramiDiagSL2 (y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![y⁻¹, 0; 0, y]
noncomputable def beltramiShearMat (t y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![y⁻¹, -2 * t / y; -2 * t / y, y + 4 * t ^ 2 / y]

private lemma beltramiShearMat_entries (t y : ℝ) :
    beltramiShearMat t y 0 0 = y⁻¹ ∧ beltramiShearMat t y 0 1 = -2 * t / y ∧
    beltramiShearMat t y 1 0 = -2 * t / y ∧ beltramiShearMat t y 1 1 = y + 4 * t ^ 2 / y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [beltramiShearMat]

theorem beltramiShearMat_sl2_factorization_and_det {t y : ℝ} (hy : y ≠ 0) :
    beltramiShearMat t y = beltramiShearL (-2 * t) * beltramiDiagSL2 y * (beltramiShearL (-2 * t))ᵀ ∧
    (beltramiShearL (-2 * t)).det = 1 ∧ (beltramiDiagSL2 y).det = 1 ∧ (beltramiShearMat t y).det = 1 ∧
    ∀ v : Fin 2 → ℝ, v ⬝ᵥ (beltramiShearMat t y *ᵥ v) = (v 0 - 2 * t * v 1) ^ 2 / y + y * v 1 ^ 2 := by
  refine ⟨?_, by rw [Matrix.det_fin_two]; simp [beltramiShearL],
    by rw [Matrix.det_fin_two]; simp [beltramiDiagSL2, inv_mul_cancel₀ hy],
    by rw [Matrix.det_fin_two]; simp [beltramiShearMat]; field_simp [hy]; ring, fun v => ?_⟩
  · apply Matrix.ext
    refine forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_)
    · simp [beltramiShearMat, beltramiShearL, beltramiDiagSL2, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [beltramiShearMat, beltramiShearL, beltramiDiagSL2, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hy]
    · simp [beltramiShearMat, beltramiShearL, beltramiDiagSL2, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hy]
    · simp [beltramiShearMat, beltramiShearL, beltramiDiagSL2, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hy]; ring
  · obtain ⟨h00, h01, h10, h11⟩ := beltramiShearMat_entries t y
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]; field_simp [hy]; ring

theorem beltramiTensor_u085_eq_sl2_factorization {s : ℂ} (hs : 1 / 2 < s.re) :
    let y : ℝ := 2 * s.re - 1
    0 < y ∧ beltramiTensor (u085 s) = beltramiShearMat s.im y ∧
    beltramiTensor (u085 s) = beltramiShearL (-2 * s.im) * beltramiDiagSL2 y * (beltramiShearL (-2 * s.im))ᵀ ∧
    (beltramiTensor (u085 s)).det = 1 := by
  dsimp only; set y : ℝ := 2 * s.re - 1; have hy : 0 < y := by dsimp only [y]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
  have hns_ne : Complex.normSq s ≠ 0 := (Complex.normSq_pos.mpr hs0).ne'
  have h1m_u : 1 - Complex.normSq (u085 s) = y / Complex.normSq s := by
    have hDo := (outer_inner_defect085_and_height_invariant_ratio hs0).1
    unfold outerDefect085 circleDefect085 pencilScaleR at hDo
    simp only [Complex.ofReal_one, sub_self, sub_zero, one_pow] at hDo
    rw [show (2 * s.re - 1) * (1 / Complex.normSq s) = y / Complex.normSq s by dsimp only [y]; ring] at hDo; linarith
  have h1mu_ns : Complex.normSq (1 - u085 s) = 1 / Complex.normSq s := (pencilScaleR_eq_normSq_one_sub_u085 s).1.symm
  have h1pu_ns : Complex.normSq (1 + u085 s) = (y ^ 2 + 4 * s.im ^ 2) / Complex.normSq s := by
    rw [show 1 + u085 s = (2 * s - 1) / s by unfold u085; field_simp [hs0]; ring,
      map_div₀, Complex.normSq_apply (2 * s - 1), show (2 * s - 1).re = y by dsimp only [y]; simp,
      show (2 * s - 1).im = 2 * s.im by simp]; ring
  have hu_im : (u085 s).im = s.im / Complex.normSq s := by unfold u085; rw [Complex.sub_im, Complex.one_im, one_div, Complex.inv_im]; ring
  have hmat : beltramiTensor (u085 s) = beltramiShearMat s.im y := by
    apply Matrix.ext; refine forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_) <;>
      simp [beltramiTensor, beltramiShearMat, h1m_u, h1mu_ns, h1pu_ns, hu_im] <;> field_simp [hy.ne', hns_ne]
  have hfac := beltramiShearMat_sl2_factorization_and_det (t := s.im) hy.ne'
  exact ⟨hy, hmat, hmat.trans hfac.1, hmat ▸ hfac.2.2.2.1⟩

/-- **Positive-Definite Weighted Beltrami Aggregate Schur Determinant `S·P + 4(S·V - M^2) > 0` (`47-M3`):** -/
theorem beltramiShear_weighted_schur_det_pos {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (w t h : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) (hh : ∀ i ∈ S, 0 < h i) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ∑ i ∈ S, w i • beltramiShearMat (t i) (h i)
    let S_acc : ℝ := ∑ i ∈ S, w i / h i; let P_acc : ℝ := ∑ i ∈ S, w i * h i
    let M_acc : ℝ := ∑ i ∈ S, (w i / h i) * t i; let V_acc : ℝ := ∑ i ∈ S, (w i / h i) * (t i) ^ 2
    A.det = S_acc * P_acc + 4 * (S_acc * V_acc - M_acc ^ 2) ∧ 0 ≤ S_acc * V_acc - M_acc ^ 2 ∧
    0 < A.det ∧ ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v) := by
  dsimp only
  set A := ∑ i ∈ S, w i • beltramiShearMat (t i) (h i); set S_acc := ∑ i ∈ S, w i / h i
  set P_acc := ∑ i ∈ S, w i * h i; set M_acc := ∑ i ∈ S, (w i / h i) * t i; set V_acc := ∑ i ∈ S, (w i / h i) * (t i) ^ 2
  have hA00 : A 0 0 = S_acc := by dsimp only [A]; rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun i _ => by simp [beltramiShearMat, div_eq_mul_inv]
  have hA01 : A 0 1 = -2 * M_acc := by dsimp only [A]; rw [Matrix.sum_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [beltramiShearMat]; ring
  have hA10 : A 1 0 = -2 * M_acc := by dsimp only [A]; rw [Matrix.sum_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [beltramiShearMat]; ring
  have hA11 : A 1 1 = P_acc + 4 * V_acc := by dsimp only [A]; rw [Matrix.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [beltramiShearMat]; ring
  have hdet : A.det = S_acc * P_acc + 4 * (S_acc * V_acc - M_acc ^ 2) := by rw [Matrix.det_fin_two, hA00, hA01, hA10, hA11]; ring
  have hcs : 0 ≤ S_acc * V_acc - M_acc ^ 2 := by
    have hdouble : ∑ i ∈ S, ∑ j ∈ S, (w i / h i) * (w j / h j) * (t i - t j) ^ 2 = 2 * (S_acc * V_acc - M_acc ^ 2) := by
      have hexp : ∀ i ∈ S, ∑ j ∈ S, (w i / h i) * (w j / h j) * (t i - t j) ^ 2 =
          (w i / h i) * (t i) ^ 2 * S_acc - 2 * ((w i / h i) * t i) * M_acc + (w i / h i) * V_acc := fun i _ => by
        rw [Finset.sum_congr rfl fun j _ => show (w i / h i) * (w j / h j) * (t i - t j) ^ 2 =
          (w i / h i) * (t i) ^ 2 * (w j / h j) - 2 * ((w i / h i) * t i) * ((w j / h j) * t j) + (w i / h i) * ((w j / h j) * (t j) ^ 2) by ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (w i / h i) * (w j / h j) * (t i - t j) ^ 2 :=
      Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => mul_nonneg (mul_nonneg (div_pos (hw i hi) (hh i hi)).le (div_pos (hw j hj) (hh j hj)).le) (sq_nonneg _)
    linarith
  obtain ⟨i₀, hi₀⟩ := hS
  have hS_pos : 0 < S_acc := lt_of_lt_of_le (div_pos (hw i₀ hi₀) (hh i₀ hi₀)) (Finset.single_le_sum (fun i hi => (div_pos (hw i hi) (hh i hi)).le) hi₀)
  have hP_pos : 0 < P_acc := lt_of_lt_of_le (mul_pos (hw i₀ hi₀) (hh i₀ hi₀)) (Finset.single_le_sum (fun i hi => (mul_pos (hw i hi) (hh i hi)).le) hi₀)
  refine ⟨hdet, hcs, by rw [hdet]; nlinarith [mul_pos hS_pos hP_pos], fun v hv => ?_⟩
  have hquad : v ⬝ᵥ (A *ᵥ v) = ∑ i ∈ S, w i * ((v 0 - 2 * t i * v 1) ^ 2 / h i + h i * v 1 ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hA00, hA01, hA10, hA11]
    rw [Finset.sum_congr rfl fun i _ => show w i * ((v 0 - 2 * t i * v 1) ^ 2 / h i + h i * v 1 ^ 2) =
      v 0 ^ 2 * (w i / h i) - 4 * v 0 * v 1 * ((w i / h i) * t i) + 4 * v 1 ^ 2 * ((w i / h i) * (t i) ^ 2) + v 1 ^ 2 * (w i * h i) by ring,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [hquad]
  have hterm_pos : 0 < w i₀ * ((v 0 - 2 * t i₀ * v 1) ^ 2 / h i₀ + h i₀ * v 1 ^ 2) := by
    apply mul_pos (hw i₀ hi₀)
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 => hv (funext (forall_fin2 h0 hv1))
      rw [hv1, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]; exact div_pos (sq_pos_of_ne_zero hv0) (hh i₀ hi₀)
    · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (hh i₀ hi₀).le) (mul_pos (hh i₀ hi₀) (sq_pos_of_ne_zero hv1))
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := fun i => w i * ((v 0 - 2 * t i * v 1) ^ 2 / h i + h i * v 1 ^ 2))
    (fun i hi => mul_nonneg (hw i hi).le (add_nonneg (div_nonneg (sq_nonneg _) (hh i hi).le) (mul_nonneg (hh i hi).le (sq_nonneg _)))) hi₀)

/-- **Mandatory `C34-G9` Indefinite Counterexample:** `det(B(0, 1/2) - B(0, 3/4)) = -1/6 < 0`. -/
theorem beltrami_c34_g9_signed_diff_indefinite :
    let B_diff := beltramiShearMat 0 (1 / 2) - beltramiShearMat 0 (3 / 4)
    B_diff = !![(2 : ℝ) / 3, 0; 0, -(1 / 4)] ∧ B_diff.det = -(1 / 6) ∧ B_diff.det < 0 ∧
    ![(1 : ℝ), 0] ⬝ᵥ (B_diff *ᵥ ![1, 0]) = 2 / 3 ∧ ![(0 : ℝ), 1] ⬝ᵥ (B_diff *ᵥ ![0, 1]) = -(1 / 4) := by
  dsimp only
  have hmat : beltramiShearMat 0 (1 / 2) - beltramiShearMat 0 (3 / 4) = !![(2 : ℝ) / 3, 0; 0, -(1 / 4)] := by
    apply Matrix.ext; refine forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_) <;> simp [beltramiShearMat] <;> norm_num
  rw [hmat]
  refine ⟨rfl, by rw [Matrix.det_fin_two]; norm_num, by rw [Matrix.det_fin_two]; norm_num,
    by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two],
    by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]⟩

-- SECTION 5: `C34-G6` GAUSSIAN HNF TIE-BREAK GUARD (`5 = (1 + 2i)(2 + i)(-i)`)

private lemma int_sq_le_one_cases {x : ℤ} (hx : x * x ≤ 1) : x = -1 ∨ x = 0 ∨ x = 1 := by
  rcases lt_trichotomy x 0 with hlt | h0 | hgt
  · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hlt) with heq | hlt2
    · exact Or.inl (by linarith)
    · have h2 : x + 2 ≤ 0 := by linarith [Int.add_one_le_iff.mpr hlt2]
      nlinarith
  · exact Or.inr (Or.inl h0)
  · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hgt) with heq | hgt2
    · exact Or.inr (Or.inr (by linarith))
    · have h2 : 2 ≤ x := by linarith [Int.add_one_le_iff.mpr hgt2]
      nlinarith

theorem gaussInt_unit_iff (u : GaussInt) :
    gaussNormSq u = 1 ↔ u = 1 ∨ u = -1 ∨ u = gaussI ∨ u = -gaussI := by
  constructor
  · intro h; unfold gaussNormSq at h
    rcases int_sq_le_one_cases (by linarith [mul_self_nonneg u.im] : u.re * u.re ≤ 1) with hr | hr | hr
    · exact Or.inr (Or.inl (GaussInt.ext hr (by change u.im = 0; rw [hr] at h; nlinarith)))
    · rcases int_sq_le_one_cases (by linarith [mul_self_nonneg u.re] : u.im * u.im ≤ 1) with hi | hi | hi
      · exact Or.inr (Or.inr (Or.inr (GaussInt.ext hr hi)))
      · rw [hr, hi] at h; norm_num at h
      · exact Or.inr (Or.inr (Or.inl (GaussInt.ext hr hi)))
    · exact Or.inl (GaussInt.ext hr (by change u.im = 0; rw [hr] at h; nlinarith))
  · rintro (rfl | rfl | rfl | rfl)
    · change (1 : ℤ) * 1 + 0 * 0 = 1; norm_num
    · change (-1 : ℤ) * (-1) + (-0) * (-0) = 1; norm_num
    · change (0 : ℤ) * 0 + 1 * 1 = 1; norm_num
    · change (-0 : ℤ) * (-0) + (-1) * (-1) = 1; norm_num

private lemma int_mul_eq_five_unit {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y = 5) : x = 1 ∨ y = 1 := by
  have hx_pos : 0 < x := lt_of_le_of_ne hx fun h0 => by rw [← h0] at hxy; norm_num at hxy
  have hy_pos : 0 < y := lt_of_le_of_ne hy fun h0 => by rw [← h0] at hxy; norm_num at hxy
  rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hx_pos) with hx1 | hx2
  · exact Or.inl (by linarith)
  · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hy_pos) with hy1 | hy2
    · exact Or.inr (by linarith)
    · have hx2' : 2 ≤ x := by linarith [Int.add_one_le_iff.mpr hx2]
      have hy2' : 2 ≤ y := by linarith [Int.add_one_le_iff.mpr hy2]
      rcases le_or_gt x 2 with hxle2 | hxgt2
      · rcases le_or_gt y 2 with hyle2 | hygt2
        · nlinarith
        · have hy3 : 3 ≤ y := by linarith [Int.add_one_le_iff.mpr hygt2]
          nlinarith
      · have hx3 : 3 ≤ x := by linarith [Int.add_one_le_iff.mpr hxgt2]
        nlinarith

/-- **`C34-G6` Gaussian HNF Tie-Break Guard (`47-M3`):** `5 = (1 + 2i)(2 + i)(-i)` in `GaussInt` (`ℤ[i]`),
    where `1 + 2i` and `2 + i` share norm `5` and are distinct non-associate Gaussian primes. -/
theorem gaussInt_c34_g6_five_split_not_associates :
    (⟨5, 0⟩ : GaussInt) = (⟨1, 2⟩ : GaussInt) * ⟨2, 1⟩ * (-gaussI) ∧
    gaussNormSq ⟨1, 2⟩ = 5 ∧ gaussNormSq ⟨2, 1⟩ = 5 ∧ gaussNormSq (-gaussI) = 1 ∧
    (∀ u : GaussInt, gaussNormSq u = 1 → u * ⟨1, 2⟩ ≠ ⟨2, 1⟩) ∧
    (∀ a b : GaussInt, (⟨1, 2⟩ : GaussInt) = a * b → gaussNormSq a = 1 ∨ gaussNormSq b = 1) ∧
    (∀ a b : GaussInt, (⟨2, 1⟩ : GaussInt) = a * b → gaussNormSq a = 1 ∨ gaussNormSq b = 1) ∧ (1 : ℤ) < 2 := by
  refine ⟨?_, by change (1 : ℤ) * 1 + 2 * 2 = 5; norm_num, by change (2 : ℤ) * 2 + 1 * 1 = 5; norm_num,
    by change (-0 : ℤ) * (-0) + (-1) * (-1) = 1; norm_num, ?_, ?_, ?_, by norm_num⟩
  · apply GaussInt.ext
    · change (5 : ℤ) = (1 * 2 - 2 * 1) * (-0) - (1 * 1 + 2 * 2) * (-1); norm_num
    · change (0 : ℤ) = (1 * 2 - 2 * 1) * (-1) + (1 * 1 + 2 * 2) * (-0); norm_num
  · intro u hu hmul
    rcases (gaussInt_unit_iff u).mp hu with rfl | rfl | rfl | rfl
    · have h := congrArg GaussInt.re hmul; change (1 : ℤ) * 1 - 0 * 2 = 2 at h; norm_num at h
    · have h := congrArg GaussInt.re hmul; change (-1 : ℤ) * 1 - (-0) * 2 = 2 at h; norm_num at h
    · have h := congrArg GaussInt.re hmul; change (0 : ℤ) * 1 - 1 * 2 = 2 at h; norm_num at h
    · have h := congrArg GaussInt.im hmul; change (-0 : ℤ) * 2 + (-1) * 1 = 1 at h; norm_num at h
  · intro a b hab
    have hn : gaussNormSq a * gaussNormSq b = 5 := by rw [← gaussNormSq_mul, ← hab]; change (1 : ℤ) * 1 + 2 * 2 = 5; norm_num
    exact int_mul_eq_five_unit (by unfold gaussNormSq; nlinarith) (by unfold gaussNormSq; nlinarith) hn
  · intro a b hab
    have hn : gaussNormSq a * gaussNormSq b = 5 := by rw [← gaussNormSq_mul, ← hab]; change (2 : ℤ) * 2 + 1 * 1 = 5; norm_num
    exact int_mul_eq_five_unit (by unfold gaussNormSq; nlinarith) (by unfold gaussNormSq; nlinarith) hn

end
end ExactFlickerTheorem.RiemannHypothesis.Research.Crescent085PencilBeltramiHNFAndFLogBooleBridge
