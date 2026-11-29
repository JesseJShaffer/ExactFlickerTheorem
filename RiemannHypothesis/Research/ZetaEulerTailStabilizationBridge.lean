module

public import RiemannHypothesis.Research.EstermannSplitAbelEngine
public import RiemannHypothesis.Research.StechkinHigherCosineStripWideningEngine
public import RiemannHypothesis.Research.ProjRatHemisphereBridge
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ZetaEulerTailStabilizationBridge

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators Real Interval
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannSplitAbelEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHigherCosineStripWideningEngine

@[expose] public section

/-!
# `GRH62a` — Zeta Euler-Tail Stabilization Bridge & `RH-GUARD-41`

Formalizes the finite Euler prime filter `eulerPrimeFilter B s := ∏_{p ≤ B} (1 - p^{-s})`
and zeta Euler tail `zetaEulerTail B s := eulerPrimeFilter B s * riemannZeta s` (`ζ_{>B}(s)`):
1. Prime-step & composite no-op laws and `#5b` PrimeEX square-dehydration factorization.
2. Unconditional non-vanishing, envelope bounds, and zero preservation on `Re(s) > 0` & `#085` disk.
3. Quantitative `#11b` `σ > 1` tail bound `(B+1)^{-σ} + (B+1)^{1-σ}/(σ-1)` and `#11` convergence.
4. Exact `#12`–`#14` log-derivative peeling (`deriv E_B / E_B = +eulerFilterLogDeriv B s`).
5. Formal **`RH-GUARD-41` disproof**: `¬ EulerTailStabilizationRHContract` (`s = 3/4`) and
   `¬ EulerTailUnitDiskRHContract` (`u = -1/3`) via `riemannZeta_neg_on_Ioo_zero_one`.
6. Unconditional `#18` `GRH60b` (`1/1820` strip) and `GRH61c` (`1/2500` South-Pole ball) transfer.
-/

noncomputable section

-- ============================================================================
-- SECTION 1: CORE DEFINITIONS & PRIME-FINSET STEPPING
-- ============================================================================

/-- Finite set of primes `p ≤ B`. -/
def primeFinsetUpTo (B : ℕ) : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime

/-- Finite Euler prime filter `E_B(s) = ∏_{p ≤ B} (1 - p^{-s})`. -/
def eulerPrimeFilter (B : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ primeFinsetUpTo B, (1 - (p : ℂ) ^ (-s))

/-- Zeta Euler tail `ζ_{>B}(s) = E_B(s) * ζ(s)`. -/
def zetaEulerTail (B : ℕ) (s : ℂ) : ℂ := eulerPrimeFilter B s * riemannZeta s

/-- Positive logarithmic derivative `E_B'(s) / E_B(s) = ∑_{p ≤ B} (log p) p^{-s} / (1 - p^{-s})`. -/
def eulerFilterLogDeriv (B : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeFinsetUpTo B, (Real.log p : ℂ) * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s))

/-- Unconditional raw zeta Euler-tail stabilization contract (DISPROVED in `RH-GUARD-41`). -/
def EulerTailStabilizationRHContract : Prop :=
  ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ 1 →
    Filter.Tendsto (fun B : ℕ => zetaEulerTail B s) Filter.atTop (nhds 1)

/-- `#085` unit-disk version of the raw Euler-tail contract (DISPROVED in `RH-GUARD-41`). -/
def EulerTailUnitDiskRHContract : Prop :=
  ∀ u : ℂ, ‖u‖ < 1 → u ≠ 0 →
    Filter.Tendsto (fun B : ℕ => zetaEulerTail B (1 / (1 - u))) Filter.atTop (nhds 1)

theorem primeFinsetUpTo_eq_primesBelow (B : ℕ) :
    primeFinsetUpTo B = (B + 1).primesBelow := by
  ext p; simp [primeFinsetUpTo, Nat.mem_primesBelow]

theorem primeFinsetUpTo_mem_prime {B p : ℕ} (hp : p ∈ primeFinsetUpTo B) : p.Prime :=
  (Finset.mem_filter.mp hp).2

theorem primeFinsetUpTo_succ_prime {B : ℕ} (hp : (B + 1).Prime) :
    primeFinsetUpTo (B + 1) = insert (B + 1) (primeFinsetUpTo B) := by
  ext p; simp only [primeFinsetUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  exact ⟨fun ⟨hlt, hpp⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h => Or.inr ⟨h, hpp⟩)
      (fun h => Or.inl h),
    fun h => h.elim (fun h => by subst h; exact ⟨Nat.lt_succ_self _, hp⟩)
      fun ⟨hlt, hpp⟩ => ⟨Nat.lt_succ_of_lt hlt, hpp⟩⟩

theorem primeFinsetUpTo_succ_not_prime {B : ℕ} (hnp : ¬ (B + 1).Prime) :
    primeFinsetUpTo (B + 1) = primeFinsetUpTo B := by
  ext p; simp only [primeFinsetUpTo, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hlt, hpp⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h => ⟨h, hpp⟩)
      fun h => False.elim (hnp (h ▸ hpp)),
    fun ⟨hlt, hpp⟩ => ⟨Nat.lt_succ_of_lt hlt, hpp⟩⟩

theorem not_mem_primeFinsetUpTo_succ (B : ℕ) : (B + 1) ∉ primeFinsetUpTo B := by
  simp [primeFinsetUpTo]

theorem eulerPrimeFilter_succ_prime {B : ℕ} (hp : (B + 1).Prime) (s : ℂ) :
    eulerPrimeFilter (B + 1) s = (1 - ((B + 1 : ℕ) : ℂ) ^ (-s)) * eulerPrimeFilter B s := by
  unfold eulerPrimeFilter
  rw [primeFinsetUpTo_succ_prime hp, Finset.prod_insert (not_mem_primeFinsetUpTo_succ B)]

theorem eulerPrimeFilter_succ_not_prime {B : ℕ} (hnp : ¬ (B + 1).Prime) (s : ℂ) :
    eulerPrimeFilter (B + 1) s = eulerPrimeFilter B s := by
  unfold eulerPrimeFilter; rw [primeFinsetUpTo_succ_not_prime hnp]

theorem zetaEulerTail_succ_prime {B : ℕ} (hp : (B + 1).Prime) (s : ℂ) :
    zetaEulerTail (B + 1) s = (1 - ((B + 1 : ℕ) : ℂ) ^ (-s)) * zetaEulerTail B s := by
  unfold zetaEulerTail; rw [eulerPrimeFilter_succ_prime hp s, mul_assoc]

theorem zetaEulerTail_succ_not_prime {B : ℕ} (hnp : ¬ (B + 1).Prime) (s : ℂ) :
    zetaEulerTail (B + 1) s = zetaEulerTail B s := by
  unfold zetaEulerTail; rw [eulerPrimeFilter_succ_not_prime hnp s]

-- ============================================================================
-- SECTION 2: NORM BOUNDS, `#085` HEMISPHERE EQUIVALENCE & ZERO PRESERVATION
-- ============================================================================

theorem norm_nat_cpow_neg_eq {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR, Complex.neg_re]

theorem norm_nat_cpow_neg_lt_one_of_re_pos {p : ℕ} (hp : 1 < p) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_nat_cpow_neg_eq hp.le s]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_lt_zero.mpr hs)

theorem one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : (1 - z) ≠ 0 := by
  intro h0; have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
  rw [hz1, norm_one] at hz; exact lt_irrefl 1 hz

theorem unitDisk_re_gt_half_iff {u : ℂ} (hu1 : u ≠ 1) :
    ‖u‖ < 1 ↔ (1 / 2 : ℝ) < (1 / (1 - u)).re := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hns_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr h1u
  have hre : (1 / (1 - u)).re = (1 - u.re) / Complex.normSq (1 - u) := by
    rw [one_div, Complex.inv_re, Complex.sub_re, Complex.one_re]
  have hnormSq_1u : Complex.normSq (1 - u) = 1 - 2 * u.re + ‖u‖ ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    have hsq : u.re * u.re + u.im * u.im = ‖u‖ ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    linarith only [hsq]
  have h2re : 2 * (1 / (1 - u)).re - 1 = (1 - ‖u‖ ^ 2) / Complex.normSq (1 - u) := by
    rw [hre]; field_simp [hns_pos.ne']; rw [hnormSq_1u]; ring
  refine ⟨fun hu => by linarith only [h2re, div_pos (by nlinarith [norm_nonneg u] : 0 < 1 - ‖u‖ ^ 2) hns_pos],
    fun hre_gt => by nlinarith [norm_nonneg u, (div_pos_iff_of_pos_right hns_pos).mp (by linarith only [h2re, hre_gt] : 0 < (1 - ‖u‖ ^ 2) / Complex.normSq (1 - u))]⟩

theorem mobius_halfplane_to_unitDisk {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    ‖1 - 1 / s‖ < 1 ∧ 1 - 1 / s ≠ 1 ∧ 1 / (1 - (1 - 1 / s)) = s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; norm_num at hs
  have hne1 : 1 - 1 / s ≠ 1 := fun h => one_div_ne_zero hs0 (by linear_combination -h)
  have hinv : 1 / (1 - (1 - 1 / s)) = s := by rw [show 1 - (1 - 1 / s) = 1 / s by ring, one_div_one_div]
  exact ⟨(unitDisk_re_gt_half_iff hne1).mpr (by rw [hinv]; exact hs), hne1, hinv⟩

/-- **`#5b` PrimeEX Square-Dehydration Factorization:** `E_B(2s) = E_B(s) * ∏_{p ≤ B} (1 + p^{-s})`. -/
theorem eulerPrimeFilter_two_mul (B : ℕ) (s : ℂ) :
    eulerPrimeFilter B (2 * s) =
      eulerPrimeFilter B s * ∏ p ∈ primeFinsetUpTo B, (1 + (p : ℂ) ^ (-s)) := by
  unfold eulerPrimeFilter; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (primeFinsetUpTo_mem_prime hp).ne_zero
  have hpow : (p : ℂ) ^ (-(2 * s)) = (p : ℂ) ^ (-s) * (p : ℂ) ^ (-s) := by
    rw [← Complex.cpow_add _ _ hp0]; congr 1; ring
  rw [hpow]; ring

theorem eulerPrimeFilter_ne_zero_of_re_pos (B : ℕ) {s : ℂ} (hs : 0 < s.re) :
    eulerPrimeFilter B s ≠ 0 := by
  unfold eulerPrimeFilter
  exact Finset.prod_ne_zero_iff.mpr fun p hp => one_sub_ne_zero_of_norm_lt_one
    (norm_nat_cpow_neg_lt_one_of_re_pos (primeFinsetUpTo_mem_prime hp).one_lt hs)

private lemma real_prod_le_prod {S : Finset ℕ} {f g : ℕ → ℝ}
    (hf0 : ∀ p ∈ S, 0 ≤ f p) (hfg : ∀ p ∈ S, f p ≤ g p) :
    (∏ p ∈ S, f p) ≤ ∏ p ∈ S, g p := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    exact mul_le_mul (hfg p (Finset.mem_insert_self p S))
      (ih (fun q hq => hf0 q (Finset.mem_insert_of_mem hq))
          (fun q hq => hfg q (Finset.mem_insert_of_mem hq)))
      (Finset.prod_nonneg fun q hq => hf0 q (Finset.mem_insert_of_mem hq))
      ((hf0 p (Finset.mem_insert_self p S)).trans (hfg p (Finset.mem_insert_self p S)))

theorem norm_eulerPrimeFilter_bounds_of_re_pos (B : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ primeFinsetUpTo B, (1 - (p : ℝ) ^ (-s.re))) ≤ ‖eulerPrimeFilter B s‖ ∧
    ‖eulerPrimeFilter B s‖ ≤ ∏ p ∈ primeFinsetUpTo B, (1 + (p : ℝ) ^ (-s.re)) := by
  unfold eulerPrimeFilter; rw [norm_prod]
  refine ⟨real_prod_le_prod (fun p hp => ?_) (fun p hp => ?_),
    real_prod_le_prod (fun _ _ => norm_nonneg _) (fun p hp => ?_)⟩
  · have hlt := norm_nat_cpow_neg_lt_one_of_re_pos (primeFinsetUpTo_mem_prime hp).one_lt hs
    rw [norm_nat_cpow_neg_eq (primeFinsetUpTo_mem_prime hp).one_lt.le s] at hlt
    exact sub_nonneg.mpr hlt.le
  · calc (1 - (p : ℝ) ^ (-s.re)) = ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-s)‖ := by
            rw [norm_one, norm_nat_cpow_neg_eq (primeFinsetUpTo_mem_prime hp).one_lt.le s]
      _ ≤ ‖1 - (p : ℂ) ^ (-s)‖ := norm_sub_norm_le _ _
  · calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ = 1 + (p : ℝ) ^ (-s.re) := by
          rw [norm_one, norm_nat_cpow_neg_eq (primeFinsetUpTo_mem_prime hp).one_lt.le s]

theorem zetaEulerTail_eq_zero_iff_of_re_pos (B : ℕ) {s : ℂ} (hs : 0 < s.re) :
    zetaEulerTail B s = 0 ↔ riemannZeta s = 0 := by
  unfold zetaEulerTail; exact mul_eq_zero_iff_left (eulerPrimeFilter_ne_zero_of_re_pos B hs)

theorem zetaEulerTail_eq_zero_iff_on_unitDisk (B : ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    zetaEulerTail B (1 / (1 - u)) = 0 ↔ riemannZeta (1 / (1 - u)) = 0 := by
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
  exact zetaEulerTail_eq_zero_iff_of_re_pos B (by linarith [(unitDisk_re_gt_half_iff hu1).mp hu])

-- ============================================================================
-- SECTION 3: QUANTITATIVE `#11b` TAIL BOUND & `#11` CONVERGENCE FOR `σ > 1`
-- ============================================================================

private lemma summable_filter_dvd {f : ℕ →*₀ ℂ} (hf : Summable (fun n : ℕ => ‖f n‖))
    (S : Finset ℕ) : Summable (fun n : ℕ => if ∀ p ∈ S, ¬ p ∣ n then f n else 0) :=
  (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => by
    split_ifs <;> simp [norm_nonneg]).of_norm

theorem prod_one_sub_mul_tsum_completely_multiplicative {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (f : ℕ →*₀ ℂ) (hf : Summable (fun n : ℕ => ‖f n‖)) :
    (∏ p ∈ S, (1 - f p)) * (∑' n : ℕ, f n) =
      ∑' n : ℕ, if ∀ p ∈ S, ¬ p ∣ n then f n else 0 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    have hpp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let g : ℕ → ℂ := fun n => if ∀ q ∈ S, ¬ q ∣ n then f n else 0
    have hg_sum : Summable g := summable_filter_dvd hf S
    let h : ℕ → ℂ := fun n => if p ∣ n then g n else 0
    have hh_sum : Summable h :=
      (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        dsimp only [h, g]; split_ifs <;> simp [norm_nonneg]).of_norm
    have h_eq : ∀ n : ℕ, h (p * n) = f p * g n := fun n => by
      have hdvd : (∀ q ∈ S, ¬ q ∣ p * n) ↔ (∀ q ∈ S, ¬ q ∣ n) := by
        refine forall₂_congr fun q hq => ?_
        have hqp : Nat.Coprime q p := (hS' q hq).coprime_iff_not_dvd.mpr fun hdvd => by
          rcases (Nat.dvd_prime hpp).mp hdvd with h1 | rfl
          · exact (hS' q hq).ne_one h1
          · exact hpS hq
        exact not_congr hqp.dvd_mul_left
      dsimp only [h, g]; split_ifs with h1 h2 h3 h4
      · exact map_mul f p n
      · exact False.elim (h3 (hdvd.mp h2))
      · exact False.elim (h2 (hdvd.mpr h4))
      · ring
      · exact False.elim (h1 (dvd_mul_right p n))
      · exact False.elim (h1 (dvd_mul_right p n))
    have htsum_mul : f p * ∑' n : ℕ, g n = ∑' m : ℕ, h m := by
      have hinj : Function.Injective (fun n : ℕ => p * n) :=
        fun _ _ hab => Nat.eq_of_mul_eq_mul_left hpp.pos hab
      have hzero : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ => p * n) → h m = 0 := fun m hm => by
        have hnp : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
        dsimp only [h]
        by_cases hpm : p ∣ m
        · exact False.elim (hnp hpm)
        · simp [hpm]
      have hhas : HasSum (fun n : ℕ => f p * g n) (∑' m : ℕ, h m) :=
        ((hinj.hasSum_iff hzero).mpr hh_sum.hasSum).congr_fun fun n => (h_eq n).symm
      rw [← hg_sum.tsum_mul_left, hhas.tsum_eq]
    rw [Finset.prod_insert hpS, mul_assoc, ih hS']
    change (1 - f p) * ∑' n : ℕ, g n = _
    rw [sub_mul, one_mul, htsum_mul, ← hg_sum.tsum_sub hh_sum]
    refine tsum_congr fun m => ?_; dsimp only [h, g]
    by_cases hpm : p ∣ m
    · by_cases hcond : ∀ q ∈ S, ¬ q ∣ m <;> simp [hpm, hcond]
    · by_cases hcond : ∀ q ∈ S, ¬ q ∣ m <;> simp [hpm, hcond]

private lemma intervalIntegrable_rpow_neg_pos {a b σ : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume a b := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ)) (Set.Icc a b) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (ha.trans_le hx.1).ne'
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

theorem tsum_nat_rpow_tail_le {σ : ℝ} (hσ : 1 < σ) (B : ℕ) :
    ∑' k : ℕ, ((k + (B + 1) : ℕ) : ℝ) ^ (-σ) ≤
      ((B + 1 : ℕ) : ℝ) ^ (-σ) + ((B + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
  have hsum0 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    convert Real.summable_nat_rpow_inv.mpr hσ using 1; ext n; rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum : Summable (fun k : ℕ => ((k + (B + 1) : ℕ) : ℝ) ^ (-σ)) :=
    hsum0.comp_injective (add_left_injective (B + 1))
  rw [hsum.tsum_eq_zero_add]; simp only [Nat.zero_add]
  have hsum1 : Summable (fun k : ℕ => ((k + 1 + (B + 1) : ℕ) : ℝ) ^ (-σ)) :=
    hsum.comp_injective (add_left_injective 1)
  have htail : ∑' k : ℕ, ((k + 1 + (B + 1) : ℕ) : ℝ) ^ (-σ) ≤
      ((B + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
    refine hsum1.tsum_le_of_sum_range_le fun N => ?_
    have hk_bd : ∀ k : ℕ, ((k + 1 + (B + 1) : ℕ) : ℝ) ^ (-σ) ≤
        ∫ x in ((k + (B + 1) : ℕ) : ℝ)..((k + 1 + (B + 1) : ℕ) : ℝ), x ^ (-σ) := fun k => by
      set a : ℝ := ((k + (B + 1) : ℕ) : ℝ); set b : ℝ := ((k + 1 + (B + 1) : ℕ) : ℝ)
      have ha_pos : 0 < a := by dsimp only [a]; positivity
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
      have hconst : ∫ _ in a..b, b ^ (-σ) = b ^ (-σ) := by
        rw [intervalIntegral.integral_const, show b - a = 1 by dsimp only [a, b]; push_cast; ring, one_smul]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (intervalIntegrable_rpow_neg_pos ha_pos hab) fun x hx =>
        Real.rpow_le_rpow_of_nonpos (ha_pos.trans_le hx.1) hx.2 (by linarith)
    calc ∑ k ∈ Finset.range N, ((k + 1 + (B + 1) : ℕ) : ℝ) ^ (-σ)
        ≤ ∑ k ∈ Finset.range N,
            ∫ x in ((k + (B + 1) : ℕ) : ℝ)..((k + 1 + (B + 1) : ℕ) : ℝ), x ^ (-σ) :=
          Finset.sum_le_sum fun k _ => hk_bd k
      _ = ∫ x in ((0 + (B + 1) : ℕ) : ℝ)..((N + (B + 1) : ℕ) : ℝ), x ^ (-σ) :=
          intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
            intervalIntegrable_rpow_neg_pos (by positivity) (by push_cast; linarith)
      _ = (((N + (B + 1) : ℕ) : ℝ) ^ (1 - σ) - ((B + 1 : ℕ) : ℝ) ^ (1 - σ)) / (1 - σ) := by
          have h0_not : (0 : ℝ) ∉ [[((0 + (B + 1) : ℕ) : ℝ), ((N + (B + 1) : ℕ) : ℝ)]] := by
            rw [Set.uIcc_of_le (by push_cast; linarith)]
            rintro ⟨h1, _⟩; exact absurd h1 (not_le_of_gt (by positivity))
          rw [_root_.integral_rpow (Or.inr ⟨by linarith, h0_not⟩)]; simp [show -σ + 1 = 1 - σ by ring]
      _ = (((B + 1 : ℕ) : ℝ) ^ (1 - σ) - ((N + (B + 1) : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
          have hne : σ - 1 ≠ 0 := by linarith
          have hne' : 1 - σ ≠ 0 := by linarith
          field_simp [hne, hne']; ring
      _ ≤ ((B + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) :=
          div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) (by linarith)
  linarith only [htail]

theorem norm_completely_multiplicative_tail_sub_one_le
    (f : ℕ →*₀ ℂ) {σ : ℝ} (hσ : 1 < σ) {B : ℕ} (hB : 1 ≤ B)
    (hf_norm : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n : ℝ) ^ (-σ)) :
    ‖(∏ p ∈ primeFinsetUpTo B, (1 - f p)) * (∑' n : ℕ, f n) - 1‖ ≤
      ((B + 1 : ℕ) : ℝ) ^ (-σ) + ((B + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
  have hf_sum0 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    convert Real.summable_nat_rpow_inv.mpr hσ using 1; ext n; rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hf_sum : Summable (fun n : ℕ => ‖f n‖) :=
    hf_sum0.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · rw [map_zero, norm_zero, Nat.cast_zero, Real.zero_rpow (by linarith)]
      · exact hf_norm n (Nat.pos_of_ne_zero hn)
  have hprod := prod_one_sub_mul_tsum_completely_multiplicative (S := primeFinsetUpTo B)
    (fun _ hp => primeFinsetUpTo_mem_prime hp) f hf_sum
  let g : ℕ → ℂ := fun n => if ∀ p ∈ primeFinsetUpTo B, ¬ p ∣ n then f n else 0
  have hg_sum : Summable g := summable_filter_dvd hf_sum (primeFinsetUpTo B)
  have hsplit : (∏ p ∈ primeFinsetUpTo B, (1 - f p)) * (∑' n : ℕ, f n) - 1 =
      ∑' k : ℕ, g (k + (B + 1)) := by
    rw [hprod]
    change (∑' n : ℕ, g n) - 1 = ∑' k : ℕ, g (k + (B + 1))
    have hs1 : ∑' n : ℕ, g n = (∑ n ∈ Finset.range (B + 1), g n) + ∑' k : ℕ, g (k + (B + 1)) :=
      (hg_sum.sum_add_tsum_nat_add (B + 1)).symm
    have hsum_rng : ∑ n ∈ Finset.range (B + 1), g n = 1 := by
      rw [Finset.sum_eq_single 1]
      · dsimp only [g]; split_ifs with h1p
        · exact map_one f
        · exfalso; exact h1p fun p hp hdvd =>
            (primeFinsetUpTo_mem_prime hp).ne_one (Nat.eq_one_of_dvd_one hdvd)
      · intro n hn hne1
        dsimp only [g]
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [map_zero]
        · split_ifs with hcond
          · exfalso; exact hcond n.minFac (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
              ((Nat.minFac_le (Nat.pos_of_ne_zero hn0)).trans_lt (Finset.mem_range.mp hn)),
              Nat.minFac_prime hne1⟩) (Nat.minFac_dvd n)
          · rfl
      · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (Nat.succ_lt_succ hB)))
    rw [hs1, hsum_rng]; ring
  rw [hsplit]
  have hg_shift_norm : Summable (fun k : ℕ => ‖g (k + (B + 1))‖) :=
    (hf_sum.comp_injective (add_left_injective (B + 1))).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun k => by dsimp only [g]; split_ifs <;> simp [norm_nonneg]
  calc ‖∑' k : ℕ, g (k + (B + 1))‖ ≤ ∑' k : ℕ, ‖g (k + (B + 1))‖ :=
        norm_tsum_le_tsum_norm hg_shift_norm
    _ ≤ ∑' k : ℕ, ((k + (B + 1) : ℕ) : ℝ) ^ (-σ) := by
        refine hg_shift_norm.tsum_le_tsum (fun k => ?_)
          (hf_sum0.comp_injective (add_left_injective (B + 1)))
        dsimp only [g]; split_ifs
        · exact hf_norm (k + (B + 1)) (Nat.succ_le_succ (Nat.zero_le (k + B)))
        · simp only [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ ((B + 1 : ℕ) : ℝ) ^ (-σ) + ((B + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) :=
        tsum_nat_rpow_tail_le hσ B

/-- **`#11b` Quantitative `σ > 1` Zeta Euler-Tail Convergence Rate:** -/
theorem norm_zetaEulerTail_sub_one_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re)
    {B : ℕ} (hB : 1 ≤ B) :
    ‖zetaEulerTail B s - 1‖ ≤
      ((B + 1 : ℕ) : ℝ) ^ (-s.re) + ((B + 1 : ℕ) : ℝ) ^ (1 - s.re) / (s.re - 1) := by
  let f : ℕ →*₀ ℂ := riemannZetaSummandHom (ne_zero_of_one_lt_re hs)
  have hf_prod : eulerPrimeFilter B s = ∏ p ∈ primeFinsetUpTo B, (1 - f p) := rfl
  unfold zetaEulerTail
  rw [hf_prod, ← tsum_riemannZetaSummand hs]
  refine norm_completely_multiplicative_tail_sub_one_le f hs hB fun n hn => ?_
  dsimp only [f, riemannZetaSummandHom]
  rw [MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, norm_nat_cpow_neg_eq hn s]

/-- **`#11` Unconditional Convergence `ζ_{>B}(s) → 1` on `Re(s) > 1`:** -/
theorem tendsto_zetaEulerTail_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto (fun B : ℕ => zetaEulerTail B s) Filter.atTop (nhds 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have ht1 : Filter.Tendsto (fun B : ℕ => ((B + 1 : ℕ) : ℝ) ^ (-s.re)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < s.re)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht2 : Filter.Tendsto (fun B : ℕ => ((B + 1 : ℕ) : ℝ) ^ (1 - s.re) / (s.re - 1))
      Filter.atTop (nhds 0) := by
    have h0 := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < s.re - 1)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [neg_sub, zero_div] using h0.div_const (s.re - 1)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun B hB => norm_zetaEulerTail_sub_one_le_of_one_lt_re hs hB⟩)
    (by simpa using ht1.add ht2)

-- ============================================================================
-- SECTION 4: `#12`–`#14` EXACT LOG-DERIVATIVE PEELING
-- ============================================================================

theorem hasDerivAt_finset_prod_logDeriv {ι : Type*} (S : Finset ι) (g : ι → ℂ → ℂ)
    (g' : ι → ℂ) (s : ℂ) (hg : ∀ a ∈ S, HasDerivAt (g a) (g' a) s ∧ g a s ≠ 0) :
    HasDerivAt (fun z => ∏ a ∈ S, g a z)
      ((∏ a ∈ S, g a s) * ∑ a ∈ S, g' a / g a s) s := by
  induction S using Finset.induction with
  | empty => simp [hasDerivAt_const]
  | @insert a S ha ih =>
    have ha' := hg a (Finset.mem_insert_self a S)
    have hS' := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    have hprod_mul : (fun z => ∏ b ∈ insert a S, g b z) = fun z => g a z * ∏ b ∈ S, g b z := by
      ext z; exact Finset.prod_insert ha
    rw [hprod_mul]
    convert ha'.1.mul hS' using 1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hga : g a s ≠ 0 := ha'.2
    field_simp [hga]

theorem hasDerivAt_eulerPrimeFilter (B : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (eulerPrimeFilter B) (eulerPrimeFilter B s * eulerFilterLogDeriv B s) s := by
  unfold eulerPrimeFilter eulerFilterLogDeriv
  refine hasDerivAt_finset_prod_logDeriv (primeFinsetUpTo B)
    (fun p z => 1 - (p : ℂ) ^ (-z)) (fun p => (Real.log p : ℂ) * (p : ℂ) ^ (-s)) s
    fun p hp => ?_
  have hpp : p.Prime := primeFinsetUpTo_mem_prime hp
  have hcpow : HasDerivAt (fun z : ℂ => (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s :=
    (hasDerivAt_id s).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hpp.ne_zero))
  have hlog : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  refine ⟨?_, one_sub_ne_zero_of_norm_lt_one (norm_nat_cpow_neg_lt_one_of_re_pos hpp.one_lt hs)⟩
  convert (hasDerivAt_const s (1 : ℂ)).sub hcpow using 1; rw [hlog]; ring

theorem deriv_eulerPrimeFilter_div (B : ℕ) {s : ℂ} (hs : 0 < s.re) :
    deriv (eulerPrimeFilter B) s / eulerPrimeFilter B s = eulerFilterLogDeriv B s := by
  rw [(hasDerivAt_eulerPrimeFilter B hs).deriv]
  exact mul_div_cancel_left₀ _ (eulerPrimeFilter_ne_zero_of_re_pos B hs)

theorem deriv_zetaEulerTail_div_eq_add (B : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    deriv (zetaEulerTail B) s / zetaEulerTail B s =
      deriv riemannZeta s / riemannZeta s + eulerFilterLogDeriv B s := by
  have hEZ : HasDerivAt (zetaEulerTail B)
      (eulerPrimeFilter B s * eulerFilterLogDeriv B s * riemannZeta s +
        eulerPrimeFilter B s * deriv riemannZeta s) s := by
    unfold zetaEulerTail
    exact (hasDerivAt_eulerPrimeFilter B hs).mul (differentiableAt_riemannZeta hs1).hasDerivAt
  rw [hEZ.deriv]; unfold zetaEulerTail
  field_simp [eulerPrimeFilter_ne_zero_of_re_pos B hs, hz]; ring

theorem neg_deriv_zetaEulerTail_div_eq_sub (B : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    -deriv (zetaEulerTail B) s / zetaEulerTail B s =
      -deriv riemannZeta s / riemannZeta s - eulerFilterLogDeriv B s := by
  rw [neg_div, neg_div, deriv_zetaEulerTail_div_eq_add B hs hs1 hz]; ring

-- ============================================================================
-- SECTION 5: `RH-GUARD-41` DISPROOF & `#18` `GRH60b` / `GRH61c` TRANSFER
-- ============================================================================

theorem eulerPrimeFilter_real_pos {σ : ℝ} (h0 : 0 < σ) (B : ℕ) :
    (eulerPrimeFilter B (σ : ℂ)).im = 0 ∧ 0 < (eulerPrimeFilter B (σ : ℂ)).re := by
  have hEq : eulerPrimeFilter B (σ : ℂ) =
      ((∏ p ∈ primeFinsetUpTo B, (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    unfold eulerPrimeFilter; rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (primeFinsetUpTo_mem_prime hp).pos
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hpR.le]; simp
  rw [hEq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, Finset.prod_pos fun p hp => sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (primeFinsetUpTo_mem_prime hp).one_lt)
      (neg_lt_zero.mpr h0))⟩

theorem zetaEulerTail_real_neg_on_Ioo_zero_one {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (B : ℕ) :
    (zetaEulerTail B (σ : ℂ)).im = 0 ∧ (zetaEulerTail B (σ : ℂ)).re < 0 := by
  obtain ⟨hEim, hEre⟩ := eulerPrimeFilter_real_pos h0 B
  obtain ⟨hZim, hZre⟩ := riemannZeta_neg_on_Ioo_zero_one h0 h1
  unfold zetaEulerTail; rw [Complex.mul_im, Complex.mul_re, hEim, hZim]; exact ⟨by ring, by nlinarith⟩

/-- **`RH-GUARD-41` (Half-Plane):** Raw `ζ_{>B}(s) → 1` on `Re(s) > 1/2` is FALSE (`s = 3/4`). -/
theorem not_raw_zeta_eulerTailStabilizationRHContract : ¬ EulerTailStabilizationRHContract := by
  intro hcon; set s : ℂ := ((3 / 4 : ℝ) : ℂ)
  have hre : (1 / 2 : ℝ) < s.re := by simp [s]; norm_num
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have h1le0 : (1 : ℝ) ≤ 0 := le_of_tendsto
    ((Complex.continuous_re.tendsto (1 : ℂ)).comp (hcon s hre hs1))
    (Eventually.of_forall fun B => (zetaEulerTail_real_neg_on_Ioo_zero_one (by norm_num) (by norm_num) B).2.le)
  linarith

/-- **`RH-GUARD-41` (`#085` Unit Disk):** Raw `ζ_{>B}(1/(1-u)) → 1` is FALSE (`u = -1/3`). -/
theorem not_raw_zeta_eulerTailUnitDiskRHContract : ¬ EulerTailUnitDiskRHContract := by
  intro hcon; set u : ℂ := ((-1 / 3 : ℝ) : ℂ)
  have hu_norm : ‖u‖ < 1 := by simp [u]; norm_num
  have hmob : (1 : ℂ) / (1 - u) = ((3 / 4 : ℝ) : ℂ) := by dsimp only [u]; push_cast; norm_num
  have h := hcon u hu_norm (by simp [u]); rw [hmob] at h
  have h1le0 : (1 : ℝ) ≤ 0 := le_of_tendsto ((Complex.continuous_re.tendsto (1 : ℂ)).comp h)
    (Eventually.of_forall fun B => (zetaEulerTail_real_neg_on_Ioo_zero_one (by norm_num) (by norm_num) B).2.le)
  linarith

/-- **`#18` (`GRH60b` `1/1820` Strip Transfer):** Unconditional zero-freeness of `ζ_{>B}(s)`. -/
theorem zetaEulerTail_ne_zero_stechkin_k4_1820 (B : ℕ) {s : ℂ}
    (hs : 1 - 1 / (1820 * Real.log (|s.im| + 3)) ≤ s.re) : zetaEulerTail B s ≠ 0 := by
  have hL : 1 < Real.log (|s.im| + 3) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
  have hs_pos : 0 < s.re := by
    have hdiv : 1 / (1820 * Real.log (|s.im| + 3)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  rw [ne_eq, zetaEulerTail_eq_zero_iff_of_re_pos B hs_pos]; exact riemannZeta_stechkin_k4_zero_free_1820 hs

/-- **`#18` (`GRH61c` `1/2500` Punctured South-Pole Ball Transfer):** -/
theorem zetaEulerTail_ne_zero_on_grh61c_punctured_2500_ball (B : ℕ)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (1 / 2500)) (hu0 : u ≠ 0) :
    zetaEulerTail B (1 / (1 - u)) ≠ 0 := by
  have hu_norm : ‖u‖ < 1 / 2500 := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hu_lt1 : ‖u‖ < 1 := hu_norm.trans (by norm_num)
  obtain ⟨_, hre_strict, him_bd, _⟩ := mobius_south_pole_re_im_bounds hu_lt1
  set s : ℂ := 1 / (1 - u)
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have him_lt : |s.im| < 1 / 1000 :=
    (him_bd.trans (div_le_div₀ (by norm_num) hu_norm.le (by norm_num) hden_ge)).trans_lt (by norm_num)
  have hlog_lt : Real.log (|s.im| + 3) < 11 / 10 :=
    (Real.log_lt_log (by positivity) (by linarith)).trans log_three_point_zero_zero_one_lt
  have hlog_pos : 0 < Real.log (|s.im| + 3) :=
    zero_lt_one.trans (lt_of_lt_of_le one_lt_log_three
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])))
  have h1m_lt : 1 - s.re < 1 / (1820 * Real.log (|s.im| + 3)) := by
    calc 1 - s.re < ‖u‖ := hre_strict hu0
      _ < 1 / 2500 := hu_norm
      _ < 1 / (1820 * Real.log (|s.im| + 3)) :=
          div_lt_div_of_pos_left one_pos (by positivity) (by linarith only [hlog_lt])
  exact zetaEulerTail_ne_zero_stechkin_k4_1820 B (by linarith only [h1m_lt])

end

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ZetaEulerTailStabilizationBridge
