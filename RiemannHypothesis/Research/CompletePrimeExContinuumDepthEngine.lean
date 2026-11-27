module

public import RiemannHypothesis.Research.CompletePrimeExIteratedCollarAndAdaptiveDepthEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine

@[expose] public section

/-!
# `GRH47a` — Universal Continuum Depth (`∀ v ∈ (0, 1]`) & Native-EFT Split-Desert Sharpening

Formalizes Pillar 1 (`Siegel-Formalizer`) Batch 16 `T3` + Native-EFT improvements:
1. **Elementary Divisor-Sum Majorants (`tsum_inv_rpow_three_halves_le_three`, `tsum_tau_div_rpow_le_sq`,
   `completePrimeExEpsteinSum_le_epsteinDivisorSum_le_tau`):** Proves `∑_{n ≥ 1} n^{-3/2} ≤ 3`,
   `∑_{n ≥ 1} τ(n)/n^s ≤ (∑_{n ≥ 1} n^{-s})^2` (`≤ 9` at `s = 3/2` and `s = 5/2`), and
   `0 ≤ r_D^{PX}(n) ≤ r_D(n) ≤ τ(n)` for every `n ≥ 1`.
2. **All-Order All-`δ` Iterated `erfcR` Power Majorant (`iterErfcR_power_majorant_all_delta`):**
   Proves `erfcR y ≤ exp(-(y^2))` for `y ≥ 0` and by exact induction
   `iterErfcR k y ≤ ((δ / e)^δ / δ^k) * (y^2)^(-δ)` for ALL `k : ℕ`, `δ > 0`, `y > 0`.
3. **Universal Continuum Positivity (`completePrimeExMDTower_uniform_continuum_positivity`):**
   For ANY fundamental negative character `(D, χ, χZ)` and ANY `δ > 1/2`, proves `M_D^{PX,(k+1)}(v) > 0`
   on the **entire continuum `0 < v ≤ 1`**, including the explicit Batch 16 `δ = 1` gate
   `9 ((ζ(2)).re √π / 2) / (e L_1 √x_D) < 2^k`.
4. **Native-EFT Split-Desert `4^{-k}` Continuum Theorem (`completePrimeExMDTower_split_desert_sharpened_continuum_positivity`):**
   Whenever primes `p < P_split` (`2 ≤ P_split`) are inert (`χZ p = -1`), proves
   `∑_{n ≥ 1} r_D^{PX}(n) / n^{5/2} ≤ 1 + 9 / P_split` (e.g. `7.84×` sharper at `D = 85,507`),
   giving the strictly stronger **`4^{-k}`-contracting** continuum positivity gate at `δ = 2`!
-/

-- ============================================================================
-- SECTION 1: TELESCOPING `n^{-3/2} ≤ 3` & `τ(n)` CAUCHY PRODUCT MAJORANTS
-- ============================================================================

private lemma inv_rpow_three_halves_step_le (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
  set a : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ)
  set b : ℝ := Real.sqrt ((m + 2 : ℕ) : ℝ)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hm1_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hm2_pos
  have ha_sq : a ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
  have hb_sq : b ^ 2 = ((m + 2 : ℕ) : ℝ) := Real.sq_sqrt hm2_pos.le
  have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by rw [ha_sq, hb_sq]; push_cast; ring
  have ha_lt_b : a < b := Real.sqrt_lt_sqrt hm1_pos.le (by exact_mod_cast (by lia : m + 1 < m + 2))
  have hb3_eq : ((m + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = b ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hm2_pos.le,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [Real.rpow_neg hm2_pos.le, ← one_div, hb3_eq]
  have hden1 : a * b * (a + b) ≤ 2 * b ^ 3 := by
    nlinarith [sq_nonneg b, ha_lt_b.le, ha_pos.le, hb_pos.le]
  have hden_pos : 0 < a * b * (a + b) := by positivity
  have h1 : 1 / b ^ 3 = 2 / (2 * b ^ 3) := by ring
  have h2 : 2 / (2 * b ^ 3) ≤ 2 / (a * b * (a + b)) :=
    div_le_div_of_nonneg_left (by norm_num) hden_pos hden1
  have h3 : 2 / (a * b * (a + b)) = 2 / a - 2 / b := by
    have hmul : (b - a) * (a + b) = 1 := by linear_combination hdiff_sq
    field_simp [ha_pos.ne', hb_pos.ne']
    nlinarith [hmul, hdiff_sq]
  linarith

private lemma partial_sum_inv_rpow_three_halves_le (M : ℕ) :
    ∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  induction M with
  | zero => simp
  | succ m _ =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hstep : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          2 - 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) := fun N => by
        induction N with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ]
          have hs := inv_rpow_three_halves_step_le k
          have h1_eq : Real.sqrt ((1 : ℕ) : ℝ) = 1 := by norm_num
          linarith
      have hsplit : ∑ n ∈ Finset.range (m + 1), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
          1 + ∑ k ∈ Finset.range m, ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Finset.sum_range_succ', add_comm, Nat.cast_one, Real.one_rpow]
      rw [hsplit]
      have h2 := hstep m
      have hpos : 0 ≤ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- **Pure Telescoping `∑_{n ≥ 1} n^{-3/2} ≤ 3`:** -/
theorem tsum_inv_rpow_three_halves_le_three :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ∧
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h0 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    refine (h0.comp_injective Nat.succ_injective).congr fun n => ?_
    rw [Function.comp_apply, Real.rpow_neg (by positivity)]
  exact ⟨hs, Real.tsum_le_of_sum_range_le (fun _ => by positivity) partial_sum_inv_rpow_three_halves_le⟩

/-- **Exact Divisor-Count `τ(n)` Power Majorant (`∑ τ(n) / n^s ≤ (∑ n^{-s})^2`, `≤ 9` at `s = 3/2`):** -/
theorem tsum_tau_div_rpow_le_sq {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s)) ∧
    ∑' n : ℕ, ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s) ≤
      (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-s)) ^ 2 := by
  have hs_a : Summable (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ (-s)) := by
    refine ((Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.succ_injective).congr fun a => ?_
    rw [Function.comp_apply, Real.rpow_neg (by positivity)]
  have hpartial : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s) ≤
        (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-s)) ^ 2 := fun M => by
    let S : Finset (ℕ × ℕ) := (Finset.range M) ×ˢ (Finset.range M)
    have hle_S : ∑ n ∈ Finset.range M, ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s) ≤
        ∑ p ∈ S, ((p.1 + 1 : ℕ) : ℝ) ^ (-s) * ((p.2 + 1 : ℕ) : ℝ) ^ (-s) := by
      have hLHS : ∑ n ∈ Finset.range M, ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s) =
          ∑ n ∈ Finset.range M, ∑ d ∈ (n + 1).divisors,
            ((d : ℝ) ^ (-s) * (((n + 1) / d : ℕ) : ℝ) ^ (-s)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd_dvd : d ∣ n + 1 := Nat.dvd_of_mem_divisors hd
        have hq_pos : 0 < (n + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd_dvd) hd_pos
        have hmul : ((d : ℝ) * (((n + 1) / d : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hd_dvd
        rw [Nat.cast_one, one_mul, ← Real.mul_rpow (by positivity) (by positivity), hmul]
      let sig : Finset (Σ _ : ℕ, ℕ) := (Finset.range M).sigma (fun n => (n + 1).divisors)
      let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2 - 1, (x.1 + 1) / x.2 - 1)
      have hφ_mem : ∀ x ∈ sig, φ x ∈ S := by
        intro x hx
        rw [Finset.mem_sigma, Finset.mem_range] at hx
        have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hx.2
        have hd_le : x.2 ≤ x.1 + 1 := Nat.le_of_dvd (Nat.succ_pos x.1) (Nat.dvd_of_mem_divisors hx.2)
        have hq_pos : 0 < (x.1 + 1) / x.2 := Nat.div_pos hd_le hd_pos
        have hq_le : (x.1 + 1) / x.2 ≤ x.1 + 1 := Nat.div_le_self _ _
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by lia), Finset.mem_range.mpr (by lia)⟩
      have hφ_inj : Set.InjOn φ (sig : Set (Σ _ : ℕ, ℕ)) := by
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_sigma] at hx hy
        have hx1 : 0 < x.2 := Nat.pos_of_mem_divisors hx.2
        have hy1 : 0 < y.2 := Nat.pos_of_mem_divisors hy.2
        have hxd : x.2 ∣ x.1 + 1 := Nat.dvd_of_mem_divisors hx.2
        have hyd : y.2 ∣ y.1 + 1 := Nat.dvd_of_mem_divisors hy.2
        have hx2 : 0 < (x.1 + 1) / x.2 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hxd) hx1
        have hy2 : 0 < (y.1 + 1) / y.2 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hyd) hy1
        have hd_eq : x.2 = y.2 := by have := congrArg Prod.fst hxy; dsimp only [φ] at this; lia
        have hq_eq : (x.1 + 1) / x.2 = (y.1 + 1) / y.2 := by
          have := congrArg Prod.snd hxy; dsimp only [φ] at this; lia
        have hn_eq : x.1 = y.1 := by
          have hmx : x.2 * ((x.1 + 1) / x.2) = x.1 + 1 := Nat.mul_div_cancel' hxd
          have hmy : y.2 * ((y.1 + 1) / y.2) = y.1 + 1 := Nat.mul_div_cancel' hyd
          rw [← hq_eq, ← hd_eq] at hmy; lia
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        dsimp only at hn_eq hd_eq; subst hn_eq hd_eq; rfl
      have hφ_val : ∀ x ∈ sig, ((x.2 : ℝ) ^ (-s) * (((x.1 + 1) / x.2 : ℕ) : ℝ) ^ (-s)) =
          (((φ x).1 + 1 : ℕ) : ℝ) ^ (-s) * (((φ x).2 + 1 : ℕ) : ℝ) ^ (-s) := by
        intro x hx
        rw [Finset.mem_sigma] at hx
        have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hx.2
        have hd_dvd : x.2 ∣ x.1 + 1 := Nat.dvd_of_mem_divisors hx.2
        have hq_pos : 0 < (x.1 + 1) / x.2 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd_dvd) hd_pos
        dsimp only [φ]
        rw [show x.2 - 1 + 1 = x.2 by lia, show (x.1 + 1) / x.2 - 1 + 1 = (x.1 + 1) / x.2 by lia]
      calc (∑ n ∈ Finset.range M, ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s))
          = ∑ x ∈ sig, ((x.2 : ℝ) ^ (-s) * (((x.1 + 1) / x.2 : ℕ) : ℝ) ^ (-s)) := by
              rw [hLHS]
              exact Finset.sum_sigma' (Finset.range M) (fun n => (n + 1).divisors)
                (fun n d => (d : ℝ) ^ (-s) * (((n + 1) / d : ℕ) : ℝ) ^ (-s))
        _ = ∑ x ∈ sig, (((φ x).1 + 1 : ℕ) : ℝ) ^ (-s) * (((φ x).2 + 1 : ℕ) : ℝ) ^ (-s) :=
              Finset.sum_congr rfl hφ_val
        _ = ∑ p ∈ sig.image φ, ((p.1 + 1 : ℕ) : ℝ) ^ (-s) * ((p.2 + 1 : ℕ) : ℝ) ^ (-s) :=
              (Finset.sum_image (f := fun p : ℕ × ℕ => ((p.1 + 1 : ℕ) : ℝ) ^ (-s) * ((p.2 + 1 : ℕ) : ℝ) ^ (-s)) hφ_inj).symm
        _ ≤ ∑ p ∈ S, ((p.1 + 1 : ℕ) : ℝ) ^ (-s) * ((p.2 + 1 : ℕ) : ℝ) ^ (-s) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem) (fun _ _ _ => by positivity)
    have hS_eq : ∑ p ∈ S, ((p.1 + 1 : ℕ) : ℝ) ^ (-s) * ((p.2 + 1 : ℕ) : ℝ) ^ (-s) =
        (∑ a ∈ Finset.range M, ((a + 1 : ℕ) : ℝ) ^ (-s)) ^ 2 := by
      dsimp only [S]
      rw [Finset.sum_product, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    have hpart_sq : ∑ a ∈ Finset.range M, ((a + 1 : ℕ) : ℝ) ^ (-s) ≤ ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-s) :=
      hs_a.sum_le_tsum (Finset.range M) fun _ _ => by positivity
    have hsq_le := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hpart_sq 2
    exact hle_S.trans (hS_eq ▸ hsq_le)
  have hsum := summable_of_sum_range_le (fun _ => by positivity) hpartial
  exact ⟨hsum, Real.tsum_le_of_sum_range_le (fun _ => by positivity) hpartial⟩

/-- **Exact Arithmetic Dominance `0 ≤ r_D^{PX}(n) ≤ r_D(n) ≤ τ(n)` (`QuadMultCharZ χZ`, `n ≥ 1`):** -/
theorem completePrimeExEpsteinSum_le_epsteinDivisorSum_le_tau {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ)
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ completePrimeExEpsteinSum χZ n ∧
    completePrimeExEpsteinSum χZ n ≤ epsteinDivisorSum χZ n ∧
    epsteinDivisorSum χZ n ≤ (n.divisors.card : ℤ) := by
  have hr_px_nn : 0 ≤ completePrimeExEpsteinSum χZ n :=
    (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hχ).1 n hn
  have hdiv_le_tau : epsteinDivisorSum χZ n ≤ (n.divisors.card : ℤ) := by
    unfold epsteinDivisorSum
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    have h1 : (|(χZ (d : ℤ) : ℝ)|) ≤ 1 := habs (d : ℤ)
    have h2 : (χZ (d : ℤ) : ℝ) ≤ 1 := (abs_le.mp h1).2
    exact_mod_cast h2
  have hpx_le_div : ∀ m : ℕ, 1 ≤ m → completePrimeExEpsteinSum χZ m ≤ epsteinDivisorSum χZ m := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro hm1
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · unfold epsteinDivisorSum
        rw [completePrimeExEpsteinSum_one hχ]; simp [hχ.map_one]
      · set p := m.minFac
        have hp : Nat.Prime p := Nat.minFac_prime (by lia)
        set e := m.factorization p
        have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by lia) (Nat.minFac_dvd m)
        set q := m / p ^ e
        have hq1 : 1 ≤ q := Nat.div_pos (Nat.ordProj_le p (by lia)) (pow_pos hp.pos _)
        have hq_lt : q < m := Nat.div_lt_self (by lia) (one_lt_pow₀ hp.one_lt (by lia))
        have hcop : Nat.Coprime (p ^ e) q := (Nat.coprime_ordCompl hp (by lia)).pow_left e
        have hmul_px := completePrimeExEpsteinSum_mul_of_coprime hχ hcop
        have hmul_div := epsteinDivisorSum_mul_of_coprime hχ hcop
        rw [Nat.ordProj_mul_ordCompl_eq_self m p] at hmul_px hmul_div
        have hpp_px := completePrimeExEpsteinSum_primePow hχ hp he1
        have hpp_div := epsteinDivisorSum_primePow hχ hp e
        have hpp_le : completePrimeExEpsteinSum χZ (p ^ e) ≤ epsteinDivisorSum χZ (p ^ e) := by
          rcases hχ.prime_vals p hp with h1 | hm1' | h0
          · rw [hpp_px.2.2.1 h1, hpp_div.2.2.1 h1]; lia
          · rw [hpp_px.2.1 hm1']; exact hpp_div.2.1
          · rw [hpp_px.2.2.2 h0, hpp_div.2.2.2.2 h0]; split_ifs <;> norm_num
        have hq_px_nn : 0 ≤ completePrimeExEpsteinSum χZ q :=
          (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hχ).1 q hq1
        rw [hmul_px, hmul_div]
        exact mul_le_mul hpp_le (ih q hq_lt hq1) hq_px_nn hpp_div.2.1
  exact ⟨hr_px_nn, hpx_le_div n hn, hdiv_le_tau⟩

-- ============================================================================
-- SECTION 2: ALL-ORDER ALL-`δ` ITERATED `erfcR` POWER MAJORANT
-- ============================================================================

private lemma erfcR_le_exp_neg_sq {a : ℝ} (ha : 0 ≤ a) :
    erfcR a ≤ Real.exp (-(a ^ 2)) := by
  have hshift : erfcR a = (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)) := by
    unfold erfcR
    have hsub : (fun y : ℝ => a + y) '' Set.Ioi 0 = Set.Ioi a := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨y, hy, hy_eq⟩ => by linarith, fun ht => ⟨t - a, by linarith, by ring⟩⟩
    have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioi (0 : ℝ)) (f := fun y : ℝ => a + y) (f' := fun _ => (1 : ℝ))
      (g := fun t : ℝ => Real.exp (-(t ^ 2))) measurableSet_Ioi
      (fun y _ => ((hasDerivAt_id y).const_add a).hasDerivWithinAt)
      (fun x _ y _ hxy => by linarith)
    rw [hsub] at himg
    rw [himg]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ => by simp
  have hgauss_all : (∫ y : ℝ, Real.exp (-(y ^ 2))) = Real.sqrt Real.pi := by
    simpa [one_mul, neg_mul] using integral_gaussian (1 : ℝ)
  have hgauss_int : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) := by
    simpa [one_mul, neg_mul] using integrable_exp_neg_mul_sq one_pos
  have hneg_eq : (∫ y in Set.Iio (0 : ℝ), Real.exp (-(y ^ 2))) =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y ^ 2)) := by
    have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun y : ℝ => Real.exp (-(y ^ 2))) (Set.Iio 0)
    have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by ext x; simp
    rw [hpre] at hp
    simpa using hp.symm
  have hsplit : (∫ y in Set.Iio (0 : ℝ), Real.exp (-(y ^ 2))) +
      (∫ y in Set.Ici (0 : ℝ), Real.exp (-(y ^ 2))) = Real.sqrt Real.pi := by
    rw [← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici hgauss_int.integrableOn hgauss_int.integrableOn,
      Set.Iio_union_Ici, setIntegral_univ, hgauss_all]
  have hIoi_val : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y ^ 2))) = Real.sqrt Real.pi / 2 := by
    have hci : (∫ y in Set.Ici (0 : ℝ), Real.exp (-(y ^ 2))) = ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y ^ 2)) :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    linarith [hneg_eq, hsplit, hci]
  have hdom : IntegrableOn (fun y : ℝ => Real.exp (-(a ^ 2)) * Real.exp (-(y ^ 2))) (Set.Ioi 0) :=
    hgauss_int.integrableOn.const_mul _
  have hle_pt : ∀ y ∈ Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)) ≤ Real.exp (-(a ^ 2)) * Real.exp (-(y ^ 2)) := by
    intro y hy
    have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha hy0])
  have hint_shift : IntegrableOn (fun y : ℝ => Real.exp (-((a + y) ^ 2))) (Set.Ioi 0) :=
    hdom.mono' (Real.continuous_exp.comp ((continuous_const.add continuous_id).pow 2).neg).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle_pt y hy)
  have hint_le : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2))) ≤
      Real.exp (-(a ^ 2)) * (Real.sqrt Real.pi / 2) := by
    calc (∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)))
        ≤ ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(a ^ 2)) * Real.exp (-(y ^ 2)) :=
          setIntegral_mono_on hint_shift hdom measurableSet_Ioi hle_pt
      _ = Real.exp (-(a ^ 2)) * (Real.sqrt Real.pi / 2) := by rw [integral_const_mul, hIoi_val]
  rw [hshift]
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  calc (2 / Real.sqrt Real.pi) * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)))
      ≤ (2 / Real.sqrt Real.pi) * (Real.exp (-(a ^ 2)) * (Real.sqrt Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.exp (-(a ^ 2)) := by field_simp [hpi_pos.ne']

/-- **All-Order All-`δ` Iterated `erfcR` Power Majorant (`GRH47a.0`):** -/
theorem iterErfcR_power_majorant_all_delta (k : ℕ) {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    iterErfcR k y ≤ ((δ / Real.exp 1) ^ δ / δ ^ k) * (y ^ 2) ^ (-δ) := by
  induction k generalizing y with
  | zero =>
    have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
    have hexp_ge : y ^ 2 / δ ≤ Real.exp (y ^ 2 / δ - 1) := by
      linarith [Real.add_one_le_exp (y ^ 2 / δ - 1)]
    have hrpow_le : (y ^ 2 / δ) ^ δ ≤ (Real.exp (y ^ 2 / δ - 1)) ^ δ :=
      Real.rpow_le_rpow (by positivity) hexp_ge hδ.le
    have hrexp_eq : (Real.exp (y ^ 2 / δ - 1)) ^ δ = Real.exp (y ^ 2 - δ) := by
      rw [← Real.exp_mul]; congr 1; field_simp [hδ.ne']
    have hdiv_rpow : (y ^ 2 / δ) ^ δ = (y ^ 2) ^ δ / δ ^ δ :=
      Real.div_rpow hy2.le hδ.le δ
    rw [hdiv_rpow, hrexp_eq, Real.exp_sub] at hrpow_le
    have hkey : Real.exp (-(y ^ 2)) ≤ (δ / Real.exp 1) ^ δ * (y ^ 2) ^ (-δ) := by
      have hde : (δ / Real.exp 1) ^ δ = δ ^ δ / Real.exp δ := by
        rw [Real.div_rpow hδ.le (Real.exp_pos 1).le δ, ← Real.exp_mul, one_mul]
      rw [hde, Real.rpow_neg hy2.le, Real.exp_neg, inv_eq_one_div, inv_eq_one_div,
        div_mul_div_comm, mul_one, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have hd_ne : δ ^ δ ≠ 0 := (Real.rpow_pos_of_pos hδ δ).ne'
      have he_ne : Real.exp δ ≠ 0 := (Real.exp_pos δ).ne'
      calc 1 * (Real.exp δ * (y ^ 2) ^ δ) = ((y ^ 2) ^ δ / δ ^ δ) * δ ^ δ * Real.exp δ := by
            field_simp [hd_ne]
        _ ≤ (Real.exp (y ^ 2) / Real.exp δ) * δ ^ δ * Real.exp δ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow_le (by positivity)) (by positivity)
        _ = δ ^ δ * Real.exp (y ^ 2) := by field_simp [he_ne]
    simpa [iterErfcR, pow_zero, div_one] using (erfcR_le_exp_neg_sq hy.le).trans hkey
  | succ m ih =>
    unfold iterErfcR
    have hdom : IntegrableOn (fun t : ℝ =>
        (((δ / Real.exp 1) ^ δ / δ ^ m) * (y ^ 2) ^ (-δ)) * Real.exp (-δ * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul _
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        iterErfcR m (y * Real.exp (t / 2)) ≤
          (((δ / Real.exp 1) ^ δ / δ ^ m) * (y ^ 2) ^ (-δ)) * Real.exp (-δ * t) := fun t _ => by
      have hyt : 0 < y * Real.exp (t / 2) := mul_pos hy (Real.exp_pos _)
      have h1 := ih hyt
      have hsq : (y * Real.exp (t / 2)) ^ 2 = y ^ 2 * Real.exp t := by
        rw [mul_pow, show Real.exp (t / 2) ^ 2 = Real.exp t by rw [sq, ← Real.exp_add, add_halves]]
      rw [hsq, Real.mul_rpow (sq_nonneg y) (Real.exp_pos t).le, ← Real.exp_mul] at h1
      have hcomm : Real.exp (t * -δ) = Real.exp (-δ * t) := by congr 1; ring
      rw [hcomm] at h1
      simpa only [mul_assoc] using h1
    have hmeas : AEStronglyMeasurable (fun t : ℝ => iterErfcR m (y * Real.exp (t / 2)))
        (volume.restrict (Set.Ioi 0)) :=
      ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).2.1.comp
        (continuousOn_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn)
        (fun t _ => Set.mem_Ioi.mpr (mul_pos hy (Real.exp_pos _)))).aestronglyMeasurable measurableSet_Ioi
    have hint : IntegrableOn (fun t : ℝ => iterErfcR m (y * Real.exp (t / 2))) (Set.Ioi 0) :=
      hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).1 _
          (mul_pos hy (Real.exp_pos _)))]; exact hpt t ht)
    calc (∫ t in Set.Ioi (0 : ℝ), iterErfcR m (y * Real.exp (t / 2)))
        ≤ ∫ t in Set.Ioi (0 : ℝ),
            (((δ / Real.exp 1) ^ δ / δ ^ m) * (y ^ 2) ^ (-δ)) * Real.exp (-δ * t) :=
          setIntegral_mono_on hint hdom measurableSet_Ioi hpt
      _ = (((δ / Real.exp 1) ^ δ / δ ^ m) * (y ^ 2) ^ (-δ)) * (1 / δ) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0, mul_zero, Real.exp_zero]; ring
      _ = ((δ / Real.exp 1) ^ δ / δ ^ (m + 1)) * (y ^ 2) ^ (-δ) := by
          rw [pow_succ]; ring

-- ============================================================================
-- SECTION 3: UNIVERSAL CONTINUUM DEPTH (`GRH47a.1`) & SPLIT-DESERT `4^{-k}` (`GRH47a.2`)
-- ============================================================================

private lemma epsteinClassNumber_scale_relation {D : ℕ} (hD2 : 2 ≤ D) (wD L1 h : ℝ)
    (hL1_eq : h = wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi)) :
    2 * h = (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * (2 / Real.sqrt Real.pi) * L1 /
      Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD_q : ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (D : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le, Real.sqrt_eq_rpow]; norm_num
  have hD4_pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hsrD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hsrpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsrx : Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) =
      Real.sqrt 2 * Real.sqrt Real.pi / (D : ℝ) ^ (1 / 4 : ℝ) := by
    have hsq_sqD : Real.sqrt (Real.sqrt (D : ℝ)) = (D : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD_pos.le]; norm_num
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), hsq_sqD]
  rw [hL1_eq, hsrx]
  field_simp [hsrD_pos.ne', hsrpi_pos.ne', hsr2_pos.ne', hD4_pos.ne']
  rw [hD_q, Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
  ring

private lemma primeEX_continuum_envelope_of_dirichletBound (k D : ℕ) (hD2 : 2 ≤ D)
    {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    {h wD L1 δ B_dir : ℝ} (_hh : 0 < h) (hwD : 0 < wD) (_hL1 : 0 < L1) (hδ : 1 / 2 < δ)
    (hL1_eq : h = wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi))
    (hB_sum : Summable (fun n : ℕ =>
      ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2)))))
    (hB_le : (∑' n : ℕ, ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) *
      ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2)))) ≤ B_dir)
    (hcond : (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (δ / Real.exp 1) ^ δ * B_dir *
      (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (1 / 2 - δ) / (2 * δ) ^ k < L1) :
    ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < completePrimeExMDTower k D h wD χZ v := by
  intro v ⟨hv0, hv1⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hδ0 : 0 < δ := lt_trans (by norm_num) hδ
  set xD : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ)
  have hxD_pos : 0 < xD := by dsimp only [xD]; positivity
  set M_k : ℝ := ((δ / Real.exp 1) ^ δ / δ ^ k) * (xD ^ (-δ)) * Real.sqrt v
  have hM_nn : 0 ≤ M_k := by dsimp only [M_k]; positivity
  have hterm_le : ∀ n : ℕ,
      ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))) ≤
        M_k * ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) := fun n => by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hr_nn : 0 ≤ (completePrimeExEpsteinSum χZ (n + 1) : ℝ) := by
      exact_mod_cast (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hχ).1 (n + 1) (Nat.succ_pos n)
    set y_n : ℝ := Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))
    have hy_pos : 0 < y_n := by dsimp only [y_n]; positivity
    have hy_sq : y_n ^ 2 = ((n + 1 : ℕ) : ℝ) * xD / v := by
      dsimp only [y_n, xD]; rw [Real.sq_sqrt (by positivity)]; ring
    have her := iterErfcR_power_majorant_all_delta k hδ0 hy_pos
    have hy_rpow : (y_n ^ 2) ^ (-δ) = ((n + 1 : ℕ) : ℝ) ^ (-δ) * xD ^ (-δ) * v ^ δ := by
      rw [hy_sq, Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hv0.le δ,
        Real.mul_rpow hn_pos.le hxD_pos.le, inv_div, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hxD_pos.le]
      ring
    have hv_pow : v ^ δ ≤ Real.sqrt v := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hv0 hv1 hδ.le
    have hn_comb : ((n + 1 : ℕ) : ℝ) ^ (-δ) / Real.sqrt ((n + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; ring
    rw [hy_rpow] at her
    calc ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * iterErfcR k y_n
        ≤ ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            (((δ / Real.exp 1) ^ δ / δ ^ k) * (((n + 1 : ℕ) : ℝ) ^ (-δ) * xD ^ (-δ) * v ^ δ)) :=
          mul_le_mul_of_nonneg_left her (div_nonneg hr_nn (Real.sqrt_nonneg _))
      _ ≤ ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            (((δ / Real.exp 1) ^ δ / δ ^ k) * (((n + 1 : ℕ) : ℝ) ^ (-δ) * xD ^ (-δ) * Real.sqrt v)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hv_pow (by positivity)) (by positivity))
            (div_nonneg hr_nn (Real.sqrt_nonneg _))
      _ = M_k * ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) := by
          dsimp only [M_k]; rw [← hn_comb]; ring
  have hser := completePrimeExMDTower_eq_exact_series k hD2 hχ.map_one habs h wD hv0
  have hsum_le : (∑' n : ℕ, ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) ≤
      M_k * B_dir := by
    refine (hser.1.tsum_le_tsum hterm_le (hB_sum.mul_left M_k)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hB_le hM_nn
  have hpref_pos : 0 < wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by positivity
  have hz2 := tsum_moebius_div_sq_eq_inv_zetaTwo
  have hinv_pos : 0 < ((riemannZeta 2)⁻¹).re := hz2.2.2.1
  have hz2_pos : 0 < (riemannZeta 2).re := by by_contra hle; nlinarith [hz2.2.2.2]
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have halg := epsteinClassNumber_scale_relation hD2 wD L1 h hL1_eq
  have hL_eq : (2 : ℝ) ^ k * (2 * h * ((riemannZeta 2)⁻¹).re) * Real.sqrt v =
      (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * Real.sqrt v *
        ((2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * L1 / Real.sqrt xD) := by
    rw [halg]; dsimp only [xD]; ring
  have hR_eq : (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * (M_k * B_dir) =
      (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * Real.sqrt v *
        (((δ / Real.exp 1) ^ δ / δ ^ k) * B_dir * xD ^ (-δ)) := by
    dsimp only [M_k]; ring
  have hgap : ((δ / Real.exp 1) ^ δ / δ ^ k) * B_dir * xD ^ (-δ) <
      (2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) * L1 / Real.sqrt xD := by
    have hcoeff_pos : 0 < (2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) / Real.sqrt xD := by positivity
    have hinv_mul : ((riemannZeta 2)⁻¹).re * (riemannZeta 2).re = 1 := hz2.2.2.2
    have hx_split : xD ^ (1 / 2 - δ) = Real.sqrt xD * xD ^ (-δ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxD_pos, sub_eq_add_neg]
    have hmul_lt := mul_lt_mul_of_pos_left hcond hcoeff_pos
    have hLHS_eq : ((2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) / Real.sqrt xD) *
        ((riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (δ / Real.exp 1) ^ δ * B_dir *
          xD ^ (1 / 2 - δ) / (2 * δ) ^ k) =
        ((δ / Real.exp 1) ^ δ / δ ^ k) * B_dir * xD ^ (-δ) := by
      have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have hdk : δ ^ k ≠ 0 := pow_ne_zero _ hδ0.ne'
      have hsrx0 : Real.sqrt xD ≠ 0 := (Real.sqrt_pos.mpr hxD_pos).ne'
      rw [hx_split, mul_pow]
      calc ((2 : ℝ) ^ k * ((riemannZeta 2)⁻¹).re * (2 / Real.sqrt Real.pi) / Real.sqrt xD) *
            ((riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (δ / Real.exp 1) ^ δ * B_dir *
              (Real.sqrt xD * xD ^ (-δ)) / ((2 : ℝ) ^ k * δ ^ k))
          = (((riemannZeta 2)⁻¹).re * (riemannZeta 2).re) * ((2 : ℝ) ^ k / (2 : ℝ) ^ k) *
              ((2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2)) * (Real.sqrt xD / Real.sqrt xD) *
              (((δ / Real.exp 1) ^ δ / δ ^ k) * B_dir * xD ^ (-δ)) := by ring
        _ = ((δ / Real.exp 1) ^ δ / δ ^ k) * B_dir * xD ^ (-δ) := by
            rw [hinv_mul, div_self h2k, div_self hsrx0, show (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 by
              field_simp [hsqpi.ne']]
            ring
    rw [hLHS_eq] at hmul_lt
    exact hmul_lt.trans_eq (by ring)
  have h1 := mul_le_mul_of_nonneg_left hsum_le hpref_pos.le
  have h2 := mul_lt_mul_of_pos_left hgap (mul_pos hpref_pos (Real.sqrt_pos.mpr hv0))
  linarith [hser.2, hL_eq, hR_eq]

/-- **Universal All-Discriminant Continuum Positivity (`GRH47a.1` — Batch 16 `T3` Theorem):**
    1. For ANY `D ≥ 2`, `QuadMultCharZ χZ`, `δ > 1/2`, and depth `k` satisfying Batch 16's explicit inequality
       `(ζ(2)).re (√π/2) (δ/e)^δ (∑' a, (a+1)^{-(δ+1/2)})^2 (2π/√D)^{1/2-δ} / (2δ)^k < L1`,
       **every** `v ∈ (0, 1]` satisfies `0 < completePrimeExMDTower k D h wD χZ v`;
    2. Explicit `δ = 1` corollary (`∑ n^{-3/2} ≤ 3 ⇒ ≤ 9`):
       `9 ((ζ(2)).re √π / 2) / (e L1 √xD) < 2^k` guarantees `0 < M_D^{PX,(k+1)}(v)` ∀ `v ∈ (0, 1]`. -/
theorem completePrimeExMDTower_uniform_continuum_positivity (k D : ℕ) (hD2 : 2 ≤ D)
    {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    {h wD L1 : ℝ} (hh : 0 < h) (hwD : 0 < wD) (hL1 : 0 < L1)
    (hL1_eq : h = wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi)) :
    (∀ {δ : ℝ}, 1 / 2 < δ →
      (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (δ / Real.exp 1) ^ δ *
        (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) ^ 2 *
        (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (1 / 2 - δ) / (2 * δ) ^ k < L1 →
      ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < completePrimeExMDTower k D h wD χZ v) ∧
    (9 * ((riemannZeta 2).re * (Real.sqrt Real.pi / 2)) /
        (Real.exp 1 * L1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) < (2 : ℝ) ^ k →
      ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < completePrimeExMDTower k D h wD χZ v) := by
  have hgen : ∀ {δ : ℝ}, 1 / 2 < δ →
      (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (δ / Real.exp 1) ^ δ *
        (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) ^ 2 *
        (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (1 / 2 - δ) / (2 * δ) ^ k < L1 →
      ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < completePrimeExMDTower k D h wD χZ v := fun {δ} hδ hcond => by
    have htau := tsum_tau_div_rpow_le_sq (by linarith : 1 < δ + 1 / 2)
    have hrpx_sum : Summable (fun n : ℕ =>
        (completePrimeExEpsteinSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) := by
      refine htau.1.of_nonneg_of_le (fun n => by
        have := (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hχ).1 (n + 1) (Nat.succ_pos n)
        exact mul_nonneg (by exact_mod_cast this) (by positivity)) fun n => ?_
      have hdom := completePrimeExEpsteinSum_le_epsteinDivisorSum_le_tau hχ habs (Nat.succ_pos n)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdom.2.1.trans hdom.2.2) (by positivity)
    have hrpx_le : (∑' n : ℕ, (completePrimeExEpsteinSum χZ (n + 1) : ℝ) *
        ((n + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) ≤
        (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-(δ + 1 / 2))) ^ 2 := by
      refine (hrpx_sum.tsum_le_tsum (fun n => ?_) htau.1).trans htau.2
      have hdom := completePrimeExEpsteinSum_le_epsteinDivisorSum_le_tau hχ habs (Nat.succ_pos n)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdom.2.1.trans hdom.2.2) (by positivity)
    exact primeEX_continuum_envelope_of_dirichletBound k D hD2 hχ habs hh hwD hL1 hδ hL1_eq hrpx_sum hrpx_le hcond
  refine ⟨hgen, fun hk => ?_⟩
  have hτ_le9 : (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2))) ^ 2 ≤ 9 := by
    have hle3 : ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2)) ≤ 3 := by
      have h32 : ∀ a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2)) = ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        fun a => by congr 1; norm_num
      simp_rw [h32]
      exact tsum_inv_rpow_three_halves_le_three.2
    have hnn : 0 ≤ ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2)) := tsum_nonneg fun _ => by positivity
    nlinarith
  have hxD_pos : 0 < 2 * Real.pi / Real.sqrt (D : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hz2_pos : 0 < (riemannZeta 2).re := by
    have hz := tsum_moebius_div_sq_eq_inv_zetaTwo.2.2
    by_contra hle; nlinarith [hz.2]
  have hrhs : (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * ((1 : ℝ) / Real.exp 1) ^ (1 : ℝ) *
      (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2))) ^ 2 *
      (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (1 / 2 - (1 : ℝ)) / (2 * (1 : ℝ)) ^ k ≤
      9 * ((riemannZeta 2).re * (Real.sqrt Real.pi / 2)) /
        ((Real.exp 1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) * (2 : ℝ) ^ k) := by
    rw [Real.rpow_one, show (1 / 2 - (1 : ℝ)) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hxD_pos.le,
      ← Real.sqrt_eq_rpow, show (2 * (1 : ℝ)) ^ k = (2 : ℝ) ^ k by norm_num]
    have hstep1 : (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (1 / Real.exp 1) *
        (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + 1 / 2))) ^ 2 * (Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)))⁻¹ ≤
        (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (1 / Real.exp 1) * 9 *
          (Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)))⁻¹ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le9 (by positivity)) (by positivity)
    refine (div_le_div_of_nonneg_right hstep1 h2k_pos.le).trans_eq ?_
    ring
  have hk_lt : 9 * ((riemannZeta 2).re * (Real.sqrt Real.pi / 2)) /
      ((Real.exp 1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) * (2 : ℝ) ^ k) < L1 := by
    have hden_pos : 0 < Real.exp 1 * L1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) := by positivity
    have hmul := (div_lt_iff₀ hden_pos).mp hk
    rw [div_lt_iff₀ (by positivity)]
    linarith [hmul]
  exact hgen (by norm_num : (1 / 2 : ℝ) < 1) (lt_of_le_of_lt hrhs hk_lt)

/-- **Native-EFT Split-Desert `4^{-k}` Continuum Theorem (`GRH47a.2`):**
    Whenever every prime `p < P_split` (`2 ≤ P_split`) is inert (`χZ p = -1`), Split-Desert Collapse
    (`r_D^{PX}(1) = 1` and `r_D^{PX}(2..P_split - 1) = 0`) improves the `δ = 2` Dirichlet factor from
    `9` to `1 + 9 / P_split` (strictly `4^{-k}` decay per integration depth `k`!):
    `((ζ(2)).re √π / 2) * (2 / e)^2 * (1 + 9 / P_split) * (2π/√D)^{-3/2} / L1 < 4^k ⇒ ∀ v ∈ (0, 1], 0 < M_D^{PX,(k+1)}(v)`. -/
theorem completePrimeExMDTower_split_desert_sharpened_continuum_positivity
    (k D P_split : ℕ) (hD2 : 2 ≤ D) (hP2 : 2 ≤ P_split)
    {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    (hdesert : ∀ p : ℕ, Nat.Prime p → p < P_split → χZ (p : ℤ) = -1)
    {h wD L1 : ℝ} (hh : 0 < h) (hwD : 0 < wD) (hL1 : 0 < L1)
    (hL1_eq : h = wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi))
    (hk : ((riemannZeta 2).re * (Real.sqrt Real.pi / 2)) * (2 / Real.exp 1) ^ 2 *
        (1 + 9 / (P_split : ℝ)) * (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (-(3 / 2 : ℝ)) / L1 < (4 : ℝ) ^ k) :
    ∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < completePrimeExMDTower k D h wD χZ v := by
  have hτ_32 := tsum_tau_div_rpow_le_sq (by norm_num : (1 : ℝ) < 3 / 2)
  have hτ_52 := tsum_tau_div_rpow_le_sq (by norm_num : (1 : ℝ) < (2 : ℝ) + 1 / 2)
  have hrpx_sum : Summable (fun n : ℕ =>
      (completePrimeExEpsteinSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2))) := by
    refine hτ_52.1.of_nonneg_of_le (fun n => by
      have := (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hχ).1 (n + 1) (Nat.succ_pos n)
      exact mul_nonneg (by exact_mod_cast this) (by positivity)) fun n => ?_
    have hdom := completePrimeExEpsteinSum_le_epsteinDivisorSum_le_tau hχ habs (Nat.succ_pos n)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdom.2.1.trans hdom.2.2) (by positivity)
  have hsplit := (hrpx_sum.sum_add_tsum_nat_add (P_split - 1)).symm
  have hvanish := (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hχ).2.2.2 P_split hdesert
  have hpref_eq : (∑ n ∈ Finset.range (P_split - 1),
      (completePrimeExEpsteinSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2))) = 1 := by
    have h0mem : 0 ∈ Finset.range (P_split - 1) := Finset.mem_range.mpr (by lia)
    rw [← Finset.add_sum_erase (Finset.range (P_split - 1)) _ h0mem]
    have hf0 : (completePrimeExEpsteinSum χZ (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2)) = 1 := by
      rw [zero_add, completePrimeExEpsteinSum_one hχ]; simp
    have herase : ∑ n ∈ (Finset.range (P_split - 1)).erase 0,
        (completePrimeExEpsteinSum χZ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn_gt : 1 < n + 1 := by have := (Finset.mem_erase.mp hn).1; lia
      have hn_lt : n + 1 < P_split := by have := Finset.mem_range.mp (Finset.mem_erase.mp hn).2; lia
      rw [hvanish (n + 1) hn_gt hn_lt]; simp
    rw [hf0, herase, add_zero]
  have htail_le : (∑' m : ℕ, (completePrimeExEpsteinSum χZ (m + (P_split - 1) + 1) : ℝ) *
      ((m + (P_split - 1) + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2))) ≤ 9 / (P_split : ℝ) := by
    have hP_pos : (0 : ℝ) < (P_split : ℝ) := by exact_mod_cast (by lia : 0 < P_split)
    have hterm_tail : ∀ m : ℕ,
        (completePrimeExEpsteinSum χZ (m + (P_split - 1) + 1) : ℝ) *
            ((m + (P_split - 1) + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2)) ≤
          (P_split : ℝ)⁻¹ * (((m + (P_split - 1) + 1).divisors.card : ℝ) *
            ((m + (P_split - 1) + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := fun m => by
      set N : ℕ := m + (P_split - 1) + 1
      have hNP : P_split ≤ N := by dsimp only [N]; lia
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
      have hdom := completePrimeExEpsteinSum_le_epsteinDivisorSum_le_tau hχ habs (by lia : 1 ≤ N)
      have hr_le : (completePrimeExEpsteinSum χZ N : ℝ) ≤ (N.divisors.card : ℝ) := by
        exact_mod_cast hdom.2.1.trans hdom.2.2
      have hinvN : (N : ℝ)⁻¹ ≤ (P_split : ℝ)⁻¹ := inv_anti₀ hP_pos (by exact_mod_cast hNP)
      have hrpow_N : (N : ℝ) ^ (-((2 : ℝ) + 1 / 2)) = (N : ℝ)⁻¹ * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]; congr 1; ring
      rw [hrpow_N]
      calc (completePrimeExEpsteinSum χZ N : ℝ) * ((N : ℝ)⁻¹ * (N : ℝ) ^ (-(3 / 2 : ℝ)))
          ≤ (N.divisors.card : ℝ) * ((P_split : ℝ)⁻¹ * (N : ℝ) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul hr_le (mul_le_mul_of_nonneg_right hinvN (by positivity)) (by positivity) (by positivity)
        _ = (P_split : ℝ)⁻¹ * ((N.divisors.card : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
    have hs_tail_PX : Summable (fun m : ℕ =>
        (completePrimeExEpsteinSum χZ (m + (P_split - 1) + 1) : ℝ) *
          ((m + (P_split - 1) + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2))) :=
      (summable_nat_add_iff (P_split - 1)).mpr hrpx_sum
    have hs_tail_tau : Summable (fun m : ℕ =>
        (P_split : ℝ)⁻¹ * (((m + (P_split - 1) + 1).divisors.card : ℝ) *
          ((m + (P_split - 1) + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      ((summable_nat_add_iff (P_split - 1)).mpr hτ_32.1).mul_left _
    have h1 := hs_tail_PX.tsum_le_tsum hterm_tail hs_tail_tau
    have hshift_le : (∑' m : ℕ, ((m + (P_split - 1) + 1).divisors.card : ℝ) *
        ((m + (P_split - 1) + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        ∑' n : ℕ, ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have h1' := ((hτ_32.1.sum_add_tsum_nat_add (P_split - 1)).symm)
      have hnn_sum : 0 ≤ ∑ n ∈ Finset.range (P_split - 1),
          ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith [h1']
    have h9 : ∑' n : ℕ, ((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 9 := by
      have h3 := tsum_inv_rpow_three_halves_le_three.2
      have hnn3 : 0 ≤ ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_nonneg fun _ => by positivity
      exact hτ_32.2.trans (by nlinarith)
    rw [tsum_mul_left] at h1
    calc (∑' m : ℕ, (completePrimeExEpsteinSum χZ (m + (P_split - 1) + 1) : ℝ) *
            ((m + (P_split - 1) + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2)))
        ≤ (P_split : ℝ)⁻¹ * ∑' m : ℕ, ((m + (P_split - 1) + 1).divisors.card : ℝ) *
            ((m + (P_split - 1) + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := h1
      _ ≤ (P_split : ℝ)⁻¹ * 9 := mul_le_mul_of_nonneg_left (hshift_le.trans h9) (by positivity)
      _ = 9 / (P_split : ℝ) := by ring
  have hB_le : (∑' n : ℕ, (completePrimeExEpsteinSum χZ (n + 1) : ℝ) *
      ((n + 1 : ℕ) : ℝ) ^ (-((2 : ℝ) + 1 / 2))) ≤ 1 + 9 / (P_split : ℝ) := by
    rw [hsplit, hpref_eq]; exact add_le_add le_rfl htail_le
  have hcond_2 : (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * ((2 : ℝ) / Real.exp 1) ^ (2 : ℝ) *
      (1 + 9 / (P_split : ℝ)) * (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (1 / 2 - (2 : ℝ)) / (2 * (2 : ℝ)) ^ k < L1 := by
    rw [show (2 : ℝ) * (2 : ℝ) = 4 by norm_num, show (1 / 2 - (2 : ℝ)) = -(3 / 2 : ℝ) by norm_num, Real.rpow_two]
    have h1 := (div_lt_iff₀ hL1).mp hk
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)).mpr (by linarith [h1])
  exact primeEX_continuum_envelope_of_dirichletBound k D hD2 hχ habs hh hwD hL1
    (by norm_num : (1 / 2 : ℝ) < 2) hL1_eq hrpx_sum hB_le hcond_2

end

#print axioms tsum_inv_rpow_three_halves_le_three
#print axioms tsum_tau_div_rpow_le_sq
#print axioms completePrimeExEpsteinSum_le_epsteinDivisorSum_le_tau
#print axioms iterErfcR_power_majorant_all_delta
#print axioms completePrimeExMDTower_uniform_continuum_positivity
#print axioms completePrimeExMDTower_split_desert_sharpened_continuum_positivity

end ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
