module

public import RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKThreeFourOneZeroFreeBridge

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims

@[expose] public section

/-!
# Universal All-`k` Hecke `3-4-1` Inequality & de la Vallée Poussin Zero-Free Strip (`H1`)
1. Universal all-`k` pure-pulse `3-4-1` log-derivative positivity & Euler-product norm bound.
2. All-`k` non-vanishing on `Re(s) = 1` via `DifferentiableAt.isBigO_sub` + `3-4-1`.
3. Universal de la Vallée Poussin zero-free strip `1 - 1 / (40000 log(k + |t| + 3)) ≤ Re(s)` (`∀ k ≥ 1`).
-/

private lemma heckeLogTermDeriv_bound_eps {m : ℕ} {s₀ : ℝ} (hs₀ : 1 < s₀) {y : ℂ} (hy : s₀ ≤ y.re) (p : Nat.Primes) :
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
  have hpow : (p.1 : ℝ) ^ ε * (p.1 : ℝ) ^ (-s₀) = ((p.1 : ℝ) ^ (1 + ε))⁻¹ := by rw [← Real.rpow_add hp_pos, ← Real.rpow_neg hp_pos.le]; congr 1; ring
  have hC0 : 0 ≤ 4 / (1 - (2 : ℝ) ^ (-s₀)) := div_nonneg (by norm_num) (by linarith)
  exact hbd1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (by positivity)) hC0).trans_eq (by rw [mul_assoc _ ((p.1 : ℝ) ^ ε), hpow]))

private lemma hecke_logDeriv_eq_tsum {k : ℕ} {s : ℂ} (hs : 1 < s.re) :
    (k = 0 → -deriv zetaQi s / zetaQi s = -∑' p : Nat.Primes, heckeLogTermDeriv 0 p s) ∧
    (1 ≤ k → -deriv (heckeLFunction k) s / heckeLFunction k s = -∑' p : Nat.Primes, heckeLogTermDeriv k p s) := by
  let s₀ : ℝ := (1 + s.re) / 2
  have hs₀_def : s₀ = (1 + s.re) / 2 := rfl
  have hs₀ : 1 < s₀ := by linarith [hs₀_def]
  have hs₀_s : s₀ < s.re := by linarith [hs₀_def]
  let ε : ℝ := (s₀ - 1) / 2
  have hε_def : ε = (s₀ - 1) / 2 := rfl
  have hu : Summable (fun p : Nat.Primes => (4 / (1 - (2 : ℝ) ^ (-s₀))) * ((1 / ε) * ((p.1 : ℝ) ^ (1 + ε))⁻¹)) :=
    (((Real.summable_nat_rpow_inv.mpr (by linarith [hs₀, hε_def] : 1 < 1 + ε)).subtype Nat.Prime).mul_left (1 / ε)).mul_left _
  have hhas : ∀ m : ℕ, HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, heckeLogTerm m p z) (∑' p : Nat.Primes, heckeLogTermDeriv m p s) s := fun m =>
    hasDerivAt_tsum_of_isPreconnected hu (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt s₀).isPreconnected
      (fun p y hy => by
        have hhd : ∀ (l : List (ℂ × ℕ)), (∀ cq ∈ l, ‖cq.1‖ = 1 ∧ 2 ≤ cq.2) →
            HasDerivAt (fun z => (l.map fun cq => negLogTerm cq.1 cq.2 z).sum) ((l.map fun cq => negLogTermDeriv cq.1 cq.2 y).sum) y := fun l hl => by
          induction l with | nil => simp [hasDerivAt_const] | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (negLogTerm_props (hl x List.mem_cons_self).1 (hl x List.mem_cons_self).2 (hs₀.trans hy)).2.2.2.2.1.add (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
        exact hhd _ fun cq hcq => let ⟨hc1, hq2, _⟩ := (heckePrimeFactors_specs m p).2.1 cq hcq; ⟨hc1, hq2⟩)
      (fun p y hy => heckeLogTermDeriv_bound_eps hs₀ (hy : s₀ < y.re).le p) hs₀_s (heckeLogTerm_summable hs) hs₀_s
  have hop : {z : ℂ | 1 < z.re} ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  refine ⟨fun hk0 => ?_, fun _ => ?_⟩
  · subst hk0; have hd := ((hhas 0).cexp).congr_of_eventuallyEq (Filter.eventually_of_mem hop fun _ hz => zetaQi_eq_exp_tsum_of_one_lt_re hz)
    rw [hd.deriv, ← zetaQi_eq_exp_tsum_of_one_lt_re hs]
    have hnz : zetaQi s ≠ 0 := by rw [zetaQi_eq_exp_tsum_of_one_lt_re hs]; exact Complex.exp_ne_zero _
    field_simp [hnz]
  · have hd := ((hhas k).cexp).congr_of_eventuallyEq (Filter.eventually_of_mem hop fun _ hz => heckeLFunction_eq_exp_tsum_of_one_lt_re k hz)
    rw [hd.deriv, ← heckeLFunction_eq_exp_tsum_of_one_lt_re k hs]
    have hnz : heckeLFunction k s ≠ 0 := by rw [heckeLFunction_eq_exp_tsum_of_one_lt_re k hs]; exact Complex.exp_ne_zero _
    field_simp [hnz]

private lemma hecke_pulse_341_split {c : ℂ} (hc : ‖c‖ = 1) {q : ℕ} (hq : 2 ≤ q) (σ t : ℝ) (m : ℕ) :
    let u := (c * (q : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ (m + 1)
    ‖u‖ = 1 ∧ (∀ (w : ℂ) (y : ℝ), ((w * (q : ℂ) ^ (-((σ : ℂ) + Complex.I * (y : ℂ)))) ^ (m + 1)).re =
      (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) * ((w * (q : ℂ) ^ (-(Complex.I * (y : ℂ)))) ^ (m + 1)).re) ∧
    (c ^ 2 * (q : ℂ) ^ (-(2 * Complex.I * (t : ℂ)))) ^ (m + 1) = u ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hqn : ‖(q : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by rw [Complex.norm_natCast_cpow_of_pos hq_pos]; simp [Complex.neg_re, Complex.mul_re]
  dsimp only
  refine ⟨by rw [norm_pow, norm_mul, hc, hqn, one_mul, one_pow], fun w y => ?_, ?_⟩
  · rw [mul_pow, neg_add, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hq_pos.ne'), mul_pow]
    have hre : (((q : ℂ) ^ (-(σ : ℂ))) ^ (m + 1)) = ((((q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) : ℝ)) : ℂ) := by
      rw [← Complex.cpow_nat_mul, show ((m + 1 : ℕ) : ℂ) * -(σ : ℂ) = ((-((m + 1 : ℕ) : ℝ) * σ : ℝ) : ℂ) by push_cast; ring,
        show (q : ℂ) = ((q : ℝ) : ℂ) from rfl, ← Complex.ofReal_cpow (Nat.cast_nonneg q)]
    rw [hre, show w ^ (m + 1) * ((((q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) * ((q : ℂ) ^ (-(Complex.I * (y : ℂ)))) ^ (m + 1)) =
      (((q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) * ((w * (q : ℂ) ^ (-(Complex.I * (y : ℂ)))) ^ (m + 1)) by push_cast; ring, Complex.re_ofReal_mul]
  · rw [← pow_mul (c * _), mul_pow, mul_pow, ← pow_mul c 2 (m + 1), mul_comm 2 (m + 1), ← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul]
    congr 1; congr 1; push_cast; ring

private lemma hecke_341_prime_tsum_nonneg {k : ℕ} {σ : ℝ} (hσ : 1 < σ) (t : ℝ) (g : ℂ → ℕ → ℂ → ℂ)
    (hsum : ∀ m (z : ℂ), 1 < z.re → Summable (fun p : Nat.Primes => ((heckePrimeFactors m p).map fun cq => g cq.1 cq.2 z).sum))
    (hloc : ∀ {c : ℂ}, ‖c‖ = 1 → ∀ {q : ℕ}, 2 ≤ q → 0 ≤ 3 * (g 1 q (σ : ℂ)).re + 4 * (g c q ((σ : ℂ) + Complex.I * (t : ℂ))).re + (g (c ^ 2) q ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re) :
    0 ≤ 3 * (∑' p : Nat.Primes, ((heckePrimeFactors 0 p).map fun cq => g cq.1 cq.2 (σ : ℂ)).sum).re +
        4 * (∑' p : Nat.Primes, ((heckePrimeFactors k p).map fun cq => g cq.1 cq.2 ((σ : ℂ) + Complex.I * (t : ℂ))).sum).re +
        (∑' p : Nat.Primes, ((heckePrimeFactors (2 * k) p).map fun cq => g cq.1 cq.2 ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).sum).re := by
  have H0 := hsum 0 (σ : ℂ) (by simpa using hσ); have H1 := hsum k ((σ : ℂ) + Complex.I * (t : ℂ)) (by simp [hσ]); have H2 := hsum (2 * k) ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) (by simp [hσ])
  rw [← (Complex.hasSum_re H0.hasSum).tsum_eq, ← (Complex.hasSum_re H1.hasSum).tsum_eq, ← (Complex.hasSum_re H2.hasSum).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  have r0 := (Complex.hasSum_re H0.hasSum).summable.mul_left 3; have r1 := (Complex.hasSum_re H1.hasSum).summable.mul_left 4; have r2 := (Complex.hasSum_re H2.hasSum).summable
  rw [← r0.tsum_add r1, ← (r0.add r1).tsum_add r2]; refine tsum_nonneg fun p => ?_
  have hre : ∀ (l : List (ℂ × ℕ)) (z : ℂ), ((l.map fun cq => g cq.1 cq.2 z).sum).re = (l.map fun cq => (g cq.1 cq.2 z).re).sum := fun l z => by
    induction l with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, Complex.add_re] at *; linarith
  rw [hre, hre, hre, (heckePrimeFactors_specs k p).2.2.2, (heckePrimeFactors_specs k p).2.2.1]
  rw [show 3 * (((heckePrimeFactors k p).map fun cq => (1, cq.2)).map fun cq => (g cq.1 cq.2 (σ : ℂ)).re).sum + 4 * ((heckePrimeFactors k p).map fun cq => (g cq.1 cq.2 ((σ : ℂ) + Complex.I * (t : ℂ))).re).sum +
    (((heckePrimeFactors k p).map fun cq => (cq.1 ^ 2, cq.2)).map fun cq => (g cq.1 cq.2 ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re).sum =
    ((heckePrimeFactors k p).map fun cq => 3 * (g 1 cq.2 (σ : ℂ)).re + 4 * (g cq.1 cq.2 ((σ : ℂ) + Complex.I * (t : ℂ))).re + (g (cq.1 ^ 2) cq.2 ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re).sum by
      induction (heckePrimeFactors k p) with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith]
  exact List.sum_nonneg fun r hr => by obtain ⟨cq, hcq, rfl⟩ := List.mem_map.mp hr; obtain ⟨hc1, hq2, _⟩ := (heckePrimeFactors_specs k p).2.1 cq hcq; exact hloc hc1 hq2

/-- **Universal All-`k` Pure-Pulse `3-4-1` Log-Derivative Inequality (`k ≥ 1`, `σ > 1`, `t : ℝ`):** -/
theorem hecke_three_four_one_logDeriv_nonneg {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv zetaQi (σ : ℂ) / zetaQi (σ : ℂ)).re +
        4 * (-deriv (heckeLFunction k) ((σ : ℂ) + Complex.I * (t : ℂ)) / heckeLFunction k ((σ : ℂ) + Complex.I * (t : ℂ))).re +
        (-deriv (heckeLFunction (2 * k)) ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) / heckeLFunction (2 * k) ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re := by simp [hσ]
  rw [(hecke_logDeriv_eq_tsum hs0).1 rfl, (hecke_logDeriv_eq_tsum hs1).2 hk, (hecke_logDeriv_eq_tsum hs2).2 (by linarith)]
  have hts_neg : ∀ m z, -∑' p : Nat.Primes, heckeLogTermDeriv m p z = ∑' p : Nat.Primes, ((heckePrimeFactors m p).map fun cq => -negLogTermDeriv cq.1 cq.2 z).sum := fun m z => by
    rw [← tsum_neg]; exact tsum_congr fun p => by unfold heckeLogTermDeriv; induction (heckePrimeFactors m p) with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [neg_add, ih]
  rw [hts_neg, hts_neg, hts_neg]
  refine hecke_341_prime_tsum_nonneg hσ t (fun c q z => -negLogTermDeriv c q z) (fun m z hz => ?_) (fun {c} hc {q} hq => ?_)
  · let s₀ := (1 + z.re) / 2
    have hs₀_def : s₀ = (1 + z.re) / 2 := rfl
    have hs₀ : 1 < s₀ := by linarith [hs₀_def]
    let ε := (s₀ - 1) / 2
    have hε_def : ε = (s₀ - 1) / 2 := rfl
    refine Summable.of_norm_bounded (g := fun p : Nat.Primes => (4 / (1 - (2 : ℝ) ^ (-s₀))) * ((1 / ε) * ((p.1 : ℝ) ^ (1 + ε))⁻¹))
      ((((Real.summable_nat_rpow_inv.mpr (by linarith [hs₀, hε_def] : 1 < 1 + ε)).subtype Nat.Prime).mul_left (1 / ε)).mul_left _) fun p => ?_
    rw [show ((heckePrimeFactors m p).map fun cq => -negLogTermDeriv cq.1 cq.2 z).sum = -heckeLogTermDeriv m p z by
      unfold heckeLogTermDeriv; induction (heckePrimeFactors m p) with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [neg_add, ih], norm_neg]
    exact heckeLogTermDeriv_bound_eps hs₀ (by linarith [hs₀_def] : s₀ ≤ z.re) p
  · have g0 := (negLogTerm_props (norm_one : ‖(1 : ℂ)‖ = 1) hq hs0).2.2.2.2.2.1; have g1 := (negLogTerm_props hc hq hs1).2.2.2.2.2.1; have g2 := (negLogTerm_props (by rw [norm_pow, hc, one_pow] : ‖c ^ 2‖ = 1) hq hs2).2.2.2.2.2.1
    rw [← (Complex.hasSum_re g0).tsum_eq, ← (Complex.hasSum_re g1).tsum_eq, ← (Complex.hasSum_re g2).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
    have r0 := (Complex.hasSum_re g0).summable.mul_left 3; have r1 := (Complex.hasSum_re g1).summable.mul_left 4; have r2 := (Complex.hasSum_re g2).summable
    rw [← r0.tsum_add r1, ← (r0.add r1).tsum_add r2]; refine tsum_nonneg fun m => ?_
    obtain ⟨hu_n, hsp, hu_sq⟩ := hecke_pulse_341_split hc hq σ t m
    have h0' : ((Real.log (q : ℝ) : ℂ) * ((1 : ℂ) * (q : ℂ) ^ (-(σ : ℂ))) ^ (m + 1)).re = Real.log (q : ℝ) * (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) := by
      have := hsp 1 0; simp only [Complex.ofReal_zero, mul_zero, add_zero, neg_zero, Complex.cpow_zero, mul_one, one_pow, Complex.one_re] at this; rw [Complex.re_ofReal_mul, this]
    have h1' : ((Real.log (q : ℝ) : ℂ) * (c * (q : ℂ) ^ (-((σ : ℂ) + Complex.I * (t : ℂ)))) ^ (m + 1)).re =
        Real.log (q : ℝ) * (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) * ((c * (q : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ (m + 1)).re := by rw [Complex.re_ofReal_mul, hsp c t]; ring
    have h2' : ((Real.log (q : ℝ) : ℂ) * (c ^ 2 * (q : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * (t : ℂ)))) ^ (m + 1)).re =
        Real.log (q : ℝ) * (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) * (((c * (q : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ (m + 1)) ^ 2).re := by
      rw [Complex.re_ofReal_mul, show (σ : ℂ) + 2 * Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * (((2 * t : ℝ) : ℂ)) by push_cast; ring, hsp (c ^ 2) (2 * t),
        show Complex.I * ((2 * t : ℝ) : ℂ) = 2 * Complex.I * (t : ℂ) by push_cast; ring, hu_sq]; ring
    rw [h0', h1', h2']
    have hnn : 0 ≤ Real.log (q : ℝ) * (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) := mul_nonneg (Real.log_nonneg (by exact_mod_cast (by linarith : 1 ≤ q))) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    nlinarith [three_four_one_re_unit_nonneg hu_n]

/-- **Universal All-`k` Product `3-4-1` Bound (`1 ≤ ‖ζ_{ℚ(i)}(σ)‖^3 ‖L(σ+it, ψ_k)‖^4 ‖L(σ+2it, ψ_{2k})‖`):** -/
theorem hecke_three_four_one_norm_prod_ge_one {k : ℕ} (_hk : 1 ≤ k) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖zetaQi (σ : ℂ)‖ ^ 3 * ‖heckeLFunction k ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 * ‖heckeLFunction (2 * k) ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re := by simp [hσ]
  rw [zetaQi_eq_exp_tsum_of_one_lt_re hs0, heckeLFunction_eq_exp_tsum_of_one_lt_re k hs1, heckeLFunction_eq_exp_tsum_of_one_lt_re (2 * k) hs2,
    Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.one_le_exp ?_; push_cast
  refine hecke_341_prime_tsum_nonneg hσ t negLogTerm (fun m _ hz => heckeLogTerm_summable hz) fun {c} hc {q} hq => ?_
  have g0 := (negLogTerm_props (norm_one : ‖(1 : ℂ)‖ = 1) hq hs0).2.2.2.1; have g1 := (negLogTerm_props hc hq hs1).2.2.2.1; have g2 := (negLogTerm_props (by rw [norm_pow, hc, one_pow] : ‖c ^ 2‖ = 1) hq hs2).2.2.2.1
  rw [← (Complex.hasSum_re g0).tsum_eq, ← (Complex.hasSum_re g1).tsum_eq, ← (Complex.hasSum_re g2).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  have s0 := (Complex.hasSum_re g0).summable.mul_left 3; have s1 := (Complex.hasSum_re g1).summable.mul_left 4; have s2 := (Complex.hasSum_re g2).summable
  rw [← s0.tsum_add s1, ← (s0.add s1).tsum_add s2]; refine tsum_nonneg fun m => ?_
  obtain ⟨hu_n, hsp, hu_sq⟩ := hecke_pulse_341_split hc hq σ t m
  have h0' : (((1 : ℂ) * (q : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re = (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) / (m + 1 : ℝ) := by
    have := hsp 1 0; simp only [Complex.ofReal_zero, mul_zero, add_zero, neg_zero, Complex.cpow_zero, mul_one, one_pow, Complex.one_re] at this
    rw [div_eq_mul_inv, show (((m + 1 : ℕ) : ℂ))⁻¹ = (((m + 1 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, mul_comm _ (((m + 1 : ℝ)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul, this]; ring
  have h1' : ((c * (q : ℂ) ^ (-((σ : ℂ) + Complex.I * (t : ℂ)))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re =
      (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) / (m + 1 : ℝ) * ((c * (q : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ (m + 1)).re := by
    rw [div_eq_mul_inv, show (((m + 1 : ℕ) : ℂ))⁻¹ = (((m + 1 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, mul_comm _ (((m + 1 : ℝ)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul, hsp c t]; ring
  have h2' : ((c ^ 2 * (q : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * (t : ℂ)))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)).re =
      (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) / (m + 1 : ℝ) * (((c * (q : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ (m + 1)) ^ 2).re := by
    rw [div_eq_mul_inv, show (((m + 1 : ℕ) : ℂ))⁻¹ = (((m + 1 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, mul_comm _ (((m + 1 : ℝ)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul,
      show (σ : ℂ) + 2 * Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * (((2 * t : ℝ) : ℂ)) by push_cast; ring, hsp (c ^ 2) (2 * t),
      show Complex.I * ((2 * t : ℝ) : ℂ) = 2 * Complex.I * (t : ℂ) by push_cast; ring, hu_sq]; ring
  rw [h0', h1', h2']
  have hnn : 0 ≤ (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * σ) / (m + 1 : ℝ) := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (by positivity)
  nlinarith [three_four_one_re_unit_nonneg hu_n]

private lemma heckeLFunction_norm_ge_of_one_lt_re {m : ℕ} {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (y : ℝ) :
    (σ - 1) / 12 ≤ ‖heckeLFunction m ((σ : ℂ) + Complex.I * (y : ℂ))‖ := by
  set s := (σ : ℂ) + Complex.I * (y : ℂ)
  have hs : 1 < s.re := by simp [s, hσ1]
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ1
  have hsum_le : -(∑' p : Nat.Primes, (heckeLogTerm 0 p (σ : ℂ)).re) ≤ ∑' p : Nat.Primes, (heckeLogTerm m p s).re := by
    rw [← tsum_neg]; refine Summable.tsum_le_tsum (fun p => ?_) (Complex.hasSum_re (heckeLogTerm_summable hs0).hasSum).summable.neg (Complex.hasSum_re (heckeLogTerm_summable hs).hasSum).summable
    have hre : ∀ m' z, (heckeLogTerm m' p z).re = ((heckePrimeFactors m' p).map fun cq => (negLogTerm cq.1 cq.2 z).re).sum := fun m' z => by
      unfold heckeLogTerm; induction (heckePrimeFactors m' p) with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, Complex.add_re] at *; linarith
    rw [hre, hre, (heckePrimeFactors_specs m p).2.2.2, ← sub_nonneg, sub_neg_eq_add]
    rw [show ((heckePrimeFactors m p).map fun cq => (negLogTerm cq.1 cq.2 s).re).sum + (((heckePrimeFactors m p).map fun cq => (1, cq.2)).map fun cq => (negLogTerm cq.1 cq.2 (σ : ℂ)).re).sum =
      ((heckePrimeFactors m p).map fun cq => (negLogTerm 1 cq.2 (σ : ℂ)).re + (negLogTerm cq.1 cq.2 s).re).sum by
        induction (heckePrimeFactors m p) with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith]
    refine List.sum_nonneg fun r hr => ?_; obtain ⟨cq, hcq, rfl⟩ := List.mem_map.mp hr; obtain ⟨hc1, hq2, _⟩ := (heckePrimeFactors_specs m p).2.1 cq hcq
    obtain ⟨hnorm, _, hne1, _, _, _, _⟩ := negLogTerm_props hc1 hq2 hs; obtain ⟨hnorm0, hlt0, _, _, _, _, _⟩ := negLogTerm_props (norm_one : ‖(1 : ℂ)‖ = 1) hq2 hs0
    have hr_lt : (cq.2 : ℝ) ^ (-σ) < 1 := by rw [hnorm0, Complex.ofReal_re] at hlt0; exact hlt0
    have hs_re : s.re = σ := by simp [s]
    have h1_ub : ‖1 - cq.1 * (cq.2 : ℂ) ^ (-s)‖ ≤ 1 + (cq.2 : ℝ) ^ (-σ) :=
      (norm_sub_le (1 : ℂ) _).trans_eq (by rw [norm_one, hnorm, hs_re])
    have h1_mul : ‖1 - cq.1 * (cq.2 : ℂ) ^ (-s)‖ ≤ (1 - (cq.2 : ℝ) ^ (-σ))⁻¹ :=
      h1_ub.trans (by rw [← one_div, le_div_iff₀ (sub_pos.mpr hr_lt)]; nlinarith [sq_nonneg ((cq.2 : ℝ) ^ (-σ))])
    have hre_0 : (negLogTerm 1 cq.2 (σ : ℂ)).re = -Real.log (1 - (cq.2 : ℝ) ^ (-σ)) := by
      unfold negLogTerm; rw [Complex.neg_re, Complex.log_re, one_mul,
        show 1 - (cq.2 : ℂ) ^ (-(σ : ℂ)) = ((1 - (cq.2 : ℝ) ^ (-σ) : ℝ) : ℂ) by rw [show (cq.2 : ℂ) = ((cq.2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hr_lt).le]
    have hlog_le := Real.log_le_log (norm_pos_iff.mpr hne1) h1_mul; rw [Real.log_inv] at hlog_le
    rw [hre_0, negLogTerm, Complex.neg_re, Complex.log_re]; linarith
  have hexp_ge : ‖zetaQi (σ : ℂ)‖⁻¹ ≤ ‖heckeLFunction m s‖ := by
    rw [zetaQi_eq_exp_tsum_of_one_lt_re hs0, heckeLFunction_eq_exp_tsum_of_one_lt_re m hs, Complex.norm_exp, Complex.norm_exp, ← Real.exp_neg,
      ← (Complex.hasSum_re (heckeLogTerm_summable hs0).hasSum).tsum_eq, ← (Complex.hasSum_re (heckeLogTerm_summable hs).hasSum).tsum_eq]
    exact Real.exp_le_exp.mpr hsum_le
  calc (σ - 1) / 12 = (12 / (σ - 1))⁻¹ := by rw [inv_div]
    _ ≤ ‖zetaQi (σ : ℂ)‖⁻¹ := inv_anti₀ (norm_pos_iff.mpr (by rw [zetaQi_eq_exp_tsum_of_one_lt_re hs0]; exact Complex.exp_ne_zero _)) (zetaQi_norm_le_and_ge hσ1 hσ2).2.1
    _ ≤ ‖heckeLFunction m s‖ := hexp_ge

/-- **All-`k` Non-Vanishing on `Re(s) = 1`:** `heckeLFunction k (1 + t * I) ≠ 0` for all `k ≥ 1, t : ℝ`. -/
theorem heckeLFunction_ne_zero_of_re_eq_one {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    heckeLFunction k ((1 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hz0; set s₀ : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp (heckeLFunction_analyticOnNhd hk s₀ (by simp [s₀]; norm_num)).differentiableAt.isBigO_sub
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hC_ev
  let C₁ := max C 1; let M₂ := max (192 * ((2 * k : ℕ) : ℝ) * (2 + 2 * |t|)) 1
  let δ := min (1 / 2) (min (δ₀ / 2) (1 / (2 * 12 ^ 3 * C₁ ^ 4 * M₂))); let σ := 1 + δ
  have hσ_def : σ = 1 + δ := rfl
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _); have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have hσ1 : 1 < σ := by linarith [hσ_def]
  have hσ2 : σ ≤ 2 := by linarith [hσ_def, hδ_le]
  have hdist : dist ((σ : ℂ) + Complex.I * (t : ℂ)) s₀ < δ₀ := by
    rw [dist_eq_norm, show (σ : ℂ) + Complex.I * (t : ℂ) - s₀ = (δ : ℂ) by push_cast [s₀, σ]; ring, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hLk : ‖heckeLFunction k ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ C₁ * δ := by
    have h1 := hball hdist
    rw [hz0, sub_zero, show (σ : ℂ) + Complex.I * (t : ℂ) - s₀ = (δ : ℂ) by push_cast [s₀, σ]; ring, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
  have hL2k : ‖heckeLFunction (2 * k) ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ ≤ M₂ := by
    have hbd := heckeLFunction_norm_le_of_half_lt_re (by linarith : 1 ≤ 2 * k) (by simp; linarith : 1 / 2 < ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re)
    have hre_s2 : ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re = σ := by simp
    rw [hre_s2] at hbd
    have hn : ‖(σ : ℂ) + 2 * Complex.I * (t : ℂ)‖ ≤ 2 + 2 * |t| := (norm_add_le _ _).trans (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_assoc, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith)
    calc ‖heckeLFunction (2 * k) ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖
        ≤ 96 * ((2 * k : ℕ) : ℝ) * ‖(σ : ℂ) + 2 * Complex.I * (t : ℂ)‖ / (σ - 1 / 2) := hbd
      _ ≤ 96 * ((2 * k : ℕ) : ℝ) * (2 + 2 * |t|) / (1 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn (by positivity)) (by norm_num) (by linarith)
      _ = 192 * ((2 * k : ℕ) : ℝ) * (2 + 2 * |t|) := by ring
      _ ≤ M₂ := le_max_left _ _
  have hζ := (zetaQi_norm_le_and_ge hσ1 hσ2).2.1; rw [show σ - 1 = δ by dsimp only [σ]; ring] at hζ
  have hprod := hecke_three_four_one_norm_prod_ge_one hk hσ1 t
  have hle : ‖zetaQi (σ : ℂ)‖ ^ 3 * ‖heckeLFunction k ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 * ‖heckeLFunction (2 * k) ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ ≤ 1 / 2 := by
    calc _ ≤ (12 / δ) ^ 3 * (C₁ * δ) ^ 4 * M₂ := by gcongr
      _ = (12 ^ 3 * C₁ ^ 4 * M₂) * δ := by field_simp [hδ.ne']
      _ ≤ (12 ^ 3 * C₁ ^ 4 * M₂) * (1 / (2 * 12 ^ 3 * C₁ ^ 4 * M₂)) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = 1 / 2 := by field_simp [hC₁.ne', hM₂.ne']
  linarith

private lemma re_neg_zeta_logDeriv_le_direct {σ : ℝ} (hσ1 : 1 < σ) (_hσ2 : σ ≤ 2) :
    (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 101 / 100 / (σ - 1) + 700 * (σ - 1) := by
  have hZ_sum : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-σ)) :=
    ((Real.summable_nat_rpow_inv.mpr hσ1).comp_injective Nat.succ_injective).congr fun n => by
      dsimp only [Function.comp_def]; push_cast; rw [Real.rpow_neg (by positivity)]
  have hZ_eq : riemannZeta (σ : ℂ) = ((∑' n : ℕ, (n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ1), Complex.ofReal_tsum]; congr 1; ext n
    rw [one_div, ← Complex.cpow_neg, show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
  have hIoi_eq : ∀ a : ℝ, 0 ≤ a → (⋃ n : ℕ, Set.Ioc ((n : ℝ) + a) ((n : ℝ) + a + 1)) = Set.Ioi a := fun a ha => by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]; refine ⟨fun ⟨n, hn, _⟩ => by linarith [Nat.cast_nonneg (α := ℝ) n], fun hx => ?_⟩
    have hc : 1 ≤ Nat.ceil (x - a) := Nat.ceil_pos.mpr (by linarith)
    refine ⟨Nat.ceil (x - a) - 1, ?_, ?_⟩
    · rw [Nat.cast_sub hc, Nat.cast_one]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x - a)]
    · rw [Nat.cast_sub hc, Nat.cast_one]; linarith [Nat.le_ceil (x - a)]
  have hdisj : ∀ a : ℝ, Pairwise (fun m n : ℕ => Disjoint (Set.Ioc ((m : ℝ) + a) ((m : ℝ) + a + 1)) (Set.Ioc ((n : ℝ) + a) ((n : ℝ) + a + 1))) := fun a m n hne => Set.disjoint_left.mpr fun x hm hn => by
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
      linarith [hm.1, hm.2, hn.1, hn.2]
    · have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
      linarith [hm.1, hm.2, hn.1, hn.2]
  have hZ_ge : 1 / (σ - 1) ≤ ∑' n : ℕ, (n + 1 : ℝ) ^ (-σ) := by
    have hi : IntegrableOn (fun x : ℝ => x ^ (-σ)) (Set.Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hiu := integral_iUnion (fun _ => measurableSet_Ioc) (hdisj 1) (hi.mono_set (hIoi_eq 1 zero_le_one ▸ Set.Subset.rfl))
    rw [hIoi_eq 1 zero_le_one, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
      show (-1 : ℝ) / (-σ + 1) = 1 / (σ - 1) by field_simp [show σ - 1 ≠ 0 by linarith, show -σ + 1 ≠ 0 by linarith]; ring] at hiu
    have hterm : ∀ n : ℕ, ∫ x in Set.Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1), x ^ (-σ) ≤ (n + 1 : ℝ) ^ (-σ) := fun n => by
      have hconst : (n + 1 : ℝ) ^ (-σ) = ∫ _ in Set.Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1), (n + 1 : ℝ) ^ (-σ) := by rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]; simp
      rw [hconst]; exact setIntegral_mono_on (hi.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) n])))) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx =>
        Real.rpow_le_rpow_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) hx.1.le (by linarith)
    exact hiu.le.trans (Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun n => setIntegral_nonneg measurableSet_Ioc fun _ hx => Real.rpow_nonneg (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _) hterm hZ_sum) hZ_sum)
  have hD_has := (LSeriesSummable_logMul_of_lt_re (s := (σ : ℂ)) (by rw [LSeries.abscissaOfAbsConv_one]; exact EReal.coe_lt_coe_iff.mpr (by simpa using hσ1))).hasSum
  have hD_eq : -deriv riemannZeta (σ : ℂ) = ∑' n : ℕ, LSeries.term (LSeries.logMul 1) (σ : ℂ) n := by
    have hev : riemannZeta =ᶠ[𝓝 (σ : ℂ)] LSeries 1 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (1 : ℝ) < ((σ : ℂ)).re by simpa using hσ1)) fun _ hz => (LSeries_one_eq_riemannZeta hz).symm
    rw [hev.deriv_eq, LSeries_deriv (s := (σ : ℂ)) (by rw [LSeries.abscissaOfAbsConv_one]; exact EReal.coe_lt_coe_iff.mpr (by simpa using hσ1)), neg_neg]; rfl
  have hD_sum : Summable (fun n : ℕ => Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-σ)) :=
    ((Complex.hasSum_re hD_has).summable.comp_injective Nat.succ_injective).congr fun n => by
      rw [Function.comp_apply, LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.logMul, Pi.one_apply, mul_one,
        show ((n.succ : ℕ) : ℂ) = (((n.succ : ℕ) : ℝ) : ℂ) by rfl, ← Complex.ofReal_log (Nat.cast_nonneg _),
        div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
        ← Complex.ofReal_mul, Complex.ofReal_re]; push_cast; rfl
  have hD_le : ∑' n : ℕ, Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-σ) ≤ (101 / 100) / (σ - 1) ^ 2 + 700 := by
    rw [← hD_sum.sum_add_tsum_nat_add 100]
    have hhead : ∑ n ∈ Finset.range 100, Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-σ) ≤ 700 := by
      have hlt_exp : (100 : ℝ) < Real.exp 7 := by
        have he := Real.exp_one_gt_d9
        have h2e : (2 : ℝ) ^ 7 ≤ Real.exp ((7 : ℕ) * (1 : ℝ)) := by rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 7
        norm_num at h2e; linarith
      have hlog100 : Real.log 100 < 7 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt_exp
      have hterm_le : ∀ n ∈ Finset.range 100, Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-σ) ≤ 7 := fun n hn => by
        have hn100 : (n + 1 : ℝ) ≤ 100 := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn)
        have h1 : Real.log (n + 1 : ℝ) ≤ 7 := (Real.log_le_log (by positivity) hn100).trans hlog100.le
        have h2 : (n + 1 : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
        exact (mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (by norm_num)).trans_eq (mul_one 7)
      exact (Finset.sum_le_sum hterm_le).trans (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num)
    have hint_log : IntegrableOn (fun x : ℝ => Real.log x * x ^ (-σ)) (Set.Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + (σ - 1) / 2) < -1) zero_lt_one).const_mul (2 / (σ - 1))).mono'
        (((Real.continuousOn_log.mono (fun _ hx => ne_of_gt (zero_lt_one.trans hx))).mul (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) (fun _ hx => Or.inl (zero_lt_one.trans hx).ne'))).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; have hx_pos : 0 < x := zero_lt_one.trans hx
      have hlogx : Real.log x ≤ (2 / (σ - 1)) * x ^ ((σ - 1) / 2) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((σ - 1) / 2)); rw [Real.log_rpow hx_pos] at h
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
      rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hx.le) (Real.rpow_nonneg hx_pos.le _))]
      exact (mul_le_mul_of_nonneg_right hlogx (by positivity)).trans_eq (by rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring)
    have hftc : ∫ x in Set.Ioi (1 : ℝ), Real.log x * x ^ (-σ) = 1 / (σ - 1) ^ 2 := by
      let F : ℝ → ℝ := fun x => -(Real.log x / (σ - 1) + 1 / (σ - 1) ^ 2) * x ^ (1 - σ)
      have hder : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt F (Real.log x * x ^ (-σ)) x := fun x hx => by
        have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'; have hpos : 0 < x := zero_lt_one.trans_le hx
        refine ((((Real.hasDerivAt_log hx0).div_const (σ - 1)).add_const _).neg.mul (Real.hasDerivAt_rpow_const (Or.inl hx0))).congr_deriv ?_
        have hx1 : x⁻¹ * x ^ (1 - σ) = x ^ (-σ) := by rw [← Real.rpow_neg_one x, ← Real.rpow_add hpos]; congr 1; ring
        have hx2 : x ^ (1 - σ - 1) = x ^ (-σ) := by congr 1; ring
        rw [hx2]
        calc -(x⁻¹ / (σ - 1)) * x ^ (1 - σ) + -(Real.log x / (σ - 1) + 1 / (σ - 1) ^ 2) * ((1 - σ) * x ^ (-σ))
            = -(1 / (σ - 1)) * (x⁻¹ * x ^ (1 - σ)) + (Real.log x + 1 / (σ - 1)) * x ^ (-σ) := by field_simp [show σ - 1 ≠ 0 by linarith]; ring
          _ = Real.log x * x ^ (-σ) := by rw [hx1]; ring
      have htend : Tendsto F atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (σ - 1)) atTop (𝓝 0) := (_root_.isLittleO_log_rpow_atTop (sub_pos.mpr hσ1)).tendsto_div_nhds_zero
        have h2 : Tendsto (fun x : ℝ => x ^ (-(σ - 1))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (sub_pos.mpr hσ1)
        have h12 : Tendsto (fun x : ℝ => -((Real.log x / x ^ (σ - 1)) / (σ - 1) + x ^ (-(σ - 1)) / (σ - 1) ^ 2)) atTop (𝓝 0) := by
          simpa using ((h1.div_const (σ - 1)).add (h2.div_const ((σ - 1) ^ 2))).neg
        exact h12.congr' (Filter.eventually_atTop.mpr ⟨1, fun x hx => by
          have hpos : 0 < x := zero_lt_one.trans_le hx; simp only [F, div_eq_mul_inv]; rw [show 1 - σ = -(σ - 1) by ring, Real.rpow_neg hpos.le]; ring⟩)
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder hint_log htend]; simp [F]
    have htail_term : ∀ n : ℕ, Real.log (n + 101 : ℝ) * (n + 101 : ℝ) ^ (-σ) ≤ (101 / 100) * ∫ x in Set.Ioc ((n : ℝ) + 100) ((n : ℝ) + 100 + 1), Real.log x * x ^ (-σ) := fun n => by
      rw [← integral_const_mul, show Real.log (n + 101 : ℝ) * (n + 101 : ℝ) ^ (-σ) = ∫ _ in Set.Ioc ((n : ℝ) + 100) ((n : ℝ) + 100 + 1), Real.log (n + 101 : ℝ) * (n + 101 : ℝ) ^ (-σ) by rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]; simp]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ((hint_log.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) n])))).const_mul _) measurableSet_Ioc fun x hx => ?_
      have hx100 : (100 : ℝ) < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hx_pos : 0 < x := by linarith
      have hlog3 : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr (Real.exp_one_lt_d9.trans (by linarith))
      have hlog_sub : Real.log ((n : ℝ) + 101) - Real.log x ≤ 1 / 100 := by
        rw [← Real.log_div (by positivity) hx_pos.ne']; exact (Real.log_le_sub_one_of_pos (div_pos (by positivity) hx_pos)).trans (by rw [div_sub_one hx_pos.ne', div_le_iff₀ hx_pos]; linarith [hx.1, hx100])
      have hlog_le : Real.log (n + 101 : ℝ) ≤ (101 / 100) * Real.log x := by rw [show (n + 101 : ℝ) = (n : ℝ) + 101 by ring]; linarith
      have hrp : (n + 101 : ℝ) ^ (-σ) ≤ x ^ (-σ) := Real.rpow_le_rpow_of_nonpos hx_pos (by linarith [hx.2]) (by linarith)
      exact (mul_le_mul hlog_le hrp (Real.rpow_nonneg (by positivity) _) (mul_nonneg (by norm_num) (by linarith [hlog3]))).trans_eq (by ring)
    have htail_sum : ∑' n : ℕ, Real.log (n + 101 : ℝ) * (n + 101 : ℝ) ^ (-σ) ≤ (101 / 100) / (σ - 1) ^ 2 := by
      have hiu := integral_iUnion (fun _ => measurableSet_Ioc) (hdisj 100) (hint_log.mono_set (by rw [hIoi_eq 100 (by norm_num)]; exact Set.Ioi_subset_Ioi (by norm_num)))
      rw [hIoi_eq 100 (by norm_num)] at hiu
      have hsub_int : ∫ x in Set.Ioi (100 : ℝ), Real.log x * x ^ (-σ) ≤ 1 / (σ - 1) ^ 2 :=
        (setIntegral_mono_set hint_log (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => mul_nonneg (Real.log_nonneg hx.le) (Real.rpow_nonneg (zero_lt_one.trans hx).le _))
          (Filter.Eventually.of_forall fun _ hx => Set.Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 100) hx)).trans_eq hftc
      have hsm_int : Summable (fun n : ℕ => ∫ x in Set.Ioc ((n : ℝ) + 100) ((n : ℝ) + 100 + 1), Real.log x * x ^ (-σ)) :=
        (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) (hdisj 100) (hint_log.mono_set (by rw [hIoi_eq 100 (by norm_num)]; exact Set.Ioi_subset_Ioi (by norm_num)))).summable
      have hsum_101 : Summable (fun n : ℕ => Real.log (n + 101 : ℝ) * (n + 101 : ℝ) ^ (-σ)) :=
        (hD_sum.comp_injective (add_left_injective 100)).congr fun n => by dsimp only [Function.comp_def]; push_cast; ring_nf
      calc ∑' n : ℕ, Real.log (n + 101 : ℝ) * (n + 101 : ℝ) ^ (-σ) ≤ ∑' n : ℕ, (101 / 100) * ∫ x in Set.Ioc ((n : ℝ) + 100) ((n : ℝ) + 100 + 1), Real.log x * x ^ (-σ) :=
            Summable.tsum_le_tsum htail_term hsum_101 (hsm_int.mul_left _)
        _ = (101 / 100) * ∫ x in Set.Ioi (100 : ℝ), Real.log x * x ^ (-σ) := by rw [tsum_mul_left, hiu]
        _ ≤ (101 / 100) / (σ - 1) ^ 2 := (mul_le_mul_of_nonneg_left hsub_int (by norm_num)).trans_eq (by rw [mul_one_div])
    have htail' : ∑' n : ℕ, Real.log (↑(n + 100) + 1 : ℝ) * (↑(n + 100) + 1 : ℝ) ^ (-σ) ≤ (101 / 100) / (σ - 1) ^ 2 := by
      have hfun : (fun n : ℕ => Real.log (↑(n + 100) + 1 : ℝ) * (↑(n + 100) + 1 : ℝ) ^ (-σ)) =
          (fun n : ℕ => Real.log (n + 101 : ℝ) * (n + 101 : ℝ) ^ (-σ)) := funext fun n => by push_cast; ring_nf
      rw [hfun]; exact htail_sum
    linarith only [hhead, htail']
  have hZ_pos : 0 < ∑' n : ℕ, (n + 1 : ℝ) ^ (-σ) := lt_of_lt_of_le (by positivity) hZ_ge
  have hD_c : -deriv riemannZeta (σ : ℂ) = ((∑' n : ℕ, Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [hD_eq, hD_has.summable.tsum_eq_zero_add, LSeries.term_zero, zero_add, Complex.ofReal_tsum]
    exact tsum_congr fun n => by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.logMul, Pi.one_apply, mul_one,
        show ((n.succ : ℕ) : ℂ) = (((n.succ : ℕ) : ℝ) : ℂ) by rfl, ← Complex.ofReal_log (Nat.cast_nonneg _),
        div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_mul]; push_cast; rfl
  rw [hZ_eq, hD_c, ← Complex.ofReal_div, Complex.ofReal_re, div_le_iff₀ hZ_pos]
  calc ∑' n : ℕ, Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-σ) ≤ (101 / 100) / (σ - 1) ^ 2 + 700 := hD_le
    _ = (101 / 100 / (σ - 1) + 700 * (σ - 1)) * (1 / (σ - 1)) := by field_simp [show σ - 1 ≠ 0 by linarith]
    _ ≤ (101 / 100 / (σ - 1) + 700 * (σ - 1)) * ∑' n : ℕ, (n + 1 : ℝ) ^ (-σ) := by gcongr

/-- **Universal All-`k` de la Vallée Poussin Zero-Free Strip:** `heckeLFunction k s ≠ 0` on `1 - c / log (k + |Im(s)| + 3) ≤ Re(s)`. -/
theorem heckeLFunction_deLaValleePoussin_zero_free :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ {s : ℂ}, 1 - c / Real.log ((k : ℝ) + |s.im| + 3) ≤ s.re → heckeLFunction k s ≠ 0 := by
  refine ⟨1 / 40000, by norm_num, fun {k} hk {s} hs_bd => ?_⟩
  rcases lt_or_ge 1 s.re with hs1 | hs_le1
  · rw [heckeLFunction_eq_exp_tsum_of_one_lt_re k hs1]; exact Complex.exp_ne_zero _
  · rcases eq_or_lt_of_le hs_le1 with hs_eq1 | hs_lt1
    · rw [show s = (1 : ℂ) + (s.im : ℂ) * Complex.I from Complex.ext (by simp [hs_eq1]) (by simp)]; exact heckeLFunction_ne_zero_of_re_eq_one hk s.im
    · intro hz0; let t := s.im; let β := s.re; let K := (k : ℝ) + |t| + 3; let L := Real.log K
      have ht_def : t = s.im := rfl; have hβ_def : β = s.re := rfl
      have hK_def : K = (k : ℝ) + |t| + 3 := rfl; have hL_def : L = Real.log K := rfl
      have hK4 : 4 ≤ K := by have : (1 : ℝ) ≤ k := (by exact_mod_cast hk); linarith [abs_nonneg t, hK_def]
      have hL_gt : 4 / 3 < L := hL_def ▸ four_thirds_lt_log_four.trans_le (Real.log_le_log (by norm_num) hK4)
      have hL_pos : 0 < L := by linarith
      let δ := 1 / (2000 * L); let σ := 1 + δ
      have hδ_def : δ = 1 / (2000 * L) := rfl; have hσ_def : σ = 1 + δ := rfl
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt : δ < 1 / 2000 := by rw [hδ_def, div_lt_iff₀ (by positivity)]; linarith
      have hσ1 : 1 < σ := by linarith [hσ_def]
      have hσ2 : σ ≤ 2 := by linarith [hσ_def]
      set s₁ := (σ : ℂ) + Complex.I * (t : ℂ); set s₂ := (σ : ℂ) + 2 * Complex.I * (t : ℂ)
      have hlogL : Real.log L ≤ L / 2 := by have h := Real.log_le_sub_one_of_pos (by positivity : 0 < L / 2); rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith [log_two_lt_seven_tenths]
      have hζ_ne : zetaQi (σ : ℂ) ≠ 0 := by rw [zetaQi_eq_exp_tsum_of_one_lt_re (by simpa using hσ1)]; exact Complex.exp_ne_zero _
      have hrz_ne : riemannZeta (σ : ℂ) ≠ 0 := left_ne_zero_of_mul (show riemannZeta (σ : ℂ) * DirichletCharacter.LFunction char4C (σ : ℂ) ≠ 0 from hζ_ne)
      have hl4_ne : DirichletCharacter.LFunction char4C (σ : ℂ) ≠ 0 := right_ne_zero_of_mul (show riemannZeta (σ : ℂ) * DirichletCharacter.LFunction char4C (σ : ℂ) ≠ 0 from hζ_ne)
      have hterm1 : (-deriv zetaQi (σ : ℂ) / zetaQi (σ : ℂ)).re ≤ 2077 * L := by
        have hd_mul : deriv zetaQi (σ : ℂ) = deriv riemannZeta (σ : ℂ) * DirichletCharacter.LFunction char4C (σ : ℂ) + riemannZeta (σ : ℂ) * deriv (DirichletCharacter.LFunction char4C) (σ : ℂ) :=
          deriv_fun_mul (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)) (char4C.differentiableAt_LFunction _ (Or.inr char4C_ne_one))
        have hsplit : -deriv zetaQi (σ : ℂ) / zetaQi (σ : ℂ) = (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)) + (-deriv (DirichletCharacter.LFunction char4C) (σ : ℂ) / DirichletCharacter.LFunction char4C (σ : ℂ)) := by
          rw [zetaQi, hd_mul]; field_simp [hrz_ne, hl4_ne]; ring
        have hrz_bd : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 2021 * L := (re_neg_zeta_logDeriv_le_direct hσ1 hσ2).trans (by
          rw [show σ - 1 = 1 / (2000 * L) by dsimp only [σ, δ]; ring, div_div_eq_mul_div, div_one, mul_comm (101 / 100 : ℝ) (2000 * L)]
          have : 700 * (1 / (2000 * L)) ≤ L := by rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
          linarith)
        have hbc4 := borel_caratheodory_re_neg_logDeriv_le (R := 3 / 4) (R₁ := 1) (M := 32) (by norm_num) (by norm_num)
          ((show DifferentiableOn ℂ (DirichletCharacter.LFunction char4C) (Metric.ball (σ : ℂ) 1) from fun z _ => (char4C.differentiableAt_LFunction z (Or.inr char4C_ne_one)).differentiableWithinAt).analyticOnNhd Metric.isOpen_ball) hl4_ne
          (fun z hz => by
            have hzd : ‖z - (σ : ℂ)‖ ≤ 3 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
            have hsub : -(3 / 4 : ℝ) ≤ z.re - σ := by simpa [Complex.sub_re] using (abs_le.mp ((Complex.abs_re_le_norm (z - (σ : ℂ))).trans hzd)).1
            have hz_re : 1 / 4 < z.re := by linarith [hsub, hσ1]
            have hz_n : ‖z‖ ≤ 2 := by
              calc ‖z‖ = ‖(z - (σ : ℂ)) + (σ : ℂ)‖ := by rw [sub_add_cancel]
                _ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ)‖ := norm_add_le _ _
                _ ≤ 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith [hσ2]
            exact (LFunction_norm_le_of_re_pos char4C_ne_one (by linarith)).trans (div_le_iff₀ (by linarith) |>.mpr (by
              push_cast
              have h4z : 4 * ‖z‖ ≤ 8 := by linarith
              have h32z : 8 ≤ 32 * z.re := by linarith
              linarith)))
          (fun z _ hz0 => by
            by_contra hgt; push Not at hgt; have hσ_lt : 1 < z.re := by linarith [show ((σ : ℂ)).re = σ from rfl, hσ1]
            exact (DirichletCharacter.LFunction_eq_LSeries char4C hσ_lt ▸ DirichletCharacter.LSeries_ne_zero_of_one_lt_re char4C hσ_lt) hz0)
          ∅ (by simp)
        have hl4_ge : 1 / (6000 * L) ≤ ‖DirichletCharacter.LFunction char4C (σ : ℂ)‖ := (zetaQi_norm_le_and_ge hσ1 hσ2).2.2.trans_eq' (by dsimp only [σ, δ]; ring)
        have hl4_log : Real.log (2 * 32 / ‖DirichletCharacter.LFunction char4C (σ : ℂ)‖) ≤ 21 / 2 * L := by
          have h1 : 2 * 32 / ‖DirichletCharacter.LFunction char4C (σ : ℂ)‖ ≤ 2 ^ 19 * L := (div_le_div_of_nonneg_left (by norm_num) (by positivity) hl4_ge).trans (by rw [div_div_eq_mul_div, div_one]; linarith)
          refine (Real.log_le_log (by positivity) h1).trans ?_; rw [Real.log_mul (by norm_num) hL_pos.ne', Real.log_pow]; norm_num; linarith [log_two_lt_seven_tenths]
        have hl4_bd : (-deriv (DirichletCharacter.LFunction char4C) (σ : ℂ) / DirichletCharacter.LFunction char4C (σ : ℂ)).re ≤ 56 * L := by
          simp only [Finset.sum_empty, sub_zero] at hbc4; rw [show (4 : ℝ) / (3 / 4) = 16 / 3 by norm_num] at hbc4; linarith only [hbc4, hl4_log]
        rw [hsplit, Complex.add_re]; linarith only [hrz_bd, hl4_bd]
      have hδ_eq : δ = (20 / 40000) / L := by rw [hδ_def]; field_simp [hL_pos.ne']; ring
      have hσβ_le : σ - β ≤ (21 / 40000) / L := by
        have hhs : 1 - (1 / 40000) / L ≤ β := by simpa [hβ_def, hL_def, hK_def, ht_def] using hs_bd
        calc σ - β = 1 + δ - β := by rw [hσ_def]
          _ ≤ 1 + (20 / 40000) / L - (1 - (1 / 40000) / L) := by linarith only [hδ_eq, hhs]
          _ = (21 / 40000) / L := by ring
      have hterm2 : 4 * (-deriv (heckeLFunction k) s₁ / heckeLFunction k s₁).re ≤ 1024 * L - 4 / (σ - β) := by
        have hs1_ne : heckeLFunction k s₁ ≠ 0 := by rw [heckeLFunction_eq_exp_tsum_of_one_lt_re k (by simp [s₁, hσ1])]; exact Complex.exp_ne_zero _
        have hs_mem : s ∈ Metric.closedBall s₁ (1 / 4 / 2) := by
          rw [Metric.mem_closedBall, dist_eq_norm, show s - s₁ = ((β - σ : ℝ) : ℂ) from Complex.ext (by simp [s₁, β]) (by simp [s₁, t]), Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hβ_def, hσ_def, hδ_pos]), neg_sub]
          exact hσβ_le.trans (by rw [div_le_iff₀ hL_pos]; linarith)
        have h_an1 : AnalyticOnNhd ℂ (heckeLFunction k) (Metric.ball s₁ (3 / 8)) :=
          (heckeLFunction_analyticOnNhd hk).mono fun z hz => by have := (abs_lt.mp ((Complex.abs_re_le_norm (z - s₁)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz))).1; simp [s₁] at this ⊢; linarith
        have hord_pos : 1 ≤ (analyticOrderAt (heckeLFunction k) s).toNat :=
          one_le_analyticOrderAt_toNat_of_zero (by norm_num) h_an1 hs1_ne (Metric.closedBall_subset_ball (by norm_num) hs_mem) hz0
        have hbc1 := borel_caratheodory_re_neg_logDeriv_le (R := 1 / 4) (R₁ := 3 / 8) (M := 384 * K ^ 2) (by norm_num) (by norm_num) h_an1 hs1_ne
          (fun z hz => by
            have hzd : ‖z - s₁‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
            have hsub : -(1 / 4 : ℝ) ≤ z.re - σ := by simpa [Complex.sub_re, s₁] using (abs_le.mp ((Complex.abs_re_le_norm (z - s₁)).trans hzd)).1
            have hz_re : 1 / 4 ≤ z.re - 1 / 2 := by linarith [hsub, hσ1]
            have hz_n : ‖z‖ ≤ K := by
              calc ‖z‖ = ‖(z - s₁) + s₁‖ := by rw [sub_add_cancel]
                _ ≤ ‖z - s₁‖ + ‖s₁‖ := norm_add_le _ _
                _ ≤ 1 / 4 + (σ + |t|) := add_le_add hzd ((norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]))
                _ ≤ K := by have : (1 : ℝ) ≤ k := (by exact_mod_cast hk); linarith [hK_def]
            have hkK : (k : ℝ) ≤ K := by linarith [abs_nonneg t, hK_def]
            have h96_bd : 96 * (k : ℝ) * ‖z‖ ≤ 96 * K * K := mul_le_mul (mul_le_mul_of_nonneg_left hkK (by positivity)) hz_n (by positivity) (by positivity)
            have h384_bd : 96 * K * K ≤ 384 * K ^ 2 * (z.re - 1 / 2) := by nlinarith [sq_nonneg K]
            exact (heckeLFunction_norm_le_of_half_lt_re hk (by linarith)).trans (div_le_iff₀ (by linarith) |>.mpr (by linarith)))
          (fun z _ hz0 => by by_contra hgt; push Not at hgt; have hne := heckeLFunction_eq_exp_tsum_of_one_lt_re k (by simp [s₁] at hgt; linarith : 1 < z.re); rw [hne] at hz0; exact Complex.exp_ne_zero _ hz0)
          {s} (fun ρ hρ => by rw [Finset.mem_singleton.mp hρ]; exact ⟨hs_mem, hz0⟩)
        have h1_ge : 1 / (24000 * L) ≤ ‖heckeLFunction k s₁‖ := (heckeLFunction_norm_ge_of_one_lt_re hσ1 hσ2 t).trans_eq' (by dsimp only [σ, δ]; ring)
        have hlog1 : Real.log (2 * (384 * K ^ 2) / ‖heckeLFunction k s₁‖) ≤ 16 * L := by
          have h1 : 2 * (384 * K ^ 2) / ‖heckeLFunction k s₁‖ ≤ 2 ^ 25 * K ^ 2 * L := (div_le_div_of_nonneg_left (by positivity) (by positivity) h1_ge).trans (by
            rw [div_div_eq_mul_div, div_one]
            calc 2 * (384 * K ^ 2) * (24000 * L) = (2 * 384 * 24000) * (K ^ 2 * L) := by ring
              _ ≤ 2 ^ 25 * (K ^ 2 * L) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg K) hL_pos.le)
              _ = 2 ^ 25 * K ^ 2 * L := by ring)
          refine (Real.log_le_log (by positivity) h1).trans ?_; rw [Real.log_mul (by positivity) hL_pos.ne', Real.log_mul (by norm_num) (pow_ne_zero 2 (by linarith)), Real.log_pow, Real.log_pow, hL_def.symm]; push_cast
          linarith only [log_two_lt_seven_tenths, hlogL, hL_gt]
        have hinv_re : (1 / (s₁ - s)).re = 1 / (σ - β) := by rw [show s₁ - s = ((σ - β : ℝ) : ℂ) from Complex.ext (by simp [s₁, β]) (by simp [s₁, t]), one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
        simp only [Finset.sum_singleton, hinv_re] at hbc1
        rw [show (4 : ℝ) / (1 / 4) = 16 by norm_num] at hbc1
        have hord_mul : 1 / (σ - β) ≤ ((analyticOrderAt (heckeLFunction k) s).toNat : ℝ) * (1 / (σ - β)) :=
          le_mul_of_one_le_left (div_nonneg zero_le_one (by linarith [hβ_def, hσ1, hs_lt1])) (by exact_mod_cast hord_pos)
        have h4_mul : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
        linarith only [hbc1, hlog1, hord_mul, h4_mul]
      have hterm3 : (-deriv (heckeLFunction (2 * k)) s₂ / heckeLFunction (2 * k) s₂).re ≤ 272 * L := by
        have hs2_ne : heckeLFunction (2 * k) s₂ ≠ 0 := by rw [heckeLFunction_eq_exp_tsum_of_one_lt_re (2 * k) (by simp [s₂, hσ1])]; exact Complex.exp_ne_zero _
        have hbc2 := borel_caratheodory_re_neg_logDeriv_le (R := 1 / 4) (R₁ := 3 / 8) (M := 1536 * K ^ 2) (by norm_num) (by norm_num)
          ((heckeLFunction_analyticOnNhd (by linarith)).mono fun z hz => by have := (abs_lt.mp ((Complex.abs_re_le_norm (z - s₂)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz))).1; simp [s₂] at this ⊢; linarith) hs2_ne
          (fun z hz => by
            have hzd : ‖z - s₂‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
            have hsub : -(1 / 4 : ℝ) ≤ z.re - σ := by simpa [Complex.sub_re, s₂] using (abs_le.mp ((Complex.abs_re_le_norm (z - s₂)).trans hzd)).1
            have hz_re : 1 / 4 ≤ z.re - 1 / 2 := by linarith [hsub, hσ1]
            have hz_n : ‖z‖ ≤ 2 * K := by
              calc ‖z‖ = ‖(z - s₂) + s₂‖ := by rw [sub_add_cancel]
                _ ≤ ‖z - s₂‖ + ‖s₂‖ := norm_add_le _ _
                _ ≤ 1 / 4 + (σ + 2 * |t|) := add_le_add hzd ((norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_assoc, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]))
                _ ≤ 2 * K := by have : (1 : ℝ) ≤ k := (by exact_mod_cast hk); linarith [hK_def]
            have h2kK : ((2 * k : ℕ) : ℝ) ≤ 2 * K := by push_cast; linarith [abs_nonneg t, hK_def]
            have h96_bd : 96 * ((2 * k : ℕ) : ℝ) * ‖z‖ ≤ 96 * (2 * K) * (2 * K) := mul_le_mul (mul_le_mul_of_nonneg_left h2kK (by positivity)) hz_n (by positivity) (by positivity)
            have h1536_bd : 96 * (2 * K) * (2 * K) ≤ 1536 * K ^ 2 * (z.re - 1 / 2) := by nlinarith [sq_nonneg K]
            exact (heckeLFunction_norm_le_of_half_lt_re (by linarith) (by linarith)).trans (div_le_iff₀ (by linarith) |>.mpr (by linarith only [h96_bd, h1536_bd])))
          (fun z _ hz0 => by by_contra hgt; push Not at hgt; have hne := heckeLFunction_eq_exp_tsum_of_one_lt_re (2 * k) (by simp [s₂] at hgt; linarith : 1 < z.re); rw [hne] at hz0; exact Complex.exp_ne_zero _ hz0)
          ∅ (by simp)
        have h2_ge : 1 / (24000 * L) ≤ ‖heckeLFunction (2 * k) s₂‖ := by
          have h2_ge' : 1 / (24000 * L) ≤ ‖heckeLFunction (2 * k) ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))‖ :=
            (heckeLFunction_norm_ge_of_one_lt_re hσ1 hσ2 (2 * t)).trans_eq' (by dsimp only [σ, δ]; ring)
          rwa [show (σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) = s₂ by dsimp only [s₂]; push_cast; ring] at h2_ge'
        have hlog2 : Real.log (2 * (1536 * K ^ 2) / ‖heckeLFunction (2 * k) s₂‖) ≤ 17 * L := by
          have h1 : 2 * (1536 * K ^ 2) / ‖heckeLFunction (2 * k) s₂‖ ≤ 2 ^ 27 * K ^ 2 * L := (div_le_div_of_nonneg_left (by positivity) (by positivity) h2_ge).trans (by
            rw [div_div_eq_mul_div, div_one]
            calc 2 * (1536 * K ^ 2) * (24000 * L) = (2 * 1536 * 24000) * (K ^ 2 * L) := by ring
              _ ≤ 2 ^ 27 * (K ^ 2 * L) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg K) hL_pos.le)
              _ = 2 ^ 27 * K ^ 2 * L := by ring)
          refine (Real.log_le_log (by positivity) h1).trans ?_; rw [Real.log_mul (by positivity) hL_pos.ne', Real.log_mul (by norm_num) (pow_ne_zero 2 (by linarith)), Real.log_pow, Real.log_pow, hL_def.symm]; push_cast
          linarith only [log_two_lt_seven_tenths, hlogL, hL_gt]
        simp only [Finset.sum_empty, sub_zero] at hbc2
        rw [show (4 : ℝ) / (1 / 4) = 16 by norm_num] at hbc2
        linarith only [hbc2, hlog2]
      have h4_ge : 7619 * L ≤ 4 / (σ - β) := (le_div_iff₀ (by linarith [hβ_def, hσ_def, hδ_pos] : 0 < σ - β)).mpr (by
        calc (7619 * L) * (σ - β) ≤ (7619 * L) * ((21 / 40000) / L) := by gcongr
          _ = 7619 * 21 / 40000 := by field_simp [hL_pos.ne']
          _ ≤ 4 := by norm_num)
      have h341 := hecke_three_four_one_logDeriv_nonneg hk hσ1 t; dsimp only [s₁, s₂] at hterm2 hterm3; linarith only [hterm1, hterm2, hterm3, h4_ge, h341, hL_gt]

/-- **Summary Theorem (`H1` Universal All-`k` `3-4-1` & Zero-Free Strip):** -/
theorem hecke_allK_threeFourOne_zeroFree_summary :
    (∀ (k : ℕ), 1 ≤ k → ∀ {X : ℝ}, 1 ≤ X → |heckePsiSum k X| ≤ 96 * (k : ℝ) * Real.sqrt X) ∧
    (∀ {k : ℕ}, 1 ≤ k → AnalyticOnNhd ℂ (heckeLFunction k) {s : ℂ | 1 / 2 < s.re}) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ {σ : ℝ}, 1 < σ → ∀ t : ℝ, 0 ≤ 3 * (-deriv zetaQi (σ : ℂ) / zetaQi (σ : ℂ)).re +
      4 * (-deriv (heckeLFunction k) ((σ : ℂ) + Complex.I * (t : ℂ)) / heckeLFunction k ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (-deriv (heckeLFunction (2 * k)) ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) / heckeLFunction (2 * k) ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ t : ℝ, heckeLFunction k ((1 : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ {s : ℂ}, 1 - c / Real.log ((k : ℝ) + |s.im| + 3) ≤ s.re → heckeLFunction k s ≠ 0) :=
  ⟨fun k hk {_} hX => heckePsiSum_abs_le k hk hX, fun hk => heckeLFunction_analyticOnNhd hk,
   fun {_} hk {_} hσ t => hecke_three_four_one_logDeriv_nonneg hk hσ t, fun hk t => heckeLFunction_ne_zero_of_re_eq_one hk t,
   heckeLFunction_deLaValleePoussin_zero_free⟩

/-- Companion declaration matching legacy summary name. -/
theorem hecke_all_k_three_four_one_and_zero_free_strip_summary :
    (∀ (k : ℕ), 1 ≤ k → ∀ {X : ℝ}, 1 ≤ X → |heckePsiSum k X| ≤ 96 * (k : ℝ) * Real.sqrt X) ∧
    (∀ {k : ℕ}, 1 ≤ k → AnalyticOnNhd ℂ (heckeLFunction k) {s : ℂ | 1 / 2 < s.re}) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ {σ : ℝ}, 1 < σ → ∀ t : ℝ, 0 ≤ 3 * (-deriv zetaQi (σ : ℂ) / zetaQi (σ : ℂ)).re +
      4 * (-deriv (heckeLFunction k) ((σ : ℂ) + Complex.I * (t : ℂ)) / heckeLFunction k ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (-deriv (heckeLFunction (2 * k)) ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) / heckeLFunction (2 * k) ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ t : ℝ, heckeLFunction k ((1 : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ {s : ℂ}, 1 - c / Real.log ((k : ℝ) + |s.im| + 3) ≤ s.re → heckeLFunction k s ≠ 0) :=
  hecke_allK_threeFourOne_zeroFree_summary

end

end ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKThreeFourOneZeroFreeBridge
