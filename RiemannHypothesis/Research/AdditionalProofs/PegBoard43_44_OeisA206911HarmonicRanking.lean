import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Peg Board Points #43–#44 — OEIS A206911 (Joint Ranking of Harmonic Sums and Logarithms)

Unconditional Lean 4.36 proof matching upstream:
- `FormalConjectures/OEIS/206911.lean`
  - `OeisA206911.a`, `OeisA206911.diff`, `OeisA206911.count3`, `OeisA206911.count2`
  - `OeisA206911.conjecture_1` (Point #43)
  - `OeisA206911.conjecture_2` (Point #44)

Note on imports: `ℝ` and `Real.exp` appear verbatim in the upstream definitions of `a` and
`conjecture_2`; the proof uses only real analysis (`Real.exp`, `Real.log`, mean value theorem,
monotone convergence) and never invokes complex numbers.

Proof overview:
1. For `0 < t < 1`, differentiate `f t = log (1 + t) - log (1 - t) - 2 * t` (`f' t = 2 t^2 / (1 - t^2) > 0`)
   and `g t = 2 * t + (2 / 3) * t^3 / (1 - t^2) - (log (1 + t) - log (1 - t))`
   (`g' t = (4 / 3) * t^4 / (1 - t^2)^2 ≥ 0`) to establish the elementary log pincer:
   `2 * t < log ((1 + t) / (1 - t)) ≤ 2 * t + 2 * t^3 / (3 * (1 - t^2))`.
2. Setting `d n = (harmonic n : ℝ) - log (n + 1 / 2)` and `t = 1 / (2 * (n + 1))`, we get
   `0 < d n - d (n + 1) ≤ 1 / (18 * n^2) - 1 / (18 * (n + 1)^2)` for all `n ≥ 1`.
   Thus `d` is strictly decreasing on `n ≥ 1` and converges to a limit `γ : ℝ` satisfying
   `d n - 1 / (18 * n^2) ≤ γ < d n` for every `n ≥ 1`.
3. Evaluating `exp (d 7) = exp (363 / 140) / (15 / 2) = (exp 1)^2 * exp (83 / 140) / (15 / 2)` via
   `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`, `Real.sum_le_exp_of_nonneg`, and `Real.exp_bound'`
   at degree 6 pins `1.780 < exp γ < 1.7824`.
4. **Point #43 (`conjecture_1`):** For every `n ≥ 1`, `exp (H_{n+1}) - exp (H_n)` is strictly
   below `exp (d n) ≤ exp (d 1) < 2` (by monotonicity of `d`) and strictly above
   `exp (d n) * (n + 1/2) / (n + 1) > 1.78 * (3 / 4) > 1` (by `add_one_lt_exp`), forcing
   `⌊exp (H_{n+1}) - 1⌋ - ⌊exp (H_n) - 1⌋ ∈ {1, 2}` and hence `diff n ∈ {2, 3}`.
5. **Point #44 (`conjecture_2`):** From `count3 N + count2 N = N` and
   `3 * count3 N + 2 * count2 N = a (N + 1) - a 1`, we deduce `count3 N / N → exp γ - 1` and
   `count2 N / N → 2 - exp γ > 0`, so `count3 N / count2 N → (exp γ - 1) / (2 - exp γ) ∈ (3.5, 3.6)`.
-/

open Filter
open scoped Topology

namespace OeisA206911

/-- Position of $n$-th partial sum of the harmonic series when all the partial sums are jointly
ranked with the set $\{\log(k+1)\}$. -/
noncomputable def a (n : ℕ) : ℕ :=
  n + (Int.floor (Real.exp (harmonic n : ℝ) - 1)).toNat

/-- The difference sequence $d(n) = a(n+1) - a(n)$. -/
noncomputable def diff (n : ℕ) : ℤ :=
  (a (n + 1) : ℤ) - (a n : ℤ)

/-- The number of $3$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count3 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 3 then 1 else 0

/-- The number of $2$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count2 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 2 then 1 else 0

private noncomputable def emDefect (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)

private lemma log_ratio_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t < Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) := by
  have hlog_eq : ∀ x : ℝ, 0 ≤ x → x < 1 →
      Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) := fun x hx0 hx1 =>
    Real.log_div (by linarith) (by linarith)
  have hderiv_log : ∀ x : ℝ, 0 ≤ x → x < 1 →
      HasDerivAt (fun y : ℝ => Real.log (1 + y) - Real.log (1 - y))
        (2 / (1 - x ^ 2)) x := fun x hx0 hx1 => by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h1log : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      h1.log (by linarith)
    have h2log : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
      h2.log (by linarith)
    have hsub := h1log.sub h2log
    have hval : 1 / (1 + x) - (-1) / (1 - x) = 2 / (1 - x ^ 2) := by
      have hp1 : 1 + x ≠ 0 := by linarith
      have hm1 : 1 - x ≠ 0 := by linarith
      have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith
      field_simp [hp1, hm1, hsq]
      ring
    rwa [hval] at hsub
  -- Lower bound via f(y) = log(1 + y) - log(1 - y) - 2*y
  have hlow : 2 * t < Real.log ((1 + t) / (1 - t)) := by
    let f : ℝ → ℝ := fun y => Real.log (1 + y) - Real.log (1 - y) - 2 * y
    have hf_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt f (2 * x ^ 2 / (1 - x ^ 2)) x := fun x hx => by
      have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hsub := (hderiv_log x hx.1 hx.2).sub h2y
      have hval : 2 / (1 - x ^ 2) - 2 = 2 * x ^ 2 / (1 - x ^ 2) := by
        have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
        field_simp [hsq]
        ring
      rwa [hval] at hsub
    have hf_cont : ContinuousOn f (Set.Ico 0 1) := fun x hx =>
      (hf_deriv x hx).continuousAt.continuousWithinAt
    have hf_strict : StrictMonoOn f (Set.Ico 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hf_cont fun x hx => ?_
      rw [interior_Ico] at hx
      rw [(hf_deriv x ⟨hx.1.le, hx.2⟩).deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hx.1)) hden
    have hlt := hf_strict ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at hlt
    rw [hlog_eq t ht0.le ht1]
    linarith
  -- Upper bound via g(y) = 2*y + 2*y^3 / (3*(1 - y^2)) - (log(1 + y) - log(1 - y))
  have hup : Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) := by
    let g : ℝ → ℝ := fun y =>
      2 * y + 2 * y ^ 3 / (3 * (1 - y ^ 2)) - (Real.log (1 + y) - Real.log (1 - y))
    have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt g (4 * x ^ 4 / (3 * (1 - x ^ 2) ^ 2)) x := fun x hx => by
      have hsq_ne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have hden_ne : 3 * (1 - x ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hsq_ne
      have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hnum : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (6 * x ^ 2) x := by
        have h3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
          simpa using hasDerivAt_pow 3 x
        have hmul := h3.const_mul (2 : ℝ)
        have hval : 2 * (3 * x ^ 2) = 6 * x ^ 2 := by ring
        rwa [hval] at hmul
      have hden : HasDerivAt (fun y : ℝ => 3 * (1 - y ^ 2)) (-6 * x) x := by
        have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have h1s : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x :=
          h2.const_sub (1 : ℝ)
        have hmul := h1s.const_mul (3 : ℝ)
        have hval : 3 * -(2 * x) = -6 * x := by ring
        rwa [hval] at hmul
      have hrat := hnum.div hden hden_ne
      have htot := (h2y.add hrat).sub (hderiv_log x hx.1 hx.2)
      have hval :
          2 + (6 * x ^ 2 * (3 * (1 - x ^ 2)) - 2 * x ^ 3 * (-6 * x)) / (3 * (1 - x ^ 2)) ^ 2 -
            2 / (1 - x ^ 2) =
          4 * x ^ 4 / (3 * (1 - x ^ 2) ^ 2) := by
        field_simp [hsq_ne]
        ring
      rwa [hval] at htot
    have hg_cont : ContinuousOn g (Set.Ico 0 1) := fun x hx =>
      (hg_deriv x hx).continuousAt.continuousWithinAt
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Ico 0 1)) := fun x hx => by
      rw [interior_Ico] at hx
      exact (hg_deriv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hg_cont hg_diff fun x hx => ?_
      rw [interior_Ico] at hx
      rw [(hg_deriv x ⟨hx.1.le, hx.2⟩).deriv]
      positivity
    have hle := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0.le
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hle
    rw [hlog_eq t ht0.le ht1]
    linarith
  exact ⟨hlow, hup⟩

private lemma emDefect_step {n : ℕ} (hn : 1 ≤ n) :
    emDefect (n + 1) < emDefect n ∧
    emDefect n - emDefect (n + 1) ≤
      1 / (18 * (n : ℝ) ^ 2) - 1 / (18 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; linarith
  let t : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one (by linarith)]
    linarith
  have hratio : ((n + 1 : ℕ) + 1 / 2 : ℝ) / ((n : ℝ) + 1 / 2) = (1 + t) / (1 - t) := by
    dsimp only [t]
    push_cast
    have ha : (n : ℝ) + 1 / 2 ≠ 0 := by linarith
    have hb : 2 * ((n : ℝ) + 1) ≠ 0 := by linarith
    have hc : 1 - 1 / (2 * ((n : ℝ) + 1)) ≠ 0 := by
      have : 1 / (2 * ((n : ℝ) + 1)) < 1 := ht1
      linarith
    rw [div_eq_div_iff ha hc]
    field_simp [hb]
    ring
  have hdiff_eq : emDefect n - emDefect (n + 1) = Real.log ((1 + t) / (1 - t)) - 2 * t := by
    dsimp only [emDefect]
    rw [harmonic_succ]
    push_cast
    rw [← hratio, Real.log_div (by push_cast; linarith) (by linarith)]
    dsimp only [t]
    have h2t : 2 * (1 / (2 * ((n : ℝ) + 1))) = ((n : ℝ) + 1)⁻¹ := by
      field_simp [hn1_pos.ne']
    rw [h2t]
    push_cast
    ring
  obtain ⟨hlow, hup⟩ := log_ratio_bounds ht0 ht1
  constructor
  · linarith
  · have hstep1 : emDefect n - emDefect (n + 1) ≤ 2 * t ^ 3 / (3 * (1 - t ^ 2)) := by linarith
    have hd1_pos : 0 < 12 * ((n : ℝ) + 1) ^ 3 - 3 * ((n : ℝ) + 1) := by
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hsq : 4 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hfac : 0 < ((n : ℝ) + 1) * (12 * ((n : ℝ) + 1) ^ 2 - 3) :=
        mul_pos (by linarith) (by linarith)
      linarith
    have halg : 2 * t ^ 3 / (3 * (1 - t ^ 2)) =
        1 / (12 * ((n : ℝ) + 1) ^ 3 - 3 * ((n : ℝ) + 1)) := by
      dsimp only [t]
      have hb : 2 * ((n : ℝ) + 1) ≠ 0 := by linarith
      have hc : 3 * (1 - (1 / (2 * ((n : ℝ) + 1))) ^ 2) ≠ 0 := by nlinarith [ht0, ht1]
      rw [div_eq_div_iff hc hd1_pos.ne']
      field_simp [hb]
      ring
    have hcomp :
        1 / (12 * ((n : ℝ) + 1) ^ 3 - 3 * ((n : ℝ) + 1)) ≤
        1 / (18 * (n : ℝ) ^ 2) - 1 / (18 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      push_cast
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hd2 : 0 < 18 * (n : ℝ) ^ 2 := by positivity
      have hd3 : 0 < 18 * ((n : ℝ) + 1) ^ 2 := by positivity
      rw [div_sub_div _ _ hd2.ne' hd3.ne', div_le_div_iff₀ hd1_pos (mul_pos hd2 hd3)]
      nlinarith [sq_nonneg ((n : ℝ) - 1), sq_nonneg (n : ℝ)]
    linarith

private lemma emDefect_antitone_shifted : Antitone (fun k : ℕ => emDefect (k + 1)) :=
  antitone_nat_of_succ_le fun k => (emDefect_step (Nat.succ_pos k)).1.le

private lemma emDefect_lower_mono :
    Monotone (fun k : ℕ => emDefect (k + 1) - 1 / (18 * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
  monotone_nat_of_le_succ fun k => by
    have h := (emDefect_step (Nat.succ_pos k)).2
    linarith

private lemma exists_emDefect_limit :
    ∃ γ : ℝ, Filter.Tendsto emDefect Filter.atTop (nhds γ) ∧
      ∀ n : ℕ, 1 ≤ n → emDefect n - 1 / (18 * (n : ℝ) ^ 2) ≤ γ ∧ γ < emDefect n := by
  have hbdd : BddBelow (Set.range fun k : ℕ => emDefect (k + 1)) := by
    refine ⟨emDefect 1 - 1 / 18, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hmono := emDefect_lower_mono (Nat.zero_le k)
    have hpos : 0 ≤ 1 / (18 * ((k + 1 : ℕ) : ℝ) ^ 2) := by positivity
    simp only [Nat.zero_add, Nat.cast_one, one_pow, mul_one] at hmono
    linarith
  set γ : ℝ := ⨅ k : ℕ, emDefect (k + 1)
  have htend_shift : Filter.Tendsto (fun k : ℕ => emDefect (k + 1)) Filter.atTop (nhds γ) :=
    tendsto_atTop_ciInf emDefect_antitone_shifted hbdd
  have htend : Filter.Tendsto emDefect Filter.atTop (nhds γ) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp htend_shift
  refine ⟨γ, htend, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  constructor
  · refine ge_of_tendsto htend_shift ?_
    filter_upwards [Filter.eventually_ge_atTop k] with j hj
    have hmono := emDefect_lower_mono hj
    have hpos : 0 ≤ 1 / (18 * ((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
    linarith
  · have hle_succ : γ ≤ emDefect (k + 2) := by
      refine le_of_tendsto htend_shift ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with j hj
      exact emDefect_antitone_shifted hj
    exact lt_of_le_of_lt hle_succ (emDefect_step (Nat.succ_pos k)).1

private lemma harmonic_seven : (harmonic 7 : ℝ) = 363 / 140 := by
  have hq : harmonic 7 = 363 / 140 := by
    simp only [harmonic, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  rw [hq]
  norm_num

private lemma exp_emDefect_seven_bounds :
    (1.7822 : ℝ) < Real.exp (emDefect 7) ∧ Real.exp (emDefect 7) < 1.7825 := by
  have hexp_d7 : Real.exp (emDefect 7) =
      (Real.exp 1) ^ 2 * Real.exp (83 / 140) / (15 / 2) := by
    dsimp only [emDefect]
    rw [harmonic_seven, Real.exp_sub, Real.exp_log (by norm_num)]
    have hsplit : (363 / 140 : ℝ) = (1 + 1) + 83 / 140 := by norm_num
    rw [hsplit, Real.exp_add, Real.exp_add, sq]
    norm_num
  set x : ℝ := 83 / 140
  have hx0 : 0 ≤ x := by norm_num [x]
  have hx1 : x ≤ 1 := by norm_num [x]
  have hsum_lo : (1.80908 : ℝ) < Real.exp x := by
    have h1 := Real.sum_le_exp_of_nonneg hx0 6
    have h2 : (1.80908 : ℝ) < ∑ i ∈ Finset.range 6, x ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, x]
      norm_num [Nat.factorial]
    linarith
  have hsum_hi : Real.exp x < (1.80917 : ℝ) := by
    have h1 := Real.exp_bound' hx0 hx1 (by norm_num : 0 < 6)
    have h2 :
        (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) +
          x ^ 6 * ((6 : ℕ) + 1) / ((6 : ℕ).factorial * (6 : ℕ)) < 1.80917 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, x]
      norm_num [Nat.factorial]
    linarith
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he2_lo : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
  have he2_hi : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 := by nlinarith
  rw [hexp_d7]
  constructor
  · have hmul : (2.7182818283 : ℝ) ^ 2 * 1.80908 < (Real.exp 1) ^ 2 * Real.exp x := by nlinarith
    linarith
  · have hmul : (Real.exp 1) ^ 2 * Real.exp x < (2.7182818286 : ℝ) ^ 2 * 1.80917 := by nlinarith
    have hnum : (2.7182818286 : ℝ) ^ 2 * 1.80917 / (15 / 2) < 1.7825 := by norm_num
    linarith

private lemma exp_limit_bounds {γ : ℝ}
    (h7 : emDefect 7 - 1 / (18 * (7 : ℝ) ^ 2) ≤ γ ∧ γ < emDefect 7) :
    (1.780 : ℝ) < Real.exp γ ∧ Real.exp γ < 1.7825 := by
  obtain ⟨hE7_lo, hE7_hi⟩ := exp_emDefect_seven_bounds
  constructor
  · have h1 : Real.exp (emDefect 7 - 1 / 882) ≤ Real.exp γ :=
      Real.exp_le_exp.mpr (by linarith [h7.1])
    have h2 : (881 / 882 : ℝ) ≤ Real.exp (-(1 / 882 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 882 : ℝ))
      linarith
    rw [sub_eq_add_neg, Real.exp_add] at h1
    have h3 : (1.7822 : ℝ) * (881 / 882) < Real.exp (emDefect 7) * Real.exp (-(1 / 882 : ℝ)) := by
      have hpos : 0 < Real.exp (-(1 / 882 : ℝ)) := Real.exp_pos _
      nlinarith
    linarith
  · exact lt_trans (Real.exp_lt_exp.mpr h7.2) hE7_hi

private lemma exp_harmonic_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (harmonic n : ℝ) = Real.exp (emDefect n) * ((n : ℝ) + 1 / 2) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  dsimp only [emDefect]
  rw [Real.exp_sub, Real.exp_log hpos, div_mul_cancel₀ _ hpos.ne']

private lemma harmonic_ge_one {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ (harmonic n : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  induction k with
  | zero =>
    simp [harmonic]
  | succ k ih =>
    rw [harmonic_succ]
    push_cast
    have hpos : (0 : ℝ) ≤ ((k : ℝ) + 1 + 1)⁻¹ := by positivity
    linarith [ih (Nat.succ_pos k)]

private lemma exp_harmonic_diff_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) < Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) ∧
    Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) < 2 := by
  obtain ⟨γ, _, hγ⟩ := exists_emDefect_limit
  obtain ⟨hEγ_lo, _⟩ := exp_limit_bounds (hγ 7 (by norm_num))
  have hdn_gt : γ < emDefect n := (hγ n hn).2
  have hEdn_gt : (1.780 : ℝ) < Real.exp (emDefect n) :=
    lt_trans hEγ_lo (Real.exp_lt_exp.mpr hdn_gt)
  have hstep : emDefect (n + 1) < emDefect n := (emDefect_step hn).1
  have hdn_le1 : emDefect n ≤ emDefect 1 := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    exact emDefect_antitone_shifted (Nat.zero_le k)
  have hEd1_lt2 : Real.exp (emDefect 1) < 2 := by
    have h1 : Real.exp (emDefect 1) = Real.exp 1 / (3 / 2) := by
      dsimp only [emDefect]
      have hH1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
      rw [hH1, Real.exp_sub, Real.exp_log (by norm_num)]
      norm_num
    rw [h1]
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  constructor
  · have hsucc : Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) =
        Real.exp (harmonic n : ℝ) * (Real.exp (((n + 1 : ℕ) : ℝ)⁻¹) - 1) := by
      rw [harmonic_succ]
      push_cast
      rw [Real.exp_add]
      ring
    rw [hsucc, exp_harmonic_eq hn]
    have hinv_ne : (((n + 1 : ℕ) : ℝ)⁻¹) ≠ 0 := by positivity
    have hexp_gt : ((n + 1 : ℕ) : ℝ)⁻¹ < Real.exp (((n + 1 : ℕ) : ℝ)⁻¹) - 1 := by
      linarith [Real.add_one_lt_exp hinv_ne]
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hfrac : (3 / 4 : ℝ) ≤ ((n : ℝ) + 1 / 2) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hprod1 :
        Real.exp (emDefect n) * ((n : ℝ) + 1 / 2) * ((n + 1 : ℕ) : ℝ)⁻¹ <
        Real.exp (emDefect n) * ((n : ℝ) + 1 / 2) * (Real.exp (((n + 1 : ℕ) : ℝ)⁻¹) - 1) := by
      have hpos : 0 < Real.exp (emDefect n) * ((n : ℝ) + 1 / 2) := by positivity
      exact mul_lt_mul_of_pos_left hexp_gt hpos
    have hprod2 :
        (1.780 : ℝ) * (3 / 4) <
        Real.exp (emDefect n) * (((n : ℝ) + 1 / 2) * ((n + 1 : ℕ) : ℝ)⁻¹) := by
      have hpos : 0 < ((n : ℝ) + 1 / 2) * ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      nlinarith
    linarith
  · rw [exp_harmonic_eq (Nat.le_succ_of_le hn), exp_harmonic_eq hn]
    have hEd_lt : Real.exp (emDefect (n + 1)) < Real.exp (emDefect n) := Real.exp_lt_exp.mpr hstep
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
    have hmul : Real.exp (emDefect (n + 1)) * (((n + 1 : ℕ) : ℝ) + 1 / 2) <
        Real.exp (emDefect n) * (((n + 1 : ℕ) : ℝ) + 1 / 2) :=
      mul_lt_mul_of_pos_right hEd_lt hpos
    have hsub : Real.exp (emDefect n) * (((n + 1 : ℕ) : ℝ) + 1 / 2) -
        Real.exp (emDefect n) * ((n : ℝ) + 1 / 2) = Real.exp (emDefect n) := by
      push_cast; ring
    have hEdn_lt2 : Real.exp (emDefect n) < 2 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr hdn_le1) hEd1_lt2
    linarith

private lemma floor_nonneg_of_pos {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Int.floor (Real.exp (harmonic n : ℝ) - 1) := by
  rw [Int.floor_nonneg]
  have h1 : (1 : ℝ) ≤ (harmonic n : ℝ) := harmonic_ge_one hn
  have h2 : (1 : ℝ) < Real.exp (harmonic n : ℝ) := by
    calc (1 : ℝ) < 1 + 1 := by norm_num
      _ < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      _ ≤ Real.exp (harmonic n : ℝ) := Real.exp_le_exp.mpr h1
  linarith

/--
"Conjecture: the difference sequence of A206911 consists of $2$s and $3$s."
- _Clark Kimberling_, Feb 13 2012

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
theorem conjecture_1 (n : ℕ) (hn : 1 ≤ n) : diff n = 2 ∨ diff n = 3 := by
  set x : ℝ := Real.exp (harmonic n : ℝ) - 1
  set y : ℝ := Real.exp (harmonic (n + 1) : ℝ) - 1
  obtain ⟨hgt1, hlt2⟩ := exp_harmonic_diff_bounds hn
  have hxy_gt : 1 < y - x := by dsimp only [x, y]; linarith
  have hxy_lt : y - x < 2 := by dsimp only [x, y]; linarith
  have hfx_nn : 0 ≤ ⌊x⌋ := floor_nonneg_of_pos hn
  have hfy_nn : 0 ≤ ⌊y⌋ := floor_nonneg_of_pos (Nat.le_succ_of_le hn)
  have hlo : ⌊x⌋ + 1 ≤ ⌊y⌋ := by
    rw [Int.le_floor]
    have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    push_cast
    linarith
  have hhi : ⌊y⌋ ≤ ⌊x⌋ + 2 := by
    have hlt3 : ⌊y⌋ < ⌊x⌋ + 3 := by
      rw [Int.floor_lt]
      have h1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
      push_cast
      linarith
    linarith
  have hdiff_eq : diff n = 1 + (⌊y⌋ - ⌊x⌋) := by
    dsimp only [diff, a]
    push_cast
    rw [Int.toNat_of_nonneg hfx_nn, Int.toNat_of_nonneg hfy_nn]
    ring
  have hcases : ⌊y⌋ - ⌊x⌋ = 1 ∨ ⌊y⌋ - ⌊x⌋ = 2 := by
    have hge : 1 ≤ ⌊y⌋ - ⌊x⌋ := by linarith
    have hle : ⌊y⌋ - ⌊x⌋ ≤ 2 := by linarith
    rcases lt_or_eq_of_le hge with hgt | h1
    · right; linarith
    · left; exact h1.symm
  rcases hcases with h1 | h2
  · left; linarith
  · right; linarith

private lemma count3_add_count2 (N : ℕ) : count3 N + count2 N = N := by
  induction N with
  | zero => simp [count3, count2]
  | succ N ih =>
    dsimp only [count3, count2] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rcases conjecture_1 (N + 1) (Nat.succ_pos N) with h2 | h3
    · have h23 : (2 : ℤ) ≠ 3 := by norm_num
      simp only [h2, h23, ite_true, ite_false]
      linarith
    · have h32 : (3 : ℤ) ≠ 2 := by norm_num
      simp only [h3, h32, ite_true, ite_false]
      linarith

private lemma count3_linear_eq (N : ℕ) :
    (count3 N : ℤ) = (a (N + 1) : ℤ) - (a 1 : ℤ) - 2 * (N : ℤ) := by
  have hsum : (3 : ℤ) * (count3 N : ℤ) + 2 * (count2 N : ℤ) = (a (N + 1) : ℤ) - (a 1 : ℤ) := by
    induction N with
    | zero => simp [count3, count2]
    | succ N ih =>
      dsimp only [count3, count2] at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast at ih ⊢
      have hdiff : (a (N + 1 + 1) : ℤ) - (a (N + 1) : ℤ) = diff (N + 1) := rfl
      rcases conjecture_1 (N + 1) (Nat.succ_pos N) with h2 | h3
      · have h23 : (2 : ℤ) ≠ 3 := by norm_num
        simp only [h2, h23, ite_true, ite_false]
        linarith
      · have h32 : (3 : ℤ) ≠ 2 := by norm_num
        simp only [h3, h32, ite_true, ite_false]
        linarith
  have htot : (count3 N : ℤ) + (count2 N : ℤ) = (N : ℤ) := by
    exact_mod_cast count3_add_count2 N
  linarith

/--
"Conjecture: the ratio (number of $3$s)/(number of $2$s) tends to a number between $3.5$ and $3.6$."
- _Clark Kimberling_, Feb 13 2012

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
theorem conjecture_2 :
    ∃ l : ℝ, 3.5 < l ∧ l < 3.6 ∧
      Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (count2 N : ℝ)) Filter.atTop (nhds l) := by
  obtain ⟨γ, htend_d, hγ⟩ := exists_emDefect_limit
  obtain ⟨hE_lo, hE_hi⟩ := exp_limit_bounds (hγ 7 (by norm_num))
  set E : ℝ := Real.exp γ
  set l : ℝ := (E - 1) / (2 - E)
  have h2E_pos : 0 < 2 - E := by linarith
  refine ⟨l, ?_, ?_, ?_⟩
  · dsimp only [l]
    rw [lt_div_iff₀ h2E_pos]
    linarith
  · dsimp only [l]
    rw [div_lt_iff₀ h2E_pos]
    linarith
  · -- Show count3 N / N → E - 1 and count2 N / N → 2 - E
    have hinv_zero : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hconst_div_zero : ∀ c : ℝ,
        Filter.Tendsto (fun N : ℕ => c / (N : ℝ)) Filter.atTop (nhds 0) := fun c => by
      have := hinv_zero.const_mul c
      simpa [div_eq_mul_inv, mul_zero] using this
    have htend_Ed :
        Filter.Tendsto (fun N : ℕ => Real.exp (emDefect (N + 1))) Filter.atTop (nhds E) := by
      have h1 : Filter.Tendsto (fun N : ℕ => emDefect (N + 1)) Filter.atTop (nhds γ) :=
        htend_d.comp (Filter.tendsto_add_atTop_nat 1)
      exact (Real.continuous_exp.tendsto γ).comp h1
    have htend_exp_div :
        Filter.Tendsto (fun N : ℕ => Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ))
          Filter.atTop (nhds E) := by
      have hfac : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + (3 / 2 : ℝ) / (N : ℝ))
          Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (hconst_div_zero (3 / 2))
      have hmul := htend_Ed.mul hfac
      rw [add_zero, mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      rw [exp_harmonic_eq (Nat.succ_pos N)]
      push_cast
      field_simp [hN0]
      ring
    have htend_floor_div :
        Filter.Tendsto (fun N : ℕ =>
          ((Int.floor (Real.exp (harmonic (N + 1) : ℝ) - 1) : ℤ) : ℝ) / (N : ℝ))
          Filter.atTop (nhds E) := by
      have hlo_t :
          Filter.Tendsto (fun N : ℕ =>
            Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ) - (2 : ℝ) / (N : ℝ))
            Filter.atTop (nhds (E - 0)) :=
        htend_exp_div.sub (hconst_div_zero 2)
      have hhi_t :
          Filter.Tendsto (fun N : ℕ =>
            Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ) - (1 : ℝ) / (N : ℝ))
            Filter.atTop (nhds (E - 0)) :=
        htend_exp_div.sub (hconst_div_zero 1)
      rw [sub_zero] at hlo_t hhi_t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        rw [← sub_div]
        exact div_le_div_of_nonneg_right
          (by linarith [Int.lt_floor_add_one (Real.exp (harmonic (N + 1) : ℝ) - 1)]) hN_pos.le
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        rw [← sub_div]
        exact div_le_div_of_nonneg_right
          (Int.floor_le (Real.exp (harmonic (N + 1) : ℝ) - 1)) hN_pos.le
    have htend_c3 :
        Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (N : ℝ)) Filter.atTop (nhds (E - 1)) := by
      have h1 := (htend_floor_div.sub (tendsto_const_nhds (x := (1 : ℝ)))).add
        (hconst_div_zero (1 - (a 1 : ℝ)))
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      have hc3 : (count3 N : ℝ) = (a (N + 1) : ℝ) - (a 1 : ℝ) - 2 * (N : ℝ) := by
        exact_mod_cast count3_linear_eq N
      have hfloor_cast :
          (((Int.floor (Real.exp (harmonic (N + 1) : ℝ) - 1)).toNat : ℕ) : ℝ) =
          ((Int.floor (Real.exp (harmonic (N + 1) : ℝ) - 1) : ℤ) : ℝ) := by
        have hnn := floor_nonneg_of_pos (Nat.succ_pos N)
        exact_mod_cast Int.toNat_of_nonneg hnn
      have ha_eq : (a (N + 1) : ℝ) = (N : ℝ) + 1 +
          ((Int.floor (Real.exp (harmonic (N + 1) : ℝ) - 1) : ℤ) : ℝ) := by
        dsimp only [a]
        push_cast
        rw [hfloor_cast]
      rw [hc3, ha_eq]
      field_simp [hN0]
      ring
    have htend_c2 :
        Filter.Tendsto (fun N : ℕ => (count2 N : ℝ) / (N : ℝ)) Filter.atTop (nhds (2 - E)) := by
      have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) - (count3 N : ℝ) / (N : ℝ))
          Filter.atTop (nhds (1 - (E - 1))) :=
        tendsto_const_nhds.sub htend_c3
      rw [show (1 : ℝ) - (E - 1) = 2 - E by ring] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      have hsum : (count3 N : ℝ) + (count2 N : ℝ) = (N : ℝ) := by
        exact_mod_cast count3_add_count2 N
      field_simp [hN0]
      linarith
    have hdiv := htend_c3.div htend_c2 h2E_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    exact div_div_div_cancel_right₀ hN0 (count3 N : ℝ) (count2 N : ℝ)

end OeisA206911
