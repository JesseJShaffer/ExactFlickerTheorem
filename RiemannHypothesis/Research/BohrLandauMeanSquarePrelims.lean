module

public import RiemannHypothesis.Research.AbelSummationGrowthEngine
public import Mathlib.Analysis.Complex.MeanValue

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BohrLandauMeanSquarePrelims

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine

@[expose] public section

/-!
# `GRH60b` Part 2 Prelims — Elementary Dirichlet Polynomial Mean-Square & Circle `L^2` Bound

Provides the reusable analytic engines for `BohrLandauPrimeExMollifierZeroDensityEngine`:
1. Exact `[-T, T]` orthogonality kernel `integral_nat_cpow_I_mul_neg_I` (`2T` diagonal, `2 sin / log` off-diagonal).
2. Harmonic upper bound `harmonic_sum_le_one_add_log`.
3. Montgomery–Vaughan diagonal + off-diagonal mean-square theorem `dirichletPoly_meanSquare_exact_and_bound`
   and `[T, 2T]` `O_{σ₀}(T)` corollary `dirichletPoly_Icc_T_2T_meanSquare_O_T` for `1/2 < σ₀`.
4. Circle `L^2` mean-value lower bound `circleAverage_norm_sq_ge` (`‖f c‖^2 ≤ circleAverage (‖f ·‖^2) c r`).
-/

private lemma intervalIntegral_finset_sum_c' {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, g i t = ∑ i ∈ s, ∫ t in a..b, g i t := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun t => ∑ j ∈ s, g j t) volume a b := by
      simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hg i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

/-- Exact Fourier/Dirichlet orthogonality kernel `∫_{-T}^T m^{it} n^{-it} dt`. -/
theorem integral_nat_cpow_I_mul_neg_I {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (T : ℝ) :
    ∫ t in (-T)..T, (m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      if m = n then ((2 * T : ℝ) : ℂ)
      else ((2 * Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T) /
        Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  split_ifs with hmn
  · subst hmn
    have hcongr : ∀ t : ℝ, (m : ℂ) ^ (Complex.I * (t : ℂ)) * (m : ℂ) ^ (-(Complex.I * (t : ℂ))) = (1 : ℂ) :=
      fun t => by rw [← Complex.cpow_add _ _ hmC, add_neg_cancel, Complex.cpow_zero]
    have h1 : ∫ t in (-T)..T, (m : ℂ) ^ (Complex.I * (t : ℂ)) * (m : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        ∫ _ in (-T)..T, (1 : ℂ) := intervalIntegral.integral_congr fun t _ => hcongr t
    rw [h1, intervalIntegral.integral_const, Complex.real_smul, mul_one]; push_cast; ring
  · set α : ℝ := Real.log ((m : ℝ) / (n : ℝ))
    have hq_ne1 : (m : ℝ) / (n : ℝ) ≠ 1 := fun h => hmn (by
      have heq : (m : ℝ) = (n : ℝ) := by rw [div_eq_one_iff_eq hn_pos.ne'] at h; exact h
      exact_mod_cast heq)
    have hα_ne0 : α ≠ 0 := fun h => hq_ne1 (by
      rcases Real.log_eq_zero.mp h with h0 | h1 | hm1
      · exfalso; exact (div_pos hm_pos hn_pos).ne' h0
      · exact h1
      · exfalso; linarith [div_pos hm_pos hn_pos])
    have hαC : Complex.I * (α : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα_ne0)
    have hcongr : ∀ t : ℝ, (m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) := fun t => by
      rw [Complex.cpow_def_of_ne_zero hmC, Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_add]
      congr 1
      have hm_log : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) from rfl, ← Complex.ofReal_log hm_pos.le]
      have hn_log : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_log hn_pos.le]
      rw [hm_log, hn_log]
      have hα_sub : (α : ℂ) = (Real.log (m : ℝ) : ℂ) - (Real.log (n : ℝ) : ℂ) := by
        dsimp only [α]; rw [Real.log_div hm_pos.ne' hn_pos.ne']; push_cast; ring
      rw [hα_sub]; ring
    simp_rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) / (Complex.I * (α : ℂ)))
          (Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))) t := fun t _ => by
      have hlin : HasDerivAt (fun x : ℝ => Complex.I * (α : ℂ) * (x : ℂ)) (Complex.I * (α : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (α : ℂ))
      convert hlin.cexp.div_const (Complex.I * (α : ℂ)) using 1
      field_simp [hαC, Complex.ofReal_ne_zero.mpr hα_ne0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hhi : Complex.I * (α : ℂ) * (T : ℂ) = ((α * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hlo : Complex.I * (α : ℂ) * ((-T : ℝ) : ℂ) = ((-(α * T) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [← sub_div, hhi, hlo, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hα_ne0]; ring

private lemma abs_log_nat_div_ge {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmN : m ≤ N) (hnN : n ≤ N) (hne : m ≠ n) :
    |(m : ℝ) - (n : ℝ)| / (N : ℝ) ≤ |Real.log ((m : ℝ) / (n : ℝ))| := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hltR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    have hlog_neg : Real.log ((m : ℝ) / (n : ℝ)) ≤ (m : ℝ) / (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
    have hlog_ge : ((n : ℝ) - (m : ℝ)) / (n : ℝ) ≤ -Real.log ((m : ℝ) / (n : ℝ)) := by
      have heq : 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
      linarith
    rw [abs_of_neg (by linarith), neg_sub]
    calc ((n : ℝ) - (m : ℝ)) / (N : ℝ) ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) hn_pos (by exact_mod_cast hnN)
      _ ≤ -Real.log ((m : ℝ) / (n : ℝ)) := hlog_ge
      _ ≤ |Real.log ((m : ℝ) / (n : ℝ))| := neg_le_abs _
  · have hgtR : (n : ℝ) < (m : ℝ) := by exact_mod_cast hgt
    have hlog_neg : Real.log ((n : ℝ) / (m : ℝ)) ≤ (n : ℝ) / (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
    have hlog_ge : ((m : ℝ) - (n : ℝ)) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
      rw [Real.log_div hm_pos.ne' hn_pos.ne']
      rw [Real.log_div hn_pos.ne' hm_pos.ne'] at hlog_neg
      have heq : 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - (n : ℝ)) / (m : ℝ) := by field_simp [hm_pos.ne']
      linarith
    rw [abs_of_pos (by linarith)]
    calc ((m : ℝ) - (n : ℝ)) / (N : ℝ) ≤ ((m : ℝ) - (n : ℝ)) / (m : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) hm_pos (by exact_mod_cast hmN)
      _ ≤ Real.log ((m : ℝ) / (n : ℝ)) := hlog_ge
      _ ≤ |Real.log ((m : ℝ) / (n : ℝ))| := le_abs_self _

theorem harmonic_sum_le_one_add_log (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log ((max N 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; constructor
        · intro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩
        · rintro (rfl | ⟨h1, h2⟩); exact ⟨Nat.succ_pos k, le_rfl⟩; exact ⟨h1, Nat.le_succ_of_le h2⟩
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      rw [max_eq_left hk1] at ih; rw [max_eq_left (Nat.succ_pos k)]; linarith

private lemma sum_inv_abs_sub_le {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), (1 : ℝ) / |(m : ℝ) - (n : ℝ)| ≤ 2 * (1 + Real.log (N : ℝ)) := by
  have hpart : (Finset.Icc 1 N).filter (· ≠ m) =
      (Finset.Icc 1 N).filter (· < m) ∪ (Finset.Icc 1 N).filter (m < ·) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨hn, hne⟩; rcases lt_or_gt_of_ne hne with h | h; exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, h⟩
    · rintro (⟨hn, h⟩ | ⟨hn, h⟩); exact ⟨hn, h.ne⟩; exact ⟨hn, h.ne'⟩
  have hdisj : Disjoint ((Finset.Icc 1 N).filter (· < m)) ((Finset.Icc 1 N).filter (m < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1.le h2
  rw [hpart, Finset.sum_union hdisj]
  have hlo_eq : ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / |(m : ℝ) - (n : ℝ)| =
      ∑ d ∈ ((Finset.Icc 1 N).filter (· < m)).image (fun n => m - n), (1 : ℝ) / (d : ℝ) := by
    rw [Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun a ha b hb hab => by
      have ha' : a ≤ m := (Finset.mem_filter.mp ha).2.le
      have hb' : b ≤ m := (Finset.mem_filter.mp hb).2.le
      rw [← Nat.sub_sub_self ha', hab, Nat.sub_sub_self hb']]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnm : n < m := (Finset.mem_filter.mp hn).2
    have hmR : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
    rw [abs_of_pos (by linarith), show ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) by rw [Nat.cast_sub hnm.le]]
  have hlo : ∑ n ∈ (Finset.Icc 1 N).filter (· < m), (1 : ℝ) / |(m : ℝ) - (n : ℝ)| ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / d := by
    rw [hlo_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun n hn => by
      obtain ⟨_, hnm⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hnm, le_trans (Nat.sub_le m n) hmN⟩)
      (fun _ _ _ => by positivity)
  have hhi_eq : ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / |(m : ℝ) - (n : ℝ)| =
      ∑ d ∈ ((Finset.Icc 1 N).filter (m < ·)).image (fun n => n - m), (1 : ℝ) / (d : ℝ) := by
    rw [Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun a ha b hb hab => by
      have ha' : m ≤ a := (Finset.mem_filter.mp ha).2.le
      have hb' : m ≤ b := (Finset.mem_filter.mp hb).2.le
      rw [← Nat.sub_add_cancel ha', hab, Nat.sub_add_cancel hb']]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmn : m < n := (Finset.mem_filter.mp hn).2
    have hnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    rw [abs_of_neg (by linarith), neg_sub, show ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) by rw [Nat.cast_sub hmn.le]]
  have hhi : ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), (1 : ℝ) / |(m : ℝ) - (n : ℝ)| ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / d := by
    rw [hhi_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun n hn => by
      obtain ⟨hn_icc, hmn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hmn, le_trans (Nat.sub_le n m) (Finset.mem_Icc.mp hn_icc).2⟩)
      (fun _ _ _ => by positivity)
  have hharm := harmonic_sum_le_one_add_log N
  rw [max_eq_left (hm1.trans hmN)] at hharm
  linarith

/-- **Elementary Dirichlet Polynomial Mean-Square Orthogonality & Montgomery–Vaughan Bound:**
    Exact `[-T, T]` Fourier expansion and diagonal + off-diagonal upper bound
    `(2T + 4N(1 + log N)) ∑ |a_n|^2 n^{-2σ₀}`. -/
theorem dirichletPoly_meanSquare_exact_and_bound {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℂ)
    (σ₀ : ℝ) {T : ℝ} (_hT : 0 ≤ T) :
    (∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 =
      2 * T * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀)) +
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
          (star (a m) * a n * (((m : ℝ) ^ (-σ₀) * (n : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
            ((2 * Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T) / Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)).re) ∧
    (∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 ≤
      (2 * T + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀)) := by
  let c : ℕ → ℂ := fun n => a n * (((n : ℝ) ^ (-σ₀) : ℝ) : ℂ)
  have hc_norm_sq : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ^ 2 = ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) := fun n _ => by
    dsimp only [c]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    congr 1
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-σ₀)) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1; ring
  have hterm_rew : ∀ n ∈ Finset.Icc 1 N, ∀ t : ℝ,
      a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ))) = c n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := fun n hn t => by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1)
    rw [show -((σ₀ : ℂ) + Complex.I * (t : ℂ)) = (-(σ₀ : ℂ)) + (-(Complex.I * (t : ℂ))) by ring,
      Complex.cpow_add _ _ hnC,
      show (n : ℂ) ^ (-(σ₀ : ℂ)) = (((n : ℝ) ^ (-σ₀) : ℝ) : ℂ) by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg n)]]
    dsimp only [c]; ring
  have hsq_exp : ∀ t : ℝ,
      ((‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          star (c m) * c n * ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := fun t => by
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ))) =
        ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) :=
      Finset.sum_congr rfl fun n hn => hterm_rew n hn t
    rw [hsum_eq, ← Complex.normSq_eq_norm_sq,
      show ((Complex.normSq (∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) : ℝ) : ℂ) =
        starRingEnd ℂ (∑ m ∈ Finset.Icc 1 N, c m * (m : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
          (∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) by
        rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj]]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm1)
    have hconj : starRingEnd ℂ ((m : ℂ) ^ (-(Complex.I * (t : ℂ)))) = (m : ℂ) ^ (Complex.I * (t : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hmC, Complex.cpow_def_of_ne_zero hmC, ← Complex.exp_conj,
        map_mul, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        show Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) from by
          rw [show (m : ℂ) = ((m : ℝ) : ℂ) from rfl, ← Complex.ofReal_log hm_pos.le],
        Complex.conj_ofReal]
      congr 1; ring
    rw [hconj, ← congrFun Complex.star_def (c m)]; ring
  have hint_mn : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable
      (fun t : ℝ => star (c m) * c n * ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))))
      volume (-T) T := fun m hm n hn => by
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1)
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    refine Continuous.intervalIntegrable (Continuous.const_mul ?_ _) _ _
    exact (Continuous.const_cpow (by fun_prop) (Or.inl hmC)).mul (Continuous.const_cpow (by fun_prop) (Or.inl hnC))
  have hidC : ((∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        star (c m) * c n * ∫ t in (-T)..T, (m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hsq_exp]
    rw [intervalIntegral_finset_sum_c' (Finset.Icc 1 N)
      (fun m t => ∑ n ∈ Finset.Icc 1 N, star (c m) * c n * ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))))
      (fun m hm => by
        have hfun : (∑ n ∈ Finset.Icc 1 N, fun t : ℝ =>
            star (c m) * c n * ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))))) =
            fun t : ℝ => ∑ n ∈ Finset.Icc 1 N,
              star (c m) * c n * ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
          ext t; simp [Finset.sum_apply]
        rw [← hfun]; exact IntervalIntegrable.sum (Finset.Icc 1 N) fun n hn => hint_mn m hm n hn)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [intervalIntegral_finset_sum_c' (Finset.Icc 1 N)
      (fun n t => star (c m) * c n * ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))))
      (fun n hn => hint_mn m hm n hn)]
    refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
  have hidR : ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 =
      2 * T * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀)) +
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
          (star (a m) * a n * (((m : ℝ) ^ (-σ₀) * (n : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
            ((2 * Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T) / Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)).re := by
    have hre := congrArg Complex.re hidC
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    have hsplit_m : ∀ m ∈ Finset.Icc 1 N,
        (∑ n ∈ Finset.Icc 1 N, (star (c m) * c n *
          ∫ t in (-T)..T, (m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re) =
        2 * T * (‖a m‖ ^ 2 * (m : ℝ) ^ (-2 * σ₀)) +
          ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
            (star (a m) * a n * (((m : ℝ) ^ (-σ₀) * (n : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
              ((2 * Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T) / Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)).re := by
      intro m hm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (· = m)]
      have hdiag : (Finset.Icc 1 N).filter (· = m) = {m} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
      rw [hdiag, Finset.sum_singleton, integral_nat_cpow_I_mul_neg_I (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).1 T,
        ite_eq_left rfl]
      have hdiag_re : (star (c m) * c m * ((2 * T : ℝ) : ℂ)).re = 2 * T * (‖a m‖ ^ 2 * (m : ℝ) ^ (-2 * σ₀)) := by
        rw [show star (c m) * c m = ((‖c m‖ ^ 2 : ℝ) : ℂ) by
            rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq],
          ← Complex.ofReal_mul, Complex.ofReal_re, hc_norm_sq m (Finset.mem_Icc.mp hm).1]; ring
      rw [hdiag_re]; congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn_icc, hne⟩ := Finset.mem_filter.mp hn
      rw [integral_nat_cpow_I_mul_neg_I (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn_icc).1 T,
        ite_eq_right (Ne.symm hne)]
      congr 1; dsimp only [c]; rw [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    have hsum_re : ∀ m ∈ Finset.Icc 1 N,
        (∑ n ∈ Finset.Icc 1 N, star (c m) * c n *
          ∫ t in (-T)..T, (m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re =
        ∑ n ∈ Finset.Icc 1 N, (star (c m) * c n *
          ∫ t in (-T)..T, (m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := fun m _ =>
      Complex.re_sum _ _
    rw [Finset.sum_congr rfl hsum_re, Finset.sum_congr rfl hsplit_m, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨hidR, ?_⟩
  rw [hidR]
  have hoff_le : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
      (star (a m) * a n * (((m : ℝ) ^ (-σ₀) * (n : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
        ((2 * Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T) / Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)).re ≤
      (4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) := by
    have hterm_le : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
        (star (a m) * a n * (((m : ℝ) ^ (-σ₀) * (n : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
          ((2 * Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T) / Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)).re ≤
          (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|) := fun m hm n hn' => by
      obtain ⟨hn_icc, hne⟩ := Finset.mem_filter.mp hn'
      have hm1 := (Finset.mem_Icc.mp hm).1; have hmN := (Finset.mem_Icc.mp hm).2
      have hn1 := (Finset.mem_Icc.mp hn_icc).1; have hnN := (Finset.mem_Icc.mp hn_icc).2
      have hre_c : star (a m) * a n * (((m : ℝ) ^ (-σ₀) * (n : ℝ) ^ (-σ₀) : ℝ) : ℂ) = star (c m) * c n := by
        dsimp only [c]; rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
      rw [hre_c]
      have hlog_ge := abs_log_nat_div_ge hm1 hn1 hmN hnN (Ne.symm hne)
      have hmn_pos : 0 < |(m : ℝ) - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hne)))
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hlog_pos : 0 < |Real.log ((m : ℝ) / (n : ℝ))| := lt_of_lt_of_le (div_pos hmn_pos hN_pos) hlog_ge
      have hker : |2 * Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T) / Real.log ((m : ℝ) / (n : ℝ))| ≤
          2 * (N : ℝ) / |(m : ℝ) - (n : ℝ)| := by
        rw [abs_div, abs_mul, abs_two]
        calc 2 * |Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T)| / |Real.log ((m : ℝ) / (n : ℝ))|
            ≤ 2 * 1 / |Real.log ((m : ℝ) / (n : ℝ))| := by gcongr; exact Real.abs_sin_le_one _
          _ ≤ 2 / (|(m : ℝ) - (n : ℝ)| / (N : ℝ)) := by rw [mul_one]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
          _ = 2 * (N : ℝ) / |(m : ℝ) - (n : ℝ)| := by rw [div_div_eq_mul_div]
      calc (star (c m) * c n * ((2 * Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T) / Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)).re
          ≤ ‖star (c m) * c n * ((2 * Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T) / Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)‖ := Complex.re_le_norm _
        _ = ‖c m‖ * ‖c n‖ * |2 * Real.sin (Real.log ((m : ℝ) / (n : ℝ)) * T) / Real.log ((m : ℝ) / (n : ℝ))| := by
            rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖c m‖ * ‖c n‖ * (2 * (N : ℝ) / |(m : ℝ) - (n : ℝ)|) := by gcongr
        _ = (2 * ‖c m‖ * ‖c n‖) * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|) := by ring
        _ ≤ (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|) := by
            gcongr; exact two_mul_le_add_sq _ _
    have hsum_maj : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
          (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|) =
        2 * (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2 * ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), (1 : ℝ) / |(m : ℝ) - (n : ℝ)| := by
      have hsplit : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
            (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|) =
          (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), ‖c m‖ ^ 2 * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|)) +
            (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), ‖c n‖ ^ 2 * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|)) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      have hsymm : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), ‖c n‖ ^ 2 * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|) =
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), ‖c m‖ ^ 2 * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|) := by
        have h1 : ∀ m ∈ Finset.Icc 1 N, (∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), ‖c n‖ ^ 2 * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|)) =
            ∑ n ∈ Finset.Icc 1 N, if n ≠ m then ‖c n‖ ^ 2 * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|) else 0 := fun m _ =>
          Finset.sum_filter _ _
        have h2 : ∀ m ∈ Finset.Icc 1 N, (∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), ‖c m‖ ^ 2 * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|)) =
            ∑ n ∈ Finset.Icc 1 N, if n ≠ m then ‖c m‖ ^ 2 * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|) else 0 := fun m _ =>
          Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
        by_cases hnm : n = m
        · subst hnm; simp
        · simp only [hnm, Ne.symm hnm, ne_eq, not_false_eq_true, ↓reduceIte]; rw [abs_sub_comm]
      rw [hsplit, hsymm, ← two_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), _
        ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), (‖c m‖ ^ 2 + ‖c n‖ ^ 2) * ((N : ℝ) / |(m : ℝ) - (n : ℝ)|) :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm_le m hm n hn
      _ = 2 * (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2 * ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), (1 : ℝ) / |(m : ℝ) - (n : ℝ)| := hsum_maj
      _ ≤ 2 * (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2 * (2 * (1 + Real.log (N : ℝ))) := by
          gcongr with m hm
          exact sum_inv_abs_sub_le (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
      _ = (4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) := by
          rw [← Finset.sum_mul]
          rw [show (∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2) = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) from
            Finset.sum_congr rfl fun n hn => hc_norm_sq n (Finset.mem_Icc.mp hn).1]
          ring
  linarith

/-- **Unconditional `[T, 2T]` `O_{σ₀}(T)` Mean-Square Bound (`1/2 < σ₀`):**
    Combines `dirichletPoly_meanSquare_exact_and_bound` with `LSeries_one_eq_riemannZeta` and
    `riemannZeta_re_le_of_one_lt` to bound `∫_T^{2T} |D_N(σ₀ + it)|^2 dt ≤ (16 σ₀ / (2 σ₀ - 1)) * T`. -/
theorem dirichletPoly_Icc_T_2T_meanSquare_O_T {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℂ)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) {T : ℝ} (hT : 0 ≤ T)
    (ha : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ 1)
    (hNT : (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ T) :
    ∫ t in T..(2 * T), ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 ≤
      ((16 * σ₀) / (2 * σ₀ - 1)) * T := by
  have h2σ : 1 < 2 * σ₀ := by linarith
  have hcont : Continuous (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm (continuous_finsetSum _ fun n hn => ?_)) 2
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    exact Continuous.const_mul (Continuous.const_cpow (by fun_prop) (Or.inl hnC)) _
  have hsub : ∫ t in T..(2 * T),
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 ≤
      ∫ t in (-(2 * T))..(2 * T),
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (ae_of_all _ fun _ => sq_nonneg _) (hcont.intervalIntegrable _ _)
  have hmv := (dirichletPoly_meanSquare_exact_and_bound hN a σ₀ (by linarith : 0 ≤ 2 * T)).2
  have hS_one : LSeriesSummable 1 ((2 * σ₀ : ℝ) : ℂ) :=
    LSeriesSummable_one_iff.mpr (by simpa using h2σ)
  have hsum_term : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) ≤
      ∑ n ∈ Finset.Icc 1 N, (LSeries.term 1 ((2 * σ₀ : ℝ) : ℂ) n).re := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn1
    have han1 : ‖a n‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2
      simpa using this
    rw [LSeries.term_of_ne_zero hn0, Pi.one_apply, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right han1 (Real.rpow_nonneg (Nat.cast_nonneg n) (-2 * σ₀))
  have htsum : ∑ n ∈ Finset.Icc 1 N, (LSeries.term 1 ((2 * σ₀ : ℝ) : ℂ) n).re ≤
      (2 * σ₀) / (2 * σ₀ - 1) := by
    calc ∑ n ∈ Finset.Icc 1 N, (LSeries.term 1 ((2 * σ₀ : ℝ) : ℂ) n).re
        ≤ ∑' n : ℕ, (LSeries.term 1 ((2 * σ₀ : ℝ) : ℂ) n).re := by
          refine Summable.sum_le_tsum (Finset.Icc 1 N) (fun n _ => ?_)
            (Complex.hasSum_re hS_one.hasSum).summable
          rcases eq_or_ne n 0 with rfl | hn0
          · simp [LSeries.term_zero]
          · rw [LSeries.term_of_ne_zero hn0, Pi.one_apply, ← Complex.ofReal_natCast,
              ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_one, ← Complex.ofReal_div,
              Complex.ofReal_re]
            positivity
      _ = (LSeries 1 ((2 * σ₀ : ℝ) : ℂ)).re := (Complex.hasSum_re hS_one.hasSum).tsum_eq
      _ = (riemannZeta ((2 * σ₀ : ℝ) : ℂ)).re := by rw [LSeries_one_eq_riemannZeta (by simpa using h2σ)]
      _ ≤ (2 * σ₀) / (2 * σ₀ - 1) := riemannZeta_re_le_of_one_lt h2σ
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hcoef_le : 2 * (2 * T) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ 8 * T := by linarith
  calc ∫ t in T..(2 * T), ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2
      ≤ (2 * (2 * T) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ₀) := hsub.trans hmv
    _ ≤ (8 * T) * ((2 * σ₀) / (2 * σ₀ - 1)) :=
        mul_le_mul hcoef_le (hsum_term.trans htsum) hsum_nn (by linarith)
    _ = ((16 * σ₀) / (2 * σ₀ - 1)) * T := by ring

/-- Circle `L^2` Mean-Value Lower Bound (`‖f c‖^2 ≤ circleAverage (‖f ·‖^2) c r`). -/
theorem circleAverage_norm_sq_ge {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c r)) :
    ‖f c‖ ^ 2 ≤ Real.circleAverage (fun z => ‖f z‖ ^ 2) c r := by
  have hf_diff : DiffContOnCl ℂ f (Metric.ball c |r|) := by
    rw [abs_of_pos hr]
    have hcb : DifferentiableOn ℂ f (Metric.closedBall c r) := hf.differentiableOn
    exact ⟨hcb.mono Metric.ball_subset_closedBall, by rw [closure_ball c hr.ne']; exact hcb.continuousOn⟩
  have havg : Real.circleAverage f c r = f c := hf_diff.circleAverage
  have hnorm_le : ‖f c‖ ≤ Real.circleAverage (fun z => ‖f z‖) c r := by
    rw [← havg]; exact Real.norm_circleAverage_le_circleAverage_norm
  set μ : ℝ := Real.circleAverage (fun z => ‖f z‖) c r
  have hcont_norm : ContinuousOn (fun z => ‖f z‖) (Metric.sphere c |r|) := by
    rw [abs_of_pos hr]; exact hf.continuousOn.norm.mono Metric.sphere_subset_closedBall
  have hcont_sq : ContinuousOn (fun z => ‖f z‖ ^ 2) (Metric.sphere c |r|) := by
    rw [abs_of_pos hr]; exact (hf.continuousOn.norm.pow 2).mono Metric.sphere_subset_closedBall
  have hint_norm : CircleIntegrable (fun z => ‖f z‖) c r := hcont_norm.circleIntegrable'
  have hint_sq : CircleIntegrable (fun z => ‖f z‖ ^ 2) c r := hcont_sq.circleIntegrable'
  have hint_const : CircleIntegrable (fun _ : ℂ => μ ^ 2) c r :=
    continuousOn_const.circleIntegrable'
  have hint_mid : CircleIntegrable (fun z => (2 * μ) * ‖f z‖) c r := hint_norm.smul (2 * μ)
  have hint_sub : CircleIntegrable (fun z => ‖f z‖ ^ 2 - (2 * μ) * ‖f z‖) c r := hint_sq.sub hint_mid
  have hvar_nn : 0 ≤ Real.circleAverage (fun z => (‖f z‖ ^ 2 - (2 * μ) * ‖f z‖) + μ ^ 2) c r := by
    refine Real.circleAverage_nonneg_of_nonneg fun z _ => ?_
    have : (‖f z‖ ^ 2 - (2 * μ) * ‖f z‖) + μ ^ 2 = (‖f z‖ - μ) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  rw [Real.circleAverage_fun_add hint_sub hint_const,
    Real.circleAverage_fun_sub hint_sq hint_mid,
    show (fun z => (2 * μ) * ‖f z‖) = (fun z => (2 * μ) • ‖f z‖) from rfl,
    Real.circleAverage_fun_smul, Real.circleAverage_const] at hvar_nn
  change 0 ≤ Real.circleAverage (fun z => ‖f z‖ ^ 2) c r - (2 * μ) * μ + μ ^ 2 at hvar_nn
  nlinarith [norm_nonneg (f c)]

end

#print axioms integral_nat_cpow_I_mul_neg_I
#print axioms harmonic_sum_le_one_add_log
#print axioms dirichletPoly_meanSquare_exact_and_bound
#print axioms dirichletPoly_Icc_T_2T_meanSquare_O_T
#print axioms circleAverage_norm_sq_ge

end ExactFlickerTheorem.RiemannHypothesis.Research.BohrLandauMeanSquarePrelims
