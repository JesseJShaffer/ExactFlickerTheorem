import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

/-!
# Peg Board Point #62 — Green's Open Problem 44 (Large Sieve Case `p_1000 < √N`)

Unconditional Lean 4.36 proof of `Green44.green_44.variants.less_than_sqrt` from
`FormalConjectures/GreensOpenProblems/44.lean`:

  `theorem green_44.variants.less_than_sqrt :`
  `    ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),`
  `      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)`
  `      (∀ i, (p i).Prime) →`
  `      StrictMono p →`
  `      (p 999) ^ 2 < N →`
  `      (∀ i, (A i).card = (p i) / 2) →`
  `      10 * remaining.card ≤ N`

Proof summary (Gallagher 1967 Sobolev Large Sieve + `ZMod (p i)` Parseval):
1. For `S = remaining ⊆ Icc 1 N` and `M = N / 2`, set `F t = ∑ x ∈ S, exp (2πi (x - M) t)` with
   derivative `F' t = ∑ x ∈ S, (2πi (x - M)) * exp (2πi (x - M) t)`.
2. Writing `g t = (F t).re ^ 2 + (F t).im ^ 2` and `h t = (F' t).re ^ 2 + (F' t).im ^ 2`, we have
   `|g' t| ≤ (1 / lam) * g t + lam * h t` for every `lam > 0`. Integrating FTC over
   `[α - δ / 2, α + δ / 2]` yields Gallagher's Sobolev inequality
   `g α ≤ ∫ t in (α - δ / 2)..(α + δ / 2), ((1 / δ + 1 / lam) * g t + lam * h t)`.
3. The rational points `a / p i` (`i : Fin 1000`, `1 ≤ a < p i`) are pairwise separated by at least
   `δ = 1 / Q ^ 2` (`Q = p 999`) with disjoint `δ`-intervals inside `[0, 1]`.
4. Exact orthogonality evaluates `∫_0^1 g = S.card` and `∫_0^1 h ≤ (2π (N / 2 + 1)) ^ 2 * S.card`.
   Setting `lam = 1 / (2π (N / 2 + 1))` gives `∑_{i, a} g (a / p i) ≤ 8 * N * S.card`.
5. Root-of-unity orthogonality and Cauchy–Schwarz mod `p i` yield
   `∑_{a=1}^{p_i - 1} g (a / p_i) ≥ (1 / 2) * S.card ^ 2` for each prime `p i`, so
   `500 * S.card ^ 2 ≤ 8 * N * S.card` and hence `10 * S.card ≤ N`.
-/

namespace Green44

open scoped Nat

section Helpers

private noncomputable def eTerm (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I))

private lemma continuous_eTerm (k : ℤ) : Continuous (eTerm k) :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private lemma hasDerivAt_eTerm (k : ℤ) (t : ℝ) :
    HasDerivAt (eTerm k) (((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I) * eTerm k t) t := by
  unfold eTerm
  set c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I)
  have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * c) c t := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    simpa [one_mul] using h1.mul_const c
  simpa [mul_comm] using hlin.cexp

private lemma eTerm_zero_val (k : ℤ) : eTerm k 0 = 1 := by simp [eTerm]

private lemma eTerm_one_val (k : ℤ) : eTerm k 1 = 1 := by
  unfold eTerm
  have harg : ((1 : ℝ) : ℂ) * (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma eTerm_mul_conj (k l : ℤ) (t : ℝ) :
    eTerm k t * starRingEnd ℂ (eTerm l t) = eTerm (k - l) t := by
  unfold eTerm
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma hasDerivAt_complex_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun x : ℝ => (f x).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_complex_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun x : ℝ => (f x).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma continuous_sum_fn {ι E : Type*} [DecidableEq ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t : ℝ => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : E)))
  | @insert x s hx ih =>
    have hfun : (fun t => ∑ i ∈ insert x s, f i t) = (fun t => f x t + ∑ i ∈ s, f i t) := by
      funext t; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_sum_cont {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx_c : Continuous (f x) := hf x (Finset.mem_insert_self x s)
    have hs_c : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_c : Continuous (fun t => ∑ i ∈ s, f i t) := continuous_sum_fn s f hs_c
    have hfun : (fun t => ∑ i ∈ insert x s, f i t) = (fun t => f x t + ∑ i ∈ s, f i t) := by
      funext t; exact Finset.sum_insert hx
    rw [hfun, intervalIntegral.integral_add (hx_c.intervalIntegrable a b)
      (hsum_c.intervalIntegrable a b), ih hs_c, Finset.sum_insert hx]

private lemma integral_eTerm_re (z : ℂ) (d : ℤ) :
    ∫ t in (0 : ℝ)..1, (z * eTerm d t).re = if d = 0 then z.re else 0 := by
  split_ifs with hd
  · subst hd
    have hfun : (fun t : ℝ => (z * eTerm 0 t).re) = (fun _ : ℝ => z.re) := by
      funext t; simp [eTerm]
    rw [hfun]; simp
  · set c : ℂ := ((2 * Real.pi * (d : ℝ) : ℝ) * Complex.I)
    have hc_ne : c ≠ 0 := by
      have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
      have hd_r : (d : ℝ) ≠ 0 := by exact_mod_cast hd
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hd_r))
        Complex.I_ne_zero
    let F : ℝ → ℝ := fun t => ((z / c) * eTerm d t).re
    have hderiv : ∀ t : ℝ, HasDerivAt F ((z * eTerm d t).re) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => (z / c) * eTerm d x)
          ((z / c) * (c * eTerm d t)) t := (hasDerivAt_eTerm d t).const_mul (z / c)
      rw [← mul_assoc, div_mul_cancel₀ z hc_ne] at h1
      exact hasDerivAt_complex_re h1
    have hcont : Continuous (fun t : ℝ => (z * eTerm d t).re) :=
      Complex.continuous_re.comp (continuous_const.mul (continuous_eTerm d))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable 0 1)]
    simp only [F, eTerm_one_val, eTerm_zero_val, sub_self]

private lemma normSq_eq_mul_conj_re (w : ℂ) :
    w.re ^ 2 + w.im ^ 2 = (w * starRingEnd ℂ w).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma integral_trigPoly_normSq (S : Finset ℕ) (M : ℤ) (coeff : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..1,
      ((∑ x ∈ S, coeff x * eTerm ((x : ℤ) - M) t).re ^ 2 +
        (∑ x ∈ S, coeff x * eTerm ((x : ℤ) - M) t).im ^ 2) =
      ∑ x ∈ S, ((coeff x).re ^ 2 + (coeff x).im ^ 2) := by
  have hexp : ∀ t : ℝ,
      ((∑ x ∈ S, coeff x * eTerm ((x : ℤ) - M) t).re ^ 2 +
        (∑ x ∈ S, coeff x * eTerm ((x : ℤ) - M) t).im ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S,
        ((coeff x * starRingEnd ℂ (coeff y)) * eTerm ((x : ℤ) - (y : ℤ)) t).re := by
    intro t
    rw [normSq_eq_mul_conj_re, map_sum, Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_mul]
    have heq : (coeff x * eTerm ((x : ℤ) - M) t) *
        (starRingEnd ℂ (coeff y) * starRingEnd ℂ (eTerm ((y : ℤ) - M) t)) =
        (coeff x * starRingEnd ℂ (coeff y)) *
          (eTerm ((x : ℤ) - M) t * starRingEnd ℂ (eTerm ((y : ℤ) - M) t)) := by ring
    rw [heq, eTerm_mul_conj, show ((x : ℤ) - M) - ((y : ℤ) - M) = (x : ℤ) - (y : ℤ) by ring]
  simp_rw [hexp]
  have hcont_term : ∀ x y : ℕ,
      Continuous (fun t : ℝ =>
        ((coeff x * starRingEnd ℂ (coeff y)) * eTerm ((x : ℤ) - (y : ℤ)) t).re) := fun x y =>
    Complex.continuous_re.comp (continuous_const.mul (continuous_eTerm ((x : ℤ) - (y : ℤ))))
  rw [intervalIntegral_sum_cont S _ 0 1 (fun x _ => continuous_sum_fn S _ (fun y _ => hcont_term x y))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [intervalIntegral_sum_cont S _ 0 1 (fun y _ => hcont_term x y)]
  simp_rw [integral_eTerm_re]
  rw [Finset.sum_eq_single x]
  · simp only [sub_self, ↓reduceIte]
    exact (normSq_eq_mul_conj_re (coeff x)).symm
  · intro y _ hyx
    have hne : (x : ℤ) - (y : ℤ) ≠ 0 := by
      intro h0; exact hyx (by exact_mod_cast (sub_eq_zero.mp h0).symm)
    simp [hne]
  · intro hnx; exact absurd hx hnx

private lemma sobolev_point_bound {F F' : ℝ → ℂ}
    (hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t)
    (hcontF : Continuous F) (hcontF' : Continuous F')
    {α δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) :
    (F α).re ^ 2 + (F α).im ^ 2 ≤
      ∫ t in (α - δ / 2)..(α + δ / 2),
        ((1 / δ + 1 / lam) * ((F t).re ^ 2 + (F t).im ^ 2) +
          lam * ((F' t).re ^ 2 + (F' t).im ^ 2)) := by
  let g : ℝ → ℝ := fun t => (F t).re ^ 2 + (F t).im ^ 2
  let h : ℝ → ℝ := fun t => (F' t).re ^ 2 + (F' t).im ^ 2
  let g' : ℝ → ℝ := fun t => 2 * ((F t).re * (F' t).re + (F t).im * (F' t).im)
  let K : ℝ → ℝ := fun t => (1 / lam) * g t + lam * h t
  have hdg : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hre := hasDerivAt_complex_re (hderiv t)
    have him := hasDerivAt_complex_im (hderiv t)
    have hsum : HasDerivAt (fun x : ℝ => (F x).re * (F x).re + (F x).im * (F x).im)
        ((F' t).re * (F t).re + (F t).re * (F' t).re +
          ((F' t).im * (F t).im + (F t).im * (F' t).im)) t :=
      (hre.mul hre).add (him.mul him)
    have hfun : (fun x : ℝ => (F x).re * (F x).re + (F x).im * (F x).im) = g := by
      funext x; simp only [g, sq]
    have hval : (F' t).re * (F t).re + (F t).re * (F' t).re +
        ((F' t).im * (F t).im + (F t).im * (F' t).im) = g' t := by
      simp only [g']; ring
    rw [hfun, hval] at hsum
    exact hsum
  have hcont_g : Continuous g :=
    ((Complex.continuous_re.comp hcontF).pow 2).add ((Complex.continuous_im.comp hcontF).pow 2)
  have hcont_h : Continuous h :=
    ((Complex.continuous_re.comp hcontF').pow 2).add ((Complex.continuous_im.comp hcontF').pow 2)
  have hcont_g' : Continuous g' :=
    continuous_const.mul
      (((Complex.continuous_re.comp hcontF).mul (Complex.continuous_re.comp hcontF')).add
        ((Complex.continuous_im.comp hcontF).mul (Complex.continuous_im.comp hcontF')))
  have hcont_K : Continuous K :=
    (Continuous.mul continuous_const hcont_g).add (Continuous.mul continuous_const hcont_h)
  have hK_nonneg : ∀ t : ℝ, 0 ≤ K t := by
    intro t
    have hg0 : 0 ≤ g t := by positivity
    have hh0 : 0 ≤ h t := by positivity
    exact add_nonneg (mul_nonneg (by positivity) hg0) (mul_nonneg (le_of_lt hlam) hh0)
  have hgrad_le : ∀ t : ℝ, g' t ≤ K t ∧ -g' t ≤ K t := by
    intro t
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hsq1 : 0 ≤ ((F t).re - lam * (F' t).re) ^ 2 + ((F t).im - lam * (F' t).im) ^ 2 := by
      positivity
    have hsq2 : 0 ≤ ((F t).re + lam * (F' t).re) ^ 2 + ((F t).im + lam * (F' t).im) ^ 2 := by
      positivity
    have hK_mul : lam * K t = g t + lam ^ 2 * h t := by
      simp only [K]; field_simp [hlam_ne]
    exact ⟨le_of_mul_le_mul_left (by rw [hK_mul]; simp only [g, h, g'] at hsq1 ⊢; nlinarith) hlam,
      le_of_mul_le_mul_left (by rw [hK_mul]; simp only [g, h, g'] at hsq2 ⊢; nlinarith) hlam⟩
  set a : ℝ := α - δ / 2 with ha_def
  set b : ℝ := α + δ / 2 with hb_def
  have hab : a ≤ b := by rw [ha_def, hb_def]; linarith
  have hpoint : ∀ t ∈ Set.Icc a b, g α ≤ g t + ∫ u in a..b, K u := by
    intro t ht
    have hta : a ≤ t := ht.1
    have htb : t ≤ b := ht.2
    have hαa : a ≤ α := by rw [ha_def]; linarith
    have hαb : α ≤ b := by rw [hb_def]; linarith
    have hdiff : g α - g t ≤ ∫ u in a..b, K u := by
      rcases le_or_gt t α with hle | hgt
      · have hftc : ∫ u in t..α, g' u = g α - g t :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hdg u)
            (hcont_g'.intervalIntegrable t α)
        have h1 : ∫ u in t..α, g' u ≤ ∫ u in t..α, K u :=
          intervalIntegral.integral_mono_on hle (hcont_g'.intervalIntegrable t α)
            (hcont_K.intervalIntegrable t α) (fun u _ => (hgrad_le u).1)
        have hs1 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_K.intervalIntegrable (μ := MeasureTheory.volume) a t)
          (hcont_K.intervalIntegrable (μ := MeasureTheory.volume) t α)
        have hs2 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_K.intervalIntegrable (μ := MeasureTheory.volume) a α)
          (hcont_K.intervalIntegrable (μ := MeasureTheory.volume) α b)
        have hn1 : 0 ≤ ∫ u in a..t, K u :=
          intervalIntegral.integral_nonneg hta (fun u _ => hK_nonneg u)
        have hn2 : 0 ≤ ∫ u in α..b, K u :=
          intervalIntegral.integral_nonneg hαb (fun u _ => hK_nonneg u)
        linarith
      · have hle : α ≤ t := le_of_lt hgt
        have hftc : ∫ u in α..t, g' u = g t - g α :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hdg u)
            (hcont_g'.intervalIntegrable α t)
        have h1 : ∫ u in α..t, (-g' u) ≤ ∫ u in α..t, K u :=
          intervalIntegral.integral_mono_on hle (hcont_g'.neg.intervalIntegrable α t)
            (hcont_K.intervalIntegrable α t) (fun u _ => (hgrad_le u).2)
        have hneg : ∫ u in α..t, (-g' u) = -(∫ u in α..t, g' u) :=
          intervalIntegral.integral_neg
        have hs1 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_K.intervalIntegrable (μ := MeasureTheory.volume) a α)
          (hcont_K.intervalIntegrable (μ := MeasureTheory.volume) α t)
        have hs2 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_K.intervalIntegrable (μ := MeasureTheory.volume) a t)
          (hcont_K.intervalIntegrable (μ := MeasureTheory.volume) t b)
        have hn1 : 0 ≤ ∫ u in a..α, K u :=
          intervalIntegral.integral_nonneg hαa (fun u _ => hK_nonneg u)
        have hn2 : 0 ≤ ∫ u in t..b, K u :=
          intervalIntegral.integral_nonneg htb (fun u _ => hK_nonneg u)
        linarith
    linarith
  have hint_mono : ∫ _t in a..b, g α ≤ ∫ t in a..b, (g t + ∫ u in a..b, K u) :=
    intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable a b)
      ((hcont_g.add continuous_const).intervalIntegrable a b) hpoint
  have hlen : b - a = δ := by rw [ha_def, hb_def]; ring
  have hLHS : ∫ _t in a..b, g α = δ * g α := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
  have hRHS : ∫ t in a..b, (g t + ∫ u in a..b, K u) =
      (∫ t in a..b, g t) + δ * (∫ u in a..b, K u) := by
    rw [intervalIntegral.integral_add (hcont_g.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul, hlen]
  have hdiv : g α ≤ (1 / δ) * (∫ t in a..b, g t) + ∫ u in a..b, K u := by
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    have hmul : δ * g α ≤ δ * ((1 / δ) * (∫ t in a..b, g t) + ∫ u in a..b, K u) := by
      have heq : δ * ((1 / δ) * (∫ t in a..b, g t) + ∫ u in a..b, K u) =
          (∫ t in a..b, g t) + δ * (∫ u in a..b, K u) := by field_simp [hδ_ne]
      linarith
    exact le_of_mul_le_mul_left hmul hδ
  have h1 : (1 / δ) * (∫ t in a..b, g t) = ∫ t in a..b, (1 / δ) * g t :=
    (intervalIntegral.integral_const_mul (1 / δ) g).symm
  have hcg : IntervalIntegrable (fun t => (1 / δ) * g t) MeasureTheory.volume a b :=
    (Continuous.mul continuous_const hcont_g).intervalIntegrable a b
  have hcomb : (1 / δ) * (∫ t in a..b, g t) + ∫ u in a..b, K u =
      ∫ t in a..b, ((1 / δ + 1 / lam) * g t + lam * h t) := by
    rw [h1, ← intervalIntegral.integral_add hcg (hcont_K.intervalIntegrable a b)]
    congr 1; funext t; simp only [K]; ring
  linarith

private lemma sum_disjoint_interval_integrals {K : ℝ → ℝ}
    (hcont : Continuous K) (hnonneg : ∀ t : ℝ, 0 ≤ K t) {δ : ℝ} :
    ∀ (m : ℕ) (B : ℝ) (α : Fin m → ℝ),
      0 ≤ B →
      (∀ k : Fin m, 0 ≤ α k - δ / 2) →
      (∀ k : Fin m, α k + δ / 2 ≤ B) →
      (∀ (i j : Fin m), i < j → α i + δ ≤ α j) →
      ∑ k : Fin m, ∫ t in (α k - δ / 2)..(α k + δ / 2), K t ≤ ∫ t in (0 : ℝ)..B, K t := by
  intro m
  induction m with
  | zero =>
    intro B _ hB _ _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg hB (fun u _ => hnonneg u)
  | succ m ih =>
    intro B α _ hlo hhi hsep
    let last : Fin (m + 1) := Fin.last m
    let α' : Fin m → ℝ := fun k => α k.castSucc
    have hsplit_sum : ∑ k : Fin (m + 1), ∫ t in (α k - δ / 2)..(α k + δ / 2), K t =
        (∑ k : Fin m, ∫ t in (α' k - δ / 2)..(α' k + δ / 2), K t) +
          ∫ t in (α last - δ / 2)..(α last + δ / 2), K t :=
      Fin.sum_univ_castSucc (fun k : Fin (m + 1) => ∫ t in (α k - δ / 2)..(α k + δ / 2), K t)
    set c : ℝ := α last - δ / 2 with hc_def
    set d : ℝ := α last + δ / 2 with hd_def
    have hc0 : 0 ≤ c := hlo last
    have hdB : d ≤ B := hhi last
    have hprev_hi : ∀ k : Fin m, α' k + δ / 2 ≤ c := by
      intro k
      have hs := hsep k.castSucc last (Fin.castSucc_lt_last k)
      simp only [α', hc_def]
      linarith
    have hih := ih c α' hc0 (fun k => hlo k.castSucc) hprev_hi
      (fun i j hij => hsep i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 c)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) c d)
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 d)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) d B)
    have htail : 0 ≤ ∫ t in d..B, K t :=
      intervalIntegral.integral_nonneg hdB (fun u _ => hnonneg u)
    linarith

private lemma sum_eTerm_zmod_orthog (q : ℕ) (hq : 0 < q) (d : ℤ) :
    ∑ a ∈ Finset.range q, eTerm d ((a : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (((2 * Real.pi * (d : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)
  have hpow : ∀ a : ℕ, eTerm d ((a : ℝ) / (q : ℝ)) = ζ ^ a := by
    intro a; unfold eTerm; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hζ1 : ζ = 1 := by
      have hq_c : (q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
      have harg : (((2 * Real.pi * ((q * k : ℤ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp [hq_c]
      simp only [ζ, harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hIm := congrArg Complex.im hk
      have hL : ((((2 * Real.pi * (d : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)).im =
          2 * Real.pi * (d : ℝ) / (q : ℝ) := by simp [Complex.mul_im]
      have hR : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
        simp [Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
      rw [hL, hR] at hIm
      have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
      have hdiv : (d : ℝ) / (q : ℝ) = (k : ℝ) :=
        mul_left_cancel₀ h2pi_ne (by rw [← mul_div_assoc, hIm]; ring)
      have hdq : (d : ℝ) = ((q * k : ℤ) : ℝ) := by
        push_cast; linarith [(div_eq_iff hq_ne).mp hdiv]
      exact hdvd ⟨k, by exact_mod_cast hdq⟩
    have hζq : ζ ^ q = 1 := by
      rw [← Complex.exp_natCast_mul]
      have hq_c : (q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
      have harg : (q : ℂ) * (((2 * Real.pi * (d : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) =
          (d : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp [hq_c]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hgeom : (∑ a ∈ Finset.range q, ζ ^ a) * (ζ - 1) = ζ ^ q - 1 := geom_sum_mul ζ q
    rw [hζq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma finset_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * f x ^ 2 - 2 * f x * ∑ y ∈ s, f y + ∑ y ∈ s, f y ^ 2 := by
      intro x _
      rw [Finset.sum_congr rfl (fun y _ => show (f x - f y) ^ 2 =
        f x ^ 2 - 2 * f x * f y + f y ^ 2 by ring),
        Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcross : ∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hcross]; ring
  linarith

private lemma zmod_parseval_lower (S : Finset ℕ) (M : ℤ) (q : ℕ) (hq : q.Prime)
    (Aq : Finset (ZMod q)) (hAq : Aq.card = q / 2)
    (hS_avoid : ∀ x ∈ S, (x : ZMod q) ∉ Aq) :
    (1 / 2 : ℝ) * (S.card : ℝ) ^ 2 ≤
      ∑ a ∈ Finset.Ico 1 q,
        ((∑ x ∈ S, eTerm ((x : ℤ) - M) ((a : ℝ) / (q : ℝ))).re ^ 2 +
          (∑ x ∈ S, eTerm ((x : ℤ) - M) ((a : ℝ) / (q : ℝ))).im ^ 2) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let g : ℝ → ℝ := fun t =>
    (∑ x ∈ S, eTerm ((x : ℤ) - M) t).re ^ 2 + (∑ x ∈ S, eTerm ((x : ℤ) - M) t).im ^ 2
  have hparseval : ∑ a ∈ Finset.range q, g ((a : ℝ) / (q : ℝ)) =
      (q : ℝ) * ∑ r : ZMod q, ((S.filter (fun x : ℕ => (x : ZMod q) = r)).card : ℝ) ^ 2 := by
    have hLHS : ∑ a ∈ Finset.range q, g ((a : ℝ) / (q : ℝ)) =
        ∑ x ∈ S, ∑ y ∈ S,
          (∑ a ∈ Finset.range q, eTerm ((x : ℤ) - (y : ℤ)) ((a : ℝ) / (q : ℝ))).re := by
      have hg_expand : ∀ t : ℝ, g t =
          ∑ x ∈ S, ∑ y ∈ S, (eTerm ((x : ℤ) - (y : ℤ)) t).re := by
        intro t
        dsimp only [g]
        rw [normSq_eq_mul_conj_re, map_sum, Finset.sum_mul, Complex.re_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum, Complex.re_sum]
        apply Finset.sum_congr rfl; intro y _
        rw [eTerm_mul_conj, show ((x : ℤ) - M) - ((y : ℤ) - M) = (x : ℤ) - (y : ℤ) by ring]
      simp_rw [hg_expand]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      exact (Complex.re_sum _ _).symm
    rw [hLHS]
    have hterm : ∀ x ∈ S, ∀ y ∈ S,
        (∑ a ∈ Finset.range q, eTerm ((x : ℤ) - (y : ℤ)) ((a : ℝ) / (q : ℝ))).re =
        if (x : ZMod q) = (y : ZMod q) then (q : ℝ) else 0 := by
      intro x _ y _
      rw [sum_eTerm_zmod_orthog q hq.pos ((x : ℤ) - (y : ℤ))]
      have hiff : (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) ↔ (x : ZMod q) = (y : ZMod q) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp [eq_comm]
      by_cases hxy : (x : ZMod q) = (y : ZMod q)
      · have hd : (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := hiff.mpr hxy
        simp [hxy, hd]
      · have hnd : ¬ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := fun h => hxy (hiff.mp h)
        simp [hxy, hnd]
    have hsum1 : ∑ x ∈ S, ∑ y ∈ S,
        (∑ a ∈ Finset.range q, eTerm ((x : ℤ) - (y : ℤ)) ((a : ℝ) / (q : ℝ))).re =
        (q : ℝ) * ∑ x ∈ S, ((S.filter (fun y : ℕ => (x : ZMod q) = (y : ZMod q))).card : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x hx
      rw [Finset.sum_congr rfl (fun y hy => hterm x hx y hy),
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum1]; congr 1
    have hfiber : ∑ x ∈ S, ((S.filter (fun y : ℕ => (x : ZMod q) = (y : ZMod q))).card : ℝ) =
        ∑ r : ZMod q, ∑ x ∈ S.filter (fun x : ℕ => (x : ZMod q) = r),
          ((S.filter (fun y : ℕ => (x : ZMod q) = (y : ZMod q))).card : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hfiber]
    apply Finset.sum_congr rfl; intro r _
    have hconst : ∀ x ∈ S.filter (fun x : ℕ => (x : ZMod q) = r),
        ((S.filter (fun y : ℕ => (x : ZMod q) = (y : ZMod q))).card : ℝ) =
        ((S.filter (fun y : ℕ => (y : ZMod q) = r)).card : ℝ) := by
      intro x hx
      have hxr : (x : ZMod q) = r := (Finset.mem_filter.mp hx).2
      congr 2; ext y; simp only [Finset.mem_filter, hxr, eq_comm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, sq]
  have hsplit_range : ∑ a ∈ Finset.range q, g ((a : ℝ) / (q : ℝ)) =
      g 0 + ∑ a ∈ Finset.Ico 1 q, g ((a : ℝ) / (q : ℝ)) := by
    have hunion : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [hq.pos]
      · exact ⟨fun hlt => Or.inr ⟨ha, hlt⟩, fun h => by rcases h with rfl | ⟨_, hlt⟩; exact hq.pos; exact hlt⟩
    rw [hunion, Finset.sum_insert (by simp)]; simp
  have hg0 : g 0 = (S.card : ℝ) ^ 2 := by simp [g, eTerm_zero_val]
  let B : Finset (ZMod q) := Finset.univ \ Aq
  have hsum_B : ∑ r ∈ B, ((S.filter (fun x : ℕ => (x : ZMod q) = r)).card : ℝ) = (S.card : ℝ) := by
    have hcard_eq : ∑ r ∈ B, (S.filter (fun x : ℕ => (x : ZMod q) = r)).card = S.card := by
      exact (Finset.card_eq_sum_card_fiberwise (fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS_avoid x hx⟩)).symm
    exact_mod_cast hcard_eq
  have hsq_le : ∑ r ∈ B, ((S.filter (fun x : ℕ => (x : ZMod q) = r)).card : ℝ) ^ 2 ≤
      ∑ r : ZMod q, ((S.filter (fun x : ℕ => (x : ZMod q) = r)).card : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ => sq_nonneg _)
  have hcs := finset_sq_sum_le_card_mul_sum_sq B
    (fun r => ((S.filter (fun x : ℕ => (x : ZMod q) = r)).card : ℝ))
  rw [hsum_B] at hcs
  have hBcard : B.card = q - q / 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hAq]
  have h3B_le_2q : 3 * B.card ≤ 2 * q := by
    rw [hBcard]
    have hdiv_ge : 1 ≤ q / 2 := Nat.div_pos hq.two_le (by norm_num)
    have hmod_le : q % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt q (by norm_num))
    have hdm : 2 * (q / 2) + q % 2 = q := Nat.div_add_mod q 2
    have hsub_add : q - q / 2 + q / 2 = q := Nat.sub_add_cancel (Nat.div_le_self q 2)
    linarith
  have h3B_real : 3 * (B.card : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast h3B_le_2q
  have hsum_sq_nonneg : 0 ≤ ∑ r : ZMod q, ((S.filter (fun x : ℕ => (x : ZMod q) = r)).card : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have h1 : (S.card : ℝ) ^ 2 ≤
      (B.card : ℝ) * ∑ r : ZMod q, ((S.filter (fun x : ℕ => (x : ZMod q) = r)).card : ℝ) ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_left hsq_le hB0)
  have hqS : 3 * (S.card : ℝ) ^ 2 ≤
      2 * ((q : ℝ) * ∑ r : ZMod q, ((S.filter (fun x : ℕ => (x : ZMod q) = r)).card : ℝ) ^ 2) := by
    nlinarith
  linarith

private lemma strictMono_prime_ge {m : ℕ} (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime)
    (hmono : StrictMono p) :
    ∀ i : Fin m, i.1 + 2 ≤ p i := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact (hp ⟨0, hk⟩).two_le
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hlt : p ⟨k, hk'⟩ < p ⟨k + 1, hk⟩ :=
      hmono (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
    have hih := ih hk'
    linarith

private lemma farey_points_distinct {m : ℕ} {p : Fin m → ℕ} (hp : ∀ i, (p i).Prime)
    (hmono : StrictMono p) {i j : Fin m} {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a < p i)
    (heq : (a : ℝ) / (p i : ℝ) = (b : ℝ) / (p j : ℝ)) :
    i = j ∧ a = b := by
  have hpi_ne : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp i).ne_zero
  have hpj_ne : (p j : ℝ) ≠ 0 := by exact_mod_cast (hp j).ne_zero
  rw [div_eq_div_iff hpi_ne hpj_ne] at heq
  have hnat : a * p j = b * p i := by exact_mod_cast heq
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (hp i).pos hnat⟩
  · exfalso
    have hp_ne : p i ≠ p j := fun h => hij (hmono.injective h)
    rcases (hp i).dvd_mul.mp ⟨b, by rw [hnat, mul_comm]⟩ with hdvd_a | hdvd_pj
    · have hle : p i ≤ a := Nat.le_of_dvd (by linarith) hdvd_a
      linarith
    · rcases (hp j).eq_one_or_self_of_dvd (p i) hdvd_pj with h1 | heq_p
      · exact (hp i).ne_one h1
      · exact hp_ne heq_p

private lemma large_sieve_upper_bound {m : ℕ} (N Q : ℕ) (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 N)
    (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p)
    (hQ_ge : 1001 ≤ Q) (hpi_le_Q : ∀ i : Fin m, p i ≤ Q) (hQ2 : Q ^ 2 < N) :
    let M : ℤ := ((N / 2 : ℕ) : ℤ)
    ∑ i : Fin m, ∑ a ∈ Finset.Ico 1 (p i),
      ((∑ x ∈ S, eTerm ((x : ℤ) - M) ((a : ℝ) / (p i : ℝ))).re ^ 2 +
        (∑ x ∈ S, eTerm ((x : ℤ) - M) ((a : ℝ) / (p i : ℝ))).im ^ 2) ≤
      8 * (N : ℝ) * (S.card : ℝ) := by
  intro M
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by linarith : 0 < Q)
  have hN_gt : (Q : ℝ) ^ 2 < (N : ℝ) := by exact_mod_cast hQ2
  have hN_ge : (1000000 : ℝ) ≤ (N : ℝ) := by
    have hQ_r : (1001 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge
    nlinarith
  let F : ℝ → ℂ := fun t => ∑ x ∈ S, eTerm ((x : ℤ) - M) t
  let F' : ℝ → ℂ := fun t =>
    ∑ x ∈ S, (((2 * Real.pi * (((x : ℤ) - M : ℤ) : ℝ) : ℝ) * Complex.I) *
      eTerm ((x : ℤ) - M) t)
  let g : ℝ → ℝ := fun t => (F t).re ^ 2 + (F t).im ^ 2
  let h : ℝ → ℝ := fun t => (F' t).re ^ 2 + (F' t).im ^ 2
  have hderivF : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    simpa [F, F'] using HasDerivAt.fun_sum (u := S) (fun x _ => hasDerivAt_eTerm ((x : ℤ) - M) t)
  have hcontF : Continuous F := continuous_sum_fn S _ (fun x _ => continuous_eTerm _)
  have hcontF' : Continuous F' :=
    continuous_sum_fn S _ (fun x _ => continuous_const.mul (continuous_eTerm _))
  have hcont_g : Continuous g :=
    ((Complex.continuous_re.comp hcontF).pow 2).add ((Complex.continuous_im.comp hcontF).pow 2)
  have hcont_h : Continuous h :=
    ((Complex.continuous_re.comp hcontF').pow 2).add ((Complex.continuous_im.comp hcontF').pow 2)
  let pairs : Finset (Fin m × ℕ) :=
    ((Finset.univ : Finset (Fin m)).sigma (fun i => Finset.Ico 1 (p i))).image
      (fun s => (s.1, s.2))
  let pt : (Fin m × ℕ) → ℝ := fun ia => (ia.2 : ℝ) / (p ia.1 : ℝ)
  have hpt_inj : Set.InjOn pt (pairs : Set (Fin m × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, pairs, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ,
      true_and, Finset.mem_Ico] at hx hy
    rcases hx with ⟨⟨i, a⟩, ⟨ha1, ha2⟩, rfl⟩
    rcases hy with ⟨⟨j, b⟩, ⟨_, _⟩, rfl⟩
    obtain ⟨rfl, rfl⟩ := farey_points_distinct hp hmono ha1 ha2 hxy
    rfl
  let pts : Finset ℝ := pairs.image pt
  have hsum_pts : ∑ i : Fin m, ∑ a ∈ Finset.Ico 1 (p i), g ((a : ℝ) / (p i : ℝ)) =
      ∑ α ∈ pts, g α := by
    rw [Finset.sum_image (fun x hx y hy hxy => hpt_inj hx hy hxy)]
    have hsigma_inj : Set.InjOn (fun s : Σ _ : Fin m, ℕ => (s.1, s.2))
        (((Finset.univ : Finset (Fin m)).sigma (fun i => Finset.Ico 1 (p i))) :
          Set (Σ _ : Fin m, ℕ)) := by
      intro ⟨i₁, a₁⟩ _ ⟨i₂, a₂⟩ _ h_eq
      simp only [Prod.mk.injEq] at h_eq
      rcases h_eq with ⟨rfl, rfl⟩; rfl
    rw [Finset.sum_image (fun x hx y hy hxy => hsigma_inj hx hy hxy), Finset.sum_sigma]
  set δ : ℝ := 1 / (Q : ℝ) ^ 2
  set lam : ℝ := 1 / (2 * Real.pi * ((N : ℝ) / 2 + 1))
  have hδ : 0 < δ := by positivity
  have hlam : 0 < lam := by have := Real.pi_pos; positivity
  let K : ℝ → ℝ := fun t => (1 / δ + 1 / lam) * g t + lam * h t
  have hcont_K : Continuous K :=
    (Continuous.mul continuous_const hcont_g).add (Continuous.mul continuous_const hcont_h)
  have hnonneg_K : ∀ t : ℝ, 0 ≤ K t := fun t =>
    add_nonneg (mul_nonneg (by positivity) (by positivity))
      (mul_nonneg (le_of_lt hlam) (by positivity))
  have hsum_le_int : ∑ α ∈ pts, g α ≤ ∫ t in (0 : ℝ)..1, K t := by
    let e : Fin pts.card ≃o pts := pts.orderIsoOfFin rfl
    let α : Fin pts.card → ℝ := fun k => (e k).1
    have hreidx : ∑ x ∈ pts, g x = ∑ k : Fin pts.card, g (α k) := by
      rw [← Finset.sum_attach pts g]
      exact (Equiv.sum_comp e.toEquiv (fun x : pts => g x.1)).symm
    rw [hreidx]
    have hα_mem : ∀ k : Fin pts.card, ∃ i : Fin m, ∃ a : ℕ,
        1 ≤ a ∧ a < p i ∧ α k = (a : ℝ) / (p i : ℝ) := by
      intro k
      have hk : α k ∈ pts := (e k).2
      simp only [pts, pairs, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_Ico] at hk
      rcases hk with ⟨_, ⟨⟨i, a⟩, ⟨ha1, ha2⟩, rfl⟩, hα_eq⟩
      exact ⟨i, a, ha1, ha2, hα_eq.symm⟩
    have hQ2_ge : δ / 2 ≤ 1 / (Q : ℝ) := by
      rw [show δ / 2 = 1 / (2 * (Q : ℝ) ^ 2) by simp only [δ]; ring,
        div_le_div_iff₀ (by positivity) hQ_pos]
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by linarith : 1 ≤ Q)
      nlinarith
    have hlo : ∀ k : Fin pts.card, 0 ≤ α k - δ / 2 := by
      intro k
      obtain ⟨i, a, ha1, _, hα_eq⟩ := hα_mem k
      rw [hα_eq]
      have hpi_pos : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (hp i).pos
      have hpi_le : (p i : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hpi_le_Q i
      have ha1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have h1Q : 1 / (Q : ℝ) ≤ (a : ℝ) / (p i : ℝ) := by
        rw [div_le_div_iff₀ hQ_pos hpi_pos]; nlinarith
      linarith
    have hhi : ∀ k : Fin pts.card, α k + δ / 2 ≤ 1 := by
      intro k
      obtain ⟨i, a, _, ha2, hα_eq⟩ := hα_mem k
      rw [hα_eq]
      have hpi_pos : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (hp i).pos
      have hpi_le : (p i : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hpi_le_Q i
      have ha_le : (a : ℝ) + 1 ≤ (p i : ℝ) := by exact_mod_cast ha2
      have h1 : (a : ℝ) / (p i : ℝ) ≤ 1 - 1 / (p i : ℝ) := by
        rw [show 1 - 1 / (p i : ℝ) = ((p i : ℝ) - 1) / (p i : ℝ) by
          field_simp [ne_of_gt hpi_pos]]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpi_pos)
      have h2 : 1 / (Q : ℝ) ≤ 1 / (p i : ℝ) := one_div_le_one_div_of_le hpi_pos hpi_le
      linarith
    have hsep : ∀ k₁ k₂ : Fin pts.card, k₁ < k₂ → α k₁ + δ ≤ α k₂ := by
      intro k₁ k₂ hk
      have hlt : α k₁ < α k₂ := e.strictMono hk
      obtain ⟨i, a, _, _, h1⟩ := hα_mem k₁
      obtain ⟨j, b, _, _, h2⟩ := hα_mem k₂
      rw [h1, h2] at hlt ⊢
      have hpi_pos : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (hp i).pos
      have hpj_pos : (0 : ℝ) < (p j : ℝ) := by exact_mod_cast (hp j).pos
      have hpi_le : (p i : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hpi_le_Q i
      have hpj_le : (p j : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hpi_le_Q j
      have hnum_nat : a * p j < b * p i := by
        exact_mod_cast (div_lt_div_iff₀ hpi_pos hpj_pos).mp hlt
      have hnum_ge : (a : ℝ) * (p j : ℝ) + 1 ≤ (b : ℝ) * (p i : ℝ) := by exact_mod_cast hnum_nat
      have hsub : (b : ℝ) / (p j : ℝ) - (a : ℝ) / (p i : ℝ) =
          ((b : ℝ) * (p i : ℝ) - (a : ℝ) * (p j : ℝ)) / ((p i : ℝ) * (p j : ℝ)) := by
        field_simp [ne_of_gt hpi_pos, ne_of_gt hpj_pos]
      have hdiff : 1 / ((p i : ℝ) * (p j : ℝ)) ≤ (b : ℝ) / (p j : ℝ) - (a : ℝ) / (p i : ℝ) := by
        rw [hsub]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hδ_le : δ ≤ 1 / ((p i : ℝ) * (p j : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    calc
      ∑ k : Fin pts.card, g (α k)
          ≤ ∑ k : Fin pts.card, ∫ t in (α k - δ / 2)..(α k + δ / 2), K t :=
        Finset.sum_le_sum (fun k _ => sobolev_point_bound hderivF hcontF hcontF' hδ hlam)
      _ ≤ ∫ t in (0 : ℝ)..1, K t :=
        sum_disjoint_interval_integrals hcont_K hnonneg_K pts.card 1 α (by norm_num) hlo hhi hsep
  have hint_g : ∫ t in (0 : ℝ)..1, g t = (S.card : ℝ) := by
    simpa [g, F] using integral_trigPoly_normSq S M (fun _ => (1 : ℂ))
  have hint_h : ∫ t in (0 : ℝ)..1, h t ≤
      (2 * Real.pi * ((N : ℝ) / 2 + 1)) ^ 2 * (S.card : ℝ) := by
    have heq_h : ∫ t in (0 : ℝ)..1, h t =
        ∑ x ∈ S, (2 * Real.pi * (((x : ℤ) - M : ℤ) : ℝ)) ^ 2 := by
      simpa [h, F'] using integral_trigPoly_normSq S M
        (fun x => (((2 * Real.pi * (((x : ℤ) - M : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I))
    rw [heq_h]
    have hM_cast : (M : ℝ) = ((N / 2 : ℕ) : ℝ) := Int.cast_natCast (N / 2)
    have hdm : 2 * (N / 2) + N % 2 = N := Nat.div_add_mod N 2
    have hmod : N % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt N (by norm_num))
    have hM_le : (M : ℝ) ≤ (N : ℝ) / 2 := by
      have hreal : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 2
      rw [hM_cast]; linarith
    have hM_ge : (N : ℝ) / 2 - 1 ≤ (M : ℝ) := by
      have hreal : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by linarith : N ≤ 2 * (N / 2) + 1)
      rw [hM_cast]; linarith
    calc
      ∑ x ∈ S, (2 * Real.pi * (((x : ℤ) - M : ℤ) : ℝ)) ^ 2
          ≤ ∑ _x ∈ S, (2 * Real.pi * ((N : ℝ) / 2 + 1)) ^ 2 := by
        apply Finset.sum_le_sum; intro x hx
        have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hS_sub hx)).1
        have hxN : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hS_sub hx)).2
        have hdiff_r : (((x : ℤ) - M : ℤ) : ℝ) = (x : ℝ) - (M : ℝ) := by push_cast; rfl
        rw [hdiff_r]
        have hsq : ((x : ℝ) - (M : ℝ)) ^ 2 ≤ ((N : ℝ) / 2 + 1) ^ 2 := by nlinarith
        have h4pi2 : 0 ≤ (2 * Real.pi) ^ 2 := by positivity
        nlinarith
      _ = (2 * Real.pi * ((N : ℝ) / 2 + 1)) ^ 2 * (S.card : ℝ) := by simp [mul_comm]
  have hint_K : ∫ t in (0 : ℝ)..1, K t ≤ 8 * (N : ℝ) * (S.card : ℝ) := by
    have hK_split : ∫ t in (0 : ℝ)..1, K t =
        (1 / δ + 1 / lam) * (∫ t in (0 : ℝ)..1, g t) + lam * (∫ t in (0 : ℝ)..1, h t) := by
      have hcg : IntervalIntegrable (fun t => (1 / δ + 1 / lam) * g t) MeasureTheory.volume 0 1 :=
        (Continuous.mul continuous_const hcont_g).intervalIntegrable 0 1
      have hch : IntervalIntegrable (fun t => lam * h t) MeasureTheory.volume 0 1 :=
        (Continuous.mul continuous_const hcont_h).intervalIntegrable 0 1
      simp only [K]
      rw [intervalIntegral.integral_add hcg hch,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hK_split, hint_g]
    have h1_δ : 1 / δ = (Q : ℝ) ^ 2 := by simp [δ]
    have h1_lam : 1 / lam = 2 * Real.pi * ((N : ℝ) / 2 + 1) := by simp [lam]
    have hlam_h : lam * (∫ t in (0 : ℝ)..1, h t) ≤
        (2 * Real.pi * ((N : ℝ) / 2 + 1)) * (S.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hint_h (le_of_lt hlam)
      have hne : 2 * Real.pi * ((N : ℝ) / 2 + 1) ≠ 0 := by have := Real.pi_pos; positivity
      have hsimp : lam * ((2 * Real.pi * ((N : ℝ) / 2 + 1)) ^ 2 * (S.card : ℝ)) =
          (2 * Real.pi * ((N : ℝ) / 2 + 1)) * (S.card : ℝ) := by
        simp only [lam]; field_simp [hne]
      linarith
    have hpi_lt : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
    have hcoeff : (Q : ℝ) ^ 2 + 4 * Real.pi * ((N : ℝ) / 2 + 1) ≤ 8 * (N : ℝ) := by nlinarith
    have hbound := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg S.card)
    rw [h1_δ, h1_lam]
    linarith
  rw [hsum_pts]
  exact le_trans hsum_le_int hint_K

private lemma final_cancel {s N : ℕ} (hs : 0 < s)
    (h : 500 * (s : ℝ) ^ 2 ≤ 8 * (N : ℝ) * (s : ℝ)) : 10 * s ≤ N := by
  have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h10 : 10 * (s : ℝ) ≤ (N : ℝ) := by nlinarith
  exact_mod_cast h10

end Helpers

/-- The answer is affirmative if the primes are all less than $N^{1/2}$, by the large sieve. [Gr24] -/
theorem green_44.variants.less_than_sqrt :
    ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 2 < N →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N := by
  intro N p A remaining hp hmono hQ2 hAcard
  set S : Finset ℕ := remaining
  rcases Nat.eq_zero_or_pos S.card with h0 | hSpos
  · rw [h0, mul_zero]; exact Nat.zero_le N
  · set M : ℤ := ((N / 2 : ℕ) : ℤ)
    have hlower : 500 * (S.card : ℝ) ^ 2 ≤
        ∑ i : Fin 1000, ∑ a ∈ Finset.Ico 1 (p i),
          ((∑ x ∈ S, eTerm ((x : ℤ) - M) ((a : ℝ) / (p i : ℝ))).re ^ 2 +
            (∑ x ∈ S, eTerm ((x : ℤ) - M) ((a : ℝ) / (p i : ℝ))).im ^ 2) := by
      have hconst : ∑ _i : Fin 1000, (1 / 2 : ℝ) * (S.card : ℝ) ^ 2 = 500 * (S.card : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring
      rw [← hconst]
      exact Finset.sum_le_sum (fun i _ => zmod_parseval_lower S M (p i) (hp i) (A i) (hAcard i)
        (fun x hx => (Finset.mem_filter.mp hx).2 i))
    have hQ_ge : 1001 ≤ p 999 := strictMono_prime_ge p hp hmono 999
    have hpi_le_Q : ∀ i : Fin 1000, p i ≤ p 999 := fun i =>
      hmono.monotone (show i ≤ 999 from Nat.le_of_lt_succ i.2)
    have hupper := large_sieve_upper_bound N (p 999) S (Finset.filter_subset _ _) p hp hmono
      hQ_ge hpi_le_Q hQ2
    exact final_cancel hSpos (le_trans hlower hupper)

end Green44
