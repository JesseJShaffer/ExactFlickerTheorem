import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

/-!
# Peg Board Point #86 — Green's Open Problem 85 (Carbery's Rectangle Problem, Loose Bound)

Unconditional Lean 4.36 proof of `Green85.green_85_loose` from
`FormalConjectures/GreensOpenProblems/85.lean`:

  `theorem green_85_loose :`
  `    ∃ c > 0, ∀ᶠ α in 𝓝[>] 0,`
  `    ∀ A : Set (ℝ × ℝ), IsOpen A → A ⊆ Icc 0 1 ×ˢ Icc 0 1 → A.Nonempty →`
  `    α = (volume A).toReal →`
  `    ∃ x₁ x₂ y₁ y₂,`
  `      {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ A ∧`
  `      c * α ^ 2 * (Real.log (1 / α))⁻¹ ≤ |x₁ - x₂| * |y₁ - y₂|`

Proof outline (Ben Green's Cauchy–Schwarz + Tonelli + dyadic band pigeonhole argument, `c = 1/256`):
1. Restrict Lebesgue measure to `[0, 1]` as the probability measure `μ := volume.restrict (Icc 0 1)`.
   For `y ∈ ℝ`, let `f y := ∫⁻ x, A.indicator 1 (x, y) ∂μ`; Tonelli gives `∫⁻ y, f y ∂μ = volume A`.
2. Applying `2 * a * f y ≤ a ^ 2 + (f y) ^ 2` in `ℝ≥0∞` and integrating over `μ` yields
   `(volume A) ^ 2 ≤ ∫⁻ y, (f y) ^ 2 ∂μ` with zero integrability boilerplate.
3. For `(x₁, x₂) ∈ ℝ × ℝ`, let `g (x₁, x₂) := ∫⁻ y, A.indicator 1 (x₁, y) * A.indicator 1 (x₂, y) ∂μ`.
   Tonelli gives `∫⁻ p, g p ∂(μ.prod μ) = ∫⁻ y, (f y) ^ 2 ∂μ ≥ ENNReal.ofReal (α ^ 2)`.
4. For `0 < α < 1 / 4`, choose `J` with `(1/2)^(J+1) ≤ α^2 / 4 < (1/2)^J`, so `J + 1 < 8 * log (1/α)`.
   The diagonal strip `|x₁ - x₂| ≤ α^2 / 4` has `(μ.prod μ)`-measure `≤ α^2 / 2`, leaving at least
   `α^2 / 2` across the `J + 1` dyadic bands `B_j = {(1/2)^(j+1) < |x₁ - x₂| ≤ (1/2)^j}`.
5. Pigeonhole finds `j ≤ J` and `(x₁, x₂) ∈ B_j` with `g (x₁, x₂) > α^2 / (8 * (J + 1) * (1/2)^j)`.
   A 1D `sInf`/`sSup` diameter bound on the slice `{y | (x₁, y) ∈ A ∧ (x₂, y) ∈ A}` extracts
   `y₁, y₂` with `|x₁ - x₂| * |y₁ - y₂| ≥ (1 / 256) * α ^ 2 * (Real.log (1 / α))⁻¹`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Green85

section CarberyLoose

private lemma ennreal_two_mul_le_sq_add_sq (a b : ℝ≥0∞) :
    2 * a * b ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ⊤
  · subst ha; simp [pow_two]
  · by_cases hb : b = ⊤
    · subst hb; simp [pow_two]
    · lift a to NNReal using ha
      lift b to NNReal using hb
      norm_cast
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private lemma lintegral_sq_ge_sq_lintegral {μ : Measure ℝ} (hμ : μ Set.univ = 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ y, f y ∂μ ≠ ⊤) :
    (∫⁻ y, f y ∂μ) ^ 2 ≤ ∫⁻ y, f y ^ 2 ∂μ := by
  set a : ℝ≥0∞ := ∫⁻ y, f y ∂μ
  have hpoint : ∀ y : ℝ, 2 * a * f y ≤ a ^ 2 + f y ^ 2 := fun y =>
    ennreal_two_mul_le_sq_add_sq a (f y)
  have hint : ∫⁻ y, 2 * a * f y ∂μ ≤ ∫⁻ y, (a ^ 2 + f y ^ 2) ∂μ :=
    lintegral_mono hpoint
  rw [lintegral_const_mul _ hf, lintegral_add_left measurable_const,
    lintegral_const, hμ, mul_one] at hint
  have h2a : 2 * a * a = a ^ 2 + a ^ 2 := by
    rw [pow_two, two_mul, add_mul]
  rw [h2a] at hint
  have ha2 : a ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hfin
  exact (ENNReal.add_le_add_iff_left ha2).mp hint

private lemma strip_measure_le (r : ℝ) :
    let μ : Measure ℝ := volume.restrict (Icc 0 1)
    (μ.prod μ) {p : ℝ × ℝ | |p.1 - p.2| ≤ r} ≤ ENNReal.ofReal (2 * r) := by
  intro μ
  have hμ1 : μ Set.univ = 1 := by
    simp [μ, Real.volume_Icc]
  have hmeas : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| ≤ r} :=
    isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const
      |>.measurableSet
  rw [Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ r}) ≤ ENNReal.ofReal (2 * r) := by
    intro x
    have hsub : Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ r} ⊆ Icc (x - r) (x + r) := by
      intro y hy
      change |x - y| ≤ r at hy
      rw [abs_le] at hy
      constructor <;> linarith
    calc μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ r})
        ≤ μ (Icc (x - r) (x + r)) := measure_mono hsub
      _ ≤ volume (Icc (x - r) (x + r)) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (2 * r) := by
          rw [Real.volume_Icc]
          congr 1
          ring
  calc ∫⁻ x, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ r}) ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal (2 * r) ∂μ := lintegral_mono hslice
    _ = ENNReal.ofReal (2 * r) := by rw [lintegral_const, hμ1, mul_one]

private lemma exists_dyadic_band : ∀ (J : ℕ) {t : ℝ},
    (1 / 2 : ℝ) ^ (J + 1) < t → t ≤ 1 →
    ∃ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ (j + 1) < t ∧ t ≤ (1 / 2 : ℝ) ^ j
  | 0, t, hlo, hhi =>
      ⟨0, Finset.mem_range.mpr Nat.zero_lt_one, hlo, by simpa using hhi⟩
  | J + 1, t, hlo, hhi => by
      by_cases hmid : t ≤ (1 / 2 : ℝ) ^ (J + 1)
      · exact ⟨J + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), hlo, hmid⟩
      · obtain ⟨j, hj, h1, h2⟩ := exists_dyadic_band J (lt_of_not_ge hmid) hhi
        exact ⟨j, Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self _)),
          h1, h2⟩

private lemma exists_nat_two_pow_gt (x : ℝ) : ∃ k : ℕ, x < (2 : ℝ) ^ k := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  refine ⟨n, lt_trans hn ?_⟩
  have hnat : ∀ m : ℕ, m < 2 ^ m := fun m => Nat.lt_two_pow_self
  exact_mod_cast hnat n

private lemma exists_dyadic_scale {α : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4) :
    ∃ J : ℕ,
      (1 / 2 : ℝ) ^ (J + 1) ≤ α ^ 2 / 4 ∧
      α ^ 2 / 4 < (1 / 2 : ℝ) ^ J ∧
      ((J + 1 : ℕ) : ℝ) < 8 * Real.log (1 / α) := by
  have hδpos : 0 < α ^ 2 / 4 := by positivity
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ α ^ 2 / 4 := by
    obtain ⟨n, hn⟩ := exists_nat_two_pow_gt (4 / α ^ 2)
    refine ⟨n, ?_⟩
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    have hgt : 4 / α ^ 2 < (2 : ℝ) ^ (n + 1) := lt_of_lt_of_le hn hpow
    have h1 : (1 / 2 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [one_div, inv_pow]
    rw [h1]
    have hinv : ((2 : ℝ) ^ (n + 1))⁻¹ < (4 / α ^ 2)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr hgt
    have heq : (4 / α ^ 2)⁻¹ = α ^ 2 / 4 := by field_simp
    exact le_of_lt (heq ▸ hinv)
  classical
  have hfind_spec : (1 / 2 : ℝ) ^ (Nat.find hex + 1) ≤ α ^ 2 / 4 := Nat.find_spec hex
  have hfind_min : ∀ k < Nat.find hex, ¬ (1 / 2 : ℝ) ^ (k + 1) ≤ α ^ 2 / 4 :=
    fun k hk => Nat.find_min hex hk
  generalize Nat.find hex = J at hfind_spec hfind_min
  have hJ_le : (1 / 2 : ℝ) ^ (J + 1) ≤ α ^ 2 / 4 := hfind_spec
  have hJ_gt : α ^ 2 / 4 < (1 / 2 : ℝ) ^ J := by
    cases J with
    | zero =>
      simp only [pow_zero]
      nlinarith
    | succ k =>
      exact lt_of_not_ge (hfind_min k (Nat.lt_succ_self k))
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
      linarith
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hinv := (inv_lt_inv₀ (inv_pos.mpr (Real.exp_pos _)) (by norm_num : (0 : ℝ) < 1 / 2)).mpr h1
      rw [inv_inv] at hinv
      linarith
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) h2
  have h4lt : (4 : ℝ) < 1 / α := by
    rw [lt_div_iff₀ hα0]
    linarith
  have hlog4_lt : 2 * Real.log 2 < Real.log (1 / α) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [← h4]
    exact Real.log_lt_log (by norm_num) h4lt
  have h2J_lt : (2 : ℝ) ^ J < 4 / α ^ 2 := by
    have h1 : (1 / 2 : ℝ) ^ J = ((2 : ℝ) ^ J)⁻¹ := by rw [one_div, inv_pow]
    rw [h1] at hJ_gt
    have hinv := (inv_lt_inv₀ (by positivity) hδpos).mpr hJ_gt
    rw [inv_inv] at hinv
    have heq : (α ^ 2 / 4)⁻¹ = 4 / α ^ 2 := by field_simp
    exact heq ▸ hinv
  have hJlog : (J : ℝ) * Real.log 2 < 2 * Real.log 2 + 2 * Real.log (1 / α) := by
    have hlt := Real.log_lt_log (by positivity) h2J_lt
    rw [Real.log_pow] at hlt
    have hrhs : Real.log (4 / α ^ 2) = 2 * Real.log 2 + 2 * Real.log (1 / α) := by
      have hprod : (4 : ℝ) / α ^ 2 = (2 : ℝ) ^ (2 : ℕ) * (1 / α) ^ (2 : ℕ) := by field_simp; ring
      rw [hprod, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith
  have hJ_bound : (J : ℝ) < 6 * Real.log (1 / α) := by
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    nlinarith
  have h1_lt : (1 : ℝ) < Real.log (1 / α) := by linarith
  refine ⟨J, hJ_le, hJ_gt, ?_⟩
  push_cast
  linarith

private lemma exists_pair_dist_ge_half_measure {S : Set ℝ} {M : ℝ}
    (hS : S ⊆ Icc (0 : ℝ) 1) (hMpos : 0 < M) (hvol : ENNReal.ofReal M < volume S) :
    ∃ y₁ ∈ S, ∃ y₂ ∈ S, M / 2 ≤ |y₁ - y₂| := by
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty] at hvol
    exact not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal M) hvol
  have hbddB : BddBelow S := ⟨0, fun y hy => (hS hy).1⟩
  have hbddA : BddAbove S := ⟨1, fun y hy => (hS hy).2⟩
  set a : ℝ := sInf S
  set b : ℝ := sSup S
  have hsub : S ⊆ Icc a b := fun y hy => ⟨csInf_le hbddB hy, le_csSup hbddA hy⟩
  have hvol_le : volume S ≤ ENNReal.ofReal (b - a) := by
    calc volume S ≤ volume (Icc a b) := measure_mono hsub
      _ = ENNReal.ofReal (b - a) := Real.volume_Icc
  have hlt_enn : ENNReal.ofReal M < ENNReal.ofReal (b - a) := lt_of_lt_of_le hvol hvol_le
  have hMlt : M < b - a := by
    by_contra hle
    have hle' : b - a ≤ M := le_of_not_gt hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle') hlt_enn
  have hlt1 : a < a + M / 4 := by linarith
  have hlt2 : b - M / 4 < b := by linarith
  obtain ⟨y₁, hy₁S, hy₁lt⟩ := exists_lt_of_csInf_lt hne hlt1
  obtain ⟨y₂, hy₂S, hy₂gt⟩ := exists_lt_of_lt_csSup hne hlt2
  refine ⟨y₁, hy₁S, y₂, hy₂S, ?_⟩
  have hdiff : M / 2 ≤ y₂ - y₁ := by linarith
  rw [abs_sub_comm]
  exact le_trans hdiff (le_abs_self (y₂ - y₁))

private lemma exists_mem_finset_ge_div {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℝ≥0∞} {T : ℝ≥0∞} (hs : s.Nonempty) (hT : T ≠ ⊤) (hsum : T ≤ ∑ i ∈ s, f i) :
    ∃ i ∈ s, T / (s.card : ℝ≥0∞) ≤ f i := by
  by_contra hall
  push Not at hall
  have hcard0 : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hcardTop : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top s.card
  set c : ℝ≥0∞ := T / (s.card : ℝ≥0∞)
  have hsum_lt : ∀ t : Finset ι, t.Nonempty → (∀ i ∈ t, f i < c) →
      ∑ i ∈ t, f i < ∑ _i ∈ t, c := by
    intro t
    refine Finset.induction_on t (fun h => False.elim (Finset.not_nonempty_empty h)) ?_
    intro a t hat ih _ hlt
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    by_cases ht : t.Nonempty
    · exact ENNReal.add_lt_add (hlt a (Finset.mem_insert_self a t))
        (ih ht fun i hi => hlt i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty, Finset.sum_empty,
        add_zero, add_zero]
      exact hlt a (Finset.mem_insert_self a t)
  have hstrict := hsum_lt s hs hall
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_div_cancel hcard0 hcardTop] at hstrict
  have _ := hT
  exact not_lt_of_ge hsum hstrict

private lemma lintegral_biUnion_finset_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (s : Finset ℕ) (B : ℕ → Set α) (g : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ j ∈ s, B j, g x ∂ν ≤ ∑ j ∈ s, ∫⁻ x in B j, g x ∂ν := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s has ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact le_trans (lintegral_union_le _ _ _) (add_le_add le_rfl ih)

end CarberyLoose

/--
From [Gr24] "It is quite easy to show using Cauchy-Schwarz that there must be such a rectangle with
area $\gg \alpha^2 (\log 1/\alpha)^{-1}$."
-/
theorem green_85_loose :
    ∃ c > 0, ∀ᶠ α in 𝓝[>] 0,
    ∀ A : Set (ℝ × ℝ),
    IsOpen A →
    A ⊆ Icc 0 1 ×ˢ Icc 0 1 →
    A.Nonempty →
    α = (volume A).toReal →
    ∃ x₁ x₂ y₁ y₂,
      {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ A ∧
      c * α ^ 2 * (Real.log (1/α))⁻¹ ≤ |x₁ - x₂| * |y₁ - y₂| := by
  refine ⟨1 / 256, by norm_num, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with α ⟨hα0, hα4⟩
  intro A hA_open hA_sub _ hα_eq
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ1 : μ Set.univ = 1 := by simp [μ, Real.volume_Icc]
  have hμprod : μ.prod μ = (volume : Measure (ℝ × ℝ)).restrict (Icc 0 1 ×ˢ Icc 0 1) := by
    rw [Measure.prod_restrict]
    rfl
  have hvolA_ne_top : volume A ≠ ⊤ := by
    have hle : volume A ≤ volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := measure_mono hA_sub
    have h1 : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      simp
    exact ne_top_of_le_ne_top (by rw [h1]; exact ENNReal.one_ne_top) hle
  have hvolA : (μ.prod μ) A = ENNReal.ofReal α := by
    rw [hμprod, Measure.restrict_apply hA_meas, Set.inter_eq_left.mpr hA_sub, hα_eq,
      ENNReal.ofReal_toReal hvolA_ne_top]
  let indA : ℝ × ℝ → ℝ≥0∞ := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hindA_meas : Measurable indA := measurable_const.indicator hA_meas
  let f : ℝ → ℝ≥0∞ := fun y => ∫⁻ x, indA (x, y) ∂μ
  have hf_meas : Measurable f := hindA_meas.lintegral_prod_left'
  have hint_f : ∫⁻ y, f y ∂μ = ENNReal.ofReal α := by
    calc ∫⁻ y, f y ∂μ
        = ∫⁻ p, indA p ∂(μ.prod μ) := (lintegral_prod_symm indA hindA_meas.aemeasurable).symm
      _ = (μ.prod μ) A := by simp [indA, lintegral_indicator hA_meas]
      _ = ENNReal.ofReal α := hvolA
  have hcs : ENNReal.ofReal (α ^ 2) ≤ ∫⁻ y, f y ^ 2 ∂μ := by
    have h1 := lintegral_sq_ge_sq_lintegral hμ1 hf_meas (by rw [hint_f]; exact ENNReal.ofReal_ne_top)
    rw [hint_f, ← ENNReal.ofReal_pow (le_of_lt hα0)] at h1
    exact h1
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ∫⁻ y, indA (p.1, y) * indA (p.2, y) ∂μ
  have hg_meas : Measurable g := by
    have hprod_m : Measurable (fun q : (ℝ × ℝ) × ℝ => indA (q.1.1, q.2) * indA (q.1.2, q.2)) :=
      (hindA_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hindA_meas.comp (measurable_fst.snd.prodMk measurable_snd))
    exact hprod_m.lintegral_prod_right'
  have hg_le_one : ∀ p : ℝ × ℝ, g p ≤ 1 := by
    intro p
    calc g p ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
          refine lintegral_mono fun y => ?_
          have h1 : indA (p.1, y) ≤ 1 := Set.indicator_le_self' (fun _ _ => bot_le) _
          have h2 : indA (p.2, y) ≤ 1 := Set.indicator_le_self' (fun _ _ => bot_le) _
          simpa using mul_le_mul' h1 h2
      _ = 1 := by rw [lintegral_const, hμ1, mul_one]
  have hint_g : ∫⁻ p, g p ∂(μ.prod μ) = ∫⁻ y, f y ^ 2 ∂μ := by
    have hstep1 : ∫⁻ p, g p ∂(μ.prod μ) =
        ∫⁻ y, ∫⁻ p, indA (p.1, y) * indA (p.2, y) ∂(μ.prod μ) ∂μ := by
      have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => indA (q.1.1, q.2) * indA (q.1.2, q.2)) :=
        (hindA_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
          (hindA_meas.comp (measurable_fst.snd.prodMk measurable_snd))
      have hL := lintegral_prod (fun q : (ℝ × ℝ) × ℝ => indA (q.1.1, q.2) * indA (q.1.2, q.2))
        hm.aemeasurable (μ := μ.prod μ) (ν := μ)
      have hR := lintegral_prod_symm (fun q : (ℝ × ℝ) × ℝ => indA (q.1.1, q.2) * indA (q.1.2, q.2))
        hm.aemeasurable (μ := μ.prod μ) (ν := μ)
      exact hL.symm.trans hR
    rw [hstep1]
    refine lintegral_congr fun y => ?_
    have hm1 : Measurable (fun x : ℝ => indA (x, y)) :=
      hindA_meas.comp (measurable_id.prodMk measurable_const)
    have hm2 : Measurable (fun p : ℝ × ℝ => indA (p.1, y) * indA (p.2, y)) :=
      (hm1.comp measurable_fst).mul (hm1.comp measurable_snd)
    rw [lintegral_prod _ hm2.aemeasurable]
    simp_rw [lintegral_const_mul _ hm1]
    rw [lintegral_mul_const _ hm1, pow_two]
  have hint_g_ge : ENNReal.ofReal (α ^ 2) ≤ ∫⁻ p, g p ∂(μ.prod μ) := hint_g ▸ hcs
  obtain ⟨J, hJ_le, _, hJ_log⟩ := exists_dyadic_scale hα0 hα4
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| ≤ α ^ 2 / 4}
  let B : ℕ → Set (ℝ × ℝ) := fun j =>
    {p : ℝ × ℝ | (1 / 2 : ℝ) ^ (j + 1) < |p.1 - p.2| ∧ |p.1 - p.2| ≤ (1 / 2 : ℝ) ^ j}
  have hcover : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ D ∪ ⋃ j ∈ Finset.range (J + 1), B j := by
    intro p ⟨hp1, hp2⟩
    by_cases hD : |p.1 - p.2| ≤ α ^ 2 / 4
    · exact Or.inl hD
    · right
      have hgt : (1 / 2 : ℝ) ^ (J + 1) < |p.1 - p.2| := lt_of_le_of_lt hJ_le (lt_of_not_ge hD)
      have hle1 : |p.1 - p.2| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
      obtain ⟨j, hj, h1, h2⟩ := exists_dyadic_band J hgt hle1
      exact Set.mem_biUnion hj ⟨h1, h2⟩
  have hsum_ge : ENNReal.ofReal (α ^ 2) ≤
      (∫⁻ p in D, g p ∂(μ.prod μ)) + ∑ j ∈ Finset.range (J + 1), ∫⁻ p in B j, g p ∂(μ.prod μ) := by
    have hres : ∫⁻ p, g p ∂(μ.prod μ) = ∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g p ∂(μ.prod μ) := by
      have hm : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet
      rw [hμprod, Measure.restrict_restrict hm, Set.inter_self]
    calc ENNReal.ofReal (α ^ 2)
        ≤ ∫⁻ p, g p ∂(μ.prod μ) := hint_g_ge
      _ = ∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g p ∂(μ.prod μ) := hres
      _ ≤ ∫⁻ p in D ∪ ⋃ j ∈ Finset.range (J + 1), B j, g p ∂(μ.prod μ) := lintegral_mono_set hcover
      _ ≤ (∫⁻ p in D, g p ∂(μ.prod μ)) +
            ∫⁻ p in ⋃ j ∈ Finset.range (J + 1), B j, g p ∂(μ.prod μ) := lintegral_union_le _ _ _
      _ ≤ (∫⁻ p in D, g p ∂(μ.prod μ)) +
            ∑ j ∈ Finset.range (J + 1), ∫⁻ p in B j, g p ∂(μ.prod μ) :=
          add_le_add le_rfl (lintegral_biUnion_finset_le (μ.prod μ) (Finset.range (J + 1)) B g)
  have hD_le : ∫⁻ p in D, g p ∂(μ.prod μ) ≤ ENNReal.ofReal (α ^ 2 / 2) := by
    calc ∫⁻ p in D, g p ∂(μ.prod μ)
        ≤ ∫⁻ _ in D, (1 : ℝ≥0∞) ∂(μ.prod μ) := setLIntegral_mono' (by
          exact (isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd))
            continuous_const).measurableSet) (fun p _ => hg_le_one p)
      _ = (μ.prod μ) D := by rw [setLIntegral_one]
      _ ≤ ENNReal.ofReal (2 * (α ^ 2 / 4)) := strip_measure_le (α ^ 2 / 4)
      _ = ENNReal.ofReal (α ^ 2 / 2) := by congr 1; ring
  have hbands_ge : ENNReal.ofReal (α ^ 2 / 2) ≤
      ∑ j ∈ Finset.range (J + 1), ∫⁻ p in B j, g p ∂(μ.prod μ) := by
    have hsplit : ENNReal.ofReal (α ^ 2) = ENNReal.ofReal (α ^ 2 / 2) + ENNReal.ofReal (α ^ 2 / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have h1 := le_trans hsum_ge (add_le_add hD_le le_rfl)
    rw [hsplit] at h1
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1
  obtain ⟨j, hj, hband_j⟩ := exists_mem_finset_ge_div
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩ ENNReal.ofReal_ne_top hbands_ge
  rw [Finset.card_range] at hband_j
  have hJ1pos : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos J)
  have hpowj_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  let M : ℝ := α ^ 2 / (8 * ((J + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j)
  have hMpos : 0 < M := by positivity
  have hex_pair : ∃ p ∈ B j, ENNReal.ofReal M < g p := by
    by_contra hno
    push Not at hno
    have hBj_meas : MeasurableSet (B j) :=
      (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.sub continuous_snd))).measurableSet.inter
        (isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const).measurableSet
    have hBj_vol : (μ.prod μ) (B j) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j) := by
      refine le_trans (measure_mono (show B j ⊆ {p : ℝ × ℝ | |p.1 - p.2| ≤ (1 / 2 : ℝ) ^ j}
        from fun p hp => hp.2)) ?_
      exact strip_measure_le ((1 / 2 : ℝ) ^ j)
    have hupper : ∫⁻ p in B j, g p ∂(μ.prod μ) ≤ ENNReal.ofReal (α ^ 2 / (4 * ((J + 1 : ℕ) : ℝ))) := by
      calc ∫⁻ p in B j, g p ∂(μ.prod μ)
          ≤ ∫⁻ _ in B j, ENNReal.ofReal M ∂(μ.prod μ) := setLIntegral_mono' hBj_meas hno
        _ = ENNReal.ofReal M * (μ.prod μ) (B j) := by rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j) :=
            mul_le_mul' le_rfl hBj_vol
        _ = ENNReal.ofReal (M * (2 * (1 / 2 : ℝ) ^ j)) :=
            (ENNReal.ofReal_mul (le_of_lt hMpos)).symm
        _ = ENNReal.ofReal (α ^ 2 / (4 * ((J + 1 : ℕ) : ℝ))) := by
            congr 1; dsimp [M]; field_simp; ring
    have hlower : ENNReal.ofReal (α ^ 2 / (2 * ((J + 1 : ℕ) : ℝ))) ≤
        ENNReal.ofReal (α ^ 2 / 2) / ((J + 1 : ℕ) : ℝ≥0∞) := by
      have hcast : ((J + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((J + 1 : ℕ) : ℝ) := by
        rw [ENNReal.ofReal_natCast]
      rw [hcast, ← ENNReal.ofReal_div_of_pos hJ1pos]
      exact le_of_eq (by congr 1; ring)
    have hle_all : ENNReal.ofReal (α ^ 2 / (2 * ((J + 1 : ℕ) : ℝ))) ≤
        ENNReal.ofReal (α ^ 2 / (4 * ((J + 1 : ℕ) : ℝ))) :=
      le_trans (le_trans hlower hband_j) hupper
    have hlt_real : α ^ 2 / (4 * ((J + 1 : ℕ) : ℝ)) < α ^ 2 / (2 * ((J + 1 : ℕ) : ℝ)) := by
      have hnum : 0 < α ^ 2 := by positivity
      have hden : 2 * ((J + 1 : ℕ) : ℝ) < 4 * ((J + 1 : ℕ) : ℝ) := by linarith
      exact div_lt_div_of_pos_left hnum (by positivity) hden
    have hlt_enn : ENNReal.ofReal (α ^ 2 / (4 * ((J + 1 : ℕ) : ℝ))) <
        ENNReal.ofReal (α ^ 2 / (2 * ((J + 1 : ℕ) : ℝ))) :=
      ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hlt_real
    exact not_lt_of_ge hle_all hlt_enn
  obtain ⟨⟨x₁, x₂⟩, ⟨hx_lo, _⟩, hg_gt⟩ := hex_pair
  let S : Set ℝ := {y : ℝ | (x₁, y) ∈ A ∧ (x₂, y) ∈ A}
  have hS_sub : S ⊆ Icc (0 : ℝ) 1 := fun y hy => (hA_sub hy.1).2
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {y : ℝ | (x₁, y) ∈ A} :=
      (hA_open.preimage (continuous_const.prodMk continuous_id)).measurableSet
    have h2 : MeasurableSet {y : ℝ | (x₂, y) ∈ A} :=
      (hA_open.preimage (continuous_const.prodMk continuous_id)).measurableSet
    exact h1.inter h2
  have hg_eq_vol : g (x₁, x₂) = μ S := by
    have hind_eq : (fun y : ℝ => indA (x₁, y) * indA (x₂, y)) = S.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      by_cases h1 : (x₁, y) ∈ A <;> by_cases h2 : (x₂, y) ∈ A <;>
        simp [indA, S, h1, h2]
    change ∫⁻ y, indA (x₁, y) * indA (x₂, y) ∂μ = μ S
    rw [hind_eq, lintegral_indicator hS_meas]
    simp
  have hvolS : ENNReal.ofReal M < volume S := by
    calc ENNReal.ofReal M < g (x₁, x₂) := hg_gt
      _ = μ S := hg_eq_vol
      _ ≤ volume S := Measure.restrict_apply_le _ _
  obtain ⟨y₁, hy₁S, y₂, hy₂S, hy_dist⟩ := exists_pair_dist_ge_half_measure hS_sub hMpos hvolS
  refine ⟨x₁, x₂, y₁, y₂, ?_, ?_⟩
  · intro q hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hy₁S.1
    · exact hy₁S.2
    · exact hy₂S.2
    · exact hy₂S.1
  · have hlog_pos : 0 < Real.log (1 / α) := by
      have h1lt : (1 : ℝ) < 1 / α := by rw [lt_div_iff₀ hα0]; linarith
      exact Real.log_pos h1lt
    have hmul_ge : (1 / 2 : ℝ) ^ (j + 1) * (M / 2) ≤ |x₁ - x₂| * |y₁ - y₂| :=
      mul_le_mul (le_of_lt hx_lo) hy_dist (by positivity) (abs_nonneg _)
    have hsimp : (1 / 2 : ℝ) ^ (j + 1) * (M / 2) = α ^ 2 / (32 * ((J + 1 : ℕ) : ℝ)) := by
      dsimp [M]
      rw [pow_succ]
      field_simp
      ring
    rw [hsimp] at hmul_ge
    have hlog_step : (1 / 256 : ℝ) * α ^ 2 * (Real.log (1 / α))⁻¹ ≤
        α ^ 2 / (32 * ((J + 1 : ℕ) : ℝ)) := by
      have hden_le : 32 * ((J + 1 : ℕ) : ℝ) ≤ 256 * Real.log (1 / α) := by linarith
      have hdiv : α ^ 2 / (256 * Real.log (1 / α)) ≤ α ^ 2 / (32 * ((J + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      have heq : (1 / 256 : ℝ) * α ^ 2 * (Real.log (1 / α))⁻¹ =
          α ^ 2 / (256 * Real.log (1 / α)) := by field_simp
      exact heq.symm ▸ hdiv
    exact le_trans hlog_step hmul_ge

end Green85
