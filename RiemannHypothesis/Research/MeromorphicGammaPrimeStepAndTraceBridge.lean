module

public import RiemannHypothesis.Research.FlattenedDiskAndGaussianComplexGammaAnchorBridge
public import RiemannHypothesis.Research.AbelSummationGrowthEngine
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.MeromorphicGammaPrimeStepAndTraceBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.FlattenedDiskAndGaussianComplexGammaAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine

/-!
# Meromorphic Gamma Prime-Step & Imaginary-Axis Trace Bridge (`SGCounter/complex_gamma_anchor.md`)

1. **Finite Prime-Step Local Order Law (`eq. 1`):** `primeStepWeight v d`, `smoothPart ps n`,
   inductive prime-step update, `primeStep_local_order_eq_parametric`, and `v = -1` ↔ `μ(smoothPart ps n)`.
2. **Imaginary-Axis Reflection Trace & Exact Mellin Identity (`eqs. 2–3`):** `baseTraceS1`,
   reflection derivative, `stageTraceS_mul_prime`, `moebiusRadialTrace`, and `moebiusRadialTrace_mellin_eq`.
3. **Gamma-Ratio Sampling Radii & `O(1/R)` Curvature Bound (`eq. 4`):** `gammaSamplingRadius`,
   log-convexity bounds, adjacent ratio `(1 + 1/(2m))^4`, `|f_n''(R)| ≤ 6/(n^2+R^2)`, `|S(R)| ≤ πR/2`,
   and `|S''(R)| ≤ 3π/R`.
4. **Dual Anchor Comparison & RH-Equivalence Guardrail (`eq. 5`):** pairs Run 1's `∂_A ≡ 0`
   `xiZiComplexAnchor` with `moebiusRadialTrace`, recording that `S(R_m) ≤ C_ε R_m^{1/2+ε}` is
   equivalent to RH and remains open.
-/

-- ============================================================================
-- SECTION 1: FINITE PRIME-STEP LOCAL ORDER LAW
-- ============================================================================

/-- Parametric cube-free prime-step multiplicative weight (`a(p) = v - 1`, `a(p^2) = -v`,
    `0` if `p^3 ∣ d` or `d = 0`). -/
def primeStepWeight (v : ℤ) (d : ℕ) : ℤ :=
  if d = 0 then 0 else
  ∏ p ∈ d.primeFactors,
    if d.factorization p = 1 then v - 1 else if d.factorization p = 2 then -v else 0

@[simp] theorem primeStepWeight_zero (v : ℤ) : primeStepWeight v 0 = 0 := by simp [primeStepWeight]
@[simp] theorem primeStepWeight_one (v : ℤ) : primeStepWeight v 1 = 1 := by simp [primeStepWeight]

theorem primeStepWeight_prime (v : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    primeStepWeight v p = v - 1 := by
  simp [primeStepWeight, hp.ne_zero, hp.primeFactors, hp.factorization_self]

theorem primeStepWeight_prime_sq (v : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    primeStepWeight v (p ^ 2) = -v := by
  have hpf : (p ^ 2).primeFactors = {p} := by rw [Nat.primeFactors_pow p (by norm_num), hp.primeFactors]
  have hfac : (p ^ 2).factorization p = 2 := by rw [hp.factorization_pow, Finsupp.single_eq_same]
  simp only [primeStepWeight, pow_ne_zero 2 hp.ne_zero, ↓reduceIte, hpf, Finset.prod_singleton, hfac]
  norm_num

theorem primeStepWeight_mul_coprime (v : ℤ) {a b : ℕ} (hab : Nat.Coprime a b) :
    primeStepWeight v (a * b) = primeStepWeight v a * primeStepWeight v b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  simp only [primeStepWeight, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnpb : ¬ p ∣ b := fun hpb => (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hab ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpb)
    rw [Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hnpb, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnpa : ¬ p ∣ a := fun hpa => (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hab ▸ Nat.dvd_gcd hpa (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hnpa, zero_add]

/-- Smooth part of `n` over an explicit prime list `ps` (`0` at `n = 0`). -/
def smoothPart (ps : List ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else (ps.map (fun p => p ^ n.factorization p)).prod

private lemma not_dvd_list_prod_primes {p : ℕ} (hp : Nat.Prime p) :
    ∀ {ps : List ℕ}, (∀ q ∈ ps, Nat.Prime q) → p ∉ ps → ¬ p ∣ ps.prod
  | [], _, _ => hp.not_dvd_one
  | q :: qs, hq, hnot => fun hdvd =>
    (hp.dvd_mul.mp hdvd).elim
      (fun h => hnot <| ((Nat.prime_dvd_prime_iff_eq hp (hq q (by simp))).mp h) ▸ by simp)
      (not_dvd_list_prod_primes hp (fun r hr => hq r (by simp [hr])) (fun hm => hnot (by simp [hm])))

private lemma list_prod_primes_pos :
    ∀ {ps : List ℕ}, (∀ q ∈ ps, Nat.Prime q) → 0 < ps.prod
  | [], _ => by simp
  | q :: qs, hq => by
    simpa [List.prod_cons] using Nat.mul_pos (hq q (by simp)).pos
      (list_prod_primes_pos (fun r hr => hq r (by simp [hr])))

private lemma not_dvd_smoothPart {p n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    ∀ {ps : List ℕ}, (∀ q ∈ ps, Nat.Prime q) → p ∉ ps → ¬ p ∣ smoothPart ps n
  | [], _, _ => by simp [smoothPart, hn, hp.not_dvd_one]
  | q :: qs, hq, hnot => by
    have hnq : ¬ p ∣ q ^ n.factorization q := fun hdvd =>
      hnot (((Nat.prime_dvd_prime_iff_eq hp (hq q (by simp))).mp (hp.dvd_of_dvd_pow hdvd)) ▸ by simp)
    have hqs := not_dvd_smoothPart hp hn (ps := qs) (fun r hr => hq r (by simp [hr])) (fun hm => hnot (by simp [hm]))
    simp only [smoothPart, hn, ↓reduceIte, List.map_cons, List.prod_cons] at hqs ⊢
    exact fun hdvd => (hp.dvd_mul.mp hdvd).elim hnq hqs

private lemma sum_divisors_mul_coprime {R : Type*} [AddCommMonoid R]
    {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : Nat.Coprime A B) (g : ℕ → R) :
    ∑ d ∈ (A * B).divisors, g d = ∑ d₁ ∈ A.divisors, ∑ d₂ ∈ B.divisors, g (d₁ * d₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hA hB⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp₁ hp₂
    have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm
      (((hAB.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1).dvd_of_dvd_mul_right
        (heq ▸ dvd_mul_right p₁.1 p₁.2))
      (((hAB.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1).dvd_of_dvd_mul_right
        (heq.symm ▸ dvd_mul_right p₂.1 p₂.2))
    exact Prod.ext hfst (Nat.mul_left_cancel
      (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp₁.1)) (hfst ▸ heq))
  · intro d hd; rw [Nat.mem_divisors] at hd
    refine ⟨(Nat.gcd d A, Nat.gcd d B), ?_, (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hAB).mpr hd.1⟩
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d A, hA⟩, ⟨Nat.gcd_dvd_right d B, hB⟩⟩

private lemma sum_divisors_mul_prime_sq {R : Type*} [AddCommGroup R]
    {A p : ℕ} (hA : A ≠ 0) (hp : Nat.Prime p) (hpA : ¬ p ∣ A) (g : ℕ → R) :
    ∑ d ∈ (A * p ^ 2).divisors, g d =
      ∑ d₁ ∈ A.divisors, (g d₁ + g (d₁ * p) + g (d₁ * p ^ 2)) := by
  rw [sum_divisors_mul_coprime hA (pow_ne_zero 2 hp.ne_zero)
    ((hp.coprime_iff_not_dvd.mpr hpA).symm.pow_right 2)]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one]

/-- Single-prime inductive update of the finite prime-step local order sum. -/
theorem primeStep_local_order_mul_prime (v : ℤ) {W p n : ℕ}
    (hW : 1 ≤ W) (hp : Nat.Prime p) (hpW : ¬ p ∣ W) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors.filter (· ∣ (W * p) ^ 2), primeStepWeight v d =
      if p ^ 2 ∣ n then 0
      else if p ∣ n then v * ∑ d ∈ n.divisors.filter (· ∣ W ^ 2), primeStepWeight v d
      else ∑ d ∈ n.divisors.filter (· ∣ W ^ 2), primeStepWeight v d := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hW2 : W ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt hW)
  have hpW2 : ¬ p ∣ W ^ 2 := fun h => hpW (hp.dvd_of_dvd_pow h)
  have hfilter : ∀ M : ℕ, M ≠ 0 → ∑ d ∈ n.divisors.filter (· ∣ M), primeStepWeight v d =
      ∑ d ∈ M.divisors, if d ∣ n then primeStepWeight v d else 0 := fun M hM => by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hn0, hM, ne_eq, not_false_eq_true, and_true]
    exact and_comm
  rw [hfilter _ (pow_ne_zero 2 (mul_ne_zero (Nat.ne_of_gt hW) hp.ne_zero)),
    hfilter _ hW2, mul_pow, sum_divisors_mul_prime_sq hW2 hp hpW2]
  have hsum_terms : ∀ d₁ ∈ (W ^ 2).divisors,
      ((if d₁ ∣ n then primeStepWeight v d₁ else 0) +
       (if d₁ * p ∣ n then primeStepWeight v (d₁ * p) else 0) +
       (if d₁ * p ^ 2 ∣ n then primeStepWeight v (d₁ * p ^ 2) else 0)) =
      (if p ^ 2 ∣ n then 0 else if p ∣ n then v * (if d₁ ∣ n then primeStepWeight v d₁ else 0)
       else (if d₁ ∣ n then primeStepWeight v d₁ else 0)) := fun d₁ hd₁ => by
    have hcd : Nat.Coprime d₁ p :=
      (hp.coprime_iff_not_dvd.mpr fun h => hpW2 (dvd_trans h (Nat.mem_divisors.mp hd₁).1)).symm
    have hcd2 := hcd.pow_right 2
    have h1 : d₁ * p ∣ n ↔ d₁ ∣ n ∧ p ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right d₁ p) h, dvd_trans (dvd_mul_left p d₁) h⟩,
       fun h => hcd.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    have h2 : d₁ * p ^ 2 ∣ n ↔ d₁ ∣ n ∧ p ^ 2 ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right d₁ (p ^ 2)) h, dvd_trans (dvd_mul_left (p ^ 2) d₁) h⟩,
       fun h => hcd2.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [primeStepWeight_mul_coprime v hcd, primeStepWeight_mul_coprime v hcd2,
      primeStepWeight_prime v hp, primeStepWeight_prime_sq v hp, h1, h2]
    by_cases hp2n : p ^ 2 ∣ n
    · have hpn := dvd_trans (dvd_pow_self p (by norm_num)) hp2n
      by_cases hdn : d₁ ∣ n
      · simp [hp2n, hpn, hdn]; ring
      · simp [hp2n, hpn, hdn]
    · by_cases hpn : p ∣ n
      · by_cases hdn : d₁ ∣ n
        · simp [hp2n, hpn, hdn]; ring
        · simp [hp2n, hpn, hdn]
      · by_cases hdn : d₁ ∣ n <;> simp [hp2n, hpn, hdn]
  rw [Finset.sum_congr rfl hsum_terms]; split_ifs with hp2n hpn <;> [simp; rw [← Finset.mul_sum]; rfl]

/-- **Finite Prime-Step Local Order Law (`SGCounter/complex_gamma_anchor.md` eq. 1).** -/
theorem primeStep_local_order_eq_parametric (v : ℤ) (ps : List ℕ)
    (hnodup : ps.Nodup) (hprimes : ∀ p ∈ ps, Nat.Prime p) (n : ℕ) :
    ∑ d ∈ n.divisors.filter (· ∣ ps.prod ^ 2), primeStepWeight v d =
      if Squarefree (smoothPart ps n) then v ^ (smoothPart ps n).primeFactors.card else 0 := by
  induction ps with
  | nil =>
    rcases eq_or_ne n 0 with rfl | hn0; · simp [smoothPart]
    have hset : n.divisors.filter (· ∣ ([] : List ℕ).prod ^ 2) = {1} := by
      ext d; simp only [List.prod_nil, one_pow, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton, Nat.dvd_one]
      exact ⟨fun h => h.2, fun h => by subst h; exact ⟨⟨one_dvd n, hn0⟩, rfl⟩⟩
    rw [hset]; simp [smoothPart, hn0]
  | cons p qs ih =>
    have hp : Nat.Prime p := hprimes p (by simp)
    have hprimes_qs : ∀ q ∈ qs, Nat.Prime q := fun q hq => hprimes q (by simp [hq])
    rcases eq_or_ne n 0 with rfl | hn0; · simp [smoothPart]
    have hpW := not_dvd_list_prod_primes hp hprimes_qs (List.nodup_cons.mp hnodup).1
    rw [show (p :: qs).prod = qs.prod * p by rw [List.prod_cons, mul_comm],
      primeStep_local_order_mul_prime v (list_prod_primes_pos hprimes_qs) hp hpW (Nat.pos_of_ne_zero hn0),
      ih (List.nodup_cons.mp hnodup).2 hprimes_qs]
    have hsp_eq : smoothPart (p :: qs) n = p ^ n.factorization p * smoothPart qs n := by simp [smoothPart, hn0]
    have hnsp := not_dvd_smoothPart hp hn0 hprimes_qs (List.nodup_cons.mp hnodup).1
    by_cases hp2n : p ^ 2 ∣ n
    · have hp2_dvd : p ^ 2 ∣ smoothPart (p :: qs) n :=
        hsp_eq ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hn0).mp hp2n)) _
      have hnsq : ¬ Squarefree (smoothPart (p :: qs) n) :=
        fun h => hp.ne_one (Nat.isUnit_iff.mp (h p (pow_two p ▸ hp2_dvd)))
      simp only [hp2n, hnsq, ↓reduceIte]
    · by_cases hpn : p ∣ n
      · have h1le : 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp (by simpa using hpn)
        have hlt2 : n.factorization p < 2 := by
          by_contra hge; exact hp2n ((hp.pow_dvd_iff_le_factorization hn0).mpr (not_lt.mp hge))
        have hsp1 : smoothPart (p :: qs) n = p * smoothPart qs n := by
          rw [hsp_eq, le_antisymm (Nat.lt_succ_iff.mp hlt2) h1le, pow_one]
        have hcop1 : Nat.Coprime p (smoothPart qs n) := hp.coprime_iff_not_dvd.mpr hnsp
        have hmem : p ∉ (smoothPart qs n).primeFactors :=
          fun hm => hnsp (Nat.dvd_of_mem_primeFactors hm)
        simp only [hp2n, hpn, ↓reduceIte, hsp1, Nat.squarefree_mul hcop1, hcop1.primeFactors_mul,
          hp.primeFactors, Finset.singleton_union, Finset.card_insert_of_notMem hmem]
        by_cases hsq : Squarefree (smoothPart qs n)
        · simp [hp.squarefree, hsq, pow_succ']
        · simp [hsq]
      · simp only [hp2n, hpn, ↓reduceIte, hsp_eq, Nat.factorization_eq_zero_of_not_dvd hpn, pow_zero, one_mul]

/-- Specialization `v = -1` recovers `ArithmeticFunction.moebius (smoothPart ps n)`. -/
theorem primeStep_local_order_neg_one_eq_moebius (ps : List ℕ)
    (hnodup : ps.Nodup) (hprimes : ∀ p ∈ ps, Nat.Prime p) (n : ℕ) :
    ∑ d ∈ n.divisors.filter (· ∣ ps.prod ^ 2), primeStepWeight (-1) d =
      (ArithmeticFunction.moebius (smoothPart ps n) : ℤ) := by
  rw [primeStep_local_order_eq_parametric (-1) ps hnodup hprimes n]
  by_cases hsq : Squarefree (smoothPart ps n)
  · simp only [hsq, ↓reduceIte]
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq,
      ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hsq.ne_zero).mpr hsq]
  · simp only [hsq, ↓reduceIte, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

-- ============================================================================
-- SECTION 2: IMAGINARY-AXIS REFLECTION TRACE & EXACT MELLIN IDENTITY
-- ============================================================================

/-- Base reflection trace `S_1(R) = (π R coth(π R) - 1) / 2`. -/
noncomputable def baseTraceS1 (R : ℝ) : ℝ :=
  (Real.pi * R * (Real.cosh (Real.pi * R) / Real.sinh (Real.pi * R)) - 1) / 2

private lemma real_sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]

private lemma real_hasDerivAt_sinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have hfun : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
  rw [hfun, Real.cosh_eq]
  exact (((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x
    (hasDerivAt_neg x))).div_const 2).congr_deriv (by ring)

/-- Reflection derivative identity `d/dR log(sinh(π R) / (π R)) = 2 * S_1(R) / R` (`R > 0`). -/
theorem baseTraceS1_hasDeriv_reflection (R : ℝ) (hR : 0 < R) :
    HasDerivAt (fun r => Real.log (Real.sinh (Real.pi * r) / (Real.pi * r)))
      (2 * baseTraceS1 R / R) R := by
  have hpiR : 0 < Real.pi * R := mul_pos Real.pi_pos hR
  have hsinh : 0 < Real.sinh (Real.pi * R) := real_sinh_pos_of_pos hpiR
  have hd_lin : HasDerivAt (fun r => Real.pi * r) Real.pi R := by simpa using (hasDerivAt_id R).const_mul Real.pi
  refine (((((real_hasDerivAt_sinh (Real.pi * R)).comp R hd_lin).div hd_lin hpiR.ne').log
    (div_ne_zero hsinh.ne' hpiR.ne'))).congr_deriv ?_
  dsimp only [Function.comp_def, Pi.div_apply, id_eq]
  unfold baseTraceS1; field_simp [hR.ne', Real.pi_ne_zero, hsinh.ne']

/-- Finite-stage imaginary-axis trace `S_W(R)`. -/
noncomputable def stageTraceS (W : ℕ) (R : ℝ) : ℝ :=
  ∑ d ∈ (W ^ 2).divisors, (primeStepWeight (-1) d : ℝ) * baseTraceS1 (R / (d : ℝ))

/-- Exact single-prime trace update `S_{Wp}(R) = S_W(R) - 2 S_W(R/p) + S_W(R/p^2)`. -/
theorem stageTraceS_mul_prime {W p : ℕ} (hp : Nat.Prime p) (hpW : ¬ p ∣ W) (hW : 1 ≤ W) (R : ℝ) :
    stageTraceS (W * p) R =
      stageTraceS W R - 2 * stageTraceS W (R / (p : ℝ)) + stageTraceS W (R / ((p : ℝ) ^ 2)) := by
  have hW2 : W ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt hW)
  have hpW2 : ¬ p ∣ W ^ 2 := fun h => hpW (hp.dvd_of_dvd_pow h)
  unfold stageTraceS
  rw [mul_pow, sum_divisors_mul_prime_sq hW2 hp hpW2]
  have hsplit : ∀ d₁ ∈ (W ^ 2).divisors,
      (primeStepWeight (-1) d₁ : ℝ) * baseTraceS1 (R / (d₁ : ℝ)) +
      (primeStepWeight (-1) (d₁ * p) : ℝ) * baseTraceS1 (R / ((d₁ * p : ℕ) : ℝ)) +
      (primeStepWeight (-1) (d₁ * p ^ 2) : ℝ) * baseTraceS1 (R / ((d₁ * p ^ 2 : ℕ) : ℝ)) =
      (primeStepWeight (-1) d₁ : ℝ) * baseTraceS1 (R / (d₁ : ℝ)) -
      2 * ((primeStepWeight (-1) d₁ : ℝ) * baseTraceS1 ((R / (p : ℝ)) / (d₁ : ℝ))) +
      (primeStepWeight (-1) d₁ : ℝ) * baseTraceS1 ((R / ((p : ℝ) ^ 2)) / (d₁ : ℝ)) := fun d₁ hd₁ => by
    have hcd : Nat.Coprime d₁ p :=
      (hp.coprime_iff_not_dvd.mpr fun h => hpW2 (dvd_trans h (Nat.mem_divisors.mp hd₁).1)).symm
    rw [primeStepWeight_mul_coprime (-1) hcd, primeStepWeight_mul_coprime (-1) (hcd.pow_right 2),
      primeStepWeight_prime (-1) hp, primeStepWeight_prime_sq (-1) hp]
    push_cast; rw [div_div, div_div, mul_comm (p : ℝ) (d₁ : ℝ), mul_comm ((p : ℝ) ^ 2) (d₁ : ℝ)]; ring
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Infinite imaginary-axis Möbius radial trace `S(R) = ∑_{n ≥ 1} μ(n) R^2 / (n^2 + R^2)`. -/
noncomputable def moebiusRadialTrace (R : ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * (R ^ 2 / ((n : ℝ) ^ 2 + R ^ 2)) else 0

private lemma summable_inv_nat_sq : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
  simp only [← Real.rpow_two]
  exact Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)

private lemma summable_moebiusRadialTrace (R : ℝ) :
    Summable (fun n : ℕ =>
      if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * (R ^ 2 / ((n : ℝ) ^ 2 + R ^ 2)) else 0) := by
  refine Summable.of_norm_bounded (summable_inv_nat_sq.mul_left (R ^ 2)) fun n => ?_
  split_ifs with hn
  · have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg R) (by positivity))]
    calc |(ArithmeticFunction.moebius n : ℝ)| * (R ^ 2 / ((n : ℝ) ^ 2 + R ^ 2))
        ≤ 1 * (R ^ 2 / ((n : ℝ) ^ 2 + R ^ 2)) := mul_le_mul_of_nonneg_right hmu (div_nonneg (sq_nonneg R) (by positivity))
      _ ≤ R ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
          rw [one_mul, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (sq_nonneg R)
            (pow_pos (Nat.cast_pos.mpr hn) 2) (le_add_of_nonneg_right (sq_nonneg R))
  · simp only [norm_zero]; positivity

private lemma inv_sub_homeo_image :
    (fun x : ℝ => x / (1 - x)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
  ext y; rw [Set.mem_image]; constructor
  · rintro ⟨x, hx, rfl⟩; exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro hy; have hy0 : 0 < y := hy
    refine ⟨y / (1 + y), ⟨div_pos hy0 (by linarith [hy0]), (div_lt_one (by linarith [hy0])).mpr (by linarith [hy0])⟩, ?_⟩
    field_simp [show 1 + y ≠ 0 by linarith [hy0]]; ring

private lemma inv_sub_injOn : Set.InjOn (fun x : ℝ => x / (1 - x)) (Set.Ioo (0 : ℝ) 1) := fun _ h₁ _ h₂ heq => by
  have := (div_eq_div_iff (sub_ne_zero.mpr h₁.2.ne') (sub_ne_zero.mpr h₂.2.ne')).mp heq; linarith

private lemma sq_homeo_image : (fun r : ℝ => r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext y; rw [Set.mem_image]; constructor
  · rintro ⟨r, hr, rfl⟩; exact sq_pos_of_pos hr
  · intro hy; exact ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩

private lemma sq_injOn_Ioi : Set.InjOn (fun r : ℝ => r ^ 2) (Set.Ioi (0 : ℝ)) := fun r₁ h₁ r₂ h₂ heq => by
  have ha : 0 < r₁ := h₁; have hb : 0 < r₂ := h₂; nlinarith

private lemma universal_radial_integrand_beta {w : ℂ} (hw1 : 0 < w.re) (hw2 : w.re < 2) :
    IntegrableOn (fun r : ℝ => ((r ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * (r : ℂ) ^ (-w - 1)) (Set.Ioi 0) ∧
    ∫ r : ℝ in Set.Ioi (0 : ℝ), ((r ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * (r : ℂ) ^ (-w - 1) =
      (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * w / 2)) := by
  have hw_div_re : (w / 2).re = w.re / 2 := by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hu : 0 < (1 - w / 2).re := by rw [Complex.sub_re, Complex.one_re, hw_div_re]; linarith
  have hv : 0 < (w / 2).re := by rw [hw_div_re]; linarith
  let βf : ℝ → ℂ := fun x => (x : ℂ) ^ ((1 - w / 2) - 1) * (1 - (x : ℂ)) ^ (w / 2 - 1)
  have hβ_int : IntegrableOn βf (Set.Ioo 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (Complex.betaIntegral_convergent hu hv))
  let g₁ : ℝ → ℂ := fun y => ((1 + y : ℝ) : ℂ)⁻¹ * (y : ℂ) ^ (-w / 2)
  let φ : ℝ → ℝ := fun x => x / (1 - x)
  have hφ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (1 / (1 - x) ^ 2) (Set.Ioo 0 1) x := fun x hx => by
    have h1x_ne : (1 : ℝ) - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    refine ((hasDerivAt_id x).div ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) h1x_ne).hasDerivWithinAt.congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]; field_simp [h1x_ne]; ring
  have hβ_pull : EqOn (fun x => |1 / (1 - x) ^ 2| • g₁ (φ x)) βf (Set.Ioo 0 1) := fun x hx => by
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have h1xC : (1 - (x : ℂ)) ≠ 0 := by exact_mod_cast h1x.ne'
    have h1y : 1 + φ x = (1 - x)⁻¹ := by dsimp only [φ]; field_simp [h1x.ne']; ring
    dsimp only [g₁, βf]
    rw [abs_of_pos (by positivity), one_div, Complex.real_smul, h1y, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, inv_inv]
    have hcp : ((φ x : ℝ) : ℂ) ^ (-w / 2) = (x : ℂ) ^ (-w / 2) * (1 - (x : ℂ)) ^ (w / 2) := by
      dsimp only [φ]
      rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.1.le h1x.le, div_eq_mul_inv,
        ← Complex.cpow_neg, Complex.ofReal_sub, Complex.ofReal_one, show -(-w / 2) = w / 2 by ring]
    rw [hcp]
    calc ((1 - (x : ℂ)) ^ 2)⁻¹ * ((1 - (x : ℂ)) * ((x : ℂ) ^ (-w / 2) * (1 - (x : ℂ)) ^ (w / 2)))
        = (x : ℂ) ^ (-w / 2) * ((1 - (x : ℂ))⁻¹ * (1 - (x : ℂ)) ^ (w / 2)) := by field_simp [h1xC]
      _ = (x : ℂ) ^ ((1 - w / 2) - 1) * (1 - (x : ℂ)) ^ (w / 2 - 1) := by
          rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ h1xC]; congr 2 <;> ring
  have hg₁_int : IntegrableOn g₁ (Set.Ioi 0) := by
    rw [← inv_sub_homeo_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hφ_deriv inv_sub_injOn g₁]
    exact hβ_int.congr_fun hβ_pull.symm measurableSet_Ioo
  have hg₁_eval : ∫ y : ℝ in Set.Ioi (0 : ℝ), g₁ y = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w / 2) := by
    calc ∫ y : ℝ in Set.Ioi (0 : ℝ), g₁ y
        = ∫ x : ℝ in Set.Ioo 0 1, |1 / (1 - x) ^ 2| • g₁ (φ x) := by
            rw [← inv_sub_homeo_image]; exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv inv_sub_injOn g₁
      _ = Complex.betaIntegral (1 - w / 2) (w / 2) := by
            rw [setIntegral_congr_fun measurableSet_Ioo hβ_pull, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]; rfl
      _ = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w / 2) := by
            rw [Complex.betaIntegral_eq_Gamma_mul_div (1 - w / 2) (w / 2) hu hv, sub_add_cancel, Complex.Gamma_one, div_one, mul_comm, Complex.Gamma_mul_Gamma_one_sub]; ring_nf
  let ψ : ℝ → ℝ := fun r => r ^ 2
  have hψ_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (2 * r) (Set.Ioi 0) r := fun r _ =>
    ((hasDerivAt_pow 2 r).congr_deriv (by ring)).hasDerivWithinAt
  let f_rad : ℝ → ℂ := fun r => ((r ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * (r : ℂ) ^ (-w - 1)
  have hf_pull : EqOn (fun r => |2 * r| • ((1 / 2 : ℂ) * g₁ (ψ r))) f_rad (Set.Ioi 0) := fun r hr => by
    have hr0 : 0 < r := hr; have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    dsimp only [g₁, ψ, f_rad]
    rw [abs_of_pos (by linarith), Complex.real_smul,
      show ((r ^ 2 : ℝ) : ℂ) ^ (-w / 2) = (r : ℂ) ^ (-w) by
        rw [← Real.rpow_two, ← Complex.cpow_mul_ofReal_nonneg hr0.le]; congr 1; push_cast; ring,
      show ((2 * r : ℝ) : ℂ) = 2 * (r : ℂ) by push_cast; ring,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, div_eq_mul_inv]
    have hmul_cpow : (r : ℂ) * (r : ℂ) ^ (-w) = ((r ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ (-w - 1) := by
      calc (r : ℂ) * (r : ℂ) ^ (-w) = (r : ℂ) ^ (1 : ℂ) * (r : ℂ) ^ (-w) := by rw [Complex.cpow_one]
        _ = (r : ℂ) ^ (1 + (-w)) := (Complex.cpow_add _ _ hrC).symm
        _ = (r : ℂ) ^ ((2 : ℂ) + (-w - 1)) := by congr 1; ring
        _ = (r : ℂ) ^ (2 : ℂ) * (r : ℂ) ^ (-w - 1) := Complex.cpow_add _ _ hrC
        _ = ((r ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ (-w - 1) := by rw [Complex.cpow_two, Complex.ofReal_pow]
    calc (2 * (r : ℂ)) * ((1 / 2 : ℂ) * (((1 : ℂ) + ↑(r ^ 2))⁻¹ * (r : ℂ) ^ (-w)))
        = (1 + ↑(r ^ 2))⁻¹ * ((r : ℂ) * (r : ℂ) ^ (-w)) := by ring
      _ = ↑(r ^ 2) * (1 + ↑(r ^ 2))⁻¹ * (r : ℂ) ^ (-w - 1) := by rw [hmul_cpow]; ring
  refine ⟨?_, ?_⟩
  · have hsm : IntegrableOn (fun x => (1 / 2 : ℂ) * g₁ x) (ψ '' Set.Ioi 0) volume := by
      rw [sq_homeo_image]; exact hg₁_int.const_mul (1 / 2 : ℂ)
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hψ_deriv sq_injOn_Ioi _] at hsm
    exact MeasureTheory.IntegrableOn.congr_fun hsm hf_pull measurableSet_Ioi
  · have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv sq_injOn_Ioi
      (fun x => (1 / 2 : ℂ) * g₁ x)
    rw [sq_homeo_image] at himg
    rw [setIntegral_congr_fun measurableSet_Ioi hf_pull.symm, ← himg, integral_const_mul, hg₁_eval]; ring

/-- **Exact Mellin Transform of `moebiusRadialTrace` (`SGCounter/complex_gamma_anchor.md` eq. 3):**
    For `1 < Re(s) < 2`, `∫_0^∞ S(R) R^{-s-1} dR = π / (2 sin(π s / 2) ζ(s))`. -/
theorem moebiusRadialTrace_mellin_eq {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 2) :
    ∫ R : ℝ in Set.Ioi (0 : ℝ), (moebiusRadialTrace R : ℂ) * (R : ℂ) ^ (-s - 1) =
      (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2) * riemannZeta s) := by
  have hbase_s := universal_radial_integrand_beta (lt_trans zero_lt_one hs1) hs2
  let F : ℕ → ℝ → ℂ := fun n R => if 1 ≤ n then ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
    ((R ^ 2 / ((n : ℝ) ^ 2 + R ^ 2) : ℝ) : ℂ) * (R : ℂ) ^ (-s - 1) else 0
  have hF_scale : ∀ (n : ℕ) (hn : 1 ≤ n) (r : ℝ), 0 < r →
      F n ((n : ℝ) * r) = ((ArithmeticFunction.moebius n : ℝ) : ℂ) * (n : ℂ) ^ (-s - 1) *
        (((r ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * (r : ℂ) ^ (-s - 1)) := fun n hn r hr => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [F]; simp only [hn, ↓reduceIte]
    rw [show ((n : ℝ) * r) ^ 2 / ((n : ℝ) ^ 2 + ((n : ℝ) * r) ^ 2) = r ^ 2 / (1 + r ^ 2) by
        field_simp [hn_pos.ne'],
      show (((n : ℝ) * r : ℝ) : ℂ) ^ (-s - 1) = (n : ℂ) ^ (-s - 1) * (r : ℂ) ^ (-s - 1) by
        rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hn_pos.le, Complex.ofReal_natCast]]
    ring
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi 0) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hz0 : EqOn (F 0) 0 (Set.Ioi 0) := fun _ _ => by simp [F]
      exact MeasureTheory.IntegrableOn.congr_fun integrableOn_zero hz0 measurableSet_Ioi
    · rw [← mul_zero (n : ℝ), ← integrableOn_Ioi_comp_mul_left_iff (F n) 0 (Nat.cast_pos.mpr hn)]
      exact MeasureTheory.IntegrableOn.congr_fun (hbase_s.1.const_mul _) (fun r hr => (hF_scale n hn r hr).symm) measurableSet_Ioi
  have hF_norm_sum : Summable (fun n : ℕ => ∫ R : ℝ in Set.Ioi (0 : ℝ), ‖F n R‖) := by
    have hC_nn : 0 ≤ ∫ r : ℝ in Set.Ioi (0 : ℝ), ((r ^ 2 / (1 + r ^ 2) : ℝ) * r ^ (-s.re - 1)) :=
      setIntegral_nonneg measurableSet_Ioi fun r hr => mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _)
    refine ((Real.summable_nat_rpow_inv.mpr hs1).mul_right
      (∫ r : ℝ in Set.Ioi (0 : ℝ), ((r ^ 2 / (1 + r ^ 2) : ℝ) * r ^ (-s.re - 1)))).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [F] using mul_nonneg (by positivity) hC_nn
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsc := integral_comp_mul_left_Ioi' (fun R => ‖F n R‖) 0 hn_pos; rw [mul_zero] at hsc
      have hnorm_eq : EqOn (fun r => ‖F n ((n : ℝ) * r)‖) (fun r =>
          (|(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) ^ (-s.re - 1)) *
            ((r ^ 2 / (1 + r ^ 2) : ℝ) * r ^ (-s.re - 1))) (Set.Ioi 0) := fun r hr => by
        dsimp only
        rw [hF_scale n hn r hr, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos hn, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (sq_nonneg r) (by positivity)), Complex.norm_cpow_eq_rpow_re_of_pos hr]
        simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      have hn_rpow : (n : ℝ) ^ (-s.re - 1) * (n : ℝ) = (n : ℝ) ^ (-s.re) := by
        rw [← Real.rpow_add_one hn_pos.ne']; congr 1; ring
      have hlhs : (n : ℝ) * (|(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) ^ (-s.re - 1)) =
          |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) ^ (-s.re) := by
        rw [← hn_rpow]; ring
      rw [← hsc, smul_eq_mul, setIntegral_congr_fun measurableSet_Ioi hnorm_eq, integral_const_mul,
        ← mul_assoc, hlhs, ← Real.rpow_neg hn_pos.le]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
        (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n)))) hC_nn
  have hpt : ∀ R : ℝ, (moebiusRadialTrace R : ℂ) * (R : ℂ) ^ (-s - 1) = ∑' n : ℕ, F n R := fun R => by
    unfold moebiusRadialTrace; rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    dsimp only [F]
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte]; push_cast; ring
    · simp only [hn, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  simp_rw [hpt]; rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have hterm_eq : ∀ n : ℕ, ∫ R : ℝ in Set.Ioi (0 : ℝ), F n R =
      LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) s n *
        ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2))) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, LSeries.term_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      have hsc := integral_comp_mul_left_Ioi' (F n) 0 hn_pos; rw [mul_zero] at hsc
      have hn_pow : (n : ℂ) * (n : ℂ) ^ (-s - 1) = (n : ℂ) ^ (-s) := by
        calc (n : ℂ) * (n : ℂ) ^ (-s - 1) = (n : ℂ) ^ (1 : ℂ) * (n : ℂ) ^ (-s - 1) := by rw [Complex.cpow_one]
          _ = (n : ℂ) ^ (1 + (-s - 1)) := (Complex.cpow_add _ _ hnC).symm
          _ = (n : ℂ) ^ (-s) := by congr 1; ring
      rw [LSeries.term_of_ne_zero (Nat.ne_of_gt hn), div_eq_mul_inv, ← Complex.cpow_neg]
      rw [← hsc, Complex.real_smul, setIntegral_congr_fun measurableSet_Ioi (fun r hr => hF_scale n hn r hr),
        integral_const_mul, hbase_s.2, Complex.ofReal_natCast]
      calc (n : ℂ) * (((ArithmeticFunction.moebius n : ℝ) : ℂ) * (n : ℂ) ^ (-s - 1) *
            ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2))))
          = ((ArithmeticFunction.moebius n : ℝ) : ℂ) * ((n : ℂ) * (n : ℂ) ^ (-s - 1)) *
            ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2))) := by ring
        _ = (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s) *
            ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2))) := by rw [hn_pow]; simp [mul_assoc]
  simp_rw [hterm_eq, tsum_mul_right]
  have hmul_zeta := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs1
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1] at hmul_zeta
  have hL_mu : LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) s = (riemannZeta s)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul_zeta
  change LSeries (fun k => (ArithmeticFunction.moebius k : ℂ)) s * _ = _
  rw [hL_mu, inv_mul_eq_div, div_div]

-- ============================================================================
-- SECTION 3: GAMMA-RATIO SAMPLING RADII & O(1/R) SECOND-DERIVATIVE BOUND
-- ============================================================================

/-- Meromorphic Gamma-ratio sampling radius `R_m = (Γ(m + 1/2) / Γ(m))^4`. -/
noncomputable def gammaSamplingRadius (m : ℕ) : ℝ :=
  (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma (m : ℝ)) ^ 4

/-- **Sampling Radii Envelope (`SGCounter/complex_gamma_anchor.md` eq. 4):**
    `m^4 / (m + 1/2)^2 ≤ R_m ≤ m^2` for all `m ≥ 1`. -/
theorem gammaSamplingRadius_bounds {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ 4 / ((m : ℝ) + 1 / 2) ^ 2 ≤ gammaSamplingRadius m ∧
    gammaSamplingRadius m ≤ (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_half_pos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
  have hGm := Real.Gamma_pos_of_pos hm_pos
  have hGm_half := Real.Gamma_pos_of_pos hm_half_pos
  have hGm1 : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma (m : ℝ) := Real.Gamma_add_one hm_pos.ne'
  have hGm3 : Real.Gamma ((m : ℝ) + 3 / 2) = ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
    rw [show (m : ℝ) + 3 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring]; exact Real.Gamma_add_one hm_half_pos.ne'
  have hconv := Real.convexOn_log_Gamma
  have hu := hconv.2 hm_pos (by linarith : (0 : ℝ) < (m : ℝ) + 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hl := hconv.2 hm_half_pos (by linarith : (0 : ℝ) < (m : ℝ) + 3 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Function.comp_apply, smul_eq_mul] at hu hl
  rw [show (1 / 2 : ℝ) * (m : ℝ) + 1 / 2 * ((m : ℝ) + 1) = (m : ℝ) + 1 / 2 by ring,
    hGm1, Real.log_mul hm_pos.ne' hGm.ne'] at hu
  rw [show (1 / 2 : ℝ) * ((m : ℝ) + 1 / 2) + 1 / 2 * ((m : ℝ) + 3 / 2) = (m : ℝ) + 1 by ring,
    hGm1, hGm3, Real.log_mul hm_pos.ne' hGm.ne', Real.log_mul hm_half_pos.ne' hGm_half.ne'] at hl
  have hlog_div := Real.log_div hGm_half.ne' hGm.ne'
  have hR_pos : 0 < gammaSamplingRadius m := pow_pos (div_pos hGm_half hGm) 4
  refine ⟨?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) hR_pos,
      Real.log_div (pow_ne_zero 4 hm_pos.ne') (pow_ne_zero 2 hm_half_pos.ne'), Real.log_pow, Real.log_pow]
    unfold gammaSamplingRadius; rw [Real.log_pow]; push_cast; linarith [hlog_div]
  · rw [← Real.log_le_log_iff hR_pos (pow_pos hm_pos 2), Real.log_pow]
    unfold gammaSamplingRadius; rw [Real.log_pow]; push_cast; linarith [hlog_div]

/-- Exact adjacent sampling-radius ratio `R_{m+1} / R_m = (1 + 1 / (2m))^4`. -/
theorem gammaSamplingRadius_ratio {m : ℕ} (hm : 1 ≤ m) :
    gammaSamplingRadius (m + 1) / gammaSamplingRadius m = (1 + 1 / (2 * (m : ℝ))) ^ 4 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_half_pos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
  unfold gammaSamplingRadius; push_cast
  rw [show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
    Real.Gamma_add_one hm_half_pos.ne', Real.Gamma_add_one hm_pos.ne', ← div_pow]
  congr 1; field_simp [hm_pos.ne', (Real.Gamma_pos_of_pos hm_pos).ne', (Real.Gamma_pos_of_pos hm_half_pos).ne']

noncomputable def radialKernel (n : ℕ) (R : ℝ) : ℝ := R ^ 2 / ((n : ℝ) ^ 2 + R ^ 2)
noncomputable def radialKernelDeriv (n : ℕ) (R : ℝ) : ℝ := 2 * (n : ℝ) ^ 2 * R / ((n : ℝ) ^ 2 + R ^ 2) ^ 2
noncomputable def radialKernelSecondDeriv (n : ℕ) (R : ℝ) : ℝ :=
  2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 3 * R ^ 2) / ((n : ℝ) ^ 2 + R ^ 2) ^ 3

private lemma radialKernel_hasDerivAt {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    HasDerivAt (radialKernel n) (radialKernelDeriv n R) R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : (n : ℝ) ^ 2 + R ^ 2 ≠ 0 := by positivity
  refine ((hasDerivAt_pow 2 R).div ((hasDerivAt_const R ((n : ℝ) ^ 2)).add (hasDerivAt_pow 2 R)) hden).congr_deriv ?_
  dsimp only [Pi.add_apply, id_eq]
  unfold radialKernelDeriv; field_simp [hden]; ring

private lemma radialKernelDeriv_hasDerivAt {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    HasDerivAt (radialKernelDeriv n) (radialKernelSecondDeriv n R) R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : (n : ℝ) ^ 2 + R ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ => 2 * (n : ℝ) ^ 2 * x) (2 * (n : ℝ) ^ 2) R := by
    simpa using (hasDerivAt_id R).const_mul (2 * (n : ℝ) ^ 2)
  refine (hnum.div (((hasDerivAt_const R ((n : ℝ) ^ 2)).add (hasDerivAt_pow 2 R)).pow 2) (pow_ne_zero 2 hden)).congr_deriv ?_
  dsimp only [Pi.pow_apply, Pi.add_apply, id_eq]
  unfold radialKernelSecondDeriv; field_simp [hden]; ring

/-- Kernel second-derivative bound `|f_n''(R)| ≤ 6 / (n^2 + R^2)`. -/
theorem radialKernel_second_deriv_bound {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    HasDerivAt (radialKernel n) (radialKernelDeriv n R) R ∧
    HasDerivAt (radialKernelDeriv n) (radialKernelSecondDeriv n R) R ∧
    |radialKernelSecondDeriv n R| ≤ 6 / ((n : ℝ) ^ 2 + R ^ 2) := by
  refine ⟨radialKernel_hasDerivAt hn R, radialKernelDeriv_hasDerivAt hn R, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < (n : ℝ) ^ 2 + R ^ 2 := by positivity
  have habs : |(n : ℝ) ^ 2 - 3 * R ^ 2| ≤ (n : ℝ) ^ 2 + 3 * R ^ 2 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)])
  have hnum_le : 2 * (n : ℝ) ^ 2 * |(n : ℝ) ^ 2 - 3 * R ^ 2| ≤ 6 * ((n : ℝ) ^ 2 + R ^ 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)
    nlinarith [sq_nonneg ((n : ℝ) ^ 2), sq_nonneg R]
  unfold radialKernelSecondDeriv; rw [abs_div, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (pow_pos hden_pos 3)]
  exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq (by field_simp [hden_pos.ne'])

private lemma tsum_inv_nat_sq_add_sq_le {R : ℝ} (hR : 0 < R) :
    ∑' n : ℕ, (if 1 ≤ n then ((n : ℝ) ^ 2 + R ^ 2)⁻¹ else 0) ≤ Real.pi / (2 * R) := by
  have heq : (fun u : ℝ => ((R * u) ^ 2 + R ^ 2)⁻¹) = fun u : ℝ => (R ^ 2)⁻¹ * (1 + u ^ 2)⁻¹ := by
    ext u; field_simp [hR.ne']; ring
  have hscale_int : IntegrableOn (fun t : ℝ => (t ^ 2 + R ^ 2)⁻¹) (Set.Ioi 0) := by
    rw [← mul_zero R, ← integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => (t ^ 2 + R ^ 2)⁻¹) 0 hR, heq]
    exact integrable_inv_one_add_sq.integrableOn.const_mul _
  have hscale_eval : ∫ t : ℝ in Set.Ioi (0 : ℝ), (t ^ 2 + R ^ 2)⁻¹ = Real.pi / (2 * R) := by
    have hsc := integral_comp_mul_left_Ioi' (fun t : ℝ => (t ^ 2 + R ^ 2)⁻¹) 0 hR
    rw [mul_zero] at hsc; rw [← hsc, smul_eq_mul, heq, integral_const_mul, integral_Ioi_inv_one_add_sq,
      Real.arctan_zero, sub_zero]; field_simp [hR.ne']
  refine Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity) fun N => ?_
  rcases N with _ | M; · simp only [Finset.sum_range_zero]; exact (div_pos Real.pi_pos (by positivity)).le
  have h0_ite : (if 1 ≤ (0 : ℕ) then (((0 : ℕ) : ℝ) ^ 2 + R ^ 2)⁻¹ else 0) = 0 := by simp
  have hs_ite : ∀ k : ℕ, (if 1 ≤ k + 1 then (((k + 1 : ℕ) : ℝ) ^ 2 + R ^ 2)⁻¹ else 0) =
      (((k + 1 : ℕ) : ℝ) ^ 2 + R ^ 2)⁻¹ := fun _ => by simp
  rw [Finset.sum_range_succ', h0_ite, add_zero]
  simp_rw [hs_ite]
  have hcont_inv : Continuous (fun t : ℝ => (t ^ 2 + R ^ 2)⁻¹) :=
    ((continuous_pow 2).add continuous_const).inv₀ fun t => (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hR 2)).ne'
  have hstep_int : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2 + R ^ 2)⁻¹ ≤
      ∫ t : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t ^ 2 + R ^ 2)⁻¹ := fun k => by
    have hint_k : IntervalIntegrable (fun t : ℝ => (t ^ 2 + R ^ 2)⁻¹) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      hcont_inv.intervalIntegrable _ _
    simpa using intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k) intervalIntegrable_const
      hint_k fun t ht => inv_anti₀ (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hR 2)) (by
        have h1 : 0 ≤ t := (Nat.cast_nonneg (α := ℝ) k).trans ht.1
        have h2 : t ≤ (k : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using ht.2
        nlinarith)
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := fun k : ℕ => (k : ℝ))
    (f := fun t : ℝ => (t ^ 2 + R ^ 2)⁻¹) (n := M) fun k _ => hcont_inv.intervalIntegrable _ _
  calc ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) ^ 2 + R ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.range M, ∫ t : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t ^ 2 + R ^ 2)⁻¹ :=
        Finset.sum_le_sum fun k _ => hstep_int k
    _ = ∫ t : ℝ in Set.Ioc (0 : ℝ) (M : ℝ), (t ^ 2 + R ^ 2)⁻¹ := by
        simpa [intervalIntegral.integral_of_le (Nat.cast_nonneg M)] using hsum_adj
    _ ≤ Real.pi / (2 * R) := (setIntegral_mono_set hscale_int (Eventually.of_forall fun _ => by positivity)
        Set.Ioc_subset_Ioi_self.eventuallySubset).trans_eq hscale_eval

/-- **Global Radial Trace & `O(1/R)` Second-Derivative Bounds (`SGCounter/complex_gamma_anchor.md` eq. 4):**
    For all `R > 0`, `|S(R)| ≤ π R / 2` and `|S''(R)| ≤ 3 π / R`. -/
theorem moebiusRadialTrace_second_deriv_bound {R : ℝ} (hR : 0 < R) :
    |moebiusRadialTrace R| ≤ Real.pi * R / 2 ∧
    HasDerivAt moebiusRadialTrace (∑' n : ℕ, if 1 ≤ n then
      (ArithmeticFunction.moebius n : ℝ) * radialKernelDeriv n R else 0) R ∧
    HasDerivAt (fun r => ∑' n : ℕ, if 1 ≤ n then
      (ArithmeticFunction.moebius n : ℝ) * radialKernelDeriv n r else 0)
      (∑' n : ℕ, if 1 ≤ n then
        (ArithmeticFunction.moebius n : ℝ) * radialKernelSecondDeriv n R else 0) R ∧
    |∑' n : ℕ, if 1 ≤ n then
      (ArithmeticFunction.moebius n : ℝ) * radialKernelSecondDeriv n R else 0| ≤ 3 * Real.pi / R := by
  have hsum_inv := tsum_inv_nat_sq_add_sq_le hR
  have hsum_inv_sm : Summable (fun n : ℕ => if 1 ≤ n then ((n : ℝ) ^ 2 + R ^ 2)⁻¹ else 0) :=
    summable_inv_nat_sq.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun n => by
      split_ifs with hn
      · exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr hn) 2) (le_add_of_nonneg_right (sq_nonneg R))
      · positivity
  have hmu_bd : ∀ n : ℕ, |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := fun n => by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hbd_S : |moebiusRadialTrace R| ≤ Real.pi * R / 2 := by
    have h2 : ∑' n : ℕ, ‖if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * (R ^ 2 / ((n : ℝ) ^ 2 + R ^ 2)) else 0‖ ≤
        ∑' n : ℕ, R ^ 2 * (if 1 ≤ n then ((n : ℝ) ^ 2 + R ^ 2)⁻¹ else 0) :=
      Summable.tsum_le_tsum (fun n => by
        split_ifs with hn
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg R) (by positivity)), div_eq_mul_inv]
          simpa [one_mul] using mul_le_mul_of_nonneg_right (hmu_bd n) (by positivity : 0 ≤ R ^ 2 * ((n : ℝ) ^ 2 + R ^ 2)⁻¹)
        · simp only [norm_zero, mul_zero]; exact le_rfl) (summable_moebiusRadialTrace R).norm (hsum_inv_sm.mul_left _)
    rw [← Real.norm_eq_abs]
    calc ‖moebiusRadialTrace R‖ ≤ R ^ 2 * ∑' n : ℕ, (if 1 ≤ n then ((n : ℝ) ^ 2 + R ^ 2)⁻¹ else 0) :=
            ((norm_tsum_le_tsum_norm (summable_moebiusRadialTrace R).norm).trans h2).trans_eq tsum_mul_left
      _ ≤ R ^ 2 * (Real.pi / (2 * R)) := mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg R)
      _ = Real.pi * R / 2 := by field_simp [hR.ne']
  let U : Set ℝ := Set.Ioo (R / 2) (2 * R)
  have hR_mem : R ∈ U := ⟨by linarith, by linarith⟩
  let u₁ : ℕ → ℝ := fun n => if 1 ≤ n then (4 * R) * ((n : ℝ) ^ 2)⁻¹ else 0
  have hu₁ : Summable u₁ := (summable_inv_nat_sq.mul_left (4 * R)).of_nonneg_of_le
    (fun _ => by dsimp only [u₁]; split_ifs <;> positivity) (fun _ => by dsimp only [u₁]; split_ifs <;> [exact le_rfl; positivity])
  have hterm1_bd : ∀ n r, r ∈ U → ‖if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * radialKernelDeriv n r else 0‖ ≤ u₁ n := fun n r hr => by
    split_ifs with hn
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hden : (n : ℝ) ^ 4 ≤ ((n : ℝ) ^ 2 + r ^ 2) ^ 2 := by
        have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r); nlinarith [sq_nonneg ((n : ℝ) ^ 2)]
      rw [Real.norm_eq_abs, abs_mul]; unfold radialKernelDeriv
      have hr0 : 0 < r := lt_trans (half_pos hR) hr.1
      rw [abs_div, abs_of_pos (pow_pos (add_pos_of_pos_of_nonneg (pow_pos hn_pos 2) (sq_nonneg r)) 2),
        abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hr0.le)]
      simp only [u₁, hn, ↓reduceIte]
      calc |(ArithmeticFunction.moebius n : ℝ)| * (2 * (n : ℝ) ^ 2 * r / ((n : ℝ) ^ 2 + r ^ 2) ^ 2)
          ≤ 1 * (2 * (n : ℝ) ^ 2 * (2 * R) / (n : ℝ) ^ 4) :=
            mul_le_mul (hmu_bd n) (div_le_div₀ (by positivity) (by nlinarith [hr.2]) (pow_pos hn_pos 4) hden)
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hr0.le) (sq_nonneg _)) zero_le_one
        _ = (4 * R) * ((n : ℝ) ^ 2)⁻¹ := by field_simp [hn_pos.ne']; ring
    · simp [u₁, hn]
  have hd₁ := hasDerivAt_tsum_of_isPreconnected
    (g := fun n r => if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * radialKernel n r else 0)
    (g' := fun n r => if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * radialKernelDeriv n r else 0)
    hu₁ isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n r _ => by
      by_cases hn : 1 ≤ n
      · simp only [hn, ↓reduceIte]; exact ((radialKernel_hasDerivAt hn r).const_mul _).congr_deriv (by ring)
      · simp only [hn, ↓reduceIte]; exact hasDerivAt_const r 0)
    hterm1_bd hR_mem (summable_moebiusRadialTrace R) hR_mem
  let u₂ : ℕ → ℝ := fun n => if 1 ≤ n then 6 * ((n : ℝ) ^ 2)⁻¹ else 0
  have hu₂ : Summable u₂ := (summable_inv_nat_sq.mul_left 6).of_nonneg_of_le
    (fun _ => by dsimp only [u₂]; split_ifs <;> positivity) (fun _ => by dsimp only [u₂]; split_ifs <;> [exact le_rfl; positivity])
  have hterm2_local : ∀ n r, ‖if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * radialKernelSecondDeriv n r else 0‖ ≤
      6 * (if 1 ≤ n then ((n : ℝ) ^ 2 + r ^ 2)⁻¹ else 0) := fun n r => by
    split_ifs with hn
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hmu_bd n) (radialKernel_second_deriv_bound hn r).2.2 (abs_nonneg _) zero_le_one).trans_eq
        (by rw [one_mul, div_eq_mul_inv])
    · simp
  have hd₂ := hasDerivAt_tsum_of_isPreconnected
    (g := fun n r => if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * radialKernelDeriv n r else 0)
    (g' := fun n r => if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * radialKernelSecondDeriv n r else 0)
    hu₂ isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n r _ => by
      by_cases hn : 1 ≤ n
      · simp only [hn, ↓reduceIte]; exact ((radialKernelDeriv_hasDerivAt hn r).const_mul _).congr_deriv (by ring)
      · simp only [hn, ↓reduceIte]; exact hasDerivAt_const r 0)
    (fun n r _ => (hterm2_local n r).trans (by
      dsimp only [u₂]; split_ifs with hn
      · exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (Nat.cast_pos.mpr hn) 2) (le_add_of_nonneg_right (sq_nonneg r))) (by positivity)
      · simp))
    hR_mem (hu₁.of_norm_bounded fun n => hterm1_bd n R hR_mem) hR_mem
  have hsum_d2 := (hsum_inv_sm.mul_left 6).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm2_local n R)
  have hbd_S2 : |∑' n : ℕ, if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * radialKernelSecondDeriv n R else 0| ≤ 3 * Real.pi / R := by
    rw [← Real.norm_eq_abs]
    calc ‖∑' n : ℕ, if 1 ≤ n then (ArithmeticFunction.moebius n : ℝ) * radialKernelSecondDeriv n R else 0‖
        ≤ 6 * ∑' n : ℕ, (if 1 ≤ n then ((n : ℝ) ^ 2 + R ^ 2)⁻¹ else 0) :=
          ((norm_tsum_le_tsum_norm hsum_d2).trans (Summable.tsum_le_tsum (fun n => hterm2_local n R) hsum_d2 (hsum_inv_sm.mul_left 6))).trans_eq tsum_mul_left
      _ ≤ 6 * (Real.pi / (2 * R)) := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = 3 * Real.pi / R := by ring
  exact ⟨hbd_S, hd₁, hd₂, hbd_S2⟩

-- ============================================================================
-- SECTION 4: DUAL ANCHOR COMPARISON & RH-EQUIVALENCE GUARDRAIL
-- ============================================================================

/-- **Dual Anchor Comparison & RH-Equivalence Guardrail (`SGCounter/complex_gamma_anchor.md` eq. 5):**
    1. Run 1's contour anchor `xiZiComplexAnchor` obeys exact `(s, A) ↔ (1 - s, 1/A)` duality,
       global anchor invariance `Ξ(s; A) = Ξ(s; 1)`, and `∂_A ≡ 0` for all `0 < Re(A)`.
    2. Run 2's imaginary-axis Möbius trace `moebiusRadialTrace` obeys the exact Mellin formula
       `π / (2 sin(π s / 2) ζ(s))` on `1 < Re(s) < 2`, `gammaSamplingRadius` bounds,
       `|S(R)| ≤ π R / 2`, and `|S''(R)| ≤ 3 π / R`.
    3. *Guardrail:* A one-sided bound `S(R_m) ≤ C_ε R_m^{1/2 + ε}` is equivalent to RH and remains open. -/
theorem dualAnchor_comparison_and_rh_equiv_guardrail :
    (∀ s A : ℂ, 0 < A.re →
      xiZiComplexAnchor (1 - s) (1 / A) = xiZiComplexAnchor s A ∧
      xiZiComplexAnchor s A = xiZiComplexAnchor s 1 ∧
      HasDerivAt (fun A' => xiZiComplexAnchor s A') 0 A) ∧
    (∀ s : ℂ, 1 < s.re → s.re < 2 →
      ∫ R : ℝ in Set.Ioi (0 : ℝ), (moebiusRadialTrace R : ℂ) * (R : ℂ) ^ (-s - 1) =
        (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2) * riemannZeta s)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ 4 / ((m : ℝ) + 1 / 2) ^ 2 ≤ gammaSamplingRadius m ∧
      gammaSamplingRadius m ≤ (m : ℝ) ^ 2 ∧
      gammaSamplingRadius (m + 1) / gammaSamplingRadius m = (1 + 1 / (2 * (m : ℝ))) ^ 4) ∧
    (∀ R : ℝ, 0 < R →
      |moebiusRadialTrace R| ≤ Real.pi * R / 2 ∧
      |∑' n : ℕ, if 1 ≤ n then
        (ArithmeticFunction.moebius n : ℝ) * radialKernelSecondDeriv n R else 0| ≤ 3 * Real.pi / R) := by
  obtain ⟨hdual, hinv, hderiv, _, _⟩ := xiZiComplexAnchor_duality_invariance_and_deriv_zero
  refine ⟨fun s A hA => ⟨hdual s A hA, hinv s A hA, hderiv s A hA⟩,
    fun _ hs1 hs2 => moebiusRadialTrace_mellin_eq hs1 hs2,
    fun _ hm => ⟨(gammaSamplingRadius_bounds hm).1, (gammaSamplingRadius_bounds hm).2,
      gammaSamplingRadius_ratio hm⟩,
    fun _ hR => ⟨(moebiusRadialTrace_second_deriv_bound hR).1,
      (moebiusRadialTrace_second_deriv_bound hR).2.2.2⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.MeromorphicGammaPrimeStepAndTraceBridge
