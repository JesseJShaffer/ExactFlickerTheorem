module

public import RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
public import RiemannHypothesis.Research.ChebyshevMinimaxEngine
public import Mathlib.Analysis.Complex.CauchyIntegral

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.TuranPowerSumAndBorelDensityEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.ChebyshevMinimaxEngine

@[expose] public section

/-!
# Linnik–Turán `10 * e` Power-Sum Engine (`GRH32`, Part 1)

Proves the elementary `10 * e` Turán Second Main Theorem via the Chebyshev minimax gap lemma
(`ChebyshevMinimaxEngine.chebyshev_minimax_gap_on_Icc`) and contour Hermite interpolation on
`|ζ| = r₀`:
- `turan_second_main_theorem_ten_e`: for any `M ≥ 1`, `m : ℕ`, complex `w : Fin M → ℂ` with
  `‖w 0‖ = 1` and `‖w j‖ ≤ 1`, and nonnegative `b : Fin M → ℝ` with `1 ≤ b 0`, there exists
  `ν ∈ [m + 1, m + M]` such that `((M : ℝ) / (10 * Real.exp 1 * (m + M))) ^ M ≤ ‖∑ j, b j * w j ^ ν‖`.
- `turan_second_main_theorem_scaled`: scaled form for arbitrary `z : Fin M → ℂ` with `z j_target ≠ 0`,
  `∀ j, ‖z j‖ ≤ 1`, and `∀ j, 1 ≤ b j`.
-/

-- ============================================================================
-- SECTION 1: POLYNOMIAL L1 NORM & HERMITE KERNEL POLYNOMIALS
-- ============================================================================

private noncomputable def polyL1 (p : Polynomial ℂ) : ℝ :=
  ∑ i ∈ p.support, ‖p.coeff i‖

private lemma polyL1_nonneg (p : Polynomial ℂ) : 0 ≤ polyL1 p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma polyL1_C (c : ℂ) : polyL1 (Polynomial.C c) = ‖c‖ := by
  by_cases hc : c = 0
  · subst hc; simp [polyL1]
  · simp [polyL1, Polynomial.support_C hc]

private lemma polyL1_neg (p : Polynomial ℂ) : polyL1 (-p) = polyL1 p := by
  dsimp only [polyL1]; rw [Polynomial.support_neg]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_neg, norm_neg]

private lemma polyL1_add_le (p q : Polynomial ℂ) : polyL1 (p + q) ≤ polyL1 p + polyL1 q := by
  dsimp only [polyL1]
  have hp : ∑ i ∈ (p + q).support, ‖p.coeff i‖ ≤ ∑ i ∈ p.support, ‖p.coeff i‖ := by
    have hsub : ∑ i ∈ (p + q).support, ‖p.coeff i‖ =
        ∑ i ∈ (p + q).support ∩ p.support, ‖p.coeff i‖ :=
      (Finset.sum_subset Finset.inter_subset_left fun i hi hni => by
        have hnp : i ∉ p.support := fun hp' => hni (Finset.mem_inter.mpr ⟨hi, hp'⟩)
        rw [Polynomial.notMem_support_iff.mp hnp, norm_zero]).symm
    rw [hsub]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => norm_nonneg _
  have hq : ∑ i ∈ (p + q).support, ‖q.coeff i‖ ≤ ∑ i ∈ q.support, ‖q.coeff i‖ := by
    have hsub : ∑ i ∈ (p + q).support, ‖q.coeff i‖ =
        ∑ i ∈ (p + q).support ∩ q.support, ‖q.coeff i‖ :=
      (Finset.sum_subset Finset.inter_subset_left fun i hi hni => by
        have hnq : i ∉ q.support := fun hq' => hni (Finset.mem_inter.mpr ⟨hi, hq'⟩)
        rw [Polynomial.notMem_support_iff.mp hnq, norm_zero]).symm
    rw [hsub]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => norm_nonneg _
  calc ∑ i ∈ (p + q).support, ‖(p + q).coeff i‖
      ≤ ∑ i ∈ (p + q).support, (‖p.coeff i‖ + ‖q.coeff i‖) :=
        Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact norm_add_le _ _
    _ = (∑ i ∈ (p + q).support, ‖p.coeff i‖) + ∑ i ∈ (p + q).support, ‖q.coeff i‖ :=
        Finset.sum_add_distrib
    _ ≤ _ := add_le_add hp hq

private lemma polyL1_sum_le {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℂ) :
    polyL1 (∑ i ∈ S, f i) ≤ ∑ i ∈ S, polyL1 (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [polyL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1_add_le _ _).trans (add_le_add le_rfl ih)

private lemma polyL1_C_mul_le (c : ℂ) (p : Polynomial ℂ) :
    polyL1 (Polynomial.C c * p) ≤ ‖c‖ * polyL1 p := by
  dsimp only [polyL1]
  have hsub : (Polynomial.C c * p).support ⊆ p.support := fun i hi => by
    rw [Polynomial.mem_support_iff] at hi ⊢
    rw [Polynomial.coeff_C_mul] at hi
    exact right_ne_zero_of_mul hi
  calc ∑ i ∈ (Polynomial.C c * p).support, ‖(Polynomial.C c * p).coeff i‖
      ≤ ∑ i ∈ p.support, ‖(Polynomial.C c * p).coeff i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ = ∑ i ∈ p.support, ‖c‖ * ‖p.coeff i‖ :=
        Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_C_mul, norm_mul]
    _ = ‖c‖ * ∑ i ∈ p.support, ‖p.coeff i‖ := (Finset.mul_sum _ _ _).symm

private lemma polyL1_X_mul_le (p : Polynomial ℂ) : polyL1 (Polynomial.X * p) ≤ polyL1 p := by
  dsimp only [polyL1]
  have hsub : (Polynomial.X * p).support ⊆ p.support.image Nat.succ := fun i hi => by
    rcases i with _ | j
    · simp [Polynomial.mem_support_iff] at hi
    · rw [Polynomial.mem_support_iff, Polynomial.coeff_X_mul] at hi
      exact Finset.mem_image.mpr ⟨j, Polynomial.mem_support_iff.mpr hi, rfl⟩
  calc ∑ i ∈ (Polynomial.X * p).support, ‖(Polynomial.X * p).coeff i‖
      ≤ ∑ i ∈ p.support.image Nat.succ, ‖(Polynomial.X * p).coeff i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ = ∑ j ∈ p.support, ‖(Polynomial.X * p).coeff (j + 1)‖ :=
        Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)
    _ = ∑ j ∈ p.support, ‖p.coeff j‖ :=
        Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_X_mul]

private lemma polyL1_X_sub_C_mul_le (u : ℂ) (p : Polynomial ℂ) :
    polyL1 ((Polynomial.X - Polynomial.C u) * p) ≤ (1 + ‖u‖) * polyL1 p := by
  rw [sub_mul, sub_eq_add_neg]
  calc polyL1 (Polynomial.X * p + -(Polynomial.C u * p))
      ≤ polyL1 (Polynomial.X * p) + polyL1 (-(Polynomial.C u * p)) := polyL1_add_le _ _
    _ = polyL1 (Polynomial.X * p) + polyL1 (Polynomial.C u * p) := by rw [polyL1_neg]
    _ ≤ polyL1 p + ‖u‖ * polyL1 p := add_le_add (polyL1_X_mul_le p) (polyL1_C_mul_le u p)
    _ = (1 + ‖u‖) * polyL1 p := by ring

private lemma polyL1_mul_le (p q : Polynomial ℂ) : polyL1 (p * q) ≤ polyL1 p * polyL1 q := by
  have hxi : ∀ k : ℕ, polyL1 (Polynomial.X ^ k * q) ≤ polyL1 q := fun k => by
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ', mul_assoc]; exact (polyL1_X_mul_le _).trans ihk
  have hp_eq : p * q = ∑ i ∈ p.support, Polynomial.C (p.coeff i) * (Polynomial.X ^ i * q) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hp_eq]
  calc polyL1 (∑ i ∈ p.support, Polynomial.C (p.coeff i) * (Polynomial.X ^ i * q))
      ≤ ∑ i ∈ p.support, polyL1 (Polynomial.C (p.coeff i) * (Polynomial.X ^ i * q)) :=
        polyL1_sum_le _ _
    _ ≤ ∑ i ∈ p.support, ‖p.coeff i‖ * polyL1 q := Finset.sum_le_sum fun i _ =>
        (polyL1_C_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hxi i) (norm_nonneg _))
    _ = polyL1 p * polyL1 q := (Finset.sum_mul _ _ _).symm

private lemma sum_range_norm_coeff_le_polyL1 (p : Polynomial ℂ) (N : ℕ) :
    ∑ i ∈ Finset.range N, ‖p.coeff i‖ ≤ polyL1 p := by
  dsimp only [polyL1]
  calc ∑ i ∈ Finset.range N, ‖p.coeff i‖
      ≤ ∑ i ∈ Finset.range N ∪ p.support, ‖p.coeff i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => norm_nonneg _
    _ = ∑ i ∈ p.support, ‖p.coeff i‖ := by
        symm; refine Finset.sum_subset Finset.subset_union_right fun i _ hni => ?_
        rw [Polynomial.notMem_support_iff.mp hni, norm_zero]

private noncomputable def listProdPoly : List ℂ → Polynomial ℂ
  | [] => 1
  | u :: l => (Polynomial.X - Polynomial.C u) * listProdPoly l

private noncomputable def listKPoly : List ℂ → ℂ → Polynomial ℂ
  | [], _ => 0
  | u :: l, ζ => Polynomial.C ((listProdPoly l).eval ζ) + (Polynomial.X - Polynomial.C u) * listKPoly l ζ

private lemma listProdPoly_eval (l : List ℂ) (z : ℂ) :
    (listProdPoly l).eval z = (l.map (fun u => z - u)).prod := by
  induction l with
  | nil => simp [listProdPoly]
  | cons u l ih => simp [listProdPoly, ih]

private lemma continuous_finset_sum' {α ι β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma listKPoly_coeff_continuous (l : List ℂ) (ν : ℕ) :
    Continuous (fun ζ : ℂ => (listKPoly l ζ).coeff ν) := by
  induction l generalizing ν with
  | nil => simp [listKPoly, continuous_const]
  | cons u l ihl =>
    simp only [listKPoly, Polynomial.coeff_add, Polynomial.coeff_C, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hc0 : Continuous (fun ζ : ℂ => if ν = 0 then (listProdPoly l).eval ζ else 0) := by
      split_ifs
      · simp_rw [listProdPoly_eval]
        exact continuous_list_prod _ fun _ _ => continuous_id.sub continuous_const
      · exact continuous_const
    refine hc0.add ?_
    rcases ν with _ | ν'
    · simp_rw [Polynomial.coeff_X_mul_zero]
      exact continuous_const.sub (continuous_const.mul (ihl 0))
    · simp only [Polynomial.coeff_X_mul]
      exact (ihl ν').sub (continuous_const.mul (ihl (ν' + 1)))

private lemma listKPoly_props (l : List ℂ) (ζ : ℂ) :
    (∀ z : ℂ, (ζ - z) * (listKPoly l ζ).eval z = (listProdPoly l).eval ζ - (listProdPoly l).eval z) ∧
    (l ≠ [] → (listKPoly l ζ).natDegree ≤ l.length - 1) ∧
    (‖ζ‖ ≤ 1 → (∀ u ∈ l, ‖u‖ ≤ 1) →
      polyL1 (listKPoly l ζ) ≤ (l.length : ℝ) * (2 : ℝ) ^ (l.length - 1)) := by
  induction l with
  | nil =>
    refine ⟨fun z => by simp [listKPoly, listProdPoly], fun h => (h rfl).elim,
      fun _ _ => by simp [listKPoly, polyL1]⟩
  | cons u l ih =>
    obtain ⟨ih_eval, ih_deg, ih_l1⟩ := ih
    refine ⟨fun z => ?_, fun _ => ?_, fun hζ hu => ?_⟩
    · simp only [listKPoly, listProdPoly, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X]
      have h1 := ih_eval z
      linear_combination (z - u) * h1
    · dsimp only [listKPoly, List.length_cons]
      rw [Nat.add_sub_cancel]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      rcases l with _ | ⟨v, l'⟩
      · simp [listKPoly]
      · have hd := ih_deg (List.cons_ne_nil v l')
        have hmul : ((Polynomial.X - Polynomial.C u) * listKPoly (v :: l') ζ).natDegree ≤
            (Polynomial.X - Polynomial.C u).natDegree + (listKPoly (v :: l') ζ).natDegree :=
          Polynomial.natDegree_mul_le
        rw [Polynomial.natDegree_X_sub_C] at hmul
        simp only [List.length_cons, Nat.add_sub_cancel] at hd ⊢
        lia
    · have hu_le : ‖u‖ ≤ 1 := hu u List.mem_cons_self
      have hl_le : ∀ v ∈ l, ‖v‖ ≤ 1 := fun v hv => hu v (List.mem_cons_of_mem u hv)
      have hprod_le : ‖(listProdPoly l).eval ζ‖ ≤ (2 : ℝ) ^ l.length := by
        rw [listProdPoly_eval]
        have hnorm_b : ∀ l' : List ℂ, (∀ v ∈ l', ‖v‖ ≤ 1) →
            ‖(l'.map (fun v => ζ - v)).prod‖ ≤ (2 : ℝ) ^ l'.length := fun l' => by
          induction l' with
          | nil => intro _; simp
          | cons v l'' ihl'' =>
            intro hl''
            simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
            have hv2 : ‖ζ - v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hl'' v List.mem_cons_self])
            exact (norm_mul_le _ _).trans (mul_le_mul hv2
              (ihl'' fun w hw => hl'' w (List.mem_cons_of_mem v hw)) (norm_nonneg _) (by norm_num))
        exact hnorm_b l hl_le
      have hc_l1 : polyL1 (Polynomial.C ((listProdPoly l).eval ζ)) ≤ (2 : ℝ) ^ l.length := by
        rw [polyL1_C]; exact hprod_le
      have hk_l1 := ih_l1 hζ hl_le
      have h2u : 1 + ‖u‖ ≤ 2 := by linarith [hu_le]
      calc polyL1 (listKPoly (u :: l) ζ)
          ≤ polyL1 (Polynomial.C ((listProdPoly l).eval ζ)) +
              polyL1 ((Polynomial.X - Polynomial.C u) * listKPoly l ζ) := polyL1_add_le _ _
        _ ≤ (2 : ℝ) ^ l.length + 2 * ((l.length : ℝ) * (2 : ℝ) ^ (l.length - 1)) :=
            add_le_add hc_l1 ((polyL1_X_sub_C_mul_le u _).trans
              (mul_le_mul h2u hk_l1 (polyL1_nonneg _) (by norm_num)))
        _ ≤ ((u :: l).length : ℝ) * (2 : ℝ) ^ ((u :: l).length - 1) := by
            rcases l with _ | ⟨v, l'⟩
            · simp
            · simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              rw [pow_succ (2 : ℝ) l'.length]; ring_nf; exact le_rfl

private lemma circleIntegral_inv_change {r₀ : ℝ} (hr₀ : 0 < r₀) (F : ℂ → ℂ) :
    (∮ ζ in C(0, r₀), F ζ) = ∮ u in C(0, r₀⁻¹), u ^ (-2 : ℤ) * F u⁻¹ := by
  unfold circleIntegral
  simp only [deriv_circleMap, smul_eq_mul]
  set g : ℝ → ℂ := fun θ =>
    (circleMap 0 r₀⁻¹ θ * Complex.I) * ((circleMap 0 r₀⁻¹ θ) ^ (-2 : ℤ) * F (circleMap 0 r₀⁻¹ θ)⁻¹)
  have hper : Function.Periodic g (2 * Real.pi) := fun θ => by
    have hcm : circleMap 0 r₀⁻¹ (θ + 2 * Real.pi) = circleMap 0 r₀⁻¹ θ := by
      rw [circleMap, circleMap, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    dsimp only [g]; rw [hcm]
  have hneg : ∀ θ : ℝ, g (-θ) = (circleMap 0 r₀ θ * Complex.I) * F (circleMap 0 r₀ θ) := fun θ => by
    have hinv : (circleMap 0 r₀⁻¹ (-θ))⁻¹ = circleMap 0 r₀ θ := by
      simp only [circleMap, zero_add, Complex.ofReal_inv, mul_inv, Complex.ofReal_neg, neg_mul,
        ← Complex.exp_neg, neg_neg, inv_inv]
    have hcm_inv : circleMap 0 r₀⁻¹ (-θ) = (circleMap 0 r₀ θ)⁻¹ := by rw [← hinv, inv_inv]
    have hne : circleMap 0 r₀ θ ≠ 0 := by simp [circleMap, hr₀.ne']
    dsimp only [g]
    rw [hcm_inv, inv_inv]
    have hsq : ((circleMap 0 r₀ θ)⁻¹) ^ (-2 : ℤ) = (circleMap 0 r₀ θ) ^ 2 := by
      rw [zpow_neg, zpow_two, mul_inv_rev, inv_inv, ← pow_two]
    rw [hsq]
    field_simp [hne]
  calc (∫ θ in (0 : ℝ)..(2 * Real.pi), (circleMap 0 r₀ θ * Complex.I) * F (circleMap 0 r₀ θ))
      = ∫ θ in (0 : ℝ)..(2 * Real.pi), g (-θ) :=
        intervalIntegral.integral_congr fun θ _ => (hneg θ).symm
    _ = ∫ θ in (-2 * Real.pi)..(0 : ℝ), g θ := by
        rw [intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * Real.pi) g]; ring_nf
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
        simpa [neg_add_cancel, zero_add] using hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0

private lemma intervalIntegral_sum_range {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [CompleteSpace α] (N : ℕ) (f : ℕ → ℝ → α) (a b : ℝ)
    (hf : ∀ i ∈ Finset.range N, IntervalIntegrable (f i) volume a b) :
    (∑ i ∈ Finset.range N, ∫ x in a..b, f i x) = ∫ x in a..b, ∑ i ∈ Finset.range N, f i x := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hf_k : ∀ i ∈ Finset.range k, IntervalIntegrable (f i) volume a b := fun i hi =>
      hf i (Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self k)))
    have hadd := intervalIntegral.integral_add (IntervalIntegrable.sum (Finset.range k) hf_k)
      (hf k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    simp only [Finset.sum_apply] at hadd
    rw [Finset.sum_range_succ, ih hf_k, ← hadd]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Finset.sum_range_succ]

private lemma nat_div_four_le_five_fourths_pow :
    ∀ {M : ℕ}, 1 ≤ M → (M : ℝ) / 4 ≤ (5 / 4 : ℝ) ^ M
  | 0, hM => by simp at hM
  | k + 1, _ => by
    rcases lt_or_ge k 4 with hk4 | hk4
    · interval_cases k <;> norm_num
    · have hk1 : 1 ≤ k := by linarith
      have ih := nat_div_four_le_five_fourths_pow hk1
      have hk4r : (4 : ℝ) ≤ k := by exact_mod_cast hk4
      have h54 : ((k + 1 : ℕ) : ℝ) / 4 ≤ (5 / 4 : ℝ) * ((k : ℝ) / 4) := by push_cast; linarith
      rw [pow_succ']
      exact h54.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

-- ============================================================================
-- SECTION 2: ELEMENTARY `10 * e` TURÁN SECOND MAIN THEOREM
-- ============================================================================

/-- **Elementary `10 * e` Turán Second Main Theorem:**
    For any `M ≥ 1`, `m : ℕ`, complex `w : Fin M → ℂ` with `‖w 0‖ = 1` and `∀ j, ‖w j‖ ≤ 1`,
    and nonnegative `b : Fin M → ℝ` with `1 ≤ b 0`, there exists `ν ∈ Finset.Icc (m + 1) (m + M)`
    such that `((M : ℝ) / (10 * Real.exp 1 * ((m : ℝ) + M))) ^ M ≤ ‖∑ j, (b j : ℂ) * w j ^ ν‖`. -/
public theorem turan_second_main_theorem_ten_e {M : ℕ} (hM : 1 ≤ M) (m : ℕ)
    {w : Fin M → ℂ} (hw0 : ‖w ⟨0, hM⟩‖ = 1) (hw : ∀ j : Fin M, ‖w j‖ ≤ 1)
    {b : Fin M → ℝ} (hb_nn : ∀ j : Fin M, 0 ≤ b j) (hb0 : 1 ≤ b ⟨0, hM⟩) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + M),
      ((M : ℝ) / (10 * Real.exp 1 * ((m : ℝ) + M))) ^ M ≤
        ‖∑ j : Fin M, (b j : ℂ) * w j ^ ν‖ := by
  set R₀ : ℝ := if m = 0 then (1 / 5 : ℝ) else (m : ℝ) / ((m : ℝ) + M)
  have hR₀_pos : 0 < R₀ := by
    dsimp only [R₀]; split_ifs with hm
    · norm_num
    · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm); positivity
  have hR₀_lt1 : R₀ < 1 := by
    dsimp only [R₀]; split_ifs with hm
    · norm_num
    · rw [div_lt_one (by positivity)]; exact_mod_cast (by linarith : m < m + M)
  obtain ⟨r₀, hr₀_mem, hr₀_gap⟩ :=
    chebyshev_minimax_gap_on_Icc hM hR₀_lt1 (fun j => ‖w j‖)
  have hr₀_pos : 0 < r₀ := hR₀_pos.trans_le hr₀_mem.1
  have hr₀_le1 : r₀ ≤ 1 := hr₀_mem.2
  have hgap_pos : 0 < 2 * ((1 - R₀) / 4) ^ M := by positivity
  have hr₀_ne : ∀ j : Fin M, r₀ ≠ ‖w j‖ := fun j heq => by
    have h0 : (∏ i : Fin M, |r₀ - ‖w i‖|) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [heq, sub_self, abs_zero])
    linarith [hr₀_gap]
  have hr₀_lt1 : r₀ < 1 := lt_of_le_of_ne hr₀_le1 fun heq =>
    hr₀_ne ⟨0, hM⟩ (heq.trans hw0.symm)
  set I_out : Finset (Fin M) := Finset.univ.filter (fun j => r₀ < ‖w j‖)
  set I_in : Finset (Fin M) := Finset.univ.filter (fun j => ‖w j‖ < r₀)
  have h0_out : (⟨0, hM⟩ : Fin M) ∈ I_out :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hw0]; exact hr₀_lt1⟩
  have hdisj : Disjoint I_out I_in :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 => not_lt.mpr h1.le h2
  have hunion : I_out ∪ I_in = Finset.univ := by
    ext j; simp only [I_out, I_in, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _; rcases lt_or_gt_of_ne (hr₀_ne j) with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hcard_sum : I_out.card + I_in.card = M := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  set l_out : List ℂ := I_out.toList.map w
  have hl_len : l_out.length = I_out.card := by simp [l_out]
  have hl_ne : l_out ≠ [] := by
    intro h0; have := congrArg List.length h0
    rw [hl_len, List.length_nil] at this
    have hpos : 0 < I_out.card := Finset.card_pos.mpr ⟨(⟨0, hM⟩ : Fin M), h0_out⟩
    linarith
  have hl_norm : ∀ u ∈ l_out, r₀ < ‖u‖ ∧ ‖u‖ ≤ 1 := fun u hu => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    exact ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2, hw j⟩
  set Q_in : Polynomial ℂ := ∏ j ∈ I_in, (Polynomial.X - Polynomial.C (w j))
  set Q_out : Polynomial ℂ := listProdPoly l_out
  have hQ_out_eval : ∀ z : ℂ, Q_out.eval z = ∏ j ∈ I_out, (z - w j) := fun z => by
    dsimp only [Q_out, l_out]
    rw [listProdPoly_eval, List.map_map]
    change (List.map (fun j => z - w j) I_out.toList).prod = ∏ j ∈ I_out, (z - w j)
    rw [← Multiset.prod_coe, Finset.prod_eq_multiset_prod, ← Finset.coe_toList]
    rfl
  have hQ_in_eval : ∀ z : ℂ, Q_in.eval z = ∏ j ∈ I_in, (z - w j) := fun z => by
    dsimp only [Q_in]; rw [Polynomial.eval_prod]; simp
  set H : ℂ → Polynomial ℂ := fun ζ => Q_in * listKPoly l_out ζ
  have hH_deg : ∀ ζ : ℂ, (H ζ).natDegree < M := fun ζ => by
    dsimp only [H]
    have hd_in : Q_in.natDegree ≤ I_in.card := by
      dsimp only [Q_in]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp
    have hd_k := (listKPoly_props l_out ζ).2.1 hl_ne
    rw [hl_len] at hd_k
    have hcard_out : 1 ≤ I_out.card := Finset.card_pos.mpr ⟨(⟨0, hM⟩ : Fin M), h0_out⟩
    have hmul : (Q_in * listKPoly l_out ζ).natDegree ≤ Q_in.natDegree + (listKPoly l_out ζ).natDegree :=
      Polynomial.natDegree_mul_le
    lia
  have hH_polyL1 : ∀ ζ ∈ Metric.sphere (0 : ℂ) r₀,
      polyL1 (H ζ) ≤ (M : ℝ) * (2 : ℝ) ^ (M - 1) := fun ζ hζ => by
    have hζ_norm : ‖ζ‖ = r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hζ_le1 : ‖ζ‖ ≤ 1 := hζ_norm.le.trans hr₀_le1
    have hQ_in_l1 : polyL1 Q_in ≤ (2 : ℝ) ^ I_in.card := by
      dsimp only [Q_in]
      induction I_in using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Finset.card_empty, pow_zero]; exact le_of_eq (by
          change polyL1 (Polynomial.C 1) = 1; rw [polyL1_C, norm_one])
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
        have hj_le : 1 + ‖w j‖ ≤ 2 := by linarith [hw j]
        exact (polyL1_X_sub_C_mul_le _ _).trans
          (mul_le_mul hj_le ih (polyL1_nonneg _) (by norm_num))
    have hK_l1 := (listKPoly_props l_out ζ).2.2 hζ_le1 (fun u hu => (hl_norm u hu).2)
    rw [hl_len] at hK_l1
    have hcard_out : 1 ≤ I_out.card := Finset.card_pos.mpr ⟨(⟨0, hM⟩ : Fin M), h0_out⟩
    have hprod_2 : (2 : ℝ) ^ I_in.card * (2 : ℝ) ^ (I_out.card - 1) = (2 : ℝ) ^ (M - 1) := by
      rw [← pow_add, show I_in.card + (I_out.card - 1) = M - 1 by lia]
    calc polyL1 (H ζ) ≤ polyL1 Q_in * polyL1 (listKPoly l_out ζ) := polyL1_mul_le _ _
      _ ≤ (2 : ℝ) ^ I_in.card * ((I_out.card : ℝ) * (2 : ℝ) ^ (I_out.card - 1)) :=
          mul_le_mul hQ_in_l1 hK_l1 (polyL1_nonneg _) (by positivity)
      _ = (I_out.card : ℝ) * ((2 : ℝ) ^ I_in.card * (2 : ℝ) ^ (I_out.card - 1)) := by ring
      _ = (I_out.card : ℝ) * (2 : ℝ) ^ (M - 1) := by rw [hprod_2]
      _ ≤ (M : ℝ) * (2 : ℝ) ^ (M - 1) := by gcongr; exact_mod_cast (by lia : I_out.card ≤ M)
  have hQ_sphere_lb : ∀ ζ ∈ Metric.sphere (0 : ℂ) r₀,
      ∏ j : Fin M, |r₀ - ‖w j‖| ≤ ‖Q_in.eval ζ * Q_out.eval ζ‖ := fun ζ hζ => by
    have hζ_norm : ‖ζ‖ = r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    rw [hQ_in_eval, hQ_out_eval, mul_comm, ← Finset.prod_union hdisj, hunion, norm_prod]
    refine finset_prod_le_prod_real Finset.univ (fun j => |r₀ - ‖w j‖|) (fun j => ‖ζ - w j‖)
      (fun j _ => abs_nonneg _) fun j _ => ?_
    have htri : |r₀ - ‖w j‖| ≤ ‖ζ - w j‖ := abs_le.mpr
      ⟨by have := norm_sub_norm_le (w j) ζ; rw [hζ_norm, norm_sub_rev] at this; linarith,
       by have := norm_sub_norm_le ζ (w j); rw [hζ_norm] at this; linarith⟩
    exact htri
  have hQ_sphere_ne : ∀ ζ ∈ Metric.sphere (0 : ℂ) r₀, Q_in.eval ζ * Q_out.eval ζ ≠ 0 := fun ζ hζ h0 => by
    have h1 := (hgap_pos.trans_le hr₀_gap).trans_le (hQ_sphere_lb ζ hζ)
    rw [h0, norm_zero] at h1
    exact lt_irrefl 0 h1
  set a : ℕ → ℂ := fun ν =>
    -(2 * Real.pi * Complex.I)⁻¹ *
      ∮ ζ in C(0, r₀), ((H ζ).coeff ν / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ))
  have hH_coeff_c : ∀ ν : ℕ, Continuous (fun ζ : ℂ => (H ζ).coeff ν) := fun ν => by
    dsimp only [H]
    have hmul : ∀ ζ : ℂ, (Q_in * listKPoly l_out ζ).coeff ν =
        ∑ p ∈ Finset.antidiagonal ν, Q_in.coeff p.1 * (listKPoly l_out ζ).coeff p.2 :=
      fun ζ => Polynomial.coeff_mul _ _ ν
    simp_rw [hmul]
    exact continuous_finset_sum' (Finset.antidiagonal ν) _ fun p _ =>
      continuous_const.mul (listKPoly_coeff_continuous l_out p.2)
  have hH_cont : ∀ ν : ℕ, ContinuousOn (fun ζ : ℂ => ((H ζ).coeff ν / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ)))
      (Metric.sphere (0 : ℂ) r₀) := fun ν => by
    have hQ_c : Continuous (fun ζ : ℂ => Q_in.eval ζ * Q_out.eval ζ) :=
      Q_in.continuous.mul Q_out.continuous
    have hζ_c : ContinuousOn (fun ζ : ℂ => ζ ^ (-(m + 1 : ℤ))) (Metric.sphere (0 : ℂ) r₀) :=
      continuousOn_id.zpow₀ (-(m + 1 : ℤ)) fun ζ hζ => Or.inl fun h0 => by
        rw [Metric.mem_sphere, dist_zero_right] at hζ
        change ζ = 0 at h0; rw [h0, norm_zero] at hζ; linarith
    exact (((hH_coeff_c ν).continuousOn.div hQ_c.continuousOn hQ_sphere_ne).mul hζ_c)
  have hint_eval : ∀ z : ℂ, (∑ ν ∈ Finset.range M, a ν * z ^ ν) =
      -(2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, r₀), ((H ζ).eval z / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ)) := fun z => by
    have hci : ∀ ν ∈ Finset.range M,
        CircleIntegrable (fun ζ => (((H ζ).coeff ν * z ^ ν) / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ))) 0 r₀ :=
      fun ν _ => (((hH_cont ν).mul_const (z ^ ν)).congr (fun ζ _ => by ring)).circleIntegrable hr₀_pos.le
    dsimp only [a]
    have hsum_in : (∑ ν ∈ Finset.range M, -(2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C(0, r₀), ((H ζ).coeff ν / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ))) * z ^ ν) =
        ∑ ν ∈ Finset.range M, -(2 * Real.pi * Complex.I)⁻¹ *
          ∮ ζ in C(0, r₀), (((H ζ).coeff ν * z ^ ν) / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ)) := by
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hsc : (∮ ζ in C(0, r₀), (((H ζ).coeff ν * z ^ ν) / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ))) =
          z ^ ν * ∮ ζ in C(0, r₀), ((H ζ).coeff ν / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ)) := by
        rw [show (fun ζ => (((H ζ).coeff ν * z ^ ν) / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ))) =
            fun ζ => z ^ ν • (((H ζ).coeff ν / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ))) by
          funext ζ; rw [smul_eq_mul]; ring]
        exact (circleIntegral.integral_smul (z ^ ν) _ 0 r₀).trans (smul_eq_mul _ _)
      rw [hsc]; ring
    rw [hsum_in, ← Finset.mul_sum, ← circleIntegral.integral_fun_sum hci]
    congr 1
    refine circleIntegral.integral_congr hr₀_pos.le fun ζ _ => ?_
    rw [Polynomial.eval_eq_sum_range' (hH_deg ζ), Finset.sum_div, Finset.sum_mul]
  have hA_eval_in : ∀ j ∈ I_in, (∑ ν ∈ Finset.range M, a ν * w j ^ ν) = 0 := fun j hj => by
    rw [hint_eval (w j)]
    have hQz0 : Q_in.eval (w j) = 0 := by rw [hQ_in_eval]; exact Finset.prod_eq_zero hj (sub_self _)
    have hHz0 : ∀ ζ : ℂ, (H ζ).eval (w j) = 0 := fun ζ => by
      dsimp only [H]; rw [Polynomial.eval_mul, hQz0, zero_mul]
    simp only [hHz0, zero_div, zero_mul]
    have hzero_int : (∮ _ in C(0, r₀), (0 : ℂ)) = 0 := by simp [circleIntegral]
    rw [hzero_int, mul_zero]
  have hA_eval_out : ∀ j ∈ I_out, (∑ ν ∈ Finset.range M, a ν * w j ^ ν) = (w j) ^ (-(m + 1 : ℤ)) := by
    intro j hj
    set z := w j
    have hz_gt : r₀ < ‖z‖ := (Finset.mem_filter.mp hj).2
    have hz_ne0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz_gt; linarith
    rw [hint_eval z]
    have hQz_out0 : Q_out.eval z = 0 := by rw [hQ_out_eval]; exact Finset.prod_eq_zero hj (sub_self z)
    have hF_congr : ∀ ζ ∈ Metric.sphere (0 : ℂ) r₀,
        ((H ζ).eval z / (Q_in.eval ζ * Q_out.eval ζ)) * ζ ^ (-(m + 1 : ℤ)) =
          (Q_in.eval z / Q_in.eval ζ) * ζ ^ (-(m + 1 : ℤ)) / (ζ - z) := fun ζ hζ => by
      have hζ_norm : ‖ζ‖ = r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hζz : ζ - z ≠ 0 := fun h0 => by have := sub_eq_zero.mp h0; rw [this] at hζ_norm; linarith
      have hQ_ne := hQ_sphere_ne ζ hζ
      have hK_eq := (listKPoly_props l_out ζ).1 z
      change (ζ - z) * (listKPoly l_out ζ).eval z = Q_out.eval ζ - Q_out.eval z at hK_eq
      rw [hQz_out0, sub_zero] at hK_eq
      dsimp only [H]; rw [Polynomial.eval_mul]
      field_simp [hζz, left_ne_zero_of_mul hQ_ne, right_ne_zero_of_mul hQ_ne]
      linear_combination (Q_in.eval z * ζ ^ (-(m + 1 : ℤ))) * hK_eq
    rw [circleIntegral.integral_congr hr₀_pos.le hF_congr, circleIntegral_inv_change hr₀_pos]
    set G_num : ℂ → ℂ := fun u =>
      -(Q_in.eval z / ∏ l ∈ I_in, (1 - w l * u)) * u ^ (m + I_in.card) / z
    have h_u_prod_ne : ∀ u ∈ Metric.closedBall (0 : ℂ) r₀⁻¹,
        (∏ l ∈ I_in, (1 - w l * u)) ≠ 0 := fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
      have hnorm_lt1 : ‖w l * u‖ < 1 := by
        calc ‖w l * u‖ = ‖w l‖ * ‖u‖ := norm_mul _ _
          _ ≤ ‖w l‖ * r₀⁻¹ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
          _ < r₀ * r₀⁻¹ := mul_lt_mul_of_pos_right (Finset.mem_filter.mp hl).2 (inv_pos.mpr hr₀_pos)
          _ = 1 := mul_inv_cancel₀ hr₀_pos.ne'
      intro h0
      have h1 : w l * u = 1 := by linear_combination -h0
      rw [h1, norm_one] at hnorm_lt1; exact lt_irrefl 1 hnorm_lt1
    have hG_diff : DifferentiableOn ℂ G_num (Metric.closedBall (0 : ℂ) r₀⁻¹) := fun u hu => by
      have hden_diff : DifferentiableAt ℂ (fun x => ∏ l ∈ I_in, (1 - w l * x)) u := by fun_prop
      have hnum_diff : DifferentiableAt ℂ (fun x => -(Q_in.eval z) * x ^ (m + I_in.card)) u := by fun_prop
      have heq_f : G_num = fun x => (-(Q_in.eval z) * x ^ (m + I_in.card)) /
          (∏ l ∈ I_in, (1 - w l * x)) / z := by ext x; dsimp only [G_num]; ring
      rw [heq_f]; exact ((hnum_diff.div hden_diff (h_u_prod_ne u hu)).div_const z).differentiableWithinAt
    have h_sphere_eq : ∀ u ∈ Metric.sphere (0 : ℂ) r₀⁻¹,
        u ^ (-2 : ℤ) * ((Q_in.eval z / Q_in.eval u⁻¹) * (u⁻¹) ^ (-(m + 1 : ℤ)) / (u⁻¹ - z)) =
          (u - z⁻¹)⁻¹ • G_num u := fun u hu => by
      have hu_norm : ‖u‖ = r₀⁻¹ := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      have hu_ne0 : u ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hu_norm; exact (inv_pos.mpr hr₀_pos).ne' hu_norm.symm
      have hprod_ne := h_u_prod_ne u (Metric.sphere_subset_closedBall hu)
      have hQin_inv : Q_in.eval u⁻¹ = u ^ (-(I_in.card : ℤ)) * ∏ l ∈ I_in, (1 - w l * u) := by
        rw [hQ_in_eval]
        have hfac : ∀ l ∈ I_in, u⁻¹ - w l = u⁻¹ * (1 - w l * u) := fun l _ => by field_simp [hu_ne0]
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
          zpow_neg, zpow_natCast, inv_pow]
      have huz_ne : u - z⁻¹ ≠ 0 := fun h0 => by
        have h1 : r₀ = ‖z‖ := by
          have := congrArg (fun t : ℂ => ‖t‖⁻¹) (sub_eq_zero.mp h0)
          simpa [hu_norm] using this
        linarith
      have hinv_z : u⁻¹ - z ≠ 0 := fun h0 =>
        huz_ne (sub_eq_zero.mpr (by
          calc u = (u⁻¹)⁻¹ := (inv_inv u).symm
            _ = z⁻¹ := congrArg (·⁻¹) (sub_eq_zero.mp h0)))
      rw [hQin_inv, smul_eq_mul]
      dsimp only [G_num]
      rw [show (u⁻¹) ^ (-(m + 1 : ℤ)) = u ^ (m + 1) by
          rw [zpow_neg, inv_zpow, inv_inv, show (m + 1 : ℤ) = ↑(m + 1) from by push_cast; rfl, zpow_natCast],
        show u ^ (-2 : ℤ) = (u ^ 2)⁻¹ by norm_cast,
        show u ^ (-(I_in.card : ℤ)) = (u ^ I_in.card)⁻¹ by rw [zpow_neg, zpow_natCast]]
      have h1uz : (1 - u * z : ℂ) ≠ 0 := fun h0 => hinv_z (by
        rw [show u⁻¹ - z = (1 - u * z) * u⁻¹ by field_simp [hu_ne0], h0, zero_mul])
      have huz1 : (u * z - 1 : ℂ) ≠ 0 := fun h0 => h1uz (by linear_combination -h0)
      field_simp [hu_ne0, hz_ne0, hprod_ne, huz_ne, hinv_z, h1uz, huz1]
      have hpow_u : u ^ I_in.card * u ^ (m + 1) = u * u ^ (m + I_in.card) := by
        rw [← pow_add, ← pow_succ']; congr 1; ring
      linear_combination (Q_in.eval z * (u * z - 1)) * hpow_u
    have hz_ball : z⁻¹ ∈ Metric.ball (0 : ℂ) r₀⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_inv₀ (by positivity) hr₀_pos).mpr hz_gt
    rw [circleIntegral.integral_congr (inv_nonneg.mpr hr₀_pos.le) h_sphere_eq,
      hG_diff.circleIntegral_sub_inv_smul hz_ball, smul_eq_mul]
    have hGz_inv : G_num z⁻¹ = -(z ^ (-(m + 1 : ℤ))) := by
      dsimp only [G_num]
      have hfac_eq : Q_in.eval z = z ^ I_in.card * ∏ l ∈ I_in, (1 - w l * z⁻¹) := by
        rw [hQ_in_eval]
        rw [Finset.prod_congr rfl fun l _ => show z - w l = z * (1 - w l * z⁻¹) by field_simp [hz_ne0],
          Finset.prod_mul_distrib, Finset.prod_const]
      have hprod_z := h_u_prod_ne z⁻¹ (Metric.ball_subset_closedBall hz_ball)
      rw [hfac_eq, mul_div_cancel_right₀ _ hprod_z, zpow_neg,
        show (m + 1 : ℤ) = ↑(m + 1) from by push_cast; rfl, zpow_natCast, inv_pow]
      have hp : z ^ (m + I_in.card) ≠ 0 := pow_ne_zero _ hz_ne0
      have hp1 : z ^ (m + 1) ≠ 0 := pow_ne_zero _ hz_ne0
      field_simp [hz_ne0, hp, hp1]
      rw [← pow_add, show I_in.card + (m + 1) = m + I_in.card + 1 by ring, pow_succ]
    rw [hGz_inv]
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h2pi_ne]
  have hsum_id : (∑ ν ∈ Finset.range M, a ν * ∑ j : Fin M, (b j : ℂ) * w j ^ (m + 1 + ν)) =
      ∑ j ∈ I_out, (b j : ℂ) := by
    have hrew : (∑ ν ∈ Finset.range M, a ν * ∑ j : Fin M, (b j : ℂ) * w j ^ (m + 1 + ν)) =
        ∑ j : Fin M, (b j : ℂ) * (w j ^ (m + 1) * ∑ ν ∈ Finset.range M, a ν * w j ^ ν) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [pow_add]; ring
    rw [hrew, ← hunion, Finset.sum_union hdisj]
    have hin0 : (∑ j ∈ I_in, (b j : ℂ) * (w j ^ (m + 1) * ∑ ν ∈ Finset.range M, a ν * w j ^ ν)) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hA_eval_in j hj, mul_zero, mul_zero]
    have hout1 : (∑ j ∈ I_out, (b j : ℂ) * (w j ^ (m + 1) * ∑ ν ∈ Finset.range M, a ν * w j ^ ν)) =
        ∑ j ∈ I_out, (b j : ℂ) := Finset.sum_congr rfl fun j hj => by
      have hj_ne0 : w j ≠ 0 := fun h0 => by
        have := (Finset.mem_filter.mp hj).2; rw [h0, norm_zero] at this; linarith
      rw [hA_eval_out j hj, zpow_neg, zpow_add₀ hj_ne0, zpow_natCast, zpow_one, ← pow_succ,
        mul_inv_cancel₀ (pow_ne_zero _ hj_ne0), mul_one]
    rw [hin0, add_zero, hout1]
  have hsum_ge1 : (1 : ℝ) ≤ ‖∑ ν ∈ Finset.range M, a ν * ∑ j : Fin M, (b j : ℂ) * w j ^ (m + 1 + ν)‖ := by
    rw [hsum_id]
    have hreal_eq : (∑ j ∈ I_out, (b j : ℂ)) = ((∑ j ∈ I_out, b j : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal_eq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => hb_nn j)]
    exact hb0.trans (Finset.single_le_sum (fun j _ => hb_nn j) h0_out)
  set S_sup : ℝ := Finset.sup' (Finset.Icc (m + 1) (m + M))
    ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.add_le_add_left hM m⟩⟩
    (fun ν => ‖∑ j : Fin M, (b j : ℂ) * w j ^ ν‖)
  have h_sup_le : (1 : ℝ) ≤ (∑ ν ∈ Finset.range M, ‖a ν‖) * S_sup := calc
    (1 : ℝ) ≤ ‖∑ ν ∈ Finset.range M, a ν * ∑ j : Fin M, (b j : ℂ) * w j ^ (m + 1 + ν)‖ := hsum_ge1
    _ ≤ ∑ ν ∈ Finset.range M, ‖a ν‖ * ‖∑ j : Fin M, (b j : ℂ) * w j ^ (m + 1 + ν)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => (norm_mul _ _).le)
    _ ≤ ∑ ν ∈ Finset.range M, ‖a ν‖ * S_sup := Finset.sum_le_sum fun ν hν =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => ‖∑ j : Fin M, (b j : ℂ) * w j ^ k‖)
          (Finset.mem_Icc.mpr ⟨by linarith, by linarith [Finset.mem_range.mp hν]⟩)) (norm_nonneg _)
    _ = (∑ ν ∈ Finset.range M, ‖a ν‖) * S_sup := (Finset.sum_mul _ _ _).symm
  have ha_sum_le : (∑ ν ∈ Finset.range M, ‖a ν‖) ≤ ((10 * Real.exp 1 * ((m : ℝ) + M)) / M) ^ M := by
    set D_prod : ℝ := 2 * ((1 - R₀) / 4) ^ M
    have hD_pos : 0 < D_prod := by dsimp only [D_prod]; positivity
    have hc_sphere : ∀ ν : ℕ, Continuous (fun θ : ℝ => (H (circleMap 0 r₀ θ)).coeff ν) :=
      fun ν => (hH_coeff_c ν).comp (continuous_circleMap 0 r₀)
    have hint_le : ∀ ν ∈ Finset.range M,
        ‖a ν‖ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r₀ * (‖(H (circleMap 0 r₀ θ)).coeff ν‖ / D_prod * r₀ ^ (-(m + 1 : ℤ))) := fun ν _ => by
      dsimp only [a]
      rw [norm_mul, norm_neg, norm_inv, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold circleIntegral
      refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun θ _ => ?_
      · rw [show (fun θ : ℝ => ‖deriv (circleMap 0 r₀) θ •
            (((H (circleMap 0 r₀ θ)).coeff ν /
              (Q_in.eval (circleMap 0 r₀ θ) * Q_out.eval (circleMap 0 r₀ θ))) *
              (circleMap 0 r₀ θ) ^ (-(m + 1 : ℤ)))‖) =
            fun θ : ℝ => r₀ * ‖((H (circleMap 0 r₀ θ)).coeff ν /
              (Q_in.eval (circleMap 0 r₀ θ) * Q_out.eval (circleMap 0 r₀ θ))) *
              (circleMap 0 r₀ θ) ^ (-(m + 1 : ℤ))‖ from by
          funext θ
          rw [deriv_circleMap, smul_eq_mul, norm_mul, norm_mul, norm_circleMap_zero,
            abs_of_pos hr₀_pos, Complex.norm_I, mul_one]]
        exact (continuous_const.mul ((hH_cont ν).comp_continuous (continuous_circleMap 0 r₀)
          (fun t => circleMap_mem_sphere 0 hr₀_pos.le t)).norm).intervalIntegrable _ _
      · exact (continuous_const.mul (((hc_sphere ν).norm.div_const D_prod).mul continuous_const)).intervalIntegrable _ _
      · rw [deriv_circleMap, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_circleMap_zero,
          abs_of_pos hr₀_pos, Complex.norm_I, mul_one, norm_div, norm_zpow, norm_circleMap_zero,
          abs_of_pos hr₀_pos]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (norm_nonneg _) hD_pos
            (hr₀_gap.trans (hQ_sphere_lb _ (circleMap_mem_sphere 0 hr₀_pos.le θ)))) (by positivity))
          hr₀_pos.le
    have hi_able : ∀ ν ∈ Finset.range M, IntervalIntegrable
        (fun θ => r₀ * (‖(H (circleMap 0 r₀ θ)).coeff ν‖ / D_prod * r₀ ^ (-(m + 1 : ℤ))))
        volume 0 (2 * Real.pi) := fun ν _ =>
      (continuous_const.mul (((hc_sphere ν).norm.div_const D_prod).mul continuous_const)).intervalIntegrable _ _
    have hsum_int : (∑ ν ∈ Finset.range M, ‖a ν‖) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r₀ * ((∑ ν ∈ Finset.range M, ‖(H (circleMap 0 r₀ θ)).coeff ν‖) / D_prod * r₀ ^ (-(m + 1 : ℤ))) := by
      calc ∑ ν ∈ Finset.range M, ‖a ν‖
          ≤ ∑ ν ∈ Finset.range M, (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              r₀ * (‖(H (circleMap 0 r₀ θ)).coeff ν‖ / D_prod * r₀ ^ (-(m + 1 : ℤ))) :=
            Finset.sum_le_sum hint_le
        _ = (2 * Real.pi)⁻¹ * ∑ ν ∈ Finset.range M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
              r₀ * (‖(H (circleMap 0 r₀ θ)).coeff ν‖ / D_prod * r₀ ^ (-(m + 1 : ℤ))) :=
            (Finset.mul_sum _ _ _).symm
        _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ ν ∈ Finset.range M,
              r₀ * (‖(H (circleMap 0 r₀ θ)).coeff ν‖ / D_prod * r₀ ^ (-(m + 1 : ℤ))) := by
            rw [intervalIntegral_sum_range M _ _ _ hi_able]
        _ = _ := by
            congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
            rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
    have hpt_le : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r₀ * ((∑ ν ∈ Finset.range M, ‖(H (circleMap 0 r₀ θ)).coeff ν‖) / D_prod * r₀ ^ (-(m + 1 : ℤ))) ≤
        r₀ ^ (-(m : ℤ)) * ((M : ℝ) * (2 : ℝ) ^ (M - 1)) / D_prod := by
      have hconst_le : ∀ θ : ℝ,
          r₀ * ((∑ ν ∈ Finset.range M, ‖(H (circleMap 0 r₀ θ)).coeff ν‖) / D_prod * r₀ ^ (-(m + 1 : ℤ))) ≤
          r₀ ^ (-(m : ℤ)) * ((M : ℝ) * (2 : ℝ) ^ (M - 1)) / D_prod := fun θ => by
        have hpoly := (sum_range_norm_coeff_le_polyL1 _ M).trans
          (hH_polyL1 _ (circleMap_mem_sphere 0 hr₀_pos.le θ))
        have hr_pow : r₀ * r₀ ^ (-(m + 1 : ℤ)) = r₀ ^ (-(m : ℤ)) := by
          rw [← zpow_one_add₀ hr₀_pos.ne']; congr 1; ring
        calc r₀ * ((∑ ν ∈ Finset.range M, ‖(H (circleMap 0 r₀ θ)).coeff ν‖) / D_prod * r₀ ^ (-(m + 1 : ℤ)))
            = (r₀ * r₀ ^ (-(m + 1 : ℤ))) * (∑ ν ∈ Finset.range M, ‖(H (circleMap 0 r₀ θ)).coeff ν‖) / D_prod := by ring
          _ = r₀ ^ (-(m : ℤ)) * (∑ ν ∈ Finset.range M, ‖(H (circleMap 0 r₀ θ)).coeff ν‖) / D_prod := by rw [hr_pow]
          _ ≤ r₀ ^ (-(m : ℤ)) * ((M : ℝ) * (2 : ℝ) ^ (M - 1)) / D_prod := by gcongr
      have hi_sum : IntervalIntegrable (fun θ =>
          r₀ * ((∑ ν ∈ Finset.range M, ‖(H (circleMap 0 r₀ θ)).coeff ν‖) / D_prod * r₀ ^ (-(m + 1 : ℤ))))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul (((continuous_finset_sum' _ _ fun ν _ => (hc_sphere ν).norm).div_const
          D_prod).mul continuous_const)).intervalIntegrable _ _
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              r₀ * ((∑ ν ∈ Finset.range M, ‖(H (circleMap 0 r₀ θ)).coeff ν‖) / D_prod * r₀ ^ (-(m + 1 : ℤ)))
          ≤ (2 * Real.pi)⁻¹ * ∫ _ in (0 : ℝ)..(2 * Real.pi),
              r₀ ^ (-(m : ℤ)) * ((M : ℝ) * (2 : ℝ) ^ (M - 1)) / D_prod :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
              hi_sum intervalIntegrable_const fun θ _ => hconst_le θ) (by positivity)
        _ = _ := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            field_simp [Real.two_pi_pos.ne']
    have hM_quarter : (M : ℝ) / 4 ≤ (5 / 4 : ℝ) ^ M := nat_div_four_le_five_fourths_pow hM
    have h_alg : r₀ ^ (-(m : ℤ)) * ((M : ℝ) * (2 : ℝ) ^ (M - 1)) / D_prod ≤
        ((10 * Real.exp 1 * ((m : ℝ) + M)) / M) ^ M := by
      have hr₀_m_le : r₀ ^ (-(m : ℤ)) ≤ Real.exp M := by
        rw [zpow_neg, zpow_natCast]
        by_cases hm : m = 0
        · subst hm; simp
        · have hR₀_eq : R₀ = (m : ℝ) / ((m : ℝ) + M) := by simp [R₀, hm]
          have hr₀_ge : (m : ℝ) / ((m : ℝ) + M) ≤ r₀ := hR₀_eq ▸ hr₀_mem.1
          have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
          have hinv_le : r₀⁻¹ ≤ 1 + (M : ℝ) / m := calc
            r₀⁻¹ ≤ ((m : ℝ) / ((m : ℝ) + M))⁻¹ := inv_anti₀ (by positivity) hr₀_ge
            _ = 1 + (M : ℝ) / m := by rw [inv_div]; field_simp [hm_pos.ne']
          have hexp_1 : 1 + (M : ℝ) / m ≤ Real.exp ((M : ℝ) / m) :=
            (Real.add_one_le_exp ((M : ℝ) / m)).trans_eq' (by ring)
          rw [← inv_pow]
          calc (r₀⁻¹) ^ m ≤ (Real.exp ((M : ℝ) / m)) ^ m := pow_le_pow_left₀ (by positivity) (hinv_le.trans hexp_1) m
            _ = Real.exp (m * ((M : ℝ) / m)) := by rw [← Real.exp_natCast_mul]
            _ = Real.exp M := by congr 1; field_simp [hm_pos.ne']
      have h2M : (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ M / 2 := by
        simp only [pow_sub₀ (2 : ℝ) (by norm_num) hM, pow_one, div_eq_mul_inv]
      by_cases hm : m = 0
      · subst hm
        have hD_eq : D_prod = 2 * (1 / 5 : ℝ) ^ M := by dsimp only [D_prod, R₀]; norm_num
        have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        calc r₀ ^ (-(0 : ℕ) : ℤ) * ((M : ℝ) * (2 : ℝ) ^ (M - 1)) / D_prod
            = ((M : ℝ) / 4) * (10 : ℝ) ^ M := by
              rw [Nat.cast_zero, neg_zero, zpow_zero, one_mul, h2M, hD_eq]
              have h210 : (2 : ℝ) ^ M = (1 / 5 : ℝ) ^ M * (10 : ℝ) ^ M := by
                rw [← mul_pow]; norm_num
              field_simp; rw [h210]; ring
          _ ≤ (5 / 4 : ℝ) ^ M * (10 : ℝ) ^ M := mul_le_mul_of_nonneg_right hM_quarter (by positivity)
          _ = (25 / 2 : ℝ) ^ M := by rw [← mul_pow]; norm_num
          _ ≤ (10 * Real.exp 1) ^ M := pow_le_pow_left₀ (by norm_num) (by linarith) M
          _ = ((10 * Real.exp 1 * ((0 : ℕ) + M)) / M) ^ M := by
              rw [Nat.cast_zero, zero_add, mul_div_cancel_right₀ _ (by positivity)]
      · have hD_pos_m : 2 * ((M : ℝ) / (4 * ((m : ℝ) + M))) ^ M ≤ D_prod := by
          have hR₀_eq : R₀ = (m : ℝ) / ((m : ℝ) + M) := by simp [R₀, hm]
          have h1m : (1 - R₀) / 4 = (M : ℝ) / (4 * ((m : ℝ) + M)) := by
            rw [hR₀_eq]; field_simp [show (m : ℝ) + M ≠ 0 by positivity]; ring
          dsimp only [D_prod]; rw [h1m]
        have hexp_M : Real.exp (M : ℝ) = (Real.exp 1) ^ M := by rw [← Real.exp_natCast_mul, mul_one]
        calc r₀ ^ (-(m : ℤ)) * ((M : ℝ) * (2 : ℝ) ^ (M - 1)) / D_prod
            ≤ Real.exp M * ((M : ℝ) * ((2 : ℝ) ^ M / 2)) /
                (2 * ((M : ℝ) / (4 * ((m : ℝ) + M))) ^ M) := by
              rw [h2M]; exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hr₀_m_le (by positivity))
                (by positivity) hD_pos_m
          _ = ((M : ℝ) / 4) * (8 * Real.exp 1 * ((m : ℝ) + M) / M) ^ M := by
              rw [hexp_M]
              have hM_pos : (0 : ℝ) < M := by positivity
              have hmM_pos : (0 : ℝ) < (m : ℝ) + M := by positivity
              simp only [div_pow, mul_pow]
              field_simp [hM_pos.ne', hmM_pos.ne']
              rw [show (8 : ℝ) ^ M = (4 : ℝ) ^ M * (2 : ℝ) ^ M by rw [← mul_pow]; norm_num]
              ring
          _ ≤ (5 / 4 : ℝ) ^ M * (8 * Real.exp 1 * ((m : ℝ) + M) / M) ^ M :=
              mul_le_mul_of_nonneg_right hM_quarter (by positivity)
          _ = ((10 * Real.exp 1 * ((m : ℝ) + M)) / M) ^ M := by rw [← mul_pow]; congr 1; ring
    exact (hsum_int.trans hpt_le).trans h_alg
  have hS_sup_pos : ((M : ℝ) / (10 * Real.exp 1 * ((m : ℝ) + M))) ^ M ≤ S_sup := by
    have hS_pos : 0 < S_sup := by
      by_contra hle
      have := h_sup_le.trans (mul_le_mul_of_nonneg_left (not_lt.mp hle)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      linarith
    have hinv_le : 1 / S_sup ≤ ((10 * Real.exp 1 * ((m : ℝ) + M)) / M) ^ M := by
      rw [div_le_iff₀ hS_pos]
      exact h_sup_le.trans (mul_le_mul_of_nonneg_right ha_sum_le hS_pos.le)
    rw [show ((M : ℝ) / (10 * Real.exp 1 * ((m : ℝ) + M))) ^ M =
        (1 / (((10 * Real.exp 1 * ((m : ℝ) + M)) / M) ^ M)) by rw [one_div, ← inv_pow, inv_div]]
    exact (one_div_le hS_pos (by positivity)).mp hinv_le
  obtain ⟨ν, hν_mem, hν_eq⟩ := Finset.exists_mem_eq_sup'
    ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.add_le_add_left hM m⟩⟩
    (fun ν => ‖∑ j : Fin M, (b j : ℂ) * w j ^ ν‖)
  exact ⟨ν, hν_mem, hν_eq ▸ hS_sup_pos⟩

/-- Scaled Turán Second Main Theorem for arbitrary `z : Fin M → ℂ` with `z j_target ≠ 0`,
    `∀ j, ‖z j‖ ≤ 1`, and `∀ j, 1 ≤ b j` (by normalizing by the maximum modulus `‖z j_max‖ ≤ 1`). -/
public theorem turan_second_main_theorem_scaled {M : ℕ} (hM : 1 ≤ M) (m : ℕ)
    {z : Fin M → ℂ} (j_target : Fin M) (hz_ne0 : z j_target ≠ 0)
    (hz_le1 : ∀ j : Fin M, ‖z j‖ ≤ 1)
    {b : Fin M → ℝ} (hb : ∀ j : Fin M, 1 ≤ b j) :
    ∃ ν ∈ Finset.Icc (m + 1) (m + M),
      ((M : ℝ) / (10 * Real.exp 1 * ((m : ℝ) + M))) ^ M * ‖z j_target‖ ^ (m + M) ≤
        ‖∑ j : Fin M, (b j : ℂ) * z j ^ ν‖ := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨j_max, _, hj_max_eq⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin M => ‖z j‖)
  have hj_le : ∀ j : Fin M, ‖z j‖ ≤ ‖z j_max‖ := fun j => by
    rw [← hj_max_eq]; exact Finset.le_sup' (fun k : Fin M => ‖z k‖) (Finset.mem_univ j)
  have hz_max_pos : 0 < ‖z j_max‖ := (norm_pos_iff.mpr hz_ne0).trans_le (hj_le j_target)
  let σ : Fin M ≃ Fin M := Equiv.swap ⟨0, hM⟩ j_max
  let w : Fin M → ℂ := fun j => z (σ j) / z j_max
  let b' : Fin M → ℝ := fun j => b (σ j)
  have hw0 : ‖w ⟨0, hM⟩‖ = 1 := by
    dsimp only [w, σ]; rw [Equiv.swap_apply_left, norm_div, div_self hz_max_pos.ne']
  have hw_le : ∀ j : Fin M, ‖w j‖ ≤ 1 := fun j => by
    dsimp only [w]; rw [norm_div, div_le_one hz_max_pos]; exact hj_le (σ j)
  obtain ⟨ν, hν_mem, htur⟩ := turan_second_main_theorem_ten_e hM m hw0 hw_le
    (fun j => zero_le_one.trans (hb (σ j))) (hb (σ ⟨0, hM⟩))
  have hsum_eq : (∑ j : Fin M, (b' j : ℂ) * w j ^ ν) =
      (z j_max) ^ (-(ν : ℤ)) * ∑ j : Fin M, (b j : ℂ) * z j ^ ν := by
    have hσ_sum : (∑ j : Fin M, (b (σ j) : ℂ) * (z (σ j) / z j_max) ^ ν) =
        ∑ j : Fin M, (b j : ℂ) * (z j / z j_max) ^ ν :=
      Equiv.sum_comp σ (fun j => (b j : ℂ) * (z j / z j_max) ^ ν)
    dsimp only [b', w]
    rw [hσ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, zpow_neg, zpow_natCast]; ring
  rw [hsum_eq, norm_mul, norm_zpow, zpow_neg, zpow_natCast] at htur
  have hν_le : ν ≤ m + M := (Finset.mem_Icc.mp hν_mem).2
  have hpow_le : ‖z j_target‖ ^ (m + M) ≤ ‖z j_max‖ ^ ν := calc
    ‖z j_target‖ ^ (m + M) ≤ ‖z j_max‖ ^ (m + M) := pow_le_pow_left₀ (norm_nonneg _) (hj_le j_target) _
    _ ≤ ‖z j_max‖ ^ ν := pow_le_pow_of_le_one hz_max_pos.le (hz_le1 j_max) hν_le
  refine ⟨ν, hν_mem, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right htur (pow_nonneg hz_max_pos.le ν)
  have hrhs : (‖z j_max‖ ^ ν)⁻¹ * ‖∑ j : Fin M, (b j : ℂ) * z j ^ ν‖ * ‖z j_max‖ ^ ν =
      ‖∑ j : Fin M, (b j : ℂ) * z j ^ ν‖ := by
    rw [mul_comm (‖z j_max‖ ^ ν)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero ν hz_max_pos.ne'), mul_one]
  exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans (hmul.trans_eq hrhs)

#print axioms turan_second_main_theorem_ten_e
#print axioms turan_second_main_theorem_scaled

end
end ExactFlickerTheorem.RiemannHypothesis.Research.TuranPowerSumAndBorelDensityEngine
