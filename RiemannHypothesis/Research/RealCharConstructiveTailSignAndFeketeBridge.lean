module

public import RiemannHypothesis.Research.RealCharPairedStrip4300AndSiegelEndpointBridge
public import RiemannHypothesis.Research.EstermannSplitAbelEngine
public import RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RealCharConstructiveTailSignAndFeketeBridge

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannSplitAbelEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.RealCharPairedStrip4300AndSiegelEndpointBridge

@[expose] public section

/-! # Real-Character Constructive Tail-Sign (1st/2nd Primitive) & Fekete Mellin Positivity Bridge
Unconditional analytic bridge backing `real_period_certificates.csv`: `PeriodicZeroMeanChar`,
`charStepSum` (`q`-periodicity & `|A_χ(x)| ≤ q`), 1st/2nd-primitive tail signs (`2q^3`, `8q^4`),
Fekete Mellin identity + Möbius positivity, and wiring into `dirichletL_no_real_zero_iff_endpoint_pos_1100`. -/

-- SECTION 1: PERIODIC BALANCED CHARACTERS & STEP-SUM PERIODICITY
/-- Bundle predicate for a `q`-periodic, `[-1, 1]`-bounded, zero-mean integer lift `χZ : ℤ → ℤ`. -/
structure PeriodicZeroMeanChar (q : ℕ) (χZ : ℤ → ℤ) : Prop where
  hq : 1 ≤ q
  periodic : ∀ n : ℤ, χZ (n + (q : ℤ)) = χZ n
  abs_le_one : ∀ n : ℤ, |χZ n| ≤ 1
  sum_period_eq_zero : ∑ a ∈ Finset.Icc 1 q, χZ a = 0
  map_zero : χZ 0 = 0

/-- Step sum `A_χ(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} χZ(n)`. -/
noncomputable def charStepSum (χZ : ℤ → ℤ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (χZ n : ℝ)

theorem periodicZeroMeanChar_of_isRealCharLift {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {χZ : ℤ → ℤ} (hlift : IsRealCharLift q χ χZ) :
    PeriodicZeroMeanChar q χZ := by
  obtain ⟨h0, _, _, _, _, _⟩ := isRealCharLift_props hq2 hlift
  refine ⟨by linarith, fun n => Int.cast_injective (α := ℂ) ?_, fun n => ?_, ?_, h0⟩
  · rw [hlift.1, hlift.1]; push_cast; rw [ZMod.natCast_self, add_zero]
  · rcases hlift.2 n with h | h | h <;> simp [h]
  · refine Int.cast_injective (α := ℂ) ?_; rw [Int.cast_sum, Int.cast_zero]; simp_rw [hlift.1]
    have hbij : ∑ a ∈ Finset.Icc 1 q, χ (a : ZMod q) = ∑ x : ZMod q, χ x := by
      let inv : ZMod q → ℕ := fun x => if x.val = 0 then q else x.val
      refine Finset.sum_nbij' (fun a : ℕ => (a : ZMod q)) inv
        (fun _ _ => Finset.mem_univ _)
        (fun x _ => by
          dsimp only [inv]
          by_cases hx0 : x.val = 0
          · simp only [hx0, ↓reduceIte, Finset.mem_Icc]; exact ⟨by linarith, le_rfl⟩
          · simp only [hx0, ↓reduceIte, Finset.mem_Icc]
            exact ⟨Nat.one_le_iff_ne_zero.mpr hx0, (ZMod.val_lt x).le⟩)
        (fun a ha => by
          dsimp only [inv]
          rcases eq_or_lt_of_le (Finset.mem_Icc.mp ha).2 with rfl | hlt
          · simp
          · have ha0 : a ≠ 0 := by linarith [(Finset.mem_Icc.mp ha).1]
            have hval : ((a : ZMod q).val) = a := ZMod.val_natCast_of_lt hlt
            simp only [hval, ha0, ↓reduceIte])
        (fun x _ => by
          dsimp only [inv]
          by_cases hx0 : x.val = 0
          · simp only [hx0, ↓reduceIte, ZMod.natCast_self]; exact ((ZMod.val_eq_zero x).mp hx0).symm
          · simp only [hx0, ↓reduceIte]; exact ZMod.natCast_zmod_val x)
        (fun _ _ => rfl)
    simp_rw [Int.cast_natCast]; rw [hbij, χ.sum_eq_zero_of_ne_one hχ]

private lemma periodic_sum_range_zero {q : ℕ} {χZ : ℤ → ℤ}
    (hχ : PeriodicZeroMeanChar q χZ) (m : ℤ) : ∑ j ∈ Finset.range q, χZ (m + (j : ℤ)) = 0 := by
  have hbase : ∑ j ∈ Finset.range q, χZ (j : ℤ) = 0 := by
    have h1 : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      exact ⟨fun hk => (eq_or_ne k 0).elim Or.inl fun h0 => Or.inr ⟨Nat.one_le_iff_ne_zero.mpr h0, hk⟩,
        fun h => h.elim (fun h0 => h0 ▸ hχ.hq) fun ⟨_, hk⟩ => hk⟩
    have h2 : Finset.Icc 1 q = insert q (Finset.Ico 1 q) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      exact ⟨fun ⟨hk1, hkq⟩ => (eq_or_lt_of_le hkq).elim Or.inl fun hlt => Or.inr ⟨hk1, hlt⟩,
        fun h => h.elim (fun hq => by subst hq; exact ⟨hχ.hq, le_rfl⟩) fun ⟨hk1, hkq⟩ => ⟨hk1, hkq.le⟩⟩
    have hq0 : χZ (q : ℤ) = 0 := by simpa [hχ.map_zero] using hχ.periodic 0
    have hsub := hχ.sum_period_eq_zero; rw [h2, Finset.sum_insert (by simp), hq0, zero_add] at hsub
    rw [h1, Finset.sum_insert (by simp), Nat.cast_zero, hχ.map_zero, zero_add]; exact hsub
  have hstep : ∀ k : ℤ, ∑ j ∈ Finset.range q, χZ (k + 1 + (j : ℤ)) = ∑ j ∈ Finset.range q, χZ (k + (j : ℤ)) := fun k => by
    have hs1 := Finset.sum_range_succ' (fun j => χZ (k + (j : ℤ))) q; have hs2 := Finset.sum_range_succ (fun j => χZ (k + (j : ℤ))) q
    rw [show ∑ j ∈ Finset.range q, χZ (k + 1 + (j : ℤ)) = ∑ j ∈ Finset.range q, χZ (k + ((j + 1 : ℕ) : ℤ)) from
      Finset.sum_congr rfl fun j _ => by push_cast; ring_nf]
    linarith [hs1, hs2, show χZ (k + ((0 : ℕ) : ℤ)) = χZ (k + (q : ℤ)) by rw [Nat.cast_zero, add_zero, hχ.periodic]]
  have hper_mul : ∀ n : ℤ, ∀ k : ℕ, χZ (n + ((k * q : ℕ) : ℤ)) = χZ n := fun n k => by
    induction k with | zero => simp | succ k ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hχ.periodic, ih]
  have hnat : ∀ n : ℕ, ∑ j ∈ Finset.range q, χZ ((n : ℤ) + (j : ℤ)) = 0 := fun n => by
    induction n with | zero => simpa using hbase | succ n ih => simpa [Nat.cast_add, Nat.cast_one] using (hstep (n : ℤ)).trans ih
  obtain ⟨N, hN⟩ := exists_nat_ge (-m)
  have hnn : 0 ≤ m + ((N * q : ℕ) : ℤ) := by
    have : (N : ℤ) ≤ (N * q : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right N hχ.hq
    linarith
  have hm_eq := hnat (m + ((N * q : ℕ) : ℤ)).toNat; rw [Int.toNat_of_nonneg hnn] at hm_eq
  exact (Finset.sum_congr rfl fun j _ => by rw [add_right_comm, hper_mul]).symm.trans hm_eq

theorem charStepSum_add_period {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ)
    {x : ℝ} (hx : 0 ≤ x) : charStepSum χZ (x + (q : ℝ)) = charStepSum χZ x := by
  unfold charStepSum; rw [Nat.floor_add_natCast hx q]; set m : ℕ := ⌊x⌋₊
  have hpart : Finset.Icc 1 (m + q) = Finset.Icc 1 m ∪ Finset.Ico (m + 1) (m + 1 + q) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    exact ⟨fun ⟨hk1, hkmq⟩ => (le_or_gt k m).elim (fun h => Or.inl ⟨hk1, h⟩) fun h => Or.inr ⟨h, by linarith⟩,
      fun h => h.elim (fun ⟨hk1, h⟩ => ⟨hk1, by linarith⟩) fun ⟨h, _⟩ => ⟨by linarith, by linarith⟩⟩
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ico (m + 1) (m + 1 + q)) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 => by simp only [Finset.mem_Icc] at hk1; simp only [Finset.mem_Ico] at hk2; linarith
  have htail : ∑ n ∈ Finset.Ico (m + 1) (m + 1 + q), (χZ n : ℝ) = 0 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have hcast : ((∑ j ∈ Finset.range q, χZ ((m + 1 : ℤ) + (j : ℤ)) : ℤ) : ℝ) = 0 := by
      rw [periodic_sum_range_zero hχ (m + 1 : ℤ), Int.cast_zero]
    rw [Int.cast_sum] at hcast
    exact (Finset.sum_congr rfl fun j _ => by
      rw [show ((m + 1 + j : ℕ) : ℤ) = (m + 1 : ℤ) + (j : ℤ) by push_cast; ring]).symm.trans hcast
  rw [hpart, Finset.sum_union hdisj, htail, add_zero]

theorem charStepSum_add_mul_period {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    charStepSum χZ (x + ((k * q : ℕ) : ℝ)) = charStepSum χZ x := by
  induction k with | zero => simp | succ k ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, charStepSum_add_period hχ (by positivity), ih]

theorem charStepSum_mul_period {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ) (k : ℕ) : charStepSum χZ ((k * q : ℕ) : ℝ) = 0 := by
  simpa [charStepSum] using charStepSum_add_mul_period hχ k (x := 0) le_rfl

theorem abs_charStepSum_le {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ) (x : ℝ) :
    |charStepSum χZ x| ≤ (q : ℝ) := by
  by_cases hx : x < 0
  · simp [charStepSum, Nat.floor_of_nonpos hx.le]
  · have _hx0 : 0 ≤ x := le_of_not_gt hx
    set n : ℕ := ⌊x⌋₊; set k : ℕ := n / q; set r : ℕ := n % q
    have h2 := charStepSum_add_mul_period hχ k (x := (r : ℝ)) (Nat.cast_nonneg r)
    rw [← Nat.cast_add, show r + k * q = n from by rw [add_comm, mul_comm]; exact Nat.div_add_mod n q] at h2
    rw [show charStepSum χZ x = charStepSum χZ (n : ℝ) from by simp [charStepSum, n], h2]; unfold charStepSum; rw [Nat.floor_natCast]
    calc |∑ j ∈ Finset.Icc 1 r, (χZ j : ℝ)| ≤ ∑ j ∈ Finset.Icc 1 r, |(χZ j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 r, (1 : ℝ) := Finset.sum_le_sum fun j _ => by exact_mod_cast hχ.abs_le_one j
      _ = (r : ℝ) := by simp [Nat.card_Icc]
      _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt n hχ.hq).le

private lemma charStepSum_stronglyMeasurable (χZ : ℤ → ℤ) : StronglyMeasurable (charStepSum χZ) :=
  ((measurable_from_top : Measurable fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (χZ k : ℝ)).comp Nat.measurable_floor).stronglyMeasurable

private lemma charStepSum_continuousWithinAt_Ioi (χZ : ℤ → ℤ) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt (charStepSum χZ) (Set.Ioi x) x := by
  refine (continuousWithinAt_const (b := charStepSum χZ x)).congr_of_eventuallyEq ?_ rfl
  refine Filter.eventually_iff_exists_mem.mpr ⟨Set.Ioo x (((⌊x⌋₊ + 1 : ℕ) : ℝ)),
    Ioo_mem_nhdsGT (by exact_mod_cast Nat.lt_floor_add_one x), fun y hy => ?_⟩
  have hfl : ⌊y⌋₊ = ⌊x⌋₊ := (Nat.floor_eq_iff (hx.trans hy.1.le)).mpr
    ⟨(Nat.floor_le hx).trans hy.1.le, by simpa [Nat.cast_add, Nat.cast_one] using hy.2⟩
  simp [charStepSum, hfl]

private lemma charStepSum_intervalIntegrable {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ) (a b : ℝ) :
    IntervalIntegrable (charStepSum χZ) volume a b := by
  rw [intervalIntegrable_iff]
  exact ((intervalIntegrable_iff (μ := volume) (f := fun _ : ℝ => (q : ℝ)) (a := a) (b := b)).mp
    intervalIntegrable_const).mono' (charStepSum_stronglyMeasurable χZ).aestronglyMeasurable.restrict
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_charStepSum_le hχ x)

private lemma integrableOn_mul_rpow_Ioi {f : ℝ → ℝ} {C T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    (hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi T))) (hbd : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C) :
    IntegrableOn (fun x : ℝ => f x * x ^ (-p - 1)) (Set.Ioi T) := by
  refine ((integrableOn_Ioi_rpow_of_lt (show -p - 1 < -1 by linarith) hT).const_mul C).mono'
    (hmeas.mul ((ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (hT.trans (Set.mem_Ioi.mp hx)).ne').aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hT.trans hx).le _)]
  exact mul_le_mul_of_nonneg_right (hbd x (hT.trans hx).le) (Real.rpow_nonneg (hT.trans hx).le _)

-- SECTION 2: GENERAL PERIODIC ANTIDERIVATIVE & IBP ENGINE

private lemma antideriv_periodic_and_bounded {q : ℕ} (hq : 1 ≤ q) {f : ℝ → ℝ}
    (hint : ∀ a b : ℝ, IntervalIntegrable f volume a b) (hf_per : ∀ x : ℝ, 0 ≤ x → f (x + (q : ℝ)) = f x)
    (C : ℝ) (hC : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C) (μ : ℝ) (hμ : μ = (∫ x in (0 : ℝ)..(q : ℝ), f x) / (q : ℝ)) :
    let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (f t - μ)
    F (q : ℝ) = 0 ∧ (∀ x : ℝ, 0 ≤ x → F (x + (q : ℝ)) = F x) ∧ (∀ m : ℕ, F ((m * q : ℕ) : ℝ) = 0) ∧
    (0 ≤ (q : ℝ) * (C + |μ|) ∧ ∀ x : ℝ, 0 ≤ x → |F x| ≤ (q : ℝ) * (C + |μ|)) ∧
    (∀ {B : ℝ}, (∀ x ∈ Set.Icc (0 : ℝ) (q : ℝ), -B ≤ F x) → ∀ x : ℝ, 0 ≤ x → -B ≤ F x) := by
  dsimp only; let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (f t - μ); have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hint_sub : ∀ a b : ℝ, IntervalIntegrable (fun t => f t - μ) volume a b := fun a b => (hint a b).sub intervalIntegrable_const
  have hFq : F (q : ℝ) = 0 := by
    dsimp only [F]; rw [intervalIntegral.integral_sub (hint 0 q) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hμ, mul_div_cancel₀ _ hq_pos.ne', sub_self]
  have hper : ∀ x : ℝ, 0 ≤ x → F (x + (q : ℝ)) = F x := fun x hx => by
    dsimp only [F]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint_sub 0 x) (hint_sub x (x + q))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_sub 0 q) (hint_sub q (x + q))
    have hshift : ∫ t in (q : ℝ)..(x + (q : ℝ)), (f t - μ) = ∫ t in (0 : ℝ)..x, (f t - μ) := by
      have hq0 : (∫ t in (q : ℝ)..(x + (q : ℝ)), (f t - μ)) =
          ∫ t in (0 + (q : ℝ))..(x + (q : ℝ)), (f t - μ) := by simp only [zero_add]
      rw [hq0, ← intervalIntegral.integral_comp_add_right (fun t => f t - μ) (q : ℝ)]
      exact intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by rw [Set.uIoc_of_le hx] at ht; rw [hf_per t ht.1.le])
    rw [hshift, show ∫ t in (0 : ℝ)..(q : ℝ), (f t - μ) = 0 from hFq, zero_add] at hsplit2; linarith
  have hind : ∀ j : ℕ, ∀ y : ℝ, 0 ≤ y → F (y + ((j * q : ℕ) : ℝ)) = F y := fun j y hy => by
    induction j with | zero => simp | succ j ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hper _ (by positivity), ih]
  have hreduce : ∀ x : ℝ, 0 ≤ x → ∃ r ∈ Set.Icc (0 : ℝ) (q : ℝ), F x = F r := fun x hx => by
    set k : ℕ := ⌊x / (q : ℝ)⌋₊; set r : ℝ := x - ((k * q : ℕ) : ℝ)
    have hkq : ((k * q : ℕ) : ℝ) ≤ x := by rw [Nat.cast_mul, ← le_div_iff₀ hq_pos]; exact Nat.floor_le (div_nonneg hx hq_pos.le)
    have hx_lt : x < ((k * q : ℕ) : ℝ) + (q : ℝ) := by
      have := Nat.lt_floor_add_one (x / (q : ℝ)); rw [div_lt_iff₀ hq_pos, add_mul, one_mul] at this; simpa [k, Nat.cast_mul] using this
    exact ⟨r, ⟨sub_nonneg.mpr hkq, by linarith⟩, by rw [show x = r + ((k * q : ℕ) : ℝ) by dsimp only [r]; ring, hind k r (sub_nonneg.mpr hkq)]⟩
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
  refine ⟨hFq, hper, fun m => by simpa [F] using hind m 0 le_rfl, ⟨mul_nonneg hq_pos.le (by positivity), fun x hx => ?_⟩,
    fun hB x hx => by obtain ⟨r, hr, heq⟩ := hreduce x hx; change F x ≥ _; rw [heq]; exact hB r hr⟩
  obtain ⟨r, ⟨hr0, hrq⟩, heq⟩ := hreduce x hx; change |F x| ≤ _; rw [heq]; dsimp only [F]
  calc |∫ t in (0 : ℝ)..r, (f t - μ)| ≤ ∫ t in (0 : ℝ)..r, |f t - μ| := intervalIntegral.abs_integral_le_integral_abs hr0
    _ ≤ ∫ _t in (0 : ℝ)..r, (C + |μ|) := intervalIntegral.integral_mono_on hr0 (hint_sub 0 r).abs intervalIntegrable_const
        fun t ht => (abs_sub _ _).trans (add_le_add (hC t ht.1) le_rfl)
    _ ≤ (q : ℝ) * (C + |μ|) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; exact mul_le_mul_of_nonneg_right hrq (by positivity)

private lemma tail_ibp_and_lower_bound {f : ℝ → ℝ}
    (hint_f : ∀ a b : ℝ, IntervalIntegrable f volume a b) (hf_sm : StronglyMeasurable f)
    (hf_rc : ∀ x : ℝ, 0 ≤ x → ContinuousWithinAt f (Set.Ioi x) x)
    {μ T C_f C_F p : ℝ} (hT : 0 < T) (hp : 0 < p)
    (hbd_f : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C_f)
    (hFT : (∫ t in (0 : ℝ)..T, (f t - μ)) = 0) (hbd_F : ∀ x : ℝ, 0 ≤ x → |∫ t in (0 : ℝ)..x, (f t - μ)| ≤ C_F) :
    let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (f t - μ)
    IntegrableOn (fun x : ℝ => f x * x ^ (-p - 1)) (Set.Ioi T) ∧ IntegrableOn (fun x : ℝ => F x * x ^ (-p - 2)) (Set.Ioi T) ∧
    (∫ x in Set.Ioi T, f x * x ^ (-p - 1)) = μ * T ^ (-p) / p + (p + 1) * ∫ x in Set.Ioi T, F x * x ^ (-p - 2) ∧
    (∀ B : ℝ, (∀ x : ℝ, 0 ≤ x → -B ≤ F x) → T ^ (-p) * (μ / p - B / T) ≤ ∫ x in Set.Ioi T, f x * x ^ (-p - 1)) := by
  dsimp only; let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (f t - μ)
  have hint_sub : ∀ a b : ℝ, IntervalIntegrable (fun t => f t - μ) volume a b := fun a b => (hint_f a b).sub intervalIntegrable_const
  have hint_A := integrableOn_mul_rpow_Ioi hT hp (hf_sm.aestronglyMeasurable.restrict) hbd_f
  have hint_P := integrableOn_mul_rpow_Ioi hT (by linarith : 0 < p + 1) ((intervalIntegral.continuous_primitive hint_sub 0).continuousOn.aestronglyMeasurable measurableSet_Ioi) hbd_F
  have hint_μ : IntegrableOn (fun x : ℝ => μ * x ^ (-p - 1)) (Set.Ioi T) := (integrableOn_Ioi_rpow_of_lt (show -p - 1 < -1 by linarith) hT).const_mul μ
  have h_ibp_R : ∀ R : ℝ, T ≤ R → (∫ x in T..R, (f x - μ) * x ^ (-p - 1)) = F R * R ^ (-p - 1) + (p + 1) * ∫ x in T..R, F x * x ^ (-p - 2) := fun R hTR => by
    let F₀ : ℝ → ℝ := fun x => ∫ t in T..x, (f t - μ)
    have hF₀_eq : ∀ x : ℝ, F₀ x = F x := fun x => by dsimp only [F₀, F]; rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub 0 T) (hint_sub T x), hFT, zero_add]
    have hF₀_cont : ContinuousOn F₀ (Set.uIcc T R) := (intervalIntegral.continuous_primitive hint_sub T).continuousOn
    have hv_cont : ContinuousOn (fun x : ℝ => x ^ (-p - 1)) (Set.uIcc T R) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx => by rw [Set.uIcc_of_le hTR] at hx; exact Or.inl (lt_of_lt_of_le hT hx.1).ne'
    have hF₀_deriv : ∀ x ∈ Set.Ioo (min T R) (max T R), HasDerivWithinAt F₀ (f x - μ) (Set.Ioi x) x := fun x hx => by
      rw [min_eq_left hTR] at hx
      have hx_pos : 0 ≤ x := hT.le.trans hx.1.le
      exact (intervalIntegral.integral_hasDerivWithinAt_right (hint_sub T x)
        (hf_sm.sub continuous_const.stronglyMeasurable).stronglyMeasurableAtFilter
        ((hf_rc x hx_pos).sub continuousWithinAt_const)).mono Set.Ioi_subset_Ici_self
    have hv_deriv : ∀ x ∈ Set.Ioo (min T R) (max T R), HasDerivWithinAt (fun t : ℝ => t ^ (-p - 1)) ((-p - 1) * x ^ (-p - 2)) (Set.Ioi x) x := fun x hx => by
      rw [min_eq_left hTR] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hT hx.1.le
      convert (Real.hasDerivAt_rpow_const (p := -p - 1) (Or.inl hx_pos.ne')).hasDerivWithinAt using 1; ring
    have hv'_int : IntervalIntegrable (fun x : ℝ => (-p - 1) * x ^ (-p - 2)) volume T R := by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx => ?_))
      rw [Set.uIcc_of_le hTR] at hx; exact Or.inl (lt_of_lt_of_le hT hx.1).ne'
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hF₀_cont hv_cont hF₀_deriv hv_deriv (hint_sub T R) hv'_int
    have h_lhs : (∫ x in T..R, F₀ x * ((-p - 1) * x ^ (-p - 2))) = (-p - 1) * ∫ x in T..R, F x * x ^ (-p - 2) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ => ?_)
      rw [hF₀_eq x]; ring
    rw [h_lhs, hF₀_eq R, show F₀ T = 0 from intervalIntegral.integral_same, zero_mul, sub_zero] at hibp
    have hneg : -(-p - 1) = p + 1 := by ring
    linarith [hibp, show -(-p - 1) * ∫ x in T..R, F x * x ^ (-p - 2) = (p + 1) * ∫ x in T..R, F x * x ^ (-p - 2) by rw [hneg]]
  have hlim_sub : Tendsto (fun R : ℝ => ∫ x in T..R, (f x - μ) * x ^ (-p - 1)) atTop (𝓝 (∫ x in Set.Ioi T, (f x - μ) * x ^ (-p - 1))) :=
    intervalIntegral_tendsto_integral_Ioi T ((hint_A.sub hint_μ).congr_fun (fun _ _ => (sub_mul _ _ _).symm) measurableSet_Ioi) tendsto_id
  have hlim_P : Tendsto (fun R : ℝ => F R * R ^ (-p - 1) + (p + 1) * ∫ x in T..R, F x * x ^ (-p - 2)) atTop (𝓝 (0 + (p + 1) * ∫ x in Set.Ioi T, F x * x ^ (-p - 2))) := by
    refine Tendsto.add (squeeze_zero_norm' ?_ (by simpa only [show -(p + 1) = -p - 1 by ring, mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < p + 1)).const_mul C_F))
      ((tendsto_const_nhds).mul (intervalIntegral_tendsto_integral_Ioi T (by simpa only [show -p - 2 = -(p + 1) - 1 by ring] using hint_P) tendsto_id))
    filter_upwards [eventually_ge_atTop T] with R hR; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_trans hT.le hR) _)]
    exact mul_le_mul_of_nonneg_right (hbd_F R (le_trans hT.le hR)) (Real.rpow_nonneg (le_trans hT.le hR) _)
  have hlim_eq := tendsto_nhds_unique (hlim_sub.congr' (eventually_ge_atTop T |>.mono h_ibp_R)) hlim_P
  have hsub_split : (∫ x in Set.Ioi T, (f x - μ) * x ^ (-p - 1)) = (∫ x in Set.Ioi T, f x * x ^ (-p - 1)) - μ * (T ^ (-p) / p) := by
    rw [show (fun x : ℝ => (f x - μ) * x ^ (-p - 1)) = fun x => f x * x ^ (-p - 1) - μ * x ^ (-p - 1) from funext fun _ => sub_mul _ _ _,
      integral_sub hint_A hint_μ, integral_const_mul, integral_Ioi_rpow_of_lt (show -p - 1 < -1 by linarith) hT, show -p - 1 + 1 = -p by ring]; congr 1; field_simp [hp.ne']
  have h_id : (∫ x in Set.Ioi T, f x * x ^ (-p - 1)) = μ * T ^ (-p) / p + (p + 1) * ∫ x in Set.Ioi T, F x * x ^ (-p - 2) := by
    rw [zero_add, hsub_split] at hlim_eq; linarith [show μ * (T ^ (-p) / p) = μ * T ^ (-p) / p by ring]
  refine ⟨hint_A, by simpa only [show -p - 2 = -(p + 1) - 1 by ring] using hint_P, h_id, fun B hB => ?_⟩
  have hmono : (-B) * (T ^ (-p - 1) / (p + 1)) ≤ ∫ x in Set.Ioi T, F x * x ^ (-p - 2) := by
    rw [← show (∫ x in Set.Ioi T, (-B) * x ^ (-p - 2)) = (-B) * (T ^ (-p - 1) / (p + 1)) by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (show -p - 2 < -1 by linarith) hT,
        show (-p - 2 + 1 : ℝ) = -(p + 1) by ring, neg_div_neg_eq, show -(p + 1) = -p - 1 by ring]]
    exact setIntegral_mono_on ((integrableOn_Ioi_rpow_of_lt (show -p - 2 < -1 by linarith) hT).const_mul (-B))
      (by simpa only [show -p - 2 = -(p + 1) - 1 by ring] using hint_P) measurableSet_Ioi fun x hx => mul_le_mul_of_nonneg_right (hB x (hT.le.trans hx.le)) (Real.rpow_nonneg (hT.le.trans hx.le) _)
  have hmul_lb : -B * T ^ (-p - 1) ≤ (p + 1) * ∫ x in Set.Ioi T, F x * x ^ (-p - 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmono (by linarith))
    have hp1 : p + 1 ≠ 0 := by linarith
    rw [mul_left_comm (p + 1) (-B), ← mul_div_assoc, mul_div_cancel_left₀ _ hp1]
  rw [h_id, show T ^ (-p - 1) = T ^ (-p) / T from by rw [sub_eq_add_neg, Real.rpow_add hT, Real.rpow_neg_one, ← div_eq_mul_inv]] at *
  linarith [show T ^ (-p) * (μ / p - B / T) = μ * T ^ (-p) / p + (-B * (T ^ (-p) / T)) by ring]

-- SECTION 3: FIRST-PRIMITIVE (`2q^3`) & SECOND-PRIMITIVE (`8q^4`) TAIL SIGNS

private lemma sum_range_mul_charStepSum (q : ℕ) (χZ : ℤ → ℤ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range q, g k * (∑ a ∈ Finset.Icc 1 k, (χZ a : ℝ)) =
      ∑ a ∈ Finset.Icc 1 q, (∑ k ∈ Finset.Ico a q, g k) * (χZ a : ℝ) := by
  have hrw : ∑ k ∈ Finset.range q, g k * (∑ a ∈ Finset.Icc 1 k, (χZ a : ℝ)) =
      ∑ k ∈ Finset.range q, ∑ a ∈ Finset.Icc 1 q, if a ≤ k then g k * (χZ a : ℝ) else 0 :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mul_sum, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp only [Finset.mem_Icc, Finset.mem_filter]; exact ⟨fun h => ⟨⟨h.1, h.2.trans (Finset.mem_range.mp hk).le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [hrw, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, Finset.sum_mul]; refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto

/-- Exact mean of `charStepSum` over one period `[0, q]`. -/
theorem charStepSum_period_integral_eq {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ) :
    (∫ x in (0 : ℝ)..(q : ℝ), charStepSum χZ x) = -∑ a ∈ Finset.Icc 1 q, (a : ℝ) * (χZ a : ℝ) := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := charStepSum χZ)
    (a := fun k : ℕ => (k : ℝ)) (n := q) fun k _ => charStepSum_intervalIntegrable hχ _ _
  have hunit : ∀ k : ℕ, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), charStepSum χZ x = 1 * ∑ n ∈ Finset.Icc 1 k, (χZ n : ℝ) := fun k => by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by exact_mod_cast Nat.le_succ k)
      (g := fun _ => ∑ n ∈ Finset.Icc 1 k, (χZ n : ℝ)) fun x hx => by
        simp [charStepSum, (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hx.1.le)).mpr ⟨hx.1.le, by exact_mod_cast hx.2⟩]]
    simp [Nat.cast_add, Nat.cast_one]
  have hzeroR : ∑ n ∈ Finset.Icc 1 q, (χZ n : ℝ) = 0 := by
    simpa only [Int.cast_sum, Int.cast_zero] using congrArg (Int.cast (R := ℝ)) hχ.sum_period_eq_zero
  rw [Nat.cast_zero] at hsum; rw [← hsum]; simp_rw [hunit]; rw [sum_range_mul_charStepSum]
  simp_rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [show ∑ a ∈ Finset.Icc 1 q, ((q - a : ℕ) : ℝ) * (χZ a : ℝ) =
      ∑ a ∈ Finset.Icc 1 q, ((q : ℝ) - (a : ℝ)) * (χZ a : ℝ) from
    Finset.sum_congr rfl fun a ha => by rw [Nat.cast_sub (Finset.mem_Icc.mp ha).2]]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzeroR, mul_zero, zero_sub]

/-- First-primitive antiderivative `P₁(x) = ∫_0^x (A_χ(t) - μ) dt`. -/
noncomputable def firstPrimAntideriv (χZ : ℤ → ℤ) (μ x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (charStepSum χZ t - μ)
/-- Balanced first-primitive antiderivative (`μ = 0`). -/
noncomputable def firstPrimZero (χZ : ℤ → ℤ) (x : ℝ) : ℝ := firstPrimAntideriv χZ 0 x
/-- Second-primitive antiderivative `P₂(x) = ∫_0^x (P₁(t) - ν) dt`. -/
noncomputable def secondPrimAntideriv (χZ : ℤ → ℤ) (ν x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (firstPrimZero χZ t - ν)

theorem firstPrimAntideriv_periodic_and_bounded {q : ℕ} {χZ : ℤ → ℤ}
    (hχ : PeriodicZeroMeanChar q χZ) (μ : ℝ) (hμ : μ = (∫ x in (0 : ℝ)..(q : ℝ), charStepSum χZ x) / (q : ℝ)) :
    firstPrimAntideriv χZ μ (q : ℝ) = 0 ∧ (∀ x : ℝ, 0 ≤ x → firstPrimAntideriv χZ μ (x + (q : ℝ)) = firstPrimAntideriv χZ μ x) ∧
    (∀ m : ℕ, firstPrimAntideriv χZ μ ((m * q : ℕ) : ℝ) = 0) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |firstPrimAntideriv χZ μ x| ≤ C) :=
  let h := antideriv_periodic_and_bounded hχ.hq (charStepSum_intervalIntegrable hχ)
    (fun _ hx => charStepSum_add_period hχ hx) (q : ℝ) (fun x _ => abs_charStepSum_le hχ x) μ hμ
  ⟨h.1, h.2.1, h.2.2.1, _, h.2.2.2.1⟩

/-- **First-Primitive Tail Lower Bound:** `T ^ (-s) * (μ / s - B / T) ≤ ∫_{x > T} A_χ(x) x^{-s-1} dx`. -/
theorem charFirstPrimitive_tail_lower_bound {q : ℕ} {χZ : ℤ → ℤ}
    (hχ : PeriodicZeroMeanChar q χZ) (μ : ℝ) (hμ : μ = (∫ x in (0 : ℝ)..(q : ℝ), charStepSum χZ x) / (q : ℝ))
    {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : ∀ x ∈ Set.Icc (0 : ℝ) (q : ℝ), -B ≤ firstPrimAntideriv χZ μ x)
    {s : ℝ} (hs0 : 0 < s) (_hs1 : s ≤ 1) :
    let T : ℝ := ((m * q : ℕ) : ℝ)
    T ^ (-s) * (μ / s - B / T) ≤ ∫ x in Set.Ioi T, charStepSum χZ x * x ^ (-s - 1) := by
  dsimp only; set T : ℝ := ((m * q : ℕ) : ℝ)
  have hP := antideriv_periodic_and_bounded hχ.hq (charStepSum_intervalIntegrable hχ)
    (fun _ hx => charStepSum_add_period hχ hx) (q : ℝ) (fun x _ => abs_charStepSum_le hχ x) μ hμ
  exact (tail_ibp_and_lower_bound (charStepSum_intervalIntegrable hχ) (charStepSum_stronglyMeasurable χZ)
    (fun _ hx => charStepSum_continuousWithinAt_Ioi χZ hx) (by exact_mod_cast Nat.mul_pos hm hχ.hq) hs0
    (fun x _ => abs_charStepSum_le hχ x) (hP.2.2.1 m) hP.2.2.2.1.2).2.2.2 B (hP.2.2.2.2 hB)

/-- **Universal First-Primitive Cutoff `T = 2 q^3`:** `0 ≤ ∫_{x > 2 q^3} A_χ(x) x^{-s-1} dx` (`s ∈ (0, 1]`). -/
theorem charFirstPrimitive_universal_cutoff_2q3 {q : ℕ} {χZ : ℤ → ℤ}
    (hχ : PeriodicZeroMeanChar q χZ) (μ : ℝ) (hμ : μ = (∫ x in (0 : ℝ)..(q : ℝ), charStepSum χZ x) / (q : ℝ))
    (_hμ_pos : 0 < μ) (hμ_lb : 1 / (q : ℝ) ≤ μ) {B : ℝ}
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) (q : ℝ), -B ≤ firstPrimAntideriv χZ μ x)
    (hB_le : B ≤ 2 * (q : ℝ) ^ 2) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    0 ≤ ∫ x in Set.Ioi ((2 * q ^ 3 : ℕ) : ℝ), charStepSum χZ x * x ^ (-s - 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hχ.hq
  have hlb := charFirstPrimitive_tail_lower_bound hχ μ hμ (m := 2 * q ^ 2) (by nlinarith [hχ.hq]) hB hs0 hs1
  rw [show ((2 * q ^ 2) * q : ℕ) = 2 * q ^ 3 by ring] at hlb
  set T : ℝ := ((2 * q ^ 3 : ℕ) : ℝ); have hT_eq : T = 2 * (q : ℝ) ^ 3 := by dsimp only [T]; push_cast; ring
  have h1 : 1 / (q : ℝ) ≤ μ / s := hμ_lb.trans ((le_div_iff₀ hs0).mpr (by nlinarith [show (0 : ℝ) < μ from lt_of_lt_of_le (div_pos one_pos hq_pos) hμ_lb]))
  have h2 : B / T ≤ 1 / (q : ℝ) := by
    rw [hT_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hq_pos 2]
  exact le_trans (mul_nonneg (Real.rpow_pos_of_pos (by rw [hT_eq]; positivity) _).le (by linarith)) hlb

theorem firstPrimZero_period_integral_eq {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ) :
    (∫ t in (0 : ℝ)..(q : ℝ), firstPrimZero χZ t) =
      (∑ a ∈ Finset.Icc 1 q, (((q : ℤ) - (a : ℤ) : ℤ) : ℝ) ^ 2 * (χZ a : ℝ)) / 2 := by
  have hint_sub0 : ∀ a b : ℝ, IntervalIntegrable (fun t => charStepSum χZ t - 0) volume a b :=
    fun a b => (charStepSum_intervalIntegrable hχ a b).sub intervalIntegrable_const
  have hF_cont : ContinuousOn (firstPrimZero χZ) (Set.uIcc (0 : ℝ) (q : ℝ)) :=
    (intervalIntegral.continuous_primitive hint_sub0 0).continuousOn
  have hv_cont : ContinuousOn (fun t : ℝ => t - (q : ℝ)) (Set.uIcc (0 : ℝ) (q : ℝ)) :=
    (continuous_id.sub continuous_const).continuousOn
  have hF_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) (q : ℝ)) (max (0 : ℝ) (q : ℝ)),
      HasDerivWithinAt (firstPrimZero χZ) (charStepSum χZ t) (Set.Ioi t) t := fun t ht => by
    rw [min_eq_left (by exact_mod_cast Nat.zero_le q)] at ht
    have hsm : StronglyMeasurableAtFilter (fun x => charStepSum χZ x - (0 : ℝ)) (𝓝[Set.Ioi t] t) :=
      ((charStepSum_stronglyMeasurable χZ).sub continuous_const.stronglyMeasurable).stronglyMeasurableAtFilter
    have hrc : ContinuousWithinAt (fun x => charStepSum χZ x - (0 : ℝ)) (Set.Ioi t) t :=
      (charStepSum_continuousWithinAt_Ioi χZ ht.1.le).sub continuousWithinAt_const
    have hd := (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici t) (t := Set.Ioi t)
      (hint_sub0 0 t) hsm hrc).mono Set.Ioi_subset_Ici_self
    convert hd using 1
    · ext u; simp [firstPrimZero, firstPrimAntideriv]
    · simp only [sub_zero]
  have hv_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) (q : ℝ)) (max (0 : ℝ) (q : ℝ)),
      HasDerivWithinAt (fun x : ℝ => x - (q : ℝ)) 1 (Set.Ioi t) t :=
    fun t _ => ((hasDerivAt_id t).sub_const (q : ℝ)).hasDerivWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hF_cont hv_cont hF_deriv hv_deriv (charStepSum_intervalIntegrable hχ 0 q) intervalIntegrable_const
  simp_rw [mul_one] at hibp
  have hibp' : (∫ t in (0 : ℝ)..(q : ℝ), firstPrimZero χZ t) =
      ∫ t in (0 : ℝ)..(q : ℝ), ((q : ℝ) - t) * charStepSum χZ t := by
    have h0 : firstPrimZero χZ 0 = 0 := by simp [firstPrimZero, firstPrimAntideriv]
    rw [sub_self, mul_zero, h0, zero_mul, sub_self, zero_sub] at hibp
    rw [hibp, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ => by ring)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ((q : ℝ) - t) * charStepSum χZ t)
    (a := fun k : ℕ => (k : ℝ)) (n := q) fun k _ =>
      (charStepSum_intervalIntegrable hχ _ _).continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  let w : ℕ → ℝ := fun k => (((q : ℝ) - (k : ℝ)) ^ 2 - ((q : ℝ) - (k : ℝ) - 1) ^ 2) / 2
  have hunit : ∀ k : ℕ, (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((q : ℝ) - t) * charStepSum χZ t) = w k * ∑ a ∈ Finset.Icc 1 k, (χZ a : ℝ) := fun k => by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by exact_mod_cast Nat.le_succ k)
      (g := fun t => ((q : ℝ) - t) * ∑ a ∈ Finset.Icc 1 k, (χZ a : ℝ)) fun t ht => by
        have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht.1.le)).mpr
          ⟨ht.1.le, by simpa [Nat.cast_add, Nat.cast_one] using ht.2⟩
        simp [charStepSum, hfl],
      intervalIntegral.integral_mul_const]
    congr 1
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -(((q : ℝ) - t) ^ 2 / 2))
      (f' := fun t : ℝ => (q : ℝ) - t) (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
      (fun t _ => (((((hasDerivAt_id t).const_sub (q : ℝ)).pow 2).div_const 2).neg).congr_deriv (by simp only [id_eq]; ring))
      ((by fun_prop : Continuous fun t : ℝ => (q : ℝ) - t).intervalIntegrable _ _)
    dsimp only [w]; rw [hval, Nat.cast_add, Nat.cast_one]; ring
  rw [hibp']
  rw [Nat.cast_zero] at hsum; rw [← hsum]; simp_rw [hunit]; rw [sum_range_mul_charStepSum]
  have htel_div : ∀ a ∈ Finset.Icc 1 q, (∑ k ∈ Finset.Ico a q, w k) * (χZ a : ℝ) = (((q : ℤ) - (a : ℤ) : ℤ) : ℝ) ^ 2 * (χZ a : ℝ) / 2 := fun a ha => by
    have htel : ∑ k ∈ Finset.Ico a q, (((q : ℝ) - (k : ℝ)) ^ 2 - ((q : ℝ) - (k : ℝ) - 1) ^ 2) = ((q : ℝ) - (a : ℝ)) ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hcon : ∀ j ∈ Finset.range (q - a), ((q : ℝ) - ((a + j : ℕ) : ℝ)) ^ 2 - ((q : ℝ) - ((a + j : ℕ) : ℝ) - 1) ^ 2 =
          ((q : ℝ) - (a : ℝ) - (j : ℝ)) ^ 2 - ((q : ℝ) - (a : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ 2 := fun j _ => by push_cast; ring_nf
      rw [Finset.sum_congr rfl hcon, Finset.sum_range_sub' (fun j => ((q : ℝ) - (a : ℝ) - (j : ℝ)) ^ 2) (q - a), Nat.cast_sub (Finset.mem_Icc.mp ha).2]; simp
    have hw : ∑ k ∈ Finset.Ico a q, w k = ((q : ℝ) - (a : ℝ)) ^ 2 / 2 := by
      dsimp only [w]; rw [← Finset.sum_div, htel]
    rw [hw, show (((q : ℤ) - (a : ℤ) : ℤ) : ℝ) = (q : ℝ) - (a : ℝ) by push_cast; rfl]; ring
  rw [Finset.sum_congr rfl htel_div, ← Finset.sum_div]

theorem secondPrimAntideriv_periodic_and_bounded {q : ℕ} {χZ : ℤ → ℤ}
    (hχ : PeriodicZeroMeanChar q χZ) (hμ0 : ∫ x in (0 : ℝ)..(q : ℝ), charStepSum χZ x = 0)
    (ν : ℝ) (hν : ν = (∫ t in (0 : ℝ)..(q : ℝ), firstPrimZero χZ t) / (q : ℝ)) :
    secondPrimAntideriv χZ ν (q : ℝ) = 0 ∧ (∀ x : ℝ, 0 ≤ x → secondPrimAntideriv χZ ν (x + (q : ℝ)) = secondPrimAntideriv χZ ν x) ∧
    (∀ m : ℕ, secondPrimAntideriv χZ ν ((m * q : ℕ) : ℝ) = 0) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |secondPrimAntideriv χZ ν x| ≤ C) := by
  have hP1 := firstPrimAntideriv_periodic_and_bounded hχ 0 (by rw [hμ0, zero_div]); obtain ⟨C1, _, hbd1⟩ := hP1.2.2.2
  have hP1_cont : Continuous (firstPrimZero χZ) := intervalIntegral.continuous_primitive (fun a b => (charStepSum_intervalIntegrable hχ a b).sub intervalIntegrable_const) 0
  have h := antideriv_periodic_and_bounded hχ.hq (fun a b => hP1_cont.intervalIntegrable a b) hP1.2.1 C1 hbd1 ν hν
  exact ⟨h.1, h.2.1, h.2.2.1, _, h.2.2.2.1⟩

/-- **Second-Primitive Tail Lower Bound (`μ = 0`):** `T ^ (-s - 1) * (ν - (s + 1) * B' / T) ≤ ∫_{x > T} A_χ(x) x^{-s-1} dx`. -/
theorem charSecondPrimitive_tail_lower_bound {q : ℕ} {χZ : ℤ → ℤ}
    (hχ : PeriodicZeroMeanChar q χZ) (hμ0 : ∫ x in (0 : ℝ)..(q : ℝ), charStepSum χZ x = 0)
    (ν : ℝ) (hν : ν = (∫ t in (0 : ℝ)..(q : ℝ), firstPrimZero χZ t) / (q : ℝ))
    {m : ℕ} (hm : 1 ≤ m) {B' : ℝ} (hB' : ∀ x ∈ Set.Icc (0 : ℝ) (q : ℝ), -B' ≤ secondPrimAntideriv χZ ν x)
    {s : ℝ} (hs0 : 0 < s) (_hs1 : s ≤ 1) :
    let T : ℝ := ((m * q : ℕ) : ℝ)
    T ^ (-s - 1) * (ν - (s + 1) * B' / T) ≤ ∫ x in Set.Ioi T, charStepSum χZ x * x ^ (-s - 1) := by
  dsimp only; set T : ℝ := ((m * q : ℕ) : ℝ); have hT : 0 < T := by dsimp only [T]; exact_mod_cast Nat.mul_pos hm hχ.hq
  have hP1 := antideriv_periodic_and_bounded hχ.hq (charStepSum_intervalIntegrable hχ)
    (fun _ hx => charStepSum_add_period hχ hx) (q : ℝ) (fun x _ => abs_charStepSum_le hχ x) 0 (by rw [hμ0, zero_div])
  have hibp1 := tail_ibp_and_lower_bound (charStepSum_intervalIntegrable hχ) (charStepSum_stronglyMeasurable χZ)
    (fun _ hx => charStepSum_continuousWithinAt_Ioi χZ hx) hT hs0
    (fun x _ => abs_charStepSum_le hχ x) (hP1.2.2.1 m) hP1.2.2.2.1.2
  have hP1_cont : Continuous (firstPrimZero χZ) := intervalIntegral.continuous_primitive (fun a b => (charStepSum_intervalIntegrable hχ a b).sub intervalIntegrable_const) 0
  have hP2 := antideriv_periodic_and_bounded hχ.hq (fun a b => hP1_cont.intervalIntegrable a b) hP1.2.1 ((q : ℝ) * ((q : ℝ) + |0|)) hP1.2.2.2.1.2 ν hν
  have h2_lb := (tail_ibp_and_lower_bound (fun a b => hP1_cont.intervalIntegrable a b) hP1_cont.stronglyMeasurable
    (fun _ _ => hP1_cont.continuousAt.continuousWithinAt)
    hT (by linarith : 0 < s + 1)
    hP1.2.2.2.1.2 (hP2.2.2.1 m) hP2.2.2.2.1.2).2.2.2 B' (hP2.2.2.2.2 hB')
  rw [hibp1.2.2.1, zero_mul, zero_div, zero_add]
  rw [show (∫ x in Set.Ioi T, firstPrimZero χZ x * x ^ (-(s + 1) - 1)) = ∫ x in Set.Ioi T, firstPrimZero χZ x * x ^ (-s - 2) from
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by congr 2; ring, show -(s + 1) = -s - 1 by ring] at h2_lb
  calc T ^ (-s - 1) * (ν - (s + 1) * B' / T) = (s + 1) * (T ^ (-s - 1) * (ν / (s + 1) - B' / T)) := by
        have hs1_ne : s + 1 ≠ 0 := by linarith
        field_simp [hs1_ne]
    _ ≤ (s + 1) * ∫ x in Set.Ioi T, firstPrimZero χZ x * x ^ (-s - 2) := mul_le_mul_of_nonneg_left h2_lb (by linarith)

/-- **Universal Second-Primitive Cutoff `T = 8 q^4` (`μ = 0`):** `0 ≤ ∫_{x > 8 q^4} A_χ(x) x^{-s-1} dx` (`s ∈ (0, 1]`). -/
theorem charSecondPrimitive_universal_cutoff_8q4 {q : ℕ} {χZ : ℤ → ℤ}
    (hχ : PeriodicZeroMeanChar q χZ) (hμ0 : ∫ x in (0 : ℝ)..(q : ℝ), charStepSum χZ x = 0)
    (ν : ℝ) (hν : ν = (∫ t in (0 : ℝ)..(q : ℝ), firstPrimZero χZ t) / (q : ℝ)) (hν_lb : 1 / (2 * (q : ℝ)) ≤ ν) {B' : ℝ}
    (hB' : ∀ x ∈ Set.Icc (0 : ℝ) (q : ℝ), -B' ≤ secondPrimAntideriv χZ ν x) (hB'_le : B' ≤ 2 * (q : ℝ) ^ 3) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    0 ≤ ∫ x in Set.Ioi ((8 * q ^ 4 : ℕ) : ℝ), charStepSum χZ x * x ^ (-s - 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hχ.hq
  have hm_ge : 1 ≤ 8 * q ^ 3 := Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) (pow_pos hχ.hq 3))
  have hlb := charSecondPrimitive_tail_lower_bound hχ hμ0 ν hν (m := 8 * q ^ 3) hm_ge hB' hs0 hs1
  rw [show ((8 * q ^ 3) * q : ℕ) = 8 * q ^ 4 by ring] at hlb
  set T : ℝ := ((8 * q ^ 4 : ℕ) : ℝ); have hT_eq : T = 8 * (q : ℝ) ^ 4 := by dsimp only [T]; push_cast; ring
  have hB'_nn : 0 ≤ B' := by nlinarith [hB' 0 ⟨le_rfl, hq_pos.le⟩, show secondPrimAntideriv χZ ν 0 = 0 by simp [secondPrimAntideriv]]
  have h2 : (s + 1) * B' / T ≤ 1 / (2 * (q : ℝ)) := by
    rw [hT_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (s + 1) * B' ≤ 2 * (2 * (q : ℝ) ^ 3) := mul_le_mul (by linarith) hB'_le hB'_nn (by norm_num)
    nlinarith [pow_pos hq_pos 3]
  exact le_trans (mul_nonneg (Real.rpow_pos_of_pos (by rw [hT_eq]; positivity) _).le (by linarith)) hlb

-- SECTION 4: FEKETE MELLIN POLYNOMIAL POSITIVITY THEOREM

/-- Fekete polynomial `P_χ(X) = ∑_{a=1}^q χZ(a) X^{a-1}`. -/
noncomputable def feketePoly (q : ℕ) (χZ : ℤ → ℤ) : Polynomial ℝ := ∑ a ∈ Finset.Icc 1 q, Polynomial.C (χZ a : ℝ) * Polynomial.X ^ (a - 1)
/-- Mellin kernel `e^{-u} P_χ(e^{-u}) / (1 - e^{-q u})` on `(0, ∞)`. -/
noncomputable def feketeMellinKernel (q : ℕ) (χZ : ℤ → ℤ) (u : ℝ) : ℝ :=
  Real.exp (-u) * (feketePoly q χZ).eval (Real.exp (-u)) / (1 - Real.exp (-(q : ℝ) * u))

private lemma feketeMellinKernel_cont_and_bd {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ContinuousOn (feketeMellinKernel q χZ) (Set.Ioi (0 : ℝ)) ∧ (∀ u : ℝ, 0 < u → |feketeMellinKernel q χZ u| ≤ M₀ * Real.exp (-u)) := by
  have hroot : (feketePoly q χZ).eval 1 = 0 := by
    unfold feketePoly
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    simpa only [Int.cast_sum, Int.cast_zero] using congrArg (Int.cast (R := ℝ)) hχ.sum_period_eq_zero
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot; let Q₀ : Polynomial ℝ := -Q₁
  have hfac : feketePoly q χZ = (1 - Polynomial.X) * Q₀ := by
    rw [hQ₁]; dsimp only [Q₀]; rw [Polynomial.C_1]; ring
  let M₀ : ℝ := ∑ j ∈ Finset.range (Q₀.natDegree + 1), |Q₀.coeff j|
  have hform : ∀ u : ℝ, 0 < u → feketeMellinKernel q χZ u = Real.exp (-u) * Q₀.eval (Real.exp (-u)) / ∑ k ∈ Finset.range q, (Real.exp (-u)) ^ k := fun u hu => by
    unfold feketeMellinKernel; set r : ℝ := Real.exp (-u)
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hden : 1 - Real.exp (-(q : ℝ) * u) = (∑ k ∈ Finset.range q, r ^ k) * (1 - r) := by
      rw [geom_sum_mul_neg r q, show -(q : ℝ) * u = (q : ℝ) * (-u) by ring, Real.exp_natCast_mul]
    rw [hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, hden]
    have hsum_pos : 0 < ∑ k ∈ Finset.range q, r ^ k := Finset.sum_pos (fun k _ => pow_pos (Real.exp_pos _) k) ⟨0, Finset.mem_range.mpr hχ.hq⟩
    field_simp [(sub_pos.mpr hr_lt).ne', hsum_pos.ne']
  refine ⟨M₀, Finset.sum_nonneg fun _ _ => abs_nonneg _, ContinuousOn.congr (ContinuousOn.div
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul (Q₀.continuous.continuousOn.comp (Real.continuous_exp.comp continuous_neg).continuousOn (mapsTo_univ _ _)))
    (by fun_prop : ContinuousOn (fun u : ℝ => ∑ k ∈ Finset.range q, (Real.exp (-u)) ^ k) (Set.Ioi 0))
    fun u _ => (Finset.sum_pos (fun k _ => pow_pos (Real.exp_pos _) k) ⟨0, Finset.mem_range.mpr hχ.hq⟩).ne') hform, fun u hu => ?_⟩
  rw [hform u hu, abs_div]
  have hsum_ge1 : 1 ≤ ∑ k ∈ Finset.range q, (Real.exp (-u)) ^ k := by
    have hsplit := Finset.add_sum_erase (Finset.range q) (fun k => (Real.exp (-u)) ^ k) (Finset.mem_range.mpr hχ.hq)
    rw [pow_zero] at hsplit
    linarith [Finset.sum_nonneg (s := (Finset.range q).erase 0) (f := fun k => (Real.exp (-u)) ^ k) fun k _ => pow_nonneg (Real.exp_pos (-u)).le k]
  have hQ_bd : |Q₀.eval (Real.exp (-u))| ≤ M₀ := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self Q₀.natDegree)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)))
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (zero_lt_one.trans_le hsum_ge1)]
  exact (div_le_self (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hsum_ge1).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hQ_bd (Real.exp_pos _).le)

private lemma feketeMellin_real_int {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun u : ℝ => u ^ (s - 1) * feketeMellinKernel q χZ u) (Set.Ioi 0) ∧ IntegrableOn (fun u : ℝ => u ^ (s - 1) * feketeMellinKernel q χZ u) (Set.Ioi 0) := by
  obtain ⟨M₀, _, hK_cont, hbd⟩ := feketeMellinKernel_cont_and_bd hχ
  have hcont := ((continuousOn_id (s := Set.Ioi (0 : ℝ))).rpow_const (p := s - 1) fun u hu => Or.inl (Set.mem_Ioi.mp hu).ne').mul hK_cont
  refine ⟨hcont, ((Real.GammaIntegral_convergent hs).const_mul M₀).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.le _)]; exact (mul_le_mul_of_nonneg_left (hbd u hu) (Real.rpow_nonneg hu.le _)).trans_eq (by ring)

private lemma feketeMellinC_analyticOnNhd {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * (feketeMellinKernel q χZ u : ℂ)) {z : ℂ | 0 < z.re} := by
  obtain ⟨M₀, _, hK_cont, hbd⟩ := feketeMellinKernel_cont_and_bd hχ
  have hint_z : ∀ {z : ℂ}, 0 < z.re → IntegrableOn (fun u : ℝ => (u : ℂ) ^ (z - 1) * (feketeMellinKernel q χZ u : ℂ)) (Set.Ioi 0) := fun {z} hz => by
    have hcont := (continuousOn_of_forall_continuousAt fun u hu =>
      Complex.continuousAt_ofReal_cpow_const u (z - 1) (Or.inr (Set.mem_Ioi.mp hu).ne')).mul (Complex.continuous_ofReal.continuousOn.comp hK_cont (mapsTo_univ _ _))
    refine ((Real.GammaIntegral_convergent hz).const_mul M₀).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.one_re, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hbd u hu) (Real.rpow_nonneg hu.le _)).trans_eq (by ring)
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => ?_) (isOpen_lt continuous_const Complex.continuous_re)
  set r₀ : ℝ := min (z₀.re / 2) (1 / 2); have hr₀ : 0 < r₀ := lt_min (half_pos hz₀) (by norm_num)
  set δ : ℝ := z₀.re - r₀; set Z : ℝ := z₀.re + r₀; have hδ : 0 < δ := by dsimp only [δ]; linarith [min_le_left (z₀.re / 2) (1 / 2 : ℝ)]
  let F : ℂ → ℝ → ℂ := fun z u => (u : ℂ) ^ (z - 1) * (feketeMellinKernel q χZ u : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z u => (u : ℂ) ^ (z - 1) * Complex.log (u : ℂ) * (feketeMellinKernel q χZ u : ℂ)
  let bound : ℝ → ℝ := fun u => M₀ * ((2 / δ) * (Real.exp (-u) * u ^ (δ / 2 - 1)) + Real.exp (-u) * u ^ ((Z + 1) - 1))
  have hFm : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hr₀) fun z hz => by
      have hd := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (z - z₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
      rw [Complex.sub_re] at hd; exact (hint_z (by dsimp only [δ] at hδ; linarith)).aestronglyMeasurable
  have hF'm : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi 0)) :=
    ((continuousOn_of_forall_continuousAt fun u hu =>
      (Complex.continuousAt_ofReal_cpow_const u (z₀ - 1) (Or.inr (Set.mem_Ioi.mp hu).ne')).mul
        ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log (Set.mem_Ioi.mp hu).ne')).congr
          (Filter.Eventually.mono (Ioi_mem_nhds hu) fun v hv => Complex.ofReal_log (Set.mem_Ioi.mp hv).le))).mul
      (Complex.continuous_ofReal.continuousOn.comp hK_cont (mapsTo_univ _ _))).aestronglyMeasurable measurableSet_Ioi
  have h_bd : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)), ∀ z ∈ Metric.ball z₀ r₀, ‖F' z u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
    have hu0 : 0 < u := hu
    have hz_re : δ < z.re ∧ z.re < Z := by
      have hd := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (z - z₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
      rw [Complex.sub_re] at hd; exact ⟨by dsimp only [δ]; linarith, by dsimp only [Z]; linarith⟩
    rw [show F' z u = (u : ℂ) ^ (z - 1) * Complex.log (u : ℂ) * (feketeMellinKernel q χZ u : ℂ) from rfl,
      norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re,
      ← Complex.ofReal_log hu0.le, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hlog_pow : u ^ (z.re - 1) * |Real.log u| ≤ (2 / δ) * u ^ (δ / 2 - 1) + u ^ ((Z + 1) - 1) := by
      rcases le_or_gt u 1 with hu1 | hu1
      · have hlog_bd : Real.log u⁻¹ ≤ (2 / δ) * u ^ (-(δ / 2)) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hu0) (δ / 2))
          rw [Real.log_rpow (inv_pos.mpr hu0), Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le] at h1
          have h2 : Real.log u⁻¹ ≤ u ^ (-(δ / 2)) / (δ / 2) := (le_div_iff₀ (half_pos hδ)).mpr (by rw [mul_comm]; linarith)
          linarith [h2, show u ^ (-(δ / 2)) / (δ / 2) = (2 / δ) * u ^ (-(δ / 2)) by ring]
        have hmul : u ^ (z.re - 1) * |Real.log u| ≤ (2 / δ) * u ^ (δ / 2 - 1) := by
          rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1), ← Real.log_inv]
          calc u ^ (z.re - 1) * Real.log u⁻¹ ≤ u ^ (δ - 1) * ((2 / δ) * u ^ (-(δ / 2))) :=
                mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)) hlog_bd (Real.log_nonneg ((one_le_inv₀ hu0).mpr hu1)) (Real.rpow_nonneg hu0.le _)
            _ = (2 / δ) * u ^ (δ / 2 - 1) := by rw [mul_left_comm, ← Real.rpow_add hu0]; congr 2; ring
        linarith [Real.rpow_nonneg hu0.le ((Z + 1) - 1)]
      · have hmul : u ^ (z.re - 1) * |Real.log u| ≤ u ^ ((Z + 1) - 1) := by
          have h1 : u ^ (z.re - 1) ≤ u ^ (Z - 1) := Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
          have h2 : |Real.log u| ≤ u := by
            rw [abs_of_nonneg (Real.log_nonneg hu1.le)]; exact (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
          calc u ^ (z.re - 1) * |Real.log u| ≤ u ^ (Z - 1) * u := mul_le_mul h1 h2 (abs_nonneg _) (Real.rpow_nonneg hu0.le _)
            _ = u ^ ((Z - 1) + 1) := (Real.rpow_add_one hu0.ne' _).symm
            _ = u ^ ((Z + 1) - 1) := by congr 1; ring
        linarith [mul_nonneg (by positivity : 0 ≤ 2 / δ) (Real.rpow_nonneg hu0.le (δ / 2 - 1))]
    exact (mul_le_mul hlog_pow (hbd u hu0) (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [bound]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr₀) hFm (hint_z hz₀) hF'm h_bd
    ((((Real.GammaIntegral_convergent (half_pos hδ)).const_mul (2 / δ)).add (Real.GammaIntegral_convergent (by dsimp only [Z]; linarith [show 0 < z₀.re from hz₀]))).const_mul M₀)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z _
        have hd1 := (((hasDerivAt_id z).sub_const (1 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hu).ne'))).mul_const
          (feketeMellinKernel q χZ u : ℂ)
        exact hd1.congr_deriv (by simp only [F', mul_one, id_eq]))).2.differentiableAt.differentiableWithinAt

private lemma fekete_series_eq_kernel {q : ℕ} {χZ : ℤ → ℤ} (hχ : PeriodicZeroMeanChar q χZ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => (χZ (n + 1 : ℕ) : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * u))) (feketeMellinKernel q χZ u) := by
  set r : ℝ := Real.exp (-u); have hr0 : 0 < r := Real.exp_pos _; have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm_eq : ∀ n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) = r ^ (n + 1) := fun n => by dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
  have hsum : Summable (fun n : ℕ => (χZ (n + 1 : ℕ) : ℝ) * r ^ (n + 1)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0.le hr1).mul_left r) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 _), pow_succ']; exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hχ.abs_le_one _)
  have htail : ∑' n : ℕ, (χZ (n + q + 1 : ℕ) : ℝ) * r ^ (n + q + 1) = r ^ q * ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) * r ^ (n + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n => ?_
    have hp := hχ.periodic (n + 1 : ℕ); rw [show ((n + 1 : ℕ) : ℤ) + (q : ℤ) = ((n + q + 1 : ℕ) : ℤ) by push_cast; ring] at hp
    rw [hp, show r ^ (n + q + 1) = r ^ q * r ^ (n + 1) by rw [← pow_add]; congr 1; ring]; ring
  have hpref : ∑ a ∈ Finset.range q, (χZ (a + 1 : ℕ) : ℝ) * r ^ (a + 1) = r * (feketePoly q χZ).eval r := by
    unfold feketePoly; rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_nbij' (· + 1) (· - 1) (fun a ha => Finset.mem_Icc.mpr ⟨Nat.succ_pos a, Finset.mem_range.mp ha⟩)
      (fun a ha => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.sub_lt (Finset.mem_Icc.mp ha).1 zero_lt_one) (Finset.mem_Icc.mp ha).2))
      (fun a _ => Nat.add_sub_cancel a 1) (fun a ha => Nat.sub_add_cancel (Finset.mem_Icc.mp ha).1) (fun a _ => by rw [Nat.add_sub_cancel, pow_succ']; ring)
  have heq : ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) * r ^ (n + 1) = feketeMellinKernel q χZ u := by
    unfold feketeMellinKernel
    rw [← show 1 - r ^ q = 1 - Real.exp (-(q : ℝ) * u) by dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring,
      eq_div_iff (sub_ne_zero.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hχ.hq)).ne')]; linarith [hsum.sum_add_tsum_nat_add q, htail, hpref]
  have hs := (hsum.congr fun n => show (χZ (n + 1 : ℕ) : ℝ) * r ^ (n + 1) = (χZ (n + 1 : ℕ) : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) by rw [← hterm_eq n]).hasSum
  convert hs using 1
  rw [← heq]; exact tsum_congr fun n => show (χZ (n + 1 : ℕ) : ℝ) * r ^ (n + 1) = (χZ (n + 1 : ℕ) : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) by rw [← hterm_eq n]

private lemma rpow_and_cpow_mul_exp_neg_scale {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => u ^ (z.re - 1) * Real.exp (-(c * u))) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), u ^ (z.re - 1) * Real.exp (-(c * u))) = c ^ (-z.re) * Real.Gamma z.re ∧
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (z - 1) * (Real.exp (-(c * u)) : ℂ)) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * (Real.exp (-(c * u)) : ℂ)) = (c : ℂ) ^ (-z) * Complex.Gamma z := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hint_R : IntegrableOn (fun u : ℝ => u ^ (z.re - 1) * Real.exp (-(c * u))) (Set.Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ => Real.exp (-v) * v ^ (z.re - 1)) 0 hc).mpr
      (by rw [mul_zero]; exact Real.GammaIntegral_convergent hz)
    refine MeasureTheory.IntegrableOn.congr_fun (h.const_mul (c ^ (-(z.re - 1)))) (fun u hu => ?_) measurableSet_Ioi
    calc c ^ (-(z.re - 1)) * (Real.exp (-(c * u)) * (c * u) ^ (z.re - 1))
        = (c ^ (-(z.re - 1)) * c ^ (z.re - 1)) * (u ^ (z.re - 1) * Real.exp (-(c * u))) := by
          rw [Real.mul_rpow hc.le (Set.mem_Ioi.mp hu).le]; ring
      _ = u ^ (z.re - 1) * Real.exp (-(c * u)) := by
          rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
  have hsc_R := MeasureTheory.integral_comp_mul_left_Ioi (fun v : ℝ => Real.exp (-v) * v ^ (z.re - 1)) 0 hc
  rw [mul_zero, ← Real.Gamma_eq_integral hz, smul_eq_mul, show (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(c * u)) * (c * u) ^ (z.re - 1)) =
      c ^ (z.re - 1) * ∫ u in Set.Ioi (0 : ℝ), u ^ (z.re - 1) * Real.exp (-(c * u)) from by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [Real.mul_rpow hc.le (Set.mem_Ioi.mp hu).le]; ring] at hsc_R
  have hfin_R := congrArg (c ^ (-(z.re - 1)) * ·) hsc_R; rw [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul] at hfin_R
  have hint_C : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (z - 1) * (Real.exp (-(c * u)) : ℂ)) (Set.Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ => (Real.exp (-v) : ℂ) * (v : ℂ) ^ (z - 1)) 0 hc).mpr
      (by rw [mul_zero]; exact Complex.GammaIntegral_convergent hz)
    refine MeasureTheory.IntegrableOn.congr_fun (h.const_mul ((c : ℂ) ^ (-(z - 1)))) (fun u hu => ?_) measurableSet_Ioi
    calc (c : ℂ) ^ (-(z - 1)) * ((Real.exp (-(c * u)) : ℂ) * ((c * u : ℝ) : ℂ) ^ (z - 1))
        = ((c : ℂ) ^ (-(z - 1)) * (c : ℂ) ^ (z - 1)) * ((u : ℂ) ^ (z - 1) * (Real.exp (-(c * u)) : ℂ)) := by
          rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hc.le]; ring
      _ = (u : ℂ) ^ (z - 1) * (Real.exp (-(c * u)) : ℂ) := by
          rw [← Complex.cpow_add _ _ hcC, neg_add_cancel, Complex.cpow_zero, one_mul]
  have hsc_C := MeasureTheory.integral_comp_mul_left_Ioi (fun v : ℝ => (Real.exp (-v) : ℂ) * (v : ℂ) ^ (z - 1)) 0 hc
  rw [mul_zero, ← Complex.GammaIntegral, ← Complex.Gamma_eq_integral hz, show (∫ u in Set.Ioi (0 : ℝ), (Real.exp (-(c * u)) : ℂ) * ((c * u : ℝ) : ℂ) ^ (z - 1)) =
      (c : ℂ) ^ (z - 1) * ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * (Real.exp (-(c * u)) : ℂ) from by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hc.le]; ring] at hsc_C
  have hfin_C := congrArg ((c : ℂ) ^ (-(z - 1)) * ·) hsc_C
  rw [← mul_assoc, ← Complex.cpow_add _ _ hcC, neg_add_cancel, Complex.cpow_zero, one_mul, Complex.real_smul, Complex.ofReal_inv, ← Complex.cpow_neg_one, ← mul_assoc, ← Complex.cpow_add _ _ hcC] at hfin_C
  refine ⟨hint_R, ?_, hint_C, by convert hfin_C using 2; ring⟩; convert hfin_R using 1; rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hc]; congr 2; ring

/-- **Fekete Mellin Representation (`∀ s > 0`):** `Γ(s) * Re(L(s, χ)) = ∫_0^∞ u^{s-1} e^{-u} P_χ(e^{-u}) / (1 - e^{-qu}) du`. -/
theorem fekete_mellin_eq_gamma_mul_LFunction {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {χZ : ℤ → ℤ} (hlift : IsRealCharLift q χ χZ) {s : ℝ} (hs : 0 < s) :
    Real.Gamma s * (DirichletCharacter.LFunction χ (s : ℂ)).re =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * feketeMellinKernel q χZ u := by
  have hper := periodicZeroMeanChar_of_isRealCharLift (two_le_of_char_ne_one hχ) hχ hlift
  let F_lhs : ℂ → ℂ := fun z => Complex.Gamma z * DirichletCharacter.LFunction χ z
  let F_rhs : ℂ → ℂ := fun z => ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (z - 1) * (feketeMellinKernel q χZ u : ℂ)
  have han_lhs : AnalyticOnNhd ℂ F_lhs {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => ((Complex.differentiableAt_Gamma z fun m heq => by
      have hre := congrArg Complex.re heq; simp only [Complex.neg_re, Complex.natCast_re] at hre; linarith [show 0 < z.re from hz, Nat.cast_nonneg (α := ℝ) m]).mul
      (DirichletCharacter.differentiable_LFunction hχ z)).differentiableWithinAt) (isOpen_lt continuous_const Complex.continuous_re)
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → F_lhs z = F_rhs z := fun z hz => by
    have hz0 : 0 < z.re := by linarith
    let G : ℕ → ℝ → ℂ := fun n u => (χZ (n + 1 : ℕ) : ℂ) * ((u : ℂ) ^ (z - 1) * (Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) : ℂ))
    have hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Set.Ioi 0)) := fun n => (rpow_and_cpow_mul_exp_neg_scale (Nat.cast_pos.mpr (Nat.succ_pos n)) hz0).2.2.1.const_mul _
    have hG_norm_sum : Summable (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), ‖G n u‖) := by
      have hp : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-z.re) * Real.Gamma z.re) :=
        (((Real.summable_nat_rpow_inv.mpr hz).comp_injective Nat.succ_injective).congr fun n => by
          dsimp only [Function.comp_def]; rw [Nat.succ_eq_add_one, ← Real.rpow_neg (Nat.cast_nonneg _)]).mul_right (Real.Gamma z.re)
      refine hp.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
      have hsc := rpow_and_cpow_mul_exp_neg_scale (Nat.cast_pos.mpr (Nat.succ_pos n)) hz0
      refine (setIntegral_mono_on (hG_int n).norm hsc.1 measurableSet_Ioi fun u hu => ?_).trans_eq hsc.2.1
      dsimp only [G]; rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le) (by exact_mod_cast hper.abs_le_one _)
    have h_ae : (fun u : ℝ => ∑' n : ℕ, G n u) =ᵐ[volume.restrict (Set.Ioi 0)] (fun u : ℝ => (u : ℂ) ^ (z - 1) * (feketeMellinKernel q χZ u : ℂ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hsum_c := (Complex.ofRealCLM.hasSum (fekete_series_eq_kernel hper hu)).mul_left ((u : ℂ) ^ (z - 1))
      simp_rw [Complex.ofRealCLM_apply] at hsum_c
      rw [← hsum_c.tsum_eq]; exact tsum_congr fun n => by dsimp only [G]; push_cast; ring
    have h_lhs_sum : (∑' n : ℕ, ∫ u in Set.Ioi (0 : ℝ), G n u) = F_lhs z := by
      have hterm : ∀ n : ℕ, (∫ u in Set.Ioi (0 : ℝ), G n u) = Complex.Gamma z * (χ ((n + 1 : ℕ) : ZMod q) / ((n + 1 : ℕ) : ℂ) ^ z) := fun n => by
        dsimp only [G]
        rw [integral_const_mul, (rpow_and_cpow_mul_exp_neg_scale (Nat.cast_pos.mpr (Nat.succ_pos n)) hz0).2.2.2,
          hlift.1 (n + 1 : ℕ), div_eq_mul_inv, Complex.cpow_neg]; push_cast; ring
      simp_rw [hterm]
      have hser := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz; have hL_eq := DirichletCharacter.LFunction_eq_LSeries χ hz; unfold LSeries at hL_eq
      rw [← hser.sum_add_tsum_nat_add 1, Finset.sum_range_one, LSeries.term_zero, zero_add] at hL_eq
      simp_rw [fun n : ℕ => LSeries.term_of_ne_zero (f := fun k => χ (k : ZMod q)) (s := z) (Nat.succ_ne_zero n)] at hL_eq
      rw [tsum_mul_left, ← hL_eq]
    rw [← h_lhs_sum, integral_tsum_of_summable_integral_norm hG_int hG_norm_sum, integral_congr_ae h_ae]
  have hev := Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1 < (2 : ℂ).re)) heq_gt1
  have hre := congrArg Complex.re (han_lhs.eqOn_of_preconnected_of_eventuallyEq (feketeMellinC_analyticOnNhd hper)
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev (by simpa using hs : 0 < ((s : ℂ)).re))
  have hrhs_re : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ ((s : ℂ) - 1) * (feketeMellinKernel q χZ u : ℂ)).re =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * feketeMellinKernel q χZ u := by
    have hcongr : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ ((s : ℂ) - 1) * (feketeMellinKernel q χZ u : ℂ)) =
        ((∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * feketeMellinKernel q χZ u : ℝ) : ℂ) := by
      conv_rhs => rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm (feketeMellin_real_int hper hs).2]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow (Set.mem_Ioi.mp hu).le]
    rw [hcongr, Complex.ofReal_re]
  simpa only [F_lhs, F_rhs, Complex.Gamma_ofReal, Complex.re_ofReal_mul, hrhs_re] using hre

/-- **Fekete Möbius Positivity Theorem:** `(1 - X)^r` dividing `feketePoly q χZ` with
quotient `Q` (`Q(0) > 0`, nonnegative Möbius coefficients in `t = x/(1-x)`) implies `0 < Re(L(s, χ))` for `s > 0`. -/
theorem fekete_mobius_nonneg_implies_LFunction_pos {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {χZ : ℤ → ℤ} (hlift : IsRealCharLift q χ χZ)
    (r m : ℕ) (Q : Polynomial ℝ) (hfac : feketePoly q χZ = (1 - Polynomial.X) ^ r * Q) (hdeg : Q.natDegree ≤ m) (hQ0 : 0 < Q.eval 0)
    (hnonneg : ∀ k : ℕ, 0 ≤ (∑ j ∈ Finset.range (m + 1), Polynomial.C (Q.coeff j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (m - j)).coeff k) :
    ∀ s : ℝ, 0 < s → 0 < (DirichletCharacter.LFunction χ (s : ℂ)).re := by
  have hper := periodicZeroMeanChar_of_isRealCharLift (two_le_of_char_ne_one hχ) hχ hlift
  let R : Polynomial ℝ := ∑ j ∈ Finset.range (m + 1), Polynomial.C (Q.coeff j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (m - j)
  have hQ_pos : ∀ x : ℝ, 0 < x → x < 1 → 0 < Q.eval x := fun x hx0 hx1 => by
    set t : ℝ := x / (1 - x); have h1mx : 0 < 1 - x := sub_pos.mpr hx1; have ht0 : 0 < t := div_pos hx0 h1mx
    have hxt : x * (1 + t) = t := by rw [show 1 + t = (1 - x)⁻¹ by dsimp only [t]; field_simp [h1mx.ne']; ring]; dsimp only [t]; ring
    have h_id : (1 + t) ^ m * Q.eval x = R.eval t := by
      rw [Q.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]; dsimp only [R]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
      exact Finset.sum_congr rfl fun j hj => by
        calc (1 + t) ^ m * (Q.coeff j * x ^ j)
            = Q.coeff j * ((x ^ j * (1 + t) ^ j) * (1 + t) ^ (m - j)) := by
              rw [mul_assoc (x ^ j), ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring
          _ = Q.coeff j * ((x * (1 + t)) ^ j * (1 + t) ^ (m - j)) := by rw [← mul_pow]
          _ = Q.coeff j * t ^ j * (1 + t) ^ (m - j) := by rw [hxt]; ring
    have hR0 : R.coeff 0 = Q.eval 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; dsimp only [R]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow, mul_one]
      rw [← Polynomial.coeff_zero_eq_eval_zero, Finset.sum_eq_single 0]
      · simp
      · exact fun j _ hj0 => by simp [hj0]
      · exact fun h0 => False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos m)))
    have hR_pos : 0 < R.eval t := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self R.natDegree),
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos R.natDegree)), pow_zero, mul_one, hR0]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ (Finset.range (R.natDegree + 1)).erase 0) => mul_nonneg (hnonneg k) (pow_nonneg ht0.le k)]
    exact (mul_pos_iff_of_pos_left (pow_pos (by linarith) m)).mp (h_id.symm ▸ hR_pos)
  intro s hs; obtain ⟨hcont, hint⟩ := feketeMellin_real_int hper hs
  have hker_pos : ∀ u : ℝ, 0 < u → 0 < u ^ (s - 1) * feketeMellinKernel q χZ u := fun u hu => by
    have hP_pos : 0 < (feketePoly q χZ).eval (Real.exp (-u)) := by
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      exact mul_pos (pow_pos (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -u < 0)]) r) (hQ_pos _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith)))
    unfold feketeMellinKernel; exact mul_pos (Real.rpow_pos_of_pos hu _) (div_pos (mul_pos (Real.exp_pos _) hP_pos)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by exact_mod_cast hper.hq)) hu))))
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) (hcont.mono fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1]))
  have h1 : (2 - 1 : ℝ) * (u₀ ^ (s - 1) * feketeMellinKernel q χZ u₀) ≤ ∫ u in Set.Ioc (1 : ℝ) 2, u ^ (s - 1) * feketeMellinKernel q χZ u := by
    rw [← show (∫ _ in Set.Ioc (1 : ℝ) 2, u₀ ^ (s - 1) * feketeMellinKernel q χZ u₀) = (2 - 1 : ℝ) * (u₀ ^ (s - 1) * feketeMellinKernel q χZ u₀) by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]]
    exact setIntegral_mono_on (integrableOn_const (C := u₀ ^ (s - 1) * feketeMellinKernel q χZ u₀) (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set fun _ hx => Set.mem_Ioi.mpr (zero_lt_one.trans hx.1)) measurableSet_Ioc fun u hu => hmin ⟨hu.1.le, hu.2⟩
  have h2 : ∫ u in Set.Ioc (1 : ℝ) 2, u ^ (s - 1) * feketeMellinKernel q χZ u ≤
      ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * feketeMellinKernel q χZ u :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hker_pos u hu).le)
      (Eventually.of_forall fun _ hx => Set.mem_Ioi.mpr (zero_lt_one.trans hx.1))
  have hint_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * feketeMellinKernel q χZ u := by linarith [hker_pos u₀ (by linarith [hu₀.1])]
  rw [← fekete_mellin_eq_gamma_mul_LFunction hχ hlift hs] at hint_pos; exact (mul_pos_iff_of_pos_left (Real.Gamma_pos_of_pos hs)).mp hint_pos

-- SECTION 5: NEAR-ONE ENDPOINT WIRING INTO `dirichletL_no_real_zero_iff_endpoint_pos_1100`

/-- Fekete Möbius positivity discharges all real zeros on `[b, 1]` and on all `(0, ∞)`. -/
theorem dirichletL_no_real_zero_of_fekete_mobius_pos_1100 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) {χZ : ℤ → ℤ} (hlift : IsRealCharLift q χ χZ)
    (r m : ℕ) (Q : Polynomial ℝ) (hfac : feketePoly q χZ = (1 - Polynomial.X) ^ r * Q) (hdeg : Q.natDegree ≤ m) (hQ0 : 0 < Q.eval 0)
    (hnonneg : ∀ k : ℕ, 0 ≤ (∑ j ∈ Finset.range (m + 1), Polynomial.C (Q.coeff j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (m - j)).coeff k) :
    (∀ s : ℝ, 0 < s → DirichletCharacter.LFunction χ (s : ℂ) ≠ 0) ∧
    (∀ {b : ℝ}, 1 - 1 / (1100 * Real.log (3 * (q : ℝ))) ≤ b → b ≤ 1 → ∀ x ∈ Set.Icc b 1, DirichletCharacter.LFunction χ (x : ℂ) ≠ 0) := by
  have hpos := fekete_mobius_nonneg_implies_LFunction_pos hχ hlift r m Q hfac hdeg hQ0 hnonneg
  refine ⟨fun s hs hz => ?_, fun {b} hb hb1 => ?_⟩
  · have hre := congrArg Complex.re hz; simp only [Complex.zero_re] at hre; linarith [hpos s hs]
  · have hL := (three_le_of_char_ne_one hχ).2; have hdiv : 1 / (1100 * Real.log (3 * (q : ℝ))) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact (dirichletL_no_real_zero_iff_endpoint_pos_1100 hχ2 hχ hb hb1).mpr (hpos b (by linarith))

/-- Exact real-axis Abel representation `Re(L(s, χ)) = s * ∫_{t > 1} A_χ(t) t^{-s-1} dt` (`s > 0`). -/
theorem LFunction_re_eq_s_mul_charStepSum_integral {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {χZ : ℤ → ℤ} (hlift : IsRealCharLift q χ χZ) {s : ℝ} (hs : 0 < s) :
    (DirichletCharacter.LFunction χ (s : ℂ)).re = s * ∫ t in Set.Ioi (1 : ℝ), charStepSum χZ t * t ^ (-s - 1) := by
  have hper := periodicZeroMeanChar_of_isRealCharLift (two_le_of_char_ne_one hχ) hχ hlift
  have hint_A := integrableOn_mul_rpow_Ioi zero_lt_one hs (charStepSum_stronglyMeasurable χZ).aestronglyMeasurable.restrict (fun t _ => abs_charStepSum_le hper t)
  have hcongr : (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-((s : ℂ) + 1))) =
      ((∫ t in Set.Ioi (1 : ℝ), charStepSum χZ t * t ^ (-s - 1) : ℝ) : ℂ) := by
    conv_rhs => rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_A]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Complex.ofRealCLM_apply]; unfold charStepSum
    rw [Complex.ofReal_mul, Complex.ofReal_sum, show -((s : ℂ) + 1) = ((-s - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (zero_lt_one.trans ht).le]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_intCast]
    simpa only [Int.cast_natCast] using (hlift.1 (k : ℤ)).symm
  rw [LFunction_eq_abel_integral_of_re_pos hχ (by simpa using hs : 0 < ((s : ℂ)).re), hcongr, Complex.re_ofReal_mul, Complex.ofReal_re]

/-- Any constructive split `∫_1^T + ∫_{> T}` with positive prefix and nonnegative tail
discharges all real zeros of `L(s, χ)` on `[b, 1]` via `dirichletL_no_real_zero_iff_endpoint_pos_1100`. -/
theorem LFunction_re_split_pos_and_no_real_zero_1100 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) {χZ : ℤ → ℤ} (hlift : IsRealCharLift q χ χZ) {T b : ℝ} (hT : 1 ≤ T)
    (hb : 1 - 1 / (1100 * Real.log (3 * (q : ℝ))) ≤ b) (hb1 : b ≤ 1)
    (hpref : 0 < ∫ t in (1 : ℝ)..T, charStepSum χZ t * t ^ (-b - 1)) (htail : 0 ≤ ∫ t in Set.Ioi T, charStepSum χZ t * t ^ (-b - 1)) :
    0 < (DirichletCharacter.LFunction χ (b : ℂ)).re ∧ (∀ x ∈ Set.Icc b 1, DirichletCharacter.LFunction χ (x : ℂ) ≠ 0) := by
  have hL := (three_le_of_char_ne_one hχ).2; have hdiv : 1 / (1100 * Real.log (3 * (q : ℝ))) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hb_pos : 0 < b := by linarith
  have hper := periodicZeroMeanChar_of_isRealCharLift (two_le_of_char_ne_one hχ) hχ hlift
  have hint_1 := integrableOn_mul_rpow_Ioi zero_lt_one hb_pos (charStepSum_stronglyMeasurable χZ).aestronglyMeasurable.restrict (fun t _ => abs_charStepSum_le hper t)
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), charStepSum χZ t * t ^ (-b - 1) = (∫ t in (1 : ℝ)..T, charStepSum χZ t * t ^ (-b - 1)) + ∫ t in Set.Ioi T, charStepSum χZ t * t ^ (-b - 1) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (hint_1.mono_set (Set.Ioc_subset_Ioi_self)) (hint_1.mono_set (Set.Ioi_subset_Ioi hT)), intervalIntegral.integral_of_le hT]
  have hpos : 0 < (DirichletCharacter.LFunction χ (b : ℂ)).re := by rw [LFunction_re_eq_s_mul_charStepSum_integral hχ hlift hb_pos, hsplit]; exact mul_pos hb_pos (by linarith)
  exact ⟨hpos, (dirichletL_no_real_zero_iff_endpoint_pos_1100 hχ2 hχ hb hb1).mpr hpos⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.RealCharConstructiveTailSignAndFeketeBridge
