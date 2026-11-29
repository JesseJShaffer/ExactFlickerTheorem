module

public import RiemannHypothesis.Research.MaloSchurInterlacingAndHigherTuranRow0Engine
public import RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems
public import RiemannHypothesis.Research.XiRow0Deg9To12JensenTheorem
public import RiemannHypothesis.Research.Chi4Row0Deg9To12JensenTheorem
public import RiemannHypothesis.Research.Chi12Row0Deg9To12JensenTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge

open Polynomial MeasureTheory
open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open HigherDegJensenHyperbolicityBridge MaloSchurInterlacingAndHigherTuranRow0Engine
open PolyaKernelAndXiMomentsBridge PolyaHurwitzJensenRHAndGRHBridge
open DirichletChi4TuranJensenTheorem DirichletMultiCharTuranTheorems

@[expose] public section

/-- Differentiation preserves the top coefficient index and raises the row. -/
theorem jensen_derivative (γ : ℕ → ℝ) (d n : ℕ) :
    (jensenPoly γ (d + 1) n).derivative =
      C ((d + 1 : ℕ) : ℝ) * jensenPoly γ d (n + 1) := by
  ext k
  rw [coeff_derivative, coeff_C_mul, jensenPoly_coeff, jensenPoly_coeff]
  by_cases hk : k ≤ d
  · simp only [hk, Nat.succ_le_succ hk, ite_true, Nat.cast_add, Nat.cast_one]
    have h : ((d : ℝ) + 1) * d.choose k =
      ((d + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq d k
    rw [show n + (k + 1) = n + 1 + k by lia]
    linear_combination -(γ (n + 1 + k)) * h
  · simp [hk]

private theorem hyperbolic_derivative {P : ℝ[X]} (hP : IsHyperbolicRealPoly P)
    (hdeg : 0 < P.natDegree) : IsHyperbolicRealPoly P.derivative := by
  have nz : P.derivative ≠ 0 := by
    intro hz
    have hcon := eq_C_of_derivative_eq_zero hz
    have hd := congrArg natDegree hcon
    simp at hd
    lia
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdeg; exact lt_irrefl 0 hdeg
  have hspl : P.Splits := PolarDerivAndSzegoEngine.real_splits_of_hyperbolic hP
  have card : P.natDegree = P.roots.card := hspl.natDegree_eq_card_roots
  let S : Finset ℝ := P.roots.toFinset
  have hS_ne : ∀ r ∈ S, 1 ≤ P.rootMultiplicity r := fun r hr =>
    (Polynomial.rootMultiplicity_pos hP0).mpr ((Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp hr))
  have hS_sum : ∑ r ∈ S, P.rootMultiplicity r = P.roots.card := by
    rw [Finset.sum_congr rfl fun r _ => (Polynomial.count_roots P).symm]
    exact Multiset.toFinset_sum_count_eq P.roots
  have hS_sum_sub : (∑ r ∈ S, (P.rootMultiplicity r - 1)) + S.card = P.roots.card := by
    rw [← hS_sum, show S.card = ∑ _ ∈ S, (1 : ℕ) by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hS_ne r hr)
  let f : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have hrolle : ∀ i : ℕ, (hi : i + 1 < S.card) →
      ∃ c : ℝ, (f ⟨i, by lia⟩ : ℝ) < c ∧ c < (f ⟨i + 1, hi⟩ : ℝ) ∧ P.derivative.eval c = 0 := fun i hi => by
    have hlt : (f ⟨i, by lia⟩ : ℝ) < (f ⟨i + 1, hi⟩ : ℝ) :=
      f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have h1 : P.eval (f ⟨i, by lia⟩ : ℝ) = 0 :=
      (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp (f ⟨i, by lia⟩).2)
    have h2 : P.eval (f ⟨i + 1, hi⟩ : ℝ) = 0 :=
      (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp (f ⟨i + 1, hi⟩).2)
    obtain ⟨c, hc_mem, hc_d⟩ := exists_hasDerivAt_eq_zero hlt P.continuous.continuousOn (h1.trans h2.symm)
      (fun x _ => P.hasDerivAt x)
    exact ⟨c, hc_mem.1, hc_mem.2, hc_d⟩
  choose c_fn hc_lo hc_hi hc_zero using hrolle
  let C_set : Finset ℝ := Finset.univ.image fun i : Fin (S.card - 1) => c_fn i.1 (by have := i.2; lia)
  have hc_not_S : ∀ i : Fin (S.card - 1), c_fn i.1 (by have := i.2; lia) ∉ S := fun i hcS => by
    let j := f.symm ⟨c_fn i.1 (by have := i.2; lia), hcS⟩
    have hj_eq : (f j : ℝ) = c_fn i.1 (by have := i.2; lia) := congrArg Subtype.val (f.apply_symm_apply _)
    have hi_lt_j : (⟨i.1, by have := i.2; lia⟩ : Fin S.card) < j := by
      rw [← f.lt_iff_lt]; exact Subtype.coe_lt_coe.mp (hj_eq ▸ hc_lo i.1 (by have := i.2; lia))
    have hj_lt_i1 : j < ⟨i.1 + 1, by have := i.2; lia⟩ := by
      rw [← f.lt_iff_lt]; exact Subtype.coe_lt_coe.mp (hj_eq ▸ hc_hi i.1 (by have := i.2; lia))
    have h1 : i.1 < j.1 := hi_lt_j
    have h2 : j.1 < i.1 + 1 := hj_lt_i1
    lia
  have hc_inj : Function.Injective (fun i : Fin (S.card - 1) => c_fn i.1 (by have := i.2; lia)) := by
    intro i₁ i₂ heq
    rcases lt_trichotomy i₁.1 i₂.1 with h12 | h12 | h21
    · have hf_le : (f ⟨i₁.1 + 1, by have := i₁.2; lia⟩ : ℝ) ≤ (f ⟨i₂.1, by have := i₂.2; lia⟩ : ℝ) :=
        f.monotone (Fin.mk_le_mk.mpr h12)
      have hlt : c_fn i₁.1 (by have := i₁.2; lia) < c_fn i₂.1 (by have := i₂.2; lia) :=
        lt_trans (hc_hi i₁.1 _) (lt_of_le_of_lt hf_le (hc_lo i₂.1 _))
      linarith
    · exact Fin.ext h12
    · have hf_le : (f ⟨i₂.1 + 1, by have := i₂.2; lia⟩ : ℝ) ≤ (f ⟨i₁.1, by have := i₁.2; lia⟩ : ℝ) :=
        f.monotone (Fin.mk_le_mk.mpr h21)
      have hlt : c_fn i₂.1 (by have := i₂.2; lia) < c_fn i₁.1 (by have := i₁.2; lia) :=
        lt_trans (hc_hi i₂.1 _) (lt_of_le_of_lt hf_le (hc_lo i₁.1 _))
      linarith
  have hC_card : C_set.card = S.card - 1 := by
    dsimp only [C_set]; rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  let S' : Finset ℝ := S.filter (fun r => 2 ≤ P.rootMultiplicity r)
  have hdisj_SC : Disjoint S' C_set := Finset.disjoint_left.mpr fun z hzS hzC => by
    simp only [C_set, Finset.mem_image, Finset.mem_univ, true_and] at hzC
    rcases hzC with ⟨i, rfl⟩
    exact hc_not_S i (Finset.mem_filter.mp hzS).1
  have hS'_sub : S' ⊆ P.derivative.roots.toFinset := fun r hr => by
    have hrS := (Finset.mem_filter.mp hr).1
    have hrm2 := (Finset.mem_filter.mp hr).2
    have hm := Polynomial.pow_rootMultiplicity_dvd P r
    have hder_dvd : (X - C r) ^ (P.rootMultiplicity r - 1) ∣ P.derivative :=
      Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hm
    have hle : P.rootMultiplicity r - 1 ≤ P.derivative.rootMultiplicity r :=
      (Polynomial.le_rootMultiplicity_iff nz).mpr hder_dvd
    have hpos : 0 < P.derivative.rootMultiplicity r := by lia
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr ((Polynomial.rootMultiplicity_pos nz).mp hpos))
  have hC_sub : C_set ⊆ P.derivative.roots.toFinset := fun z hz => by
    simp only [C_set, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨i, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (hc_zero i.1 _))
  have hS'_eq : ∑ r ∈ S', P.derivative.rootMultiplicity r ≥ ∑ r ∈ S, (P.rootMultiplicity r - 1) := by
    have hsplit : ∑ r ∈ S, (P.rootMultiplicity r - 1) = ∑ r ∈ S', (P.rootMultiplicity r - 1) := by
      dsimp only [S']
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      split_ifs with h2
      · rfl
      · have h1 := hS_ne r hr; lia
    rw [hsplit]
    refine Finset.sum_le_sum fun r hr => (Polynomial.le_rootMultiplicity_iff nz).mpr
      (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd (Polynomial.pow_rootMultiplicity_dvd P r))
  have hC_ge : ∑ z ∈ C_set, P.derivative.rootMultiplicity z ≥ C_set.card := by
    calc C_set.card = ∑ _ ∈ C_set, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ z ∈ C_set, P.derivative.rootMultiplicity z := Finset.sum_le_sum fun z hz =>
          (Polynomial.rootMultiplicity_pos nz).mpr ((Polynomial.mem_roots nz).mp (Multiset.mem_toFinset.mp (hC_sub hz)))
  have hsum_der : ∑ z ∈ S' ∪ C_set, P.derivative.rootMultiplicity z ≤ P.derivative.roots.card := by
    have htot : ∑ z ∈ P.derivative.roots.toFinset, P.derivative.rootMultiplicity z = P.derivative.roots.card := by
      rw [Finset.sum_congr rfl fun r _ => (Polynomial.count_roots P.derivative).symm]
      exact Multiset.toFinset_sum_count_eq P.derivative.roots
    rw [← htot]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset hS'_sub hC_sub)
  have bound : P.roots.card ≤ P.derivative.roots.card + 1 := by
    rw [Finset.sum_union hdisj_SC] at hsum_der
    lia
  have split : P.derivative.Splits := splits_iff_card_roots.mpr (by
    apply le_antisymm (card_roots' _)
    rw [natDegree_derivative]
    lia)
  intro z hz
  obtain ⟨r, hr⟩ := split.mem_range_of_isRoot nz (i := algebraMap ℝ ℂ) (x := z) (by
    change (P.derivative.map (algebraMap ℝ ℂ)).eval z = 0
    rwa [eval_map, ← aeval_def])
  rw [← hr]
  rfl

theorem shifted_of_diagonal {γ : ℕ → ℝ} (d n : ℕ) (hlead : γ (d + n) ≠ 0)
    (h : IsHyperbolicRealPoly (jensenPoly γ (d + n) 0)) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  induction n generalizing d with
  | zero => simpa using h
  | succ n ih =>
    have idx : d + 1 + n = d + (n + 1) := by lia
    have parent := ih (d + 1) (idx ▸ hlead) (idx ▸ h)
    have top : γ (n + (d + 1)) ≠ 0 := by
      rwa [show n + (d + 1) = d + (n + 1) by lia]
    have degree := (jensenPoly_ne_zero_and_natDegree (γ := γ) (n := n) (d := d + 1) top).2
    have deriv := hyperbolic_derivative parent (by rw [degree]; exact Nat.zero_lt_succ _)
    rw [jensen_derivative] at deriv
    exact fun z hz => deriv z (by rw [map_mul, hz, mul_zero])

/-- Lower and upper contributions allow a different coefficient enclosure at every index. -/
noncomputable def nodeLow (lo hi : ℕ → ℝ) (d n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    min ((d.choose k : ℝ) * x^k * lo (n+k)) ((d.choose k : ℝ) * x^k * hi (n+k))

noncomputable def nodeHigh (lo hi : ℕ → ℝ) (d n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    max ((d.choose k : ℝ) * x^k * lo (n+k)) ((d.choose k : ℝ) * x^k * hi (n+k))

theorem node_bounds {γ lo hi : ℕ → ℝ} {d n : ℕ} (x : ℝ)
    (boxes : ∀ k ≤ d, lo (n+k) ≤ γ (n+k) ∧ γ (n+k) ≤ hi (n+k)) :
    nodeLow lo hi d n x ≤ (jensenPoly γ d n).eval x ∧
      (jensenPoly γ d n).eval x ≤ nodeHigh lo hi d n x := by
  rw [jensenPoly_eval_eq]
  unfold nodeLow nodeHigh
  constructor <;> apply Finset.sum_le_sum <;> intro k hk
  all_goals
    obtain ⟨hl,hu⟩ := boxes k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    rw [mul_right_comm (d.choose k : ℝ) (γ (n+k)) (x^k)]
  · rcases le_total 0 ((d.choose k : ℝ) * x^k) with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu h)
  · rcases le_total 0 ((d.choose k : ℝ) * x^k) with h | h
    · exact (mul_le_mul_of_nonneg_left hu h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hl h).trans (le_max_left _ _)

/-- All quantities asserted at nodes can be evaluated over the rationals. -/
structure NodeCertificate (γ : ℕ → ℝ) (d n : ℕ) where
  lo : ℕ → ℚ
  hi : ℕ → ℚ
  x : ℕ → ℚ
  encloses : ∀ k ≤ d, (lo (n+k) : ℝ) ≤ γ (n+k) ∧ γ (n+k) ≤ (hi (n+k) : ℝ)
  increasing : ∀ j < d, x j < x (j+1)
  signs : ∀ j ≤ d,
    ((d-j)%2 = 0 → 0 < nodeLow (fun k => lo k) (fun k => hi k) d n (x j)) ∧
    ((d-j)%2 ≠ 0 → nodeHigh (fun k => lo k) (fun k => hi k) d n (x j) < 0)

theorem NodeCertificate.sound {γ : ℕ → ℝ} {d n : ℕ} (c : NodeCertificate γ d n)
    (hlead : γ (n+d) ≠ 0) : IsHyperbolicRealPoly (jensenPoly γ d n) := by
  obtain ⟨hn,hd⟩ := jensenPoly_ne_zero_and_natDegree hlead
  apply isHyperbolicRealPoly_of_strict_sign_alternation hn hd (fun j => c.x j)
  · intro j hj
    exact_mod_cast c.increasing j hj
  · intro j hj
    obtain ⟨hl,hu⟩ := node_bounds (γ := γ) (d := d) (n := n)
      (lo := fun k => (c.lo k : ℝ)) (hi := fun k => (c.hi k : ℝ)) (c.x j) c.encloses
    exact ⟨fun h => ((c.signs j hj).1 h).trans_le hl,
      fun h => hu.trans_lt ((c.signs j hj).2 h)⟩

/-- At a nonzero node this threshold uses only the preceding d coefficients. -/
noncomputable def topCut (γ : ℕ → ℝ) (d n : ℕ) (x : ℝ) : ℝ :=
  -(∑ k ∈ Finset.range d, (d.choose k : ℝ) * γ (n+k) * x^k) / x^d

theorem eval_topCut {γ : ℕ → ℝ} {d n : ℕ} {x : ℝ} (hx : x ≠ 0) :
    (jensenPoly γ d n).eval x = x^d * (γ (n+d) - topCut γ d n x) := by
  rw [jensenPoly_eval_eq, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  unfold topCut
  field_simp [hx]
  ring

/-- At increasing strictly negative nodes, the newest moment lies above the
    even-index thresholds and below the odd-index thresholds. -/
theorem hyperbolic_of_topCuts {γ : ℕ → ℝ} {d n : ℕ} (hlead : γ (n+d) ≠ 0)
    (x : ℕ → ℝ) (neg : ∀ j ≤ d, x j < 0)
    (inc : ∀ j < d, x j < x (j+1))
    (band : ∀ j ≤ d, (Even j → topCut γ d n (x j) < γ (n+d)) ∧
      (Odd j → γ (n+d) < topCut γ d n (x j))) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  obtain ⟨hn,hd⟩ := jensenPoly_ne_zero_and_natDegree hlead
  apply isHyperbolicRealPoly_of_strict_sign_alternation hn hd x inc
  intro j hj
  rw [eval_topCut (neg j hj).ne]
  rcases Nat.even_or_odd d with he | ho
  · have hp : 0 < x j ^ d := he.pow_pos (neg j hj).ne
    constructor
    · intro h
      have hj' : Even j := Nat.even_iff.mpr (by have := Nat.even_iff.mp he; lia)
      exact mul_pos hp (sub_pos.mpr ((band j hj).1 hj'))
    · intro h
      have hj' : Odd j := Nat.odd_iff.mpr (by have := Nat.even_iff.mp he; lia)
      exact mul_neg_of_pos_of_neg hp (sub_neg.mpr ((band j hj).2 hj'))
  · have hp : x j ^ d < 0 := ho.pow_neg (neg j hj)
    constructor
    · intro h
      have hj' : Odd j := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; lia)
      exact mul_pos_of_neg_of_neg hp (sub_neg.mpr ((band j hj).2 hj'))
    · intro h
      have hj' : Even j := Nat.even_iff.mpr (by have := Nat.odd_iff.mp ho; lia)
      exact mul_neg_of_neg_of_pos hp (sub_pos.mpr ((band j hj).1 hj'))

inductive Family | xi | chi4 | chi12

noncomputable def Family.gamma : Family → ℕ → ℝ
  | .xi => xiPolyaJensenGamma
  | .chi4 => charPolyaJensenGamma 4 chi4Z .odd1
  | .chi12 => charPolyaJensenGamma 12 chi12Z .even0

theorem Family.positive (f : Family) (k : ℕ) : 0 < f.gamma k := by
  cases f with
  | xi => exact (PolyaChebyshevMomentEngine.xiPolyaJensenGamma_pos_and_raw_moments_logConvex k).2.1
  | chi4 => exact (dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic k).1
  | chi12 => exact (dirichlet_chi12_all_n_turan_and_deg2_jensen_hyperbolic k).1

noncomputable def Family.kernel : Family → ℝ → ℝ
  | .xi => polyaKernelPhi
  | .chi4 => charPolyaKernel 4 chi4Z .odd1
  | .chi12 => charPolyaKernel 12 chi12Z .even0

noncomputable def Family.moment (f : Family) (k : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u^(2*k) * f.kernel u

theorem Family.normalize (f : Family) (k : ℕ) :
    f.gamma k = ((k.factorial : ℝ) / ((2*k).factorial : ℝ)) * f.moment k := by
  cases f <;> rfl

private theorem moment_integrable (f : Family) (k : ℕ) :
    IntegrableOn (fun u : ℝ => u^(2*k) * f.kernel u) (Set.Ioi 0) := by
  by_contra bad
  have hz : f.moment k = 0 := integral_undef bad
  have hp := f.positive k
  rw [f.normalize, hz, mul_zero] at hp
  exact lt_irrefl _ hp

/-- Finite signed polynomial inside the original moment integral, for every shift. -/
noncomputable def Family.nodeIntegrand (f : Family) (d n : ℕ) (x u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d+1), ((d.choose k : ℝ) * ((n+k).factorial : ℝ) /
    ((2*(n+k)).factorial : ℝ) * x^k) * (u^(2*(n+k)) * f.kernel u)

theorem Family.eval_as_integral (f : Family) (d n : ℕ) (x : ℝ) :
    (jensenPoly f.gamma d n).eval x = ∫ u in Set.Ioi (0 : ℝ), f.nodeIntegrand d n x u := by
  rw [jensenPoly_eval_eq]
  unfold Family.nodeIntegrand
  rw [integral_finsetSum _ (fun k _ => (moment_integrable f (n+k)).const_mul _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, f.normalize]
  unfold Family.moment
  ring

/-- Split at a physical integration coordinate. Both pieces use the same signed kernel. -/
theorem Family.eval_split (f : Family) (d n : ℕ) (x T : ℝ) (hT : 0 ≤ T) :
    (jensenPoly f.gamma d n).eval x =
      (∫ u in Set.Ioc 0 T, f.nodeIntegrand d n x u) +
      (∫ u in Set.Ioi T, f.nodeIntegrand d n x u) := by
  have hi : IntegrableOn (f.nodeIntegrand d n x) (Set.Ioi 0) :=
    integrable_finsetSum _ (fun k _ => (moment_integrable f (n+k)).const_mul _)
  rw [f.eval_as_integral, ← Set.Ioc_union_Ioi_eq_Ioi hT,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi hT))]

theorem Family.base (f : Family) (m : ℕ) (hm : 1 ≤ m) (h : m ≤ 12) :
    IsHyperbolicRealPoly (jensenPoly f.gamma m 0) := by
  cases f with
  | xi => exact XiRow0Deg9To12JensenTheorem.xi_all_deg_le_12_jensen_hyperbolic_row0 m hm h
  | chi4 => exact Chi4Row0Deg9To12JensenTheorem.chi4_all_deg_le_12_jensen_hyperbolic_row0 m hm h
  | chi12 => exact Chi12Row0Deg9To12JensenTheorem.chi12_all_deg_le_12_jensen_hyperbolic_row0 m hm h

theorem Family.base_triangle (f : Family) (d n : ℕ) (hd : 1 ≤ d) (h : d+n ≤ 12) :
    IsHyperbolicRealPoly (jensenPoly f.gamma d n) :=
  shifted_of_diagonal d n (f.positive _).ne' (f.base _ (by lia) h)

theorem Family.tail (f : Family) (d : ℕ) (hd : 1 ≤ d) :
    ∃ N : ℕ, ∀ n ≥ N, IsHyperbolicRealPoly (jensenPoly f.gamma d n) := by
  cases f with
  | xi => exact AllDegreeGORZFlagshipTheorems.xi_gorz_all_deg_eventually_hyperbolic d hd
  | chi4 => exact AllDegreeGORZFlagshipTheorems.chi4_gorz_all_deg_eventually_hyperbolic d hd
  | chi12 => exact AllDegreeGORZFlagshipTheorems.chi12_gorz_all_deg_eventually_hyperbolic d hd

/-- The cutoff is paired with its own tail proof, including the equality case. -/
noncomputable def Family.cutoff (f : Family) (d : ℕ) (hd : 1 ≤ d) : ℕ :=
  Classical.choose (f.tail d hd)

theorem Family.cutoff_spec (f : Family) (d : ℕ) (hd : 1 ≤ d) :
    ∀ n ≥ f.cutoff d hd, IsHyperbolicRealPoly (jensenPoly f.gamma d n) :=
  Classical.choose_spec (f.tail d hd)

theorem Family.from_prefix (f : Family) (d : ℕ) (hd : 5 ≤ d)
    (prefixRows : ∀ n < f.cutoff d (by lia), IsHyperbolicRealPoly (jensenPoly f.gamma d n)) :
    ∀ n, IsHyperbolicRealPoly (jensenPoly f.gamma d n) := by
  intro n
  by_cases hn : n < f.cutoff d (by lia)
  · exact prefixRows n hn
  · exact f.cutoff_spec d (by lia) n (Nat.le_of_not_lt hn)

/-- For one prescribed degree only this finite segment of diagonal certificates is needed. -/
theorem Family.prefix_from_nodes (f : Family) (d : ℕ) (hd : 5 ≤ d)
    (supply : ∀ m, 13 ≤ m → d ≤ m → m < d + f.cutoff d (by lia) →
      Nonempty (NodeCertificate f.gamma m 0)) :
    ∀ n < f.cutoff d (by lia), IsHyperbolicRealPoly (jensenPoly f.gamma d n) := by
  intro n hn
  by_cases h : d+n ≤ 12
  · exact f.base_triangle d n (by lia) h
  · obtain ⟨c⟩ := supply (d+n) (by lia) (by lia) (by lia)
    exact shifted_of_diagonal d n (f.positive _).ne' (c.sound (f.positive _).ne')

theorem Family.global_from_high_rows (f : Family)
    (high : ∀ m ≥ 13, IsHyperbolicRealPoly (jensenPoly f.gamma m 0)) :
    AllJensenHyperbolicContract f.gamma := by
  intro d n hd
  apply shifted_of_diagonal d n (f.positive _).ne'
  by_cases h : d+n ≤ 12
  · exact f.base _ (by lia) h
  · exact high _ (by lia)

/-- At each node the core has the required sign with enough room for the entire tail.
    Both the split position and the error allowance may depend on the degree and node. -/
theorem Family.all_from_split_margins (f : Family)
    (bounds : ∀ m ≥ 13, ∃ x T ε : ℕ → ℝ, (∀ j < m, x j < x (j+1)) ∧
      ∀ j ≤ m, 0 ≤ T j ∧
        |∫ u in Set.Ioi (T j), f.nodeIntegrand m 0 (x j) u| ≤ ε j ∧
        (let c := ∫ u in Set.Ioc 0 (T j), f.nodeIntegrand m 0 (x j) u
         ((m-j)%2 = 0 → ε j < c) ∧ ((m-j)%2 ≠ 0 → c < -ε j))) :
    AllJensenHyperbolicContract f.gamma := by
  apply f.global_from_high_rows
  intro m hm
  obtain ⟨x, T, ε, hinc, h⟩ := bounds m hm
  obtain ⟨hne, hdeg⟩ := jensenPoly_ne_zero_and_natDegree
    (γ := f.gamma) (n := 0) (d := m) (f.positive _).ne'
  apply isHyperbolicRealPoly_of_strict_sign_alternation hne hdeg x hinc
  intro j hj
  obtain ⟨hT, htail, hpos, hneg⟩ := h j hj
  rw [f.eval_split m 0 (x j) (T j) hT]
  obtain ⟨hl, hu⟩ := abs_le.mp htail
  constructor
  · intro he
    linarith [hpos he]
  · intro ho
    linarith [hneg ho]

/-- The uniform analytic input only compares the newest moment with earlier ones. -/
theorem Family.all_from_moment_placement (f : Family)
    (place : ∀ m ≥ 13, ∃ x : ℕ → ℝ, (∀ j ≤ m, x j < 0) ∧
      (∀ j < m, x j < x (j+1)) ∧
      ∀ j ≤ m, (Even j → topCut f.gamma m 0 (x j) < f.gamma m) ∧
        (Odd j → f.gamma m < topCut f.gamma m 0 (x j))) :
    AllJensenHyperbolicContract f.gamma := by
  apply f.global_from_high_rows
  intro m hm
  obtain ⟨x, hn, hi, hb⟩ := place m hm
  exact hyperbolic_of_topCuts (f.positive _).ne' x hn hi (by simpa only [Nat.zero_add] using hb)

theorem Family.global_from_nodes (f : Family)
    (supply : ∀ m ≥ 13, Nonempty (NodeCertificate f.gamma m 0)) :
    (∀ m ≥ 13, IsHyperbolicRealPoly (jensenPoly f.gamma m 0)) ∧
    AllJensenHyperbolicContract f.gamma := by
  constructor
  · intro m hm
    obtain ⟨c⟩ := supply m hm
    exact c.sound (f.positive _).ne'
  · exact f.global_from_high_rows (fun m hm => (supply m hm).some.sound (f.positive _).ne')

/-- A limit of strictly separated arithmetic witnesses can have coincident roots. -/
theorem row0_of_approximating_nodes {γ : ℕ → ℝ} {d : ℕ} (hd : γ d ≠ 0)
    (g : ℕ → ℕ → ℝ) (lead : ∀ t, g t d ≠ 0)
    (cert : ∀ t, Nonempty (NodeCertificate (g t) d 0))
    (conv : ∀ k ≤ d, Filter.Tendsto (fun t => g t k) Filter.atTop (nhds (γ k))) :
    IsHyperbolicRealPoly (jensenPoly γ d 0) := by
  have exactDeg := jensenPoly_ne_zero_and_natDegree (n := 0) (d := d) (γ := γ) (by simpa using hd)
  apply PolarDerivAndSzegoEngine.hurwitz_poly_of_coeff_tendsto
    (P_seq := fun t => jensenPoly (g t) d 0) (D := d) _ exactDeg.2.le exactDeg.1
  · intro k hk
    simp only [jensenPoly_coeff, hk, ite_true, Nat.zero_add]
    exact Filter.Tendsto.const_mul _ (conv k hk)
  · apply Filter.Eventually.of_forall
    intro t
    exact (cert t).some.sound (by simpa using lead t)
  · intro t
    exact (jensenPoly_ne_zero_and_natDegree (n := 0) (d := d) (γ := g t) (by simpa using lead t)).2.le

end

#print axioms jensen_derivative
#print axioms shifted_of_diagonal
#print axioms node_bounds
#print axioms NodeCertificate.sound
#print axioms eval_topCut
#print axioms hyperbolic_of_topCuts
#print axioms Family.positive
#print axioms Family.normalize
#print axioms Family.eval_as_integral
#print axioms Family.eval_split
#print axioms Family.base
#print axioms Family.base_triangle
#print axioms Family.tail
#print axioms Family.cutoff_spec
#print axioms Family.from_prefix
#print axioms Family.prefix_from_nodes
#print axioms Family.global_from_high_rows
#print axioms Family.all_from_split_margins
#print axioms Family.all_from_moment_placement
#print axioms Family.global_from_nodes
#print axioms row0_of_approximating_nodes

-- ============================================================================
-- SECTION: RECIPROCAL JENSEN CRITICAL-POINT & ASSOCIATED-LAGUERRE KERNEL BRIDGE (`GRH52c`)
-- ============================================================================

@[expose] public section

/-- Reciprocal (reversed-coefficient) Jensen polynomial `R_{d,n}(u) = ∑_{j=0}^d C(d,j) γ(n+d-j) u^j`,
    satisfying `t^d R_{d,n}(1/t) = J_{d,n}(t)`. -/
noncomputable def recipJensenPoly (γ : ℕ → ℝ) (d n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((Nat.choose d j : ℝ) * γ (n + d - j)) * Polynomial.X ^ j

lemma recipJensenPoly_coeff (γ : ℕ → ℝ) (d n k : ℕ) :
    (recipJensenPoly γ d n).coeff k =
      if k ≤ d then (Nat.choose d k : ℝ) * γ (n + d - k) else 0 := by
  unfold recipJensenPoly
  change Polynomial.lcoeff ℝ k (∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((Nat.choose d j : ℝ) * γ (n + d - j)) * (Polynomial.X : Polynomial ℝ) ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) hk
  · simp only [hkd, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hne : j ≠ k := fun h => hkd (h ▸ hj_le)
    simp [hne.symm]

private lemma poly_eval_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma recipJensenPoly_eval_eq (γ : ℕ → ℝ) (d n : ℕ) (x : ℝ) :
    (recipJensenPoly γ d n).eval x =
      ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * γ (n + d - j) * x ^ j := by
  unfold recipJensenPoly
  rw [poly_eval_sum]
  refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]

lemma recipJensenPoly_ne_zero_and_natDegree {γ : ℕ → ℝ} {d n : ℕ} (hconst : γ n ≠ 0) :
    recipJensenPoly γ d n ≠ 0 ∧ (recipJensenPoly γ d n).natDegree = d := by
  have hcd : (recipJensenPoly γ d n).coeff d = γ n := by
    rw [recipJensenPoly_coeff]
    simp [Nat.choose_self]
  have hne : recipJensenPoly γ d n ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hcd
    exact hconst hcd.symm
  have hle : (recipJensenPoly γ d n).natDegree ≤ d :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      rw [recipJensenPoly_coeff]
      simp [not_le_of_gt hm]
  have hge : d ≤ (recipJensenPoly γ d n).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcd]; exact hconst)
  exact ⟨hne, le_antisymm hle hge⟩

lemma recipJensenPoly_derivative (γ : ℕ → ℝ) (d n : ℕ) :
    (recipJensenPoly γ (d + 1) n).derivative =
      C ((d + 1 : ℕ) : ℝ) * recipJensenPoly γ d n := by
  ext k
  rw [coeff_derivative, coeff_C_mul, recipJensenPoly_coeff, recipJensenPoly_coeff]
  by_cases hk : k ≤ d
  · simp only [hk, Nat.succ_le_succ hk, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have h : ((d : ℝ) + 1) * (d.choose k : ℝ) =
        ((d + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq d k
    have hsub : n + (d + 1) - (k + 1) = n + d - k := by lia
    rw [hsub]
    linear_combination -(γ (n + d - k) * h)
  · have hk1 : ¬ k + 1 ≤ d + 1 := fun h => hk (Nat.le_of_succ_le_succ h)
    simp only [hk, hk1, ↓reduceIte, zero_mul, mul_zero]

lemma recipJensenPoly_eval_reciprocal (γ : ℕ → ℝ) (d n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    t ^ d * (recipJensenPoly γ d n).eval (1 / t) = (jensenPoly γ d n).eval t := by
  rw [recipJensenPoly_eval_eq, jensenPoly_eval_eq, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j => t ^ d * ((Nat.choose d j : ℝ) * γ (n + d - j) * (1 / t) ^ j)) (d + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hj_sub : d + 1 - 1 - j = d - j := by lia
  rw [hj_sub, Nat.choose_symm hjd, show n + d - (d - j) = n + j by lia]
  have hpow : t ^ d * (1 / t) ^ (d - j) = t ^ j := by
    calc t ^ d * (1 / t) ^ (d - j)
        = (t ^ j * t ^ (d - j)) * (1 / t) ^ (d - j) := by
            rw [← pow_add, show j + (d - j) = d by lia]
      _ = t ^ j * (t * (1 / t)) ^ (d - j) := by rw [mul_pow]; ring
      _ = t ^ j := by rw [mul_one_div_cancel ht, one_pow, mul_one]
  calc t ^ d * ((Nat.choose d j : ℝ) * γ (n + j) * (1 / t) ^ (d - j))
      = (Nat.choose d j : ℝ) * γ (n + j) * (t ^ d * (1 / t) ^ (d - j)) := by ring
    _ = (Nat.choose d j : ℝ) * γ (n + j) * t ^ j := by rw [hpow]

/-- All-degree reciprocal critical-point and alternating node-threshold hyperbolicity bridge (`GRH52c.1`). -/
theorem reciprocal_criticalPoint_and_nodeThreshold_hyperbolicity_iff :
    (∀ (γ : ℕ → ℝ) (d n : ℕ) {t : ℝ}, t ≠ 0 →
      t ^ d * (recipJensenPoly γ d n).eval (1 / t) = (jensenPoly γ d n).eval t) ∧
    (∀ (γ : ℕ → ℝ) (d n : ℕ),
      (recipJensenPoly γ (d + 1) n).derivative =
        C ((d + 1 : ℕ) : ℝ) * recipJensenPoly γ d n) ∧
    (∀ (γ : ℕ → ℝ) (d n : ℕ) (u : ℕ → ℝ),
      γ (n + d) ≠ 0 →
      (∀ k : ℕ, k ≤ d → 0 < u k) →
      (∀ k : ℕ, k < d → u k < u (k + 1)) →
      (∀ k : ℕ, k ≤ d →
        (k % 2 = 0 → 0 < (recipJensenPoly γ d n).eval (u k)) ∧
        (k % 2 ≠ 0 → (recipJensenPoly γ d n).eval (u k) < 0)) →
      IsHyperbolicRealPoly (jensenPoly γ d n)) ∧
    (∀ (γ : ℕ → ℝ) (d n : ℕ) (v : ℕ → ℝ),
      γ n ≠ 0 →
      (∀ j : ℕ, j < d → v j < v (j + 1)) →
      (∀ j : ℕ, j ≤ d →
        ((d - j) % 2 = 0 → 0 < (recipJensenPoly γ d n).eval (v j)) ∧
        ((d - j) % 2 ≠ 0 → (recipJensenPoly γ d n).eval (v j) < 0)) →
      IsHyperbolicRealPoly (recipJensenPoly γ d n)) := by
  refine ⟨fun γ d n t ht => recipJensenPoly_eval_reciprocal γ d n ht,
    recipJensenPoly_derivative,
    fun γ d n u hlead hu_pos hu_inc hsign => ?_,
    fun γ d n v hconst hv_inc hsign => ?_⟩
  · obtain ⟨hn, hd⟩ := jensenPoly_ne_zero_and_natDegree hlead
    let x : ℕ → ℝ := fun j => 1 / u (d - j)
    refine isHyperbolicRealPoly_of_strict_sign_alternation hn hd x ?_ ?_
    · intro j hj
      dsimp only [x]
      have hlt_u : u (d - (j + 1)) < u (d - j) := by
        have hstep := hu_inc (d - (j + 1)) (by lia)
        rwa [show d - (j + 1) + 1 = d - j by lia] at hstep
      exact one_div_lt_one_div_of_lt (hu_pos (d - (j + 1)) (by lia)) hlt_u
    · intro j hj
      have hxj_pos : 0 < x j := one_div_pos.mpr (hu_pos (d - j) (by lia))
      have hrec := recipJensenPoly_eval_reciprocal γ d n hxj_pos.ne'
      rw [one_div_one_div] at hrec
      rw [← hrec]
      have hpow_pos : 0 < x j ^ d := pow_pos hxj_pos d
      constructor
      · intro hev
        exact mul_pos hpow_pos ((hsign (d - j) (by lia)).1 hev)
      · intro hodd
        exact mul_neg_of_pos_of_neg hpow_pos ((hsign (d - j) (by lia)).2 hodd)
  · obtain ⟨hn, hd⟩ := recipJensenPoly_ne_zero_and_natDegree (d := d) (n := n) hconst
    exact isHyperbolicRealPoly_of_strict_sign_alternation hn hd v hv_inc hsign

/-- Associated-Laguerre polynomial `L_d^{(n)}(t) = ∑_{j=0}^d (-1)^j C(d+n, d-j) / j! * t^j`
    in exact discrete combinatorial form. -/
noncomputable def assocLaguerrePoly (d n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (((-1 : ℝ) ^ j * (Nat.choose (d + n) (d - j) : ℝ)) / (Nat.factorial j : ℝ)) *
      Polynomial.X ^ j

/-- All-`(d, n)` Associated-Laguerre polynomial identity & signed-kernel `Family.eval_split` bridge (`GRH52c.2`). -/
theorem jensen_associatedLaguerre_signedKernel_split_bridge :
    (∀ n : ℕ, assocLaguerrePoly 0 n = 1) ∧
    (∀ d n : ℕ, (assocLaguerrePoly d n).coeff 0 = (Nat.choose (d + n) d : ℝ)) ∧
    (∀ (d n : ℕ) (x t : ℝ),
      ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * (x ^ (n + j) * t ^ j) =
        x ^ n * (1 + x * t) ^ d) ∧
    (∀ (f : Family) (d n : ℕ) (x T : ℝ), 0 ≤ T →
      (jensenPoly f.gamma d n).eval x =
        (∫ u in Set.Ioc 0 T, f.nodeIntegrand d n x u) +
        (∫ u in Set.Ioi T, f.nodeIntegrand d n x u)) ∧
    (∀ (f : Family) (d n : ℕ), NodeCertificate f.gamma d n →
      IsHyperbolicRealPoly (jensenPoly f.gamma d n)) := by
  refine ⟨fun n => ?_, fun d n => ?_, fun d n x t => ?_,
    fun f d n x T hT => f.eval_split d n x T hT, fun f d n c => ?_⟩
  · unfold assocLaguerrePoly
    simp
  · unfold assocLaguerrePoly
    change Polynomial.lcoeff ℝ 0 (∑ j ∈ Finset.range (d + 1),
      Polynomial.C (((-1 : ℝ) ^ j * (Nat.choose (d + n) (d - j) : ℝ)) / (Nat.factorial j : ℝ)) *
        (Polynomial.X : Polynomial ℝ) ^ j) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h0
  · have hbin : (1 + x * t) ^ d =
        ∑ j ∈ Finset.range (d + 1), (x * t) ^ j * 1 ^ (d - j) * (Nat.choose d j : ℝ) := by
      rw [add_comm 1 (x * t)]
      exact add_pow (x * t) 1 d
    have hmul := congrArg (fun z : ℝ => x ^ n * z) hbin
    rw [Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hmul.symm
    rw [one_pow, mul_one, mul_pow, pow_add]
    ring
  · exact c.sound (f.positive (n + d)).ne'

end

#print axioms reciprocal_criticalPoint_and_nodeThreshold_hyperbolicity_iff
#print axioms jensen_associatedLaguerre_signedKernel_split_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge


