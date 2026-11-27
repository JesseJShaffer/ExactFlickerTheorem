module

public import RiemannHypothesis.Research.MaloSchurInterlacingAndHigherTuranRow0Engine
public import RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems
public import RiemannHypothesis.Research.XiRow0Deg9To12JensenTheorem
public import RiemannHypothesis.Research.Chi4Row0Deg9To12JensenTheorem
public import RiemannHypothesis.Research.Chi12Row0Deg9To12JensenTheorem
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PrefixGoal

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
  have card := (PolarDerivAndSzegoEngine.real_splits_of_hyperbolic hP).natDegree_eq_card_roots
  have bound := P.card_roots_le_derivative
  have split : P.derivative.Splits := splits_iff_card_roots.mpr (by
    apply le_antisymm (card_roots' _)
    rw [natDegree_derivative]
    lia)
  have nz : P.derivative ≠ 0 := by
    intro hz
    have hcon := eq_C_of_derivative_eq_zero hz
    have hd := congrArg natDegree hcon
    simp at hd
    lia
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

end ExactFlickerTheorem.Research.PrefixGoal
