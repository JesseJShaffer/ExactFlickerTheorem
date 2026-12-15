module

public import RiemannHypothesis.Research.V357AnalyticSeamConsolidation.SmoothstepW11W13AndPoleSubReceiver

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
@[expose] public noncomputable section
open MeasureTheory Finset DirectRHHratioAutoSqueezeFejer
open Operations.ReciprocityRules.ComplexReciprocalRules
open scoped Topology

def emBoundarySum (m : ℕ) (s : ℂ) (a b K : ℕ) : ℂ :=
  ∑ k ∈ Ico (m+1) K, (bernoulli (k+1):ℂ)/(k+1).factorial *
    ∑ j ∈ Icc (m+1) (min k (2*m+1)), (k.choose j:ℂ) *
      (-1)^(k-j) * rising s (k-j) / ((b:ℂ)-a)^j *
      (rampJet m j 0 * (a:ℂ)^(-s-↑(k-j)) - rampJet m j 1 * (b:ℂ)^(-s-↑(k-j)))
theorem no_low_jump {m a b K : ℕ} (s : ℂ) (h : K ≤ m+1) :
    emBoundarySum m s a b K = 0 := by
  simp [emBoundarySum,Ico_eq_empty_of_le h]
def panelCost (m : ℕ) (a W p : ℝ) :=
  ∑ i ∈ range 16, drop16 m i * ((gridX a W i)^(1-p)/(p-1))
def offPanel (m : ℕ) (s : ℂ) (a W : ℝ) (K : ℕ) :=
  ∫ x in Set.Ioi a, (missingWeight m a W x:ℂ)*radial s K x
theorem offPanel_le {m K : ℕ} {a W : ℝ} (hm : m = 4 ∨ m = 5 ∨ m = 6)
    (ha : 0 < a) (hw : 0 < W) (s : ℂ) (hs : 1/2 < s.re) (hk : 2 ≤ K) (he : Even K) :
    ‖offPanel m s a W K‖ ≤ bernRadius K * panelCost m a W (s.re+K) := by
  let p := s.re + K
  let C := (bernRadius K:ℝ)
  have hp : 1 < p := by
    have : (2:ℝ) ≤ K := by exact_mod_cast hk
    unfold p
    linarith
  have hc : 0 ≤ C := by unfold C bernRadius; positivity
  have hg (i : ℕ) : a ≤ gridX a W i := le_add_of_nonneg_left (by positivity)
  let g (i : ℕ) := (Set.Ioi (gridX a W i)).indicator (fun x : ℝ => x^(-p))
  have hi (i : ℕ) : Integrable (g i) (volume.restrict (Set.Ioi a)) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) (ha.trans_le (hg i))).integrable_indicator
      measurableSet_Ioi).mono_measure Measure.restrict_le_self
  have hint (i : ℕ) : (∫ x in Set.Ioi a, g i x) = (gridX a W i)^(1-p)/(p-1) := by
    unfold g
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (hg i)),
      integral_Ioi_rpow_of_lt (by linarith) (ha.trans_le (hg i)), show -p+1=1-p by ring,
      show 1-p = -(p-1) by ring, neg_div_neg_eq]
  have hsum (i : ℕ) (_ : i ∈ range 16) :=
    (hi i).const_mul (drop16 m i)
  refine le_trans (norm_integral_le_of_norm_le
    ((integrable_finsetSum _ hsum).const_mul C) ?_) ?_
  swap
  · rw [integral_const_mul,integral_finsetSum _ hsum]
    exact le_of_eq (congrArg (C * ·) (sum_congr rfl fun i _ => by
      rw [integral_const_mul,hint]))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : a < x := hx
  have hxp := ha.trans hx'
  unfold radial
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos hxp,
    Complex.sub_re,Complex.neg_re,Complex.natCast_re]
  rw [show -s.re-K = -p by unfold p; ring]
  refine (mul_le_mul (panel_cover hm hw hx')
    (mul_le_mul_of_nonneg_right (kernel_le hk he x) (Real.rpow_nonneg hxp.le _))
      (by positivity) ((abs_nonneg _).trans (panel_cover hm hw hx'))).trans ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  unfold g C
  simp only [Set.indicator,Set.mem_Ioi]
  split <;> ring

def jetIntegral (m : ℕ) (s : ℂ) (a W : ℝ) (K j : ℕ) :=
  ∫ u : ℝ in (0:ℝ)..1, (rampJet m j u:ℂ) * (periodicKernel K (W*u+a):ℂ) *
    ((W*u+a:ℝ):ℂ)^(-s-↑(K-j))
theorem jet_bound {K : ℕ} {a W : ℝ} (m j : ℕ) (ha : 0 < a) (hw : 0 < W)
    (s : ℂ) (hs : 1/2 < s.re) (hk : 2 ≤ K) (he : Even K) :
    ‖jetIntegral m s a W K j‖ ≤ (bernRadius K:ℝ) * (Real.sqrt (rampEnergy m j) *
      Real.sqrt (powerEnergy a W (s.re+↑(K-j)))) := by
  let p := s.re+↑(K-j)
  let g := fun u : ℝ => (W*u+a)^(-p)
  have hp : 1/2 < p := lt_add_of_lt_of_nonneg hs (by positivity)
  have hpos (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 < W*u+a :=
    add_pos_of_nonneg_of_pos (mul_nonneg hw.le hu.1) ha
  have hc : ContinuousOn g (Set.Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl (hpos u hu).ne'
  have hg : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ g u := fun u hu => Real.rpow_nonneg (hpos u hu).le _
  have hcs := ramp_cs m j hc hg
  unfold g at hcs
  rw [power_energy_exact ha hw hp] at hcs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcs (show (0:ℝ) ≤ bernRadius K by
    unfold bernRadius; positivity))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
  · apply Filter.Eventually.of_forall
    intro u hu
    have ht : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (hpos u ht),Complex.sub_re,Complex.neg_re,Complex.natCast_re]
    rw [show -s.re-↑(K-j) = -p by unfold p; ring, ← mul_assoc (bernRadius K:ℝ),mul_comm _ |rampJet m j u|]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (kernel_le hk he _) (abs_nonneg _))
      (hg u ht)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((rampJet_continuous m j).abs.continuousOn.mul hc)

def multiplier (s : ℂ) (W : ℝ) (K j : ℕ) :=
  (K.choose j:ℂ) * (-1)^(K-j) * rising s (K-j) / (W:ℂ)^(j-1)
def mixedTail (m : ℕ) (s : ℂ) (a W : ℝ) (K : ℕ) :=
  ∑ j ∈ Icc 1 (min K (2*m+1)), multiplier s W K j * jetIntegral m s a W K j
def mixedCost (m : ℕ) (s : ℂ) (a W : ℝ) (K : ℕ) :=
  ∑ j ∈ Icc 1 (min K (2*m+1)), ‖multiplier s W K j‖ * ((bernRadius K:ℝ) *
    (Real.sqrt (rampEnergy m j)*Real.sqrt (powerEnergy a W (s.re+↑(K-j)))))
def emRadius (m : ℕ) (s : ℂ) (a b K : ℕ) :=
  ‖rising s K‖ * ((bernRadius K:ℝ)*panelCost m a (b-a:ℝ) (s.re+K)) +
    mixedCost m s a (b-a:ℝ) K
def emNonCircularBound (m : ℕ) (s : ℂ) (a b K : ℕ) :=
  ‖emBoundarySum m s a b K‖ + emRadius m s a b K
def damped (m : ℕ) (s : ℂ) (a W : ℝ) (K : ℕ) (x : ℝ) :=
  (rampJet m 0 (min 1 ((x-a)/W)):ℂ)*radial s K x

theorem radial_int {a : ℕ} {s : ℂ} {K : ℕ} (ha : 0 < a) (hs : 1/2 < s.re)
    (hk : 3 ≤ K) (he : Even K) : IntegrableOn (radial s K) (Set.Ioi (a:ℝ)) := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have he' : -s.re-K < -1 := by
    have : (3:ℝ) ≤ K := by exact_mod_cast hk
    linarith
  refine ((integrableOn_Ioi_rpow_of_lt he' hp).integrable.const_mul (bernRadius K:ℝ)).mono'
    (radial_meas s K).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have ht : 0 < x := hp.trans hx
  simp only [radial,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.neg_re,Complex.natCast_re]
  exact mul_le_mul_of_nonneg_right (kernel_le (by linarith) he _) (by positivity)

theorem radial_diff {a : ℕ} {s : ℂ} {K : ℕ} (ha : 0 < a) (hs : 1/2 < s.re)
    (hk : 3 ≤ K) (he : Even K) :
    DifferentiableAt ℂ (fun w => ∫ x in Set.Ioi (a:ℝ), radial w K x) s := by
  let F' := fun (w : ℂ) (x : ℝ) => -(radial w K x * Complex.log x)
  have H : {w : ℂ | 1/2 < w.re} ∈ 𝓝 s := Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds hs)
  have h₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h₂ : (3:ℝ) ≤ K := by exact_mod_cast hk
  have hb := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1)
    (by linarith : (0:ℝ) < a)).integrable.const_mul (bernRadius K:ℝ)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun w => radial w K) (F' := F')
    H (Filter.Eventually.of_forall fun w => (radial_meas w K).aestronglyMeasurable)
    (radial_int ha hs hk he)
    (((radial_meas s K).mul (Complex.measurable_log.comp Complex.measurable_ofReal)).neg.aestronglyMeasurable)
    ?_ hb ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 1 ≤ x := h₁.trans (le_of_lt hx)
    have hp : 0 < x := by linarith
    intro w hw
    change 1/2 < w.re at hw
    simp only [F',radial,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.sub_re,Complex.neg_re,Complex.natCast_re,
      ← Complex.ofReal_log hp.le,abs_of_nonneg (Real.log_nonneg hx')]
    rw [mul_assoc]
    refine mul_le_mul (kernel_le (by linarith) he _) ?_ (by have := Real.log_nonneg hx'; positivity)
      (by unfold bernRadius; positivity)
    refine (mul_le_mul_of_nonneg_left (Real.log_le_self hp.le) (by positivity :
      0 ≤ x^(-w.re-K))).trans ?_
    rw [← Real.rpow_add_one hp.ne']
    exact Real.rpow_le_rpow_of_exponent_le hx' (by linarith)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro w _
    have hx' : 0 < x := lt_of_le_of_lt (by linarith : (0:ℝ) ≤ a) hx
    convert (((hasDerivAt_id' w).neg.sub_const (K:ℂ)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx'.ne'))).const_mul (periodicKernel K x:ℂ) using 1
    · rfl
    unfold F' radial
    simp only [Pi.neg_apply]
    ring

def regularEM (a K : ℕ) (w : ℂ) :=
  (a:ℂ)^(1-w)+(w-1)*(baseRegular a K w - rising w K * ∫ x in Set.Ioi (a:ℝ), radial w K x)
theorem regular_eq (a K : ℕ) {w : ℂ} (hw : w ≠ 1) :
    regularEM a K w = (w-1)*emPlain a K w := by
  unfold regularEM emPlain emBase
  have := sub_ne_zero.mpr hw
  field_simp
  ring

theorem regular_diff {a K : ℕ} (ha : 0 < a) (hk : 3 ≤ K) (he : Even K) :
    DifferentiableOn ℂ (regularEM a K) {w : ℂ | 1/2 < w.re} := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  have hR (n : ℕ) : DifferentiableAt ℂ (fun s => rising s n) w := by
    unfold rising
    fun_prop
  have hc : (a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hB : DifferentiableAt ℂ (baseRegular a K) w := by
    unfold baseRegular unitSeries
    apply DifferentiableAt.add
    · apply DifferentiableAt.fun_sum
      intro i hi
      exact (differentiableAt_id.neg).const_cpow
        (.inl (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp hi).1)))
    · apply DifferentiableAt.fun_sum
      intro k _
      exact ((hR k).const_mul _).mul
        ((differentiableAt_id.neg.sub_const _).const_cpow (.inl hc))
  exact ((differentiableAt_const _).sub differentiableAt_id |>.const_cpow (.inl hc)).add
    ((differentiableAt_id.sub_const _).mul (hB.sub ((hR K).mul (radial_diff ha hw hk he))))
theorem cell_deriv {w : ℂ} (hw : 1 < w.re) (n K : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cellPrimitive w n K)
      (((bernoulliFun K (x-n):ℂ)/K.factorial)*rising w K*(x:ℂ)^(-w-K)) x := by
  induction K with
  | zero =>
    have hm : -w ≠ -1 := by intro e; simp at e; rw [e] at hw; simp at hw
    unfold cellPrimitive unitSeries
    simpa [rising,bernoulliFun_zero] using
      hasDerivAt_ofReal_cpow_const' hx.ne' hm
  | succ k ih =>
    have hk : -w - (k:ℂ) ≠ 0 := by
      intro e
      have h := congrArg Complex.re e
      simp at h
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hb := ((hasDerivAt_bernoulliFun (k+1) (x-n)).comp x
      ((hasDerivAt_id' x).sub_const (n:ℝ))).ofReal_comp
    have hd := ih.sub (((hb.div_const ((k+1).factorial:ℂ)).mul_const (rising w k)).mul
      (hasDerivAt_ofReal_cpow_const hx.ne' hk))
    unfold cellPrimitive unitSeries at hd ⊢
    simp only [sum_range_succ, ← sub_sub]
    convert hd using 1
    · rfl
    simp only [rising,prod_range_succ,Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.add_sub_cancel,Complex.ofReal_mul,Complex.ofReal_one,
      Complex.ofReal_add,Complex.ofReal_natCast,Function.comp_apply,sub_add_eq_sub_sub]
    field_simp
    ring
theorem unit_step {n K : ℕ} (hn : 0 < n) (hk : 3 ≤ K) (he : Even K) {w : ℂ}
    (hw : 1 < w.re) : emBase n K w - emBase (n+1) K w =
    rising w K * ∫ x : ℝ in (n:ℝ)..↑(n+1), radial w K x := by
  have hl : (n:ℝ) ≤ ↑(n+1) := by simp
  have hi := radial_int hn (show 1/2 < w.re by linarith) hk he
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=cellPrimitive w n K)]
  · unfold emBase baseRegular cellPrimitive
    rw [sum_Icc_succ_top (by linarith : 1 ≤ n+1), sub_self,
      show (↑(n+1:ℕ):ℝ)-n=1 by push_cast; ring, unitSeries_jump (by linarith),
      show -w+1 = 1-w by ring, show w-1 = -(1-w) by ring]
    push_cast
    simp only [div_neg_eq_neg_div]
    ring
  · rw [Set.uIcc_of_le hl]
    intro x hx
    have hr : 0 < x := lt_of_lt_of_le (by exact_mod_cast hn) hx.1
    have hb : bernoulliFun K (Int.fract x) = bernoulliFun K (x-n) := by
      rcases lt_or_eq_of_le hx.2 with lt|eq
      · rw [← Int.fract_sub_natCast x n,Int.fract_eq_self.mpr
          ⟨sub_nonneg.mpr hx.1,by push_cast at lt; linarith⟩]
      · rw [eq,Int.fract_natCast,show (↑(n+1:ℕ):ℝ)-n=1 by push_cast; ring,
          bernoulliFun_endpoints_eq_of_ne_one (by linarith)]
    convert cell_deriv hw n K hr using 1
    simp only [radial,periodicKernel,hb,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr
      (hi.mono_set Set.Ioc_subset_Ioi_self)).const_mul _

/-- The only quadrature input is the finite tapered ramp. -/
structure EMData (m : ℕ) (s : ℂ) (a b K : ℕ) : Prop where
  taper : m = 4 ∨ m = 5 ∨ m = 6
  order : m+1 ≤ K
  even : Even K
  start : 0 < a
  width : a < b
  strip : 1/2 < s.re
  away : s ≠ 1
  finiteRamp : taperedHead s (sampledRamp m a b) b =
    emBase a K s + poleIntegralIBP m s a b - emBoundarySum m s a b K -
    rising s K * (∫ x in Set.Ioi (a:ℝ), damped m s a (b-a:ℝ) K x) -
    mixedTail m s a (b-a:ℝ) K
variable {m a b K : ℕ} {s : ℂ}

theorem plain_of_unit_step (ha : 0 < a) (hk : 3 ≤ K) (he : Even K) {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w = emPlain a K w := by
  have hc : ∀ n : ℕ, a ≤ n → emPlain n K w = emPlain a K w := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      have hi (k : ℕ) (hka : a ≤ k) :=
        radial_int (ha.trans_le hka) (show 1/2 < w.re by linarith) hk he
      have hsum := intervalIntegral.integral_interval_add_Ioi (hi n hn)
        (hi (n+1) (Nat.le_succ_of_le hn))
      have e := unit_step (ha.trans_le hn) hk he hw
      unfold emPlain
      rw [← hsum,mul_add,← e]
      ring
  exact tendsto_nhds_unique (emPlain_limit K hw)
    (tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop a).mono fun n hn => (hc n hn).symm))

theorem em_continuation (ha : 0 < a) (hk : 3 ≤ K) (he : Even K)
    (hs : 1/2 < s.re) (h1 : s ≠ 1) : riemannZeta s = emPlain a K s := by
  let U := {z : ℂ | 1/2 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear (1/2)).isPreconnected
  have hr := differentiable_riemannZeta₁.differentiableOn (s:=U) |>.analyticOnNhd ho
  have hh : riemannZeta₁ s = regularEM a K s := by
    refine hr.eqOn_of_preconnected_of_eventuallyEq
      ((regular_diff ha hk he).analyticOnNhd ho) hc
      (show (2:ℂ) ∈ U by simp [U]; norm_num) ?_ hs
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with w hw
    have hn : w ≠ 1 := by rintro rfl; norm_num at hw
    have e := plain_of_unit_step ha hk he hw
    rw [regular_eq _ _ hn,← e,riemannZeta_eq_inv_sub_mul hn,mul_inv_cancel_left₀ (sub_ne_zero.mpr hn)]
  rw [riemannZeta_eq_inv_sub_mul h1,hh,regular_eq _ _ h1,
    inv_mul_cancel_left₀ (sub_ne_zero.mpr h1)]

theorem checked_proxy {Z : ℂ} {ε : ℝ} (h : FiniteEMCheck s Z ε) :
    ‖riemannZeta s - Z‖ ≤ ε := by
  obtain ⟨haS,hs,a,K,ha,hk,he,hc⟩ := h
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hv : 1 < s.re + K := by linarith [show (3:ℝ) ≤ K by exact_mod_cast hk]
  rw [em_continuation ha hk he haS hs]
  unfold emPlain
  rw [sub_right_comm]
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl ?_).trans hc)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have ht := (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + K) < -1) hp).integrable
  refine (norm_integral_le_of_norm_le (ht.const_mul (bernRadius K:ℝ)) ?_).trans_eq ?_
  case refine_2 => rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) hp,
      show -(s.re+K)+1 = 1-(s.re+K) by ring, show 1-(s.re+K) = -(s.re+K-1) by ring,neg_div_neg_eq]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hpos : 0 < x := hp.trans hx
  simp only [radial,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos,Complex.sub_re,Complex.neg_re,Complex.natCast_re]
  rw [show -(s.re+K) = -s.re-K by ring]
  exact mul_le_mul_of_nonneg_right (kernel_le (by linarith) he _) (by positivity)
theorem damped_int (h : EMData m s a b K) :
    IntegrableOn (damped m s a (b-a:ℝ) K) (Set.Ioi (a:ℝ)) := by
  have hk : 3 ≤ K := by rcases h.taper with h'|h'|h' <;> linarith [h.order]
  unfold damped
  refine (radial_int h.start h.strip hk h.even).integrable.bdd_mul (c:=1)
    (Continuous.aestronglyMeasurable (by have := rampJet_continuous m 0; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hw : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast h.width)
  obtain ⟨ht,h0,h1⟩ := ramp_gates h.taper
  have hg : min 1 ((x-a)/((b:ℝ)-a)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg (sub_nonneg.mpr (le_of_lt hx)) hw.le),min_le_left _ _⟩
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [ht hg (Set.right_mem_Icc.mpr zero_le_one) hg.2],
    (ht (Set.left_mem_Icc.mpr zero_le_one) hg hg.1).trans_eq h0⟩

theorem vanishing_boundary_cancellation (h : EMData m s a b K) :
    riemannZeta s - (poleSub m s a b + emBoundarySum m s a b K) =
    -(rising s K * offPanel m s a (b-a:ℝ) K) + mixedTail m s a (b-a:ℝ) K := by
  have he : offPanel m s a (b-a:ℝ) K =
      (∫ x in Set.Ioi (a:ℝ), radial s K x) -
      ∫ x in Set.Ioi (a:ℝ), damped m s a (b-a:ℝ) K x := by
    rw [← integral_sub (radial_int h.start h.strip
      (by rcases h.taper with h'|h'|h' <;> linarith [h.order]) h.even) (damped_int h)]
    unfold offPanel missingWeight damped
    simp only [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
  unfold poleSub
  have hk : 3 ≤ K := by rcases h.taper with h'|h'|h' <;> linarith [h.order]
  rw [em_continuation h.start hk h.even h.strip h.away,h.finiteRamp,he,emPlain]
  ring

theorem zeta_sub_polesub_bc_le (h : EMData m s a b K) :
    ‖riemannZeta s - (poleSub m s a b + emBoundarySum m s a b K)‖ ≤ emRadius m s a b K := by
  have hk : 2 ≤ K := by rcases h.taper with h'|h'|h' <;> linarith [h.order]
  have ha : (0:ℝ) < a := by exact_mod_cast h.start
  have hw : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast h.width)
  rw [vanishing_boundary_cancellation h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_left (offPanel_le h.taper ha hw s h.strip hk h.even) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (jet_bound m j ha hw s h.strip hk h.even) (norm_nonneg _)
theorem zeta_sub_polesub_le_em_noncircular_bound (h : EMData m s a b K) :
    ‖riemannZeta s - poleSub m s a b‖ ≤ emNonCircularBound m s a b K := by
  have he := zeta_sub_polesub_bc_le h
  rw [← sub_sub] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add_left he _).trans_eq (add_comm _ _))

theorem disk_of_checked {H T : ℂ} {e f : ℝ}
    (h : FiniteEMCheck s H e) (g : FiniteEMCheck (2*s) T f) (room : PoleSubFactoredBudget s H T e f) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 :=
  disk_of_proxy_room h.1 (checked_proxy h) (checked_proxy g) room
theorem disk_of_em {K' : ℕ} (h₁ : EMData m s a b K) (h₂ : EMData m (2*s) a b K')
    (room : PoleSubFactoredBudget s (poleSub m s a b) (poleSub m (2*s) a b)
      (emNonCircularBound m s a b K) (emNonCircularBound m (2*s) a b K')) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 :=
  disk_of_polesub_factored_budget_v357 h₁.strip (zeta_sub_polesub_le_em_noncircular_bound h₁)
    (zeta_sub_polesub_le_em_noncircular_bound h₂) room
theorem disk_of_em_bc {K' : ℕ} (h₁ : EMData m s a b K) (h₂ : EMData m (2*s) a b K')
    (room : PoleSubFactoredBudget s
      (poleSub m s a b + emBoundarySum m s a b K)
      (poleSub m (2*s) a b + emBoundarySum m (2*s) a b K')
      (emRadius m s a b K) (emRadius m (2*s) a b K')) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 :=
  disk_of_proxy_room h₁.strip (zeta_sub_polesub_bc_le h₁) (zeta_sub_polesub_bc_le h₂) room

end
end ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
