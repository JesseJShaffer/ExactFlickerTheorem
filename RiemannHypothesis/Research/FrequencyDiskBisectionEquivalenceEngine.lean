module

public import RiemannHypothesis.Research.PhysicalThetaJensenEquivalenceBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.FrequencyDiskBisectionEquivalenceEngine

open ExactFlickerTheorem.RiemannHypothesis.Research
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge PolyaHurwitzJensenRHAndGRHBridge
open HigherDegJensenHyperbolicityBridge
open RealZeroJensenTransferEngine PhysicalThetaJensenEquivalenceBridge
open Metric Set
open scoped Classical

@[expose] public section

/-- Native Fourier frequency t is sampled at the square address -t². -/
noncomputable def thetaFrequency (f : Family) (t : ℂ) : ℂ := jensenLimitFn f.gamma (-t^2)

/-- An absolute vertical displacement has a single-valued expression in square coordinates. -/
theorem transverse_square_coordinate (t : ℂ) : ‖-(t^2)‖ + (-(t^2)).re = 2*t.im^2 := by
  rw [norm_neg, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two, Complex.neg_re, Complex.mul_re]
  ring

/-- A first absolute displacement moment pays for every order outside a physical strip. -/
theorem outside_strip_first_moment (C : Finset ℂ) (mass : ℂ → ℝ)
    (hm : ∀ t ∈ C, 0 ≤ mass t) (a : ℝ) :
    a * (∑ t ∈ C.filter (fun t => a ≤ |t.im|), mass t) ≤ ∑ t ∈ C, mass t * |t.im| := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ t ∈ C.filter (fun t => a ≤ |t.im|), mass t * |t.im| := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hC, ha⟩ := Finset.mem_filter.mp ht
      simpa only [mul_comm a] using mul_le_mul_of_nonneg_left ha (hm t hC)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun t ht _ => mul_nonneg (hm t ht) (abs_nonneg _))

/-- The ordinary Euler nonvanishing region puts all native frequency zeros in
    the fixed half-unit strip. -/
theorem frequency_zero_strip (f : Family) {t : ℂ} (ht : thetaFrequency f t = 0) :
    |t.im| ≤ 1/2 := by
  have h := family_square_nonzero_right (1/2) (by norm_num)
    (fun s hs _ => riemannZeta_ne_zero_of_one_le_re (by linarith))
    (fun N _ χ s hs hh => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hh (by linarith)) f
  have hsq : (Complex.I*t)^2 = -t^2 := by rw [mul_pow, Complex.I_sq, neg_one_mul]
  have h₁ : (Complex.I*t).re ≤ 1/2 := le_of_not_gt fun hg =>
    h _ hg (by simpa only [hsq, thetaFrequency] using ht)
  have h₂ : (-(Complex.I*t)).re ≤ 1/2 := le_of_not_gt fun hg =>
    h _ hg (by simpa only [neg_sq, hsq, thetaFrequency] using ht)
  simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem nonzero_nonnegative (f : Family) (x : ℝ) (hx : 0 ≤ x) :
    jensenLimitFn f.gamma (x : ℂ) ≠ 0 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · unfold jensenLimitFn
    rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
    simpa using (Complex.ofReal_ne_zero.mpr (f.positive 0).ne')
  have hs := (family_integral_and_summability f).2 x hpos
  have hsum : Summable (fun k : ℕ => f.gamma k / k.factorial * x^k) := by
    simpa only [abs_of_pos (f.positive _), div_mul_eq_mul_div] using hs
  have hpos' := hsum.tsum_pos (fun k => mul_nonneg (div_nonneg (f.positive k).le (by positivity))
    (pow_nonneg hx k)) (i := 0) (by simpa using f.positive 0)
  unfold jensenLimitFn
  have hcoe := Complex.ofReal_ne_zero.mpr hpos'.ne'
  rw [Complex.ofReal_tsum] at hcoe
  push_cast at hcoe
  exact hcoe

/-- Every Jensen row is hyperbolic exactly when the native frequency zeros are real. -/
theorem all_jensen_iff_frequency_real (f : Family) :
    AllJensenHyperbolicContract f.gamma ↔ ∀ t : ℂ, thetaFrequency f t = 0 → t.im = 0 := by
  rw [all_jensen_iff_real_zeros]
  constructor
  · intro h t ht
    have him := h _ ht
    simp only [Complex.neg_im, pow_two, Complex.mul_im, neg_eq_zero] at him
    by_contra he
    have hre : t.re = 0 := by rcases mul_eq_zero.mp (show t.re*t.im=0 by linarith) with h | h
                              · exact h
                              · exact False.elim (he h)
    have haddr : -t^2 = ((t.im^2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, hre]
    exact nonzero_nonnegative f _ (sq_nonneg _) (by simpa only [thetaFrequency, haddr] using ht)
  · intro h z hz
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-z) (by norm_num : 0 < 2)
    have ha : -t^2 = z := by rw [ht, neg_neg]
    have him := h t (by simpa only [thetaFrequency, ha] using hz)
    rw [← ha]; simp [pow_two, Complex.mul_im, him]

/-- For center c the scalar condition on the right describes the union of the
    two closed half-radius children of the unit frequency disk. -/
theorem unit_disk_children (d y : ℝ) :
    d^2+y^2 ≤ |d| ↔ (d+1/2)^2+y^2 ≤ (1/2:ℝ)^2 ∨ (d-1/2)^2+y^2 ≤ (1/2:ℝ)^2 := by
  rcases le_total d 0 with hd | hd
  · rw [abs_of_nonpos hd]; constructor
    · intro h; left; linarith only [h, show (d+1/2)^2=d^2+d+1/4 by ring]
    · rintro (h | h) <;> nlinarith
  · rw [abs_of_nonneg hd]; constructor
    · intro h; right; linarith only [h, show (d-1/2)^2=d^2-d+1/4 by ring]
    · rintro (h | h) <;> nlinarith

/-- One fixed parent radius and rational centers suffice at every height. A
    nonreal frequency zero misses both children for an open interval of centers. -/
theorem all_jensen_iff_dense_bisections (f : Family) (centers : Set ℝ)
    (hdense : ∀ a b : ℝ, a < b → ∃ c ∈ centers, a < c ∧ c < b) :
    AllJensenHyperbolicContract f.gamma ↔ ∀ c ∈ centers, ∀ t : ℂ, thetaFrequency f t = 0 →
      (t.re-c)^2+t.im^2 < 1 → (t.re-c)^2+t.im^2 ≤ |t.re-c| := by
  rw [all_jensen_iff_frequency_real]
  constructor
  · intro h c _ t ht hparent
    rw [h t ht] at *
    rw [← sq_abs (t.re-c)] at *
    nlinarith [abs_nonneg (t.re-c)]
  · intro hall t ht
    by_contra him
    have hy : 0 < t.im^2 := sq_pos_of_ne_zero him
    let ε := min (1/2:ℝ) (t.im^2)
    have he : 0 < ε := lt_min (by norm_num) hy
    obtain ⟨c, hmem, hc, hc'⟩ := hdense _ _ (show t.re < t.re+ε by linarith)
    have hsep : |t.re-c| < ε := by rw [abs_of_neg (by linarith)]; linarith
    have ha : |t.re-c| < 1/2 := hsep.trans_le (min_le_left _ _)
    have hstrip := frequency_zero_strip f ht
    have hp : (t.re-(c:ℝ))^2+t.im^2 < 1 := by
      rw [← sq_abs (t.re-(c:ℝ)), ← sq_abs t.im]
      nlinarith [sq_nonneg (|t.im| - |t.re-(c:ℝ)|),
        mul_self_le_mul_self (abs_nonneg t.im) hstrip,
        mul_self_le_mul_self (abs_nonneg (t.re-(c:ℝ))) ha.le]
    exact (not_lt_of_ge (hall c hmem t ht hp)) ((hsep.trans_le (min_le_right _ _)).trans_le
      (by linarith [sq_nonneg (t.re-(c:ℝ))]))

/-- In particular the centers can be prescribed rational numbers. -/
theorem all_jensen_iff_unit_bisections (f : Family) :
    AllJensenHyperbolicContract f.gamma ↔ ∀ (c : ℚ) (t : ℂ), thetaFrequency f t = 0 →
      (t.re-(c:ℝ))^2+t.im^2 < 1 → (t.re-(c:ℝ))^2+t.im^2 ≤ |t.re-(c:ℝ)| := by
  have hd (a b : ℝ) (hab : a < b) : ∃ c ∈ Set.range ((↑) : ℚ → ℝ), a < c ∧ c < b := by
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hab
    exact ⟨r, ⟨r, rfl⟩, hr, hr'⟩
  simpa using all_jensen_iff_dense_bisections f _ hd

/-- The open part of the parent outside the union of its closed children. -/
def outsideBothChildren (c : ℝ) (z : ℂ) : Prop :=
  (z.re-c)^2+z.im^2 < 1 ∧ |z.re-c| < (z.re-c)^2+z.im^2

/-- Analytic orders on the closed unit frequency disk. -/
noncomputable def frequencyDivisor (f : Family) (c : ℝ) :=
  MeromorphicOn.divisor (thetaFrequency f) (closedBall (c : ℂ) 1)

/-- Finite divisor support remaining outside the children. -/
noncomputable def missedAddresses (f : Family) (c : ℝ) : Finset ℂ :=
  ((frequencyDivisor f c).finiteSupport (isCompact_closedBall _ _)).toFinset.filter (outsideBothChildren c)

/-- Total analytic multiplicity strictly inside the parent and outside both
    closed children. This convention also covers a real zero at the split. -/
noncomputable def unitCountLoss (f : Family) (c : ℝ) : ℤ :=
  ∑ z ∈ missedAddresses f c, frequencyDivisor f c z

theorem frequency_analytic (f : Family) (s : Set ℂ) :
    AnalyticOnNhd ℂ (thetaFrequency f) s := by
  have hd := (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz
    (family_integral_and_summability f).2).1
  exact fun z _ => (hd.comp (differentiable_id.pow 2).neg).analyticAt z

private theorem order_positive (f : Family) {z : ℂ} {c : ℝ}
    (hi : (z.re-c)^2+z.im^2 < 1) (hz : thetaFrequency f z = 0) : 0 < frequencyDivisor f c z := by
  have hdist := Complex.sq_norm_sub_sq_re (z-(c:ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hdist
  have hin : z ∈ closedBall (c : ℂ) 1 := by
    rw [mem_closedBall, dist_eq_norm]; nlinarith [norm_nonneg (z-(c:ℂ))]
  have h0 : thetaFrequency f 0 ≠ 0 := by
    simpa [thetaFrequency] using nonzero_nonnegative f 0 le_rfl
  have han := frequency_analytic f Set.univ
  have hn : analyticOrderAt (thetaFrequency f) 0 ≠ ⊤ := by
    rw [(han 0 (mem_univ _)).analyticOrderAt_eq_zero.mpr h0]; exact WithTop.coe_ne_top
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp
    (han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ z) hn)
  have hk0 : k ≠ 0 := fun e => ((han z (mem_univ _)).analyticOrderAt_eq_zero.mp
    (by rw [← hk, e]; rfl)) hz
  unfold frequencyDivisor
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (frequency_analytic f _) hin, ← hk]
  simpa using Nat.pos_of_ne_zero hk0

private theorem loss_two (f : Family) {c : ℝ} {z : ℂ} (hm : outsideBothChildren c z)
    (hz : thetaFrequency f z = 0) : 2 ≤ unitCountLoss f c := by
  let w := (starRingEnd ℂ) z
  have him : z.im ≠ 0 := by
    rintro he
    obtain ⟨h₁, h₂⟩ := hm
    rw [he, ← sq_abs (z.re-c)] at h₁ h₂
    nlinarith [abs_nonneg (z.re-c)]
  have hwz : z ≠ w := fun e => him (by
    have he := congrArg Complex.im e; change z.im = -z.im at he; linarith)
  have hwm : outsideBothChildren c w := by simpa [w, outsideBothChildren] using hm
  have hw : thetaFrequency f w = 0 := by
    have h := congrArg (starRingEnd ℂ) hz
    simpa [w, thetaFrequency, jensenLimitFn, Complex.conj_tsum] using h
  have member {u : ℂ} (hu : outsideBothChildren c u) (hp : 0 < frequencyDivisor f c u) : u ∈ missedAddresses f c :=
    Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hp.ne', hu⟩
  have hp := order_positive f hm.1 hz
  have hq := order_positive f hwm.1 hw
  have hsub : ({z,w} : Finset ℂ) ⊆ missedAddresses f c := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact member hm hp
    · exact member hwm hq
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => frequencyDivisor f c u) hsub
    (fun u _ _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg (frequency_analytic f _) u)
  simp [hwz] at hsum
  unfold unitCountLoss
  lia

/-- One bound of one unit on the lost analytic multiplicity, at each of a
    dense bank of unit-disk centers, is equivalent to all degrees and shifts. -/
theorem all_jensen_iff_unit_count_bound (f : Family) (centers : Set ℝ)
    (hdense : ∀ a b : ℝ, a < b → ∃ c ∈ centers, a < c ∧ c < b) :
    AllJensenHyperbolicContract f.gamma ↔ ∀ c ∈ centers, unitCountLoss f c ≤ 1 := by
  rw [all_jensen_iff_dense_bisections f centers hdense]
  constructor
  · intro h c hc
    have he : missedAddresses f c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hs, hm⟩ := Finset.mem_filter.mp hz
      have hn := (Set.Finite.mem_toFinset _).mp hs
      have hin := (frequencyDivisor f c).supportWithinDomain hn
      have hzero : thetaFrequency f z = 0 := by
        by_contra hh
        apply hn
        rw [show frequencyDivisor f c z = _ from MeromorphicOn.AnalyticOnNhd.divisor_apply
          (frequency_analytic f _) hin, ((frequency_analytic f _) z hin).analyticOrderAt_eq_zero.mpr hh]
        rfl
      exact (not_lt_of_ge (h c hc z hzero hm.1)) hm.2
    simp [unitCountLoss, he]
  · intro h c hc z hz hi
    by_contra! hout
    have := loss_two f (z := z) (c := c) ⟨hi, hout⟩ hz
    linarith [h c hc]

/-- Each open interval can supply its own passing center. -/
theorem all_jensen_iff_interval_counts (f : Family) :
    AllJensenHyperbolicContract f.gamma ↔
      ∀ a b : ℝ, a < b → ∃ c ∈ Set.Ioo a b, unitCountLoss f c ≤ 1 := by
  constructor
  · intro h a b hab
    have hd (x y : ℝ) (hxy : x < y) : ∃ c ∈ Set.univ, x < c ∧ c < y :=
      ⟨(x+y)/2, Set.mem_univ _, by linarith, by linarith⟩
    exact ⟨(a+b)/2, ⟨by linarith, by linarith⟩,
      (all_jensen_iff_unit_count_bound f _ hd).mp h _ (Set.mem_univ _)⟩
  · intro h
    apply (all_jensen_iff_unit_count_bound f {c | unitCountLoss f c ≤ 1} ?_).mpr
      (fun _ hc => hc)
    intro a b hab
    obtain ⟨c, hc, hcount⟩ := h a b hab
    exact ⟨c, hcount, hc⟩

/-- If a passing unit chart is within h of the real projection, its two children
    give the sharp transverse bound h(1-h) for h at most one half. -/
theorem mesh_transverse_bound {d y h : ℝ} (hd : |d| ≤ h) (hh : h ≤ 1/2)
    (hchild : d^2+y^2 ≤ |d|) : y^2 ≤ h*(1-h) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1-h-|d| by linarith),
    sq_abs d]

/-- Measure of the set of split positions where the two closed child disks
    both miss an address. For an interior parent address all such cuts are interior. -/
theorem missed_split_measure {a x b : ℝ} (hax : a < x) (hxb : x < b) (y : ℝ) :
    MeasureTheory.volume.real {c : ℝ | (x-a)*(c-x) < y^2 ∧ (x-c)*(b-x) < y^2} =
      y^2*(b-a)/((x-a)*(b-x)) := by
  have h₁ : 0 < x-a := sub_pos.mpr hax
  have h₂ : 0 < b-x := sub_pos.mpr hxb
  have hset : {c : ℝ | (x-a)*(c-x) < y^2 ∧ (x-c)*(b-x) < y^2} =
      Set.Ioo (x-y^2/(b-x)) (x+y^2/(x-a)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    rw [mul_comm (x-a), ← lt_div_iff₀ h₁, ← lt_div_iff₀ h₂]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have he : x-y^2/(b-x) ≤ x+y^2/(x-a) := by
    linarith [div_nonneg (sq_nonneg y) h₁.le, div_nonneg (sq_nonneg y) h₂.le]
  rw [hset, Real.volume_real_Ioo_of_le he]
  field_simp [h₁.ne', h₂.ne']
  ring

private theorem center_measure (x y r : ℝ) (h : 0 ≤ r^2-y^2) :
    MeasureTheory.volume.real {c : ℝ | (x-c)^2+y^2 < r^2} = 2*Real.sqrt (r^2-y^2) := by
  let s := Real.sqrt (r^2-y^2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = r^2-y^2 := Real.sq_sqrt h
  have hset : {c : ℝ | (x-c)^2+y^2 < r^2} = Set.Ioo (x-s) (x+s) := by
    ext c
    have hv := sq_lt_sq₀ (abs_nonneg (x-c)) hs
    rw [sq_abs, hs₂] at hv
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    rw [← lt_sub_iff_add_lt, hv, abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hset, Real.volume_real_Ioo_of_le (by linarith)]
  dsimp [s]; ring

/-- Integrating the parent count minus both child counts over all unit-disk
    centers gives a positive weight for any nonzero horizontal displacement. -/
theorem swept_unit_loss (x y : ℝ) (hy : |y| ≤ 1/2) :
    MeasureTheory.volume.real {c : ℝ | (x-c)^2+y^2 < 1} -
    MeasureTheory.volume.real {c : ℝ | (x+1/2-c)^2+y^2 < (1/2:ℝ)^2} -
    MeasureTheory.volume.real {c : ℝ | (x-1/2-c)^2+y^2 < (1/2:ℝ)^2} =
      6*y^2/(Real.sqrt (1-y^2)+Real.sqrt (1-4*y^2)) := by
  have hs := mul_self_le_mul_self (abs_nonneg y) hy
  rw [← sq, sq_abs] at hs
  have ha : 0 < 1-y^2 := by linarith
  have hb : 0 ≤ 1-4*y^2 := by linarith
  have hsmall : 0 ≤ (1/2:ℝ)^2-y^2 := by nlinarith
  have hc := center_measure x y 1 (by simpa using ha.le)
  rw [one_pow] at hc
  rw [hc, center_measure _ _ _ hsmall, center_measure _ _ _ hsmall]
  have heq : 2*Real.sqrt ((1/2:ℝ)^2-y^2) = Real.sqrt (1-4*y^2) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    nlinarith only [Real.sq_sqrt hsmall, Real.sq_sqrt hb]
  rw [heq, eq_div_iff (ne_of_gt (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr ha) (Real.sqrt_nonneg _)))]
  nlinarith only [Real.sq_sqrt ha.le, Real.sq_sqrt hb]

end

#print axioms frequency_zero_strip
#print axioms transverse_square_coordinate
#print axioms frequency_analytic
#print axioms outside_strip_first_moment
#print axioms all_jensen_iff_frequency_real
#print axioms unit_disk_children
#print axioms all_jensen_iff_unit_bisections
#print axioms all_jensen_iff_dense_bisections
#print axioms mesh_transverse_bound
#print axioms missed_split_measure
#print axioms swept_unit_loss
#print axioms all_jensen_iff_unit_count_bound
#print axioms all_jensen_iff_interval_counts

end ExactFlickerTheorem.RiemannHypothesis.Research.FrequencyDiskBisectionEquivalenceEngine
