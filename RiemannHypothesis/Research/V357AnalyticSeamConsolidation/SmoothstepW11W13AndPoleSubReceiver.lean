module

public import Mathlib.Analysis.PSeriesComplex

public import RiemannHypothesis.Research.DirectRHHratioAutoSqueezeFejer.DirectRHGeneralizedNonCircularReceiver
public import RiemannHypothesis.Research.DirectRHHratioAutoSqueezeFejer.DirectRHPacketGeometryAndSmoothstepTapers

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
@[expose] public noncomputable section
open Finset DirectRHHratioAutoSqueezeFejer DirectRHJointHead DirectRHBlockGroupedAbel2
open DirectRHMabsFiberSawtooth RiemannHypothesis.Research
open DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
open Operations.ReciprocityRules.ComplexReciprocalRules

def betaScale (m : ℕ) := (2*m+1)*(2*m).choose m

def rampCoeff (m i : ℕ) : ℚ :=
  if i = 0 then 1 else if i ≤ m then 0 else
    -(betaScale m : ℚ)*(-1)^(i-(m+1))*m.choose (i-(m+1))/i

def jetCoeff (m j i : ℕ) : ℚ := rampCoeff m i * i.descFactorial j

def rampJet (m j : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (2*m+2), (jetCoeff m j i : ℝ) * x^(i-j)

theorem rampJet_deriv (m j : ℕ) (x : ℝ) :
    HasDerivAt (rampJet m j) (rampJet m (j+1) x) x := by
  unfold rampJet
  apply HasDerivAt.fun_sum
  intro i _
  convert (hasDerivAt_pow (i-j) x).const_mul (jetCoeff m j i : ℝ) using 1
  simp only [jetCoeff, Nat.descFactorial_succ, Rat.cast_mul, Rat.cast_natCast, Nat.cast_mul,
    Nat.sub_sub]
  ring

theorem rampJet_iterate (m j : ℕ) : iteratedDeriv j (rampJet m 0) = rampJet m j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (rampJet_deriv m j x).deriv

def rampEnergy (m j : ℕ) : ℚ :=
  ∑ i ∈ range (2*m+2), ∑ l ∈ range (2*m+2),
    jetCoeff m j i * jetCoeff m j l / ((↑(i-j+(l-j)) : ℚ)+1)

theorem rampJet_continuous (m j : ℕ) : Continuous (rampJet m j) :=
  continuous_iff_continuousAt.mpr fun x => (rampJet_deriv m j x).continuousAt

theorem ramp_energy_exact (m j : ℕ) :
    (∫ x : ℝ in (0:ℝ)..1, rampJet m j x ^ 2) = (rampEnergy m j : ℝ) := by
  unfold rampEnergy rampJet
  simp only [sq, sum_mul, mul_sum, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by
    apply continuous_finsetSum
    intros
    fun_prop) _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun l _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine sum_congr rfl fun l _ => ?_
  simp_rw [mul_mul_mul_comm (jetCoeff m j l : ℝ) _ (jetCoeff m j i : ℝ), ← pow_add]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv, add_comm, mul_comm]

def smoothstepW11 := rampJet 5 0
def smoothstepW13 := rampJet 6 0

theorem w11_poly (x : ℝ) : smoothstepW11 x =
    1 - 462*x^6 + 1980*x^7 - 3465*x^8 + 3080*x^9 - 1386*x^10 + 252*x^11 := by
  norm_num [smoothstepW11, rampJet, jetCoeff, rampCoeff, betaScale, sum_range_succ, Nat.choose]
  ring

theorem w13_poly (x : ℝ) : smoothstepW13 x =
    1 - 1716*x^7 + 9009*x^8 - 20020*x^9 + 24024*x^10 - 16380*x^11 +
      6006*x^12 - 924*x^13 := by
  norm_num [smoothstepW13, rampJet, jetCoeff, rampCoeff, betaScale, sum_range_succ, Nat.choose]
  ring

theorem ramp_boundaries :
    (smoothstepW11 0 = 1 ∧ smoothstepW11 1 = 0) ∧
    (smoothstepW13 0 = 1 ∧ smoothstepW13 1 = 0) := by
  norm_num [w11_poly,w13_poly]

theorem ramp_symmetry (x : ℝ) :
    smoothstepW11 x + smoothstepW11 (1-x) = 1 ∧ smoothstepW13 x + smoothstepW13 (1-x) = 1 := by
  simp only [w11_poly,w13_poly]
  constructor <;> ring

theorem w11_slope (x : ℝ) : HasDerivAt smoothstepW11 (-2772*x^5*(1-x)^5) x := by
  convert rampJet_deriv 5 0 x using 1
  · rfl
  norm_num [rampJet, jetCoeff, rampCoeff, betaScale, sum_range_succ, Nat.choose,
    Nat.descFactorial_succ]
  ring

theorem w13_slope (x : ℝ) : HasDerivAt smoothstepW13 (-12012*x^6*(1-x)^6) x := by
  convert rampJet_deriv 6 0 x using 1
  · rfl
  norm_num [rampJet, jetCoeff, rampCoeff, betaScale, sum_range_succ, Nat.choose,
    Nat.descFactorial_succ]
  ring

theorem ramp_strict :
    (StrictAntiOn smoothstepW11 (Set.Icc 0 1) ∧
      Set.MapsTo smoothstepW11 (Set.Icc 0 1) (Set.Icc 0 1)) ∧
    (StrictAntiOn smoothstepW13 (Set.Icc 0 1) ∧
      Set.MapsTo smoothstepW13 (Set.Icc 0 1) (Set.Icc 0 1)) :=
  ⟨outward_range (by norm_num : (-2772:ℝ)<0) ramp_boundaries.1 w11_slope,
   outward_range (by norm_num : (-12012:ℝ)<0) ramp_boundaries.2 w13_slope⟩

theorem ramp_jumps :
    betaScale 5 = 2772 ∧ betaScale 6 = 12012 ∧
    rampJet 4 5 0 = -15120 ∧ rampJet 5 6 0 = -332640 ∧ rampJet 6 7 0 = -8648640 ∧
    rampJet 5 6 0 = 22*rampJet 4 5 0 ∧ rampJet 6 7 0 = 26*rampJet 5 6 0 := by
  have h (m : ℕ) :
      rampJet m (m+1) 0 = -(betaScale m : ℝ)*m.factorial := by
    unfold rampJet
    rw [sum_eq_single (m+1)]
    · rw [Nat.sub_self,pow_zero,mul_one,jetCoeff,rampCoeff,ite_eq_right (Nat.succ_ne_zero _),
        ite_eq_right (Nat.not_succ_le_self _),Nat.sub_self,Nat.descFactorial_self]
      simp only [Nat.choose_zero_right,pow_zero,Nat.cast_one,mul_one,Rat.cast_mul,
        Rat.cast_div,Rat.cast_neg,Rat.cast_natCast,Nat.factorial_succ,Nat.cast_mul]
      field_simp
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hl|hl
      · rw [jetCoeff,Nat.descFactorial_eq_zero_iff_lt.mpr hl]; simp
      · rw [zero_pow (Nat.sub_pos_of_lt hl).ne',mul_zero]
    · simp only [mem_range]
      intro he
      exact (he (by linarith)).elim
  rw [h 4,h 5,h 6]
  norm_num [betaScale,Nat.choose,Nat.factorial]

theorem jump_six_killed : bernoulli 7 = 0 ∧ (bernoulli 7 : ℝ)*rampJet 5 6 0 = 0 := by
  have h := bernoulli_eq_zero_of_odd (n:=7) ⟨3,rfl⟩ (by norm_num)
  simp [h]

/-- Evaluate away from resonant factors 1,...,2m+2. -/
def poleIntegralIBP (m : ℕ) (s : ℂ) (X₀ Xe : ℕ) : ℂ :=
  (betaScale m : ℂ)/(1-s) * ∑ j ∈ Icc m (2*m),
    (-1:ℂ)^j * (j.factorial * (-1:ℂ)^(j-m) * m.choose (j-m)) *
    ((-1:ℂ)^j * (Xe:ℂ)^((j:ℂ)+2-s) - (X₀:ℂ)^((j:ℂ)+2-s)) /
    ∏ k ∈ range (j+1), (((k:ℂ)+2-s)*((Xe:ℂ)-X₀))

def sampledRamp (m a b i : ℕ) : ℂ :=
  if i ≤ a then 1 else if i ≤ b then (rampJet m 0 (((i:ℝ)-a)/(b-a:ℝ)) : ℂ) else 0

def poleSub (m : ℕ) (s : ℂ) (a b : ℕ) :=
  taperedHead s (sampledRamp m a b) b - poleIntegralIBP m s a b

/-- Only finite inputs enter the strict test. Error validation is separate. -/
def PoleSubFactoredBudget (s H₁ H₂ : ℂ) (ε₁ ε₂ : ℝ) : Prop :=
  ∃ (B Q q₀ : ℕ) (cut : Fin (B+1) → ℕ) (I : Finset ℕ) (c w : ℕ → ℂ) (Z : ℂ),
    TailPartition cut q₀ Q ∧ q₀ < Q ∧ ε₂ < ‖H₂‖ ∧
    packetTailNorm (phase148 s) (abelDefectBlock I c w) Q cut +
      ‖Z‖ * ratioError H₁ H₂ ε₁ ε₂ < ‖headFreeGen I c (phase148 s) w Q q₀ Z (H₁/H₂)‖

theorem disk_of_proxy_room {s H₁ H₂ : ℂ} {ε₁ ε₂ : ℝ} (hs : 1/2 < s.re)
    (h₁ : ‖riemannZeta s - H₁‖ ≤ ε₁) (h₂ : ‖riemannZeta (2*s) - H₂‖ ≤ ε₂)
    (room : PoleSubFactoredBudget s H₁ H₂ ε₁ ε₂) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 := by
  obtain ⟨_,_,_,cut,I,c,w,Z,hc,_,hsep,hm⟩ := room
  exact disk_ratio_mabs_noncirc_gen_receiver I c w s Z _ hs hc
    (ratioError_bound h₁ h₂ hsep).2.2 hm

theorem disk_of_polesub_factored_budget_v357 {s : ℂ} {m a b : ℕ} {ε₁ ε₂ : ℝ}
    (hs : 1/2 < s.re)
    (h₁ : ‖riemannZeta s - poleSub m s a b‖ ≤ ε₁)
    (h₂ : ‖riemannZeta (2*s) - poleSub m (2*s) a b‖ ≤ ε₂)
    (room : PoleSubFactoredBudget s (poleSub m s a b) (poleSub m (2*s) a b) ε₁ ε₂) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 :=
  disk_of_proxy_room hs h₁ h₂ room

open MeasureTheory

theorem ramp_cs (m j : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hp : ∀ x ∈ Set.Icc 0 1, 0 ≤ g x) :
    (∫ x : ℝ in (0:ℝ)..1, |rampJet m j x| * g x) ≤
    Real.sqrt (rampEnergy m j) * Real.sqrt (∫ x : ℝ in (0:ℝ)..1, g x^2) := by
  have hmem (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
      MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Icc 0 1)) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable measurableSet_Icc)).mpr
      ((hf.pow 2).integrableOn_Icc)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg _)
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hp x hx)
    (hmem _ (rampJet_continuous m j).abs.continuousOn) (hmem _ hg)
  simp only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow,integral_Icc_eq_integral_Ioc] at h
  rw [← ramp_energy_exact]
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using h

def powerEnergy (a W p : ℝ) : ℝ :=
  (a^(1-2*p)-(W+a)^(1-2*p))/((2*p-1)*W)

theorem power_energy_exact {a W p : ℝ} (ha : 0 < a) (hw : 0 < W) (hp : 1/2 < p) :
    (∫ x : ℝ in (0:ℝ)..1, ((W*x+a)^(-p))^2) = powerEnergy a W p := by
  have h : ∀ x ∈ Set.uIcc (0:ℝ) 1, ((W*x+a)^(-p))^2 = (W*x+a)^(-2*p) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    have hx' := hx.1
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_comp_mul_add
    (fun x : ℝ => x^(-2*p)) hw.ne',mul_zero,zero_add,mul_one,
    integral_rpow (.inr ⟨by linarith,by
      rw [Set.uIcc_of_le (by linarith : a ≤ W+a)]
      exact fun h => ha.not_ge h.1⟩),smul_eq_mul]
  unfold powerEnergy
  rw [show -2*p+1=1-2*p by ring,show 1-2*p = -(2*p-1) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  ring

def bernRadius (K : ℕ) := |bernoulli K| / (K.factorial:ℚ)

theorem bern_max {r : ℕ} (hr : r ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |bernoulliFun (2*r) x| ≤ |(bernoulli (2*r):ℝ)| := by
  let C := (-1:ℝ)^(r+1)*(2*Real.pi)^(2*r)/2/(2*r).factorial
  have h := hasSum_one_div_nat_pow_mul_cos hr hx
  have h₀ := hasSum_one_div_nat_pow_mul_cos hr (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
  simp only [mul_zero,Real.cos_zero,mul_one] at h₀
  have hle : |C * bernoulliFun (2*r) x| ≤ C * bernoulliFun (2*r) 0 := by
    apply abs_le.mpr
    constructor
    · refine hasSum_le (fun i => ?_) h₀.neg h
      simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2*Real.pi*i*x))
        (by positivity : (0:ℝ) ≤ 1/(i:ℝ)^(2*r))
    · refine hasSum_le (fun i => ?_) h h₀
      exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
  have he := hle.trans (le_abs_self _)
  rw [abs_mul,abs_mul,bernoulliFun_eval_zero] at he
  have hc : C ≠ 0 := by unfold C; exact div_ne_zero (div_ne_zero (mul_ne_zero
    (pow_ne_zero _ (by norm_num)) (by positivity)) (by norm_num)) (by positivity)
  exact le_of_mul_le_mul_left he (abs_pos.mpr hc)
def periodicKernel (K : ℕ) (x : ℝ) := bernoulliFun K (Int.fract x) / K.factorial

theorem kernel_le {K : ℕ} (hk : 2 ≤ K) (he : Even K) (x : ℝ) :
    |periodicKernel K x| ≤ (bernRadius K:ℝ) := by
  obtain ⟨r,hr⟩ := he
  rw [← two_mul] at hr
  subst K
  unfold periodicKernel bernRadius
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < (2*r).factorial),Rat.cast_div,
    Rat.cast_abs,Rat.cast_natCast]
  exact div_le_div_of_nonneg_right
    (bern_max (by intro h; rw [h] at hk; norm_num at hk)
      ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩) (by positivity)

def gridX (a W : ℝ) (i : ℕ) := W * (i/16 : ℝ) + a
def drop16 (m i : ℕ) := rampJet m 0 (i/16) - rampJet m 0 (((i:ℝ)+1)/16)

def missingWeight (m : ℕ) (a W x : ℝ) :=
  1 - rampJet m 0 (min 1 ((x-a)/W))

theorem ramp_gates {m : ℕ} (hm : m = 4 ∨ m = 5 ∨ m = 6) :
    AntitoneOn (rampJet m 0) (Set.Icc 0 1) ∧ rampJet m 0 0 = 1 ∧ rampJet m 0 1 = 0 := by
  rcases hm with rfl|rfl|rfl
  · have e : rampJet 4 0 = smoothstepW9 := by
      funext x
      norm_num [smoothstepW9, rampJet, jetCoeff, rampCoeff, betaScale, sum_range_succ, Nat.choose]
      ring
    rw [e]
    exact ⟨(smoothstep_strict_range _ (by simp)).1.antitoneOn,smoothstep_boundaries.2.2⟩
  · exact ⟨ramp_strict.1.1.antitoneOn,ramp_boundaries.1⟩
  · exact ⟨ramp_strict.2.1.antitoneOn,ramp_boundaries.2⟩

theorem drop_pos {m i : ℕ} (hm : m = 4 ∨ m = 5 ∨ m = 6) (hi : i < 16) :
    0 ≤ drop16 m i := by
  have h : (i:ℝ)+1 ≤ 16 := by exact_mod_cast hi
  exact sub_nonneg.mpr ((ramp_gates hm).1 ⟨by positivity, by linarith⟩
    ⟨by positivity,by linarith⟩ (by linarith))

theorem panel_cover {m : ℕ} {a W x : ℝ} (hm : m = 4 ∨ m = 5 ∨ m = 6)
    (hw : 0 < W) (hx : a < x) :
    |missingWeight m a W x| ≤ ∑ i ∈ range 16,
      if gridX a W i < x then drop16 m i else 0 := by
  let u := min 1 ((x-a)/W)
  have hu : 0 ≤ u := le_min zero_le_one (div_nonneg (sub_nonneg.mpr hx.le) hw.le)
  have hu' : u ≤ 1 := min_le_left _ _
  obtain ⟨h,h0,_⟩ := ramp_gates hm
  have hstep (n : ℕ) (hn : n ≤ 16) :
      1-rampJet m 0 (min (n/16:ℝ) u) ≤ ∑ i ∈ range n,
        if gridX a W i < x then drop16 m i else 0 := by
    induction n with
    | zero => simp [min_eq_left hu,h0]
    | succ n ih =>
      have h₁ : (n:ℝ)+1 ≤ 16 := by exact_mod_cast hn
      specialize ih (Nat.le_of_succ_le hn)
      rw [sum_range_succ,Nat.cast_succ]
      split
      · rename_i ht
        unfold gridX at ht
        have hg : (n:ℝ)/16 ≤ u :=
          le_min (by linarith) ((le_div_iff₀ hw).mpr (by linarith))
        rw [min_eq_left hg] at ih
        unfold drop16 at ih ⊢
        have e := h (show min (((n:ℝ)+1)/16) u ∈ Set.Icc 0 1 from
          ⟨le_min (by positivity) hu, (min_le_right _ _).trans hu'⟩)
          ⟨by positivity, show ((n:ℝ)+1)/16 ≤ 1 by linarith⟩ (min_le_left _ _)
        linarith
      · rename_i ht
        unfold gridX at ht
        have hg : u ≤ (n:ℝ)/16 := (min_le_right _ _).trans
          ((div_le_iff₀ hw).mpr (by linarith))
        rw [min_eq_right hg] at ih
        rw [min_eq_right (by linarith : u ≤ ((n:ℝ)+1)/16),add_zero]
        exact ih
  have hb := h (Set.left_mem_Icc.mpr zero_le_one) ⟨hu,hu'⟩ hu
  change |1-rampJet m 0 u| ≤ _
  rw [abs_of_nonneg (by linarith)]
  simpa only [show ((16:ℕ):ℝ)/16=1 by norm_num,min_eq_right hu'] using hstep 16 le_rfl

def rising (s : ℂ) (k : ℕ) := ∏ i ∈ range k, (s+i)

def radial (s : ℂ) (K : ℕ) (x : ℝ) :=
  (periodicKernel K x:ℂ) * (x:ℂ)^(-s-K)

theorem radial_meas (s : ℂ) (K : ℕ) : Measurable (radial s K) := by
  unfold radial periodicKernel
  exact (Complex.measurable_ofReal.comp
    (((continuous_bernoulliFun K).measurable.comp measurable_fract).div_const _)).mul
      (Complex.measurable_ofReal.pow measurable_const)

def unitSeries (K : ℕ) (w : ℂ) (x u : ℝ) : ℂ :=
  ∑ k ∈ range K, ((bernoulliFun (k+1) u:ℂ)/(k+1).factorial) * rising w k * (x:ℂ)^(-w-k)
def cellPrimitive (w : ℂ) (n K : ℕ) (x : ℝ) :=
  (x:ℂ)^(-w+1)/(-w+1) - unitSeries K w x (x-n)

theorem unitSeries_jump {K : ℕ} (hk : 0 < K) (w : ℂ) (x : ℝ) :
    unitSeries K w x 1 = unitSeries K w x 0 + (x:ℂ)^(-w) := by
  rw [add_comm (unitSeries K w x 0), ← sub_eq_iff_eq_add]
  unfold unitSeries
  rw [← sum_sub_distrib, sum_eq_single 0]
  · simp [rising,bernoulliFun_one]
    ring
  · intro i _ hi
    rw [bernoulliFun_endpoints_eq_of_ne_one (by simp [hi]), sub_self]
  · simp [hk]

/-- The common prefix is kept as an exact finite sum, including the lower endpoint. -/
def baseRegular (a K : ℕ) (s : ℂ) : ℂ :=
  (∑ i ∈ Icc 1 a, (i:ℂ)^(-s)) + unitSeries K s a 0

def emBase (a K : ℕ) (s : ℂ) := baseRegular a K s + (a:ℂ)^(1-s)/(s-1)
def emPlain (a K : ℕ) (s : ℂ) : ℂ :=
  emBase a K s - rising s K * ∫ x in Set.Ioi (a:ℝ), radial s K x

def FiniteEMCheck (s Z : ℂ) (ε : ℝ) : Prop :=
  1/2 < s.re ∧ s ≠ 1 ∧ ∃ a K : ℕ, 0 < a ∧ 3 ≤ K ∧ Even K ∧
    ‖emBase a K s - Z‖ + ‖rising s K‖ * ((bernRadius K:ℝ) *
      ((a:ℝ)^(1-(s.re+K))/(s.re+K-1))) ≤ ε

open Filter
open scoped Topology

theorem pow_limit {s : ℂ} (hs : s.re < 0) :
    Tendsto (fun n : ℕ => (n:ℂ)^s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,neg_neg,Complex.norm_natCast_cpow_of_pos hn]

theorem emPlain_limit (K : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n => emPlain n K s) atTop (𝓝 (riemannZeta s)) := by
  have hp : Tendsto (fun n : ℕ => ∑ i ∈ Icc 1 n, (i:ℂ)^(-s)) atTop (𝓝 (riemannZeta s)) := by
    have ht := ((summable_nat_add_iff 1).mpr
      (Complex.summable_one_div_nat_cpow.mpr hs)).hasSum.tendsto_sum_nat
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hset (n : ℕ) : Icc 1 n = Ico 1 (n+1) := by ext i; simp
    simpa only [hset, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
      Nat.add_comm 1,Nat.cast_add,Nat.cast_one,Complex.cpow_neg,one_div] using ht
  have hsum : Tendsto (fun n : ℕ => unitSeries K s n 0) atTop (𝓝 0) := by
    unfold unitSeries
    simp only [Complex.ofReal_natCast]
    conv_rhs => rw [← Finset.sum_const_zero (s:=range K)]
    apply tendsto_finsetSum
    intro k _
    simpa only [mul_zero] using (pow_limit (s := -s-k)
      (by simp only [Complex.sub_re,Complex.neg_re,Complex.natCast_re]
          linarith [Nat.cast_nonneg (α:=ℝ) k])).const_mul
      (((bernoulliFun (k+1) 0:ℂ)/(k+1).factorial)*rising s k)
  have h2 := (pow_limit (s := 1-s) (by simp; linarith)).div_const (s-1)
  have h3 := (tendsto_integral_Ioi_zero (μ:=volume) (f:=radial s K)
    tendsto_natCast_atTop_atTop).const_mul (rising s K)
  simpa only [zero_div,mul_zero,sub_zero,add_zero,emPlain,emBase,baseRegular] using
    (((hp.add hsum).add h2).sub h3)

end
end ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
