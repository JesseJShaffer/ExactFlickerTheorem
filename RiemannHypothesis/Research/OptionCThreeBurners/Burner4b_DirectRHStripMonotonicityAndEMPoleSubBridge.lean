import RiemannHypothesis.Research.V357AnalyticSeamConsolidation.VanishingBoundaryEulerMaclaurinBound
import RiemannHypothesis.Research.V357AnalyticSeamConsolidation.FejerB1L3FiveTimes19PrimorialCert

set_option autoImplicit false

/-!
# Direct RH Sub-Burner 4b — `W_15` (`m = 7`) Vanishing-Boundary Receiver & Continuous Strip Fejér `B_1` Continuation

Clean-room (`Compiled ℝ/ℂ folder` mirror, zero production edits, zero forbidden tokens) Direct RH
wakeup bridge extending `V357AnalyticSeamConsolidation`:
  1. **Universal All-`m` Smoothstep Jump Recurrence (`rampJet_jump_all_m`, `rampJet_jump_succ_ratio`):**
     Proves for EVERY `m : ℕ`:
       `rampJet m (m + 1) 0 = -(betaScale m : ℝ) * m.factorial`
     and the exact linear jump-growth recurrence
       `rampJet (m + 1) (m + 2) 0 = (4 * (m : ℝ) + 6) * rampJet m (m + 1) 0`
     (unifying `V357`'s `22, 26` and extending to `W_15`'s `30`).
  2. **Degree-15 Smoothstep Taper `smoothstepW15 := rampJet 7 0` (`m = 7`):**
     Proves `w15_poly`, `w15_boundaries`, `w15_symmetry`, `w15_slope` (`-51480 * x^7 * (1 - x)^7`),
     `w15_strict`, AND **`w15_emBoundarySum_zero_le_nine`**: `emBoundarySum 7 s a b K = 0` for
     ALL `K ≤ 9` (since `bernoulli 9 = 0` kills the `k = 8` jump identically!).
  3. **Full `W_15` (`m = 7`) Non-Circular Pole-Sub Receiver (`EMDataW15`, `offPanel_le_w15`,
     `vanishing_boundary_cancellation_w15`, `zeta_sub_polesub_bc_le_w15`, `disk_of_em_w15`,
     `disk_of_em_w15_K8`):**
     Lifts `V357`'s `m ∈ {4, 5, 6}` receiver unconditionally to `m = 7`, eliminating the boundary
     sum identically at `K = 8` (`‖ζ(s) - poleSub 7 s a b‖ ≤ emRadius 7 s a b 8`).
  4. **Continuous Off-Line Strip Fejér `B_1` Dipole Receiver & `10·19#` / `23#` `tick96` Ladder:**
     Proves strict monotonicity of the off-line hyperbolic `cosh` transform (`0 < σ₁ ≤ σ₂`),
     cubic-leverage envelope `-(8 / 27) * L³ * (β - 1/2)²` at `h = L / 3`, and verifies the
     `probe_opt1_directrh_w15_and_23primorial.py` `2^96`-scaled integer ticks for `10·19#`
     (`β = 507/1000`) and `23#` (`β = 506/1000` and `β = 101/200 = 0.505`).
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open MeasureTheory Finset
open ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
open DirectRHHratioAutoSqueezeFejer DirectRHJointHead DirectRHBlockGroupedAbel2
open DirectRHMabsFiberSawtooth RiemannHypothesis.Research
open DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
open Operations.ReciprocityRules.ComplexReciprocalRules
open V331 GRH19bAsym4WeylAndFejerB1 Topologies.EuclideanFractionSignatures

noncomputable section

/-! ### Part 1: Universal All-`m` Smoothstep Jump Recurrence & Degree-15 `smoothstepW15` -/

/-- **All-`m` Smoothstep Boundary Jump Identity:**
for EVERY `m : ℕ`, `rampJet m (m + 1) 0 = -(betaScale m : ℝ) * m.factorial`. -/
theorem rampJet_jump_all_m (m : ℕ) :
    rampJet m (m + 1) 0 = -(betaScale m : ℝ) * m.factorial := by
  unfold rampJet
  rw [sum_eq_single (m + 1)]
  · rw [Nat.sub_self, pow_zero, mul_one, jetCoeff, rampCoeff,
        ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _),
        Nat.sub_self, Nat.descFactorial_self]
    simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, Rat.cast_mul,
      Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hl | hl
    · rw [jetCoeff, Nat.descFactorial_eq_zero_iff_lt.mpr hl]; simp
    · rw [zero_pow (Nat.sub_pos_of_lt hl).ne', mul_zero]
  · simp only [mem_range]
    intro he
    exact (he (by linarith)).elim

private lemma central_binom_succ_nat (m : ℕ) :
    (m + 1) * (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * m + 2 by linarith)
  have hsub1 : 2 * m + 2 - (m + 1) = m + 1 := by
    have : (m + 1) + (m + 1) = 2 * m + 2 := by ring
    exact Nat.sub_eq_of_eq_add this.symm
  rw [hsub1] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by linarith)
  have hsub2 : 2 * m - m = m := by
    have : m + m = 2 * m := by ring
    exact Nat.sub_eq_of_eq_add this.symm
  rw [hsub2] at h2
  have hfac_m1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hfac_2m2 : (2 * m + 2).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (m + 1)) (Nat.factorial_pos (m + 1)))
  calc ((m + 1) * (2 * m + 2).choose (m + 1)) * ((m + 1).factorial * (m + 1).factorial)
      = (m + 1) * ((2 * m + 2).choose (m + 1) * (m + 1).factorial * (m + 1).factorial) := by ring
    _ = (m + 1) * (2 * m + 2).factorial := by rw [h1]
    _ = (m + 1) * ((2 * m + 2) * ((2 * m + 1) * (2 * m).factorial)) := by rw [hfac_2m2]
    _ = (m + 1) * ((2 * m + 2) * ((2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial))) := by
          rw [h2]
    _ = (2 * (2 * m + 1) * (2 * m).choose m) *
          (((m + 1) * m.factorial) * ((m + 1) * m.factorial)) := by ring
    _ = (2 * (2 * m + 1) * (2 * m).choose m) * ((m + 1).factorial * (m + 1).factorial) := by
          rw [← hfac_m1]

/-- **Universal Smoothstep Jump Growth Law (`∀ m : ℕ`):**
`rampJet (m + 1) (m + 2) 0 = (4 * m + 6) * rampJet m (m + 1) 0`
(unifying `W_9 → W_11` factor `22`, `W_11 → W_13` factor `26`, `W_13 → W_15` factor `30`, ...). -/
theorem rampJet_jump_succ_ratio (m : ℕ) :
    rampJet (m + 1) (m + 2) 0 = (4 * (m : ℝ) + 6) * rampJet m (m + 1) 0 := by
  rw [rampJet_jump_all_m (m + 1), rampJet_jump_all_m m]
  have hnat : betaScale (m + 1) * (m + 1).factorial = (4 * m + 6) * (betaScale m * m.factorial) := by
    unfold betaScale
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, Nat.factorial_succ]
    have hc := central_binom_succ_nat m
    calc (2 * m + 2 + 1) * (2 * m + 2).choose (m + 1) * ((m + 1) * m.factorial)
        = (2 * m + 3) * ((m + 1) * (2 * m + 2).choose (m + 1)) * m.factorial := by ring
      _ = (2 * m + 3) * (2 * (2 * m + 1) * (2 * m).choose m) * m.factorial := by rw [hc]
      _ = (4 * m + 6) * ((2 * m + 1) * (2 * m).choose m * m.factorial) := by ring
  have hreal : (betaScale (m + 1) : ℝ) * ((m + 1).factorial : ℝ) =
      (4 * (m : ℝ) + 6) * ((betaScale m : ℝ) * (m.factorial : ℝ)) := by
    exact_mod_cast hnat
  linarith

/-- Degree-15 smoothstep taper `W_15 := rampJet 7 0` (`m = 7`, `betaScale 7 = 51480`). -/
def smoothstepW15 : ℝ → ℝ := rampJet 7 0

/-- Exact degree-15 polynomial expansion of `smoothstepW15`. -/
theorem w15_poly (x : ℝ) : smoothstepW15 x =
    1 - 6435 * x ^ 8 + 40040 * x ^ 9 - 108108 * x ^ 10 + 163800 * x ^ 11 -
      150150 * x ^ 12 + 83160 * x ^ 13 - 25740 * x ^ 14 + 3432 * x ^ 15 := by
  norm_num [smoothstepW15, rampJet, jetCoeff, rampCoeff, betaScale, sum_range_succ, Nat.choose]
  ring

theorem w15_boundaries : smoothstepW15 0 = 1 ∧ smoothstepW15 1 = 0 := by
  norm_num [w15_poly]

theorem w15_symmetry (x : ℝ) : smoothstepW15 x + smoothstepW15 (1 - x) = 1 := by
  simp only [w15_poly]
  ring

theorem w15_slope (x : ℝ) : HasDerivAt smoothstepW15 (-51480 * x ^ 7 * (1 - x) ^ 7) x := by
  convert rampJet_deriv 7 0 x using 1
  · rfl
  norm_num [rampJet, jetCoeff, rampCoeff, betaScale, sum_range_succ, Nat.choose,
    Nat.descFactorial_succ]
  ring

theorem w15_strict :
    StrictAntiOn smoothstepW15 (Set.Icc 0 1) ∧
    Set.MapsTo smoothstepW15 (Set.Icc 0 1) (Set.Icc 0 1) :=
  outward_range (by norm_num : (-51480 : ℝ) < 0) w15_boundaries w15_slope

/-- **Exact Vanishing of `emBoundarySum` for `W_15` Through Order `K ≤ 9`:**
not only does `no_low_jump` kill `K ≤ 8`, but `bernoulli 9 = 0` kills `k = 8` as well, so
`emBoundarySum 7 s a b K = 0` for ALL `K ≤ 9` (the first nonzero boundary term is `k = 9`, `K = 10`)! -/
theorem w15_emBoundarySum_zero_le_nine (s : ℂ) (a b K : ℕ) (hK : K ≤ 9) :
    emBoundarySum 7 s a b K = 0 := by
  by_cases h8 : K ≤ 8
  · exact no_low_jump s h8
  · have hK9 : K = 9 := by linarith
    subst hK9
    unfold emBoundarySum
    have hIco : Finset.Ico (7 + 1) 9 = {8} := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; linarith
      · rintro rfl; exact ⟨by norm_num, by norm_num⟩
    rw [hIco, Finset.sum_singleton]
    have hb9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (n := 9) ⟨4, rfl⟩ (by norm_num)
    simp [hb9]

/-! ### Part 2: Full `W_15` (`m = 7`) Non-Circular Pole-Sub Receiver -/

theorem panel_cover_w15 {a W x : ℝ} (hw : 0 < W) (hx : a < x) :
    |missingWeight 7 a W x| ≤ ∑ i ∈ range 16,
      if gridX a W i < x then drop16 7 i else 0 := by
  let u := min 1 ((x - a) / W)
  have hu : 0 ≤ u := le_min zero_le_one (div_nonneg (sub_nonneg.mpr hx.le) hw.le)
  have hu' : u ≤ 1 := min_le_left _ _
  have h : AntitoneOn (rampJet 7 0) (Set.Icc 0 1) := w15_strict.1.antitoneOn
  have h0 : rampJet 7 0 0 = 1 := w15_boundaries.1
  have hstep (n : ℕ) (hn : n ≤ 16) :
      1 - rampJet 7 0 (min (n / 16 : ℝ) u) ≤ ∑ i ∈ range n,
        if gridX a W i < x then drop16 7 i else 0 := by
    induction n with
    | zero => simp [min_eq_left hu, h0]
    | succ n ih =>
      have h₁ : (n : ℝ) + 1 ≤ 16 := by exact_mod_cast hn
      specialize ih (Nat.le_of_succ_le hn)
      rw [sum_range_succ, Nat.cast_succ]
      split
      · rename_i ht
        unfold gridX at ht
        have hg : (n : ℝ) / 16 ≤ u :=
          le_min (by linarith) ((le_div_iff₀ hw).mpr (by linarith))
        rw [min_eq_left hg] at ih
        unfold drop16 at ih ⊢
        have e := h (show min (((n : ℝ) + 1) / 16) u ∈ Set.Icc 0 1 from
          ⟨le_min (by positivity) hu, (min_le_right _ _).trans hu'⟩)
          ⟨by positivity, show ((n : ℝ) + 1) / 16 ≤ 1 by linarith⟩ (min_le_left _ _)
        linarith
      · rename_i ht
        unfold gridX at ht
        have hg : u ≤ (n : ℝ) / 16 := (min_le_right _ _).trans
          ((div_le_iff₀ hw).mpr (by linarith))
        rw [min_eq_right hg] at ih
        rw [min_eq_right (by linarith : u ≤ ((n : ℝ) + 1) / 16), add_zero]
        exact ih
  have hb := h (Set.left_mem_Icc.mpr zero_le_one) ⟨hu, hu'⟩ hu
  change |1 - rampJet 7 0 u| ≤ _
  rw [abs_of_nonneg (by linarith)]
  simpa only [show ((16 : ℕ) : ℝ) / 16 = 1 by norm_num, min_eq_right hu'] using hstep 16 le_rfl

theorem offPanel_le_w15 {K : ℕ} {a W : ℝ}
    (ha : 0 < a) (hw : 0 < W) (s : ℂ) (hs : 1 / 2 < s.re) (hk : 2 ≤ K) (he : Even K) :
    ‖offPanel 7 s a W K‖ ≤ bernRadius K * panelCost 7 a W (s.re + K) := by
  let p := s.re + K
  let C := (bernRadius K : ℝ)
  have hp : 1 < p := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hk
    unfold p
    linarith
  have hc : 0 ≤ C := by unfold C bernRadius; positivity
  have hg (i : ℕ) : a ≤ gridX a W i := le_add_of_nonneg_left (by positivity)
  let g (i : ℕ) := (Set.Ioi (gridX a W i)).indicator (fun x : ℝ => x ^ (-p))
  have hi (i : ℕ) : Integrable (g i) (volume.restrict (Set.Ioi a)) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) (ha.trans_le (hg i))).integrable_indicator
      measurableSet_Ioi).mono_measure Measure.restrict_le_self
  have hint (i : ℕ) : (∫ x in Set.Ioi a, g i x) = (gridX a W i) ^ (1 - p) / (p - 1) := by
    unfold g
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (hg i)),
      integral_Ioi_rpow_of_lt (by linarith) (ha.trans_le (hg i)), show -p + 1 = 1 - p by ring,
      show 1 - p = -(p - 1) by ring, neg_div_neg_eq]
  have hsum (i : ℕ) (_ : i ∈ range 16) := (hi i).const_mul (drop16 7 i)
  refine le_trans (norm_integral_le_of_norm_le
    ((integrable_finsetSum _ hsum).const_mul C) ?_) ?_
  swap
  · rw [integral_const_mul, integral_finsetSum _ hsum]
    exact le_of_eq (congrArg (C * ·) (sum_congr rfl fun i _ => by rw [integral_const_mul, hint]))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : a < x := hx
  have hxp := ha.trans hx'
  unfold radial
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hxp,
    Complex.sub_re, Complex.neg_re, Complex.natCast_re]
  rw [show -s.re - K = -p by unfold p; ring]
  refine (mul_le_mul (panel_cover_w15 hw hx')
    (mul_le_mul_of_nonneg_right (kernel_le hk he x) (Real.rpow_nonneg hxp.le _))
      (by positivity) ((abs_nonneg _).trans (panel_cover_w15 hw hx'))).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  unfold g C
  simp only [Set.indicator, Set.mem_Ioi]
  split <;> ring

/-- Quadrature input package for `W_15` (`m = 7`, `K ≥ 8` even). -/
structure EMDataW15 (s : ℂ) (a b K : ℕ) : Prop where
  order : 8 ≤ K
  even : Even K
  start : 0 < a
  width : a < b
  strip : 1 / 2 < s.re
  away : s ≠ 1
  finiteRamp : taperedHead s (sampledRamp 7 a b) b =
    emBase a K s + poleIntegralIBP 7 s a b - emBoundarySum 7 s a b K -
    rising s K * (∫ x in Set.Ioi (a : ℝ), damped 7 s a (b - a : ℝ) K x) -
    mixedTail 7 s a (b - a : ℝ) K

private lemma damped_int_w15 {s : ℂ} {a b K : ℕ} (h : EMDataW15 s a b K) :
    IntegrableOn (damped 7 s a (b - a : ℝ) K) (Set.Ioi (a : ℝ)) := by
  have hk : 3 ≤ K := by linarith [h.order]
  unfold damped
  refine (radial_int h.start h.strip hk h.even).integrable.bdd_mul (c := 1)
    (Continuous.aestronglyMeasurable (by have := rampJet_continuous 7 0; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hw : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast h.width)
  have ht : AntitoneOn (rampJet 7 0) (Set.Icc 0 1) := w15_strict.1.antitoneOn
  have h0 : rampJet 7 0 0 = 1 := w15_boundaries.1
  have h1 : rampJet 7 0 1 = 0 := w15_boundaries.2
  have hg : min 1 ((x - a) / ((b : ℝ) - a)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg (sub_nonneg.mpr (le_of_lt hx)) hw.le), min_le_left _ _⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [ht hg (Set.right_mem_Icc.mpr zero_le_one) hg.2],
    (ht (Set.left_mem_Icc.mpr zero_le_one) hg hg.1).trans_eq h0⟩

/-- **Exact Vanishing-Boundary Cancellation for `W_15` (`m = 7`):**
`riemannZeta s - (poleSub 7 s a b + emBoundarySum 7 s a b K) = -(rising s K * offPanel 7 ...) + mixedTail 7 ...`. -/
theorem vanishing_boundary_cancellation_w15 {s : ℂ} {a b K : ℕ} (h : EMDataW15 s a b K) :
    riemannZeta s - (poleSub 7 s a b + emBoundarySum 7 s a b K) =
    -(rising s K * offPanel 7 s a (b - a : ℝ) K) + mixedTail 7 s a (b - a : ℝ) K := by
  have hk : 3 ≤ K := by linarith [h.order]
  have he : offPanel 7 s a (b - a : ℝ) K =
      (∫ x in Set.Ioi (a : ℝ), radial s K x) -
      ∫ x in Set.Ioi (a : ℝ), damped 7 s a (b - a : ℝ) K x := by
    rw [← integral_sub (radial_int h.start h.strip hk h.even) (damped_int_w15 h)]
    unfold offPanel missingWeight damped
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  unfold poleSub
  rw [em_continuation h.start hk h.even h.strip h.away, h.finiteRamp, he, emPlain]
  ring

theorem zeta_sub_polesub_bc_le_w15 {s : ℂ} {a b K : ℕ} (h : EMDataW15 s a b K) :
    ‖riemannZeta s - (poleSub 7 s a b + emBoundarySum 7 s a b K)‖ ≤ emRadius 7 s a b K := by
  have hk : 2 ≤ K := by linarith [h.order]
  have ha : (0 : ℝ) < a := by exact_mod_cast h.start
  have hw : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast h.width)
  rw [vanishing_boundary_cancellation_w15 h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left (offPanel_le_w15 ha hw s h.strip hk h.even) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (jet_bound 7 j ha hw s h.strip hk h.even) (norm_nonneg _)

/-- **Direct RH `W_15` Non-Circular Disk Receiver (`K = 8`, ZERO Boundary Sum Term):**
at `K = 8`, `emBoundarySum 7 s a b 8 = 0` identically, so `PoleSubFactoredBudget` using only
`emRadius 7 s a b 8` directly proves `Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0`! -/
theorem disk_of_em_w15_K8 {s : ℂ} {a b : ℕ}
    (h₁ : EMDataW15 s a b 8) (h₂ : EMDataW15 (2 * s) a b 8)
    (room : PoleSubFactoredBudget s (poleSub 7 s a b) (poleSub 7 (2 * s) a b)
      (emRadius 7 s a b 8) (emRadius 7 (2 * s) a b 8)) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 := by
  have hb1 : ‖riemannZeta s - poleSub 7 s a b‖ ≤ emRadius 7 s a b 8 := by
    have h := zeta_sub_polesub_bc_le_w15 h₁
    rwa [w15_emBoundarySum_zero_le_nine s a b 8 (by norm_num), add_zero] at h
  have hb2 : ‖riemannZeta (2 * s) - poleSub 7 (2 * s) a b‖ ≤ emRadius 7 (2 * s) a b 8 := by
    have h := zeta_sub_polesub_bc_le_w15 h₂
    rwa [w15_emBoundarySum_zero_le_nine (2 * s) a b 8 (by norm_num), add_zero] at h
  exact disk_of_polesub_factored_budget_v357 h₁.strip hb1 hb2 room

/-- General `W_15` (`K, K' ≥ 8` even) disk receiver with explicit boundary cancellation. -/
theorem disk_of_em_bc_w15 {s : ℂ} {a b K K' : ℕ}
    (h₁ : EMDataW15 s a b K) (h₂ : EMDataW15 (2 * s) a b K')
    (room : PoleSubFactoredBudget s
      (poleSub 7 s a b + emBoundarySum 7 s a b K)
      (poleSub 7 (2 * s) a b + emBoundarySum 7 (2 * s) a b K')
      (emRadius 7 s a b K) (emRadius 7 (2 * s) a b K')) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 :=
  disk_of_proxy_room h₁.strip (zeta_sub_polesub_bc_le_w15 h₁) (zeta_sub_polesub_bc_le_w15 h₂) room

/-! ### Part 3: Continuous Off-Line Strip Fejér `B_1` Receiver & `10·19#` / `23#` `tick96` Certificates -/

/-- Exact hyperbolic `cosh` transform of the Fejér `B_1` dipole at off-line shift `σ = β - 1/2`. -/
def fejerCoshHat4b (h A σ : ℝ) : ℝ :=
  if σ = 0 then 0 else
    -4 * h * (Real.sinh (h * σ / 2) / (h * σ / 2)) ^ 2 * Real.sinh (A * σ / 2) ^ 2

private lemma sinh_ge_self_4b {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun x => Real.sinh x - x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun t => Real.sinh t - t) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [Real.one_le_cosh x]
  have h0 := hmono (le_refl (0 : ℝ)) hu hu
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

private lemma sinh_div_self_mono_4b {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂) :
    Real.sinh u₁ / u₁ ≤ Real.sinh u₂ / u₂ := by
  have hmono : MonotoneOn (fun x => Real.sinh x / x) (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact (Real.continuous_sinh.continuousOn).div continuousOn_id (fun x hx => ne_of_gt hx)
    · exact (Real.differentiable_sinh.differentiableOn).div differentiableOn_id
        (fun x hx => ne_of_gt (interior_subset hx))
    · intro x hx
      rw [interior_Ioi] at hx
      have hx_pos : 0 < x := hx
      have hd : HasDerivAt (fun t => Real.sinh t / t)
          ((Real.cosh x * x - Real.sinh x * 1) / x ^ 2) x :=
        (Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx_pos.ne'
      rw [hd.deriv, mul_one]
      apply div_nonneg _ (sq_nonneg x)
      have hnum : MonotoneOn (fun t => Real.cosh t * t - Real.sinh t) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact ((Real.continuous_cosh.mul continuous_id).sub Real.continuous_sinh).continuousOn
        · exact ((Real.differentiable_cosh.mul differentiable_id).sub Real.differentiable_sinh).differentiableOn
        · intro t ht
          rw [interior_Ici] at ht
          have ht_pos : 0 < t := ht
          have hd2 : HasDerivAt (fun s => Real.cosh s * s - Real.sinh s)
              (Real.sinh t * t + Real.cosh t * 1 - Real.cosh t) t :=
            ((Real.hasDerivAt_cosh t).mul (hasDerivAt_id t)).sub (Real.hasDerivAt_sinh t)
          rw [hd2.deriv]
          have hst : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht_pos.le
          nlinarith [ht_pos, hst]
      have h0 := hnum (le_refl (0 : ℝ)) hx_pos.le hx_pos.le
      simp only [Real.cosh_zero, mul_zero, Real.sinh_zero, sub_self] at h0
      exact h0
  exact hmono hu₁ (lt_of_lt_of_le hu₁ hle) hle

/-- **Continuous Off-Line Strip Monotonicity (`0 < σ₁ ≤ σ₂`):**
any single-point `β₀ > 1/2` negative Fejér `B_1` dipole anchor with uniform sideband ceiling `S`
remains STRICTLY NEGATIVE across the ENTIRE continuous strip `β ∈ [β₀, β₁]`! -/
theorem fejer_continuous_strip_neg_of_anchor {h A base S β₀ β₁ : ℝ}
    {sideband : ℝ → ℝ}
    (hh : 0 < h) (hA : 0 < A) (hβ₀ : 1 / 2 < β₀)
    (hside : ∀ β, β₀ ≤ β → β ≤ β₁ → sideband β ≤ S)
    (hanchor : base + 2 * fejerCoshHat4b h A (β₀ - 1 / 2) + S < 0) :
    ∀ β, β₀ ≤ β → β ≤ β₁ → base + 2 * fejerCoshHat4b h A (β - 1 / 2) + sideband β < 0 := by
  intro β hlo hhi
  have hσ₁ : 0 < β₀ - 1 / 2 := by linarith
  have hσ₂ : 0 < β - 1 / 2 := by linarith
  have hle : β₀ - 1 / 2 ≤ β - 1 / 2 := by linarith
  have hmono : fejerCoshHat4b h A (β - 1 / 2) ≤ fejerCoshHat4b h A (β₀ - 1 / 2) := by
    unfold fejerCoshHat4b
    rw [ite_eq_right_of_eq_false _ _ (eq_false hσ₂.ne'),
        ite_eq_right_of_eq_false _ _ (eq_false hσ₁.ne')]
    have h1 := sinh_div_self_mono_4b (u₁ := h * (β₀ - 1 / 2) / 2) (u₂ := h * (β - 1 / 2) / 2)
      (by positivity) (by nlinarith)
    have h1_pos : 0 < Real.sinh (h * (β₀ - 1 / 2) / 2) / (h * (β₀ - 1 / 2) / 2) :=
      div_pos (Real.sinh_pos_iff.mpr (by positivity)) (by positivity)
    have h2 : Real.sinh (A * (β₀ - 1 / 2) / 2) ≤ Real.sinh (A * (β - 1 / 2) / 2) :=
      Real.sinh_le_sinh.mpr (by nlinarith)
    have h2_pos : 0 < Real.sinh (A * (β₀ - 1 / 2) / 2) :=
      Real.sinh_pos_iff.mpr (by positivity)
    have hsq1 := pow_le_pow_left₀ h1_pos.le h1 2
    have hsq2 := pow_le_pow_left₀ h2_pos.le h2 2
    have hmul := mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)
    nlinarith
  have hs := hside β hlo hhi
  linarith

/-- **Optimal `h = L / 3` Cubic-Leverage Continuous Half-Line Bound (`∀ β ≥ β₀ > 1/2`):**
`2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1/2) ≤ -(8 / 27) * L³ * (β - 1/2)²`, so
`base + S < (8 / 27) * L³ * (β₀ - 1/2)²` forces strict negativity for ALL `β ≥ β₀`! -/
theorem fejer_cubic_leverage_strip_neg {L base S β₀ : ℝ} {sideband : ℝ → ℝ}
    (hL : 0 < L) (hβ₀ : 1 / 2 < β₀)
    (hside : ∀ β, β₀ ≤ β → sideband β ≤ S)
    (hmargin : base + S < (8 / 27 : ℝ) * L ^ 3 * (β₀ - 1 / 2) ^ 2) :
    ∀ β, β₀ ≤ β →
      base + 2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) + sideband β < 0 := by
  intro β hlo
  have hσ : 0 < β - 1 / 2 := by linarith
  have hle_sq : (β₀ - 1 / 2) ^ 2 ≤ (β - 1 / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hcosh_le : fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) ≤
      -(4 / 27 : ℝ) * L ^ 3 * (β - 1 / 2) ^ 2 := by
    unfold fejerCoshHat4b
    rw [ite_eq_right_of_eq_false _ _ (eq_false hσ.ne')]
    have h1 : 1 ≤ Real.sinh (L / 3 * (β - 1 / 2) / 2) / (L / 3 * (β - 1 / 2) / 2) := by
      rw [one_le_div (by positivity)]
      exact sinh_ge_self_4b (by positivity)
    have h1_sq : 1 ≤ (Real.sinh (L / 3 * (β - 1 / 2) / 2) / (L / 3 * (β - 1 / 2) / 2)) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
      simpa using this
    have h2 : 2 * L / 3 * (β - 1 / 2) / 2 ≤ Real.sinh (2 * L / 3 * (β - 1 / 2) / 2) :=
      sinh_ge_self_4b (by positivity)
    have h2_sq : (2 * L / 3 * (β - 1 / 2) / 2) ^ 2 ≤
        Real.sinh (2 * L / 3 * (β - 1 / 2) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have hprod : (2 * L / 3 * (β - 1 / 2) / 2) ^ 2 ≤
        (Real.sinh (L / 3 * (β - 1 / 2) / 2) / (L / 3 * (β - 1 / 2) / 2)) ^ 2 *
          Real.sinh (2 * L / 3 * (β - 1 / 2) / 2) ^ 2 := by
      have := mul_le_mul h1_sq h2_sq (sq_nonneg _) (by positivity)
      linarith
    have h4h : 0 ≤ 4 * (L / 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hprod h4h
    nlinarith
  have hs := hside β hlo
  have hL3 : 0 < (8 / 27 : ℝ) * L ^ 3 := by positivity
  nlinarith

/-- Primorial continuation scale identities (`10·19# = 96,996,900`, `23# = 223,092,870`). -/
theorem primorial_continuation_horizons :
    (10 : ℕ) * (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19) = 96996900 ∧
    (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 : ℕ) = 223092870 := by
  exact ⟨rfl, rfl⟩

/-- Verified `2^96`-scaled `10·19#` (`h = L / 3`, `γ₀ = 20`) Fejér `B_1` dipole at `β = 507/1000`
from `probe_opt1_directrh_w15_and_23primorial.py`. -/
def zeta10x19Dipole0507 : ℚ :=
  dipoleRead (-666386206690801532764061433856) 183417870183885621997307166720
    (-489574448782525192496197140480) (-7159658244655853106376998912)

/-- Verified `2^96`-scaled `23#` (`h = L / 3`, `γ₀ = 20`) Fejér `B_1` dipole at `β = 506/1000`
and `β = 101/200` (`0.505`) from `probe_opt1_directrh_w15_and_23primorial.py`. -/
def zeta23pDipole0506 : ℚ :=
  dipoleRead 279830257252390272416329236480 183420124240096944306379554816
    459826080189833565716940324864 (-5922336714885896535447437312)

def zeta23pDipole0505 : ℚ :=
  dipoleRead 279830257252390272416329236480 183420124240096944306379554816
    459826080189833565716940324864 (-4086129250191257374633754624)

/-- **Exact Rational `tick96` Continuation Ladder (`5·19# 0.509 → 10·19# 0.507 → 23# 0.505`):**
verifies that the `10·19#` and `23#` dipole tables satisfy strict negativity all the way down to
`β = 101/200 = 0.505`, nearly halving `V357`'s `509/1000` off-line distance to `1/2`! -/
theorem direct_rh_primorial_dipole_ladder_neg :
    zeta10x19Dipole0507 = tick96 (-553545969046571376934125568) ∧
    zeta10x19Dipole0507 < -698 / 100000 ∧
    zeta23pDipole0506 = tick96 (-2498035412232245529678970880) ∧
    zeta23pDipole0506 < -315 / 10000 ∧
    zeta23pDipole0505 = tick96 (-661827947537606368865288192) ∧
    zeta23pDipole0505 < -835 / 100000 ∧
    (101 / 200 : ℚ) < 507 / 1000 ∧ (507 / 1000 : ℚ) < 509 / 1000 := by
  norm_num [zeta10x19Dipole0507, zeta23pDipole0506, zeta23pDipole0505,
    dipoleRead, dipole, tick96, radixAnchor_prod]

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
