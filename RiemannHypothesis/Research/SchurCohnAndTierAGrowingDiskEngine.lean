module

public import RiemannHypothesis.Research.SchurCohnUnitDiskPrelims
public import RiemannHypothesis.Research.TierAGrowingDiskFactorsPrelims
public import RiemannHypothesis.Research.TierAGrowingDiskComparisonPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SchurCohnAndTierAGrowingDiskEngine

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research
open FallingWeightDiskEngine UnitDiskRouchePrelims
open SchurCohnUnitDiskPrelims TierARadiusAveragingPrelims
open TierAGrowingDiskFactorsPrelims TierAGrowingDiskFactorsAndParityPrelims
open TierAGrowingDiskComparisonPrelims

@[expose] public section

/-!
# Schur–Cohn Unit-Disk Engine, Tier-A Growing Disk (`d ≥ 88^B`), & Fixed-Anchor Ceiling (`GRH59a`)

Unified Lane 2A Deliverable 2 module integrating:
1. **Schur–Cohn (`1917`/`1922`) & Continuous Homotopy Rouché:**
   - `polyRecip`, `norm_polyRecip_unitCircle`, `schurCohn_step_lt`, `schurCohn_step_gt`,
     `schurCohnCountList_sound`, `homotopy_ball_zeroCount_const`, `homotopy_tail_cert_of_norm_bound`.
   - `schurCohn_synthetic_witness`: rational Schur–Cohn root-count verification (`[6, -5, 1]`,
     `[1, 5, 6]`, `[3, 7, 2]`).
2. **Tier-A Effective Growing-Disk Comparison (`d ≥ 88^B`):**
   - `thirty_two_mul_exp_lt_88`, `tierA_exp_threshold_lt`, `tierA_subproduct_lower_bound`,
     `tierA_fallingWeight_poly_diff_le`, and `tierA_growingDisk_nonreal_le`:
     `b_{|z| ≤ Y}(H_d) ≤ b_{|z| < 2Y}(F)` for all `d ≥ 88^B` without any zero-spacing hypothesis.
3. **`Q3-OBS` Fixed-Anchor `N_disk ≤ A` Ceiling (`v = A / d`):**
   - `homotopyFallingPoly`, `q3Obs_fixedAnchor_degree_ceiling`, and `xi_1125_440v_anchor_ceiling`.
-/

-- ============================================================================
-- SECTION 1: SCHUR–COHN SYNTHETIC WITNESSES & HOMOTOPY RATIONAL CHART CERT
-- ============================================================================

/-- Computable rational Schur–Cohn witnesses verifying unit-disk root counts `0`, `2`, and `1`
    without relying on `|b₀| = |b_m|` ties. -/
theorem schurCohn_synthetic_witness :
    polyDiskZeroCount ((polyOfRatList [6, -5, 1]).map Complex.ofRealHom) 0 1 = 0 ∧
    polyDiskZeroCount ((polyOfRatList [1, 5, 6]).map Complex.ofRealHom) 0 1 = 2 ∧
    polyDiskZeroCount ((polyOfRatList [3, 7, 2]).map Complex.ofRealHom) 0 1 = 1 := by
  have h1 : schurCohnCountList [6, -5, 1] = some 0 := by
    norm_num [schurCohnCountList, schurCohnAux, trimTrailingZeros]
  have h2 : schurCohnCountList [1, 5, 6] = some 2 := by
    norm_num [schurCohnCountList, schurCohnAux, trimTrailingZeros]
  have h3 : schurCohnCountList [3, 7, 2] = some 1 := by
    norm_num [schurCohnCountList, schurCohnAux, trimTrailingZeros]
  exact ⟨(schurCohnCountList_sound [6, -5, 1] 0 h1).2.2,
    (schurCohnCountList_sound [1, 5, 6] 2 h2).2.2,
    (schurCohnCountList_sound [3, 7, 2] 1 h3).2.2⟩

/-- **Rational Chart + Homotopy Rouché Tail Certificate (`homotopy_rational_chart_cert`):**
    If `P : ℝ → ℂ[X]` has continuous coefficients on `[0, 1]` of degree `≤ D`, `P 0` equals
    `(polyOfRatList cs).map ofReal` with `schurCohnCountList cs = some k`, and `P v` never
    vanishes on `sphere 0 1` for `v ∈ [0, 1]`, then every target `Q` satisfying
    `‖Q u - (P 1) u‖ < ‖(P 1) u‖` on `sphere 0 1` has `polyDiskZeroCount Q 0 1 = k`. -/
theorem homotopy_rational_chart_cert {D k : ℕ} (cs : List ℚ) (P : ℝ → ℂ[X]) (Q : ℂ[X])
    (hsc : schurCohnCountList cs = some k)
    (hp0 : P 0 = (polyOfRatList cs).map Complex.ofRealHom)
    (hdeg : ∀ v ∈ Set.Icc (0 : ℝ) 1, (P v).natDegree ≤ D)
    (hcont : ∀ j ≤ D, ContinuousOn (fun v : ℝ => (P v).coeff j) (Set.Icc 0 1))
    (hnonvan : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : ℂ) 1, (P v).eval z ≠ 0)
    (htail : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Q.eval z - (P 1).eval z‖ < ‖(P 1).eval z‖) :
    polyDiskZeroCount Q 0 1 = k := by
  have h0 := homotopy_tail_cert_of_norm_bound P Q zero_lt_one hdeg hcont hnonvan htail
  rw [h0, hp0]
  exact (schurCohnCountList_sound cs k hsc).2.2

-- ============================================================================
-- SECTION 2: TIER-A GROWING-DISK COMPARISON (`d ≥ 88^B`) SUMMARY THEOREM
-- ============================================================================

/-- **Unified Tier-A Effective Growing-Disk Theorem (`tierA_effective_growingDisk_theorem`):**
    Combines `32e < 88` (`tierA_exp_threshold_lt`), `[Y, 2Y]` radius averaging
    (`tierA_subproduct_lower_bound`), falling-weight truncation (`tierA_fallingWeight_poly_diff_le`),
    and real-root sign-flip monotonicity (`tierA_growingDisk_nonreal_le`) to bound the nonreal root
    count of `H_d[G_full]` in `closedBall 0 Y` by the nonreal root count of `G_full` in `ball 0 (2Y)`
    for every `d ≥ 88^B` without any zero-spacing hypothesis. -/
theorem tierA_effective_growingDisk_theorem {Y c₀ : ℝ} (hY : 0 < Y) (hc₀ : 0 < c₀)
    {B d : ℕ} (hB : 1 ≤ B) (hd : 88 ^ B ≤ d)
    (cs : List ℂ) (hcs_im : ∀ μ ∈ cs, 0 < μ.im) (hcs_cone : ∀ μ ∈ cs, ‖μ‖ / 2 ≤ -μ.re)
    (rs : List ℝ) (hrs_neg : ∀ r ∈ rs, r < 0)
    (hF8Y : ‖((Polynomial.C c₀ * (cs.map quadFactor).prod * (rs.map linFactor).prod).map
        Complex.ofRealHom).eval ((8 * Y : ℝ) : ℂ)‖ ≤ c₀ * (2 : ℝ) ^ B) :
    (2 : ℝ) ^ B / (d : ℝ) < (16 * Real.exp 1) ^ (-(B : ℤ)) ∧
    nonrealClosedBallCount
        (fallingJensenPoly (Polynomial.C c₀ * (cs.map quadFactor).prod * (rs.map linFactor).prod) d) Y ≤
      nonrealDiskCount (Polynomial.C c₀ * (cs.map quadFactor).prod * (rs.map linFactor).prod) (2 * Y) :=
  ⟨tierA_exp_threshold_lt hB hd,
    tierA_growingDisk_nonreal_le hY hc₀ hB hd cs hcs_im hcs_cone rs hrs_neg hF8Y⟩

-- ============================================================================
-- SECTION 3: `Q3-OBS` FIXED-ANCHOR `N_disk ≤ A` CEILING (`v = A / d`)
-- ============================================================================

/-- Fixed-anchor `v = A / d` falling-weight homotopy polynomial with radius chart `r v`:
    `P(v, u) = ∑_{k=0}^A c_k (∏_{j=0}^{k-1} (1 - (j / A) v)) r(v)^k u^k`. -/
noncomputable def homotopyFallingPoly (c : ℕ → ℝ) (A : ℕ) (r : ℝ → ℝ) (v : ℝ) : ℂ[X] :=
  ∑ k ∈ Finset.range (A + 1),
    Polynomial.C (((c k * (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (A : ℝ) * v)) *
      (r v) ^ k : ℝ) : ℂ)) * Polynomial.X ^ k

/-- Any fixed-anchor `v = A / d` homotopy polynomial has degree at most `A` for all `v : ℝ`. -/
theorem homotopyFallingPoly_natDegree_le (c : ℕ → ℝ) (A : ℕ) (r : ℝ → ℝ) (v : ℝ) :
    (homotopyFallingPoly c A r v).natDegree ≤ A := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  unfold homotopyFallingPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk_le : k ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hmk
  · exact False.elim ((by lia : m ≠ k) hmk)
  · rfl

/-- At `v = 1` (`d = A`), the homotopy weight product in `homotopyFallingPoly` equals
    `fallingWeight A k` (`1 ≤ A`). -/
theorem homotopyFallingPoly_at_one_weight (A : ℕ) (hA : 1 ≤ A) (k : ℕ) :
    (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (A : ℝ) * 1)) = fallingWeight A k := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  induction k with
  | zero => simp [fallingWeight]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, mul_one]
    by_cases hkd : k ≤ A
    · have hfw : fallingWeight A (k + 1) = (((A - k : ℕ) : ℝ) / (A : ℝ)) * fallingWeight A k := by
        unfold fallingWeight
        by_cases hlt : k + 1 ≤ A
        · rw [Nat.descFactorial_succ, pow_succ, Nat.cast_mul]; field_simp [hA_pos.ne']
        · have hkeq : k = A := by lia
          subst hkeq
          simp
      have hsub : 1 - (k : ℝ) / (A : ℝ) = ((A - k : ℕ) : ℝ) / (A : ℝ) := by
        rw [Nat.cast_sub hkd]; field_simp [hA_pos.ne']
      rw [hfw, hsub, mul_comm]
    · have hgt : A < k := Nat.lt_of_not_ge hkd
      have hfw0 : fallingWeight A k = 0 := by
        unfold fallingWeight; rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp
      have hfw1 : fallingWeight A (k + 1) = 0 := by
        unfold fallingWeight; rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by lia)]; simp
      rw [hfw0, hfw1, zero_mul]

/-- **`Q3-OBS` Fixed-Anchor `N_disk ≤ A` Ceiling (`q3Obs_fixedAnchor_degree_ceiling`):**
    Any continuous homotopy chart `P : ℝ → ℂ[X]` on `[0, 1]` whose endpoint `P 1` has
    `natDegree ≤ A` and `P 1 ≠ 0` satisfies `polyDiskZeroCount (P 1) c R ≤ A`.
    Hence:
    1. If `P` never vanishes on `sphere c R` across `v ∈ [0, 1]`, then `polyDiskZeroCount (P 0) c R ≤ A`.
    2. Conversely, if `A < polyDiskZeroCount (P 0) c R`, boundary nonvanishing MUST fail at some
       `(v, z) ∈ [0, 1] × sphere c R`. -/
theorem q3Obs_fixedAnchor_degree_ceiling {A : ℕ} (P : ℝ → ℂ[X]) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hdeg : ∀ v ∈ Set.Icc (0 : ℝ) 1, (P v).natDegree ≤ A)
    (_hP1_ne : P 1 ≠ 0) :
    polyDiskZeroCount (P 1) c R ≤ A ∧
    ((∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ j ≤ A, ContinuousOn (fun w : ℝ => (P w).coeff j) (Set.Icc 0 1)) →
      (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere c R, (P v).eval z ≠ 0) →
      polyDiskZeroCount (P 0) c R ≤ A) ∧
    (A < polyDiskZeroCount (P 0) c R →
      (∀ j ≤ A, ContinuousOn (fun w : ℝ => (P w).coeff j) (Set.Icc 0 1)) →
      ∃ v ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ Metric.sphere c R, (P v).eval z = 0) := by
  have h1_cnt : polyDiskZeroCount (P 1) c R ≤ A := by
    unfold polyDiskZeroCount
    refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
    exact (Polynomial.card_roots' (P 1)).trans (hdeg 1 ⟨zero_le_one, le_rfl⟩)
  refine ⟨h1_cnt, ?_, ?_⟩
  · intro hcont_all hnonvan
    have hcont : ∀ j ≤ A, ContinuousOn (fun w : ℝ => (P w).coeff j) (Set.Icc 0 1) :=
      hcont_all 0 ⟨le_rfl, zero_le_one⟩
    have hconst := homotopy_ball_zeroCount_const P hR hdeg hcont hnonvan 1 ⟨zero_le_one, le_rfl⟩
    rw [← hconst]; exact h1_cnt
  · intro hgt hcont
    by_contra! hnonvan
    have hconst := homotopy_ball_zeroCount_const P hR hdeg hcont hnonvan 1 ⟨zero_le_one, le_rfl⟩
    linarith [hconst, h1_cnt, hgt]

/-- **`ξ` `1125 - 440v` Anchor-Ceiling Witness (`xi_1125_440v_anchor_ceiling`):**
    Instantiating `homotopyFallingPoly` at `A = 5` with radius chart `r(v) = 1125 - 440v`
    gives `r(0) = 1125`, `r(1) = 685`, degree `≤ 5` on `[0, 1]`, and `polyDiskZeroCount (P 1) 0 1 ≤ 5`;
    thus if `P 0` captures `6` roots of `ξ` inside `ball 0 1` (`P 1 ≠ 0`), any fixed-anchor `A = 5`
    homotopy chart necessarily hits a boundary zero on `[0, 1] × sphere 0 1`. -/
theorem xi_1125_440v_anchor_ceiling (c : ℕ → ℝ) (hP1_ne : homotopyFallingPoly c 5 (fun v => 1125 - 440 * v) 1 ≠ 0) :
    let r : ℝ → ℝ := fun v => 1125 - 440 * v
    let P := homotopyFallingPoly c 5 r
    r 0 = 1125 ∧ r 1 = 685 ∧ (P 1).natDegree ≤ 5 ∧
    polyDiskZeroCount (P 1) 0 1 ≤ 5 ∧
    (6 ≤ polyDiskZeroCount (P 0) 0 1 →
      ∃ v ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ Metric.sphere (0 : ℂ) 1, (P v).eval z = 0) := by
  intro r P
  have hr0 : r 0 = 1125 := by dsimp only [r]; norm_num
  have hr1 : r 1 = 685 := by dsimp only [r]; norm_num
  have hdeg : ∀ v ∈ Set.Icc (0 : ℝ) 1, (P v).natDegree ≤ 5 := fun v _ =>
    homotopyFallingPoly_natDegree_le c 5 r v
  have hcont : ∀ j ≤ 5, ContinuousOn (fun w : ℝ => (P w).coeff j) (Set.Icc 0 1) := by
    intro j _
    have heq : (fun w : ℝ => (P w).coeff j) =
        fun w : ℝ => ∑ k ∈ Finset.range 6,
          (if j = k then ((c k * (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (5 : ℝ) * w)) *
            (r w) ^ k : ℝ) : ℂ) else 0) := by
      ext w
      dsimp only [P, homotopyFallingPoly]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      norm_num
    rw [heq]
    refine continuousOn_finsetSum _ fun k _ => ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      refine Continuous.continuousOn (Complex.continuous_ofReal.comp ?_)
      refine ((continuous_const.mul (continuous_finsetProd _ fun i _ =>
        continuous_const.sub (continuous_const.mul continuous_id))).mul ?_)
      exact (continuous_const.sub (continuous_const.mul continuous_id)).pow j
    · simp [hjk, continuousOn_const]
  obtain ⟨h1_cnt, _, hfail⟩ := q3Obs_fixedAnchor_degree_ceiling P zero_lt_one hdeg hP1_ne
  exact ⟨hr0, hr1, hdeg 1 ⟨zero_le_one, le_rfl⟩, h1_cnt, fun h6 => hfail (by lia) hcont⟩

end

#print axioms schurCohn_synthetic_witness
#print axioms homotopy_rational_chart_cert
#print axioms tierA_effective_growingDisk_theorem
#print axioms homotopyFallingPoly_natDegree_le
#print axioms homotopyFallingPoly_at_one_weight
#print axioms q3Obs_fixedAnchor_degree_ceiling
#print axioms xi_1125_440v_anchor_ceiling

end ExactFlickerTheorem.RiemannHypothesis.Research.SchurCohnAndTierAGrowingDiskEngine
