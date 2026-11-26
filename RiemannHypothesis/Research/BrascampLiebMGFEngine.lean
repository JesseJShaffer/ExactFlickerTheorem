module

public import RiemannHypothesis.Research.Chi4CramerRaoBrascampLiebSandwich

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebMGFEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: 1D BRASCAMP–LIEB FOR `g(u) = u` & SUB-GAUSSIAN MGF CONCENTRATION
-- ============================================================================

/-- Compact-interval 1D Brascamp–Lieb inequality for `g(u) = u` under log-concave weight `p`:
    `∫_a^b (u - μ)^2 p(u) du ≤ (1 / c) * ∫_a^b p(u) du` whenever `ψ'' ≥ c > 0` on `[a, b]`. -/
theorem compact_interval_brascampLieb_id
    {p p' ψ' ψ'' : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (hp_pos : ∀ u ∈ Set.Icc a b, 0 < p u)
    (hp_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt p (p' u) u)
    (hp'_eq : ∀ u ∈ Set.Icc a b, p' u = -ψ' u * p u)
    (hψ'_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' u) u)
    (hψ''_ge : ∀ u ∈ Set.Icc a b, c ≤ ψ'' u)
    (hψ''_cont : ContinuousOn ψ'' (Set.Icc a b)) :
    let Z := ∫ u in a..b, p u
    let μ := (∫ u in a..b, u * p u) / Z
    (∫ u in a..b, (u - μ) ^ 2 * p u) ≤ (1 / c) * Z := by
  dsimp only
  let Z := ∫ u in a..b, p u
  have hp_cont : ContinuousOn p (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt fun u hu => (hp_deriv u hu).continuousAt
  have hψ'_cont : ContinuousOn ψ' (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt fun u hu => (hψ'_deriv u hu).continuousAt
  have hψ''_pos : ∀ u ∈ Set.Icc a b, 0 < ψ'' u := fun u hu => lt_of_lt_of_le hc (hψ''_ge u hu)
  have hZ_pos : 0 < Z := intervalIntegral.integral_pos hab hp_cont (fun u hu => (hp_pos u ⟨hu.1.le, hu.2⟩).le)
    ⟨a, Set.left_mem_Icc.mpr hab.le, hp_pos a (Set.left_mem_Icc.mpr hab.le)⟩
  let μ := (∫ u in a..b, u * p u) / Z
  let H : ℝ → ℝ := fun u => ∫ t in a..u, (t - μ) * p t
  let h : ℝ → ℝ := fun u => H u / p u
  have hH_a : H a = 0 := by dsimp only [H]; simp
  have hH_b : H b = 0 := by
    dsimp only [H]
    have h1 : IntervalIntegrable (fun t : ℝ => t * p t) volume a b :=
      (continuous_id.continuousOn.mul hp_cont).intervalIntegrable_of_Icc hab.le
    have h2 : IntervalIntegrable (fun t : ℝ => μ * p t) volume a b :=
      (continuousOn_const.mul hp_cont).intervalIntegrable_of_Icc hab.le
    have hcongr : (∫ t in a..b, (t - μ) * p t) = ∫ t in a..b, (t * p t - μ * p t) :=
      intervalIntegral.integral_congr fun t _ => by ring
    rw [hcongr, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    change (∫ t in a..b, t * p t) - ((∫ u in a..b, u * p u) / Z) * Z = 0
    rw [div_mul_cancel₀ _ hZ_pos.ne', sub_self]
  have hcont_f : ContinuousOn (fun t : ℝ => (t - μ) * p t) (Set.Icc a b) :=
    (continuous_id.sub continuous_const).continuousOn.mul hp_cont
  have hint_f : IntervalIntegrable (fun t : ℝ => (t - μ) * p t) volume a b :=
    hcont_f.intervalIntegrable_of_Icc hab.le
  have hH_cont : ContinuousOn H (Set.Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := a) (b₁ := a) (b₂ := b)
      hint_f Set.left_mem_uIcc
    simpa [H, Set.uIcc_of_le hab.le] using h1
  have hH_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt H ((u - μ) * p u) u := fun u hu => by
    have hsub : Set.uIcc a u ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hu.1.le, Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right hu.2.le
    have hca : ContinuousAt (fun t : ℝ => (t - μ) * p t) u :=
      ((continuous_id.sub continuous_const).continuousAt).mul (hp_deriv u (Set.Ioo_subset_Icc_self hu)).continuousAt
    have hsm : StronglyMeasurableAtFilter (fun t : ℝ => (t - μ) * p t) (𝓝 u) volume :=
      (hcont_f.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    exact intervalIntegral.integral_hasDerivAt_right (hint_f.mono_set hsub) hsm hca
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    hH_cont.div hp_cont fun u hu => (hp_pos u hu).ne'
  have hh_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt h ((u - μ) + ψ' u * h u) u := fun u hu => by
    have huIcc := Set.Ioo_subset_Icc_self hu
    have hp0 : p u ≠ 0 := (hp_pos u huIcc).ne'
    refine ((hH_deriv u hu).div (hp_deriv u huIcc) hp0).congr_deriv ?_
    rw [hp'_eq u huIcc]; dsimp only [h]; field_simp [hp0]; ring
  let h' : ℝ → ℝ := fun u => (u - μ) + ψ' u * h u
  have hh'_cont : ContinuousOn h' (Set.Icc a b) :=
    (continuous_id.sub continuous_const).continuousOn.add (hψ'_cont.mul hh_cont)
  have hh'_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt h' (1 + ψ'' u * h u + ψ' u * h' u) u := fun u hu => by
    have huIcc := Set.Ioo_subset_Icc_self hu
    have h1 : HasDerivAt (fun t : ℝ => t - μ) 1 u := by simpa using (hasDerivAt_id u).sub_const μ
    refine (h1.add ((hψ'_deriv u huIcc).mul (hh_deriv u hu))).congr_deriv ?_
    dsimp only [h']; ring
  have hvar_eq : (∫ u in a..b, (u - μ) ^ 2 * p u) = ∫ u in a..b, (-h u) * p u := by
    have hd : ∀ u ∈ Set.Ioo a b,
        HasDerivAt (fun t => (t - μ) * H t) (H u + (u - μ) ^ 2 * p u) u := fun u hu => by
      have h1 : HasDerivAt (fun t : ℝ => t - μ) 1 u := by simpa using (hasDerivAt_id u).sub_const μ
      refine (h1.mul (hH_deriv u hu)).congr_deriv ?_; ring
    have hcont_F : ContinuousOn (fun t => (t - μ) * H t) (Set.Icc a b) :=
      (continuous_id.sub continuous_const).continuousOn.mul hH_cont
    have hcont2 : ContinuousOn (fun t => (t - μ) ^ 2 * p t) (Set.Icc a b) :=
      ((continuous_id.sub continuous_const).pow 2).continuousOn.mul hp_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont_F hd
      ((hH_cont.add hcont2).intervalIntegrable_of_Icc hab.le)
    rw [hH_a, hH_b, mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add (hH_cont.intervalIntegrable_of_Icc hab.le) (hcont2.intervalIntegrable_of_Icc hab.le)] at hftc
    have hneg : (∫ u in a..b, (u - μ) ^ 2 * p u) = ∫ u in a..b, -H u := by
      rw [intervalIntegral.integral_neg]; linarith
    rw [hneg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hab.le] at hu
    dsimp only [h]; field_simp [(hp_pos u hu).ne']
  have hpos_int : (∫ u in a..b, ψ'' u * h u ^ 2 * p u) ≤ ∫ u in a..b, (-h u) * p u := by
    have hd : ∀ u ∈ Set.Ioo a b,
        HasDerivAt (fun t => h' t * h t * p t) ((h u + ψ'' u * h u ^ 2 + h' u ^ 2) * p u) u := fun u hu => by
      have huIcc := Set.Ioo_subset_Icc_self hu
      refine (((hh'_deriv u hu).mul (hh_deriv u hu)).mul (hp_deriv u huIcc)).congr_deriv ?_
      simp only [Pi.mul_apply]; rw [hp'_eq u huIcc]; ring
    have hcont_F : ContinuousOn (fun t => h' t * h t * p t) (Set.Icc a b) :=
      (hh'_cont.mul hh_cont).mul hp_cont
    have hc1 : ContinuousOn (fun u => h u * p u) (Set.Icc a b) := hh_cont.mul hp_cont
    have hc2 : ContinuousOn (fun u => ψ'' u * h u ^ 2 * p u) (Set.Icc a b) :=
      (hψ''_cont.mul (hh_cont.pow 2)).mul hp_cont
    have hc3 : ContinuousOn (fun u => h' u ^ 2 * p u) (Set.Icc a b) := (hh'_cont.pow 2).mul hp_cont
    have hc12 : ContinuousOn (fun u => h u * p u + ψ'' u * h u ^ 2 * p u) (Set.Icc a b) := hc1.add hc2
    have hc_tot : ContinuousOn (fun u => (h u + ψ'' u * h u ^ 2 + h' u ^ 2) * p u) (Set.Icc a b) :=
      (hc12.add hc3).congr fun u _ => by simp only [Pi.add_apply]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont_F hd
      (hc_tot.intervalIntegrable_of_Icc hab.le)
    have hha : h a = 0 := by dsimp only [h]; rw [hH_a, zero_div]
    have hhb : h b = 0 := by dsimp only [h]; rw [hH_b, zero_div]
    rw [hha, hhb, mul_zero, zero_mul, mul_zero, zero_mul, sub_self] at hftc
    have hsplit : (∫ u in a..b, (h u + ψ'' u * h u ^ 2 + h' u ^ 2) * p u) =
        (∫ u in a..b, h u * p u) + (∫ u in a..b, ψ'' u * h u ^ 2 * p u) +
        (∫ u in a..b, h' u ^ 2 * p u) := by
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hab.le) (hc2.intervalIntegrable_of_Icc hab.le),
        ← intervalIntegral.integral_add (hc12.intervalIntegrable_of_Icc hab.le) (hc3.intervalIntegrable_of_Icc hab.le)]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [hsplit] at hftc
    have h3_nn : 0 ≤ ∫ u in a..b, h' u ^ 2 * p u :=
      intervalIntegral.integral_nonneg hab.le fun u hu => mul_nonneg (sq_nonneg _) (hp_pos u hu).le
    have hneg_eq : (∫ u in a..b, (-h u) * p u) = -(∫ u in a..b, h u * p u) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ => by ring
    linarith
  have hamgm : (∫ u in a..b, (-h u) * p u) ≤
      (1 / 2 : ℝ) * (∫ u in a..b, (1 / ψ'' u) * p u) + (1 / 2 : ℝ) * (∫ u in a..b, ψ'' u * h u ^ 2 * p u) := by
    have hcL : ContinuousOn (fun u => (-h u) * p u) (Set.Icc a b) := hh_cont.neg.mul hp_cont
    have hcA : ContinuousOn (fun u => (1 / ψ'' u) * p u) (Set.Icc a b) :=
      (continuousOn_const.div hψ''_cont fun u hu => (hψ''_pos u hu).ne').mul hp_cont
    have hcB : ContinuousOn (fun u => ψ'' u * h u ^ 2 * p u) (Set.Icc a b) :=
      (hψ''_cont.mul (hh_cont.pow 2)).mul hp_cont
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hcA.intervalIntegrable_of_Icc hab.le).const_mul _)
        ((hcB.intervalIntegrable_of_Icc hab.le).const_mul _)]
    refine intervalIntegral.integral_mono_on hab.le (hcL.intervalIntegrable_of_Icc hab.le)
      (((hcA.intervalIntegrable_of_Icc hab.le).const_mul _).add ((hcB.intervalIntegrable_of_Icc hab.le).const_mul _))
      fun u hu => ?_
    have hψp := hψ''_pos u hu
    have hsq : 0 ≤ (1 / Real.sqrt (ψ'' u) + Real.sqrt (ψ'' u) * h u) ^ 2 / 2 * p u :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hp_pos u hu).le
    have hexp : (1 / Real.sqrt (ψ'' u) + Real.sqrt (ψ'' u) * h u) ^ 2 / 2 * p u =
        (1 / 2 : ℝ) * ((1 / ψ'' u) * p u) + (1 / 2 : ℝ) * (ψ'' u * h u ^ 2 * p u) - (-h u) * p u := by
      have hsr : Real.sqrt (ψ'' u) ^ 2 = ψ'' u := Real.sq_sqrt hψp.le
      have hsr_ne : Real.sqrt (ψ'' u) ≠ 0 := (Real.sqrt_pos.mpr hψp).ne'
      field_simp [hψp.ne', hsr_ne]
      rw [show Real.sqrt (ψ'' u) ^ 2 = ψ'' u from hsr]; ring
    linarith
  have hinv_le : (∫ u in a..b, (1 / ψ'' u) * p u) ≤ (1 / c) * Z := by
    have hcA : ContinuousOn (fun u => (1 / ψ'' u) * p u) (Set.Icc a b) :=
      (continuousOn_const.div hψ''_cont fun u hu => (hψ''_pos u hu).ne').mul hp_cont
    rw [show (1 / c) * Z = ∫ u in a..b, (1 / c) * p u from (intervalIntegral.integral_const_mul _ _).symm]
    exact intervalIntegral.integral_mono_on hab.le (hcA.intervalIntegrable_of_Icc hab.le)
      ((hp_cont.intervalIntegrable_of_Icc hab.le).const_mul _) fun u hu =>
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hc (hψ''_ge u hu)) (hp_pos u hu).le
  rw [hvar_eq]; linarith

private theorem tendsto_intervalIntegral_Ioi_local {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun k : ℕ => ∫ u in (1 / ((k + 2 : ℕ) : ℝ))..((k + 2 : ℕ) : ℝ), f u)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), f u)) := by
  have hrew : ∀ k : ℕ, (∫ u in (1 / ((k + 2 : ℕ) : ℝ))..((k + 2 : ℕ) : ℝ), f u) =
      ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ)).indicator f u := fun k => by
    have hk_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hle : 1 / ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hk_pos]; nlinarith [show (2 : ℝ) ≤ (k + 2 : ℕ) by exact_mod_cast Nat.le_add_left 2 k]
    have hsub : Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun x hx =>
      lt_trans (by positivity) hx.1
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi, Set.indicator_indicator,
      Set.inter_eq_right.mpr hsub]
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun u => ‖f u‖)
    (fun k => hf.aestronglyMeasurable.indicator measurableSet_Ioc) hf.norm
    (fun k => ae_of_all _ fun u => ?_) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
  · by_cases h : u ∈ Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _
  · have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / u)
    obtain ⟨N2, hN2⟩ := exists_nat_gt u
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (max N1 N2)).mono fun k hk => ?_)
    have hk1 : (N1 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (le_max_left N1 N2).trans (hk.trans (Nat.le_add_right k 2))
    have hk2 : (N2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (le_max_right N1 N2).trans (hk.trans (Nat.le_add_right k 2))
    have hmem : u ∈ Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) := by
      refine ⟨?_, by linarith⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1u : 1 / u < ((k + 2 : ℕ) : ℝ) := lt_of_lt_of_le hN1 hk1
      rw [div_lt_iff₀ hu_pos] at h1u; linarith
    exact (Set.indicator_of_mem hmem f).symm

/-- Unconditional 1D Brascamp–Lieb variance bound on `(0, ∞)` for `g(u) = u` when `ψ'' ≥ c > 0`:
    `M_2 - M_1^2 / Z ≤ (1 / c) * Z`. -/
theorem Ioi_brascampLieb_id_const
    {p p' ψ' ψ'' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u)
    (hp_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt p (p' u) u)
    (hp'_eq : ∀ u ∈ Set.Ioi (0 : ℝ), p' u = -ψ' u * p u)
    (hψ'_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ' (ψ'' u) u)
    (hψ''_ge : ∀ u ∈ Set.Ioi (0 : ℝ), c ≤ ψ'' u)
    (hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0))
    (hp_int : IntegrableOn p (Set.Ioi 0))
    (hu_int : IntegrableOn (fun u => u * p u) (Set.Ioi 0))
    (hu2_int : IntegrableOn (fun u => u ^ 2 * p u) (Set.Ioi 0))
    (hZ_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), p u) :
    let Z := ∫ u in Set.Ioi (0 : ℝ), p u
    let M1 := ∫ u in Set.Ioi (0 : ℝ), u * p u
    let M2 := ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u
    M2 - M1 ^ 2 / Z ≤ (1 / c) * Z := by
  dsimp only
  set Z := ∫ u in Set.Ioi (0 : ℝ), p u
  set M1 := ∫ u in Set.Ioi (0 : ℝ), u * p u
  set M2 := ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u
  let a : ℕ → ℝ := fun k => 1 / ((k + 2 : ℕ) : ℝ)
  let b : ℕ → ℝ := fun k => ((k + 2 : ℕ) : ℝ)
  let Zk : ℕ → ℝ := fun k => ∫ u in a k..b k, p u
  let M1k : ℕ → ℝ := fun k => ∫ u in a k..b k, u * p u
  let M2k : ℕ → ℝ := fun k => ∫ u in a k..b k, u ^ 2 * p u
  have hZk_lim : Tendsto Zk atTop (𝓝 Z) := tendsto_intervalIntegral_Ioi_local hp_int
  have hM1k_lim : Tendsto M1k atTop (𝓝 M1) := tendsto_intervalIntegral_Ioi_local hu_int
  have hM2k_lim : Tendsto M2k atTop (𝓝 M2) := tendsto_intervalIntegral_Ioi_local hu2_int
  have hLHS_lim : Tendsto (fun k => M2k k - M1k k ^ 2 / Zk k) atTop (𝓝 (M2 - M1 ^ 2 / Z)) :=
    hM2k_lim.sub ((hM1k_lim.pow 2).div hZk_lim hZ_pos.ne')
  have hRHS_lim : Tendsto (fun k => (1 / c) * Zk k) atTop (𝓝 ((1 / c) * Z)) :=
    hZk_lim.const_mul (1 / c)
  refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall fun k => ?_)
  have hk_ge2 : (2 : ℝ) ≤ b k := by dsimp only [b]; exact_mod_cast Nat.le_add_left 2 k
  have hab : a k < b k := by dsimp only [a, b]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hsub : Set.Icc (a k) (b k) ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le (by dsimp only [a]; positivity) hu.1
  have hbl_k := compact_interval_brascampLieb_id hab hc
    (fun u hu => hp_pos u (hsub hu)) (fun u hu => hp_deriv u (hsub hu))
    (fun u hu => hp'_eq u (hsub hu)) (fun u hu => hψ'_deriv u (hsub hu))
    (fun u hu => hψ''_ge u (hsub hu)) (hψ''_cont.mono hsub)
  dsimp only at hbl_k
  have hp_cont_k : ContinuousOn p (Set.Icc (a k) (b k)) :=
    continuousOn_of_forall_continuousAt fun u hu => (hp_deriv u (hsub hu)).continuousAt
  have hZk_pos : 0 < Zk k := intervalIntegral.integral_pos hab hp_cont_k
    (fun u hu => (hp_pos u (hsub ⟨hu.1.le, hu.2⟩)).le)
    ⟨a k, Set.left_mem_Icc.mpr hab.le, hp_pos (a k) (hsub (Set.left_mem_Icc.mpr hab.le))⟩
  have hvar_k : (∫ u in a k..b k, (u - M1k k / Zk k) ^ 2 * p u) = M2k k - M1k k ^ 2 / Zk k := by
    have h2 : IntervalIntegrable (fun u => u ^ 2 * p u) volume (a k) (b k) :=
      ((continuous_pow 2).continuousOn.mul hp_cont_k).intervalIntegrable_of_Icc hab.le
    have h1 : IntervalIntegrable (fun u => u * p u) volume (a k) (b k) :=
      (continuous_id.continuousOn.mul hp_cont_k).intervalIntegrable_of_Icc hab.le
    have h0 : IntervalIntegrable p volume (a k) (b k) := hp_cont_k.intervalIntegrable_of_Icc hab.le
    set μk := M1k k / Zk k
    have hcongr : ∀ u : ℝ, (u - μk) ^ 2 * p u = (u ^ 2 * p u - (2 * μk) * (u * p u)) + μk ^ 2 * p u := fun u => by ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add (h2.sub (h1.const_mul (2 * μk))) (h0.const_mul (μk ^ 2)),
      intervalIntegral.integral_sub h2 (h1.const_mul (2 * μk)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change M2k k - 2 * μk * M1k k + μk ^ 2 * Zk k = M2k k - M1k k ^ 2 / Zk k
    dsimp only [μk]; field_simp [hZk_pos.ne']; ring
  linarith [hbl_k, hvar_k]

/-- **Sub-Gaussian MGF Concentration via 1D Brascamp–Lieb (`φ''(t) = Var_{p_t}(u) ≤ 1/c`):**
    If `p(u) > 0` on `(0, ∞)` has `p' = -ψ' p` with uniform log-concavity `ψ'' ≥ c > 0`,
    and `(1 + u + u^2) e^{(T+1) u} p(u)` is dominated by an integrable function on `(0, ∞)`,
    then `∫_0^∞ e^{Tu} p(u) du ≤ (∫_0^∞ p(u) du) * exp(T * μ + T^2 / (2 c))`! -/
theorem Ioi_brascampLieb_mgf_bound
    {p p' ψ' ψ'' D : ℝ → ℝ} {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    (hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u)
    (hp_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt p (p' u) u)
    (hp'_eq : ∀ u ∈ Set.Ioi (0 : ℝ), p' u = -ψ' u * p u)
    (hψ'_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ' (ψ'' u) u)
    (hψ''_ge : ∀ u ∈ Set.Ioi (0 : ℝ), c ≤ ψ'' u)
    (hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0))
    (hD_int : IntegrableOn D (Set.Ioi 0))
    (hD_dom : ∀ u ∈ Set.Ioi (0 : ℝ), (1 + u + u ^ 2) * Real.exp ((T + 1) * u) * p u ≤ D u)
    (hZ0_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), p u) :
    let Z0 := ∫ u in Set.Ioi (0 : ℝ), p u
    let μ := (∫ u in Set.Ioi (0 : ℝ), u * p u) / Z0
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (T * u) * p u) ≤ Z0 * Real.exp (T * μ + T ^ 2 / (2 * c)) := by
  dsimp only
  let Z : ℝ → ℝ := fun t => ∫ u in Set.Ioi (0 : ℝ), Real.exp (t * u) * p u
  let Z1 : ℝ → ℝ := fun t => ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (t * u) * p u
  let Z2 : ℝ → ℝ := fun t => ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (t * u) * p u
  have hp_cont : ContinuousOn p (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hp_deriv u hu).continuousAt
  have hmeas_m : ∀ (m : ℕ) (t : ℝ),
      AEStronglyMeasurable (fun u : ℝ => u ^ m * Real.exp (t * u) * p u) (volume.restrict (Set.Ioi 0)) := fun m t =>
    ((((continuous_pow m).continuousOn.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hp_cont).aestronglyMeasurable
      measurableSet_Ioi)
  have hint_m : ∀ (m : ℕ), m ≤ 2 → ∀ t : ℝ, t ≤ T + 1 →
      IntegrableOn (fun u : ℝ => u ^ m * Real.exp (t * u) * p u) (Set.Ioi 0) := fun m hm t ht => by
    refine hD_int.mono' (hmeas_m m t) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    have hnn : 0 ≤ u ^ m * Real.exp (t * u) * p u := mul_nonneg (mul_nonneg (pow_nonneg hu0.le m) (Real.exp_pos _).le) (hp_pos u hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hum : u ^ m ≤ 1 + u + u ^ 2 := by
      rcases m with _ | _ | _ | m'
      · simp; nlinarith
      · simp; nlinarith [sq_nonneg u]
      · simp only [Nat.reduceAdd]; nlinarith
      · exfalso; linarith
    have he : Real.exp (t * u) ≤ Real.exp ((T + 1) * u) := Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hum he (Real.exp_pos _).le (by positivity)) (hp_pos u hu).le).trans (hD_dom u hu)
  have hZ_int : ∀ t : ℝ, t ≤ T + 1 → IntegrableOn (fun u : ℝ => Real.exp (t * u) * p u) (Set.Ioi 0) := fun t ht => by
    simpa using hint_m 0 (by norm_num) t ht
  have hZ1_int : ∀ t : ℝ, t ≤ T + 1 → IntegrableOn (fun u : ℝ => u * Real.exp (t * u) * p u) (Set.Ioi 0) := fun t ht => by
    simpa using hint_m 1 (by norm_num) t ht
  have hZ2_int : ∀ t : ℝ, t ≤ T + 1 → IntegrableOn (fun u : ℝ => u ^ 2 * Real.exp (t * u) * p u) (Set.Ioi 0) := fun t ht =>
    hint_m 2 le_rfl t ht
  have hZ_pos : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < Z t := fun t ht => by
    have hle : (∫ u in Set.Ioi (0 : ℝ), p u) ≤ Z t :=
      setIntegral_mono_on (by simpa using hZ_int 0 (by linarith)) (hZ_int t (by linarith [ht.2]))
        measurableSet_Ioi fun u hu => by
          have he1 : 1 ≤ Real.exp (t * u) := Real.one_le_exp (mul_nonneg ht.1 (Set.mem_Ioi.mp hu).le)
          nlinarith [hp_pos u hu]
    linarith
  have hZ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Z (Z1 t) t := fun t ht => by
    have hball : Metric.ball t 1 ∈ 𝓝 t := Metric.ball_mem_nhds t zero_lt_one
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun s u => Real.exp (s * u) * p u) (F' := fun s u => u * Real.exp (s * u) * p u)
      (bound := D) hball ?_ (hZ_int t (by linarith [ht.2])) (by simpa using hmeas_m 1 t) ?_ hD_int ?_).2
    · exact Eventually.of_forall fun s => by simpa using hmeas_m 0 s
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu s hs => ?_
      have hu0 : 0 < u := Set.mem_Ioi.mp hu
      have hs_le : s ≤ T + 1 := by have := (abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).2; linarith [ht.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hu0.le (Real.exp_pos _).le) (hp_pos u hu).le)]
      have he : Real.exp (s * u) ≤ Real.exp ((T + 1) * u) := Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith [sq_nonneg u]) he (Real.exp_pos _).le (by positivity))
        (hp_pos u hu).le).trans (hD_dom u hu)
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u _ s _ => ?_
      refine ((((hasDerivAt_id s).mul_const u).exp).mul_const (p u)).congr_deriv ?_
      simp only [id_eq]; ring
  have hZ1_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Z1 (Z2 t) t := fun t ht => by
    have hball : Metric.ball t 1 ∈ 𝓝 t := Metric.ball_mem_nhds t zero_lt_one
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun s u => u * Real.exp (s * u) * p u) (F' := fun s u => u ^ 2 * Real.exp (s * u) * p u)
      (bound := D) hball ?_ (hZ1_int t (by linarith [ht.2])) (hmeas_m 2 t) ?_ hD_int ?_).2
    · exact Eventually.of_forall fun s => by simpa using hmeas_m 1 s
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu s hs => ?_
      have hu0 : 0 < u := Set.mem_Ioi.mp hu
      have hs_le : s ≤ T + 1 := by have := (abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).2; linarith [ht.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le) (hp_pos u hu).le)]
      have he : Real.exp (s * u) ≤ Real.exp ((T + 1) * u) := Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith) he (Real.exp_pos _).le (by positivity))
        (hp_pos u hu).le).trans (hD_dom u hu)
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u _ s _ => ?_
      refine (((((hasDerivAt_id s).mul_const u).exp).const_mul u).mul_const (p u)).congr_deriv ?_
      simp only [id_eq]; ring
  let φ : ℝ → ℝ := fun t => Real.log (Z t)
  let φ' : ℝ → ℝ := fun t => Z1 t / Z t
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt φ (φ' t) t := fun t ht =>
    (hZ_deriv t ht).log (hZ_pos t ht).ne'
  have hφ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt φ' ((Z2 t * Z t - Z1 t ^ 2) / Z t ^ 2) t := fun t ht => by
    refine ((hZ1_deriv t ht).div (hZ_deriv t ht) (hZ_pos t ht).ne').congr_deriv ?_; ring
  have hφ''_le : ∀ t ∈ Set.Icc (0 : ℝ) T, (Z2 t * Z t - Z1 t ^ 2) / Z t ^ 2 ≤ 1 / c := fun t ht => by
    let pt : ℝ → ℝ := fun u => Real.exp (t * u) * p u
    let ψt' : ℝ → ℝ := fun u => ψ' u - t
    have hpt_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < pt u := fun u hu => mul_pos (Real.exp_pos _) (hp_pos u hu)
    have hpt_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt pt (-ψt' u * pt u) u := fun u hu => by
      have he : HasDerivAt (fun s => Real.exp (t * s)) (t * Real.exp (t * u)) u :=
        (((hasDerivAt_id u).const_mul t).exp).congr_deriv (by simp only [id_eq]; ring)
      refine (he.mul (hp_deriv u hu)).congr_deriv ?_
      rw [hp'_eq u hu]; dsimp only [pt, ψt']; ring
    have hψt'_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt ψt' (ψ'' u) u := fun u hu =>
      (hψ'_deriv u hu).sub_const t
    have hbl := Ioi_brascampLieb_id_const hc hpt_pos hpt_d (fun _ _ => rfl) hψt'_d hψ''_ge hψ''_cont
      (hZ_int t (by linarith [ht.2]))
      (IntegrableOn.congr_fun (hZ1_int t (by linarith [ht.2])) (fun u _ => by dsimp only [pt]; ring) measurableSet_Ioi)
      (IntegrableOn.congr_fun (hZ2_int t (by linarith [ht.2])) (fun u _ => by dsimp only [pt]; ring) measurableSet_Ioi)
      (hZ_pos t ht)
    dsimp only at hbl
    have hM1_eq : (∫ u in Set.Ioi (0 : ℝ), u * pt u) = Z1 t :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by dsimp only [pt]; ring
    have hM2_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * pt u) = Z2 t :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by dsimp only [pt]; ring
    rw [hM1_eq, hM2_eq] at hbl
    have hZt_pos : 0 < Z t := hZ_pos t ht
    change Z2 t - Z1 t ^ 2 / Z t ≤ (1 / c) * Z t at hbl
    rw [div_le_iff₀ (sq_pos_of_pos hZt_pos)]
    have hmul := mul_le_mul_of_nonneg_right hbl hZt_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hZt_pos.ne'] at hmul
    linarith
  have hφ'_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, φ' t ≤ φ' 0 + t / c := by
    have hanti : AntitoneOn (fun t : ℝ => φ' t - t / c) (Set.Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (continuousOn_of_forall_continuousAt fun t ht => ((hφ'_deriv t ht).sub ((hasDerivAt_id t).div_const c)).continuousAt)
        (fun t ht => ((hφ'_deriv t (interior_subset ht)).sub ((hasDerivAt_id t).div_const c)).differentiableAt.differentiableWithinAt)
        fun t ht => by
          have htI : t ∈ Set.Icc (0 : ℝ) T := interior_subset ht
          have hd : HasDerivAt (fun s => φ' s - s / c) ((Z2 t * Z t - Z1 t ^ 2) / Z t ^ 2 - 1 / c) t :=
            (hφ'_deriv t htI).sub (by simpa using (hasDerivAt_id t).div_const c)
          rw [hd.deriv]; linarith [hφ''_le t htI]
    intro t ht
    have h := hanti ⟨le_rfl, hT⟩ ht ht.1
    simp only [zero_div, sub_zero] at h; linarith
  have hφ_bound : φ T ≤ φ 0 + φ' 0 * T + T ^ 2 / (2 * c) := by
    have hanti : AntitoneOn (fun t : ℝ => φ t - φ' 0 * t - t ^ 2 / (2 * c)) (Set.Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (continuousOn_of_forall_continuousAt fun t ht =>
          (((hφ_deriv t ht).sub ((hasDerivAt_id t).const_mul (φ' 0))).sub ((hasDerivAt_pow 2 t).div_const (2 * c))).continuousAt)
        (fun t ht =>
          (((hφ_deriv t (interior_subset ht)).sub ((hasDerivAt_id t).const_mul (φ' 0))).sub
            ((hasDerivAt_pow 2 t).div_const (2 * c))).differentiableAt.differentiableWithinAt)
        fun t ht => by
          have htI : t ∈ Set.Icc (0 : ℝ) T := interior_subset ht
          have hd : HasDerivAt (fun s => φ s - φ' 0 * s - s ^ 2 / (2 * c)) (φ' t - φ' 0 - t / c) t := by
            refine (((hφ_deriv t htI).sub (by simpa using (hasDerivAt_id t).const_mul (φ' 0))).sub
              ((hasDerivAt_pow 2 t).div_const (2 * c))).congr_deriv ?_
            field_simp [hc.ne']; ring
          rw [hd.deriv]; linarith [hφ'_bound t htI]
    have h := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    simp only [mul_zero, zero_pow two_ne_zero, zero_div, sub_zero] at h; linarith
  have hZ0_eq : Z 0 = ∫ u in Set.Ioi (0 : ℝ), p u := by dsimp only [Z]; simp
  have hZ10_eq : Z1 0 = ∫ u in Set.Ioi (0 : ℝ), u * p u := by dsimp only [Z1]; simp
  have hexp := Real.exp_le_exp.mpr hφ_bound
  dsimp only [φ, φ'] at hexp
  rw [Real.exp_log (hZ_pos T ⟨hT, le_rfl⟩), Real.exp_add, Real.exp_add,
    Real.exp_log (hZ_pos 0 ⟨le_rfl, hT⟩), mul_assoc, ← Real.exp_add, hZ0_eq, hZ10_eq] at hexp
  convert hexp using 2; ring

end

#print axioms compact_interval_brascampLieb_id
#print axioms Ioi_brascampLieb_id_const
#print axioms Ioi_brascampLieb_mgf_bound

end ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebMGFEngine
