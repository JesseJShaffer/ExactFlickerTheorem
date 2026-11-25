module

public import RiemannHypothesis.Research.CubicTuranBrascampLiebEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebFourthMomentEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: 1D BRASCAMP–LIEB INEQUALITY FOR `g(u) = (u^2 - y)^2`
-- ============================================================================

/-- **1D Compact-Interval Brascamp–Lieb Inequality for `(u^2 - y)^2`:**
    For any strictly positive `C²` log-concave weight `p` on `[a, b]` with `p' = -ψ' p`, `ψ'' > 0`,
    `Var_p((u^2 - y)^2) ≤ ∫_a^b (16 u^2 (u^2 - y)^2 / ψ''(u)) p(u) du` with zero boundary terms. -/
theorem compact_interval_brascampLieb_sq_sub
    {p p' ψ' ψ'' : ℝ → ℝ} {a b y : ℝ} (hab : a < b)
    (hp_pos : ∀ u ∈ Set.Icc a b, 0 < p u)
    (hp_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt p (p' u) u)
    (hp'_eq : ∀ u ∈ Set.Icc a b, p' u = -ψ' u * p u)
    (hψ'_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' u) u)
    (hψ''_pos : ∀ u ∈ Set.Icc a b, 0 < ψ'' u)
    (hψ''_cont : ContinuousOn ψ'' (Set.Icc a b)) :
    let Z := ∫ u in a..b, p u
    let m0 := (∫ u in a..b, (u ^ 2 - y) ^ 2 * p u) / Z
    (∫ u in a..b, ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u) ≤
      ∫ u in a..b, (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u := by
  dsimp only
  let Z := ∫ u in a..b, p u
  have hp_cont : ContinuousOn p (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt fun u hu => (hp_deriv u hu).continuousAt
  have hψ'_cont : ContinuousOn ψ' (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt fun u hu => (hψ'_deriv u hu).continuousAt
  have hZ_pos : 0 < Z := intervalIntegral.integral_pos hab hp_cont (fun u hu => (hp_pos u ⟨hu.1.le, hu.2⟩).le)
    ⟨a, Set.left_mem_Icc.mpr hab.le, hp_pos a (Set.left_mem_Icc.mpr hab.le)⟩
  let m0 := (∫ u in a..b, (u ^ 2 - y) ^ 2 * p u) / Z
  let g : ℝ → ℝ := fun u => (u ^ 2 - y) ^ 2 - m0
  let g' : ℝ → ℝ := fun u => 4 * u * (u ^ 2 - y)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (((continuous_pow 2).sub continuous_const).pow 2).sub continuous_const |>.continuousOn
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u => by
    refine ((((hasDerivAt_pow 2 u).sub_const y).pow 2).sub_const m0).congr_deriv ?_
    dsimp only [g']; ring
  let H : ℝ → ℝ := fun u => ∫ t in a..u, g t * p t
  let h : ℝ → ℝ := fun u => H u / p u
  have hH_a : H a = 0 := by dsimp only [H]; simp
  have hH_b : H b = 0 := by
    dsimp only [H, g]
    have h1 : IntervalIntegrable (fun t : ℝ => (t ^ 2 - y) ^ 2 * p t) volume a b :=
      ((((continuous_pow 2).sub continuous_const).pow 2).continuousOn.mul hp_cont).intervalIntegrable_of_Icc hab.le
    have h2 : IntervalIntegrable (fun t : ℝ => m0 * p t) volume a b :=
      (continuousOn_const.mul hp_cont).intervalIntegrable_of_Icc hab.le
    have hcongr : (∫ t in a..b, ((t ^ 2 - y) ^ 2 - m0) * p t) = ∫ t in a..b, ((t ^ 2 - y) ^ 2 * p t - m0 * p t) :=
      intervalIntegral.integral_congr fun t _ => by ring
    rw [hcongr, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    change (∫ t in a..b, (t ^ 2 - y) ^ 2 * p t) - ((∫ u in a..b, (u ^ 2 - y) ^ 2 * p u) / Z) * Z = 0
    rw [div_mul_cancel₀ _ hZ_pos.ne', sub_self]
  have hcont_f : ContinuousOn (fun t : ℝ => g t * p t) (Set.Icc a b) := hg_cont.mul hp_cont
  have hint_f : IntervalIntegrable (fun t : ℝ => g t * p t) volume a b := hcont_f.intervalIntegrable_of_Icc hab.le
  have hH_cont : ContinuousOn H (Set.Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := a) (b₁ := a) (b₂ := b)
      hint_f Set.left_mem_uIcc
    simpa [H, Set.uIcc_of_le hab.le] using h1
  have hH_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt H (g u * p u) u := fun u hu => by
    have hsub : Set.uIcc a u ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hu.1.le, Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right hu.2.le
    have hca : ContinuousAt (fun t : ℝ => g t * p t) u :=
      (hg_deriv u).continuousAt.mul (hp_deriv u (Set.Ioo_subset_Icc_self hu)).continuousAt
    have hsm : StronglyMeasurableAtFilter (fun t : ℝ => g t * p t) (𝓝 u) volume :=
      (hcont_f.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    exact intervalIntegral.integral_hasDerivAt_right (hint_f.mono_set hsub) hsm hca
  have hh_cont : ContinuousOn h (Set.Icc a b) := hH_cont.div hp_cont fun u hu => (hp_pos u hu).ne'
  have hh_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt h (g u + ψ' u * h u) u := fun u hu => by
    have huIcc := Set.Ioo_subset_Icc_self hu
    have hp0 : p u ≠ 0 := (hp_pos u huIcc).ne'
    refine ((hH_deriv u hu).div (hp_deriv u huIcc) hp0).congr_deriv ?_
    rw [hp'_eq u huIcc]; dsimp only [h]; field_simp [hp0]; ring
  let h' : ℝ → ℝ := fun u => g u + ψ' u * h u
  have hh'_cont : ContinuousOn h' (Set.Icc a b) := hg_cont.add (hψ'_cont.mul hh_cont)
  have hh'_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt h' (g' u + ψ'' u * h u + ψ' u * h' u) u := fun u hu => by
    have huIcc := Set.Ioo_subset_Icc_self hu
    refine ((hg_deriv u).add ((hψ'_deriv u huIcc).mul (hh_deriv u hu))).congr_deriv ?_
    dsimp only [h']; ring
  have hg'_cont : ContinuousOn g' (Set.Icc a b) :=
    ((continuous_const.mul continuous_id).mul ((continuous_pow 2).sub continuous_const)).continuousOn
  have hvar_eq : (∫ u in a..b, g u ^ 2 * p u) = ∫ u in a..b, (-g' u * h u) * p u := by
    have hd : ∀ u ∈ Set.Ioo a b, HasDerivAt (fun t => g t * H t) (g' u * H u + g u ^ 2 * p u) u := fun u hu => by
      refine ((hg_deriv u).mul (hH_deriv u hu)).congr_deriv ?_; ring
    have hcont_F : ContinuousOn (fun t => g t * H t) (Set.Icc a b) := hg_cont.mul hH_cont
    have hcont1 : ContinuousOn (fun t => g' t * H t) (Set.Icc a b) := hg'_cont.mul hH_cont
    have hcont2 : ContinuousOn (fun t => g t ^ 2 * p t) (Set.Icc a b) := (hg_cont.pow 2).mul hp_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont_F hd
      ((hcont1.add hcont2).intervalIntegrable_of_Icc hab.le)
    rw [hH_a, hH_b, mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc hab.le) (hcont2.intervalIntegrable_of_Icc hab.le)] at hftc
    have hneg : (∫ u in a..b, g u ^ 2 * p u) = ∫ u in a..b, -(g' u * H u) := by
      rw [intervalIntegral.integral_neg]; linarith
    rw [hneg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hab.le] at hu
    dsimp only [h]; field_simp [(hp_pos u hu).ne']
  have hpos_int : (∫ u in a..b, ψ'' u * h u ^ 2 * p u) ≤ ∫ u in a..b, (-g' u * h u) * p u := by
    have hd : ∀ u ∈ Set.Ioo a b,
        HasDerivAt (fun t => h' t * h t * p t) ((g' u * h u + ψ'' u * h u ^ 2 + h' u ^ 2) * p u) u := fun u hu => by
      have huIcc := Set.Ioo_subset_Icc_self hu
      refine (((hh'_deriv u hu).mul (hh_deriv u hu)).mul (hp_deriv u huIcc)).congr_deriv ?_
      simp only [Pi.mul_apply]; rw [hp'_eq u huIcc]; ring
    have hcont_F : ContinuousOn (fun t => h' t * h t * p t) (Set.Icc a b) := (hh'_cont.mul hh_cont).mul hp_cont
    have hc1 : ContinuousOn (fun u => g' u * h u * p u) (Set.Icc a b) := (hg'_cont.mul hh_cont).mul hp_cont
    have hc2 : ContinuousOn (fun u => ψ'' u * h u ^ 2 * p u) (Set.Icc a b) := (hψ''_cont.mul (hh_cont.pow 2)).mul hp_cont
    have hc3 : ContinuousOn (fun u => h' u ^ 2 * p u) (Set.Icc a b) := (hh'_cont.pow 2).mul hp_cont
    have hc12 : ContinuousOn (fun u => g' u * h u * p u + ψ'' u * h u ^ 2 * p u) (Set.Icc a b) := hc1.add hc2
    have hc_tot : ContinuousOn (fun u => (g' u * h u + ψ'' u * h u ^ 2 + h' u ^ 2) * p u) (Set.Icc a b) :=
      (hc12.add hc3).congr fun u _ => by simp only [Pi.add_apply]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont_F hd
      (hc_tot.intervalIntegrable_of_Icc hab.le)
    have hha : h a = 0 := by dsimp only [h]; rw [hH_a, zero_div]
    have hhb : h b = 0 := by dsimp only [h]; rw [hH_b, zero_div]
    rw [hha, hhb, mul_zero, zero_mul, mul_zero, zero_mul, sub_self] at hftc
    have hsplit : (∫ u in a..b, (g' u * h u + ψ'' u * h u ^ 2 + h' u ^ 2) * p u) =
        (∫ u in a..b, g' u * h u * p u) + (∫ u in a..b, ψ'' u * h u ^ 2 * p u) +
        (∫ u in a..b, h' u ^ 2 * p u) := by
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hab.le) (hc2.intervalIntegrable_of_Icc hab.le),
        ← intervalIntegral.integral_add (hc12.intervalIntegrable_of_Icc hab.le) (hc3.intervalIntegrable_of_Icc hab.le)]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [hsplit] at hftc
    have h3_nn : 0 ≤ ∫ u in a..b, h' u ^ 2 * p u :=
      intervalIntegral.integral_nonneg hab.le fun u hu => mul_nonneg (sq_nonneg _) (hp_pos u hu).le
    have hneg_eq : (∫ u in a..b, (-g' u * h u) * p u) = -(∫ u in a..b, g' u * h u * p u) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ => by ring
    linarith
  have hpoint : (∫ u in a..b, (-g' u * h u) * p u) ≤
      (1 / 2 : ℝ) * (∫ u in a..b, (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u) +
      (1 / 2 : ℝ) * (∫ u in a..b, ψ'' u * h u ^ 2 * p u) := by
    have hcL : ContinuousOn (fun u => (-g' u * h u) * p u) (Set.Icc a b) :=
      ((hg'_cont.neg.mul hh_cont).mul hp_cont)
    have hcA : ContinuousOn (fun u => (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u) (Set.Icc a b) :=
      ((((continuous_const.mul (continuous_pow 2)).mul (((continuous_pow 2).sub continuous_const).pow 2)).continuousOn.div
        hψ''_cont (fun u hu => (hψ''_pos u hu).ne')).mul hp_cont)
    have hcB : ContinuousOn (fun u => ψ'' u * h u ^ 2 * p u) (Set.Icc a b) :=
      (hψ''_cont.mul (hh_cont.pow 2)).mul hp_cont
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hcA.intervalIntegrable_of_Icc hab.le).const_mul _)
        ((hcB.intervalIntegrable_of_Icc hab.le).const_mul _)]
    refine intervalIntegral.integral_mono_on hab.le (hcL.intervalIntegrable_of_Icc hab.le)
      (((hcA.intervalIntegrable_of_Icc hab.le).const_mul _).add ((hcB.intervalIntegrable_of_Icc hab.le).const_mul _))
      fun u hu => ?_
    have hψp := hψ''_pos u hu
    have hsq : 0 ≤ (g' u / Real.sqrt (ψ'' u) + Real.sqrt (ψ'' u) * h u) ^ 2 / 2 * p u :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hp_pos u hu).le
    have hexp : (g' u / Real.sqrt (ψ'' u) + Real.sqrt (ψ'' u) * h u) ^ 2 / 2 * p u =
        (1 / 2 : ℝ) * ((16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u) +
        (1 / 2 : ℝ) * (ψ'' u * h u ^ 2 * p u) - (-g' u * h u) * p u := by
      have hsr : Real.sqrt (ψ'' u) ^ 2 = ψ'' u := Real.sq_sqrt hψp.le
      have hsr_ne : Real.sqrt (ψ'' u) ≠ 0 := (Real.sqrt_pos.mpr hψp).ne'
      dsimp only [g']; field_simp [hψp.ne', hsr_ne]
      rw [show Real.sqrt (ψ'' u) ^ 2 = ψ'' u from hsr]; ring
    linarith
  change (∫ u in a..b, g u ^ 2 * p u) ≤ _
  rw [hvar_eq]; linarith

private theorem tendsto_intervalIntegral_Ioi_q {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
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

/-- **Unconditional 1D Brascamp–Lieb Inequality for `(u^2 - y)^2` on `(0, ∞)`** via compact exhaustion. -/
theorem Ioi_brascampLieb_sq_sub
    {p p' ψ' ψ'' : ℝ → ℝ} {y : ℝ}
    (hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u)
    (hp_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt p (p' u) u)
    (hp'_eq : ∀ u ∈ Set.Ioi (0 : ℝ), p' u = -ψ' u * p u)
    (hψ'_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ' (ψ'' u) u)
    (hψ''_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < ψ'' u)
    (hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0))
    (hp_int : IntegrableOn p (Set.Ioi 0))
    (hg_int : IntegrableOn (fun u => (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0))
    (hg2_int : IntegrableOn (fun u => (u ^ 2 - y) ^ 4 * p u) (Set.Ioi 0))
    (hbl_int : IntegrableOn (fun u => (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u) (Set.Ioi 0))
    (hZ_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), p u) :
    let Z := ∫ u in Set.Ioi (0 : ℝ), p u
    let m0 := (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) / Z
    (∫ u in Set.Ioi (0 : ℝ), ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u) ≤
      ∫ u in Set.Ioi (0 : ℝ), (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u := by
  dsimp only
  set Z := ∫ u in Set.Ioi (0 : ℝ), p u
  set G1 := ∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u
  set G2 := ∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 4 * p u
  set m0 := G1 / Z
  have hvar_eq : (∫ u in Set.Ioi (0 : ℝ), ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u) = G2 - G1 ^ 2 / Z := by
    have hsub : IntegrableOn (fun u => (u ^ 2 - y) ^ 4 * p u - (2 * m0) * ((u ^ 2 - y) ^ 2 * p u)) (Set.Ioi 0) :=
      hg2_int.sub (hg_int.const_mul (2 * m0))
    have hcongr : Set.EqOn (fun u => ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u)
        (fun u => ((u ^ 2 - y) ^ 4 * p u - (2 * m0) * ((u ^ 2 - y) ^ 2 * p u)) + m0 ^ 2 * p u) (Set.Ioi 0) :=
      fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add hsub (hp_int.const_mul (m0 ^ 2)),
      integral_sub hg2_int (hg_int.const_mul (2 * m0)), integral_const_mul, integral_const_mul]
    change G2 - 2 * m0 * G1 + m0 ^ 2 * Z = G2 - G1 ^ 2 / Z
    dsimp only [m0]; field_simp [hZ_pos.ne']; ring
  rw [hvar_eq]
  let a : ℕ → ℝ := fun k => 1 / ((k + 2 : ℕ) : ℝ)
  let b : ℕ → ℝ := fun k => ((k + 2 : ℕ) : ℝ)
  let Zk : ℕ → ℝ := fun k => ∫ u in a k..b k, p u
  let G1k : ℕ → ℝ := fun k => ∫ u in a k..b k, (u ^ 2 - y) ^ 2 * p u
  let G2k : ℕ → ℝ := fun k => ∫ u in a k..b k, (u ^ 2 - y) ^ 4 * p u
  let Rk : ℕ → ℝ := fun k => ∫ u in a k..b k, (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u
  have hLHS_lim : Tendsto (fun k => G2k k - G1k k ^ 2 / Zk k) atTop (𝓝 (G2 - G1 ^ 2 / Z)) :=
    (tendsto_intervalIntegral_Ioi_q hg2_int).sub
      (((tendsto_intervalIntegral_Ioi_q hg_int).pow 2).div (tendsto_intervalIntegral_Ioi_q hp_int) hZ_pos.ne')
  refine le_of_tendsto_of_tendsto hLHS_lim (tendsto_intervalIntegral_Ioi_q hbl_int) (Eventually.of_forall fun k => ?_)
  have hk_ge2 : (2 : ℝ) ≤ b k := by dsimp only [b]; exact_mod_cast Nat.le_add_left 2 k
  have hab : a k < b k := by dsimp only [a, b]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hsub : Set.Icc (a k) (b k) ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le (by dsimp only [a]; positivity) hu.1
  have hbl_k := compact_interval_brascampLieb_sq_sub (y := y) hab
    (fun u hu => hp_pos u (hsub hu)) (fun u hu => hp_deriv u (hsub hu))
    (fun u hu => hp'_eq u (hsub hu)) (fun u hu => hψ'_deriv u (hsub hu))
    (fun u hu => hψ''_pos u (hsub hu)) (hψ''_cont.mono hsub)
  dsimp only at hbl_k
  have hp_cont_k : ContinuousOn p (Set.Icc (a k) (b k)) :=
    continuousOn_of_forall_continuousAt fun u hu => (hp_deriv u (hsub hu)).continuousAt
  have hZk_pos : 0 < Zk k := intervalIntegral.integral_pos hab hp_cont_k
    (fun u hu => (hp_pos u (hsub ⟨hu.1.le, hu.2⟩)).le)
    ⟨a k, Set.left_mem_Icc.mpr hab.le, hp_pos (a k) (hsub (Set.left_mem_Icc.mpr hab.le))⟩
  have hvar_k : (∫ u in a k..b k, ((u ^ 2 - y) ^ 2 - G1k k / Zk k) ^ 2 * p u) = G2k k - G1k k ^ 2 / Zk k := by
    have h4 : IntervalIntegrable (fun u => (u ^ 2 - y) ^ 4 * p u) volume (a k) (b k) :=
      ((((continuous_pow 2).sub continuous_const).pow 4).continuousOn.mul hp_cont_k).intervalIntegrable_of_Icc hab.le
    have h2 : IntervalIntegrable (fun u => (u ^ 2 - y) ^ 2 * p u) volume (a k) (b k) :=
      ((((continuous_pow 2).sub continuous_const).pow 2).continuousOn.mul hp_cont_k).intervalIntegrable_of_Icc hab.le
    have h0 : IntervalIntegrable p volume (a k) (b k) := hp_cont_k.intervalIntegrable_of_Icc hab.le
    set mk := G1k k / Zk k
    have hcongr : ∀ u : ℝ, ((u ^ 2 - y) ^ 2 - mk) ^ 2 * p u =
        ((u ^ 2 - y) ^ 4 * p u - (2 * mk) * ((u ^ 2 - y) ^ 2 * p u)) + mk ^ 2 * p u := fun u => by ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add (h4.sub (h2.const_mul (2 * mk))) (h0.const_mul (mk ^ 2)),
      intervalIntegral.integral_sub h4 (h2.const_mul (2 * mk)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change G2k k - 2 * mk * G1k k + mk ^ 2 * Zk k = G2k k - G1k k ^ 2 / Zk k
    dsimp only [mk]; field_simp [hZk_pos.ne']; ring
  linarith [hbl_k, hvar_k]

-- ============================================================================
-- SECTION 2: GLOBAL TANGENT CONVEXITY, `u_*`-ROOT `h_n` INFIMUM & ANTITONE `θ`
-- ============================================================================

/-- **Global Tangent Lower Bound on `u ↦ u e^{2u}` in the variable `u^2`:**
    For ALL `s ≥ 1` and ALL `u ≥ 0`:
    `s e^{2s} + (1/(2s) + 1) e^{2s} (u^2 - s^2) ≤ u e^{2u}`. -/
theorem u_exp_two_u_ge_tangent {s u : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ u) :
    s * Real.exp (2 * s) + (1 / (2 * s) + 1) * Real.exp (2 * s) * (u ^ 2 - s ^ 2) ≤
      u * Real.exp (2 * u) := by
  have hs_pos : 0 < s := by linarith
  rcases le_or_gt u (1 / 2) with hu_small | hu_big
  · have hlin : s + (1 / (2 * s) + 1) * (u ^ 2 - s ^ 2) ≤ 0 := by
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have h12s : 1 / (2 * s) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h12s_pos : 0 < 1 / (2 * s) + 1 := by positivity
      have heq : s + (1 / (2 * s) + 1) * (u ^ 2 - s ^ 2) =
          u ^ 2 * (1 / (2 * s) + 1) + s / 2 - s ^ 2 := by field_simp [hs_pos.ne']; ring
      rw [heq]
      have hprod : u ^ 2 * (1 / (2 * s) + 1) ≤ (1 / 4) * (3 / 2) :=
        mul_le_mul hu2 (by linarith) h12s_pos.le (by norm_num)
      nlinarith
    have hL : s * Real.exp (2 * s) + (1 / (2 * s) + 1) * Real.exp (2 * s) * (u ^ 2 - s ^ 2) ≤ 0 := by
      have hfac : s * Real.exp (2 * s) + (1 / (2 * s) + 1) * Real.exp (2 * s) * (u ^ 2 - s ^ 2) =
          Real.exp (2 * s) * (s + (1 / (2 * s) + 1) * (u ^ 2 - s ^ 2)) := by ring
      rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hlin
    have hR : 0 ≤ u * Real.exp (2 * u) := mul_nonneg hu (Real.exp_pos _).le
    linarith
  · let q : ℝ → ℝ := fun t => (1 / t + 2) * Real.exp (2 * t)
    have hq_d : ∀ t : ℝ, (1 / 2 : ℝ) ≤ t →
        HasDerivAt q ((4 * t ^ 2 + 2 * t - 1) / t ^ 2 * Real.exp (2 * t)) t := fun t ht => by
      have ht_pos : 0 < t := by linarith
      have h1 : HasDerivAt (fun x : ℝ => 1 / x + 2) (-1 / t ^ 2) t := by
        refine ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht_pos.ne').add_const 2 |>.congr_deriv ?_
        simp only [id_eq]; ring
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * t)) t := by
        refine (((hasDerivAt_id t).const_mul 2).exp).congr_deriv ?_; simp only [id_eq]; ring
      refine (h1.mul h2).congr_deriv ?_
      field_simp [ht_pos.ne']; ring
    have hq_mono : MonotoneOn q (Set.Ici (1 / 2 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici (1 / 2 : ℝ))
        (continuousOn_of_forall_continuousAt fun t ht => (hq_d t ht).continuousAt)
        (fun t ht => (hq_d t (le_of_lt (by simpa [interior_Ici] using ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht_ge : (1 / 2 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hq_d t ht_ge).deriv]
      have hnum : 0 ≤ 4 * t ^ 2 + 2 * t - 1 := by nlinarith
      exact mul_nonneg (div_nonneg hnum (sq_nonneg t)) (Real.exp_pos _).le
    let g : ℝ → ℝ := fun t => t * Real.exp (2 * t) - (s * Real.exp (2 * s) + (1 / (2 * s) + 1) * Real.exp (2 * s) * (t ^ 2 - s ^ 2))
    have hg_d : ∀ t : ℝ, 0 < t → HasDerivAt g (t * (q t - q s)) t := fun t ht => by
      have h1 : HasDerivAt (fun x : ℝ => x * Real.exp (2 * x)) ((1 + 2 * t) * Real.exp (2 * t)) t := by
        have he : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * t)) t := by
          refine (((hasDerivAt_id t).const_mul 2).exp).congr_deriv ?_; simp only [id_eq]; ring
        refine ((hasDerivAt_id t).mul he).congr_deriv ?_; simp only [id_eq]; ring
      have h2 : HasDerivAt (fun x : ℝ => s * Real.exp (2 * s) + (1 / (2 * s) + 1) * Real.exp (2 * s) * (x ^ 2 - s ^ 2))
          ((1 / (2 * s) + 1) * Real.exp (2 * s) * (2 * t)) t := by
        refine ((((hasDerivAt_pow 2 t).sub_const (s ^ 2)).const_mul ((1 / (2 * s) + 1) * Real.exp (2 * s))).const_add
          (s * Real.exp (2 * s))).congr_deriv ?_; ring
      refine (h1.sub h2).congr_deriv ?_
      dsimp only [q]; field_simp [ht.ne', hs_pos.ne']
    have hgs : g s = 0 := by dsimp only [g]; ring
    have hgu_nn : 0 ≤ g u := by
      rcases le_total u s with hus | hsu
      · have hanti : AntitoneOn g (Set.Icc u s) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc u s)
            (continuousOn_of_forall_continuousAt fun t ht => (hg_d t (by linarith [ht.1])).continuousAt)
            (fun t ht => (hg_d t (by have := ht; rw [interior_Icc] at this; linarith [this.1])).differentiableAt.differentiableWithinAt)
            (fun t ht => ?_)
          rw [interior_Icc] at ht
          rw [(hg_d t (by linarith [ht.1])).deriv]
          have hqt : q t ≤ q s := hq_mono (Set.mem_Ici.mpr (by linarith [ht.1])) (Set.mem_Ici.mpr (by linarith)) ht.2.le
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith)
        have := hanti (Set.left_mem_Icc.mpr hus) (Set.right_mem_Icc.mpr hus) hus
        linarith
      · have hmono : MonotoneOn g (Set.Icc s u) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc s u)
            (continuousOn_of_forall_continuousAt fun t ht => (hg_d t (by linarith [ht.1])).continuousAt)
            (fun t ht => (hg_d t (by have := ht; rw [interior_Icc] at this; linarith [this.1])).differentiableAt.differentiableWithinAt)
            (fun t ht => ?_)
          rw [interior_Icc] at ht
          rw [(hg_d t (by linarith [ht.1])).deriv]
          have hqt : q s ≤ q t := hq_mono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith [ht.1])) ht.1.le
          exact mul_nonneg (by linarith [ht.1]) (by linarith)
        have := hmono (Set.left_mem_Icc.mpr hsu) (Set.right_mem_Icc.mpr hsu) hsu
        linarith
    dsimp only [g] at hgu_nn; linarith

/-- **Exact `u_*`-Root Infimum Bound on `h_n(u) = 2n / u^4 + (π/3) e^{2u} / u^2`:**
    Whenever `u0 > 1` satisfies `(π/3) u0^2 (u0 - 1) e^{2 u0} ≥ 4n`, the unique minimizer `u_* ∈ (1, u0]`
    gives `(2n / u0^4) * ((u0 + 1) / (u0 - 1)) ≤ 2n / u^4 + (π/3) e^{2u} / u^2` for ALL `u > 0`! -/
theorem h_n_ge_of_u0 {n : ℕ} (hn : 1 ≤ n) {u0 : ℝ} (hu0 : 1 < u0)
    (hphi : 4 * (n : ℝ) ≤ (Real.pi / 3) * u0 ^ 2 * (u0 - 1) * Real.exp (2 * u0)) :
    ∀ u : ℝ, 0 < u →
      (2 * (n : ℝ) / u0 ^ 4) * ((u0 + 1) / (u0 - 1)) ≤
        2 * (n : ℝ) / u ^ 4 + (Real.pi / 3) * Real.exp (2 * u) / u ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith)
  let φ : ℝ → ℝ := fun t => (Real.pi / 3) * t ^ 2 * (t - 1) * Real.exp (2 * t)
  have hφ_cont : ContinuousOn φ (Set.Icc (1 : ℝ) u0) :=
    (((continuous_const.mul (continuous_pow 2)).mul (continuous_id.sub continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hφ1 : φ 1 = 0 := by dsimp only [φ]; ring
  have hmem : (4 * (n : ℝ)) ∈ Set.Icc (φ 1) (φ u0) := ⟨by rw [hφ1]; positivity, hphi⟩
  obtain ⟨us, hus_mem, hφ_us⟩ := intermediate_value_Icc hu0.le hφ_cont hmem
  have hus_gt1 : 1 < us := by
    rcases eq_or_lt_of_le hus_mem.1 with rfl | hlt
    · rw [hφ1] at hφ_us; linarith
    · exact hlt
  have hus_pos : 0 < us := by linarith
  have hφ_mono : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → φ a ≤ φ b := fun {a b} ha hab => by
    dsimp only [φ]
    have h1 : (Real.pi / 3) * a ^ 2 ≤ (Real.pi / 3) * b ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hab 2) (by positivity)
    have h2 : (Real.pi / 3) * a ^ 2 * (a - 1) ≤ (Real.pi / 3) * b ^ 2 * (b - 1) :=
      mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    have hb1 : 0 ≤ b - 1 := by linarith
    exact mul_le_mul h2 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
  let hn_fn : ℝ → ℝ := fun t => 2 * (n : ℝ) / t ^ 4 + (Real.pi / 3) * Real.exp (2 * t) / t ^ 2
  have hfn_d : ∀ t : ℝ, 0 < t → HasDerivAt hn_fn (2 / t ^ 5 * (φ t - 4 * (n : ℝ))) t := fun t ht => by
    have h1 : HasDerivAt (fun x : ℝ => 2 * (n : ℝ) / x ^ 4) (-(8 * (n : ℝ)) / t ^ 5) t := by
      refine ((hasDerivAt_const t (2 * (n : ℝ))).div (hasDerivAt_pow 4 t) (pow_pos ht 4).ne').congr_deriv ?_
      field_simp [ht.ne']; ring
    have h2 : HasDerivAt (fun x : ℝ => (Real.pi / 3) * Real.exp (2 * x) / x ^ 2)
        ((2 * (Real.pi / 3) * (t - 1) * Real.exp (2 * t)) / t ^ 3) t := by
      have he : HasDerivAt (fun x : ℝ => (Real.pi / 3) * Real.exp (2 * x)) ((2 * (Real.pi / 3)) * Real.exp (2 * t)) t := by
        refine ((((hasDerivAt_id t).const_mul 2).exp).const_mul (Real.pi / 3)).congr_deriv ?_
        simp only [id_eq]; ring
      refine (he.div (hasDerivAt_pow 2 t) (sq_pos_of_pos ht).ne').congr_deriv ?_
      field_simp [ht.ne']; ring
    refine (h1.add h2).congr_deriv ?_
    dsimp only [φ]; field_simp [ht.ne']; ring
  have hval_us : hn_fn us = (2 * (n : ℝ) / us ^ 4) * ((us + 1) / (us - 1)) := by
    have he_eq : (Real.pi / 3) * Real.exp (2 * us) = 4 * (n : ℝ) / (us ^ 2 * (us - 1)) := by
      rw [eq_div_iff (mul_pos (sq_pos_of_pos hus_pos) (by linarith)).ne']
      dsimp only [φ] at hφ_us; linarith
    dsimp only [hn_fn]; rw [he_eq]
    field_simp [hus_pos.ne', (show (0 : ℝ) < us - 1 by linarith).ne']; ring
  have hu0_le : (2 * (n : ℝ) / u0 ^ 4) * ((u0 + 1) / (u0 - 1)) ≤ hn_fn us := by
    rw [hval_us]
    have h1 : 2 * (n : ℝ) / u0 ^ 4 ≤ 2 * (n : ℝ) / us ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hus_pos 4) (pow_le_pow_left₀ hus_pos.le hus_mem.2 4)
    have h2 : (u0 + 1) / (u0 - 1) ≤ (us + 1) / (us - 1) := by
      have he1 : (u0 + 1) / (u0 - 1) = 1 + 2 / (u0 - 1) := by field_simp [(show (0 : ℝ) < u0 - 1 by linarith).ne']; ring
      have he2 : (us + 1) / (us - 1) = 1 + 2 / (us - 1) := by field_simp [(show (0 : ℝ) < us - 1 by linarith).ne']; ring
      rw [he1, he2]
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (show (0 : ℝ) < us - 1 by linarith) (by linarith [hus_mem.2] : us - 1 ≤ u0 - 1)]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  intro u hu
  refine hu0_le.trans ?_
  rcases le_total u us with hus_ge | hus_le
  · have hanti : AntitoneOn hn_fn (Set.Icc u us) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u us)
        (continuousOn_of_forall_continuousAt fun t ht => (hfn_d t (by linarith [ht.1])).continuousAt)
        (fun t ht => (hfn_d t (by rw [interior_Icc] at ht; linarith [ht.1])).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [(hfn_d t ht_pos).deriv]
      have hφ_le : φ t ≤ 4 * (n : ℝ) := by
        rcases le_or_gt t 1 with ht1 | ht1
        · have : φ t ≤ 0 := by
            dsimp only [φ]
            exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (Real.exp_pos _).le
          linarith
        · exact (hφ_mono ht1.le ht.2.le).trans_eq hφ_us
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact hanti (Set.left_mem_Icc.mpr hus_ge) (Set.right_mem_Icc.mpr hus_ge) hus_ge
  · have hmono : MonotoneOn hn_fn (Set.Icc us u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc us u)
        (continuousOn_of_forall_continuousAt fun t ht => (hfn_d t (by linarith [ht.1])).continuousAt)
        (fun t ht => (hfn_d t (by rw [interior_Icc] at ht; linarith [ht.1])).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [(hfn_d t ht_pos).deriv]
      have hφ_ge : 4 * (n : ℝ) ≤ φ t := hφ_us ▸ hφ_mono hus_gt1.le ht.1.le
      exact mul_nonneg (by positivity) (by linarith)
    exact hmono (Set.left_mem_Icc.mpr hus_le) (Set.right_mem_Icc.mpr hus_le) hus_le

/-- Antitonicity of `s ↦ exp(2(1-θ)s) / (s (θ s - 1))` on `[s_lo, s_hi]` whenever the convex
    numerator `2(1-θ)θ s^2 - 2s + 1` is `≤ 0` at BOTH endpoints! -/
theorem exp_div_quad_antitone {θ s_lo s_hi s : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (h1 : 1 < θ * s_lo)
    (hlo : s_lo ≤ s) (hhi : s ≤ s_hi)
    (hq_lo : 2 * (1 - θ) * θ * s_lo ^ 2 - 2 * s_lo + 1 ≤ 0)
    (hq_hi : 2 * (1 - θ) * θ * s_hi ^ 2 - 2 * s_hi + 1 ≤ 0) :
    Real.exp (2 * (1 - θ) * s) / (s * (θ * s - 1)) ≤
      Real.exp (2 * (1 - θ) * s_lo) / (s_lo * (θ * s_lo - 1)) := by
  have hs_lo_pos : 0 < s_lo := by nlinarith
  let f : ℝ → ℝ := fun t => Real.exp (2 * (1 - θ) * t) / (t * (θ * t - 1))
  have hf_d : ∀ t : ℝ, s_lo ≤ t →
      HasDerivAt f (Real.exp (2 * (1 - θ) * t) * (2 * (1 - θ) * θ * t ^ 2 - 2 * t + 1) / (t * (θ * t - 1)) ^ 2) t := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le hs_lo_pos ht
    have hθt : 1 < θ * t := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left ht hθ0.le)
    have hden_pos : 0 < t * (θ * t - 1) := mul_pos ht_pos (by linarith)
    have hnum : HasDerivAt (fun x : ℝ => Real.exp (2 * (1 - θ) * x)) (2 * (1 - θ) * Real.exp (2 * (1 - θ) * t)) t := by
      refine (((hasDerivAt_id t).const_mul (2 * (1 - θ))).exp).congr_deriv ?_; simp only [id_eq]; ring
    have hden : HasDerivAt (fun x : ℝ => x * (θ * x - 1)) (2 * θ * t - 1) t := by
      have h2 : HasDerivAt (fun x : ℝ => θ * x - 1) θ t := by
        simpa using ((hasDerivAt_id t).const_mul θ).sub_const 1
      refine ((hasDerivAt_id t).mul h2).congr_deriv ?_; simp only [id_eq]; ring
    refine (hnum.div hden hden_pos.ne').congr_deriv ?_
    field_simp [hden_pos.ne']; ring
  have hanti : AntitoneOn f (Set.Icc s_lo s_hi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s_lo s_hi)
      (continuousOn_of_forall_continuousAt fun t ht => (hf_d t ht.1).continuousAt)
      (fun t ht => (hf_d t (by rw [interior_Icc] at ht; exact ht.1.le)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(hf_d t ht.1.le).deriv]
    have hquad_np : 2 * (1 - θ) * θ * t ^ 2 - 2 * t + 1 ≤ 0 := by
      have hdiff : 0 < s_hi - s_lo := by linarith [ht.1, ht.2]
      have hconv : (s_hi - s_lo) * (2 * (1 - θ) * θ * t ^ 2 - 2 * t + 1) =
          (s_hi - t) * (2 * (1 - θ) * θ * s_lo ^ 2 - 2 * s_lo + 1) +
          (t - s_lo) * (2 * (1 - θ) * θ * s_hi ^ 2 - 2 * s_hi + 1) -
          2 * (1 - θ) * θ * (s_hi - s_lo) * (t - s_lo) * (s_hi - t) := by ring
      have h1' : (s_hi - t) * (2 * (1 - θ) * θ * s_lo ^ 2 - 2 * s_lo + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hq_lo
      have h2' : (t - s_lo) * (2 * (1 - θ) * θ * s_hi ^ 2 - 2 * s_hi + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) hq_hi
      have h3' : 0 ≤ 2 * (1 - θ) * θ * (s_hi - s_lo) * (t - s_lo) * (s_hi - t) := by
        have : 0 < 1 - θ := by linarith
        have : 0 < t - s_lo := by linarith [ht.1]
        have : 0 < s_hi - t := by linarith [ht.2]
        positivity
      nlinarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hquad_np) (sq_nonneg _)
  exact hanti (Set.left_mem_Icc.mpr (hlo.trans hhi)) ⟨hlo, hhi⟩ hlo

end

#print axioms compact_interval_brascampLieb_sq_sub
#print axioms Ioi_brascampLieb_sq_sub
#print axioms u_exp_two_u_ge_tangent
#print axioms h_n_ge_of_u0
#print axioms exp_div_quad_antitone

end ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebFourthMomentEngine
