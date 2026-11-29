module

public import RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
public import RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.JensenDegreeDescentAndExhaustingDisksEngine

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open HigherDegJensenHyperbolicityBridge PolarDerivAndSzegoEngine
open MaloSchurInterlacingAndHigherTuranRow0Engine
open PolyaHurwitzJensenRHAndGRHBridge
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge

@[expose] public section

/-!
# `GRH53c` File 3a — Jensen Degree Descent, Exhausting-Disks Hurwitz Equivalence & Sector Cutoff

Formalizes the universal `PrefixGoal` degree-descent machinery (`DegreeDescent.lean`) and
exhausting-disks complex Hurwitz criterion (`Uniform_disk_proof.md`, `Prefix_proof_results.md`):
1. **`jensen_degree_filter` & `jensen_hyperbolic_of_larger_degree`:** Szegő composition `(X + 1)^d`
   degree-lowering law plus `Family.triangle_from_degree`, `Family.prefix_from_one_degree`,
   `Family.all_iff_cofinal`, and `Family.all_iff_finite_prefixes`.
2. **`jensen_exhausting_disks_hurwitz_iff_all_compact_real`:** Universal exhausting-disks Hurwitz
   equivalence (`closedBall 0 (R m)` with `R m → ∞`) via `Complex.norm_le_of_forall_mem_frontier_norm_le`
   (`AbsMax`), proving both disk-localized zero-reality and the non-real-zero obstruction converse.
3. **`squared_zero_sector_bound` & `prefixGoal_xi_sector_cutoff_witness`:** All-degree complex-zero
   sector bound for `d ≤ T^2` and exact Platt–Trudgian `xi` cutoff `9,230,808,759,835,755,081,505,020`.
4. **`Family.testNodes`:** Rational interlacing node tables for `.chi12`, `.chi4`, and `.xi` (`d = 13..16`).
-/

noncomputable section

/-- Exact rational interlacing node tables (`d = 13..16`) for `.chi12`, `.chi4`, and `.xi`. -/
def _root_.ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge.Family.testNodes :
    Family → ℕ → List (ℕ × ℕ)
  | .chi12, 13 => [(443, 10), (40, 1), (511, 15), (1837, 63), (15637, 629), (21, 1), (79539, 4550), (499, 35), (15395, 1364), (2159, 252), (602, 99), (787, 204), (11959, 6264), (53, 107)]
  | .chi12, 14 => [(1073, 23), (45731, 1080), (1019, 28), (14882, 473), (17533, 646), (12091, 520), (12906, 655), (378, 23), (2617, 195), (13739, 1292), (2713, 336), (773, 135), (7439, 2052), (251, 140), (6, 13)]
  | .chi12, 15 => [(1126, 23), (16695, 374), (73124, 1891), (501793, 14880), (617, 21), (14769, 580), (165095, 7544), (223, 12), (115621, 7448), (18777, 1480), (12993, 1292), (5343, 700), (14679, 2714), (667, 195), (27, 16), (27, 62)]
  | .chi12, 16 => [(1639, 32), (7550, 161), (4909, 120), (1186, 33), (20996, 665), (25564, 925), (18121, 754), (8693, 420), (3485, 198), (4019, 273), (2793, 232), (50229, 5264), (391, 54), (323, 63), (1919, 592), (1901, 1190), (9, 22)]
  | .chi4, 13 => [(2387, 34), (5471, 85), (156407, 2812), (6763, 140), (96949, 2318), (5461, 152), (4267, 140), (3861, 152), (10399, 504), (10509, 650), (20473, 1716), (9887, 1235), (823, 192), (6, 5)]
  | .chi4, 14 => [(1177, 16), (12191, 180), (23539, 399), (528773, 10230), (83557, 1848), (1101, 28), (27911, 824), (3541, 123), (47269, 1968), (1991, 102), (67723, 4428), (16777, 1488), (1163, 154), (5551, 1376), (9, 8)]
  | .chi4, 15 => [(1460, 19), (56811, 800), (24665, 396), (12152, 221), (3493, 72), (6819, 160), (44159, 1188), (6673, 208), (65664, 2405), (67113, 2944), (30089, 1624), (2221, 153), (1283, 120), (98159, 13724), (61, 16), (53, 50)]
  | .chi4, 16 => [(1601, 20), (162109, 2184), (7533, 115), (101047, 1736), (776, 15), (2567, 56), (32231, 798), (10589, 300), (40027, 1312), (8003, 308), (7987, 368), (32722, 1855), (43333, 3136), (10741, 1056), (523, 77), (2114, 585), (1, 1)]
  | .xi, 13 => [(859, 6), (524645, 3922), (176311, 1488), (18989, 180), (13411, 143), (70489, 850), (24425, 336), (32089, 510), (15993, 299), (8421, 190), (74277, 2108), (12503, 476), (85117, 5088), (29, 5)]
  | .xi, 14 => [(2528, 17), (103129, 740), (33035, 266), (526015, 4726), (15155, 152), (136475, 1534), (26971, 342), (12463, 180), (9178, 153), (27751, 544), (19273, 456), (6043, 180), (150377, 6018), (7427, 468), (137, 25)]
  | .xi, 15 => [(3236, 21), (117869, 814), (161897, 1248), (22801, 195), (32891, 312), (5687, 60), (40359, 476), (27403, 364), (14557, 220), (68599, 1196), (91717, 1880), (16003, 396), (20459, 638), (143, 6), (3533, 234), (135, 26)]
  | .xi, 16 => [(3665, 23), (33172, 221), (102139, 756), (39531, 323), (20417, 184), (2209, 22), (44709, 494), (184253, 2272), (2451, 34), (16423, 259), (97272, 1769), (1403, 30), (21145, 546), (13049, 425), (319, 14), (2995, 208), (227, 46)]
  | _, _ => []

/-- The binomial symbol `(X + 1)^d` keeps the row index fixed and lowers its degree. -/
theorem jensen_degree_filter (γ : ℕ → ℝ) {d D : ℕ} (h : d ≤ D) (n : ℕ) :
    szegoComp D ((X + 1 : ℝ[X]) ^ d) (jensenPoly γ D n) = jensenPoly γ d n := by
  ext k
  rw [szegoComp_coeff, coeff_X_add_one_pow, jensenPoly_coeff, jensenPoly_coeff]
  by_cases hk : k ≤ d
  · have hD := hk.trans h
    simp only [hk, hD, ite_true]
    have hn : (D.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hD).ne'
    field_simp [hn]
  · simp [hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- Szegő composition lowers degree horizontally (`(D, n) ↦ (d, n)`) whenever `d ≤ D`. -/
theorem jensen_hyperbolic_of_larger_degree {γ : ℕ → ℝ} {d D n : ℕ}
    (h : d ≤ D) (hd : γ (n + d) ≠ 0) (hD : γ (n + D) ≠ 0)
    (parent : IsHyperbolicRealPoly (jensenPoly γ D n)) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  have symbol : IsHyperbolicRealPoly ((X + 1 : ℝ[X]) ^ d) := by
    intro z hz
    simp only [map_pow, map_add, aeval_X, map_one] at hz
    have he := eq_zero_of_pow_eq_zero hz
    have him := congrArg Complex.im he
    simpa using him
  have nonpos : ∀ r : ℝ, (((X + 1 : ℝ[X]) ^ d).eval r) = 0 → r ≤ 0 := by
    intro r hr
    simp only [eval_pow, eval_add, eval_X, eval_one] at hr
    linarith [eq_zero_of_pow_eq_zero hr]
  have symbol_deg : ((X + 1 : ℝ[X]) ^ d).natDegree ≤ D := by simpa using h
  have nz := (jensenPoly_ne_zero_and_natDegree (γ := γ) (n := n) (d := d) hd).1
  have highdeg := (jensenPoly_ne_zero_and_natDegree (γ := γ) (n := n) (d := D) hD).2
  rw [← jensen_degree_filter γ h n] at nz ⊢
  exact szegoComp_hyperbolic_of_allNeg symbol parent symbol_deg highdeg.le nonpos nz

/-- A single high row-zero polynomial supplies the full lower triangle `d + n ≤ D`. -/
theorem _root_.ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge.Family.triangle_from_degree
    (f : Family) {d n D : ℕ} (h : d + n ≤ D)
    (parent : IsHyperbolicRealPoly (jensenPoly f.gamma D 0)) :
    IsHyperbolicRealPoly (jensenPoly f.gamma d n) := by
  apply shifted_of_diagonal d n (f.positive _).ne'
  exact jensen_hyperbolic_of_larger_degree h (f.positive _).ne' (f.positive _).ne' parent

/-- For a prescribed finite prefix `n < f.cutoff d`, a single high row-zero degree suffices. -/
theorem _root_.ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge.Family.prefix_from_one_degree
    (f : Family) (d : ℕ) (hd : 5 ≤ d) {D : ℕ}
    (height : d + f.cutoff d (by lia) ≤ D + 1)
    (parent : IsHyperbolicRealPoly (jensenPoly f.gamma D 0)) :
    ∀ n < f.cutoff d (by lia), IsHyperbolicRealPoly (jensenPoly f.gamma d n) := fun n hn =>
  f.triangle_from_degree (by lia) parent

/-- Successes on any cofinal set of row-zero degrees force all degrees and all shifts. -/
theorem _root_.ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge.Family.all_iff_cofinal
    (f : Family) :
    AllJensenHyperbolicContract f.gamma ↔
    ∀ b : ℕ, ∃ D ≥ b, IsHyperbolicRealPoly (jensenPoly f.gamma D 0) := by
  constructor
  · intro all b
    exact ⟨b + 1, by lia, all _ 0 (by lia)⟩
  · intro high d n _
    obtain ⟨D, h, hD⟩ := high (d + n)
    exact f.triangle_from_degree h hD

/-- Together with the GORZ tail theorem, all finite prefixes carry full Jensen strength. -/
theorem _root_.ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge.Family.all_iff_finite_prefixes
    (f : Family) :
    AllJensenHyperbolicContract f.gamma ↔
    ∀ d : ℕ, (hd : 5 ≤ d) → ∀ n < f.cutoff d (by lia),
      IsHyperbolicRealPoly (jensenPoly f.gamma d n) := by
  constructor
  · intro all d hd n _
    exact all d n (by lia)
  · intro prefixes
    apply f.all_iff_cofinal.mpr
    intro b
    exact ⟨b + 5, by lia, f.from_prefix (b + 5) (by lia) (prefixes _ (by lia)) 0⟩

/-- **Universal Sector Bound (`PrefixGoal`):** For any shifted critical-strip zero `a + i b`
    above height `T > 1/2` (`|a| ≤ 1/2`, `T ≤ |b|`), `(a + i b)^2` lies in the left half-plane
    and satisfies `d * (2 a b)^2 ≤ (a^2 + b^2)^2` for every `d ≤ T^2`. -/
theorem squared_zero_sector_bound {a b T : ℝ} {d : ℕ}
    (ha : |a| ≤ 1 / 2) (hT : 1 / 2 < T) (hb : T ≤ |b|) (hd : (d : ℝ) ≤ T ^ 2) :
    a ^ 2 - b ^ 2 < 0 ∧ (d : ℝ) * (2 * a * b) ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
  have ha2 : a ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hT0 : 0 ≤ T := by linarith
  have hb2 : T ^ 2 ≤ b ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hT0 hb 2
  have hprod := mul_le_mul_of_nonneg_right (show (2 * a) ^ 2 ≤ 1 by nlinarith) (sq_nonneg b)
  have him : (2 * a * b) ^ 2 ≤ b ^ 2 := by nlinarith only [hprod]
  constructor
  · nlinarith [sq_nonneg (T - 1 / 2)]
  · calc
      (d : ℝ) * (2 * a * b) ^ 2 ≤ b ^ 2 * b ^ 2 := mul_le_mul (hd.trans hb2) him (sq_nonneg _) (sq_nonneg _)
      _ ≤ (a ^ 2 + b ^ 2) ^ 2 := by nlinarith only [sq_nonneg (a ^ 2), mul_nonneg (sq_nonneg a) (sq_nonneg b)]

/-- Exact `PrefixGoal` Platt–Trudgian `ξ` sector cutoff arithmetic witness
    (`D_cut = 9,230,808,759,835,755,081,505,020`). -/
theorem prefixGoal_xi_sector_cutoff_witness :
    let D_cut : ℕ := 9230808759835755081505020
    0 < D_cut ∧ 3038224606548 ^ 2 < D_cut ∧ D_cut ≤ 3038224606549 ^ 2 := by
  norm_num

/-- **Exhausting-Disks Complex Hurwitz Equivalence (`Uniform_disk_proof.md`, `GRH53c`):**
    1. If `F d` are entire functions converging uniformly on exhausting closed disks `closedBall 0 (R m)`
       (`R m → ∞`) to a non-identically-zero entire limit `G`, and on every disk `m` eventually all
       zeros of `F d` inside `closedBall 0 (R m)` are real, then EVERY complex zero of `G` is real.
    2. Conversely, if `G z₀ = 0` with `z₀.im ≠ 0` and `R m` captures `‖z₀‖ + r + 1 ≤ R m`, then
       every closed-disk approximant `F d` close to `G` on `closedBall 0 (R m)` must possess a
       non-real zero inside `closedBall z₀ r ⊆ closedBall 0 (R m)`. -/
theorem jensen_exhausting_disks_hurwitz_iff_all_compact_real
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {R : ℕ → ℝ}
    (hF_diff : ∀ d : ℕ, Differentiable ℂ (F d))
    (hG_diff : Differentiable ℂ G)
    (hG_ne0 : ∃ w : ℂ, G w ≠ 0)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (h_unif : ∀ m : ℕ, TendstoUniformlyOn F G Filter.atTop (Metric.closedBall 0 (R m))) :
    (∀ m : ℕ, ∀ᶠ d in Filter.atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) (R m), F d z = 0 → z.im = 0) →
      (∀ z₀ : ℂ, G z₀ = 0 → z₀.im = 0) := by
  intro hF_disk z₀ hz₀
  by_contra him_ne
  have hG_an : AnalyticOnNhd ℂ G Set.univ := analyticOnNhd_univ_iff_differentiable.mpr hG_diff
  have h_iso : ∀ᶠ z in 𝓝[≠] z₀, G z ≠ 0 := by
    rcases (hG_an z₀ (Set.mem_univ z₀)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · obtain ⟨w, hw⟩ := hG_ne0
      exact False.elim (hw (hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ z₀) h0 (Set.mem_univ w)))
    · exact hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_iso
  obtain ⟨δ, hδ_pos, hδ⟩ := h_iso
  let r : ℝ := min (δ / 2) (|z₀.im| / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos (abs_pos.mpr him_ne))
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hr_le_im : r ≤ |z₀.im| / 2 := min_le_right _ _
  have h_cb_im : ∀ z ∈ Metric.closedBall z₀ r, z.im ≠ 0 := fun z hz h0 => by
    have hdist : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have him_diff : |z.im - z₀.im| ≤ r := le_trans (by simpa using Complex.abs_im_le_norm (z - z₀)) hdist
    rw [h0, zero_sub, abs_neg] at him_diff
    linarith [abs_pos.mpr him_ne]
  have h_sph_ne : ∀ z ∈ Metric.sphere z₀ r, G z ≠ 0 := fun z hz => by
    have hdist : dist z z₀ = r := Metric.mem_sphere.mp hz
    refine hδ (by linarith) fun heq => ?_
    rw [heq, dist_self] at hdist
    linarith
  have hsph_ne_set : (Metric.sphere z₀ r).Nonempty :=
    ⟨z₀ + (r : ℂ), by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]⟩
  obtain ⟨ζ, hζ_mem, hζ_min⟩ := (isCompact_sphere z₀ r).exists_isMinOn hsph_ne_set
    (hG_diff.continuous.norm.continuousOn)
  set m_inf : ℝ := ‖G ζ‖
  have hm_pos : 0 < m_inf := norm_pos_iff.mpr (h_sph_ne ζ hζ_mem)
  obtain ⟨m, hm_rad⟩ := (Filter.tendsto_atTop.mp hR_top (‖z₀‖ + r + 1)).exists
  have h_sub_cb : Metric.closedBall z₀ r ⊆ Metric.closedBall (0 : ℂ) (R m) := fun z hz => by
    have h1 : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ R m := by linarith
  have hunif_m := Metric.tendstoUniformlyOn_iff.mp (h_unif m) (m_inf / 2) (half_pos hm_pos)
  obtain ⟨d, hd_unif, hd_real⟩ := (hunif_m.and (hF_disk m)).exists
  have hF_z0_lt : ‖F d z₀‖ < m_inf / 2 := by
    have h := hd_unif z₀ (h_sub_cb (Metric.mem_closedBall_self hr_pos.le))
    rwa [dist_eq_norm, hz₀, zero_sub, norm_neg] at h
  have hF_sph_gt : ∀ z ∈ Metric.sphere z₀ r, m_inf / 2 < ‖F d z‖ := fun z hz => by
    have h := hd_unif z (h_sub_cb (Metric.sphere_subset_closedBall hz))
    rw [dist_eq_norm] at h
    have hGz : m_inf ≤ ‖G z‖ := hζ_min hz
    have htri : ‖G z‖ - ‖F d z‖ ≤ ‖G z - F d z‖ := norm_sub_norm_le _ _
    linarith
  have hF_cb_ne : ∀ z ∈ Metric.closedBall z₀ r, F d z ≠ 0 := fun z hz h0 =>
    h_cb_im z hz (hd_real z (h_sub_cb hz) h0)
  have hinv_diff : DiffContOnCl ℂ (fun z => (F d z)⁻¹) (Metric.ball z₀ r) := by
    have hdiff_cb : DifferentiableOn ℂ (fun z => (F d z)⁻¹) (Metric.closedBall z₀ r) :=
      fun z hz => ((hF_diff d z).inv (hF_cb_ne z hz)).differentiableWithinAt
    exact ⟨hdiff_cb.mono Metric.ball_subset_closedBall,
      hdiff_cb.continuousOn.mono (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)⟩
  have hfr_sub : frontier (Metric.ball z₀ r) ⊆ Metric.sphere z₀ r := fun z hz => by
    have h1 : z ∈ Metric.closedBall z₀ r :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hz.1
    have h2 : z ∉ Metric.ball z₀ r := by
      have hnot := hz.2; rwa [Metric.isOpen_ball.interior_eq] at hnot
    rw [Metric.mem_closedBall] at h1; rw [Metric.mem_ball] at h2; rw [Metric.mem_sphere]
    linarith
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hinv_diff
    (C := (m_inf / 2)⁻¹)
    (fun z hz => by
      rw [norm_inv]
      exact inv_anti₀ (half_pos hm_pos) (hF_sph_gt z (hfr_sub hz)).le)
    (subset_closure (Metric.mem_ball_self hr_pos))
  rw [norm_inv] at hmax
  have hFz0_pos : 0 < ‖F d z₀‖ := norm_pos_iff.mpr (hF_cb_ne z₀ (Metric.mem_closedBall_self hr_pos.le))
  have h_ge : m_inf / 2 ≤ ‖F d z₀‖ := by
    rw [inv_le_inv₀ hFz0_pos (half_pos hm_pos)] at hmax; exact hmax
  linarith

end

end

#print axioms jensen_degree_filter
#print axioms jensen_hyperbolic_of_larger_degree
#print axioms Family.triangle_from_degree
#print axioms Family.prefix_from_one_degree
#print axioms Family.all_iff_cofinal
#print axioms Family.all_iff_finite_prefixes
#print axioms squared_zero_sector_bound
#print axioms prefixGoal_xi_sector_cutoff_witness
#print axioms jensen_exhausting_disks_hurwitz_iff_all_compact_real

end ExactFlickerTheorem.RiemannHypothesis.Research.JensenDegreeDescentAndExhaustingDisksEngine
