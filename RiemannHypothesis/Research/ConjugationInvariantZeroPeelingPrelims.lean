module

public import RiemannHypothesis.Research.UnitDiskRoucheAndConjugateRootsPrelims
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.HasPrimitives

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ConjugationInvariantZeroPeelingPrelims

open Complex Real Polynomial Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaHurwitzJensenRHAndGRHBridge PolarDerivAndSzegoEngine
open UnitDiskRoucheAndConjugateRootsPrelims

@[expose] public section

/-!
# Conjugation-Invariant Disk Zero Peeling (`GRH59a`)

Generalizes `SquareDiskZeroProductsEngine.exists_disk_zero_polynomial` to arbitrary
conjugation-invariant entire functions `f` (`f 0 = 1`, `∀ z, f (conj z) = conj (f z)`),
peeling real zeros into a hyperbolic real polynomial `R_re` (`R_re.coeff 0 = 1`) and
conjugate nonreal zero pairs into `Q_nr` (`Q_nr.coeff 0 = 1`, `Q_nr.natDegree = nonrealRootCount Q_nr`),
with Borel–Carathéodory remainder `f z = aeval z (Q_nr * R_re) * exp (L z)` on `ball 0 R`.
-/

-- ============================================================================
-- SECTION 1: CONJUGATION-INVARIANT ENTIRE ZERO PEELING
-- ============================================================================

private theorem conj_eq_of_eqOn_compl_finset {g : ℂ → ℂ} (hg : Continuous g) (S : Set ℂ)
    (hS : S.Finite) (heq : ∀ z : ℂ, z ∉ S → g (starRingEnd ℂ z) = starRingEnd ℂ (g z))
    (z : ℂ) : g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := by
  by_cases hz : z ∉ S
  · exact heq z hz
  · have hcont1 : Continuous (fun w : ℂ => g (starRingEnd ℂ w)) := hg.comp Complex.continuous_conj
    have hcont2 : Continuous (fun w : ℂ => starRingEnd ℂ (g w)) := Complex.continuous_conj.comp hg
    have hmem : z ∈ closure (Sᶜ) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hinf : Set.Infinite {t : ℝ | 0 < t ∧ t < ε} :=
        Set.Infinite.mono (fun _ ht => ht) (Set.Ioo_infinite hε)
      have hfin_real : ((fun t : ℝ => z + (t : ℂ)) ⁻¹' S).Finite :=
        hS.preimage (fun t₁ _ t₂ _ h => by
          have h1 := congrArg Complex.re h
          simpa using h1)
      obtain ⟨t, ht_mem, ht_not⟩ := (hinf.sdiff hfin_real).nonempty
      exact ⟨z + (t : ℂ), ht_not, by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht_mem.1]
        exact ht_mem.2⟩
    exact isClosed_eq hcont1 hcont2 |>.closure_subset_iff.mpr (fun w hw => heq w hw) hmem

private theorem extract_one_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (u : ℂ) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g u ≠ 0 ∧ ∀ z, f z = (z - u) ^ m * g z := by
  obtain ⟨p, hp⟩ := hf.analyticAt u
  have hp0 : p ≠ 0 := by
    intro h
    have heq := (analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
      (analyticOnNhd_const (v := (0 : ℂ))) (hp.locally_zero_iff.mpr h)
    exact hf0 (congrFun heq 0)
  refine ⟨p.order, _, ?_, hp.iterate_dslope_fslope_ne_zero hp0, hp.eq_pow_order_mul_iterate_dslope⟩
  suffices hd : ∀ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g →
      Differentiable ℂ ((Function.swap dslope u)^[m] g) from hd _ _ hf
  intro m
  induction m with
  | zero => exact fun _ hg => hg
  | succ m ih =>
    intro g hg
    rw [Function.iterate_succ_apply]
    exact ih _ (fun z => ((hg.analyticAt z).dslope u).differentiableAt)

private theorem extract_conj_pair {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf_conj : ∀ z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    {u : ℂ} (hu_im : u.im ≠ 0) :
    ∀ (m : ℕ) (h : ℂ → ℂ), Differentiable ℂ h → h u ≠ 0 →
      (∀ z, f z = (z - u) ^ m * h z) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g u ≠ 0 ∧ g (starRingEnd ℂ u) ≠ 0 ∧
        (∀ z, g (starRingEnd ℂ z) = starRingEnd ℂ (g z)) ∧
        ∀ z, f z = ((z - u) * (z - starRingEnd ℂ u)) ^ m * g z := by
  intro m
  induction m generalizing f with
  | zero =>
    intro h hh hhu hfh
    have heq : f = h := funext fun z => by simpa using hfh z
    subst heq
    have hcu : f (starRingEnd ℂ u) ≠ 0 := by
      rw [hf_conj u]
      exact fun h0 => hhu (by have h := congrArg (starRingEnd ℂ) h0; simpa using h)
    exact ⟨f, hf, hhu, hcu, hf_conj, fun z => by simp⟩
  | succ m ih =>
    intro h hh hhu hfh
    have hcu_ne : starRingEnd ℂ u - u ≠ 0 := fun h0 => by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
      exact hu_im (by linarith)
    have hfcu : f (starRingEnd ℂ u) = 0 := by
      rw [hf_conj u, hfh u, sub_self, zero_pow (Nat.succ_ne_zero m), zero_mul, map_zero]
    have hhcu : h (starRingEnd ℂ u) = 0 := by
      have h1 := hfh (starRingEnd ℂ u)
      rw [hfcu] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hcu_ne)
    let h₁ : ℂ → ℂ := dslope h (starRingEnd ℂ u)
    have hh₁ : Differentiable ℂ h₁ := fun z => ((hh.analyticAt z).dslope _).differentiableAt
    have h_eq : ∀ z, h z = (z - starRingEnd ℂ u) * h₁ z := fun z =>
      (sub_smul_dslope_of_zero hhcu z).symm
    have hh₁u : h₁ u ≠ 0 := fun h0 => hhu (by rw [h_eq u, h0, mul_zero])
    let f₁ : ℂ → ℂ := fun z => (z - u) ^ m * h₁ z
    have hf₁_diff : Differentiable ℂ f₁ :=
      ((differentiable_id.sub_const u).pow m).mul hh₁
    have hf_fac : ∀ z, f z = (z - u) * (z - starRingEnd ℂ u) * f₁ z := fun z => by
      dsimp only [f₁]; rw [hfh z, h_eq z, pow_succ]; ring
    have hf₁_conj : ∀ z, f₁ (starRingEnd ℂ z) = starRingEnd ℂ (f₁ z) := by
      refine conj_eq_of_eqOn_compl_finset hf₁_diff.continuous ({u, starRingEnd ℂ u} : Set ℂ)
        (Set.toFinite _) fun z hz => ?_
      have hzu : z ≠ u := fun h0 => hz (by simp [h0])
      have hzcu : z ≠ starRingEnd ℂ u := fun h0 => hz (by simp [h0])
      have h1 : starRingEnd ℂ z - u ≠ 0 := fun h0 => hzcu (by
        have := congrArg (starRingEnd ℂ) h0
        simpa [sub_eq_zero] using this)
      have h2 : starRingEnd ℂ z - starRingEnd ℂ u ≠ 0 := fun h0 => hzu (by
        have := congrArg (starRingEnd ℂ) h0
        simpa [sub_eq_zero] using this)
      have hc := hf_conj z
      rw [hf_fac (starRingEnd ℂ z), hf_fac z] at hc
      have hmul : (starRingEnd ℂ z - u) * (starRingEnd ℂ z - starRingEnd ℂ u) ≠ 0 := mul_ne_zero h1 h2
      have hconj_q : starRingEnd ℂ ((z - u) * (z - starRingEnd ℂ u)) =
          (starRingEnd ℂ z - u) * (starRingEnd ℂ z - starRingEnd ℂ u) := by
        simp [map_mul, map_sub, mul_comm]
      rw [map_mul, hconj_q] at hc
      exact mul_left_cancel₀ hmul hc
    obtain ⟨g, hg, hgu, hgcu, hg_conj, hfg⟩ := ih hf₁_diff hf₁_conj h₁ hh₁ hh₁u (fun _ => rfl)
    refine ⟨g, hg, hgu, hgcu, hg_conj, fun z => ?_⟩
    rw [hf_fac z, hfg z, pow_succ]
    ring

private theorem finite_zeros_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (R : ℝ) :
    {z ∈ closedBall (0 : ℂ) R | f z = 0}.Finite := by
  by_contra hinf
  obtain ⟨u, _, hu⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall (0 : ℂ) R) (sep_subset _ _)
  have hfreq : ∃ᶠ z in 𝓝[≠] u, f z = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hu).mono fun _ hz => hz.2
  have heq := (analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_frequently_eq
    (analyticOnNhd_const (v := (0 : ℂ))) hfreq
  exact hf0 (congrFun heq 0)

private theorem strip_set_conj (s : Finset ℂ) {R : ℝ}
    (haddr : ∀ z ∈ s, 0 ≤ z.im ∧ z ≠ 0 ∧ ‖z‖ ≤ R)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hf_conj : ∀ z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    ∃ (Q_nr R_re : ℝ[X]) (g : ℂ → ℂ), Differentiable ℂ g ∧
      Q_nr.coeff 0 = 1 ∧ R_re.coeff 0 = 1 ∧
      IsHyperbolicRealPoly R_re ∧
      Q_nr.natDegree = nonrealRootCount Q_nr ∧
      (∀ z : ℂ, aeval z Q_nr = 0 → z.im ≠ 0) ∧
      (∀ z ∈ s, g z ≠ 0) ∧ (∀ z, g (starRingEnd ℂ z) = starRingEnd ℂ (g z)) ∧
      (∀ z, f z = aeval z (Q_nr * R_re) * g z) ∧
      (∀ z : ℂ, aeval z (Q_nr * R_re) = 0 → ‖z‖ ≤ R) ∧
      (∀ z : ℂ, 2 * R ≤ ‖z‖ → 1 ≤ ‖aeval z (Q_nr * R_re)‖) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨1, 1, f, hf, by simp, by simp, by intro z hz; simp at hz,
      by simp [nonrealRootCount], by simp, by simp, hf_conj, by simp, by simp, by simp⟩
  | @insert u s hu ih =>
    obtain ⟨him, hne, hR⟩ := haddr u (Finset.mem_insert_self _ _)
    obtain ⟨m, h, hh, hhu, hfh⟩ := extract_one_entire hf hf0 u
    rcases eq_or_lt_of_le him with him0 | him_pos
    · have him_eq : u.im = 0 := him0.symm
      have hg_conj : ∀ z, h (starRingEnd ℂ z) = starRingEnd ℂ (h z) := by
        refine conj_eq_of_eqOn_compl_finset hh.continuous ({u} : Set ℂ) (Set.toFinite _) fun z hz => ?_
        have hzu : z ≠ u := fun h0 => hz h0
        have h1 : starRingEnd ℂ z - u ≠ 0 := fun h0 => hzu (by
          have h2 := congrArg (starRingEnd ℂ) h0
          have hcu : starRingEnd ℂ u = u := Complex.conj_eq_iff_im.mpr him_eq
          simpa [sub_eq_zero, hcu] using h2)
        have hc := hf_conj z
        rw [hfh (starRingEnd ℂ z), hfh z, map_mul, map_pow, map_sub,
          Complex.conj_eq_iff_im.mpr him_eq] at hc
        exact mul_left_cancel₀ (pow_ne_zero _ h1) hc
      have hh0 : h 0 ≠ 0 := fun h0 => hf0 (by rw [hfh, h0, mul_zero])
      obtain ⟨Q_nr, R_re, g, hg, hQc, hRc, hR_hyp, hQ_deg, hQ_nr, hgS, hg_c, hhg, hrad, hbd⟩ :=
        ih (fun z hz => haddr z (Finset.mem_insert_of_mem hz)) h hh hh0 hg_conj
      let c := -u.re
      have hc : (c : ℂ) = -u := by apply Complex.ext <;> simp [c, him_eq]
      have hc0 : c ≠ 0 := fun h0 => hne (by simpa [h0] using hc.symm)
      let A : ℝ[X] := 1 + C c⁻¹ * X
      have heval (z : ℂ) : aeval z A = 1 + (c : ℂ)⁻¹ * z := by simp [A]
      have hscale (z : ℂ) : aeval z A * c = z - u := by
        rw [heval]; field_simp [Complex.ofReal_ne_zero.mpr hc0]; rw [hc]; ring
      let R_new := A ^ m * R_re
      let g_new := fun z => (c : ℂ) ^ m * g z
      refine ⟨Q_nr, R_new, g_new, (differentiable_const _).mul hg, hQc, ?_, ?_, hQ_deg, hQ_nr, ?_, ?_, ?_, ?_, ?_⟩
      · rw [coeff_zero_eq_eval_zero]
        simp only [R_new, A, eval_mul, eval_pow, eval_add, eval_one, eval_C, eval_X, mul_zero,
          add_zero, one_pow, one_mul, ← coeff_zero_eq_eval_zero, hRc]
      · intro z hz
        simp only [R_new, map_mul, map_pow] at hz
        rcases mul_eq_zero.mp hz with h0 | h0
        · have hz' := hscale z
          rw [eq_zero_of_pow_eq_zero h0, zero_mul] at hz'
          rwa [sub_eq_zero.mp hz'.symm]
        · exact hR_hyp _ h0
      · intro z hz
        refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc0)) ?_
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact fun h0 => hhu (by rw [hhg, h0, mul_zero])
        · exact hgS _ hz'
      · intro z
        dsimp only [g_new]
        rw [map_mul, map_pow, Complex.conj_ofReal, hg_c]
      · intro z
        dsimp only [R_new, g_new]
        rw [hfh, hhg]
        simp only [map_mul, map_pow]
        rw [← hscale, mul_pow]
        ring
      · intro z hz
        have hmul : Q_nr * R_new = A ^ m * (Q_nr * R_re) := by dsimp only [R_new]; ring
        rw [hmul, map_mul, map_pow] at hz
        rcases mul_eq_zero.mp hz with h0 | h0
        · have hz' := hscale z
          rw [eq_zero_of_pow_eq_zero h0, zero_mul] at hz'
          rw [sub_eq_zero.mp hz'.symm]; exact hR
        · exact hrad z h0
      · intro z hz
        have hmul : Q_nr * R_new = A ^ m * (Q_nr * R_re) := by dsimp only [R_new]; ring
        rw [hmul, map_mul, map_pow, norm_mul, norm_pow]
        refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ ?_) (hbd z hz)
        have hnorm := norm_sub_norm_le z u
        rw [← hscale, norm_mul, hc, norm_neg] at hnorm
        by_contra! hlt
        nlinarith [mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hne)]
    · obtain ⟨h_pair, hh_pair, hpu, hpcu, hp_conj, hfp⟩ :=
        extract_conj_pair hf hf_conj him_pos.ne' m h hh hhu hfh
      have hp0 : h_pair 0 ≠ 0 := fun h0 => hf0 (by rw [hfp, h0, mul_zero])
      obtain ⟨Q_nr, R_re, g, hg, hQc, hRc, hR_hyp, hQ_deg, hQ_nr, hgS, hg_c, hhg, hrad, hbd⟩ :=
        ih (fun z hz => haddr z (Finset.mem_insert_of_mem hz)) h_pair hh_pair hp0 hp_conj
      let ns : ℝ := Complex.normSq u
      have hns_pos : 0 < ns := Complex.normSq_pos.mpr hne
      let B : ℝ[X] := 1 + C (-2 * u.re / ns) * X + C ns⁻¹ * X ^ 2
      have hB_eq : ∀ z : ℂ, aeval z B * (ns : ℂ) = (z - u) * (z - starRingEnd ℂ u) := fun z => by
        have hsum : u + starRingEnd ℂ u = (2 * u.re : ℝ) := by apply Complex.ext <;> simp; ring
        have hmul : u * starRingEnd ℂ u = (ns : ℂ) := by
          dsimp only [ns]; rw [Complex.normSq_eq_conj_mul_self]; ring
        have hnsC : (ns : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hns_pos.ne'
        have hid : (ns : ℂ) + (-(2 * (u.re : ℂ))) * z + z ^ 2 = (z - u) * (z - starRingEnd ℂ u) := by
          push_cast at hsum; rw [← hsum, ← hmul]; ring
        rw [← hid]
        simp only [B, map_add, map_one, map_mul, map_pow, aeval_C, aeval_X,
          Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
        push_cast
        field_simp [hnsC]
      have hB_deg : B.natDegree = 2 := by
        have hc2 : B.coeff 2 = ns⁻¹ := by
          simp [B, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hle2 : B.natDegree ≤ 2 := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
          simp only [B, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, Polynomial.coeff_X_pow]
          have h0 : k ≠ 0 := by linarith
          have h1 : (1 : ℕ) ≠ k := by linarith
          have h2 : k ≠ 2 := by linarith
          simp [h0, h1, h2]
        exact le_antisymm hle2 (Polynomial.le_natDegree_of_ne_zero (by rw [hc2]; exact inv_ne_zero hns_pos.ne'))
      have hB_nr : ∀ z : ℂ, aeval z B = 0 → z.im ≠ 0 := fun z hz => by
        have h1 := hB_eq z
        rw [hz, zero_mul] at h1
        rcases mul_eq_zero.mp h1.symm with h0 | h0
        · rw [sub_eq_zero.mp h0]; exact him_pos.ne'
        · rw [sub_eq_zero.mp h0]; simp [him_pos.ne']
      have hB_nonreal_eq : nonrealRootCount B = 2 := by
        have hB0 : B ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hB_deg; exact absurd hB_deg (by norm_num)
        have hpart := nonrealRootCount_add_real_card hB0
        have hno_real : B.roots.card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
          intro r hr
          have hev := (Polynomial.mem_roots hB0).mp hr
          have haev : aeval (r : ℂ) B = 0 := by
            have hr_eq : (r : ℂ) = algebraMap ℝ ℂ r := rfl
            rw [hr_eq, Polynomial.aeval_algebraMap_apply]
            change algebraMap ℝ ℂ (B.eval r) = 0
            rw [hev.eq_zero, map_zero]
          exact hB_nr (r : ℂ) haev (Complex.ofReal_im r)
        linarith
      let Q_new := B ^ m * Q_nr
      let g_new := fun z => (ns : ℂ) ^ m * g z
      have hBm_ne : (B ^ m : ℝ[X]) ≠ 0 := pow_ne_zero _ (fun h0 => by rw [h0, natDegree_zero] at hB_deg; exact absurd hB_deg (by norm_num))
      have hQ_ne : Q_nr ≠ 0 := fun h0 => by rw [h0, coeff_zero] at hQc; exact one_ne_zero hQc.symm
      have hBm_deg : (B ^ m : ℝ[X]).natDegree = 2 * m := by
        have hB_ne : B ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hB_deg; exact absurd hB_deg (by norm_num)
        rw [Polynomial.natDegree_pow' (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hB_ne)), hB_deg]
        ring
      have hBm_nr : nonrealRootCount (B ^ m : ℝ[X]) = 2 * m := by
        have hB0 : B ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hB_deg; exact absurd hB_deg (by norm_num)
        have hall : ∀ k : ℕ, nonrealRootCount (B ^ k : ℝ[X]) = 2 * k := fun k => by
          induction k with
          | zero => simp [nonrealRootCount]
          | succ k ihk =>
            have hBk0 : (B ^ k : ℝ[X]) ≠ 0 := pow_ne_zero _ hB0
            have hmul_nr : nonrealRootCount (B ^ (k + 1)) = nonrealRootCount (B ^ k) + nonrealRootCount B := by
              unfold nonrealRootCount
              rw [pow_succ, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero (Polynomial.map_ne_zero hBk0) (Polynomial.map_ne_zero hB0)),
                Multiset.filter_add, Multiset.card_add]
            rw [hmul_nr, ihk, hB_nonreal_eq]; ring
        exact hall m
      refine ⟨Q_new, R_re, g_new, (differentiable_const _).mul hg, ?_, hRc, hR_hyp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [coeff_zero_eq_eval_zero]
        simp only [Q_new, B, eval_mul, eval_pow, eval_add, eval_one, eval_C, eval_X, mul_zero,
          zero_pow (by norm_num : 2 ≠ 0), add_zero, one_pow, one_mul, ← coeff_zero_eq_eval_zero, hQc]
      · have hQ_new_deg : Q_new.natDegree = (B ^ m : ℝ[X]).natDegree + Q_nr.natDegree :=
          Polynomial.natDegree_mul hBm_ne hQ_ne
        have hQ_new_nr : nonrealRootCount Q_new = nonrealRootCount (B ^ m) + nonrealRootCount Q_nr := by
          unfold nonrealRootCount
          dsimp only [Q_new]
          rw [Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero (Polynomial.map_ne_zero hBm_ne) (Polynomial.map_ne_zero hQ_ne)),
            Multiset.filter_add, Multiset.card_add]
        rw [hQ_new_deg, hQ_new_nr, hBm_deg, hBm_nr, hQ_deg]
      · intro z hz
        simp only [Q_new, map_mul, map_pow] at hz
        rcases mul_eq_zero.mp hz with h0 | h0
        · exact hB_nr z (eq_zero_of_pow_eq_zero h0)
        · exact hQ_nr z h0
      · intro z hz
        refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hns_pos.ne')) ?_
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact fun h0 => hpu (by rw [hhg, h0, mul_zero])
        · exact hgS _ hz'
      · intro z
        dsimp only [g_new]
        rw [map_mul, map_pow, Complex.conj_ofReal, hg_c]
      · intro z
        dsimp only [Q_new, g_new]
        rw [hfp, hhg]
        simp only [map_mul, map_pow]
        rw [← hB_eq, mul_pow]
        ring
      · intro z hz
        have hmul : Q_new * R_re = B ^ m * (Q_nr * R_re) := by dsimp only [Q_new]; ring
        rw [hmul, map_mul, map_pow] at hz
        rcases mul_eq_zero.mp hz with h0 | h0
        · have hz' := hB_eq z
          rw [eq_zero_of_pow_eq_zero h0, zero_mul] at hz'
          rcases mul_eq_zero.mp hz'.symm with h1 | h1
          · rw [sub_eq_zero.mp h1]; exact hR
          · rw [sub_eq_zero.mp h1, Complex.norm_conj]; exact hR
        · exact hrad z h0
      · intro z hz
        have hmul : Q_new * R_re = B ^ m * (Q_nr * R_re) := by dsimp only [Q_new]; ring
        rw [hmul, map_mul, map_pow, norm_mul, norm_pow]
        refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ ?_) (hbd z hz)
        have h1 : ‖u‖ ≤ ‖z - u‖ := by
          have := norm_sub_norm_le z u
          linarith
        have h2 : ‖u‖ ≤ ‖z - starRingEnd ℂ u‖ := by
          have := norm_sub_norm_le z (starRingEnd ℂ u)
          rw [Complex.norm_conj] at this
          linarith
        have hmul_le : ‖u‖ * ‖u‖ ≤ ‖z - u‖ * ‖z - starRingEnd ℂ u‖ :=
          mul_le_mul h1 h2 (norm_nonneg u) (norm_nonneg (z - u))
        have hns_norm : ns = ‖u‖ * ‖u‖ := by
          dsimp only [ns]; rw [Complex.normSq_eq_norm_sq, sq]
        have hnorm_eq : ‖aeval z B‖ * ns = ‖z - u‖ * ‖z - starRingEnd ℂ u‖ := by
          have := congrArg norm (hB_eq z)
          rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hns_pos, norm_mul] at this
        nlinarith

/-- **Generalized Conjugation-Invariant Disk Zero Peeling (`exists_disk_zero_polynomial_conj`):**
    For any entire conjugation-invariant `f` (`f 0 = 1`, `∀ z, f (conj z) = conj (f z)`) bounded by
    `exp B` on `sphere 0 (2*R)`, peeling zeros in `closedBall 0 R` gives real polynomials
    `Q_nr, R_re` (`coeff 0 = 1`) and `L : ℂ → ℂ` on `ball 0 R` with:
    - `R_re` hyperbolic real-rooted, `Q_nr.natDegree = nonrealRootCount Q_nr`,
      and `∀ z, aeval z Q_nr = 0 → z.im ≠ 0`;
    - `∀ z, aeval z (Q_nr * R_re) = 0 → f z = 0 ∧ ‖z‖ ≤ R`;
    - `f z = aeval z (Q_nr * R_re) * exp (L z)` and `‖L z‖ ≤ 2 * B * ‖z‖ / (R - ‖z‖)` on `ball 0 R`. -/
theorem exists_disk_zero_polynomial_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 = 1) (hf_conj : ∀ z : ℂ, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hbound : ∀ z ∈ sphere (0 : ℂ) (2 * R), ‖f z‖ ≤ Real.exp B) :
    ∃ (Q_nr R_re : ℝ[X]) (L : ℂ → ℂ),
      Q_nr.coeff 0 = 1 ∧ R_re.coeff 0 = 1 ∧
      IsHyperbolicRealPoly R_re ∧
      Q_nr.natDegree = nonrealRootCount Q_nr ∧
      (∀ z : ℂ, aeval z Q_nr = 0 → z.im ≠ 0) ∧
      (∀ z : ℂ, aeval z (Q_nr * R_re) = 0 → f z = 0 ∧ ‖z‖ ≤ R) ∧
      ∀ z ∈ ball (0 : ℂ) R, f z = aeval z (Q_nr * R_re) * Complex.exp (L z) ∧
        ‖L z‖ ≤ 2 * B * ‖z‖ / (R - ‖z‖) := by
  have h0 : f 0 ≠ 0 := by simp [hf0]
  let zeros := (finite_zeros_conj hf h0 R).toFinset.filter (fun z : ℂ => 0 ≤ z.im)
  obtain ⟨Q_nr, R_re, g, hg, hQc, hRc, hR_hyp, hQ_deg, hQ_nr, hgS, hg_c, hfg, hrad, hp⟩ :=
    strip_set_conj zeros (R := R) (by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzR, hz0⟩ := (finite_zeros_conj hf h0 R).mem_toFinset.mp hz.1
      exact ⟨hz.2, fun e => h0 (e ▸ hz0), mem_closedBall_zero_iff.mp hzR⟩) f hf h0 hf_conj
  have hg0 : g 0 = 1 := by
    have heq := hfg 0
    have hPRc : (Q_nr * R_re).coeff 0 = 1 := by simp [Polynomial.mul_coeff_zero, hQc, hRc]
    simpa [hf0, ← coeff_zero_eq_aeval_zero', hPRc] using heq.symm
  have hnz_cb : ∀ z ∈ closedBall (0 : ℂ) R, g z ≠ 0 := fun z hzR hzero => by
    have hfz : f z = 0 := by rw [hfg, hzero, mul_zero]
    rcases le_or_gt 0 z.im with him | him
    · exact hgS z (Finset.mem_filter.mpr ⟨(finite_zeros_conj hf h0 R).mem_toFinset.mpr ⟨hzR, hfz⟩, him⟩) hzero
    · have hczR : starRingEnd ℂ z ∈ closedBall (0 : ℂ) R := by
        simpa [mem_closedBall_zero_iff, Complex.norm_conj] using hzR
      have hfcz : f (starRingEnd ℂ z) = 0 := by rw [hf_conj, hfz, map_zero]
      have hgcz : g (starRingEnd ℂ z) = 0 := by rw [hg_c, hzero, map_zero]
      have hpos_im : 0 ≤ (starRingEnd ℂ z).im := by simp; linarith
      exact hgS (starRingEnd ℂ z) (Finset.mem_filter.mpr
        ⟨(finite_zeros_conj hf h0 R).mem_toFinset.mpr ⟨hczR, hfcz⟩, hpos_im⟩) hgcz
  have hg_bound (z : ℂ) (hz : z ∈ ball 0 R) : ‖g z‖ ≤ Real.exp B := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (f := g) (U := ball 0 (2 * R)) ⟨hg.differentiableOn, hg.continuous.continuousOn⟩
    · intro w hw
      rw [frontier_ball 0 (by positivity : 2 * R ≠ 0)] at hw
      have hle := hbound w hw
      rw [hfg, norm_mul] at hle
      exact (le_mul_of_one_le_left (norm_nonneg _) (hp w (mem_sphere_zero_iff_norm.mp hw).ge)).trans hle
    · exact subset_closure (ball_subset_ball (by linarith : R ≤ 2 * R) hz)
  have hnz (z : ℂ) (hz : z ∈ ball 0 R) : g z ≠ 0 := hnz_cb z (ball_subset_closedBall hz)
  have hlog := ((hg.differentiableOn (s := ball 0 R)).deriv isOpen_ball).div hg.differentiableOn hnz
  obtain ⟨L, hL0, hdL⟩ := hlog.isExactOn_ball.with_val_at 0 0
  have he (z : ℂ) (hz : z ∈ ball 0 R) : g z = Complex.exp (L z) := by
    let v := fun w => g w * Complex.exp (-L w)
    have hdv (w : ℂ) (hw : w ∈ ball 0 R) : HasDerivAt v 0 w := by
      convert (hg w).hasDerivAt.mul (hdL w hw).neg.cexp using 1
      simp only [Pi.div_apply]
      field_simp [hnz w hw]; ring
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
      (fun w hw => (hdv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hdv w hw).deriv) hz (mem_ball_self hR)
    have hv : g z * Complex.exp (-L z) = 1 := by simpa [v, hg0, hL0] using hconst
    have := congrArg (· * Complex.exp (L z)) hv
    simpa [mul_assoc, ← Complex.exp_add] using this
  have hroot_mem : ∀ z : ℂ, aeval z (Q_nr * R_re) = 0 → f z = 0 ∧ ‖z‖ ≤ R := fun z hz =>
    ⟨by rw [hfg, hz, zero_mul], hrad z hz⟩
  refine ⟨Q_nr, R_re, L, hQc, hRc, hR_hyp, hQ_deg, hQ_nr, hroot_mem, fun z hz => ⟨by rw [hfg, he z hz], ?_⟩⟩
  apply Complex.borelCaratheodory_zero hB
    (fun w hw => (hdL w hw).differentiableAt.differentiableWithinAt) _ hR hz hL0
  intro w hw
  have h := hg_bound w hw
  rw [he w hw, Complex.norm_exp, Real.exp_le_exp] at h
  exact h

end

#print axioms exists_disk_zero_polynomial_conj

end ExactFlickerTheorem.RiemannHypothesis.Research.ConjugationInvariantZeroPeelingPrelims
