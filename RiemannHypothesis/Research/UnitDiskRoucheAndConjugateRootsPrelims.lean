module

public import RiemannHypothesis.Research.UnitDiskRouchePrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UnitDiskRoucheAndConjugateRootsPrelims

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaHurwitzJensenRHAndGRHBridge PolarDerivAndSzegoEngine
open HigherDegJensenHyperbolicityBridge AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open UnitDiskRouchePrelims

@[expose] public section

/-!
# Shared Preliminaries: Nonreal Root Counting & Coefficientwise Semicontinuity

Provides:
1. `nonrealRootCount` for `ℝ[X]`, exact real+nonreal degree partition, scalar invariance, and
   `recipJensenPoly` ↔ `jensenPoly` nonreal-root invariance via `Polynomial.reverse`.
2. `nonrealRootCount_le_of_coeff_tendsto` and `nonreal_zeros_lower_bound_of_uniform_limit`
   via `UnitDiskRouchePrelims`.
-/

/-- Number of nonreal roots of `P : ℝ[X]` counted with multiplicity. -/
noncomputable def nonrealRootCount (P : ℝ[X]) : ℕ :=
  ((P.map Complex.ofRealHom).roots.filter (fun z : ℂ => z.im ≠ 0)).card

theorem nonrealRootCount_add_real_card {P : ℝ[X]} (hP : P ≠ 0) :
    nonrealRootCount P + P.roots.card = P.natDegree := by
  let QC : ℂ[X] := P.map Complex.ofRealHom
  have hQC_ne : QC ≠ 0 := Polynomial.map_ne_zero hP
  have hQC_deg : QC.roots.card = P.natDegree := by
    have hspl : QC.Splits := IsAlgClosed.splits QC
    rw [← hspl.natDegree_eq_card_roots]
    exact Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective P
  have hsplit : QC.roots.card =
      (QC.roots.filter (· ∈ Complex.ofRealHom.range)).card +
      (QC.roots.filter (· ∉ Complex.ofRealHom.range)).card := by
    simpa [Multiset.card_add] using
      congrArg Multiset.card (Multiset.filter_add_not (· ∈ Complex.ofRealHom.range) QC.roots).symm
  have hreal : (QC.roots.filter (· ∈ Complex.ofRealHom.range)).card = P.roots.card := by
    rw [Polynomial.filter_roots_map_range_eq_map_roots Complex.ofRealHom.injective P, Multiset.card_map]
  have hnonreal : (QC.roots.filter (· ∉ Complex.ofRealHom.range)).card = nonrealRootCount P := by
    unfold nonrealRootCount
    congr 1
    refine Multiset.filter_congr fun z _ => ?_
    constructor
    · intro hz him
      apply hz
      refine ⟨z.re, ?_⟩
      apply Complex.ext <;> simp [him]
    · rintro him ⟨x, rfl⟩
      exact him (Complex.ofReal_im x)
  linarith

theorem nonrealRootCount_eq_zero_iff {P : ℝ[X]} (hP : P ≠ 0) :
    nonrealRootCount P = 0 ↔ IsHyperbolicRealPoly P := by
  let QC : ℂ[X] := P.map Complex.ofRealHom
  have hQC_ne : QC ≠ 0 := Polynomial.map_ne_zero hP
  unfold nonrealRootCount IsHyperbolicRealPoly
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  constructor
  · intro h z hz
    have hmap_alg : Complex.ofRealHom = algebraMap ℝ ℂ := by ext; simp
    have hz_mem : z ∈ QC.roots := (Polynomial.mem_roots hQC_ne).mpr (by
      change QC.eval z = 0
      dsimp only [QC]
      rwa [Polynomial.eval_map, hmap_alg, ← Polynomial.aeval_def])
    by_contra him
    exact h z hz_mem him
  · intro h z hz
    have hmap_alg : Complex.ofRealHom = algebraMap ℝ ℂ := by ext; simp
    have hz_eval : Polynomial.aeval z P = 0 := by
      have h1 : QC.eval z = 0 := (Polynomial.mem_roots hQC_ne).mp hz
      dsimp only [QC] at h1
      rwa [Polynomial.eval_map, hmap_alg, ← Polynomial.aeval_def] at h1
    exact fun him => him (h z hz_eval)

theorem nonrealRootCount_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) :
    nonrealRootCount (Polynomial.C c * P) = nonrealRootCount P := by
  unfold nonrealRootCount
  rw [Polynomial.map_mul, Polynomial.map_C,
    Polynomial.roots_C_mul _ (show (Complex.ofRealHom c : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hc)]

private theorem reverse_X_sub_C_roots {a : ℂ} (ha : a ≠ 0) :
    (Polynomial.X - Polynomial.C a).reverse.roots = {a⁻¹} := by
  have hrev : (Polynomial.X - Polynomial.C a).reverse =
      Polynomial.C (-a) * (Polynomial.X - Polynomial.C a⁻¹) := by
    have hsub : Polynomial.X - Polynomial.C a = Polynomial.X + Polynomial.C (-a) := by
      rw [map_neg, sub_eq_add_neg]
    rw [hsub, Polynomial.reverse_add_C, Polynomial.natDegree_X, pow_one,
      show (Polynomial.X : ℂ[X]).reverse = 1 from by
        have h1 := Polynomial.reverse_X_mul (1 : ℂ[X])
        rw [mul_one, ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1] at h1
        exact h1]
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ ha]
    simp only [Polynomial.C_neg, Polynomial.C_1]
    ring
  rw [hrev, Polynomial.roots_C_mul _ (neg_ne_zero.mpr ha), Polynomial.roots_X_sub_C]

private theorem complex_roots_reverse_eq_map_inv {Q : ℂ[X]} (hQ0 : Q ≠ 0) (hc0 : Q.coeff 0 ≠ 0) :
    Q.reverse.roots = Q.roots.map (fun z => z⁻¹) := by
  have hspl := IsAlgClosed.splits Q
  have hfac := hspl.eq_prod_roots
  have hnz_roots : ∀ r ∈ Q.roots, r ≠ 0 := fun r hr h0 => by
    subst h0
    have hzr := (Polynomial.mem_roots hQ0).mp hr
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hzr
    exact hc0 hzr
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hrev_fac : Q.reverse = Polynomial.C Q.leadingCoeff *
      (Q.roots.map (fun r : ℂ => (Polynomial.X - Polynomial.C r).reverse)).prod := by
    nth_rw 1 [hfac]
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C]
    congr 1
    induction Q.roots using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero]
      rw [← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain, ih,
        Multiset.map_cons, Multiset.prod_cons]
  rw [hrev_fac, Polynomial.roots_C_mul _ hlc]
  have hprod_roots : ∀ s : Multiset ℂ, (∀ r ∈ s, r ≠ 0) →
      (s.map (fun r : ℂ => (Polynomial.X - Polynomial.C r).reverse)).prod.roots =
        s.map (fun r => r⁻¹) := fun s hs => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
      have ht : ∀ r ∈ t, r ≠ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      have ha_rev : (Polynomial.X - Polynomial.C a).reverse ≠ 0 :=
        Polynomial.reverse_eq_zero.not.mpr (Polynomial.X_sub_C_ne_zero a)
      have ht_rev : (t.map (fun r => (Polynomial.X - Polynomial.C r).reverse)).prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 => by
          obtain ⟨r, _, hr0⟩ := Multiset.mem_map.mp h0
          exact (Polynomial.reverse_eq_zero.not.mpr (Polynomial.X_sub_C_ne_zero r)) hr0
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul (mul_ne_zero ha_rev ht_rev),
        reverse_X_sub_C_roots ha, ih ht, Multiset.map_cons]
      simp
  exact hprod_roots Q.roots hnz_roots

theorem nonrealRootCount_reverse {P : ℝ[X]} (hP : P ≠ 0) (hc0 : P.coeff 0 ≠ 0) :
    nonrealRootCount P.reverse = nonrealRootCount P := by
  unfold nonrealRootCount
  have hmap_rev : (P.reverse.map Complex.ofRealHom) = (P.map Complex.ofRealHom).reverse := by
    unfold Polynomial.reverse
    rw [Polynomial.reflect_map, Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
  have hPC_ne : P.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hP
  have hPC_c0 : (P.map Complex.ofRealHom).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]; exact Complex.ofReal_ne_zero.mpr hc0
  rw [hmap_rev, complex_roots_reverse_eq_map_inv hPC_ne hPC_c0, Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun z hz => ?_
  have hz0 : z ≠ 0 := fun h0 => by
    subst h0
    have hzr := (Polynomial.mem_roots hPC_ne).mp hz
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hzr
    exact hPC_c0 hzr
  simp only [Function.comp_apply, Complex.inv_im, ne_eq, neg_div, neg_eq_zero,
    div_eq_zero_iff, Complex.normSq_eq_zero, hz0, or_false]

theorem recipJensenPoly_eq_reverse_jensenPoly {γ : ℕ → ℝ} {d n : ℕ} (hlead : γ (n + d) ≠ 0) :
    recipJensenPoly γ d n = (jensenPoly γ d n).reverse := by
  have hdeg : (jensenPoly γ d n).natDegree = d := (jensenPoly_ne_zero_and_natDegree hlead).2
  ext k
  rw [recipJensenPoly_coeff, Polynomial.coeff_reverse, hdeg]
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte, Polynomial.revAt_le hkd]
    have hjc : (jensenPoly γ d n).coeff (d - k) = (Nat.choose d (d - k) : ℝ) * γ (n + (d - k)) := by
      unfold jensenPoly
      change Polynomial.lcoeff ℝ (d - k) (∑ j ∈ Finset.range (d + 1),
        Polynomial.C ((Nat.choose d j : ℝ) * γ (n + j)) * (Polynomial.X : ℝ[X]) ^ j) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (d - k)]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by lia)) h
    rw [hjc, Nat.choose_symm hkd, show n + (d - k) = n + d - k by lia]
  · simp only [hkd, ↓reduceIte, Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hkd)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact Nat.lt_of_not_ge hkd)).symm

theorem nonrealRootCount_recipJensen_eq_jensen (γ : ℕ → ℝ) (d n : ℕ)
    (h0 : γ n ≠ 0) (hd : γ (n + d) ≠ 0) :
    nonrealRootCount (recipJensenPoly γ d n) = nonrealRootCount (jensenPoly γ d n) := by
  rw [recipJensenPoly_eq_reverse_jensenPoly hd]
  have hne := (jensenPoly_ne_zero_and_natDegree hd).1
  have hc0 : (jensenPoly γ d n).coeff 0 ≠ 0 := by
    unfold jensenPoly
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single 0]
    · simpa using h0
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h
  exact nonrealRootCount_reverse hne hc0

theorem multiset_filter_sum_le_of_disjoint {α : Type*} (M : Multiset α) (S : Finset α)
    (p : α → α → Prop) (q : α → Prop)
    (hdisj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∀ w : α, ¬ (p z₁ w ∧ p z₂ w))
    (hsub : ∀ z ∈ S, ∀ w : α, p z w → q w) :
    ∑ z ∈ S, (M.filter (p z)).card ≤ (M.filter q).card := by
  classical
  have hpart : ∀ T : Finset α, (∀ z₁ ∈ T, ∀ z₂ ∈ T, z₁ ≠ z₂ → ∀ w, ¬ (p z₁ w ∧ p z₂ w)) →
      (∀ z ∈ T, ∀ w, p z w → q w) →
      ∑ z ∈ T, (M.filter (p z)).card = (M.filter (fun w => ∃ z ∈ T, p z w)).card := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a s ha ih =>
      intro hT_disj hT_sub
      have ha_disj : ∀ w, ¬ (p a w ∧ (∃ z ∈ s, p z w)) := by
        rintro w ⟨hpa, z, hzs, hpz⟩
        exact hT_disj a (Finset.mem_insert_self a s) z (Finset.mem_insert_of_mem hzs)
          (fun heq => ha (heq ▸ hzs)) w ⟨hpa, hpz⟩
      have hcard_split : (M.filter (fun w => ∃ z ∈ insert a s, p z w)).card =
          (M.filter (p a)).card + (M.filter (fun w => ∃ z ∈ s, p z w)).card := by
        have heq_f : M.filter (fun w => ∃ z ∈ insert a s, p z w) =
            (M.filter (p a)) + (M.filter (fun w => ∃ z ∈ s, p z w)) := by
          ext w; simp only [Multiset.count_filter, Multiset.count_add, Finset.mem_insert, exists_eq_or_imp]
          by_cases hpa : p a w
          · have hnot : ¬ ∃ z ∈ s, p z w := fun hex => ha_disj w ⟨hpa, hex⟩
            simp [hpa, hnot]
          · by_cases hps : ∃ z ∈ s, p z w <;> simp [hpa, hps]
        rw [heq_f, Multiset.card_add]
      rw [Finset.sum_insert ha, hcard_split, ih
        (fun z₁ hz₁ z₂ hz₂ hne w => hT_disj z₁ (Finset.mem_insert_of_mem hz₁) z₂
          (Finset.mem_insert_of_mem hz₂) hne w)
        (fun z hz w => hT_sub z (Finset.mem_insert_of_mem hz) w)]
  rw [hpart S hdisj hsub]
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun w => ?_)
  simp only [Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨z, hzs, hpz⟩ := h1; exact absurd (hsub z hzs w hpz) h2
  · exact Nat.zero_le _
  · exact le_rfl

theorem nonrealRootCount_eq_two_mul_pos {P : ℝ[X]} (_hP : P ≠ 0) :
    nonrealRootCount P = 2 * ((P.map Complex.ofRealHom).roots.filter (fun z : ℂ => 0 < z.im)).card := by
  let PC := P.map Complex.ofRealHom
  have hsplit : (PC.roots.filter (fun z : ℂ => z.im ≠ 0)).card =
      (PC.roots.filter (fun z : ℂ => 0 < z.im)).card +
      (PC.roots.filter (fun z : ℂ => z.im < 0)).card := by
    have heq : PC.roots.filter (fun z : ℂ => z.im ≠ 0) =
        PC.roots.filter (fun z : ℂ => 0 < z.im) + PC.roots.filter (fun z : ℂ => z.im < 0) := by
      ext z; simp only [Multiset.count_filter, Multiset.count_add]
      rcases lt_trichotomy z.im 0 with hlt | heq0 | hgt
      · simp [hlt.ne, hlt, not_lt.mpr hlt.le]
      · simp [heq0]
      · simp [hgt.ne', hgt, not_lt.mpr hgt.le]
    rw [heq, Multiset.card_add]
  have hneg_eq : (PC.roots.filter (fun z : ℂ => z.im < 0)).card =
      (PC.roots.filter (fun z : ℂ => 0 < z.im)).card := by
    have hconj_roots : PC.roots.map (starRingEnd ℂ) = PC.roots := by
      have hPC_conj : PC.map (starRingEnd ℂ) = PC := by ext j; simp [PC]
      have hmap : PC.roots.map (starRingEnd ℂ) = (PC.map (starRingEnd ℂ)).roots :=
        Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
          (IsAlgClosed.splits PC).natDegree_eq_card_roots.symm
      rwa [hPC_conj] at hmap
    have hfilt : (PC.roots.filter (fun z : ℂ => z.im < 0)) =
        (PC.roots.filter (fun z : ℂ => 0 < z.im)).map (starRingEnd ℂ) := by
      conv_lhs => rw [← hconj_roots]
      rw [Multiset.filter_map]; congr 1
      refine Multiset.filter_congr fun z _ => ?_; simp [Function.comp_apply]
    rw [hfilt, Multiset.card_map]
  unfold nonrealRootCount
  change (PC.roots.filter (fun z : ℂ => z.im ≠ 0)).card = _
  rw [hsplit, hneg_eq, two_mul]

/-- **Polynomial Nonreal-Root Semicontinuity under Coefficientwise Convergence:**
    If `P_seq k` converges coefficientwise to `Q ≠ 0` (`natDegree ≤ D`), then for all
    sufficiently large `k`, `nonrealRootCount Q ≤ nonrealRootCount (P_seq k)`. -/
theorem nonrealRootCount_le_of_coeff_tendsto {D : ℕ} {P_seq : ℕ → ℝ[X]} {Q : ℝ[X]}
    (hdeg : ∀ k : ℕ, (P_seq k).natDegree ≤ D) (hQ_deg : Q.natDegree ≤ D) (hQ_ne : Q ≠ 0)
    (hcoeff : ∀ j ≤ D, Tendsto (fun k => (P_seq k).coeff j) atTop (𝓝 (Q.coeff j))) :
    ∀ᶠ k in atTop, nonrealRootCount Q ≤ nonrealRootCount (P_seq k) := by
  let QC : ℂ[X] := Q.map Complex.ofRealHom
  have hQC_ne : QC ≠ 0 := Polynomial.map_ne_zero hQ_ne
  let S : Finset ℂ := (QC.roots.filter (fun z : ℂ => 0 < z.im)).toFinset
  have hS_pos : ∀ z ∈ S, 0 < z.im := fun z hz =>
    (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
  have h_half_card : nonrealRootCount Q = 2 * ∑ z ∈ S, QC.rootMultiplicity z := by
    rw [nonrealRootCount_eq_two_mul_pos hQ_ne]
    congr 1
    change (QC.roots.filter (fun z : ℂ => 0 < z.im)).card = _
    rw [← Multiset.toFinset_sum_count_eq (QC.roots.filter (fun z : ℂ => 0 < z.im))]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [Multiset.count_filter, hS_pos z hz, ↓reduceIte, ← Polynomial.count_roots QC]
  have hex_rad : ∃ r : ℝ, 0 < r ∧ (∀ z ∈ S, r < z.im) ∧
      (∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * r < ‖z - w‖) ∧
      (∀ z ∈ S, ∀ u ∈ Metric.sphere z r, QC.eval u ≠ 0) := by
    by_cases hS_emp : S = ∅
    · exact ⟨1, zero_lt_one, by simp [hS_emp], by simp [hS_emp], by simp [hS_emp]⟩
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_emp
      let m_im : ℝ := S.inf' hS_ne (fun z => z.im)
      have hm_im : 0 < m_im := (Finset.lt_inf'_iff hS_ne).mpr fun z hz => hS_pos z hz
      let allRoots : Finset ℂ := QC.roots.toFinset
      have h_pair_dist : ∃ d_min : ℝ, 0 < d_min ∧
          ∀ z ∈ S, ∀ w ∈ allRoots, z ≠ w → d_min ≤ ‖z - w‖ := by
        let pairs : Finset (ℂ × ℂ) := (S ×ˢ allRoots).filter (fun p => p.1 ≠ p.2)
        by_cases hp : pairs.Nonempty
        · refine ⟨pairs.inf' hp (fun p => ‖p.1 - p.2‖), ?_, fun z hz w hw hzw => ?_⟩
          · exact (Finset.lt_inf'_iff hp).mpr fun p hp_m =>
              norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp_m).2)
          · exact Finset.inf'_le (fun p : ℂ × ℂ => ‖p.1 - p.2‖)
              (show (z, w) ∈ pairs from Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, hzw⟩)
        · rw [Finset.not_nonempty_iff_eq_empty] at hp
          exact ⟨1, zero_lt_one, fun z hz w hw hzw => by
            have hmem : (z, w) ∈ pairs :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, hzw⟩
            rw [hp] at hmem; exact absurd hmem (Finset.notMem_empty _)⟩
      obtain ⟨d_min, hd_pos, hd_le⟩ := h_pair_dist
      refine ⟨min (m_im / 2) (d_min / 3), by positivity, fun z hz => ?_, fun z hz w hw hzw => ?_, fun z hz u hu h0 => ?_⟩
      · have := Finset.inf'_le (fun x => x.im) hz
        linarith [min_le_left (m_im / 2) (d_min / 3)]
      · have hw_all : w ∈ allRoots := Multiset.mem_toFinset.mpr
          (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).1
        have hle := hd_le z hz w hw_all hzw
        linarith [min_le_right (m_im / 2) (d_min / 3)]
      · have hu_all : u ∈ allRoots := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQC_ne).mpr h0)
        have hu_sph : ‖u - z‖ = min (m_im / 2) (d_min / 3) := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
        have hzu_ne : z ≠ u := fun heq => by
          rw [← heq, sub_self, norm_zero] at hu_sph; linarith [show 0 < min (m_im / 2) (d_min / 3) by positivity]
        have hle := hd_le z hz u hu_all hzu_ne
        rw [norm_sub_rev, hu_sph] at hle
        linarith [min_le_right (m_im / 2) (d_min / 3)]
  obtain ⟨r, hr_pos, hr_im, hr_sep, hr_sph⟩ := hex_rad
  have hball_open_ev : ∀ z ∈ S, ∀ᶠ k in atTop,
      ((P_seq k).map Complex.ofRealHom) ≠ 0 ∧
      polyDiskZeroCount ((P_seq k).map Complex.ofRealHom) z r = polyDiskZeroCount QC z r := fun z hz => by
    have hs_ne_emp : (Metric.sphere z r).Nonempty := ⟨z + (r : ℂ), by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]⟩
    obtain ⟨ζ, hζ_mem, hζ_min⟩ := (isCompact_sphere z r).exists_isMinOn hs_ne_emp
      QC.continuous.norm.continuousOn
    set m : ℝ := ‖QC.eval ζ‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hr_sph z hz ζ hζ_mem)
    let M : ℝ := max 1 (‖z‖ + r)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hdiff_lim : Tendsto (fun k => ∑ j ∈ Finset.range (D + 1), |(P_seq k).coeff j - Q.coeff j| * M ^ D)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range (D + 1), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum (Finset.range (D + 1)) fun j hj => ?_
      have hs := ((hcoeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).sub
        (tendsto_const_nhds (x := Q.coeff j))).abs.mul_const (M ^ D)
      simpa using hs
    filter_upwards [hdiff_lim.eventually (eventually_lt_nhds hm_pos)] with k hk
    have hbound : ∀ u ∈ Metric.sphere z r, ‖((P_seq k).map Complex.ofRealHom).eval u - QC.eval u‖ < ‖QC.eval u‖ := by
      intro u hu
      have hu_norm : ‖u‖ ≤ M := by
        have hu_dist : ‖u - z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
        calc ‖u‖ = ‖(u - z) + z‖ := by ring_nf
          _ ≤ ‖u - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ M := by rw [hu_dist, add_comm]; exact le_max_right _ _
      have hsum : ∀ (T : ℝ[X]), T.natDegree ≤ D →
          (T.map Complex.ofRealHom).eval u = ∑ j ∈ Finset.range (D + 1), (T.coeff j : ℂ) * u ^ j := fun T hT => by
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
        exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hT)) fun j _ hj => by
          rw [Finset.mem_range, not_lt] at hj
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero, zero_mul]
      rw [hsum (P_seq k) (hdeg k), hsum Q hQ_deg, ← Finset.sum_sub_distrib]
      have hle_err : ‖∑ j ∈ Finset.range (D + 1), (((P_seq k).coeff j : ℂ) * u ^ j - (Q.coeff j : ℂ) * u ^ j)‖ ≤
          ∑ j ∈ Finset.range (D + 1), |(P_seq k).coeff j - Q.coeff j| * M ^ D := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg u) hu_norm j).trans
          (pow_le_pow_right₀ hM1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) (abs_nonneg _)
      have hζ_le : m ≤ ‖QC.eval u‖ := hζ_min hu
      rw [hsum Q hQ_deg] at hζ_le
      exact lt_of_le_of_lt hle_err (lt_of_lt_of_le hk hζ_le)
    have hPk_ne : (P_seq k).map Complex.ofRealHom ≠ 0 := fun h0 => by
      have hb := hbound ζ hζ_mem
      rw [h0, Polynomial.eval_zero, zero_sub, norm_neg] at hb
      exact lt_irrefl _ hb
    exact ⟨hPk_ne, (rouche_poly_ball_zeroCount_eq hQC_ne hPk_ne hr_pos hbound).2⟩
  filter_upwards [(Filter.eventually_all_finset S).mpr hball_open_ev] with k hk
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · rw [hS_emp, Finset.sum_empty, mul_zero] at h_half_card; linarith
  · obtain ⟨z₀, hz₀⟩ := hS_ne
    have hPk_ne : (P_seq k).map Complex.ofRealHom ≠ 0 := (hk z₀ hz₀).1
    have hPk_pos : ∑ z ∈ S, polyDiskZeroCount ((P_seq k).map Complex.ofRealHom) z r ≤
        (((P_seq k).map Complex.ofRealHom).roots.filter (fun w : ℂ => 0 < w.im)).card := by
      refine multiset_filter_sum_le_of_disjoint ((P_seq k).map Complex.ofRealHom).roots S
        (fun z w => w ∈ Metric.ball z r) (fun w => 0 < w.im) ?_ ?_
      · intro z₁ hz₁ z₂ hz₂ hne w ⟨hw1, hw2⟩
        rw [Metric.mem_ball, dist_eq_norm] at hw1 hw2
        have hsep := hr_sep z₁ hz₁ z₂ hz₂ hne
        have htri : ‖z₁ - z₂‖ ≤ ‖z₁ - w‖ + ‖w - z₂‖ := by
          rw [show z₁ - z₂ = (z₁ - w) + (w - z₂) by ring]; exact norm_add_le _ _
        rw [norm_sub_rev z₁ w] at htri
        linarith
      · intro z hz w hw
        have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have him_d : |w.im - z.im| < r := lt_of_le_of_lt (Complex.abs_im_le_norm (w - z)) hdist
        linarith [hr_im z hz, (abs_lt.mp him_d).1]
    have hQC_in : ∀ z ∈ S, QC.rootMultiplicity z ≤ polyDiskZeroCount QC z r := fun z _ => by
      unfold polyDiskZeroCount
      rw [← Polynomial.count_roots QC, ← Multiset.card_replicate (QC.roots.count z) z]
      refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun w => ?_)
      rw [Multiset.count_filter, Multiset.count_replicate]
      split_ifs with h1 h2
      · rw [← h1]
      · exfalso; apply h2; rw [← h1]; exact Metric.mem_ball_self hr_pos
      · exact Nat.zero_le _
      · exact le_rfl
    have hsum_le : ∑ z ∈ S, QC.rootMultiplicity z ≤
        ∑ z ∈ S, polyDiskZeroCount ((P_seq k).map Complex.ofRealHom) z r :=
      Finset.sum_le_sum fun z hz => (hQC_in z hz).trans (hk z hz).2.symm.le
    have hPk_real_ne : P_seq k ≠ 0 := fun h0 => hPk_ne (by simp [h0])
    rw [h_half_card, nonrealRootCount_eq_two_mul_pos hPk_real_ne]
    exact Nat.mul_le_mul_left 2 (hsum_le.trans hPk_pos)

end

#print axioms nonrealRootCount_add_real_card
#print axioms nonrealRootCount_eq_zero_iff
#print axioms nonrealRootCount_C_mul
#print axioms nonrealRootCount_reverse
#print axioms recipJensenPoly_eq_reverse_jensenPoly
#print axioms nonrealRootCount_recipJensen_eq_jensen
#print axioms multiset_filter_sum_le_of_disjoint
#print axioms nonrealRootCount_eq_two_mul_pos
#print axioms nonrealRootCount_le_of_coeff_tendsto

end ExactFlickerTheorem.RiemannHypothesis.Research.UnitDiskRoucheAndConjugateRootsPrelims
