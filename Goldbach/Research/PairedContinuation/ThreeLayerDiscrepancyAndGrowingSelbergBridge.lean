module

public import Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
public import Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ThreeLayerDiscrepancyAndGrowingSelbergBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

@[expose] public section

/-!
# `23-M4` — Three-Layer `O1` Discrepancy, Growing-`D(N)` Selberg `|λ_s| ≤ 1`, Reversed-Sum Split & Step-2 Bridge
Pure discrete `ℕ / ℤ / ℚ` constructive bridge (`LAW-4` & `LAW-5` clean):
1. `|centeredShellDiscrepancy N M| < 1`, exact 3-layer `O1` identity (`22-M2`), & triangle receiver (`Run 30 A1`);
2. Growing-`D(N)` Selberg `G(F)` subset monotonicity, universal `|selbergOptWeight F s| ≤ 1`, reversed-summation
   triple upper decomposition with union-mask grouping, `p ≤ y` support witness `{∅, {2}, {3}}`, & zero-credit
   `O2` triangle receiver (`Run 30 A2` + `Run 32 C`);
3. Exact `E ↦ E + 2` zero-persistence prime-divisibility & conservation stepping (`Run 31 C2`), plus Pillar-15 bundle.
-/

-- PRIVATE CONSTRUCTIVE HELPERS

private theorem shell_upper_eq' (N : ℕ) : (N + 1) ^ 2 - 1 = N ^ 2 + 2 * N := by
  have h : (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 := by ring
  rw [h, Nat.add_sub_cancel]
private theorem phiProd_pos' {s : Finset ℕ} (hs : ∀ p ∈ s, 2 ≤ p) : 0 < phiProd s :=
  Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_sub_of_add_le (hs p hp)))
private theorem selbergG_pos' {F : Finset (Finset ℕ)} (h0 : ∅ ∈ F) (hge2 : ∀ s ∈ F, ∀ p ∈ s, 2 ≤ p) : 0 < selbergG F :=
  Finset.sum_pos' (fun r hr => div_nonneg (by norm_num) (le_of_lt (phiProd_pos' (hge2 r hr)))) ⟨∅, h0, by simp [phiProd]⟩
private theorem prod_div_phiProd_eq_sum_inv_phiProd {s : Finset ℕ} (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, (p : ℚ)) / phiProd s = ∑ u ∈ s.powerset, (1 : ℚ) / phiProd u := by
  unfold phiProd; rw [← Finset.prod_div_distrib]
  have hfac : ∏ p ∈ s, (p : ℚ) / ((p - 1 : ℕ) : ℚ) = ∏ p ∈ s, ((1 : ℚ) + (1 : ℚ) / ((p - 1 : ℕ) : ℚ)) :=
    Finset.prod_congr rfl fun p hp => by
      have hp1 : 1 ≤ p := le_trans (by norm_num) (hs p hp)
      have hpm1 : ((p - 1 : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_sub_of_add_le (hs p hp))))
      rw [Nat.cast_sub hp1, Nat.cast_one] at hpm1 ⊢; field_simp [hpm1]; ring
  rw [hfac, Finset.prod_one_add]
  exact Finset.sum_congr rfl fun u _ => by rw [Finset.prod_div_distrib, Finset.prod_const_one]
private theorem triple_shell_div_sub_eq_ite {N a h : ℕ} (hN : 0 < N) (ha : 2 * N < a) (hh : 0 < h) :
    (N ^ 2 + 2 * N) / (a * h) - N ^ 2 / (a * h) =
      if (N ^ 2 + 2 * N) % a < 2 * N ∧ h ∣ ((N ^ 2 + 2 * N) / a) then 1 else 0 := by
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha
  rw [← divisible_Ioc_card_eq (N ^ 2) (N ^ 2 + 2 * N) (a * h) (Nat.le_add_right _ _) (Nat.mul_pos ha0 hh)]
  set S := (Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N)).filter (fun x => a * h ∣ x)
  have hmem_imp : ∀ x ∈ S, x = a * ((N ^ 2 + 2 * N) / a) ∧
      (N ^ 2 + 2 * N) % a < 2 * N ∧ h ∣ ((N ^ 2 + 2 * N) / a) := fun x hx => by
    obtain ⟨hxIoc, k, rfl⟩ := Finset.mem_filter.mp hx
    have hmul : a * (h * k) ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N) := by simpa [mul_assoc] using hxIoc
    have hm : h * k = (N ^ 2 + 2 * N) / a := (triple_unique_shell_address_of_gt_two_mul_N ha hmul hmul).2
    rw [hm] at hmul; exact ⟨by rw [mul_assoc, hm], (triple_shell_hit_iff_mod_lt hN ha).mp hmul, ⟨k, hm.symm⟩⟩
  split_ifs with hcond
  · have hSeq : S = {a * ((N ^ 2 + 2 * N) / a)} := by
      ext x; simp only [Finset.mem_singleton]
      refine ⟨fun hx => (hmem_imp x hx).1, fun hxe => ?_⟩
      subst hxe; obtain ⟨k, hk⟩ := hcond.2
      exact Finset.mem_filter.mpr ⟨(triple_shell_hit_iff_mod_lt hN ha).mpr hcond.1, ⟨k, by rw [hk, mul_assoc]⟩⟩
    rw [hSeq, Finset.card_singleton]
  · rw [Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hcond ⟨(hmem_imp x hx).2.1, (hmem_imp x hx).2.2⟩,
      Finset.card_empty]

-- SECTION 1: EXACT 3-LAYER `O1` DISCREPANCY & TRIANGLE RECEIVER (`Run 30 A1`)

/-- Exact single-layer signed shell count for a finite `(q, s)` pair family `P`. -/
def o1LayerCount (N : ℕ) (P : Finset (ℕ × Finset ℕ)) : ℚ :=
  ∑ qs ∈ P, (-1 : ℚ) ^ qs.2.card *
    (((((N + 1) ^ 2 - 1) / (qs.1 * ∏ p ∈ qs.2, p) : ℕ) : ℚ) - ((N ^ 2 / (qs.1 * ∏ p ∈ qs.2, p) : ℕ) : ℚ))
/-- Exact single-layer rational main term `∑ (-1)^{|s|} · 2N / (q ∏ s)`. -/
def o1LayerMean (N : ℕ) (P : Finset (ℕ × Finset ℕ)) : ℚ :=
  ∑ qs ∈ P, (-1 : ℚ) ^ qs.2.card * ((2 * N : ℚ) / ((qs.1 * ∏ p ∈ qs.2, p : ℕ) : ℚ))
/-- Exact single-layer centered discrepancy `∑ (-1)^{|s|} · centeredShellDiscrepancy N (q ∏ s)`. -/
def o1LayerDiscrepancy (N : ℕ) (P : Finset (ℕ × Finset ℕ)) : ℚ :=
  ∑ qs ∈ P, (-1 : ℚ) ^ qs.2.card * centeredShellDiscrepancy N (qs.1 * ∏ p ∈ qs.2, p)

/-- **Strict Unit Discrepancy Bound (`Run 30 A1`):** `|centeredShellDiscrepancy N M| < 1` for `0 < M`. -/
theorem centeredShellDiscrepancy_abs_lt_one {N M : ℕ} (hM : 0 < M) : |centeredShellDiscrepancy N M| < 1 := by
  unfold centeredShellDiscrepancy; have hMq : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have ha0 : (0 : ℚ) ≤ ((N ^ 2 % M : ℕ) : ℚ) / (M : ℚ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hMq)
  have hb0 : (0 : ℚ) ≤ ((((N + 1) ^ 2 - 1) % M : ℕ) : ℚ) / (M : ℚ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hMq)
  have ha1 : ((N ^ 2 % M : ℕ) : ℚ) / (M : ℚ) < 1 := (div_lt_one hMq).mpr (Nat.cast_lt.mpr (Nat.mod_lt (N ^ 2) hM))
  have hb1 : ((((N + 1) ^ 2 - 1) % M : ℕ) : ℚ) / (M : ℚ) < 1 :=
    (div_lt_one hMq).mpr (Nat.cast_lt.mpr (Nat.mod_lt ((N + 1) ^ 2 - 1) hM))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
private theorem o1LayerCount_sub_mean_eq_discrepancy (N : ℕ) (P : Finset (ℕ × Finset ℕ))
    (hpos : ∀ qs ∈ P, 0 < qs.1 * ∏ p ∈ qs.2, p) : o1LayerCount N P - o1LayerMean N P = o1LayerDiscrepancy N P := by
  unfold o1LayerCount o1LayerMean o1LayerDiscrepancy; rw [single_sum_dense_sparse_discrepancy_split P N hpos]
  have hnot : P.filter (fun qs => 2 * N < qs.1 * ∏ p ∈ qs.2, p) =
      P.filter (fun qs => ¬ qs.1 * ∏ p ∈ qs.2, p ≤ 2 * N) := Finset.filter_congr fun _ _ => not_le.symm
  rw [hnot, Finset.sum_filter_add_sum_filter_not]
/-- **Exact 3-Layer `O1` Discrepancy Identity (`Run 30 A1`):** connects `t = 0, 1, 2` to `22-M2`. -/
theorem threeLayer_O1_discrepancy_eq (N : ℕ) (P₀ P₁ P₂ : Finset (ℕ × Finset ℕ))
    (h₀ : ∀ qs ∈ P₀, 0 < qs.1 * ∏ p ∈ qs.2, p) (h₁ : ∀ qs ∈ P₁, 0 < qs.1 * ∏ p ∈ qs.2, p)
    (h₂ : ∀ qs ∈ P₂, 0 < qs.1 * ∏ p ∈ qs.2, p) :
    (o1LayerCount N P₀ - o1LayerCount N P₁ + o1LayerCount N P₂) -
      (o1LayerMean N P₀ - o1LayerMean N P₁ + o1LayerMean N P₂) =
      o1LayerDiscrepancy N P₀ - o1LayerDiscrepancy N P₁ + o1LayerDiscrepancy N P₂ := by
  linarith [o1LayerCount_sub_mean_eq_discrepancy N P₀ h₀,
    o1LayerCount_sub_mean_eq_discrepancy N P₁ h₁, o1LayerCount_sub_mean_eq_discrepancy N P₂ h₂]
/-- **3-Layer Triangle Prime-Existence Receiver (`Run 30 A1`):** routes `O1` triangle into `22-M4`. -/
theorem legendre_threeLayer_triangle_prime_exists {N D_true Q_res T : ℕ} {M_o1 E_0 E_1 E_2 : ℚ} (hN : 1 ≤ N)
    (hD : headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤ D_true + Q_res)
    (hT : T ≤ (headSurvivors N (Nat.sqrt N)).card) (hEq : (D_true : ℚ) - M_o1 = E_0 - E_1 + E_2)
    (hTri : |E_0| + |E_1| + |E_2| + (Q_res : ℚ) < (T : ℚ) - M_o1) : ∃ p ∈ shellIoc N, Nat.Prime p := by
  have hq : ((D_true + Q_res : ℕ) : ℚ) < (T : ℚ) := by
    rw [Nat.cast_add]; linarith [le_abs_self E_0, neg_le_abs E_1, le_abs_self E_2]
  exact legendre_zeroCredit_tripleResidual_prime_exists hN hD hT (Nat.cast_lt.mp hq)

-- SECTION 2: GROWING-`D(N)` SELBERG `|λ_s| ≤ 1`, MONOTONICITY, REVERSED SPLIT & `p ≤ y` GUARD

/-- **Growing-`D(N)` Monotonicity of `selbergG` (`Run 30 A2`):** enlarging `F` increases `G(F)` & decreases `G(F)⁻¹`. -/
theorem selberg_G_mono_of_subset {F₁ F₂ : Finset (Finset ℕ)}
    (hsub : F₁ ⊆ F₂) (hge2 : ∀ s ∈ F₂, ∀ p ∈ s, 2 ≤ p) (hG1 : 0 < selbergG F₁) :
    selbergG F₁ ≤ selbergG F₂ ∧ (selbergG F₂)⁻¹ ≤ (selbergG F₁)⁻¹ := by
  have hle : selbergG F₁ ≤ selbergG F₂ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun s hs _ => div_nonneg (by norm_num) (le_of_lt (phiProd_pos' (hge2 s hs)))
  exact ⟨hle, inv_anti₀ hG1 hle⟩
/-- **Universal Optimal Selberg Weight Bound (`Run 30 A2` + `Run 32 C L269`):** `|selbergOptWeight F s| ≤ 1`. -/
theorem selberg_optWeight_abs_le_one {F : Finset (Finset ℕ)} {s : Finset ℕ}
    (h0 : ∅ ∈ F) (hdown : ∀ t ∈ F, ∀ r ⊆ t, r ∈ F) (hge2 : ∀ t ∈ F, ∀ p ∈ t, 2 ≤ p)
    (hs : s ∈ F) : |selbergOptWeight F s| ≤ 1 := by
  set V := (F.filter (fun r => s ⊆ r)).image (fun r => r \ s)
  have hV_prop : ∀ v ∈ V, Disjoint s v ∧ s ∪ v ∈ F := fun v hv => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv; obtain ⟨hrF, hsr⟩ := Finset.mem_filter.mp hr
    exact ⟨Finset.disjoint_sdiff, by rwa [Finset.union_sdiff_of_subset hsr]⟩
  have hV_sum : ∑ r ∈ F.filter (fun r => s ⊆ r), (1 : ℚ) / phiProd (r \ s) = ∑ v ∈ V, (1 : ℚ) / phiProd v := by
    symm; refine Finset.sum_image fun r₁ hr₁ r₂ hr₂ heq => ?_
    rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2, heq,
      Finset.union_sdiff_of_subset (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2]
  have hprod_sum : ((∏ p ∈ s, (p : ℚ)) / phiProd s) * ∑ r ∈ F.filter (fun r => s ⊆ r), (1 : ℚ) / phiProd (r \ s) =
      ∑ x ∈ s.powerset ×ˢ V, (1 : ℚ) / phiProd (x.1 ∪ x.2) := by
    rw [prod_div_phiProd_eq_sum_inv_phiProd (hge2 s hs), hV_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun x hx => ?_; obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have hphi : phiProd (x.1 ∪ x.2) = phiProd x.1 * phiProd x.2 :=
      Finset.prod_union (Disjoint.mono_left (Finset.mem_powerset.mp hx1) (hV_prop x.2 hx2).1)
    rw [hphi, div_mul_div_comm, one_mul]
  have himg_sub : (s.powerset ×ˢ V).image (fun x => x.1 ∪ x.2) ⊆ F := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht; obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    exact hdown (s ∪ x.2) (hV_prop x.2 hx2).2 (x.1 ∪ x.2) (Finset.union_subset_union_left (Finset.mem_powerset.mp hx1))
  have hsum_img : ∑ t ∈ (s.powerset ×ˢ V).image (fun x => x.1 ∪ x.2), (1 : ℚ) / phiProd t =
      ∑ x ∈ s.powerset ×ˢ V, (1 : ℚ) / phiProd (x.1 ∪ x.2) := by
    refine Finset.sum_image fun x₁ hx₁ x₂ hx₂ heq => ?_
    have hrec : ∀ x ∈ s.powerset ×ˢ V, (x.1 ∪ x.2) ∩ s = x.1 ∧ (x.1 ∪ x.2) \ s = x.2 := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      have h1s : x.1 ⊆ s := Finset.mem_powerset.mp h1; have hdisj : Disjoint x.2 s := (hV_prop x.2 h2).1.symm
      exact ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1s, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.union_empty],
        by rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr h1s, Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hdisj]⟩
    have hr1 := hrec x₁ (Finset.mem_coe.mp hx₁); have hr2 := hrec x₂ (Finset.mem_coe.mp hx₂)
    have heq' : x₁.1 ∪ x₁.2 = x₂.1 ∪ x₂.2 := heq
    exact Prod.ext (by rw [← hr1.1, heq', hr2.1]) (by rw [← hr1.2, heq', hr2.2])
  have hleG : ((∏ p ∈ s, (p : ℚ)) / phiProd s) * ∑ r ∈ F.filter (fun r => s ⊆ r), (1 : ℚ) / phiProd (r \ s) ≤ selbergG F := by
    rw [hprod_sum, ← hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun t ht _ => div_nonneg (by norm_num) (le_of_lt (phiProd_pos' (hge2 t ht)))
  have hnn : 0 ≤ ((∏ p ∈ s, (p : ℚ)) / phiProd s) * ∑ r ∈ F.filter (fun r => s ⊆ r), (1 : ℚ) / phiProd (r \ s) := by
    rw [hprod_sum]; exact Finset.sum_nonneg fun x hx => div_nonneg (by norm_num)
      (le_of_lt (phiProd_pos' (hge2 (x.1 ∪ x.2) (himg_sub (Finset.mem_image_of_mem _ hx)))))
  have hGpos : 0 < selbergG F := selbergG_pos' h0 hge2
  have hrew : selbergOptWeight F s = (-1 : ℚ) ^ s.card * ((((∏ p ∈ s, (p : ℚ)) / phiProd s) *
      ∑ r ∈ F.filter (fun r => s ⊆ r), (1 : ℚ) / phiProd (r \ s)) / selbergG F) := by unfold selbergOptWeight; ring
  rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (div_nonneg hnn (le_of_lt hGpos))]
  exact (div_le_one hGpos).mpr hleG

/-- Count of triple products `a ∈ A` landing in `(N², N² + 2N]` with `P_y`-rough quotient `⌊(N² + 2N)/a⌋`. -/
def tripleRoughHitCount (N : ℕ) (A P_y : Finset ℕ) : ℕ :=
  (A.filter (fun a => (N ^ 2 + 2 * N) % a < 2 * N ∧ ∀ p ∈ P_y, ¬ p ∣ ((N ^ 2 + 2 * N) / a))).card
/-- Reciprocal sum `∑_{a ∈ A} 1 / a`. -/
def tripleRecipSum (A : Finset ℕ) : ℚ := ∑ a ∈ A, (1 : ℚ) / (a : ℚ)
/-- Union-mask support `{s₁ ∪ s₂ | s₁, s₂ ∈ F}` for grouped reversed Selberg summation. -/
def selbergUnionMasks (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := (F ×ˢ F).image (fun p => p.1 ∪ p.2)
/-- Grouped Selberg union-mask coefficient `c(U) = ∑_{s₁ ∪ s₂ = U} λ*(s₁) λ*(s₂)`. -/
def selbergUnionCoeff (F : Finset (Finset ℕ)) (U : Finset ℕ) : ℚ :=
  ∑ s₁ ∈ F, ∑ s₂ ∈ F, if s₁ ∪ s₂ = U then selbergOptWeight F s₁ * selbergOptWeight F s₂ else 0
/-- Shell hit count summed over `A` at combined modulus `a * ∏_{p ∈ U} p`. -/
def tripleUnionHitCount (N : ℕ) (A U : Finset ℕ) : ℚ :=
  ∑ a ∈ A, ((((N ^ 2 + 2 * N) / (a * ∏ p ∈ U, p) : ℕ) : ℚ) - ((N ^ 2 / (a * ∏ p ∈ U, p) : ℕ) : ℚ))
/-- Grouped reversed-summation remainder `∑_{U} c(U) (F_hit(U) - 2 N e₃ / ∏ U)`. -/
def reversedSelbergRemainder (N : ℕ) (A : Finset ℕ) (F : Finset (Finset ℕ)) : ℚ :=
  ∑ U ∈ selbergUnionMasks F, selbergUnionCoeff F U *
    (tripleUnionHitCount N A U - (2 * (N : ℚ)) * tripleRecipSum A / ∏ p ∈ U, (p : ℚ))
/-- Grouped absolute triangle majorant `∑_{U} |c(U)| |F_hit(U) - 2 N e₃ / ∏ U|`. -/
def reversedSelbergGroupedAbs (N : ℕ) (A : Finset ℕ) (F : Finset (Finset ℕ)) : ℚ :=
  ∑ U ∈ selbergUnionMasks F, |selbergUnionCoeff F U| *
    |tripleUnionHitCount N A U - (2 * (N : ℚ)) * tripleRecipSum A / ∏ p ∈ U, (p : ℚ)|

private theorem sum_selbergUnionCoeff_mul (F : Finset (Finset ℕ)) (g : Finset ℕ → ℚ) :
    ∑ U ∈ selbergUnionMasks F, selbergUnionCoeff F U * g U =
      ∑ s₁ ∈ F, ∑ s₂ ∈ F, selbergOptWeight F s₁ * selbergOptWeight F s₂ * g (s₁ ∪ s₂) := by
  unfold selbergUnionCoeff
  have h1 : ∑ U ∈ selbergUnionMasks F,
      (∑ s₁ ∈ F, ∑ s₂ ∈ F, if s₁ ∪ s₂ = U then selbergOptWeight F s₁ * selbergOptWeight F s₂ else 0) * g U =
      ∑ s₁ ∈ F, ∑ s₂ ∈ F, ∑ U ∈ selbergUnionMasks F,
        if U = s₁ ∪ s₂ then selbergOptWeight F s₁ * selbergOptWeight F s₂ * g U else 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : s₁ ∪ s₂ = U
    · subst hU; simp
    · simp [hU, Ne.symm hU]
  rw [h1]; refine Finset.sum_congr rfl fun s₁ hs₁ => Finset.sum_congr rfl fun s₂ hs₂ => ?_
  have hmem : s₁ ∪ s₂ ∈ selbergUnionMasks F := Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_product.mpr ⟨hs₁, hs₂⟩, rfl⟩
  simp [hmem]
private theorem reversed_selberg_B3_le_union_sum {N : ℕ} (A P_y : Finset ℕ) (F : Finset (Finset ℕ))
    (hN : 0 < N) (hA : ∀ a ∈ A, 2 * N < a) (hPy : ∀ p ∈ P_y, Nat.Prime p)
    (h0 : ∅ ∈ F) (hFsub : ∀ s ∈ F, s ⊆ P_y) (hlam1 : selbergOptWeight F ∅ = 1) :
    (tripleRoughHitCount N A P_y : ℚ) ≤
      ∑ U ∈ selbergUnionMasks F, selbergUnionCoeff F U * tripleUnionHitCount N A U := by
  let lam0 : Finset ℕ → ℚ := fun s => if s ∈ F then selbergOptWeight F s else 0
  have hlam0 : lam0 ∅ = 1 := by simp [lam0, h0, hlam1]
  have hF_pow : F ⊆ P_y.powerset := fun s hs => Finset.mem_powerset.mpr (hFsub s hs)
  have hcard : (tripleRoughHitCount N A P_y : ℚ) =
      ∑ a ∈ A, (if (N ^ 2 + 2 * N) % a < 2 * N then (1 : ℚ) else 0) *
        (if ∀ p ∈ P_y, ¬ p ∣ ((N ^ 2 + 2 * N) / a) then (1 : ℚ) else 0) := by
    unfold tripleRoughHitCount; rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases h1 : (N ^ 2 + 2 * N) % a < 2 * N <;> by_cases h2 : ∀ p ∈ P_y, ¬ p ∣ ((N ^ 2 + 2 * N) / a) <;> simp [h1, h2]
  have hstep : ∀ a ∈ A, (if (N ^ 2 + 2 * N) % a < 2 * N then (1 : ℚ) else 0) *
        (if ∀ p ∈ P_y, ¬ p ∣ ((N ^ 2 + 2 * N) / a) then (1 : ℚ) else 0) ≤
      ∑ s₁ ∈ F, ∑ s₂ ∈ F, selbergOptWeight F s₁ * selbergOptWeight F s₂ *
        (((((N ^ 2 + 2 * N) / (a * ∏ p ∈ s₁ ∪ s₂, p) : ℕ) : ℚ) - ((N ^ 2 / (a * ∏ p ∈ s₁ ∪ s₂, p) : ℕ) : ℚ))) := fun a ha => by
    have hsel := mul_le_mul_of_nonneg_left (selbergSq_indicator_le P_y lam0 hlam0 ((N ^ 2 + 2 * N) / a))
      (by split_ifs <;> norm_num : (0 : ℚ) ≤ if (N ^ 2 + 2 * N) % a < 2 * N then (1 : ℚ) else 0)
    rw [selbergSq_sum_sq_eq_union P_y hPy lam0 ((N ^ 2 + 2 * N) / a)] at hsel
    have hres : ∑ s₁ ∈ P_y.powerset, ∑ s₂ ∈ P_y.powerset,
        lam0 s₁ * lam0 s₂ * (if (∏ p ∈ s₁ ∪ s₂, p) ∣ ((N ^ 2 + 2 * N) / a) then (1 : ℚ) else 0) =
        ∑ s₁ ∈ F, ∑ s₂ ∈ F, selbergOptWeight F s₁ * selbergOptWeight F s₂ *
          (if (∏ p ∈ s₁ ∪ s₂, p) ∣ ((N ^ 2 + 2 * N) / a) then (1 : ℚ) else 0) := by
      rw [← Finset.sum_subset hF_pow (fun s₁ _ hs₁ => Finset.sum_eq_zero fun _ _ => by simp [lam0, hs₁])]
      refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
      rw [← Finset.sum_subset hF_pow (fun s₂ _ hs₂ => by simp [lam0, hs₂])]
      exact Finset.sum_congr rfl fun s₂ hs₂ => by simp [lam0, hs₁, hs₂]
    rw [hres, Finset.mul_sum] at hsel; refine le_trans hsel (le_of_eq (Finset.sum_congr rfl fun s₁ hs₁ => ?_))
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
    have hhpos : 0 < ∏ p ∈ s₁ ∪ s₂, p := Finset.prod_pos fun p hp =>
      (hPy p ((Finset.mem_union.mp hp).elim (fun h => hFsub s₁ hs₁ h) (fun h => hFsub s₂ hs₂ h))).pos
    have hdivq : ((((N ^ 2 + 2 * N) / (a * ∏ p ∈ s₁ ∪ s₂, p) : ℕ) : ℚ) - ((N ^ 2 / (a * ∏ p ∈ s₁ ∪ s₂, p) : ℕ) : ℚ)) =
        if (N ^ 2 + 2 * N) % a < 2 * N ∧ (∏ p ∈ s₁ ∪ s₂, p) ∣ ((N ^ 2 + 2 * N) / a) then 1 else 0 := by
      rw [← Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right (N ^ 2) (2 * N))),
        triple_shell_div_sub_eq_ite hN (hA a ha) hhpos]; split_ifs <;> norm_num
    rw [hdivq]; by_cases h1 : (N ^ 2 + 2 * N) % a < 2 * N <;>
      by_cases h2 : (∏ p ∈ s₁ ∪ s₂, p) ∣ ((N ^ 2 + 2 * N) / a) <;> simp [h1, h2]
  calc (tripleRoughHitCount N A P_y : ℚ)
      ≤ ∑ a ∈ A, ∑ s₁ ∈ F, ∑ s₂ ∈ F, selbergOptWeight F s₁ * selbergOptWeight F s₂ *
          (((((N ^ 2 + 2 * N) / (a * ∏ p ∈ s₁ ∪ s₂, p) : ℕ) : ℚ) - ((N ^ 2 / (a * ∏ p ∈ s₁ ∪ s₂, p) : ℕ) : ℚ))) :=
        hcard ▸ Finset.sum_le_sum hstep
    _ = ∑ s₁ ∈ F, ∑ s₂ ∈ F, selbergOptWeight F s₁ * selbergOptWeight F s₂ * tripleUnionHitCount N A (s₁ ∪ s₂) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum]; rfl
    _ = ∑ U ∈ selbergUnionMasks F, selbergUnionCoeff F U * tripleUnionHitCount N A U :=
        (sum_selbergUnionCoeff_mul F (tripleUnionHitCount N A)).symm
private theorem reversed_selberg_groupedAbs_le {N : ℕ} (A P_y : Finset ℕ) (F : Finset (Finset ℕ))
    (hA : ∀ a ∈ A, 2 * N < a) (hPy : ∀ p ∈ P_y, Nat.Prime p) (hFsub : ∀ s ∈ F, s ⊆ P_y) :
    reversedSelbergGroupedAbs N A F ≤ (A.card : ℚ) * (∑ s ∈ F, |selbergOptWeight F s|) ^ 2 := by
  have hU_pr : ∀ U ∈ selbergUnionMasks F, ∀ p ∈ U, Nat.Prime p := fun U hU p hp => by
    obtain ⟨⟨s₁, s₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hU; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    exact (Finset.mem_union.mp hp).elim (fun h => hPy p (hFsub s₁ h1 h)) (fun h => hPy p (hFsub s₂ h2 h))
  have hdisc_bound : ∀ U ∈ selbergUnionMasks F,
      |tripleUnionHitCount N A U - (2 * (N : ℚ)) * tripleRecipSum A / ∏ p ∈ U, (p : ℚ)| ≤ (A.card : ℚ) := fun U hU => by
    have hUpos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp => (hU_pr U hU p hp).pos
    have hsum_eq : tripleUnionHitCount N A U - (2 * (N : ℚ)) * tripleRecipSum A / ∏ p ∈ U, (p : ℚ) =
        ∑ a ∈ A, centeredShellDiscrepancy N (a * ∏ p ∈ U, p) := by
      unfold tripleUnionHitCount tripleRecipSum; rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hMpos : 0 < a * ∏ p ∈ U, p := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) (hA a ha)) hUpos
      have h1 := o1LayerCount_sub_mean_eq_discrepancy N {(a * ∏ p ∈ U, p, ∅)} (by simpa using hMpos)
      simp only [o1LayerCount, o1LayerMean, o1LayerDiscrepancy, Finset.sum_singleton,
        Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, mul_one, shell_upper_eq'] at h1
      rw [← h1, Nat.cast_mul, Nat.cast_prod]; ring
    rw [hsum_eq]
    calc |∑ a ∈ A, centeredShellDiscrepancy N (a * ∏ p ∈ U, p)|
        ≤ ∑ a ∈ A, |centeredShellDiscrepancy N (a * ∏ p ∈ U, p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ A, (1 : ℚ) := Finset.sum_le_sum fun a ha =>
          le_of_lt (centeredShellDiscrepancy_abs_lt_one (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) (hA a ha)) hUpos))
      _ = (A.card : ℚ) := by simp
  have hcoeff_sum : ∑ U ∈ selbergUnionMasks F, |selbergUnionCoeff F U| ≤ (∑ s ∈ F, |selbergOptWeight F s|) ^ 2 := by
    calc ∑ U ∈ selbergUnionMasks F, |selbergUnionCoeff F U|
        ≤ ∑ U ∈ selbergUnionMasks F, ∑ s₁ ∈ F, ∑ s₂ ∈ F,
            if U = s₁ ∪ s₂ then |selbergOptWeight F s₁| * |selbergOptWeight F s₂| else 0 :=
          Finset.sum_le_sum fun U _ => le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s₁ _ =>
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s₂ _ => by
              by_cases hU : s₁ ∪ s₂ = U
              · subst hU; simp [abs_mul]
              · simp [hU, Ne.symm hU]))
      _ = ∑ s₁ ∈ F, ∑ s₂ ∈ F, ∑ U ∈ selbergUnionMasks F,
            if U = s₁ ∪ s₂ then |selbergOptWeight F s₁| * |selbergOptWeight F s₂| else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s₁ ∈ F, ∑ s₂ ∈ F, |selbergOptWeight F s₁| * |selbergOptWeight F s₂| :=
          Finset.sum_congr rfl fun s₁ hs₁ => Finset.sum_congr rfl fun s₂ hs₂ => by
            have hmem : s₁ ∪ s₂ ∈ selbergUnionMasks F := Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_product.mpr ⟨hs₁, hs₂⟩, rfl⟩
            simp [hmem]
      _ = (∑ s ∈ F, |selbergOptWeight F s|) ^ 2 := by rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  unfold reversedSelbergGroupedAbs
  calc ∑ U ∈ selbergUnionMasks F, |selbergUnionCoeff F U| * |tripleUnionHitCount N A U - (2 * (N : ℚ)) * tripleRecipSum A / ∏ p ∈ U, (p : ℚ)|
      ≤ ∑ U ∈ selbergUnionMasks F, |selbergUnionCoeff F U| * (A.card : ℚ) :=
        Finset.sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (hdisc_bound U hU) (abs_nonneg _)
    _ = (A.card : ℚ) * ∑ U ∈ selbergUnionMasks F, |selbergUnionCoeff F U| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ (A.card : ℚ) * (∑ s ∈ F, |selbergOptWeight F s|) ^ 2 := mul_le_mul_of_nonneg_left hcoeff_sum (Nat.cast_nonneg _)

/-- **Reversed-Summation Selberg Triple Upper Decomposition (`Run 32 C L273`):** main term `2 N e₃ / G(F)`,
    union-mask remainder `R_rev`, triangle bound `B_grouped`, and `|A| · (∑ |λ*|)²`. -/
theorem reversed_selberg_triple_upper_decomposition {N Q : ℕ} (A P_y : Finset ℕ) (F : Finset (Finset ℕ))
    (hN : 0 < N) (hA : ∀ a ∈ A, 2 * N < a) (hPy : ∀ p ∈ P_y, Nat.Prime p) (h0 : ∅ ∈ F)
    (hdown : ∀ s ∈ F, ∀ r ⊆ s, r ∈ F) (hFsub : ∀ s ∈ F, s ⊆ P_y) (hQ : Q ≤ tripleRoughHitCount N A P_y) :
    (Q : ℚ) ≤ (tripleRoughHitCount N A P_y : ℚ) ∧
    (tripleRoughHitCount N A P_y : ℚ) ≤ (2 * (N : ℚ)) * tripleRecipSum A / selbergG F + reversedSelbergRemainder N A F ∧
    |reversedSelbergRemainder N A F| ≤ reversedSelbergGroupedAbs N A F ∧
    reversedSelbergGroupedAbs N A F ≤ (A.card : ℚ) * (∑ s ∈ F, |selbergOptWeight F s|) ^ 2 := by
  have hopt := selberg_optimal_weight_with_euler_ratio F h0 hdown fun s hs p hp => (hPy p (hFsub s hs hp)).two_le
  have hmain : ∑ U ∈ selbergUnionMasks F, selbergUnionCoeff F U * ((2 * (N : ℚ)) * tripleRecipSum A / ∏ p ∈ U, (p : ℚ)) =
      (2 * (N : ℚ)) * tripleRecipSum A / selbergG F := by
    have hfac : ∑ U ∈ selbergUnionMasks F, selbergUnionCoeff F U * ((2 * (N : ℚ)) * tripleRecipSum A / ∏ p ∈ U, (p : ℚ)) =
        (2 * (N : ℚ)) * tripleRecipSum A * ∑ U ∈ selbergUnionMasks F, selbergUnionCoeff F U * ((1 : ℚ) / ∏ p ∈ U, (p : ℚ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac, sum_selbergUnionCoeff_mul F (fun U => (1 : ℚ) / ∏ p ∈ U, (p : ℚ))]
    have hqform : ∑ s₁ ∈ F, ∑ s₂ ∈ F, selbergOptWeight F s₁ * selbergOptWeight F s₂ * ((1 : ℚ) / ∏ p ∈ s₁ ∪ s₂, (p : ℚ)) =
        selbergQuadForm F (selbergOptWeight F) := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hqform, hopt.2.1]; ring
  have hsplit : ∑ U ∈ selbergUnionMasks F, selbergUnionCoeff F U * tripleUnionHitCount N A U =
      (2 * (N : ℚ)) * tripleRecipSum A / selbergG F + reversedSelbergRemainder N A F := by
    unfold reversedSelbergRemainder; rw [← hmain, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have htri : |reversedSelbergRemainder N A F| ≤ reversedSelbergGroupedAbs N A F :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _))
  exact ⟨Nat.cast_le.mpr hQ, hsplit ▸ reversed_selberg_B3_le_union_sum A P_y F hN hA hPy h0 hFsub hopt.1,
    htri, reversed_selberg_groupedAbs_le A P_y F hA hPy hFsub⟩
/-- **`p ≤ y` Support Guard Witness (`Run 32 C L275`):** `F = {∅, {2}, {3}}` (`y = 2, D = 3, m = 3`). -/
theorem selberg_support_le_y_required_witness :
    selbergG ({∅, {2}, {3}} : Finset (Finset ℕ)) = 5 / 2 ∧
    selbergOptWeight ({∅, {2}, {3}} : Finset (Finset ℕ)) {3} = -(3 / 5) ∧
    (1 + selbergOptWeight ({∅, {2}, {3}} : Finset (Finset ℕ)) {3}) ^ 2 = 4 / 25 ∧ (4 / 25 : ℚ) < 1 := by
  have h23 : ({2} : Finset ℕ) ≠ {3} := fun h => absurd (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self 2)) (by norm_num)
  have h0_notin : (∅ : Finset ℕ) ∉ ({{2}, {3}} : Finset (Finset ℕ)) := by simp [(Finset.singleton_ne_empty 2).symm, (Finset.singleton_ne_empty 3).symm]
  have h2_notin : ({2} : Finset ℕ) ∉ ({{3}} : Finset (Finset ℕ)) := by simp [h23]
  have hG : selbergG ({∅, {2}, {3}} : Finset (Finset ℕ)) = 5 / 2 := by
    unfold selbergG; rw [Finset.sum_insert h0_notin, Finset.sum_insert h2_notin, Finset.sum_singleton]
    simp only [phiProd, Finset.prod_empty, Finset.prod_singleton]; norm_num
  have h3_nsub_0 : ¬ ({3} : Finset ℕ) ⊆ ∅ := fun h => Finset.notMem_empty 3 (h (Finset.mem_singleton_self 3))
  have h3_nsub_2 : ¬ ({3} : Finset ℕ) ⊆ {2} := fun h => absurd (Finset.mem_singleton.mp (h (Finset.mem_singleton_self 3))) (by norm_num)
  have hfilt : ({∅, {2}, {3}} : Finset (Finset ℕ)).filter (fun r => {3} ⊆ r) = {{3}} := by
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp only [h3_nsub_0, h3_nsub_2, Finset.Subset.refl, ↓reduceIte]
  have hlam : selbergOptWeight ({∅, {2}, {3}} : Finset (Finset ℕ)) {3} = -(3 / 5) := by
    unfold selbergOptWeight; rw [hG, hfilt, Finset.sum_singleton, Finset.sdiff_self]
    simp only [phiProd, Finset.card_singleton, Finset.prod_singleton, Finset.prod_empty]; norm_num
  exact ⟨hG, hlam, by rw [hlam]; norm_num, by norm_num⟩
/-- **Zero-Credit Growing-Selberg Triangle Receiver (`Run 30 A2` + `Run 32 C`):** routes `O2` into `22-M4`. -/
theorem selberg_O2_zeroCredit_triangle_prime_exists {N D_true Q_res T : ℕ} {M_sel R_dense R_sparse : ℚ} (hN : 1 ≤ N)
    (hD : headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤ D_true + Q_res) (hT : T ≤ (headSurvivors N (Nat.sqrt N)).card)
    (hUpp : (D_true : ℚ) + (Q_res : ℚ) ≤ M_sel + R_dense + R_sparse) (hMargin : M_sel + |R_dense| + |R_sparse| < (T : ℚ)) :
    ∃ p ∈ shellIoc N, Nat.Prime p := by
  have hq : ((D_true + Q_res : ℕ) : ℚ) < (T : ℚ) := by rw [Nat.cast_add]; linarith [le_abs_self R_dense, le_abs_self R_sparse]
  exact legendre_zeroCredit_tripleResidual_prime_exists hN hD hT (Nat.cast_lt.mp hq)

-- SECTION 3: EXACT `E ↦ E + 2` ZERO-PERSISTENCE STEPPING (`Run 31 C2`) & PILLAR-15 BUNDLE

/-- **Zero-Persistence of Odd Primes Under `+2` Shift (`Run 31 C2`):** no prime `p > 2` divides both `u` and `u + 2`. -/
theorem odd_prime_zero_persistence_step_two {p u : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) : ¬ (p ∣ u ∧ p ∣ u + 2) := by
  have _ := hp; rintro ⟨hu, hu2⟩; exact not_lt_of_ge (Nat.le_of_dvd (by norm_num) ((Nat.dvd_add_right hu).mp hu2)) hp2
private theorem card_subset_split (A B C : Finset ℕ) (hA : A ⊆ B) :
    A.card = ((B ∩ C).filter (fun p => p ∈ A)).card + (A \ C).card := by
  have hsp := (Finset.card_filter_add_card_filter_not (s := A) (fun p => p ∈ C)).symm
  have h1 : A.filter (fun p => p ∈ C) = (B ∩ C).filter (fun p => p ∈ A) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨ha, hc⟩ => ⟨⟨hA ha, hc⟩, ha⟩, fun ⟨⟨_, hc⟩, ha⟩ => ⟨ha, hc⟩⟩
  have h2 : A.filter (fun p => p ∉ C) = A \ C := by ext p; simp [Finset.mem_sdiff]
  rw [h1, h2] at hsp; exact hsp
private theorem card_filter_split (S A B : Finset ℕ) :
    (S.filter (fun p => p ∈ A)).card =
      (S.filter (fun p => p ∈ A ∧ p ∈ B)).card + (S.filter (fun p => p ∈ A ∧ p ∉ B)).card := by
  have hsp := (Finset.card_filter_add_card_filter_not (s := S.filter (fun p => p ∈ A)) (fun p => p ∈ B)).symm
  have h1 : (S.filter (fun p => p ∈ A)).filter (fun p => p ∈ B) = S.filter (fun p => p ∈ A ∧ p ∈ B) := by ext p; simp only [Finset.mem_filter]; tauto
  have h2 : (S.filter (fun p => p ∈ A)).filter (fun p => p ∉ B) = S.filter (fun p => p ∈ A ∧ p ∉ B) := by ext p; simp only [Finset.mem_filter]; tauto
  rw [h1, h2] at hsp; exact hsp
/-- **Exact `E ↦ E + 2` Zero-Persistence Conservation (`Run 31 C2`):** `ΔW = (Rel - Blk) + (Ent - Ext)`. -/
theorem goldbach_stepTwo_zeroPersistence_conservation
    (P_curr P_next W_curr W_next : Finset ℕ) (hW1 : W_curr ⊆ P_curr) (hW2 : W_next ⊆ P_next) :
    (W_next.card : ℤ) - (W_curr.card : ℤ) =
      (((P_curr ∩ P_next).filter (fun p => p ∉ W_curr ∧ p ∈ W_next)).card : ℤ) -
      (((P_curr ∩ P_next).filter (fun p => p ∈ W_curr ∧ p ∉ W_next)).card : ℤ) +
      (((W_next \ P_curr).card : ℤ) - ((W_curr \ P_next).card : ℤ)) := by
  set Shared := P_curr ∩ P_next
  have hN1 : W_next.card = (Shared.filter (fun p => p ∈ W_next)).card + (W_next \ P_curr).card := by
    simpa [Shared, Finset.inter_comm] using card_subset_split W_next P_next P_curr hW2
  have hC1 : W_curr.card = (Shared.filter (fun p => p ∈ W_curr)).card + (W_curr \ P_next).card :=
    card_subset_split W_curr P_curr P_next hW1
  have hN2 : (Shared.filter (fun p => p ∈ W_next)).card =
      (Shared.filter (fun p => p ∈ W_curr ∧ p ∈ W_next)).card + (Shared.filter (fun p => p ∉ W_curr ∧ p ∈ W_next)).card := by
    have hs := card_filter_split Shared W_next W_curr
    have e1 : Shared.filter (fun p => p ∈ W_next ∧ p ∈ W_curr) = Shared.filter (fun p => p ∈ W_curr ∧ p ∈ W_next) := by
      ext p; simp only [Finset.mem_filter]; tauto
    have e2 : Shared.filter (fun p => p ∈ W_next ∧ p ∉ W_curr) = Shared.filter (fun p => p ∉ W_curr ∧ p ∈ W_next) := by
      ext p; simp only [Finset.mem_filter]; tauto
    rw [e1, e2] at hs; exact hs
  have hC2 := card_filter_split Shared W_curr W_next
  have hNz : (W_next.card : ℤ) = ((Shared.filter (fun p => p ∈ W_curr ∧ p ∈ W_next)).card : ℤ) +
      ((Shared.filter (fun p => p ∉ W_curr ∧ p ∈ W_next)).card : ℤ) + ((W_next \ P_curr).card : ℤ) := by exact_mod_cast (hN2 ▸ hN1)
  have hCz : (W_curr.card : ℤ) = ((Shared.filter (fun p => p ∈ W_curr ∧ p ∈ W_next)).card : ℤ) +
      ((Shared.filter (fun p => p ∈ W_curr ∧ p ∉ W_next)).card : ℤ) + ((W_curr \ P_next).card : ℤ) := by exact_mod_cast (hC2 ▸ hC1)
  linarith

/-- Compact Pillar-15 export bundle (`def`, not `abbrev`, for Capstone `.olean` budget). -/
def Pillar15ThreeLayerAndGrowingSelbergBundle : Prop :=
  (∀ {N M : ℕ}, 0 < M → |centeredShellDiscrepancy N M| < 1) ∧
  (∀ (N : ℕ) (P₀ P₁ P₂ : Finset (ℕ × Finset ℕ)), (∀ qs ∈ P₀, 0 < qs.1 * ∏ p ∈ qs.2, p) →
      (∀ qs ∈ P₁, 0 < qs.1 * ∏ p ∈ qs.2, p) → (∀ qs ∈ P₂, 0 < qs.1 * ∏ p ∈ qs.2, p) →
      (o1LayerCount N P₀ - o1LayerCount N P₁ + o1LayerCount N P₂) - (o1LayerMean N P₀ - o1LayerMean N P₁ + o1LayerMean N P₂) =
        o1LayerDiscrepancy N P₀ - o1LayerDiscrepancy N P₁ + o1LayerDiscrepancy N P₂) ∧
  (∀ {N D_true Q_res T : ℕ} {M_o1 E_0 E_1 E_2 : ℚ}, 1 ≤ N → headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤ D_true + Q_res →
      T ≤ (headSurvivors N (Nat.sqrt N)).card → (D_true : ℚ) - M_o1 = E_0 - E_1 + E_2 →
      |E_0| + |E_1| + |E_2| + (Q_res : ℚ) < (T : ℚ) - M_o1 → ∃ p ∈ shellIoc N, Nat.Prime p) ∧
  (∀ {F₁ F₂ : Finset (Finset ℕ)}, F₁ ⊆ F₂ → (∀ s ∈ F₂, ∀ p ∈ s, 2 ≤ p) → 0 < selbergG F₁ →
      selbergG F₁ ≤ selbergG F₂ ∧ (selbergG F₂)⁻¹ ≤ (selbergG F₁)⁻¹) ∧
  (∀ {F : Finset (Finset ℕ)} {s : Finset ℕ}, ∅ ∈ F → (∀ t ∈ F, ∀ r ⊆ t, r ∈ F) → (∀ t ∈ F, ∀ p ∈ t, 2 ≤ p) → s ∈ F → |selbergOptWeight F s| ≤ 1) ∧
  (∀ {N Q : ℕ} (A P_y : Finset ℕ) (F : Finset (Finset ℕ)), 0 < N → (∀ a ∈ A, 2 * N < a) → (∀ p ∈ P_y, Nat.Prime p) →
      ∅ ∈ F → (∀ s ∈ F, ∀ r ⊆ s, r ∈ F) → (∀ s ∈ F, s ⊆ P_y) → Q ≤ tripleRoughHitCount N A P_y →
      (Q : ℚ) ≤ (tripleRoughHitCount N A P_y : ℚ) ∧
      (tripleRoughHitCount N A P_y : ℚ) ≤ (2 * (N : ℚ)) * tripleRecipSum A / selbergG F + reversedSelbergRemainder N A F ∧
      |reversedSelbergRemainder N A F| ≤ reversedSelbergGroupedAbs N A F ∧
      reversedSelbergGroupedAbs N A F ≤ (A.card : ℚ) * (∑ s ∈ F, |selbergOptWeight F s|) ^ 2) ∧
  (selbergG ({∅, {2}, {3}} : Finset (Finset ℕ)) = 5 / 2 ∧ selbergOptWeight ({∅, {2}, {3}} : Finset (Finset ℕ)) {3} = -(3 / 5) ∧
      (1 + selbergOptWeight ({∅, {2}, {3}} : Finset (Finset ℕ)) {3}) ^ 2 = 4 / 25 ∧ (4 / 25 : ℚ) < 1) ∧
  (∀ {N D_true Q_res T : ℕ} {M_sel R_dense R_sparse : ℚ}, 1 ≤ N → headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤ D_true + Q_res →
      T ≤ (headSurvivors N (Nat.sqrt N)).card → (D_true : ℚ) + (Q_res : ℚ) ≤ M_sel + R_dense + R_sparse →
      M_sel + |R_dense| + |R_sparse| < (T : ℚ) → ∃ p ∈ shellIoc N, Nat.Prime p) ∧
  (∀ {p u : ℕ}, Nat.Prime p → 2 < p → ¬ (p ∣ u ∧ p ∣ u + 2)) ∧
  (∀ (P_curr P_next W_curr W_next : Finset ℕ), W_curr ⊆ P_curr → W_next ⊆ P_next →
      (W_next.card : ℤ) - (W_curr.card : ℤ) = (((P_curr ∩ P_next).filter (fun p => p ∉ W_curr ∧ p ∈ W_next)).card : ℤ) -
        (((P_curr ∩ P_next).filter (fun p => p ∈ W_curr ∧ p ∉ W_next)).card : ℤ) + (((W_next \ P_curr).card : ℤ) - ((W_curr \ P_next).card : ℤ)))
/-- Unconditional proof of `Pillar15ThreeLayerAndGrowingSelbergBundle`. -/
theorem pillar15ThreeLayerAndGrowingSelbergBundle_holds : Pillar15ThreeLayerAndGrowingSelbergBundle :=
  ⟨centeredShellDiscrepancy_abs_lt_one, threeLayer_O1_discrepancy_eq, legendre_threeLayer_triangle_prime_exists,
   selberg_G_mono_of_subset, selberg_optWeight_abs_le_one, reversed_selberg_triple_upper_decomposition,
   selberg_support_le_y_required_witness, selberg_O2_zeroCredit_triangle_prime_exists,
   odd_prime_zero_persistence_step_two, goldbach_stepTwo_zeroPersistence_conservation⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ThreeLayerDiscrepancyAndGrowingSelbergBridge
