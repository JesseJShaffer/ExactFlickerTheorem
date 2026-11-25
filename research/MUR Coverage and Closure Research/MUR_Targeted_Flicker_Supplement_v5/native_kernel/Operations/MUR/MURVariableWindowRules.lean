module

public import Operations.MUR.MURmaxWindowRules
public import Operations.OMC.O_5iBER_Topology_Extension

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.MUR.MURVariableWindowRules

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- **Decoupled `(L_up d, L_low)` Cofactor Screen (`Step253a` / `SR-01`):** -/
structure DecoupledMURVariableWindow (M a b_hi : ℕ) where
  L_up : ℕ → Finset ℕ
  L_low : Finset ℕ
  ha_pos : 1 ≤ a
  hab : a ≤ b_hi
  h_sub_half : 2 * b_hi < M
  h_up_valid : ∀ d : ℕ, ∀ ℓ ∈ L_up d, Nat.Prime ℓ ∧ 3 ≤ ℓ ∧ ℓ < d
  h_low_valid : ∀ ℓ ∈ L_low, Nat.Prime ℓ ∧ 3 ≤ ℓ ∧ ℓ < M - b_hi

/-- Constructive integer ceiling division `⌈a / b⌉ = (a + b - 1) / b` (`0` for `b = 0`, `0` `ℝ`!). -/
def ceilDivExec (a b : ℕ) : ℕ := (a + b - 1) / b

/-- **`R011` Pairwise-Disjoint Owner-Label Matching & Local Matched-Overlap Certificate `B_W(M) ∈ ℤ` (`Window-Selection` §6 / §9):** -/
def IsDisjointLabelMatching (J : Finset ℕ) (M_pairs : Finset (ℕ × ℕ)) : Prop :=
  (∀ uv ∈ M_pairs, uv.1 ∈ J ∧ uv.2 ∈ J ∧ uv.1 ≠ uv.2) ∧
  (∀ u ∈ M_pairs, ∀ v ∈ M_pairs, u ≠ v →
    u.1 ≠ v.1 ∧ u.1 ≠ v.2 ∧ u.2 ≠ v.1 ∧ u.2 ≠ v.2)

def matchedWindowCertificateInt
    (W J : Finset ℕ) (A : ℕ → Finset ℕ) (M_pairs : Finset (ℕ × ℕ)) : ℤ :=
  (W.card : ℤ) -
    (∑ i ∈ J, ((W ∩ A i).card : ℤ)) +
    (∑ uv ∈ M_pairs, ((W ∩ A uv.1 ∩ A uv.2).card : ℤ))

/-- **`R16A` Prefix-Wave Quotient-Cell Union-Bound Reserve `b_0(M, s, Q_lat, N_cell)` (`Window-Selection` §21):** -/
def waveCellLaterPrimeReserve (M s : ℕ) (Q_lat : Finset ℕ) (N_cell : ℕ → ℕ) : ℕ :=
  let W_s := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s
  ∑ r ∈ OMC.OMCsubgroupDefinitions.omcBilateralRadiusCoset W_s M,
    (N_cell r - ∑ q ∈ Q_lat, OMC.OMCsubgroupDefinitions.pairedRayClassCount q (2 * M) * ceilDivExec (N_cell r) q)

/-- **Base-Safe Zero-Fiber Sources, Fresh-Tail Blocked Set, First Moment & Multiplicity-Two Overlap (`Class 20`):** -/
noncomputable def baseSafeLowerSources (M N : ℕ) : Finset ℕ :=
  MURmaxWindowRules.murLowerPrimeSources M \
    (((MURmaxWindowRules.murActiveZeroStages M).filter (· ≤ N)).biUnion
      (MURmaxWindowRules.murUpperZeroFiber M))

noncomputable def freshTailActiveStages (M N : ℕ) : Finset ℕ :=
  (MURmaxWindowRules.murActiveZeroStages M).filter (N < ·)

noncomputable def freshTailBlockedSources (M N : ℕ) : Finset ℕ :=
  (freshTailActiveStages M N).biUnion
    (fun q => baseSafeLowerSources M N ∩ MURmaxWindowRules.murUpperZeroFiber M q)

noncomputable def freshTailFirstMoment (M N : ℕ) : ℕ :=
  ∑ q ∈ freshTailActiveStages M N,
    (baseSafeLowerSources M N ∩ MURmaxWindowRules.murUpperZeroFiber M q).card

noncomputable def freshTailDoubleOverlapSources (M N : ℕ) : Finset ℕ :=
  (freshTailBlockedSources M N).filter (fun s =>
    ((freshTailActiveStages M N).filter (fun q => s ∈ MURmaxWindowRules.murUpperZeroFiber M q)).card = 2)

/-- **`BC15` Shield-Aligned Prime-Lower Sources `S(M, z)` & Cubic Square/Mixed Cofactor Slots (`TrackBC_V72BC15`):** -/
noncomputable def bc15PrimeLowerSources (M z : ℕ) : Finset ℕ :=
  (MURminWindowRules.murProperScreenedRadii M z).filter (fun R => Nat.Prime (M - R))

def bc15SquareCofactorSlot (M z q : ℕ) : Finset ℕ :=
  if z < q ∧ 3 ≤ q ∧ Nat.Prime q ∧ M ≤ q * q ∧ q * q ≤ 2 * M - 3 ∧ Nat.Prime (2 * M - q * q) then
    {q}
  else ∅

def bc15MixedCofactorSlot (M z q : ℕ) : Finset ℕ :=
  if z < q ∧ 3 ≤ q ∧ Nat.Prime q then
    (Finset.Icc (q + 1) ((2 * M - 3) / q)).filter (fun k =>
      Nat.Prime k ∧ M ≤ q * k ∧ Nat.Prime (2 * M - q * k))
  else ∅

theorem sub_half_non_resonance_zero_divisor_hits
    {M a b_hi r d : ℕ}
    (W : DecoupledMURVariableWindow M a b_hi)
    (hr : a ≤ r ∧ r ≤ b_hi)
    (hp_low : Nat.Prime (M - r))
    (hd_prime : Nat.Prime d) (hd_dvd_2M : d ∣ 2 * M) (hd3 : 3 ≤ d) :
    ¬ (d ∣ M + r) := by
  intro hd_up
  have hr1 : 1 ≤ r := W.ha_pos.trans hr.1
  have h2r_lt : 2 * r < M := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hr.2) W.h_sub_half
  have hsum : (M - r) + (M + r) = 2 * M := by
    have := Nat.sub_add_cancel (by linarith : r ≤ M); linarith
  have hd_lo : d ∣ M - r := by
    have heq : M - r = 2 * M - (M + r) := Nat.eq_sub_of_add_eq hsum
    rw [heq]; exact Nat.dvd_sub hd_dvd_2M hd_up
  rcases hp_low.eq_one_or_self_of_dvd d hd_lo with rfl | hd_eq
  · linarith
  · have hd_cop2 : Nat.Coprime d 2 := hd_prime.coprime_iff_not_dvd.mpr fun hd2 => by
      have := Nat.le_of_dvd (by norm_num) hd2; linarith
    have hd_M : d ∣ M := hd_cop2.dvd_of_dvd_mul_left hd_dvd_2M
    rw [hd_eq] at hd_M
    obtain ⟨k, hk⟩ := hd_M
    have hsub_pos := Nat.sub_add_cancel (by linarith : r ≤ M)
    rcases k with _ | _ | k2 <;> nlinarith

theorem sub_half_prime_lower_auto_coprime_zero_gcd
    {M r : ℕ} (hr_pos : 1 ≤ r) (h_sub_half : 2 * r < M) (hp_low : Nat.Prime (M - r)) :
    Nat.Coprime M r := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  set g := Nat.gcd M r
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right M r) hr_pos
  set p := g.minFac
  have hp_pr : Nat.Prime p := Nat.minFac_prime hne1
  have hp_M : p ∣ M := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left M r)
  have hp_r : p ∣ r := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right M r)
  have hp_sub : p ∣ M - r := Nat.dvd_sub hp_M hp_r
  rcases hp_low.eq_one_or_self_of_dvd p hp_sub with hp1 | hp_eq
  · linarith [hp_pr.two_le]
  · have hle_r : M - r ≤ r := hp_eq ▸ Nat.le_of_dvd hr_pos hp_r
    have := Nat.sub_add_cancel (by linarith : r ≤ M)
    linarith

theorem unconditional_native_mirror_and_gpf_roughness
    {M b_hi r m p ℓ : ℕ}
    (hb_lt : b_hi < M) (hr_le : r ≤ b_hi)
    (hp_low : Nat.Prime (M - r)) (h_prod : m * p = M + r) (hℓ_lt : ℓ < M - b_hi) (hℓ2 : 2 ≤ ℓ) :
    2 * M - m * p = M - r ∧ ¬ (ℓ ∣ (2 * M - m * p)) := by
  have h2M : 2 * M - m * p = M - r := by
    rw [h_prod]
    apply Nat.sub_eq_of_eq_add
    have := Nat.sub_add_cancel (hr_le.trans hb_lt.le)
    linarith
  refine ⟨h2M, ?_⟩
  rw [h2M]
  intro hdvd
  have hlt_Mr : ℓ < M - r := lt_of_lt_of_le hℓ_lt (Nat.sub_le_sub_left hr_le M)
  rcases hp_low.eq_one_or_self_of_dvd ℓ hdvd with rfl | hself <;> linarith

theorem fourthRoot_partner_catalog_zero_slack
    {M c : ℕ} (hM : 49 ≤ M) (hc2 : 2 ≤ c) (h_fourth : 3 * (c ^ 4) < 4 * M)
    (hnp : ¬ Nat.Prime c) :
    c < (Topologies.Domains.NaturalNumbers.isqrtExec M + 1) ^ 2 ∧
    c.minFac ≤ Topologies.Domains.NaturalNumbers.isqrtExec M := by
  have _ := hM
  set Q := Topologies.Domains.NaturalNumbers.isqrtExec M
  have hM_lt : M < (Q + 1) ^ 2 := by
    simpa [sq] using (Topologies.Domains.NaturalNumbers.isqrtExec_spec M).2
  have hc_lt : c < (Q + 1) ^ 2 := by
    by_contra hge
    have hle : (Q + 1) ^ 2 ≤ c := Nat.le_of_not_lt hge
    have hc3_ge : 4 ≤ 3 * c ^ 3 := by
      have : 8 ≤ c ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ c ^ 3 := Nat.pow_le_pow_left hc2 3
      linarith
    have h4M_le : 4 * (Q + 1) ^ 2 ≤ 3 * c ^ 4 := by
      calc 4 * (Q + 1) ^ 2 ≤ 4 * c := Nat.mul_le_mul_left 4 hle
        _ ≤ (3 * c ^ 3) * c := Nat.mul_le_mul_right c hc3_ge
        _ = 3 * c ^ 4 := by ring
    linarith
  refine ⟨hc_lt, ?_⟩
  set d := c.minFac
  have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
  have hd_sq : d ^ 2 ≤ c := Nat.minFac_sq_le_self (by linarith) hnp
  have hd8_le : d ^ 8 ≤ c ^ 4 := by
    calc d ^ 8 = (d ^ 2) ^ 4 := by ring
      _ ≤ c ^ 4 := Nat.pow_le_pow_left hd_sq 4
  by_contra hgt_Q
  have hQ1_le_d : Q + 1 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt_Q)
  have hd6_ge : 4 ≤ 3 * d ^ 6 := by
    have : 64 ≤ d ^ 6 := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ d ^ 6 := Nat.pow_le_pow_left hd_pr.two_le 6
    linarith
  have hbad : 4 * (Q + 1) ^ 2 ≤ 3 * c ^ 4 := by
    calc 4 * (Q + 1) ^ 2 ≤ 4 * d ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hQ1_le_d 2)
      _ ≤ (3 * d ^ 6) * d ^ 2 := Nat.mul_le_mul_right _ hd6_ge
      _ = 3 * d ^ 8 := by ring
      _ ≤ 3 * c ^ 4 := Nat.mul_le_mul_left 3 hd8_le
  linarith

private theorem two_mul_choose_two (k : ℕ) : 2 * Nat.choose k 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih, Nat.add_sub_cancel]
    rcases m with _ | t
    · simp
    · rw [Nat.add_sub_cancel]; ring

private theorem ceilDivExec_le_iff {x d c : ℕ} (hd : 1 ≤ d) :
    ceilDivExec x d ≤ c ↔ x ≤ d * c := by
  unfold ceilDivExec
  rw [Nat.add_sub_assoc hd x, Nat.div_le_iff_le_mul_add_pred hd]
  exact ⟨Nat.le_of_add_le_add_right, fun h => Nat.add_le_add_right h (d - 1)⟩

theorem matched_overlap_certificate_and_second_moment_floor
    (W J : Finset ℕ) (A : ℕ → Finset ℕ) (M_pairs : Finset (ℕ × ℕ)) {K_star : ℕ}
    (h_match : IsDisjointLabelMatching J M_pairs) (hK_pos : 1 ≤ K_star)
    (hK_cap : ∀ x ∈ W, (J.filter (fun i => x ∈ A i)).card ≤ K_star) :
    let kOf := fun x => (J.filter (fun i => x ∈ A i)).card
    let cOf := fun x => (M_pairs.filter (fun uv => x ∈ A uv.1 ∧ x ∈ A uv.2)).card
    let G_W := W.filter (fun x => kOf x = 0)
    let S_2 := ∑ x ∈ W, Nat.choose (kOf x) 2
    let R_ov := ∑ x ∈ W, (kOf x - 1)
    (∀ x ∈ W, 2 * cOf x ≤ kOf x) ∧
    (G_W.card : ℤ) - matchedWindowCertificateInt W J A M_pairs =
      (∑ x ∈ W.filter (fun x => 1 ≤ kOf x), ((kOf x - 1 - cOf x : ℕ) : ℤ)) ∧
    matchedWindowCertificateInt W J A M_pairs ≤ (G_W.card : ℤ) ∧
    (1 ≤ matchedWindowCertificateInt W J A M_pairs → G_W.Nonempty) ∧
    2 * S_2 ≤ K_star * R_ov ∧
    ceilDivExec (2 * S_2) K_star ≤ R_ov := by
  dsimp only
  set kOf := fun x => (J.filter (fun i => x ∈ A i)).card
  set cOf := fun x => (M_pairs.filter (fun uv => x ∈ A uv.1 ∧ x ∈ A uv.2)).card
  set G_W := W.filter (fun x => kOf x = 0)
  set P_W := W.filter (fun x => 1 ≤ kOf x)
  -- 1. 2 * cOf x ≤ kOf x:
  have h2c_le_k : ∀ x, 2 * cOf x ≤ kOf x := by
    intro x
    set C_x := M_pairs.filter (fun uv => x ∈ A uv.1 ∧ x ∈ A uv.2)
    set L_x := C_x.image Prod.fst
    set R_x := C_x.image Prod.snd
    have hinj_L : Set.InjOn Prod.fst (C_x : Set (ℕ × ℕ)) := fun u hu v hv heq => by
      by_contra hne
      exact (h_match.2 u (Finset.mem_of_mem_filter u (Finset.mem_coe.mp hu))
        v (Finset.mem_of_mem_filter v (Finset.mem_coe.mp hv)) hne).1 heq
    have hinj_R : Set.InjOn Prod.snd (C_x : Set (ℕ × ℕ)) := fun u hu v hv heq => by
      by_contra hne
      exact (h_match.2 u (Finset.mem_of_mem_filter u (Finset.mem_coe.mp hu))
        v (Finset.mem_of_mem_filter v (Finset.mem_coe.mp hv)) hne).2.2.2 heq
    have hdisj_LR : Disjoint L_x R_x := by
      rw [Finset.disjoint_left]
      intro i hiL hiR
      obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hiL
      obtain ⟨v, hvC, hv2⟩ := Finset.mem_image.mp hiR
      have huM := Finset.mem_of_mem_filter u huC
      have hvM := Finset.mem_of_mem_filter v hvC
      by_cases huv : u = v
      · subst huv; exact (h_match.1 u huM).2.2 hv2.symm
      · exact (h_match.2 u huM v hvM huv).2.1 hv2.symm
    have hsub_J : L_x ∪ R_x ⊆ J.filter (fun i => x ∈ A i) := by
      intro i hi
      rcases Finset.mem_union.mp hi with hiL | hiR
      · obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hiL
        obtain ⟨huM, hx1, _⟩ := Finset.mem_filter.mp huC
        exact Finset.mem_filter.mpr ⟨(h_match.1 u huM).1, hx1⟩
      · obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hiR
        obtain ⟨huM, _, hx2⟩ := Finset.mem_filter.mp huC
        exact Finset.mem_filter.mpr ⟨(h_match.1 u huM).2.1, hx2⟩
    have hcard_LR : (L_x ∪ R_x).card = 2 * C_x.card := by
      rw [Finset.card_union_of_disjoint hdisj_LR,
        Finset.card_image_of_injOn hinj_L, Finset.card_image_of_injOn hinj_R, two_mul]
    rw [← hcard_LR]
    exact Finset.card_le_card hsub_J
  -- 2. Certificate identity:
  have hsum_k : (∑ i ∈ J, ((W ∩ A i).card : ℤ)) = ∑ x ∈ W, (kOf x : ℤ) := by
    have hnat : (∑ i ∈ J, (W ∩ A i).card) = ∑ x ∈ W, kOf x := by
      have h1 : ∀ i, (W ∩ A i).card = ∑ x ∈ W, if x ∈ A i then 1 else 0 := fun i => by
        rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    exact_mod_cast hnat
  have hsum_c : (∑ uv ∈ M_pairs, ((W ∩ A uv.1 ∩ A uv.2).card : ℤ)) = ∑ x ∈ W, (cOf x : ℤ) := by
    have hnat : (∑ uv ∈ M_pairs, (W ∩ A uv.1 ∩ A uv.2).card) = ∑ x ∈ W, cOf x := by
      have h1 : ∀ uv : ℕ × ℕ, (W ∩ A uv.1 ∩ A uv.2).card =
          ∑ x ∈ W, if x ∈ A uv.1 ∧ x ∈ A uv.2 then 1 else 0 := fun uv => by
        have heq : W ∩ A uv.1 ∩ A uv.2 = W.filter (fun x => x ∈ A uv.1 ∧ x ∈ A uv.2) := by
          ext x; simp [Finset.mem_inter, Finset.mem_filter]
        rw [heq, Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    exact_mod_cast hnat
  have hdisj_GP : Disjoint G_W P_W :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 => by linarith
  have hunion_GP : G_W ∪ P_W = W := by
    ext x; simp only [G_W, P_W, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hx => (eq_or_lt_of_le (Nat.zero_le (kOf x))).elim
        (fun hz => Or.inl ⟨hx, hz.symm⟩) (fun hp => Or.inr ⟨hx, Nat.succ_le_of_lt hp⟩)⟩
  have hdiff_id : (G_W.card : ℤ) - matchedWindowCertificateInt W J A M_pairs =
      ∑ x ∈ P_W, ((kOf x - 1 - cOf x : ℕ) : ℤ) := by
    unfold matchedWindowCertificateInt
    rw [hsum_k, hsum_c]
    have hW_c : (W.card : ℤ) = (G_W.card : ℤ) + (P_W.card : ℤ) := by
      rw [← hunion_GP, Finset.card_union_of_disjoint hdisj_GP]; push_cast; rfl
    have hk_split : ∑ x ∈ W, (kOf x : ℤ) = ∑ x ∈ G_W, (kOf x : ℤ) + ∑ x ∈ P_W, (kOf x : ℤ) := by
      conv_lhs => rw [← hunion_GP]
      exact Finset.sum_union hdisj_GP
    have hc_split : ∑ x ∈ W, (cOf x : ℤ) = ∑ x ∈ G_W, (cOf x : ℤ) + ∑ x ∈ P_W, (cOf x : ℤ) := by
      conv_lhs => rw [← hunion_GP]
      exact Finset.sum_union hdisj_GP
    have hkG : ∑ x ∈ G_W, (kOf x : ℤ) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [(Finset.mem_filter.mp hx).2]; rfl
    have hcG : ∑ x ∈ G_W, (cOf x : ℤ) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have h2c := h2c_le_k x
        rw [(Finset.mem_filter.mp hx).2] at h2c
        have hc0 : cOf x = 0 := by linarith
        rw [hc0]; rfl
    have hPW_1 : (P_W.card : ℤ) = ∑ _x ∈ P_W, (1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrhs_cast : (∑ x ∈ P_W, ((kOf x - 1 - cOf x : ℕ) : ℤ)) =
        (∑ x ∈ P_W, (kOf x : ℤ)) - (P_W.card : ℤ) - (∑ x ∈ P_W, (cOf x : ℤ)) := by
      rw [hPW_1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hk1 : 1 ≤ kOf x := (Finset.mem_filter.mp hx).2
      have h2c := h2c_le_k x
      have hc_le : cOf x ≤ kOf x - 1 := by
        rcases eq_or_lt_of_le (Nat.zero_le (cOf x)) with hz | hcp
        · rw [← hz]; exact Nat.zero_le _
        · have hs := Nat.sub_add_cancel hk1
          linarith
      rw [Nat.cast_sub hc_le, Nat.cast_sub hk1]; push_cast; rfl
    rw [hW_c, hk_split, hc_split, hkG, hcG, hrhs_cast]
    ring
  have hcert_le : matchedWindowCertificateInt W J A M_pairs ≤ (G_W.card : ℤ) := by
    have hnn : (0 : ℤ) ≤ ∑ x ∈ P_W, ((kOf x - 1 - cOf x : ℕ) : ℤ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hcert_pos : 1 ≤ matchedWindowCertificateInt W J A M_pairs → G_W.Nonempty := by
    intro h1
    have hposZ : (1 : ℤ) ≤ (G_W.card : ℤ) := le_trans h1 hcert_le
    exact Finset.card_pos.mp (by exact_mod_cast hposZ)
  -- 3. Second-moment overlap floor:
  have h2S2 : 2 * (∑ x ∈ W, Nat.choose (kOf x) 2) ≤ K_star * (∑ x ∈ W, (kOf x - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [two_mul_choose_two]
    exact Nat.mul_le_mul_right (kOf x - 1) (hK_cap x hx)
  exact ⟨fun x _ => h2c_le_k x, hdiff_id, hcert_le, hcert_pos, h2S2,
    (ceilDivExec_le_iff hK_pos).mpr h2S2⟩

private theorem prod_three_primes_gt {T : Finset ℕ} {b : ℕ}
    (hpr : ∀ q ∈ T, Nat.Prime q ∧ b ≤ q) {X : ℕ}
    (hdvd : ∀ q ∈ T, q ∣ X) :
    b ^ T.card ≤ ∏ q ∈ T, q ∧ (∏ q ∈ T, q) ∣ X := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun q hq => (hpr q hq).2
  · induction T using Finset.cons_induction with
    | empty => exact one_dvd X
    | cons q s hqs ih =>
      rw [Finset.prod_cons]
      have hq_pr := (hpr q (Finset.mem_cons_self q s)).1
      have hs_pr : ∀ r ∈ s, Nat.Prime r ∧ b ≤ r := fun r hr => hpr r (Finset.mem_cons_of_mem hr)
      have hcop : Nat.Coprime q (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
        hq_pr.coprime_iff_not_dvd.mpr fun hqr =>
          hqs (((Nat.prime_dvd_prime_iff_eq hq_pr (hs_pr r hr).1).mp hqr) ▸ hr)
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_cons_self q s))
        (ih hs_pr (fun r hr => hdvd r (Finset.mem_cons_of_mem hr)))

theorem freshTail_cubic_overlap_credit_and_sqPred_qr_laws
    {M N L U K p : ℕ} (hM : 3 ≤ M) (h_cube : 2 * M < (N + 1) ^ 3)
    (hp5 : 5 ≤ p) (hp6 : Nat.Coprime p 6) :
    let H := p ^ 2 - 1
    (baseSafeLowerSources M N).card =
      (MURmaxWindowRules.murZeroFiberSurvivors M).card + (freshTailBlockedSources M N).card ∧
    freshTailFirstMoment M N =
      (freshTailBlockedSources M N).card + (freshTailDoubleOverlapSources M N).card ∧
    (L ≤ (baseSafeLowerSources M N).card →
      freshTailFirstMoment M N ≤ U →
      K ≤ (freshTailDoubleOverlapSources M N).card →
      U < K + L →
      (MURmaxWindowRules.murZeroFiberSurvivors M).Nonempty) ∧
    24 ∣ H ∧
    Nat.Coprime (H - 1) (H + 1) ∧
    Topologies.ModularTopologies.qrEncode (2 * H) (H + 1) = (1, H - 1) ∧
    Topologies.ModularTopologies.qrEncode (2 * H) (H - 1) = (2, 2) := by
  have _ := hM
  dsimp only
  -- 1. Base-safe = survivors + freshTailBlocked:
  have hft_sub : freshTailBlockedSources M N ⊆ baseSafeLowerSources M N := fun s hs => by
    obtain ⟨_, _, hsi⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_inter.mp hsi).1
  have hsdiff_eq : baseSafeLowerSources M N \ freshTailBlockedSources M N =
      MURmaxWindowRules.murZeroFiberSurvivors M := by
    ext s
    simp only [baseSafeLowerSources, freshTailBlockedSources, freshTailActiveStages,
      MURmaxWindowRules.murZeroFiberSurvivors, MURmaxWindowRules.murZeroFiberBlocked,
      Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hs_low, hnot_le⟩, hnot_gt⟩
      refine ⟨hs_low, ?_⟩
      rintro ⟨q, hq_act, hs_up⟩
      rcases le_or_gt q N with hle | hgt
      · exact hnot_le ⟨q, ⟨hq_act, hle⟩, hs_up⟩
      · exact hnot_gt ⟨q, ⟨hq_act, hgt⟩, ⟨hs_low, hnot_le⟩, hs_up⟩
    · rintro ⟨hs_low, hnot_all⟩
      refine ⟨⟨hs_low, fun ⟨q, ⟨hq_act, _⟩, hs_up⟩ => hnot_all ⟨q, hq_act, hs_up⟩⟩,
        fun ⟨q, ⟨hq_act, _⟩, _, hs_up⟩ => hnot_all ⟨q, hq_act, hs_up⟩⟩
  have hcard_base : (baseSafeLowerSources M N).card =
      (MURmaxWindowRules.murZeroFiberSurvivors M).card + (freshTailBlockedSources M N).card := by
    rw [← hsdiff_eq, Finset.card_sdiff_add_card_eq_card hft_sub]
  -- 2. Cubic cutoff multiplicity ≤ 2 on freshTailBlockedSources:
  set mOf := fun s => ((freshTailActiveStages M N).filter (fun q => s ∈ MURmaxWindowRules.murUpperZeroFiber M q)).card
  have hm_le2 : ∀ s ∈ baseSafeLowerSources M N, mOf s ≤ 2 := by
    intro s hs_base
    have hs_low := (Finset.mem_sdiff.mp hs_base).1
    have hsM : s ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs_low).1).2
    have h2Ms_pos : 1 ≤ 2 * M - s := Nat.le_sub_of_add_le (by linarith)
    by_contra hgt2
    obtain ⟨T₃, hT_sub, hT_card⟩ :=
      Finset.exists_subset_card_eq (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt2) : 3 ≤ mOf s)
    have hpr_ge : ∀ q ∈ T₃, Nat.Prime q ∧ N + 1 ≤ q := fun q hq => by
      obtain ⟨hq_ft, _⟩ := Finset.mem_filter.mp (hT_sub hq)
      obtain ⟨hq_act, hgtN⟩ := Finset.mem_filter.mp hq_ft
      exact ⟨(Finset.mem_filter.mp hq_act).2, Nat.succ_le_of_lt hgtN⟩
    have hdvd_2Ms : ∀ q ∈ T₃, q ∣ 2 * M - s := fun q hq => by
      obtain ⟨hq_ft, hs_up⟩ := Finset.mem_filter.mp (hT_sub hq)
      have hq_act := (Finset.mem_filter.mp hq_ft).1
      unfold MURmaxWindowRules.murUpperZeroFiber at hs_up
      rw [ite_eq_left hq_act] at hs_up
      exact Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hs_up).2.1
    obtain ⟨hpow, hdvd_prod⟩ := prod_three_primes_gt hpr_ge hdvd_2Ms
    rw [hT_card] at hpow
    have hle_2M : ∏ q ∈ T₃, q ≤ 2 * M := (Nat.le_of_dvd h2Ms_pos hdvd_prod).trans (Nat.sub_le _ _)
    linarith
  have hmom1 : freshTailFirstMoment M N =
      (freshTailBlockedSources M N).card + (freshTailDoubleOverlapSources M N).card := by
    unfold freshTailFirstMoment
    have hswap : (∑ q ∈ freshTailActiveStages M N,
          (baseSafeLowerSources M N ∩ MURmaxWindowRules.murUpperZeroFiber M q).card) =
        ∑ s ∈ baseSafeLowerSources M N, mOf s := by
      have h1 : ∀ q, (baseSafeLowerSources M N ∩ MURmaxWindowRules.murUpperZeroFiber M q).card =
          ∑ s ∈ baseSafeLowerSources M N, if s ∈ MURmaxWindowRules.murUpperZeroFiber M q then 1 else 0 := fun q => by
        rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => (Finset.card_filter _ _).symm
    rw [hswap]
    have hsub_sum : (∑ s ∈ baseSafeLowerSources M N, mOf s) = ∑ s ∈ freshTailBlockedSources M N, mOf s := by
      symm
      refine Finset.sum_subset hft_sub fun s hsB hnot_ft => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨hq_ft, hs_up⟩ := Finset.mem_filter.mp hq
      exact hnot_ft (Finset.mem_biUnion.mpr ⟨q, hq_ft, Finset.mem_inter.mpr ⟨hsB, hs_up⟩⟩)
    rw [hsub_sum]
    have hsplit_2 : ∀ s ∈ freshTailBlockedSources M N, mOf s = 1 + (if mOf s = 2 then 1 else 0) := by
      intro s hs_ft
      obtain ⟨q, hq_ft, hsi⟩ := Finset.mem_biUnion.mp hs_ft
      obtain ⟨hs_base, hs_up⟩ := Finset.mem_inter.mp hsi
      have hm1 : 1 ≤ mOf s := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_ft, hs_up⟩⟩
      have hm2 := hm_le2 s hs_base
      rcases eq_or_lt_of_le hm1 with he1 | hgt1
      · rw [← he1]; simp
      · have he2 : mOf s = 2 := le_antisymm hm2 (Nat.succ_le_of_lt hgt1)
        rw [he2]; simp
    calc (∑ s ∈ freshTailBlockedSources M N, mOf s)
        = ∑ s ∈ freshTailBlockedSources M N, (1 + if mOf s = 2 then 1 else 0) :=
          Finset.sum_congr rfl hsplit_2
      _ = (freshTailBlockedSources M N).card + (freshTailDoubleOverlapSources M N).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            ← Finset.card_filter]; rfl
  have hcert_ft : L ≤ (baseSafeLowerSources M N).card →
      freshTailFirstMoment M N ≤ U →
      K ≤ (freshTailDoubleOverlapSources M N).card →
      U < K + L →
      (MURmaxWindowRules.murZeroFiberSurvivors M).Nonempty := by
    intro hL hU hK hlt
    exact Finset.card_pos.mp (by linarith)
  -- 3. Step56 H = p^2 - 1 QRCoordinate neighbor laws:
  set H := p ^ 2 - 1
  have hp_sq_ge25 : 25 ≤ p ^ 2 := by nlinarith
  have hH_ge24 : 24 ≤ H := Nat.le_sub_of_add_le (by linarith)
  have hH_add1 : H + 1 = p ^ 2 := Nat.sub_add_cancel (by linarith)
  have h24_H : 24 ∣ H := by
    have hcop2 : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · exfalso
        have hd2 : 2 ∣ Nat.gcd p 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num)
        rw [hp6.gcd_eq_one] at hd2; norm_num at hd2
      · exact h1
    have hcop3 : p % 3 ≠ 0 := fun h0 => by
      have hd3 : 3 ∣ Nat.gcd p 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num)
      rw [hp6.gcd_eq_one] at hd3; norm_num at hd3
    have h8 : 8 ∣ H := by
      have hdmp := Nat.div_add_mod p 2
      set m := p / 2
      have hp_eq : p = 2 * m + 1 := by linarith
      have hH_m : H = 4 * (m * (m + 1)) := by
        dsimp only [H]; exact Nat.sub_eq_of_eq_add (by rw [hp_eq]; ring)
      rw [hH_m]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm0
        exact ⟨k * (m + 1), by rw [hk]; ring⟩
      · have hm1_ev : (m + 1) % 2 = 0 := by rw [Nat.add_mod, hm1]
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm1_ev
        exact ⟨m * k, by rw [hk]; ring⟩
    have h3 : 3 ∣ H := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hp2_3 : (p ^ 2) % 3 = 1 := by
        rw [sq, Nat.mul_mod]
        have hlt3 : p % 3 < 3 := Nat.mod_lt p (by norm_num)
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt3) with hlt2 | heq2
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | heq1
          · exact False.elim (hcop3 (Nat.lt_one_iff.mp hlt1))
          · rw [heq1]
        · rw [heq2]
      have hm := congrArg (· % 3) hH_add1
      rw [hp2_3, Nat.add_mod] at hm
      have hH3 : H % 3 < 3 := Nat.mod_lt H (by norm_num)
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hH3) with hlt2 | heq2
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | heq1
        · exact Nat.lt_one_iff.mp hlt1
        · rw [heq1] at hm; norm_num at hm
      · rw [heq2] at hm; norm_num at hm
    exact (by norm_num : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8 h3
  have hH_even : H % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd H (by norm_num : 2 ∣ 24), Nat.mod_eq_zero_of_dvd h24_H]
  have hcop_neighbors : Nat.Coprime (H - 1) (H + 1) := by
    apply Nat.coprime_of_dvd'
    intro q hq_pr hq1 hq2
    have hdiff : (H + 1) - (H - 1) = 2 := by
      have := Nat.sub_add_cancel (by linarith : 1 ≤ H)
      exact Nat.sub_eq_of_eq_add (by linarith)
    have hq_2 : q ∣ 2 := hdiff ▸ Nat.dvd_sub hq2 hq1
    rcases Nat.prime_two.eq_one_or_self_of_dvd q hq_2 with rfl | rfl
    · exact dvd_refl 1
    · exfalso
      have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ H)
      have hm := congrArg (· % 2) hsub
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hq1, hH_even] at hm
      norm_num at hm
  have hqr_plus : Topologies.ModularTopologies.qrEncode (2 * H) (H + 1) = (1, H - 1) := by
    unfold Topologies.ModularTopologies.qrEncode
    have hrew : 2 * H = (H - 1) + 1 * (H + 1) := by
      have := Nat.sub_add_cancel (by linarith : 1 ≤ H); linarith
    have hlt : H - 1 < H + 1 := by linarith
    rw [hrew, Nat.add_mul_div_right _ _ (by linarith), Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hqr_minus : Topologies.ModularTopologies.qrEncode (2 * H) (H - 1) = (2, 2) := by
    unfold Topologies.ModularTopologies.qrEncode
    have hrew : 2 * H = 2 + 2 * (H - 1) := by
      have := Nat.sub_add_cancel (by linarith : 1 ≤ H); linarith
    have hlt : 2 < H - 1 := by
      have := Nat.sub_add_cancel (by linarith : 1 ≤ H); linarith
    rw [hrew, Nat.add_mul_div_right _ _ (by linarith), Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  exact ⟨hcard_base, hmom1, hcert_ft, h24_H, hcop_neighbors, hqr_plus, hqr_minus⟩

theorem bc15_cubic_primeSource_square_mixed_cofactor_balance
    {M z q : ℕ} (hM : 3 ≤ M) (h_cube : 2 * M < (z + 1) ^ 3) :
    let G_M := (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
      (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
    let Q_tail := (Finset.Icc (z + 1) (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime
    let cofactorMass := ∑ r_q ∈ Q_tail,
      ((bc15SquareCofactorSlot M z r_q).card + (bc15MixedCofactorSlot M z r_q).card)
    (bc15SquareCofactorSlot M z q).card ≤ 1 ∧
    (q ∣ 2 * M → (bc15SquareCofactorSlot M z q).card + (bc15MixedCofactorSlot M z q).card ≤ 1) ∧
    G_M.card + cofactorMass = (bc15PrimeLowerSources M z).card ∧
    (G_M.card = 0 ↔ cofactorMass = (bc15PrimeLowerSources M z).card) ∧
    (cofactorMass + 1 ≤ (bc15PrimeLowerSources M z).card → G_M.Nonempty) := by
  dsimp only
  -- 1a. Square slot card ≤ 1:
  have hsq_le1 : (bc15SquareCofactorSlot M z q).card ≤ 1 := by
    unfold bc15SquareCofactorSlot
    split_ifs <;> simp
  -- 1b. Resonant owner q ∣ 2M has sq + mixed ≤ 1:
  have hres_le1 : q ∣ 2 * M →
      (bc15SquareCofactorSlot M z q).card + (bc15MixedCofactorSlot M z q).card ≤ 1 := by
    intro hq2M
    by_cases hcond : z < q ∧ 3 ≤ q ∧ Nat.Prime q
    · obtain ⟨hzq, hq3, hqp⟩ := hcond
      set Comb := bc15SquareCofactorSlot M z q ∪ bc15MixedCofactorSlot M z q
      have hdisj : Disjoint (bc15SquareCofactorSlot M z q) (bc15MixedCofactorSlot M z q) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        unfold bc15SquareCofactorSlot at hk1; split_ifs at hk1 with hs
        · rw [Finset.mem_singleton.mp hk1] at hk2
          unfold bc15MixedCofactorSlot at hk2; rw [ite_eq_left ⟨hzq, hq3, hqp⟩] at hk2
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk2).1).1
          linarith
        · exact Finset.notMem_empty _ hk1
      rw [← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
      have hprod_eq : ∀ k ∈ Comb, q * k + q = 2 * M := by
        intro k hk
        have hpr_diff : q * k ≤ 2 * M - 3 ∧ Nat.Prime (2 * M - q * k) := by
          rcases Finset.mem_union.mp hk with h1 | h2
          · unfold bc15SquareCofactorSlot at h1; split_ifs at h1 with hs
            · rw [Finset.mem_singleton.mp h1]; exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2⟩
            · exact False.elim (Finset.notMem_empty _ h1)
          · unfold bc15MixedCofactorSlot at h2; rw [ite_eq_left ⟨hzq, hq3, hqp⟩] at h2
            obtain ⟨hk_icc, _, _, hpr2⟩ := Finset.mem_filter.mp h2
            exact ⟨by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hqp.pos).mp (Finset.mem_Icc.mp hk_icc).2, hpr2⟩
        have hqdvd : q ∣ 2 * M - q * k := Nat.dvd_sub hq2M (dvd_mul_right q k)
        rcases hpr_diff.2.eq_one_or_self_of_dvd q hqdvd with rfl | hself
        · linarith
        · have hs := Nat.sub_add_cancel (hpr_diff.1.trans (Nat.sub_le _ _))
          linarith
      have e1 := hprod_eq k₁ hk₁
      have e2 := hprod_eq k₂ hk₂
      exact mul_left_cancel₀ hqp.ne_zero (by linarith)
    · have hs0 : bc15SquareCofactorSlot M z q = ∅ := by
        unfold bc15SquareCofactorSlot; split_ifs with h
        · exact False.elim (hcond ⟨h.1, h.2.1, h.2.2.1⟩)
        · rfl
      have hm0 : bc15MixedCofactorSlot M z q = ∅ := by
        unfold bc15MixedCofactorSlot; rw [ite_eq_right hcond]
      rw [hs0, hm0]; simp
  -- 2. Witness + cofactor balance:
  set R_M := LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M
  set G_M := R_M.filter (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
  set S_bc := bc15PrimeLowerSources M z
  set Q_tail := (Finset.Icc (z + 1) (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime
  have hG_sub_S : G_M ⊆ S_bc := by
    intro R hR
    obtain ⟨hRM, hp_lo, hp_hi⟩ := Finset.mem_filter.mp hR
    have hadm : ∀ x : ℕ, Nat.Prime x → MURminWindowRules.isProperPrimeAdmissible z x := fun x hpx =>
      ⟨hpx.two_le, fun r _ hrp => by
        by_cases hm : x % r = 0
        · rcases hpx.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hm) with rfl | heq
          · linarith [hrp.two_le]
          · exact Or.inr heq.symm
        · exact Or.inl hm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hRM, hadm _ hp_lo, hadm _ hp_hi⟩, hp_lo⟩
  set Comp_S := S_bc \ G_M
  -- Combined slot per owner r_q:
  set slotOf := fun r_q : ℕ => bc15SquareCofactorSlot M z r_q ∪ bc15MixedCofactorSlot M z r_q
  have hslot_card : ∀ r_q ∈ Q_tail,
      (slotOf r_q).card = (bc15SquareCofactorSlot M z r_q).card + (bc15MixedCofactorSlot M z r_q).card := by
    intro r_q hrq
    obtain ⟨hrq_icc, hrq_pr⟩ := Finset.mem_filter.mp hrq
    have hzq : z < r_q := Nat.lt_of_succ_le (Finset.mem_Icc.mp hrq_icc).1
    have hdisj : Disjoint (bc15SquareCofactorSlot M z r_q) (bc15MixedCofactorSlot M z r_q) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      unfold bc15SquareCofactorSlot at hk1; split_ifs at hk1 with hs
      · rw [Finset.mem_singleton.mp hk1] at hk2
        unfold bc15MixedCofactorSlot at hk2; rw [ite_eq_left ⟨hzq, hs.2.1, hrq_pr⟩] at hk2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk2).1).1; linarith
      · exact Finset.notMem_empty _ hk1
    exact Finset.card_union_of_disjoint hdisj
  have hcomp_eq_mass : Comp_S.card = ∑ r_q ∈ Q_tail, (slotOf r_q).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun R _ => ⟨(M + R).minFac, (M + R) / (M + R).minFac⟩) ?_ ?_ ?_
    · intro R hR
      obtain ⟨hRS, hnotG⟩ := Finset.mem_sdiff.mp hR
      obtain ⟨hprop, hp_lo⟩ := Finset.mem_filter.mp hRS
      obtain ⟨hRM, _, hadm_hi⟩ := Finset.mem_filter.mp hprop
      have hnp_hi : ¬ Nat.Prime (M + R) := fun hphi => hnotG (Finset.mem_filter.mpr ⟨hRM, hp_lo, hphi⟩)
      obtain ⟨hR_rng, hodd_lo⟩ := Finset.mem_filter.mp hRM
      have hR_lt : R < M - 2 := Finset.mem_range.mp hR_rng
      have hM2_s : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
      have hu_hi : M + R ≤ 2 * M - 3 := Nat.le_sub_of_add_le (by linarith)
      have hsum_R : (M - R) + 2 * R = M + R := by have := Nat.sub_add_cancel (by linarith : R ≤ M); linarith
      have hu_odd : (M + R) % 2 = 1 := by rw [← hsum_R, Nat.add_mul_mod_self_left, hodd_lo]
      set u := M + R
      set d := u.minFac
      set k := u / d
      have hd_pr : Nat.Prime d := Nat.minFac_prime (by dsimp only [u]; linarith)
      have hdk : d * k = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
      have hd_ne2 : d ≠ 2 := fun h2 => by
        have hd_u : d ∣ u := Nat.minFac_dvd u
        rw [h2] at hd_u
        have := Nat.mod_eq_zero_of_dvd hd_u; linarith
      have hd3 : 3 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_ne hd_pr.two_le hd_ne2.symm)
      obtain ⟨_, hd_sq⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec (by dsimp only [u]; linarith) hnp_hi
      have hd_le_2M : d ≤ Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) := by
        apply hd_sq.trans
        rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
          Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
        exact Nat.sqrt_le_sqrt (by dsimp only [u]; linarith)
      have hd_lt_u : d < u := lt_of_le_of_ne (Nat.minFac_le (by dsimp only [u]; linarith)) fun he => hnp_hi (he ▸ hd_pr)
      have hzd : z < d := by
        by_contra hle_z
        rcases hadm_hi.2 d (Nat.le_of_not_gt hle_z) hd_pr with hmod | heq
        · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd u))
        · linarith
      have hd_Q : d ∈ Q_tail := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hzd, hd_le_2M⟩, hd_pr⟩
      have hd_le_k : d ≤ k := by
        have hk2 : 2 ≤ k := by
          have hk1 : 1 ≤ k := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hdk; dsimp only [u] at hdk; linarith
          exact (eq_or_lt_of_le hk1).elim (fun h1 => False.elim (hnp_hi (by rw [← hdk, ← h1, mul_one]; exact hd_pr))) Nat.succ_le_of_lt
        exact (Nat.minFac_le_of_dvd (Nat.minFac_prime (by linarith)).two_le
          (by rw [← hdk]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd k) d)).trans (Nat.minFac_le (by linarith))
      have hk_pr : Nat.Prime k := by
        by_contra hnp_k
        have hk2 : 2 ≤ k := by linarith
        have hkm_ge : d ≤ k.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by linarith)).two_le
          (by rw [← hdk]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd k) d)
        have hkk : d * d ≤ k := (Nat.mul_le_mul hkm_ge hkm_ge).trans
          (by simpa [sq] using Nat.minFac_sq_le_self (by linarith : 0 < k) hnp_k)
        have hd3_u : (z + 1) ^ 3 ≤ u := by
          calc (z + 1) ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hzd) 3
            _ = d * (d * d) := by ring
            _ ≤ d * k := Nat.mul_le_mul_left d hkk
            _ = u := hdk
        have : u ≤ 2 * M := by dsimp only [u]; linarith
        linarith
      have h2Mu_eq : 2 * M - d * k = M - R := by
        rw [hdk]; dsimp only [u]
        exact Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel (by linarith : R ≤ M); linarith)
      refine Finset.mem_sigma.mpr ⟨hd_Q, ?_⟩
      dsimp only [slotOf]
      rcases eq_or_lt_of_le hd_le_k with h_eq | h_lt
      · apply Finset.mem_union_left
        rw [← h_eq] at hdk h2Mu_eq ⊢
        unfold bc15SquareCofactorSlot
        rw [ite_eq_left ⟨hzd, hd3, hd_pr, by rw [hdk]; exact Nat.le_add_right M R,
          by rw [hdk]; exact hu_hi, by rwa [h2Mu_eq]⟩]
        exact Finset.mem_singleton_self d
      · apply Finset.mem_union_right
        unfold bc15MixedCofactorSlot
        rw [ite_eq_left ⟨hzd, hd3, hd_pr⟩]
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt h_lt, ?_⟩,
          hk_pr, by rw [hdk]; exact Nat.le_add_right M R, by rwa [h2Mu_eq]⟩
        rw [Nat.le_div_iff_mul_le hd_pr.pos, mul_comm, hdk]; exact hu_hi
    · intro R₁ _ R₂ _ heq
      obtain ⟨hd_eq, hk_eq⟩ := Sigma.mk.inj heq
      have hk_eq' : (M + R₁) / (M + R₁).minFac = (M + R₂) / (M + R₂).minFac := eq_of_heq hk_eq
      have hm1 := Nat.mul_div_cancel' (Nat.minFac_dvd (M + R₁))
      have hm2 := Nat.mul_div_cancel' (Nat.minFac_dvd (M + R₂))
      have hmul_eq : (M + R₁).minFac * ((M + R₁) / (M + R₁).minFac) =
          (M + R₂).minFac * ((M + R₂) / (M + R₂).minFac) := congrArg₂ (· * ·) hd_eq hk_eq'
      linarith
    · rintro ⟨d, k⟩ hsig
      obtain ⟨hd_Q, hk_slot⟩ := Finset.mem_sigma.mp hsig
      dsimp only at hd_Q hk_slot
      obtain ⟨hd_icc, hd_pr⟩ := Finset.mem_filter.mp hd_Q
      have hzd : z < d := Nat.lt_of_succ_le (Finset.mem_Icc.mp hd_icc).1
      have hdata : 3 ≤ d ∧ d ≤ k ∧ Nat.Prime k ∧ M ≤ d * k ∧ d * k ≤ 2 * M - 3 ∧ Nat.Prime (2 * M - d * k) := by
        rcases Finset.mem_union.mp hk_slot with hsq | hmx
        · unfold bc15SquareCofactorSlot at hsq; split_ifs at hsq with hs
          · have hkd : k = d := Finset.mem_singleton.mp hsq
            rw [hkd]
            exact ⟨hs.2.1, le_rfl, hd_pr, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
          · exact False.elim (Finset.notMem_empty _ hsq)
        · unfold bc15MixedCofactorSlot at hmx; split_ifs at hmx with hm
          · obtain ⟨hk_icc, hk_pr, hlo_M, hpr_diff⟩ := Finset.mem_filter.mp hmx
            obtain ⟨hdk1, hhi_div⟩ := Finset.mem_Icc.mp hk_icc
            exact ⟨hm.2.1, by linarith, hk_pr, hlo_M,
              by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pr.pos).mp hhi_div, hpr_diff⟩
          · exact False.elim (Finset.notMem_empty _ hmx)
      obtain ⟨hd3, hd_le_k, hk_pr, hM_dk, hdk_hi, hpr_lo⟩ := hdata
      set R := d * k - M
      have hMR_eq : M + R = d * k := Nat.add_sub_of_le hM_dk
      have hlo_eq : M - R = 2 * M - d * k := by
        apply Nat.sub_eq_of_eq_add
        have hs1 := Nat.sub_add_cancel hM_dk
        have hs2 := Nat.sub_add_cancel (hdk_hi.trans (Nat.sub_le _ _))
        linarith
      have hR_lt : R < M - 2 := by
        have hs := Nat.sub_add_cancel hM_dk
        have hs2 := Nat.sub_add_cancel (by linarith : 3 ≤ 2 * M)
        have hs3 := Nat.sub_add_cancel (by linarith : 2 ≤ M)
        linarith
      have hd_odd : d % 2 = 1 := hd_pr.eq_two_or_odd.resolve_left (by linarith)
      have hk_odd : k % 2 = 1 := hk_pr.eq_two_or_odd.resolve_left (by linarith)
      have hdk_odd : (d * k) % 2 = 1 := by rw [Nat.mul_mod, hd_odd, hk_odd]
      have hlo_odd : (M - R) % 2 = 1 := by
        have hsum : (M - R) + d * k = 2 * M := by
          rw [hlo_eq]; exact Nat.sub_add_cancel (hdk_hi.trans (Nat.sub_le _ _))
        have hm := congrArg (· % 2) hsum
        rw [Nat.add_mod, hdk_odd, Nat.mul_mod_right] at hm
        rcases Nat.mod_two_eq_zero_or_one (M - R) with h0 | h1
        · rw [h0] at hm; norm_num at hm
        · exact h1
      have hRM : R ∈ R_M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hR_lt, hlo_odd⟩
      have hadm_lo : MURminWindowRules.isProperPrimeAdmissible z (M - R) := by
        rw [hlo_eq]
        refine ⟨hpr_lo.two_le, fun r _ hrp => ?_⟩
        by_cases hm : (2 * M - d * k) % r = 0
        · rcases hpr_lo.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hm) with rfl | heq
          · linarith [hrp.two_le]
          · exact Or.inr heq.symm
        · exact Or.inl hm
      have hadm_hi : MURminWindowRules.isProperPrimeAdmissible z (M + R) := by
        rw [hMR_eq]
        refine ⟨by nlinarith, fun r hrz hrp => Or.inl fun hm0 => ?_⟩
        rcases hrp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hm0) with hrd | hrk
        · have heq := (Nat.prime_dvd_prime_iff_eq hrp hd_pr).mp hrd; linarith
        · have heq := (Nat.prime_dvd_prime_iff_eq hrp hk_pr).mp hrk; linarith
      have hnp_dk : ¬ Nat.Prime (M + R) := by
        rw [hMR_eq]
        exact (LimitsAndBounds.CompositeKnowledgeRules.not_prime_of_proper_product (d - 2) (k - 2)
          (by rw [Nat.sub_add_cancel hd_pr.two_le, Nat.sub_add_cancel hk_pr.two_le])).2
      have hmin_dk : (M + R).minFac = d := by
        rw [hMR_eq]
        exact (LimitsAndBounds.GPFownershipRules.minFac_and_gpfOf_semiprime hd_pr hk_pr hd_le_k).1
      have hdiv_dk : (M + R) / (M + R).minFac = k := by
        rw [hmin_dk, hMR_eq, Nat.mul_div_right k hd_pr.pos]
      refine ⟨R, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hRM, hadm_lo, hadm_hi⟩,
        by rwa [hlo_eq]⟩, fun hg => hnp_dk (Finset.mem_filter.mp hg).2.2⟩, ?_⟩
      exact Sigma.ext hmin_dk (heq_of_eq hdiv_dk)
  have hbal : G_M.card + ∑ r_q ∈ Q_tail,
      ((bc15SquareCofactorSlot M z r_q).card + (bc15MixedCofactorSlot M z r_q).card) = S_bc.card := by
    have hsum_eq := Finset.sum_congr rfl hslot_card
    rw [← hsum_eq, ← hcomp_eq_mass, add_comm]
    exact Finset.card_sdiff_add_card_eq_card hG_sub_S
  refine ⟨hsq_le1, hres_le1, hbal, ⟨fun h0 => by linarith, fun heq => by linarith⟩,
    fun hmargin => Finset.card_pos.mp (by linarith)⟩

theorem waveCellLaterPrimeReserve_bounds (M s : ℕ) (Q_lat : Finset ℕ) (N_cell : ℕ → ℕ) :
    let W_s := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s
    let allow := OMC.OMCsubgroupDefinitions.omcBilateralRadiusCoset W_s M
    waveCellLaterPrimeReserve M s Q_lat N_cell ≤ ∑ r ∈ allow, N_cell r ∧
    ((∃ r ∈ allow,
      (∑ q ∈ Q_lat, OMC.OMCsubgroupDefinitions.pairedRayClassCount q (2 * M) * ceilDivExec (N_cell r) q) < N_cell r) →
      1 ≤ waveCellLaterPrimeReserve M s Q_lat N_cell) := by
  dsimp only; unfold waveCellLaterPrimeReserve; dsimp only
  refine ⟨Finset.sum_le_sum fun r _ => Nat.sub_le _ _, ?_⟩
  rintro ⟨r, hr_mem, hlt⟩
  exact (Nat.sub_pos_of_lt hlt).trans_le
    (Finset.single_le_sum (f := fun x => N_cell x -
      ∑ q ∈ Q_lat, OMC.OMCsubgroupDefinitions.pairedRayClassCount q (2 * M) * ceilDivExec (N_cell x) q)
      (fun _ _ => Nat.zero_le _) hr_mem)

end

end ExactFlickerTheorem.Operations.MUR.MURVariableWindowRules
