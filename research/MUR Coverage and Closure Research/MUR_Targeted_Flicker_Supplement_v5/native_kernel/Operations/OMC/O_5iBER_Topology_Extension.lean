module

public import Operations.OMC.OMCPairwiseOperations
public import Topologies.CoordinateGridTopology

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OMC.O_5iBER_Topology_Extension

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- Fiber of `R_adm` over a 6D floor cell `v : Fin 6 → ℕ` under `alpha6DLift q`. -/
def omc6DCellFiber (q : Fin 6 → ℕ) (R_adm : Finset ℕ) (v : Fin 6 → ℕ) : Finset ℕ :=
  R_adm.filter (fun r => Topologies.CoordinateGridTopology.alpha6DLift q r = v)

/-- **Adapter C (`K07-001` / `MURHPCRayBridge`, `Window-Selection` §14): HPC Indexed Row Coordinates & Half-Inverse Rays:** -/
def hpcRowCount (M : ℕ) : ℕ := (M - 1) / 2
def hpcFirstOffset (M : ℕ) : ℕ := (M + 1) % 2
def hpcRadiusAt (M j : ℕ) : ℕ := hpcFirstOffset M + 2 * j
def hpcSourceRowReflect (M j : ℕ) : ℕ := hpcRowCount M - 1 - j
def oddHalfInverse (p : ℕ) : ℕ := (p + 1) / 2

def hpcLowerRayPhase (M p : ℕ) : ℕ :=
  (((M - hpcFirstOffset M) % p) * oddHalfInverse p) % p

def hpcUpperRayPhase (M p : ℕ) : ℕ :=
  (((p - (M + hpcFirstOffset M) % p) % p) * oddHalfInverse p) % p

/-- Prefix row-residue accumulator `Q(h; p, r) = h / p + [r < h % p]` (`#{j ∈ [a, b) | j % p = r} = Q(b;p,r) - Q(a;p,r)`). -/
def hpcPrefixResidueCount (h p r : ℕ) : ℕ :=
  h / p + (if r < h % p then 1 else 0)

/-- **Path-Graph Connected Survivor Runs `β_0 = ∑_{j=0}^{n-1} h_j * (1 - h_{j-1})` (`Window-Selection` §17.1):** -/
def survivorConnectedRunsBeta0 (surv : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => surv j && (j == 0 || !surv (j - 1)))).card

theorem omc6DCellFiber_partition_sum (q : Fin 6 → ℕ) (R_adm : Finset ℕ) :
    ∑ v ∈ R_adm.image (Topologies.CoordinateGridTopology.alpha6DLift q),
      (omc6DCellFiber q R_adm v).card = R_adm.card := by
  symm
  exact Finset.card_eq_sum_card_fiberwise fun r hr =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr)

private theorem two_mul_oddHalfInverse {p : ℕ} (hodd : p % 2 = 1) :
    2 * oddHalfInverse p = p + 1 := by
  unfold oddHalfInverse
  have hdm := Nat.div_add_mod (p + 1) 2
  have hm0 : (p + 1) % 2 = 0 := by rw [Nat.add_mod, hodd]
  linarith

private theorem double_half_mod {p : ℕ} (hodd : p % 2 = 1) (x : ℕ) :
    (2 * x * oddHalfInverse p) % p = x % p := by
  have heq : 2 * x * oddHalfInverse p = x + x * p := by
    calc 2 * x * oddHalfInverse p = x * (2 * oddHalfInverse p) := by ring
      _ = x * (p + 1) := by rw [two_mul_oddHalfInverse hodd]
      _ = x + x * p := by ring
  rw [heq, Nat.add_mul_mod_self_right]

private theorem double_phase_modEq_iff {p j a : ℕ} (hodd : p % 2 = 1) :
    Nat.ModEq p (2 * j) a ↔ Nat.ModEq p j ((a % p) * oddHalfInverse p) := by
  have ha_mod : ((a % p) * oddHalfInverse p) % p = (a * oddHalfInverse p) % p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  constructor
  · intro h
    have hm := h.mul_right (oddHalfInverse p)
    change (2 * j * oddHalfInverse p) % p = (a * oddHalfInverse p) % p at hm
    rw [double_half_mod hodd] at hm
    exact hm.trans ha_mod.symm
  · intro h
    have hm : (j * 2) % p = (a * oddHalfInverse p * 2) % p :=
      Nat.ModEq.mul_right 2 (h.trans ha_mod)
    have h1 : j * 2 = 2 * j := mul_comm j 2
    have h2 : a * oddHalfInverse p * 2 = 2 * a * oddHalfInverse p := by ring
    rw [h1, h2, double_half_mod hodd] at hm
    exact hm

private theorem halfInverse_modEq_iff {p a b : ℕ} (hodd : p % 2 = 1) :
    Nat.ModEq p (a * oddHalfInverse p) (b * oddHalfInverse p) ↔ Nat.ModEq p a b := by
  constructor
  · intro h
    have hm : (a * oddHalfInverse p * 2) % p = (b * oddHalfInverse p * 2) % p :=
      Nat.ModEq.mul_right 2 h
    have h1 : a * oddHalfInverse p * 2 = 2 * a * oddHalfInverse p := by ring
    have h2 : b * oddHalfInverse p * 2 = 2 * b * oddHalfInverse p := by ring
    rw [h1, h2, double_half_mod hodd, double_half_mod hodd] at hm
    exact hm
  · intro h; exact h.mul_right (oddHalfInverse p)

private theorem add_zero_complement_modEq_iff {p a b : ℕ} (hp : 0 < p) :
    Nat.ModEq p (a + b) 0 ↔ Nat.ModEq p b ((p - a % p) % p) := by
  have hlt : a % p < p := Nat.mod_lt a hp
  have hz : Nat.ModEq p (a + (p - a % p)) 0 := by
    have hsum : a % p + (p - a % p) = p := Nat.add_sub_of_le hlt.le
    have h1 : Nat.ModEq p (a + (p - a % p)) (a % p + (p - a % p)) :=
      (Nat.mod_modEq a p).symm.add_right (p - a % p)
    rw [hsum] at h1
    exact h1.trans (by simp [Nat.ModEq])
  have hmod2 : Nat.ModEq p ((p - a % p) % p) (p - a % p) := Nat.mod_modEq _ p
  constructor
  · intro h
    exact (Nat.ModEq.add_left_cancel' a (h.trans hz.symm)).trans hmod2.symm
  · intro h
    exact ((h.trans hmod2).add_left a).trans hz

private theorem hpcPrefixResidueCount_eq_card {p r : ℕ} (hp : 0 < p) (hr : r < p) :
    ∀ h : ℕ, ((Finset.range h).filter (fun i => i % p = r)).card = hpcPrefixResidueCount h p r
  | 0 => by
    unfold hpcPrefixResidueCount
    simp [Nat.zero_div, Nat.zero_mod]
  | h + 1 => by
    have ih := hpcPrefixResidueCount_eq_card hp hr h
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : h ∉ (Finset.range h).filter (fun i => i % p = r) := fun hm =>
      (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).false
    have hmod_lt : h % p < p := Nat.mod_lt h hp
    have hdm := Nat.div_add_mod h p
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hmod_lt) with hlt_p | heq_p
    · have hdiv_s : (h + 1) / p = h / p := by
        have hrew : h + 1 = (h % p + 1) + (h / p) * p := by linarith [mul_comm p (h / p)]
        rw [hrew, Nat.add_mul_div_right _ _ hp, Nat.div_eq_zero_iff.mpr (Or.inr hlt_p), zero_add]
      have hmod_s : (h + 1) % p = h % p + 1 := by
        have hrew : h + 1 = (h % p + 1) + (h / p) * p := by linarith [mul_comm p (h / p)]
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_p]
      unfold hpcPrefixResidueCount at ih ⊢
      rw [hdiv_s, hmod_s]
      by_cases heq : h % p = r
      · rw [ite_eq_left heq, Finset.card_insert_of_notMem hnot, ih, heq]
        simp
      · rw [ite_eq_right heq, ih]
        have hiff : r < h % p + 1 ↔ r < h % p :=
          ⟨fun hlt => lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (Ne.symm heq), Nat.lt_succ_of_lt⟩
        by_cases hlt : r < h % p
        · rw [ite_eq_left (hiff.mpr hlt), ite_eq_left hlt]
        · rw [ite_eq_right (fun hc => hlt (hiff.mp hc)), ite_eq_right hlt]
    · have heq_p' : h % p + 1 = p := heq_p
      have hdiv_s : (h + 1) / p = h / p + 1 := by
        have hrew : h + 1 = 0 + (h / p + 1) * p := by
          calc h + 1 = p * (h / p) + (h % p + 1) := by linarith
            _ = p * (h / p) + p := by rw [heq_p']
            _ = 0 + (h / p + 1) * p := by ring
        rw [hrew, Nat.add_mul_div_right _ _ hp, Nat.zero_div, zero_add]
      have hmod_s : (h + 1) % p = 0 := by
        have hrew : h + 1 = 0 + (h / p + 1) * p := by
          calc h + 1 = p * (h / p) + (h % p + 1) := by linarith
            _ = p * (h / p) + p := by rw [heq_p']
            _ = 0 + (h / p + 1) * p := by ring
        rw [hrew, Nat.add_mul_mod_self_right, Nat.zero_mod]
      unfold hpcPrefixResidueCount at ih ⊢
      rw [hdiv_s, hmod_s]
      by_cases heq : h % p = r
      · rw [ite_eq_left heq, Finset.card_insert_of_notMem hnot, ih, heq]
        rw [ite_eq_right (Nat.not_lt_zero r), ite_eq_right (Nat.lt_irrefl r)]
      · rw [ite_eq_right heq, ih]
        have hr_lt_mod : r < h % p :=
          lt_of_le_of_ne (Nat.le_of_lt_succ (by linarith : r < h % p + 1)) (Ne.symm heq)
        rw [ite_eq_right (Nat.not_lt_zero r), ite_eq_left hr_lt_mod]

private theorem hpcIco_residue_card {a b p r : ℕ} (hab : a ≤ b) (hp : 0 < p) (hr : r < p) :
    ((Finset.Ico a b).filter (fun i => i % p = r)).card =
      hpcPrefixResidueCount b p r - hpcPrefixResidueCount a p r := by
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      not_le_of_gt (Finset.mem_range.mp hx1) (Finset.mem_Ico.mp hx2).1
  have hunion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun h => h.elim (fun hlt => lt_of_lt_of_le hlt hab) And.right,
      fun hlt => (lt_or_ge x a).elim Or.inl (fun hge => Or.inr ⟨hge, hlt⟩)⟩
  have hcard : ((Finset.range a).filter (fun i => i % p = r)).card +
      ((Finset.Ico a b).filter (fun i => i % p = r)).card =
      ((Finset.range b).filter (fun i => i % p = r)).card := by
    rw [← hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rw [hpcPrefixResidueCount_eq_card hp hr a, hpcPrefixResidueCount_eq_card hp hr b] at hcard
  exact Nat.eq_sub_of_add_eq' hcard

private theorem hpc_row_bounds {M j : ℕ} (hM : 3 ≤ M) (hj : j < hpcRowCount M) :
    hpcRadiusAt M j + 3 ≤ M := by
  unfold hpcRowCount at hj
  unfold hpcRadiusAt hpcFirstOffset
  rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
  · have hM1_odd : (M - 1) % 2 = 1 := by
      have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ M)
      have hm := congrArg (· % 2) hsub
      rw [Nat.add_mod, hm0] at hm
      rcases Nat.mod_two_eq_zero_or_one (M - 1) with h0 | h1
      · rw [h0] at hm; norm_num at hm
      · exact h1
    have hM1_div := Nat.div_add_mod (M - 1) 2
    have hM_plus : (M + 1) % 2 = 1 := by rw [Nat.add_mod, hm0]
    rw [hM_plus]
    have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ M)
    linarith
  · have hM1_even : (M - 1) % 2 = 0 := by
      have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ M)
      have hm := congrArg (· % 2) hsub
      rw [Nat.add_mod, hm1] at hm
      rcases Nat.mod_two_eq_zero_or_one (M - 1) with h0 | h1
      · exact h0
      · rw [h1] at hm; norm_num at hm
    have hM1_div := Nat.div_add_mod (M - 1) 2
    have hM_plus : (M + 1) % 2 = 0 := by rw [Nat.add_mod, hm1]
    rw [hM_plus]
    have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ M)
    linarith

theorem adapterC_hpc_row_rays_and_coherent_defect_tower
    {M p j a b d₁ d₂ N : ℕ}
    (hM : 3 ≤ M) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hj : j < hpcRowCount M)
    (hab : a ≤ b) (hb_row : b ≤ hpcRowCount M) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hdvd : d₁ ∣ d₂) :
    let lam_p := hpcLowerRayPhase M p
    let μ_p := hpcUpperRayPhase M p
    2 * oddHalfInverse p = p + 1 ∧
    hpcSourceRowReflect M (hpcSourceRowReflect M j) = j ∧
    (Finset.range (hpcRowCount M)).image (hpcRadiusAt M) =
      LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M ∧
    (p ∣ (M - hpcRadiusAt M j) ↔ j % p = lam_p) ∧
    (p ∣ (M + hpcRadiusAt M j) ↔ j % p = μ_p) ∧
    (lam_p = μ_p ↔ p ∣ 2 * M) ∧
    ((Finset.Ico a b).filter (fun i =>
        p ∣ (M - hpcRadiusAt M i) ∨ p ∣ (M + hpcRadiusAt M i))).card =
      (hpcPrefixResidueCount b p lam_p - hpcPrefixResidueCount a p lam_p) +
      (if p ∣ 2 * M then 0 else hpcPrefixResidueCount b p μ_p - hpcPrefixResidueCount a p μ_p) ∧
    ReciprocityRules.ModularComplementRules.omcDefect N d₂ % d₁ =
      ReciprocityRules.ModularComplementRules.omcDefect N d₁ := by
  dsimp only
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by linarith)
  -- 1a. 2 * oddHalfInverse p = p + 1:
  have hhalf := two_mul_oddHalfInverse hp_odd
  -- 1b. Row reflection involution:
  have hrefl : hpcSourceRowReflect M (hpcSourceRowReflect M j) = j := by
    unfold hpcSourceRowReflect
    exact Nat.sub_sub_self (Nat.le_sub_one_of_lt hj)
  -- 1c. Row image equals midpointOddRadiusFinset M:
  have him_eq : (Finset.range (hpcRowCount M)).image (hpcRadiusAt M) =
      LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M := by
    ext R
    simp only [LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset,
      Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hb_i := hpc_row_bounds hM hi
      have hM2_sub : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
      refine ⟨by linarith, ?_⟩
      unfold hpcRadiusAt hpcFirstOffset
      have hsub_i : (M - ((M + 1) % 2 + 2 * i)) + ((M + 1) % 2 + 2 * i) = M :=
        Nat.sub_add_cancel (by unfold hpcRadiusAt hpcFirstOffset at hb_i; linarith)
      have hm := congrArg (· % 2) hsub_i
      rw [Nat.add_mod, Nat.add_mul_mod_self_left, Nat.mod_mod] at hm
      rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
      · have hp1 : (M + 1) % 2 = 1 := by rw [Nat.add_mod, hm0]
        rw [hp1, hm0] at hm; rw [hp1]
        rcases Nat.mod_two_eq_zero_or_one (M - (1 + 2 * i)) with h0 | h1
        · rw [h0] at hm; norm_num at hm
        · exact h1
      · have hp0 : (M + 1) % 2 = 0 := by rw [Nat.add_mod, hm1]
        rw [hp0, hm1, add_zero, Nat.mod_mod] at hm; rw [hp0]
        exact hm
    · rintro ⟨hR_lt, hodd⟩
      have hM2_sub : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
      have hRM_3 : R + 3 ≤ M := by linarith
      have hsub_R : (M - R) + R = M := Nat.sub_add_cancel (by linarith)
      have hmR := congrArg (· % 2) hsub_R
      rw [Nat.add_mod, hodd] at hmR
      refine ⟨(R - hpcFirstOffset M) / 2, ?_, ?_⟩
      · unfold hpcRowCount hpcFirstOffset
        rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
        · have hp1 : (M + 1) % 2 = 1 := by rw [Nat.add_mod, hm0]
          have hR_odd : R % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one R with r0 | r1
            · rw [r0, hm0] at hmR; norm_num at hmR
            · exact r1
          have hR1 : 1 ≤ R := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hR_odd; norm_num at hR_odd
          rw [hp1]
          have hdR := Nat.div_add_mod (R - 1) 2
          have hdM := Nat.div_add_mod (M - 1) 2
          have hr0 : (R - 1) % 2 = 0 := by
            have hs := Nat.sub_add_cancel hR1
            have := congrArg (· % 2) hs; rw [Nat.add_mod, hR_odd] at this
            rcases Nat.mod_two_eq_zero_or_one (R - 1) with z0 | z1
            · exact z0
            · rw [z1] at this; norm_num at this
          have hm1_odd : (M - 1) % 2 = 1 := by
            have hs := Nat.sub_add_cancel (by linarith : 1 ≤ M)
            have := congrArg (· % 2) hs; rw [Nat.add_mod, hm0] at this
            rcases Nat.mod_two_eq_zero_or_one (M - 1) with z0 | z1
            · rw [z0] at this; norm_num at this
            · exact z1
          have hsR := Nat.sub_add_cancel hR1
          have hsM := Nat.sub_add_cancel (by linarith : 1 ≤ M)
          linarith
        · have hp0 : (M + 1) % 2 = 0 := by rw [Nat.add_mod, hm1]
          have hR_ev : R % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one R with r0 | r1
            · exact r0
            · rw [r1, hm1] at hmR; norm_num at hmR
          rw [hp0, Nat.sub_zero]
          have hdR := Nat.div_add_mod R 2
          have hdM := Nat.div_add_mod (M - 1) 2
          have hm1_ev : (M - 1) % 2 = 0 := by
            have hs := Nat.sub_add_cancel (by linarith : 1 ≤ M)
            have := congrArg (· % 2) hs; rw [Nat.add_mod, hm1] at this
            rcases Nat.mod_two_eq_zero_or_one (M - 1) with z0 | z1
            · exact z0
            · rw [z1] at this; norm_num at this
          have hsM := Nat.sub_add_cancel (by linarith : 1 ≤ M)
          linarith
      · unfold hpcRadiusAt hpcFirstOffset
        rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
        · have hp1 : (M + 1) % 2 = 1 := by rw [Nat.add_mod, hm0]
          have hR_odd : R % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one R with r0 | r1
            · rw [r0, hm0] at hmR; norm_num at hmR
            · exact r1
          have hR1 : 1 ≤ R := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hR_odd; norm_num at hR_odd
          rw [hp1]
          have hdR := Nat.div_add_mod (R - 1) 2
          have hr0 : (R - 1) % 2 = 0 := by
            have hs := Nat.sub_add_cancel hR1
            have := congrArg (· % 2) hs; rw [Nat.add_mod, hR_odd] at this
            rcases Nat.mod_two_eq_zero_or_one (R - 1) with z0 | z1
            · exact z0
            · rw [z1] at this; norm_num at this
          have hsR := Nat.sub_add_cancel hR1
          linarith
        · have hp0 : (M + 1) % 2 = 0 := by rw [Nat.add_mod, hm1]
          have hR_ev : R % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one R with r0 | r1
            · exact r0
            · rw [r1, hm1] at hmR; norm_num at hmR
          rw [hp0, Nat.sub_zero, zero_add]
          have hdR := Nat.div_add_mod R 2
          linarith
  -- 2. Lower & upper ray exactness (for any row i < hpcRowCount M):
  have hlo_ray_any : ∀ i : ℕ, i < hpcRowCount M →
      (p ∣ (M - hpcRadiusAt M i) ↔ i % p = hpcLowerRayPhase M p) := by
    intro i hi
    have hb_i := hpc_row_bounds hM hi
    have hf_le : hpcFirstOffset M ≤ M := by unfold hpcFirstOffset; have := Nat.mod_lt (M + 1) (by norm_num : 0 < 2); linarith
    have h2i_le : 2 * i ≤ M - hpcFirstOffset M := by
      unfold hpcRadiusAt at hb_i
      exact Nat.le_sub_of_add_le (by linarith)
    have hlo_eq : M - hpcRadiusAt M i = (M - hpcFirstOffset M) - 2 * i := by
      unfold hpcRadiusAt; rw [Nat.sub_add_eq]
    rw [hlo_eq, ← Nat.modEq_iff_dvd' h2i_le, double_phase_modEq_iff hp_odd]
    rfl
  have hup_ray_any : ∀ i : ℕ,
      (p ∣ (M + hpcRadiusAt M i) ↔ i % p = hpcUpperRayPhase M p) := by
    intro i
    have hup_eq : M + hpcRadiusAt M i = (M + hpcFirstOffset M) + 2 * i := by
      unfold hpcRadiusAt; ring
    rw [hup_eq, ← Nat.modEq_zero_iff_dvd, add_zero_complement_modEq_iff hp.pos,
      double_phase_modEq_iff hp_odd]
    unfold hpcUpperRayPhase Nat.ModEq
    rw [Nat.mod_mod]
  -- 3. Ray collapse:
  have hcollapse : hpcLowerRayPhase M p = hpcUpperRayPhase M p ↔ p ∣ 2 * M := by
    change Nat.ModEq p (((M - hpcFirstOffset M) % p) * oddHalfInverse p)
      (((p - (M + hpcFirstOffset M) % p) % p) * oddHalfInverse p) ↔ p ∣ 2 * M
    rw [halfInverse_modEq_iff hp_odd]
    have h1 : Nat.ModEq p ((M - hpcFirstOffset M) % p) ((p - (M + hpcFirstOffset M) % p) % p) ↔
        Nat.ModEq p (M - hpcFirstOffset M) ((p - (M + hpcFirstOffset M) % p) % p) := by
      simp [Nat.ModEq]
    rw [h1, ← add_zero_complement_modEq_iff hp.pos]
    have hf_le : hpcFirstOffset M ≤ M := by unfold hpcFirstOffset; have := Nat.mod_lt (M + 1) (by norm_num : 0 < 2); linarith
    have hsum : (M + hpcFirstOffset M) + (M - hpcFirstOffset M) = 2 * M := by
      have := Nat.sub_add_cancel hf_le; linarith
    rw [hsum, Nat.modEq_zero_iff_dvd]
  -- 4. Clipped half-open row count:
  have hclip_card : ((Finset.Ico a b).filter (fun i =>
        p ∣ (M - hpcRadiusAt M i) ∨ p ∣ (M + hpcRadiusAt M i))).card =
      (hpcPrefixResidueCount b p (hpcLowerRayPhase M p) - hpcPrefixResidueCount a p (hpcLowerRayPhase M p)) +
      (if p ∣ 2 * M then 0 else hpcPrefixResidueCount b p (hpcUpperRayPhase M p) - hpcPrefixResidueCount a p (hpcUpperRayPhase M p)) := by
    set lam_p := hpcLowerRayPhase M p
    set μ_p := hpcUpperRayPhase M p
    have hlam_lt : lam_p < p := Nat.mod_lt _ hp.pos
    have hμ_lt : μ_p < p := Nat.mod_lt _ hp.pos
    have hfilt_eq : (Finset.Ico a b).filter (fun i => p ∣ (M - hpcRadiusAt M i) ∨ p ∣ (M + hpcRadiusAt M i)) =
        (Finset.Ico a b).filter (fun i => i % p = lam_p ∨ i % p = μ_p) := by
      refine Finset.filter_congr fun i hi => ?_
      have hi_lt : i < hpcRowCount M := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hb_row
      rw [hlo_ray_any i hi_lt, hup_ray_any i]
    rw [hfilt_eq]
    by_cases hd2M : p ∣ 2 * M
    · have heq_ray : lam_p = μ_p := hcollapse.mpr hd2M
      rw [ite_eq_left hd2M, add_zero]
      have hsingle : (Finset.Ico a b).filter (fun i => i % p = lam_p ∨ i % p = μ_p) =
          (Finset.Ico a b).filter (fun i => i % p = lam_p) := by
        rw [heq_ray]; refine Finset.filter_congr fun i _ => ⟨fun h => h.elim id id, Or.inl⟩
      rw [hsingle, hpcIco_residue_card hab hp.pos hlam_lt]
    · have hne_ray : lam_p ≠ μ_p := fun heq => hd2M (hcollapse.mp heq)
      rw [ite_eq_right hd2M]
      have hdisj : Disjoint
          ((Finset.Ico a b).filter (fun i => i % p = lam_p))
          ((Finset.Ico a b).filter (fun i => i % p = μ_p)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne_ray (h1.symm.trans h2)
      have hunion : (Finset.Ico a b).filter (fun i => i % p = lam_p ∨ i % p = μ_p) =
          (Finset.Ico a b).filter (fun i => i % p = lam_p) ∪
            (Finset.Ico a b).filter (fun i => i % p = μ_p) := by
        ext i; simp [Finset.mem_union, Finset.mem_filter, and_or_left]
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        hpcIco_residue_card hab hp.pos hlam_lt, hpcIco_residue_card hab hp.pos hμ_lt]
  -- 5. Coherent defect tower (with hd₁ : 1 ≤ d₁ and hd₂ : 1 ≤ d₂):
  have hdef_tower : ReciprocityRules.ModularComplementRules.omcDefect N d₂ % d₁ =
      ReciprocityRules.ModularComplementRules.omcDefect N d₁ := by
    have hadd2 := (ReciprocityRules.ModularComplementRules.omcDefect_reconstruct_algebra_reciprocity_and_moments
      (N := N) (m := d₂) (a := 0) (b := 0) ∅ hd₂).2.1
    unfold ReciprocityRules.ModularComplementRules.omcDefect at hadd2 ⊢
    set u := ((d₂ - N % d₂) % d₂) % d₁
    have hu_lt : u < d₁ := Nat.mod_lt _ hd₁
    have hm1 := congrArg (· % d₁) hadd2
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.zero_mod, Nat.add_mod, Nat.mod_mod_of_dvd N hdvd] at hm1
    change (N % d₁ + u) % d₁ = 0 at hm1
    rcases eq_or_lt_of_le (Nat.zero_le (N % d₁)) with hz | hpos
    · rw [← hz, zero_add, Nat.mod_eq_of_lt hu_lt] at hm1
      rw [← hz, Nat.sub_zero, Nat.mod_self]; exact hm1
    · have hrg_lt : N % d₁ < d₁ := Nat.mod_lt N hd₁
      have hsum_ge : d₁ ≤ N % d₁ + u := by
        by_contra hlt_g; rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt_g)] at hm1; linarith
      have hsum_lt : N % d₁ + u < 2 * d₁ := by linarith
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm1
      have hsum_eq : N % d₁ + u = d₁ := by rcases k with _ | _ | k2 <;> nlinarith
      rw [Nat.mod_eq_of_lt (Nat.sub_lt hd₁ hpos)]
      exact Nat.eq_sub_of_add_eq' hsum_eq
  exact ⟨hhalf, hrefl, him_eq, hlo_ray_any j hj, hup_ray_any j, hcollapse, hclip_card, hdef_tower⟩

theorem survivorConnectedRunsBeta0_bounds (surv : ℕ → Bool) (n : ℕ) :
    let survSet := (Finset.range n).filter (fun j => surv j)
    survivorConnectedRunsBeta0 surv n ≤ survSet.card ∧
    (0 < survSet.card → 1 ≤ survivorConnectedRunsBeta0 surv n) := by
  dsimp only
  set survSet := (Finset.range n).filter (fun j => surv j)
  refine ⟨Finset.card_le_card fun j hj => ?_, fun hpos => ?_⟩
  · obtain ⟨hjr, hb⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjr, (Bool.and_eq_true _ _).mp hb |>.1⟩
  · have hne : survSet.Nonempty := Finset.card_pos.mp hpos
    set j₀ := survSet.min' hne
    obtain ⟨hj₀_rng, hj₀_surv⟩ := Finset.mem_filter.mp (Finset.min'_mem survSet hne)
    refine Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_rng, ?_⟩⟩
    rw [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨hj₀_surv, ?_⟩
    by_cases hj0 : j₀ = 0
    · exact Or.inl (beq_iff_eq.mpr hj0)
    · refine Or.inr (Bool.not_eq_true' _ |>.mpr ?_)
      by_contra hprev
      have hprev_t : surv (j₀ - 1) = true := Bool.not_eq_false _ |>.mp hprev
      have hprev_lt_j : j₀ - 1 < j₀ := Nat.sub_lt (Nat.pos_of_ne_zero hj0) (by norm_num)
      have hprev_mem : j₀ - 1 ∈ survSet := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hprev_lt_j.trans (Finset.mem_range.mp hj₀_rng)), hprev_t⟩
      exact not_le_of_gt hprev_lt_j (Finset.min'_le survSet (j₀ - 1) hprev_mem)

end

end ExactFlickerTheorem.Operations.OMC.O_5iBER_Topology_Extension
