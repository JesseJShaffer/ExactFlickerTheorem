module

public import LimitsAndBounds.GPFownershipRules
public import LimitsAndBounds.UniversalExactSpeciesDensities

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxNextPrimeGap

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin isqrtExec)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec bigOmega)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (sqExp sqInd)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf classify5Tuple)

/-- A consecutive odd composite run `[x_0, x_0 + 2 * (L - 1)]` of `L` odd composite coordinates. -/
def IsOddCompositeRun (x_0 L : ℕ) : Prop :=
  3 ≤ x_0 ∧ x_0 % 2 = 1 ∧
  ∀ j < L, CompositeKnowledgeRules.IsProperComposite (x_0 + 2 * j)

theorem oddCompositeRun_active_lpf_bound {x_0 L : ℕ}
    (hRun : IsOddCompositeRun x_0 L) {j : ℕ} (hj : j < L) :
    let x := x_0 + 2 * j
    3 ≤ LPFownershipRules.lpfOf x ∧
    LPFownershipRules.lpfOf x ≤ Topologies.Domains.NaturalNumbers.isqrtExec (x_0 + 2 * L) := by
  dsimp only
  set x := x_0 + 2 * j
  have hc : CompositeKnowledgeRules.IsProperComposite x := hRun.2.2 j hj
  obtain ⟨hpr, _, hle_sq⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor hc
  have hx_odd : x % 2 = 1 := by dsimp only [x]; rw [Nat.add_mod, hRun.2.1, Nat.mul_mod_right]
  have hne2 : LPFownershipRules.lpfOf x ≠ 2 := fun h2 => by
    have hd : 2 ∣ x := h2 ▸ Nat.minFac_dvd x
    have := Nat.mod_eq_zero_of_dvd hd; linarith
  have hx_le : x ≤ x_0 + 2 * L := by dsimp only [x]; linarith
  refine ⟨Nat.succ_le_of_lt (lt_of_le_of_ne hpr.two_le hne2.symm), hle_sq.trans ?_⟩
  rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
    Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
  exact Nat.sqrt_le_sqrt hx_le

/-- **`OSP-04` Post-Cube-Root Higher-Omega Extinction (`u < q_next ^ 3` rough ⟹ `Ω(u) ≤ 2`):** -/
theorem post_cube_root_omega_ge_three_empty {q_next u : ℕ}
    (hu2 : 2 ≤ u) (h_rough : q_next ≤ LPFownershipRules.lpfOf u) (h_cb : u < q_next ^ 3) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega u = 1 ∨
    Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega u = 2 := by
  have hq2 : 2 ≤ q_next := by
    by_contra hlt; interval_cases q_next
    · norm_num at h_cb
    · norm_num at h_cb; linarith
  have hpow : q_next ^ bigOmega u ≤ u :=
    (Nat.pow_le_pow_left h_rough _).trans
      (GPFownershipRules.gpfOf_mul_transfer_and_dual_depth_envelope hu2 hu2 hu2).2.1
  have hom_le2 : bigOmega u ≤ 2 := by
    by_contra hgt2
    have h3_le := (Nat.pow_le_pow_right (by linarith) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt2))).trans hpow
    linarith
  have hom_pos : 1 ≤ bigOmega u := by
    obtain ⟨g, hg⟩ := GPFownershipRules.primeSupport_nonempty_of_two_le hu2
    obtain ⟨hg_pr, hg_dvd⟩ := (GPFownershipRules.mem_primeSupportFinset_iff (by linarith)).mp hg
    obtain ⟨_, hnot⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (by linarith : 1 ≤ u) hg_pr.two_le
    have hv1 : 1 ≤ eDepthExec u g := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hg_dvd
    rw [GPFownershipRules.bigOmega_eq_sum]
    exact hv1.trans (Finset.single_le_sum (f := eDepthExec u) (fun _ _ => Nat.zero_le _) hg)
  interval_cases bigOmega u
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **`OSP-04` Quotient-Retaining Cube-Root Cofactor Automatic Primality (`PREF-1`, `Z := u / d < q_next ^ 2`):** -/
theorem cube_root_cofactor_automatic_primality {q_next u d : ℕ}
    (hd2 : 2 ≤ d) (h_dvd : d ∣ u)
    (h_rough : ∀ p : ℕ, Nat.Prime p → p < q_next → ¬ (p ∣ (u / d)))
    (h_gt1 : 1 < u / d) (h_sq : u / d < q_next * q_next) :
    let Z := u / d
    d * Z = u ∧ Z ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier := by
  have _ := hd2; dsimp only
  refine ⟨Nat.mul_div_cancel' h_dvd, ?_⟩
  set Z := u / d
  change Nat.Prime Z
  by_contra hnp
  set p := Z.minFac
  have hp_pr : Nat.Prime p := Nat.minFac_prime (by linarith)
  set k := Z / p
  have hmul : p * k = Z := Nat.mul_div_cancel' (Nat.minFac_dvd Z)
  have hk2 : 2 ≤ k := by
    have hk1 : 1 ≤ k := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; linarith
    exact (eq_or_lt_of_le hk1).elim (fun h1 => False.elim (hnp (by rw [← hmul, ← h1, mul_one]; exact hp_pr))) Nat.succ_le_of_lt
  have hp_le_k : p ≤ k := by
    have hkm_pr : Nat.Prime k.minFac := Nat.minFac_prime (by linarith)
    exact (Nat.minFac_le_of_dvd hkm_pr.two_le (by rw [← hmul]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd k) p)).trans
      (Nat.minFac_le (by linarith))
  have hp_lt_q : p < q_next := by
    by_contra hge
    have hq_le_p : q_next * q_next ≤ p * p := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
    have hpp_le : p * p ≤ Z := (Nat.mul_le_mul_left p hp_le_k).trans hmul.le
    linarith
  exact h_rough p hp_pr hp_lt_q (Nat.minFac_dvd Z)

/-- **`v1.5.5` Carrier Continuity: Sub-Cubic `q_next`-Rough 10-Species Extinction & `.P_B` Cofactor Automatic Primality:** -/
theorem scopedCarrier_subCubic_higherOmega_species_empty {A q_next : ℕ}
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
    (hq : 2 ≤ q_next)
    (h_sub : ∀ n ∈ S.carrier, q_next ≤ LPFownershipRules.lpfOf n ∧ n < q_next ^ 3) :
    let S_omega3 : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
      [.SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
    (∀ sp ∈ S_omega3, S.speciesFiber sp = ∅) ∧
    (∀ n ∈ S.speciesFiber .P_B,
      (S.sampleAt n).lpfCofactor ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) := by
  have _ := hq; dsimp only
  have hsp_low : ∀ n ∈ S.carrier,
      exactSpeciesOf n = .UNIT ∨ exactSpeciesOf n = .P_A ∨
      exactSpeciesOf n = .P_B ∨ exactSpeciesOf n = .SQ_A := fun n hnC => by
    have hn2 : 2 ≤ n := S.h_pos n hnC
    obtain ⟨h_r, h_cb⟩ := h_sub n hnC
    have hom_le2 : bigOmega n ≤ 2 := by
      rcases post_cube_root_omega_ge_three_empty hn2 h_r h_cb with h1 | h2 <;> linarith
    have hom_c := indexedRSC5_omega_and_bigOmega_conservation (by linarith : 1 ≤ n)
    set I := indexedRSC5Of n
    have hom_eq : I.k + 2 * I.B + 3 * I.ell = bigOmega n := hom_c.2.2.2.2.2.2
    have hl0 : I.ell = 0 := by linarith
    have hj_le_B : I.j ≤ I.B := by
      dsimp only [I, indexedRSC5Of]; refine Finset.sum_le_sum fun p _ => ?_
      unfold sqInd natMin; rcases le_or_gt 1 (sqExp _) with h | h
      · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero]; exact h
      · rw [Nat.sub_sub_self h.le]
    change classify5Tuple I = .UNIT ∨ classify5Tuple I = .P_A ∨
      classify5Tuple I = .P_B ∨ classify5Tuple I = .SQ_A
    rcases eq_or_lt_of_le (Nat.zero_le I.B) with hB0 | hB_pos
    · have hj0 : I.j = 0 := Nat.eq_zero_of_le_zero (hB0 ▸ hj_le_B)
      rcases hk : I.k with _ | _ | _ | k3
      · simp [classify5Tuple, hk, hj0, hl0]
      · simp [classify5Tuple, hk, hj0, hl0]
      · simp [classify5Tuple, hk, hj0, hl0]
      · exfalso; linarith
    · have hB1 : I.B = 1 := by linarith
      have hk0 : I.k = 0 := by linarith
      have hj1 : I.j = 1 := le_antisymm (hB1 ▸ hj_le_B)
        (Nat.pos_of_ne_zero fun hjz => by have := GPFownershipRules.B_eq_zero_of_j_eq_zero hjz; change I.B = 0 at this; linarith)
      simp [classify5Tuple, hk0, hj1, hB1, hl0]
  refine ⟨fun sp hsp_mem => ?_, fun n hn_pb => ?_⟩
  · rw [S.h_species, Finset.eq_empty_iff_forall_notMem]
    intro n hn_f
    obtain ⟨hnC, hsp_eq⟩ := Finset.mem_filter.mp hn_f
    rcases hsp_low n hnC with h | h | h | h <;> (rw [h] at hsp_eq; subst hsp_eq; simp at hsp_mem)
  · rw [S.h_species] at hn_pb
    obtain ⟨hnC, hsp_pb⟩ := Finset.mem_filter.mp hn_pb
    have hn2 : 2 ≤ n := S.h_pos n hnC
    obtain ⟨h_r, h_cb⟩ := h_sub n hnC
    have hom2 : bigOmega n = 2 := by
      rcases post_cube_root_omega_ge_three_empty hn2 h_r h_cb with hom1 | hom2
      · exfalso
        have hn_pr : Nat.Prime n := GPFownershipRules.bigOmega_eq_one_imp_prime hn2 hom1
        have hpa : exactSpeciesOf n = .P_A := by
          have hs := PseudoGPFownershipRules.primeSupport_pow_prime hn_pr le_rfl
          have hv := PseudoGPFownershipRules.eDepthExec_pow_prime (e := 1) hn_pr hn_pr
          rw [ite_eq_left rfl] at hv; rw [pow_one] at hs hv
          unfold exactSpeciesOf classify5Tuple indexedRSC5Of
          rw [hs]; simp [hv, ExactSpecies.PrimeEX.PrimeExDefinitions.linExp,
            ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp, sqExp, sqInd, natMin]
        rw [hpa] at hsp_pb; cases hsp_pb
      · exact hom2
    obtain ⟨p, q, hp, hq_pr, hpq, rfl⟩ := (GPFownershipRules.bigOmega_two_factor_unique hn2).mp hom2
    have hmin : (p * q).minFac = p := (GPFownershipRules.minFac_and_gpfOf_semiprime hp hq_pr hpq).1
    rw [S.h_sample]
    dsimp only [FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample]
    rw [(Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2).2.1,
      hmin, Nat.mul_div_right q hp.pos]
    exact hq_pr

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxNextPrimeGap
