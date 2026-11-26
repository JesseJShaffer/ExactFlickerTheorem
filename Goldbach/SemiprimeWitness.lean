module

public import Goldbach.GoldbachEvenSpecies
public import Topologies.PureBaseN

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.SemiprimeWitness

@[expose] public section

open Topologies.Domains.ExactExponentDomains_PrimeEx

/-- **Role-A Upper Composite Obstruction Decomposition (`GUARD-24`):**
    Uses `d` (divisor) and `u` (cofactor) — NEVER `p₁, p₂` — to classify a composite `M + r = d * u`. -/
structure UpperCompositeFactorWitness (M r : ℕ) where
  d : ℕ
  u : ℕ
  hd_prime : Nat.Prime d
  hd_odd : 3 ≤ d
  h_le : d ≤ u
  h_prod : d * u = M + r

theorem mkUpperCompositeFactorWitness {M r : ℕ}
    (hr : r ∈ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
    (hc : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r)) :
    ∃ W : UpperCompositeFactorWitness M r,
      W.d = (M + r).minFac ∧ ¬ (W.d ∣ 2 * M) := by
  obtain ⟨h2r, _, _, hcop2M⟩ :=
    limits.MidpointToPrimeComplementRelationships.mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime hr
  obtain ⟨hMr2, hnp⟩ := hc
  set d := (M + r).minFac
  set u := (M + r) / d
  have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
  have hd_dvd : d ∣ M + r := Nat.minFac_dvd (M + r)
  have hprod : d * u = M + r := Nat.mul_div_cancel' hd_dvd
  have hsq : d * d ≤ d * u := by
    rw [hprod]
    simpa [sq] using Nat.minFac_sq_le_self (by linarith : 0 < M + r) hnp
  have hd_le_u : d ≤ u := le_of_mul_le_mul_left hsq hd_pr.pos
  have hndvd_2M : ¬ (d ∣ 2 * M) := fun hd2M =>
    hd_pr.not_dvd_one (hcop2M.gcd_eq_one ▸ Nat.dvd_gcd hd2M hd_dvd)
  have hd3 : 3 ≤ d := by
    rcases eq_or_lt_of_le hd_pr.two_le with heq2 | hgt2
    · exfalso; exact hndvd_2M (heq2 ▸ dvd_mul_right 2 M)
    · exact Nat.succ_le_of_lt hgt2
  exact ⟨{
    d := d, u := u, hd_prime := hd_pr, hd_odd := hd3, h_le := hd_le_u, h_prod := hprod
  }, rfl, hndvd_2M⟩

/-- **`v1.5.5` Carrier Continuity: Role-A `UpperCompositeFactorWitness` Directly from `(C.hiSample r)` (`d = lpfDivisor`, `u = lpfCofactor`):** -/
theorem upperCompositeFactorWitness_of_ftdm_hiSample
    {A W M r : ℕ} (hW : 0 < W)
    (hr : r ∈ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M) :
    let C := Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW
      (limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
    (C.hiSample r).species14 ≠ .P_A →
      ∃ W_wit : UpperCompositeFactorWitness M r,
        W_wit.d = (C.hiSample r).lpfDivisor ∧
        W_wit.u = (C.hiSample r).lpfCofactor ∧
        ¬ (W_wit.d ∣ 2 * M) := by
  dsimp only
  intro hne_pa
  obtain ⟨h2r, _, _, _⟩ :=
    limits.MidpointToPrimeComplementRelationships.mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  have hMr2 : 2 ≤ M + r := by linarith
  have h_hi_rsc :=
    (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical
      (by linarith : 1 ≤ M + r)).1
  have hnp : ¬ Nat.Prime (M + r) := by
    intro hp_hi
    apply hne_pa
    dsimp only [Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier,
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet,
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample]
    rw [h_hi_rsc]
    exact (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hMr2).mpr hp_hi
  obtain ⟨W_wit, hd_eq, hndvd⟩ := mkUpperCompositeFactorWitness hr ⟨hMr2, hnp⟩
  have hc03 := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hMr2
  have hlpf_d :
      ((Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW
        (limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)).hiSample r).lpfDivisor =
      (M + r).minFac := hc03.1
  have hlpf_u :
      ((Operations.OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW
        (limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)).hiSample r).lpfCofactor =
      (M + r) / (M + r).minFac := hc03.2.1
  have hu_eq : W_wit.u = (M + r) / (M + r).minFac := by
    have hprod := W_wit.h_prod
    rw [hd_eq] at hprod
    have hpos : 0 < (M + r).minFac := (Nat.minFac_prime (by linarith)).pos
    exact Nat.mul_left_cancel hpos (hprod.trans (Nat.mul_div_cancel' (Nat.minFac_dvd (M + r))).symm)
  exact ⟨W_wit, hd_eq.trans hlpf_d.symm, hu_eq.trans hlpf_u.symm, hndvd⟩

private theorem bigOmega_ge_one_and_eq_one_imp_prime {n : ℕ} (hn2 : 2 ≤ n) :
    1 ≤ bigOmega n ∧ (bigOmega n = 1 → Nat.Prime n) := by
  have hn1 : 1 ≤ n := by linarith
  set p := n.minFac
  have hp_pr : Nat.Prime p := Nat.minFac_prime (by linarith)
  have hp_mem : p ∈ primeDivisorSupport n :=
    (mem_primeDivisorSupport_iff hn1).mpr ⟨hp_pr, Nat.minFac_dvd n⟩
  obtain ⟨hd, hnot2⟩ := eDepthExec_spec hn1 hp_pr.two_le
  have hep_pos : 1 ≤ eDepthExec n p := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot2
    exact hnot2 (Nat.minFac_dvd n)
  have hge1 : 1 ≤ bigOmega n := by
    unfold bigOmega
    exact hep_pos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp_mem)
  refine ⟨hge1, fun hom1 => ?_⟩
  by_contra hnp
  rcases lt_or_ge 1 (eDepthExec n p) with hep_gt1 | hep_le1
  · have hge2 : 2 ≤ bigOmega n := by
      unfold bigOmega
      exact (Nat.succ_le_of_lt hep_gt1).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp_mem)
    linarith
  · have hep1 : eDepthExec n p = 1 := le_antisymm hep_le1 hep_pos
    rw [hep1] at hnot2
    set u := n / p
    have hpu : p * u = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hu2 : 2 ≤ u := by
      have hu1 : 1 ≤ u := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hpu; linarith
      rcases eq_or_lt_of_le hu1 with h1 | hgt1
      · rw [← h1, mul_one] at hpu; exact False.elim (hnp (hpu ▸ hp_pr))
      · exact Nat.succ_le_of_lt hgt1
    set q := u.minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime (by linarith)
    have hq_dvd_n : q ∣ n := dvd_trans (Nat.minFac_dvd u) ⟨p, by rw [← hpu, mul_comm]⟩
    have hqp : p ≠ q := by
      intro heq
      apply hnot2
      rw [sq, ← hpu]
      exact mul_dvd_mul_left p (heq ▸ Nat.minFac_dvd u)
    have hq_mem : q ∈ primeDivisorSupport n := (mem_primeDivisorSupport_iff hn1).mpr ⟨hq_pr, hq_dvd_n⟩
    obtain ⟨_, hqnot2⟩ := eDepthExec_spec hn1 hq_pr.two_le
    have heq_pos : 1 ≤ eDepthExec n q := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hqnot2; exact hqnot2 hq_dvd_n
    have hpair_sub : ({p, q} : Finset ℕ) ⊆ primeDivisorSupport n := fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ hp_mem)
        (fun h => (Finset.mem_singleton.mp h) ▸ hq_mem)
    have hsum_ge2 : 2 ≤ bigOmega n := by
      unfold bigOmega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => eDepthExec n r) hpair_sub
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hqp] at hle
      linarith
    linarith

/-- **Role-A Semiprime + Higher-Omega Pigeonhole Binary Goldbach Threshold (`GUARD-17`, `GUARD-24`):** -/
theorem semiprime_plus_higherOmega_lt_supply_yields_goldbach
    {M : ℕ} (R_low : Finset ℕ)
    (hR : ∀ r ∈ R_low, 1 ≤ r ∧ r < M ∧ Nat.Prime (M - r))
    (h_threshold :
      (R_low.filter (fun r => bigOmega (M + r) = 2)).card +
      (R_low.filter (fun r => 3 ≤ bigOmega (M + r))).card + 1 ≤
      R_low.card) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  set R1 := R_low.filter (fun r => bigOmega (M + r) = 1)
  set R2 := R_low.filter (fun r => bigOmega (M + r) = 2)
  set R3 := R_low.filter (fun r => 3 ≤ bigOmega (M + r))
  have hd12 : Disjoint R1 R2 := Finset.disjoint_left.mpr fun r h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hd12_3 : Disjoint (R1 ∪ R2) R3 := Finset.disjoint_left.mpr fun r h12 h3 => by
    have hge3 := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · linarith [(Finset.mem_filter.mp h1).2]
    · linarith [(Finset.mem_filter.mp h2).2]
  have hunion : R1 ∪ R2 ∪ R3 = R_low := by
    ext r
    simp only [R1, R2, R3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hr, _⟩ | ⟨hr, _⟩) | ⟨hr, _⟩) <;> exact hr
    · intro hr
      obtain ⟨hr1, hrM, _⟩ := hR r hr
      have hge1 := (bigOmega_ge_one_and_eq_one_imp_prime (by linarith : 2 ≤ M + r)).1
      rcases eq_or_lt_of_le hge1 with h1 | hgt1
      · exact Or.inl (Or.inl ⟨hr, h1.symm⟩)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with h2 | hgt2
        · exact Or.inl (Or.inr ⟨hr, h2.symm⟩)
        · exact Or.inr ⟨hr, Nat.succ_le_of_lt hgt2⟩
  have hcards : R1.card + R2.card + R3.card = R_low.card := by
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd12_3, hunion]
  obtain ⟨r, hr1_mem⟩ := Finset.card_pos.mp (show 0 < R1.card by linarith)
  obtain ⟨hr_in, hom1⟩ := Finset.mem_filter.mp hr1_mem
  obtain ⟨hr_pos, hrM, hp_lo⟩ := hR r hr_in
  have hp_hi : Nat.Prime (M + r) :=
    (bigOmega_ge_one_and_eq_one_imp_prime (by linarith)).2 hom1
  obtain ⟨G, _, _⟩ :=
    limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius hrM hp_lo hp_hi
  exact ⟨G⟩

end
end ExactFlickerTheorem.Goldbach.SemiprimeWitness
