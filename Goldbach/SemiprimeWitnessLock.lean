module

public import Goldbach.SemiprimeWitness
public import Operations.OvercomingSelbergParity

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.SemiprimeWitnessLock

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- **`v1.7.0` Repair 3a: Subset-Generalized Parity-Bypass Goldbach Extraction on Any `S_sel ⊆ subHalfLowerPrimeRadii M`:** -/
theorem parityBypass_on_subHalf_subset_yields_goldbachPrimePair
    {M : ℕ} {S_sel : Finset ℕ}
    (hS_sub : S_sel ⊆ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
    (P : Operations.OvercomingSelbergParity.ParityBypassCertificate)
    (h_supply : P.A_supply = S_sel.card)
    (h_credit : P.C_credit = 0)
    (h_actual : P.O_actual =
      (S_sel.filter
        (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  have hwin := Operations.OvercomingSelbergParity.osp06_winners_pos_of_parity_bypass P
  have hcon := P.h_conservation
  rw [h_supply, h_credit, h_actual, add_zero] at hcon
  set S_comp := S_sel.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))
  have hpart : (S_sel \ S_comp).card + S_comp.card = S_sel.card := by
    have hu : (S_sel \ S_comp) ∪ S_comp = S_sel :=
      Finset.sdiff_union_of_subset (Finset.filter_subset _ S_sel)
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left, hu]
  obtain ⟨r, hr_sdiff⟩ := Finset.card_pos.mp (show 0 < (S_sel \ S_comp).card by linarith)
  obtain ⟨hr_sel, hr_not_comp⟩ := Finset.mem_sdiff.mp hr_sdiff
  have hr_sub := hS_sub hr_sel
  obtain ⟨h2r, hp_lo, _, _⟩ :=
    limits.MidpointToPrimeComplementRelationships.mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime hr_sub
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_sub).1).1
  have hp_hi : Nat.Prime (M + r) := by
    by_contra hnp
    exact hr_not_comp (Finset.mem_filter.mpr ⟨hr_sel, ⟨by linarith, hnp⟩⟩)
  obtain ⟨G, _, _⟩ :=
    limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius
      (by linarith) hp_lo hp_hi
  exact ⟨G⟩

theorem parityBypass_on_subHalf_yields_goldbachPrimePair
    {M : ℕ} (_hM : 6 ≤ M)
    (P : Operations.OvercomingSelbergParity.ParityBypassCertificate)
    (h_supply : P.A_supply = (limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M).card)
    (h_credit : P.C_credit = 0)
    (h_actual : P.O_actual =
      ((limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M).filter
        (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) :=
  parityBypass_on_subHalf_subset_yields_goldbachPrimePair
    Finset.Subset.rfl P h_supply h_credit h_actual

end
end ExactFlickerTheorem.Goldbach.SemiprimeWitnessLock
