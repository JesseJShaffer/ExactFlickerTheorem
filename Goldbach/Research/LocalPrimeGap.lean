module

public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.LocalPrimeGap

@[expose] public section

open ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf)
open LimitsAndBounds.PrimeGaps.MaxNextPrimeGap (scopedCarrier_subCubic_higherOmega_species_empty)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (IsNextPrimeAboveCutoff exists_unique_nextPrimeAboveCutoff)

/-- The existing sub-cubic extinction theorem leaves exactly the three possible
    non-unit species on a rough scoped carrier. -/
theorem scopedCarrier_subCubic_exactSpecies_cases {A q_next n : ℕ}
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
    (hq : 2 ≤ q_next)
    (hsub : ∀ n ∈ S.carrier, q_next ≤ LimitsAndBounds.LPFownershipRules.lpfOf n ∧ n < q_next ^ 3)
    (hn : n ∈ S.carrier) :
    exactSpeciesOf n = .P_A ∨ exactSpeciesOf n = .P_B ∨ exactSpeciesOf n = .SQ_A := by
  have hnotUnit := FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_ne_unit_of_ge_two (S.h_pos n hn)
  have hnoHigher := (scopedCarrier_subCubic_higherOmega_species_empty S hq hsub).1
  have noSpecies (sp : ExactSpecies14)
      (hsp : sp ∈ [.SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C])
      (h : exactSpeciesOf n = sp) : False := by
    have hmem : n ∈ S.speciesFiber sp := by
      rw [S.h_species]
      exact Finset.mem_filter.mpr ⟨hn, h⟩
    rw [hnoHigher sp hsp] at hmem
    exact Finset.notMem_empty n hmem
  generalize hspecies : exactSpeciesOf n = sp
  cases sp <;>
    first
    | exact (hnotUnit hspecies).elim
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact (noSpecies _ (by simp) hspecies).elim

/-- A positive local species surplus in a window of width `2 * H` puts the
    next prime above the cutoff `p` inside that window. -/
theorem nextPrime_le_two_mul_of_subCubic_species_surplus {A q_next p H : ℕ}
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
    (hwindow : ∀ n ∈ S.carrier, p < n ∧ n ≤ p + 2 * H)
    (hq : 2 ≤ q_next)
    (hsub : ∀ n ∈ S.carrier, q_next ≤ LimitsAndBounds.LPFownershipRules.lpfOf n ∧ n < q_next ^ 3)
    (hsurplus : (S.speciesFiber .SQ_A).card + (S.speciesFiber .P_B).card < S.carrier.card) :
    ∃ g : ℕ, IsNextPrimeAboveCutoff p g ∧ g ≤ p + 2 * H := by
  obtain ⟨g, hnext, _⟩ := exists_unique_nextPrimeAboveCutoff p
  refine ⟨g, hnext, ?_⟩
  by_contra hle
  have hcover : S.carrier ⊆ S.speciesFiber .SQ_A ∪ S.speciesFiber .P_B := by
    intro n hn
    have hn2 := S.h_pos n hn
    rcases scopedCarrier_subCubic_exactSpecies_cases S hq hsub hn with hpa | hpb | hsq
    · obtain ⟨hlo, hhi⟩ := hwindow n hn
      have hnprime := (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn2).mp hpa
      exact False.elim (hnext.2.2 n hlo (hhi.trans_lt (lt_of_not_ge hle)) hnprime)
    · apply Finset.mem_union_right
      rw [S.h_species]
      exact Finset.mem_filter.mpr ⟨hn, hpb⟩
    · apply Finset.mem_union_left
      rw [S.h_species]
      exact Finset.mem_filter.mpr ⟨hn, hsq⟩
  exact hsurplus.not_ge ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _))

end
end ExactFlickerTheorem.Goldbach.Research.LocalPrimeGap
