import ExactSpecies.SixRail_EvenSpecies
import FlickerWaveform.ExactSpeciesBridge

/-!
# Target taxonomy checks against the native classifiers

The native Fine-14 classifier has twelve composite labels.  These labels are
exhaustive for even targets at least four.  This identifies a precise candidate
for a twelve-family target partition; it does not identify that candidate with
an otherwise unspecified use of "twelve even subfamilies".

The native legacy 36-cell classifier retains different information.  Its cells
do not determine the Fine-14 species, and even the two labels together do not
determine the target's mod-12 rail or its actual odd prime-source support.
-/

set_option autoImplicit false

namespace FiveUP.MUR.TargetTaxonomy

open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
  (ExactSpecies14 exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies
  (even36CellIndex evenRailOf)
open ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge
  (exactSpeciesOf_ne_unit_of_ge_two exactSpeciesOf_eq_PA_iff_prime)

/-- The twelve composite classes of the native Fine-14 taxonomy. -/
def compositeExactSpecies12 : Finset ExactSpecies14 :=
  {.P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A,
    .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C}

theorem mem_compositeExactSpecies12_iff (sp : ExactSpecies14) :
    sp ∈ compositeExactSpecies12 ↔ sp ≠ .UNIT ∧ sp ≠ .P_A := by
  cases sp <;> simp [compositeExactSpecies12]

theorem card_compositeExactSpecies12 : compositeExactSpecies12.card = 12 := by
  simp [compositeExactSpecies12]

/-- Every even target at least four is nonunit and nonprime in Fine-14. -/
theorem even_target_species_ne_unit_ne_PA {E : ℕ} (hEven : 2 ∣ E) (hE : 4 ≤ E) :
    exactSpeciesOf E ≠ .UNIT ∧ exactSpeciesOf E ≠ .P_A := by
  have hE2 : 2 ≤ E := (by norm_num : (2 : ℕ) ≤ 4).trans hE
  refine ⟨exactSpeciesOf_ne_unit_of_ge_two hE2, ?_⟩
  intro hPA
  have hp : E.Prime := (exactSpeciesOf_eq_PA_iff_prime hE2).mp hPA
  have hEq : 2 = E := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hEven
  exact (by norm_num : ¬ (4 : ℕ) ≤ 2) (hEq.symm ▸ hE)

/-- Exhaustiveness is proved for actual even targets, with the lower boundary explicit. -/
theorem even_target_species_mem_composite12 {E : ℕ} (hEven : 2 ∣ E) (hE : 4 ≤ E) :
    exactSpeciesOf E ∈ compositeExactSpecies12 := by
  exact (mem_compositeExactSpecies12_iff _).mpr
    (even_target_species_ne_unit_ne_PA hEven hE)

theorem species_six : exactSpeciesOf 6 = .P_B := rfl
theorem species_four : exactSpeciesOf 4 = .SQ_A := rfl
theorem species_sixteen : exactSpeciesOf 16 = .SQ_B := rfl
theorem species_thirty_six : exactSpeciesOf 36 = .SQ_SQ := rfl
theorem species_eight : exactSpeciesOf 8 = .C_A := rfl
theorem species_thirty_two : exactSpeciesOf 32 = .SQ_A_C_A := rfl
theorem species_one_twenty_eight : exactSpeciesOf 128 = .SQ_B_C_A := rfl
theorem species_two_sixteen : exactSpeciesOf 216 = .C_C := rfl
theorem species_twelve : exactSpeciesOf 12 = .P_SQ := rfl
theorem species_twenty_four : exactSpeciesOf 24 = .P_C := rfl
theorem species_seventy_two : exactSpeciesOf 72 = .SQ_C := rfl
theorem species_three_sixty : exactSpeciesOf 360 = .P_SQ_C := rfl

/-- The 36-cell partition does not determine the Fine-14 species. -/
theorem same_cell_distinct_species_eight_sixteen :
    (even36CellIndex 8).val = 24 ∧
    (even36CellIndex 16).val = 24 ∧
    exactSpeciesOf 8 ≠ exactSpeciesOf 16 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [species_eight, species_sixteen]
  simp

/-- Even both labels leave the mod-12 routing and resonant prime source unresolved.
Here the odd prime sources 3 and 5 divide different targets. -/
theorem same_labels_distinct_rails_and_sources_seventy_two_two_hundred :
    (even36CellIndex 72).val = 27 ∧
    (even36CellIndex 200).val = 27 ∧
    exactSpeciesOf 72 = .SQ_C ∧
    exactSpeciesOf 200 = .SQ_C ∧
    72 % 12 = 0 ∧ 200 % 12 = 8 ∧
    evenRailOf 72 = some .E_R0 ∧ evenRailOf 200 = some .E_R8 ∧
    (3 : ℕ) ∣ 72 ∧ ¬ (3 : ℕ) ∣ 200 ∧ (5 : ℕ) ∣ 200 ∧ ¬ (5 : ℕ) ∣ 72 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  norm_num

end FiveUP.MUR.TargetTaxonomy
