module

public import Operations.ReciprocityRules.ReciprocityRules
public import Topologies.ComplexExtensionTopology

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules

@[expose] public section

theorem conj_complexGridEmbed_normSq (t_wave r_slot : ℕ) :
    Complex.normSq (Topologies.ComplexExtensionTopology.complexGridEmbed t_wave r_slot) =
      (t_wave : ℝ) ^ 2 + (r_slot : ℝ) ^ 2 := by
  have h := Topologies.ComplexExtensionTopology.complexGridEmbed_re_im t_wave r_slot
  rw [Complex.normSq_apply, h.1, h.2]
  ring

end

end ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
