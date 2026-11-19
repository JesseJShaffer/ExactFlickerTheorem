module

public import Topologies.Domains.RealNumbers
public import Topologies.ModularTopologies
public import Mathlib.Basic.Complex.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.ComplexExtensionTopology

@[expose] public section

noncomputable def complexGridEmbed (t_wave r_slot : ℕ) : ℂ :=
  (t_wave : ℂ) + Complex.I * (r_slot : ℂ)

theorem complexGridEmbed_re_im (t_wave r_slot : ℕ) :
    (complexGridEmbed t_wave r_slot).re = (t_wave : ℝ) ∧
    (complexGridEmbed t_wave r_slot).im = (r_slot : ℝ) := by
  unfold complexGridEmbed
  simp

theorem complexGridEmbed_injective : Function.Injective2 complexGridEmbed := by
  intro t₁ t₂ r₁ r₂ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [(complexGridEmbed_re_im t₁ r₁).1, (complexGridEmbed_re_im t₂ r₂).1] at hre
  rw [(complexGridEmbed_re_im t₁ r₁).2, (complexGridEmbed_re_im t₂ r₂).2] at him
  exact ⟨Nat.cast_injective hre, Nat.cast_injective him⟩

end

end ExactFlickerTheorem.Topologies.ComplexExtensionTopology
