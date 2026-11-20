module

public import Goldbach.ExactFlickerGeneralizedGoldbachBinary

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.TernaryCrossover

@[expose] public section

/-- Certified Ternary Goldbach three-prime representation `p₀ + p₁ + p₂ = N_odd`. -/
def IsThreeUnifiedPrimeSum (N_odd : ℕ) : Prop :=
  ∃ p₀ p₁ p₂ : ℕ,
    p₀ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
    p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
    p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
    p₀ + p₁ + p₂ = N_odd

theorem seven_is_three_prime_sum : IsThreeUnifiedPrimeSum 7 :=
  ⟨2, 2, 3, Nat.prime_two, Nat.prime_two, Nat.prime_three, rfl⟩

theorem ternary_goldbach_of_binary_goldbach
    (hBinary : ∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E)) :
    ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd := by
  intro N_odd h7 hOdd
  rcases eq_or_lt_of_le h7 with rfl | hgt7
  · exact seven_is_three_prime_sum
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt7) with rfl | hgt8
    · exfalso; norm_num at hOdd
    · have h9 : 9 ≤ N_odd := Nat.succ_le_of_lt hgt8
      have hsub : (N_odd - 3) + 3 = N_odd := Nat.sub_add_cancel (by linarith)
      have hEven : (N_odd - 3) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (N_odd - 3) with h0 | h1
        · exact h0
        · exfalso
          have hm := congrArg (· % 2) hsub
          rw [Nat.add_mod, h1, hOdd] at hm; norm_num at hm
      obtain ⟨G⟩ := hBinary (N_odd - 3) (by linarith) hEven
      exact ⟨3, G.p₁, G.p₂, Nat.prime_three, G.hp₁, G.hp₂, by linarith [G.h_sum]⟩

/-- **`v1.7.0` Repair 5b: Pure-`ℕ` Composed Wave-Activation $\to$ FTDM Selector $\to$ Ternary Goldbach Capstone:** -/
theorem ternary_goldbach_from_wave_activation_and_ftdm_selector
    {A W M_prefix : ℕ} (hA : 1 ≤ A) (hW : 0 < W)
    (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
    (h_act : ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove M_prefix) :
    ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd :=
  ternary_goldbach_of_binary_goldbach
    (ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_wave_activation_and_ftdm_selector
      hA hW h_prefix h_act)

/-- **`v1.7.0` Repair 5b: Single-Premise Ternary Goldbach Capstone above Constructive `30,030` Prefix (`N_odd ≤ 60,063` Unconditional):** -/
theorem ternary_goldbach_from_constructive_base_and_wave_activation
    (h_act : ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove 30030) :
    ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd :=
  ternary_goldbach_of_binary_goldbach
    (ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_constructive_base_and_wave_activation
      h_act)

end
end ExactFlickerTheorem.Goldbach.TernaryCrossover
