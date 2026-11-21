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

private theorem constructive_prefix_30030 :
    ∀ M : ℕ, 2 ≤ M → M ≤ 30030 →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  intro M h2 h30030
  rcases eq_or_lt_of_le h2 with rfl | hgt2
  · exact ValidGoldbachEvenRules.goldbach_four
  · exact OtherLocalLawsAndLimits.constructive_small_prefix_goldbach_closure
      (Nat.succ_le_of_lt hgt2) h30030

/-- **Unconditional Constructive Ternary Goldbach Prefix Closure (`7 ≤ N_odd ≤ 60,063`, Zero Open Hypotheses):** -/
theorem constructive_small_prefix_ternary_goldbach_closure {N_odd : ℕ}
    (h7 : 7 ≤ N_odd) (h_hi : N_odd ≤ 60063) (hOdd : N_odd % 2 = 1) :
    IsThreeUnifiedPrimeSum N_odd := by
  rcases eq_or_lt_of_le h7 with rfl | hgt7
  · exact seven_is_three_prime_sum
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt7) with rfl | hgt8
    · exfalso; norm_num at hOdd
    · have h9 : 9 ≤ N_odd := Nat.succ_le_of_lt hgt8
      set E := N_odd - 3
      have hsub : E + 3 = N_odd := Nat.sub_add_cancel (by linarith)
      have hEven : E % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one E with h0 | h1
        · exact h0
        · exfalso
          have hm := congrArg (· % 2) hsub
          rw [Nat.add_mod, h1, hOdd] at hm; norm_num at hm
      have h2M : 2 * (E / 2) = E :=
        limits.EvenToMidpointRelationships.even_eq_two_mul_midpointOf hEven
      obtain ⟨G⟩ := constructive_prefix_30030 (E / 2) (by linarith) (by linarith)
      rw [h2M] at G
      exact ⟨3, G.p₁, G.p₂, Nat.prime_three, G.hp₁, G.hp₂, by linarith [G.h_sum]⟩

/-- **Single-Premise Ternary Goldbach Capstone from `FubiniFlickerMarginAbove 30030` (`HYP-GB-01`):** -/
theorem ternary_goldbach_from_constructive_base_and_fubini_flicker
    (h_asymp : ExactFlickerGeneralizedGoldbachBinary.FubiniFlickerMarginAbove 30030) :
    ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd := by
  refine ternary_goldbach_of_binary_goldbach fun E h4 hEven => ?_
  obtain ⟨p₁, p₂, hp1, hp2, hle, hsum⟩ :=
    ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_prefix_and_fubini_flicker
      constructive_prefix_30030 h_asymp E h4 hEven
  exact ⟨{ p₁ := p₁, p₂ := p₂, hp₁ := hp1, hp₂ := hp2, h_le := hle, h_sum := hsum }⟩

/-- **Single-Premise Ternary Goldbach Capstone from `ZeroSlackQuotientShearPeanoMarginAbove 30030 s` (`HYP-GB-02`):** -/
theorem ternary_goldbach_from_constructive_base_and_quotient_shear_bisection
    {s : ℕ} (hs1 : 1 ≤ s)
    (h_qs : ExactFlickerGeneralizedGoldbachBinary.ZeroSlackQuotientShearPeanoMarginAbove 30030 s) :
    ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd := by
  refine ternary_goldbach_of_binary_goldbach fun E h4 hEven => ?_
  obtain ⟨p₁, p₂, hp1, hp2, hle, hsum⟩ :=
    ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_prefix_and_quotient_shear_bisection
      hs1 constructive_prefix_30030 h_qs E h4 hEven
  exact ⟨{ p₁ := p₁, p₂ := p₂, hp₁ := hp1, hp₂ := hp2, h_le := hle, h_sum := hsum }⟩

/-- **Single-Premise Ternary Goldbach Capstone from `FiveTermMURMarginAbove 30030` (`HYP-GB-03`):** -/
theorem ternary_goldbach_from_constructive_base_and_fiveTerm_mur_recovery
    (h_mur5 : ExactFlickerGeneralizedGoldbachBinary.FiveTermMURMarginAbove 30030) :
    ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd := by
  refine ternary_goldbach_of_binary_goldbach fun E h4 hEven => ?_
  obtain ⟨p₁, p₂, hp1, hp2, hle, hsum⟩ :=
    ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_lowerPrefix_and_fiveTerm_mur_recovery
      (by norm_num : 13 ≤ 30030)
      (fun M h14 hhi => constructive_prefix_30030 M (by linarith) hhi) h_mur5 E h4 hEven
  exact ⟨{ p₁ := p₁, p₂ := p₂, hp₁ := hp1, hp₂ := hp2, h_le := hle, h_sum := hsum }⟩

/-- **Single-Premise Ternary Goldbach Capstone from `FTDMFlickerSelectorMarginAbove A 30030` (`HYP-GB-04`):** -/
theorem ternary_goldbach_from_constructive_base_and_ftdm_selector
    {A : ℕ} (hA : 1 ≤ A)
    (h_sel : ExactFlickerGeneralizedGoldbachBinary.FTDMFlickerSelectorMarginAbove A 30030) :
    ∀ N_odd : ℕ, 7 ≤ N_odd → N_odd % 2 = 1 → IsThreeUnifiedPrimeSum N_odd := by
  refine ternary_goldbach_of_binary_goldbach fun E h4 hEven => ?_
  obtain ⟨p₁, p₂, hp1, hp2, hle, hsum⟩ :=
    ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_ftdm_flicker_selector_deconstruction
      hA Nat.one_pos constructive_prefix_30030 h_sel E h4 hEven
  exact ⟨{ p₁ := p₁, p₂ := p₂, hp₁ := hp1, hp₂ := hp2, h_le := hle, h_sum := hsum }⟩

end
end ExactFlickerTheorem.Goldbach.TernaryCrossover
