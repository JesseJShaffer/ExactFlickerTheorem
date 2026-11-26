module

public import Goldbach.GoldbachEvenSpecies
public import Operations.MUR.MURminWindowRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.ValidGoldbachEvenRules

@[expose] public section

theorem goldbach_four :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair 4) :=
  ⟨{ p₁ := 2, p₂ := 2, hp₁ := Nat.prime_two, hp₂ := Nat.prime_two, h_le := le_rfl, h_sum := rfl }⟩

theorem goldbach_six :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair 6) :=
  ⟨{ p₁ := 3, p₂ := 3, hp₁ := Nat.prime_three, hp₂ := Nat.prime_three, h_le := le_rfl, h_sum := rfl }⟩

theorem goldbach_or_residualMidpoint {M : ℕ} (hM : 3 ≤ M) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) ∨
    (4 ≤ M ∧ ¬ Nat.Prime M ∧ ¬ Nat.Prime (2 * M - 3)) := by
  rcases eq_or_lt_of_le hM with rfl | hgt3
  · exact Or.inl goldbach_six
  · have hM4 : 4 ≤ M := Nat.succ_le_of_lt hgt3
    by_cases hpM : Nat.Prime M
    · exact Or.inl ⟨{
        p₁ := M, p₂ := M, hp₁ := hpM, hp₂ := hpM, h_le := le_rfl, h_sum := (two_mul M).symm }⟩
    · by_cases hp3 : Nat.Prime (2 * M - 3)
      · have hsub : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
        exact Or.inl ⟨{
          p₁ := 3
          p₂ := 2 * M - 3
          hp₁ := Nat.prime_three
          hp₂ := hp3
          h_le := by linarith
          h_sum := by linarith
        }⟩
      · exact Or.inr ⟨hM4, hpM, hp3⟩

/-- **`Primes Minus One Modulo` pp. 41, 44–45: Exact `P_Lower` (`{2, 3, 5}`) Prefix Closure of `4 ≤ E ≤ 26`:** -/
theorem lower_prime_prefix_closes_four_through_twentysix {E : ℕ}
    (hEven : E % 2 = 0) (h4 : 4 ≤ E) (h26 : E ≤ 26) :
    ∃ p₁ p₂ : ℕ,
      ExactSpecies.FourRailPrimeSpecies.primeSubfamilyOf p₁ = some .P_Lower ∧
      p₁ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      p₂ ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      p₁ ≤ p₂ ∧ p₁ + p₂ = E := by
  have hdiv := Nat.div_add_mod E 2
  rw [hEven, add_zero] at hdiv
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, E = 2 * k := ⟨E / 2, hdiv.symm⟩
  have hk2 : 2 ≤ k := by linarith
  have hk13 : k ≤ 13 := by linarith
  have hsub2 : ExactSpecies.FourRailPrimeSpecies.primeSubfamilyOf 2 = some .P_Lower := rfl
  have hsub3 : ExactSpecies.FourRailPrimeSpecies.primeSubfamilyOf 3 = some .P_Lower := rfl
  have hsub5 : ExactSpecies.FourRailPrimeSpecies.primeSubfamilyOf 5 = some .P_Lower :=
    ExactSpecies.FourRailPrimeSpecies.five_in_lowerPrefix_and_rail_R5.2.2
  change ∃ p₁ p₂ : ℕ,
    ExactSpecies.FourRailPrimeSpecies.primeSubfamilyOf p₁ = some .P_Lower ∧
    Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≤ p₂ ∧ p₁ + p₂ = 2 * k
  rcases eq_or_lt_of_le hk2 with rfl | g2
  · exact ⟨2, 2, hsub2, Nat.prime_two, Nat.prime_two, le_rfl, rfl⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g2) with rfl | g3
    · exact ⟨3, 3, hsub3, Nat.prime_three, Nat.prime_three, le_rfl, rfl⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g3) with rfl | g4
      · exact ⟨3, 5, hsub3, Nat.prime_three, by norm_num, by norm_num, rfl⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g4) with rfl | g5
        · exact ⟨3, 7, hsub3, Nat.prime_three, by norm_num, by norm_num, rfl⟩
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g5) with rfl | g6
          · exact ⟨5, 7, hsub5, by norm_num, by norm_num, by norm_num, rfl⟩
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g6) with rfl | g7
            · exact ⟨3, 11, hsub3, Nat.prime_three, by norm_num, by norm_num, rfl⟩
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g7) with rfl | g8
              · exact ⟨3, 13, hsub3, Nat.prime_three, by norm_num, by norm_num, rfl⟩
              · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g8) with rfl | g9
                · exact ⟨5, 13, hsub5, by norm_num, by norm_num, by norm_num, rfl⟩
                · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g9) with rfl | g10
                  · exact ⟨3, 17, hsub3, Nat.prime_three, by norm_num, by norm_num, rfl⟩
                  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g10) with rfl | g11
                    · exact ⟨3, 19, hsub3, Nat.prime_three, by norm_num, by norm_num, rfl⟩
                    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g11) with rfl | g12
                      · exact ⟨5, 19, hsub5, by norm_num, by norm_num, by norm_num, rfl⟩
                      · have hk_eq : k = 13 := by linarith
                        subst hk_eq
                        exact ⟨3, 23, hsub3, Nat.prime_three, by norm_num, by norm_num, rfl⟩

/-- **One-Way Twin-Anchor Sufficiency Bridge (`E_R6 → E_R8` & `E_R0 → E_R2`, Referee Trap 1 Guard, pp. 14, 28, 45):** -/
theorem twin_anchor_bridge_E6_to_E8_and_E0_to_E2 {E p_minus p_plus : ℕ}
    (h_sum : p_minus + p_plus = E)
    (_hp_m : p_minus ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
    (hp_p : p_plus ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
    (h_twin : p_minus + 2 ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (E + 2)) := by
  rcases le_total (p_minus + 2) p_plus with hle | hge
  · exact ⟨{
      p₁ := p_minus + 2
      p₂ := p_plus
      hp₁ := h_twin
      hp₂ := hp_p
      h_le := hle
      h_sum := by linarith
    }⟩
  · exact ⟨{
      p₁ := p_plus
      p₂ := p_minus + 2
      hp₁ := hp_p
      hp₂ := h_twin
      h_le := hge
      h_sum := by linarith
    }⟩

end
end ExactFlickerTheorem.Goldbach.ValidGoldbachEvenRules
