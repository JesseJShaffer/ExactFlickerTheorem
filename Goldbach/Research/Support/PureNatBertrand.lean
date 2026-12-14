module

public import Goldbach.limits.PureNDyadicPrimeSupply

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.Support.PureNatBertrand

@[expose] public section

/-- Pure-`ℕ` Bertrand's postulate (`0` Mathlib analytic imports):
for every `1 ≤ n`, there exists a prime `p` with `n < p` and `p ≤ 2 * n`. -/
theorem exists_prime_lt_and_le_two_mul_pureNat (n : ℕ) (hn : 1 ≤ n) :
    ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n := by
  by_cases h100 : 100 ≤ n
  · have hM : 200 ≤ 2 * n := by linarith
    have hpos : 1 ≤ Goldbach.limits.PureNDyadicPrimeSupply.erdosDyadicPrimeFloor (2 * n) :=
      Goldbach.limits.PureNDyadicPrimeSupply.erdosDyadicPrimeFloor_pos_of_ge_200 hM
    have hcard :
        0 < (Goldbach.limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii
          (2 * n)).card :=
      lt_of_lt_of_le Nat.zero_lt_one
        (hpos.trans
          (Goldbach.limits.PureNDyadicPrimeSupply.erdosDyadicPrimeFloor_le_subHalfLowerPrimeRadii_card
            (2 * n)))
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard
    have hr_mem := Finset.mem_filter.mp hr
    have h2r_lt : 2 * r < 2 * n :=
      (Goldbach.limits.MidpointToPrimeComplementRelationships.mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime
        hr).1
    have hr_le : r ≤ 2 * n := by linarith
    have hsub : 2 * n - r + r = 2 * n := Nat.sub_add_cancel hr_le
    refine ⟨2 * n - r, hr_mem.2.2, by linarith, Nat.sub_le (2 * n) r⟩
  · have hn_lt : n < 100 := Nat.lt_of_not_ge h100
    rcases lt_or_ge n 2 with h2 | h2
    · exact ⟨2, Nat.prime_two, by linarith, by linarith⟩
    · rcases lt_or_ge n 3 with h3 | h3
      · exact ⟨3, Nat.prime_three, h3, by linarith⟩
      · rcases lt_or_ge n 5 with h5 | h5
        · exact ⟨5, by norm_num, h5, by linarith⟩
        · rcases lt_or_ge n 7 with h7 | h7
          · exact ⟨7, by norm_num, h7, by linarith⟩
          · rcases lt_or_ge n 13 with h13 | h13
            · exact ⟨13, by norm_num, h13, by linarith⟩
            · rcases lt_or_ge n 23 with h23 | h23
              · exact ⟨23, by norm_num, h23, by linarith⟩
              · rcases lt_or_ge n 43 with h43 | h43
                · exact ⟨43, by norm_num, h43, by linarith⟩
                · rcases lt_or_ge n 83 with h83 | h83
                  · exact ⟨83, by norm_num, h83, by linarith⟩
                  · exact ⟨163, by norm_num, by linarith, by linarith⟩

end
end ExactFlickerTheorem.Goldbach.Research.Support.PureNatBertrand
