module

public import Goldbach.limits.EvenToMidpointRelationships
public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.limits.EvenToPrimeComplementRelationships

@[expose] public section

theorem prime_not_dvd_even_imp_complement_coprime {E p₁ : ℕ}
    (hp₁ : Nat.Prime p₁) (h_lt : p₁ < E) (h_ndvd : ¬ (p₁ ∣ E)) :
    Nat.Coprime (E - p₁) p₁ := by
  refine (hp₁.coprime_iff_not_dvd.mpr fun hd => h_ndvd ?_).symm
  have hsum : E - p₁ + p₁ = E := Nat.sub_add_cancel (le_of_lt h_lt)
  exact hsum ▸ dvd_add hd (dvd_refl p₁)

theorem prime_dvd_even_reflection_trap {E p₁ : ℕ}
    (_hp₁ : Nat.Prime p₁) (hp3 : 3 ≤ p₁) (h_lt : 2 * p₁ < E) (h_dvd : p₁ ∣ E) :
    p₁ ∣ (E - p₁) ∧ ¬ Nat.Prime (E - p₁) := by
  obtain ⟨k, rfl⟩ := h_dvd
  have hk_gt2 : 2 < k := by nlinarith
  have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel (by linarith)
  have hdiff : p₁ * k - p₁ = p₁ * (k - 1) := by
    apply Nat.sub_eq_of_eq_add
    calc
      p₁ * k = p₁ * (k - 1 + 1) := by rw [hk_sub]
      _ = p₁ * (k - 1) + p₁ := by ring
  rw [hdiff]
  refine ⟨dvd_mul_right p₁ (k - 1), fun hpr => ?_⟩
  rcases (Nat.dvd_prime hpr).mp (dvd_mul_right p₁ (k - 1)) with h1 | heq
  · linarith
  · have hk2 : 2 ≤ k - 1 := by linarith
    have hmul : 2 * p₁ ≤ p₁ * (k - 1) := by nlinarith
    linarith

/-- **`Primes Minus One Modulo` p. 13 §§1–2: Threeven `6k ± 1` Stream Sync vs. Non-Threeven Mod-3 Stream Halving:** -/
theorem threeven_stream_sync_and_nonThreeven_mod3_halving
    {E x : ℕ} (hEven : E % 2 = 0) (hx_lt : x < E) (hx6 : Nat.Coprime x 6) :
    (E % 6 = 0 → Nat.Coprime (E - x) 6) ∧
    (E % 6 = 2 → (x % 6 = 5 → 3 ∣ (E - x)) ∧ (x % 6 = 1 → (E - x) % 6 = 1)) ∧
    (E % 6 = 4 → (x % 6 = 1 → 3 ∣ (E - x)) ∧ (x % 6 = 5 → (E - x) % 6 = 5)) := by
  have hx2 : ¬ (2 ∣ x) := fun h2 =>
    Nat.prime_two.not_dvd_one (hx6.gcd_eq_one ▸ Nat.dvd_gcd h2 ⟨3, rfl⟩)
  have hx3 : ¬ (3 ∣ x) := fun h3 =>
    Nat.prime_three.not_dvd_one (hx6.gcd_eq_one ▸ Nat.dvd_gcd h3 ⟨2, rfl⟩)
  have hsum : (E - x) + x = E := Nat.sub_add_cancel (le_of_lt hx_lt)
  have hE_div6 := Nat.div_add_mod E 6
  have hx_div6 := Nat.div_add_mod x 6
  refine ⟨?_, ?_, ?_⟩
  · intro hE6
    have hnd2 : ¬ (2 ∣ E - x) := fun hd2 => hx2 (by
      obtain ⟨u, hu⟩ := hd2
      obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hEven
      exact ⟨v - u, by
        have hle : u ≤ v := by nlinarith
        have hv_sub : v - u + u = v := Nat.sub_add_cancel hle
        nlinarith⟩)
    have hnd3 : ¬ (3 ∣ E - x) := fun hd3 => hx3 (by
      obtain ⟨u, hu⟩ := hd3
      have h3E : 3 ∣ E := ⟨2 * (E / 6), by rw [hE6, add_zero] at hE_div6; linarith⟩
      obtain ⟨v, hv⟩ := h3E
      exact ⟨v - u, by
        have hle : u ≤ v := by nlinarith
        have hv_sub : v - u + u = v := Nat.sub_add_cancel hle
        nlinarith⟩)
    have hcop2 : Nat.Coprime (E - x) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm
    have hcop3 : Nat.Coprime (E - x) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hnd3).symm
    simpa using hcop2.mul_right hcop3
  · intro hE2
    rw [hE2] at hE_div6
    refine ⟨fun hx5 => ?_, fun hx1 => ?_⟩
    · rw [hx5] at hx_div6
      have hq_lt : x / 6 + 1 ≤ E / 6 := by linarith
      have hq_sub : E / 6 - (x / 6 + 1) + (x / 6 + 1) = E / 6 := Nat.sub_add_cancel hq_lt
      have hdiff : E - x = 3 * (2 * (E / 6 - (x / 6 + 1)) + 1) := by linarith
      exact ⟨2 * (E / 6 - (x / 6 + 1)) + 1, hdiff⟩
    · rw [hx1] at hx_div6
      have hq_le : x / 6 ≤ E / 6 := by linarith
      have hq_sub : E / 6 - x / 6 + x / 6 = E / 6 := Nat.sub_add_cancel hq_le
      have hdiff : E - x = 1 + 6 * (E / 6 - x / 6) := by linarith
      rw [hdiff, Nat.add_mul_mod_self_left]
  · intro hE4
    rw [hE4] at hE_div6
    refine ⟨fun hx1 => ?_, fun hx5 => ?_⟩
    · rw [hx1] at hx_div6
      have hq_le : x / 6 ≤ E / 6 := by linarith
      have hq_sub : E / 6 - x / 6 + x / 6 = E / 6 := Nat.sub_add_cancel hq_le
      have hdiff : E - x = 3 * (2 * (E / 6 - x / 6) + 1) := by linarith
      exact ⟨2 * (E / 6 - x / 6) + 1, hdiff⟩
    · rw [hx5] at hx_div6
      have hq_lt : x / 6 + 1 ≤ E / 6 := by linarith
      have hq_sub : E / 6 - (x / 6 + 1) + (x / 6 + 1) = E / 6 := Nat.sub_add_cancel hq_lt
      have hdiff : E - x = 5 + 6 * (E / 6 - (x / 6 + 1)) := by linarith
      rw [hdiff, Nat.add_mul_mod_self_left]

/-- **`Primes Minus One Modulo` pp. 1–2: Four `(p - 1)` Mod-4 / Mod-6 Divisibility Buckets on Goldbach Prime Complements:** -/
theorem prime_complement_minus_one_four_divisibility_buckets {p : ℕ}
    (hp : p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) (hp3 : 3 < p) :
    (p % 12 = 1 ↔ (4 ∣ (p - 1) ∧ 6 ∣ (p - 1))) ∧
    (p % 12 = 5 ↔ (4 ∣ (p - 1) ∧ ¬ (6 ∣ (p - 1)))) ∧
    (p % 12 = 7 ↔ (¬ (4 ∣ (p - 1)) ∧ 6 ∣ (p - 1))) ∧
    (p % 12 = 11 ↔ (¬ (4 ∣ (p - 1)) ∧ ¬ (6 ∣ (p - 1)))) := by
  have hb :=
    (ExactSpecies.FourRailPrimeSpecies.primeMinusOne_fourBuckets_klein_semiprime_and_chiral_parity
      (a := 0) (b := 0) (z := 1) (ra := .R1) (rb := .R1)
      hp le_rfl (Nat.coprime_one_left 6)).2.1 hp3
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩

end
end ExactFlickerTheorem.Goldbach.limits.EvenToPrimeComplementRelationships
