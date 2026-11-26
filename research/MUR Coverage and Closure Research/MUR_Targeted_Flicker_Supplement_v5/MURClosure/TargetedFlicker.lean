import MURClosure.GeneralCofactorRows

/-!
# Target arithmetic in physical upper-strike budgets

A proper upper strike retains its source-square onset.  It may have a composite
cofactor of any rank.  Target-dividing prime sources can face only their own
prime donor seed; excluding that seed therefore removes the entire source row.
The aligned semiprime catalog already has the same seed rule, which is reused
below to remove these sources from its physical catalog and exact loss sum.

Mixed divisibility constraints are raw congruence conditions.  Their target-gcd
compatibility is necessary before adding square onsets, species, or clip filters.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

/-- The physical lower donor addresses struck properly on the reflected upper endpoint. -/
def upperProperStrikeDonors (E : ℕ) (D : Finset ℕ) (p : ℕ) : Finset ℕ :=
  D.filter (fun a => p * p ≤ E - a ∧ p ∣ E - a)

private theorem donor_dvd_of_reflected_dvd {E a p : ℕ}
    (haE : a ≤ E) (hE : p ∣ E) (hu : p ∣ E - a) : p ∣ a := by
  have hd := Nat.dvd_sub hE hu
  have hsub : E - (E - a) = a := Nat.sub_sub_self haE
  rwa [hsub] at hd

private theorem seed_absent_of_coprime {E p : ℕ} {D : Finset ℕ}
    (hp : p.Prime) (hE : p ∣ E) (hcop : ∀ a ∈ D, a.Coprime E) : p ∉ D := by
  intro hseed
  exact hp.not_dvd_one ((hcop p hseed).gcd_eq_one ▸
    Nat.dvd_gcd (dvd_refl p) hE)

/-- The square onset supplies the physical subtraction guard; no cofactor-rank bound is used. -/
theorem upperProperStrikeDonors_subset_seed (E : ℕ) (D : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (hE : p ∣ E) (hD : ∀ a ∈ D, a.Prime) :
    upperProperStrikeDonors E D p ⊆ {p} := by
  intro a ha
  obtain ⟨haD, hs, hd⟩ := Finset.mem_filter.mp ha
  have hpos : 0 < E - a := lt_of_lt_of_le (Nat.mul_pos hp.pos hp.pos) hs
  have haE : a ≤ E := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hpos)
  have hpa := donor_dvd_of_reflected_dvd haE hE hd
  exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp (hD a haD)).mp hpa).symm

/-- A target-dividing source loses at most one physical prime donor, even above cubic horizons. -/
theorem card_upperProperStrikeDonors_le_one (E : ℕ) (D : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (hE : p ∣ E) (hD : ∀ a ∈ D, a.Prime) :
    (upperProperStrikeDonors E D p).card ≤ 1 := by
  simpa using Finset.card_le_card (upperProperStrikeDonors_subset_seed E D p hp hE hD)

theorem upperProperStrikeDonors_eq_empty_of_seed_absent (E : ℕ) (D : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (hE : p ∣ E) (hD : ∀ a ∈ D, a.Prime) (hseed : p ∉ D) :
    upperProperStrikeDonors E D p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have heq := Finset.mem_singleton.mp
    (upperProperStrikeDonors_subset_seed E D p hp hE hD ha)
  exact hseed (heq ▸ (Finset.mem_filter.mp ha).1)

/-- Coprime donor addresses exclude a target-dividing proper source without a donor-primality premise. -/
theorem upperProperStrikeDonors_eq_empty_of_coprime (E : ℕ) (D : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (hE : p ∣ E) (hcop : ∀ a ∈ D, a.Coprime E) :
    upperProperStrikeDonors E D p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨haD, hs, hd⟩ := Finset.mem_filter.mp ha
  have hpos : 0 < E - a := lt_of_lt_of_le (Nat.mul_pos hp.pos hp.pos) hs
  have hpa := donor_dvd_of_reflected_dvd
    (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hpos)) hE hd
  exact hp.not_dvd_one ((hcop a haD).gcd_eq_one ▸ Nat.dvd_gcd hpa hE)

/-- The same coprime exclusion deletes an existing aligned prime-cofactor row. -/
theorem alignedCofactors_eq_empty_of_coprime (E : ℕ) (D : Finset ℕ) (L U p : ℕ)
    (hp : p.Prime) (hE : p ∣ E) (hcop : ∀ a ∈ D, a.Coprime E) :
    alignedCofactors E D L U p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨_, _, hqD⟩ := Finset.mem_filter.mp hq
  have hd : p ∣ E - p * q := Nat.dvd_sub hE (dvd_mul_right p q)
  exact hp.not_dvd_one ((hcop _ hqD).gcd_eq_one ▸ Nat.dvd_gcd hd hE)

/-- Seed exclusion removes target-dividing owners from the physical aligned catalog exactly. -/
theorem alignedProducts_eq_nonresonant_of_seed_absent
    (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (howners : ∀ p ∈ owners, p.Prime) (hD : ∀ a ∈ D, a.Prime)
    (hseed : ∀ p ∈ owners, p ∣ E → p ∉ D) :
    alignedProducts E D owners L U =
      alignedProducts E D (owners.filter (fun p => ¬ p ∣ E)) L U := by
  ext n
  simp only [alignedProducts, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hn⟩
    have hnot : ¬ p ∣ E := by
      intro hE
      have hz := alignedCofactors_eq_empty_of_seed_absent E D L U p
        (howners p hp) hE hD (hseed p hp hE)
      simp [alignedProductRow, hz] at hn
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hnot⟩, hn⟩
  · rintro ⟨p, hp, hn⟩
    exact ⟨p, (Finset.mem_filter.mp hp).1, hn⟩

/-- The existing exact donor-loss sum can omit every target-dividing source whose seed is excluded. -/
theorem card_semiprimeDonorLosses_eq_nonresonant_sum_of_seed_absent
    (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E) (howners : ∀ p ∈ owners, p.Prime)
    (hseed : ∀ p ∈ owners, p ∣ E → p ∉ D) :
    (semiprimeDonorLosses E D owners L U).card =
      ∑ p ∈ owners.filter (fun p => ¬ p ∣ E), (alignedCofactors E D L U p).card := by
  rw [card_semiprimeDonorLosses_eq_sum E D owners L U (fun a ha => (hD a ha).2) howners]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hE : p ∣ E
  · rw [ite_eq_right (not_not.mpr hE), alignedCofactors_eq_empty_of_seed_absent E D L U p
      (howners p hp) hE (fun a ha => (hD a ha).1) (hseed p hp hE)]
    rfl
  · rw [ite_eq_left hE]

theorem card_semiprimeDonorLosses_eq_nonresonant_sum_of_coprime
    (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E) (howners : ∀ p ∈ owners, p.Prime)
    (hcop : ∀ a ∈ D, a.Coprime E) :
    (semiprimeDonorLosses E D owners L U).card =
      ∑ p ∈ owners.filter (fun p => ¬ p ∣ E), (alignedCofactors E D L U p).card := by
  apply card_semiprimeDonorLosses_eq_nonresonant_sum_of_seed_absent E D owners L U hD howners
  intro p hp hE
  exact seed_absent_of_coprime (howners p hp) hE hcop

/-- Any joint raw divisibility hit has target-compatible shared modulus. -/
theorem gcd_dvd_target_of_mixed_divisibility {E a DL DU : ℕ}
    (haE : a ≤ E) (hl : DL ∣ a) (hu : DU ∣ E - a) : Nat.gcd DL DU ∣ E := by
  have hd := dvd_add (dvd_trans (Nat.gcd_dvd_left DL DU) hl)
    (dvd_trans (Nat.gcd_dvd_right DL DU) hu)
  simpa only [Nat.add_sub_of_le haE] using hd

/-- An incompatible mixed multistrike cell is empty before any additional physical filters. -/
theorem mixed_divisibility_filter_eq_empty (E : ℕ) (R : Finset ℕ) (DL DU : ℕ)
    (hR : ∀ a ∈ R, a ≤ E) (hincompatible : ¬ Nat.gcd DL DU ∣ E) :
    R.filter (fun a => DL ∣ a ∧ DU ∣ E - a) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨haR, hl, hu⟩ := Finset.mem_filter.mp ha
  exact hincompatible (gcd_dvd_target_of_mixed_divisibility (hR a haR) hl hu)

end FiveUP.MUR.ReciprocalCofactor
