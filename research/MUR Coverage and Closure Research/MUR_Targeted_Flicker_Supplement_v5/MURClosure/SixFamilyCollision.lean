import MURClosure.NativePvenCofactor
import ExactSpecies.SixRail_EvenSpecies
import FlickerWaveform.PrimeFlicker_Definitions

/-!
# Six-family collision caps in a physical reciprocal window

The rail set is the kernel's existing {1,5,7,11}; no new species classifier
is introduced.  A cofactor residue is retained exactly when a donor rail can
complete it to the actual target residue.  The cap counts every retained slot
in the clipped quotient interval, using the kernel's shifted clocks.

This is an upper bound on selected prime-donor losses.  Slot admissibility
does not assert primality, and a period count is never substituted for the
count in the actual interval.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.Topologies.PrimeModularSignatures
open ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies
open ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions

/-- Cofactor unit residues compatible with a unit donor at the target E. -/
def cofactorCollisionResidues (E p : ℕ) : Finset ℕ :=
  mod12UnitRailsFinset.filter fun r =>
    ∃ s ∈ mod12UnitRailsFinset, (s + (p % 12) * r) % 12 = E % 12

/-- Retained quotient slots, with the original physical product clipping. -/
def cofactorCollisionSlots (E L U p : ℕ) : Finset ℕ :=
  (cofactorSlots L U p).filter fun k => k % 12 ∈ cofactorCollisionResidues E p

/-- Exact clock sum, including the starting phase and the last partial period. -/
def cofactorCollisionClockCount (E L U p : ℕ) : ℕ :=
  ∑ r ∈ cofactorCollisionResidues E p,
    shiftedClockCountNat 1 12 (lowerCofactor L p)
      (U / p + 1 - lowerCofactor L p) (-(r : ℤ))

private theorem unitResidue_lt_twelve {r : ℕ} (hr : r ∈ mod12UnitRailsFinset) :
    r < 12 := by
  simp only [mod12UnitRailsFinset, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

/-- Every selected residue is a unit rail, so its clock uses the canonical phase. -/
theorem cofactorCollisionResidues_subset (E p : ℕ) :
    cofactorCollisionResidues E p ⊆ mod12UnitRailsFinset :=
  Finset.filter_subset _ _

/-- Physical addition establishes collision membership without subtraction aliases. -/
theorem cofactorResidue_mem_of_sum {E p k a : ℕ}
    (hk : k % 12 ∈ mod12UnitRailsFinset)
    (ha : a % 12 ∈ mod12UnitRailsFinset) (hsum : a + p * k = E) :
    k % 12 ∈ cofactorCollisionResidues E p := by
  refine Finset.mem_filter.mpr ⟨hk, a % 12, ha, ?_⟩
  calc
    (a % 12 + (p % 12) * (k % 12)) % 12 = (a + p * k) % 12 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    _ = E % 12 := congrArg (· % 12) hsum

/-- A guarded reflected prime donor selects one of the compatible residues. -/
theorem cofactorResidue_mem_of_prime_donor {E p k : ℕ}
    (hk : k.Coprime 6) (hpk : p * k ≤ E)
    (ha : (E - p * k).Prime) (ha7 : 7 ≤ E - p * k) :
    k % 12 ∈ cofactorCollisionResidues E p := by
  apply cofactorResidue_mem_of_sum
    (rough_purePk_mod12_rail_determined_by_factors hk)
    (prime_mod_twelve_mem_unitRails ha (by linarith))
  exact Nat.sub_add_cancel hpk

/-- On the two three-divisible even rails every unit cofactor residue survives. -/
theorem cofactorCollisionResidues_eq_units_of_threeven {E p : ℕ}
    (hp : p.Coprime 6) (hE : E % 12 = 0 ∨ E % 12 = 6) :
    cofactorCollisionResidues E p = mod12UnitRailsFinset := by
  have hpR := rough_purePk_mod12_rail_determined_by_factors hp
  simp only [mod12UnitRailsFinset, Finset.mem_insert, Finset.mem_singleton] at hpR
  rcases hpR with hpR | hpR | hpR | hpR <;>
    rcases hE with hE | hE <;>
    norm_num [cofactorCollisionResidues, mod12UnitRailsFinset, hpR, hE,
      Finset.filter_insert, Finset.filter_singleton]

/-- Four compatible classes for E = 0 or 6 modulo 12. -/
theorem card_cofactorCollisionResidues_threeven {E p : ℕ}
    (hp : p.Coprime 6) (hE : E % 12 = 0 ∨ E % 12 = 6) :
    (cofactorCollisionResidues E p).card = 4 := by
  rw [cofactorCollisionResidues_eq_units_of_threeven hp hE]
  norm_num [mod12UnitRailsFinset]

/-- Two compatible classes for each of the four non-three-divisible even rails. -/
theorem card_cofactorCollisionResidues_nonThreeven {E p : ℕ}
    (hp : p.Coprime 6)
    (hE : E % 12 = 2 ∨ E % 12 = 4 ∨ E % 12 = 8 ∨ E % 12 = 10) :
    (cofactorCollisionResidues E p).card = 2 := by
  have hpR := rough_purePk_mod12_rail_determined_by_factors hp
  simp only [mod12UnitRailsFinset, Finset.mem_insert, Finset.mem_singleton] at hpR
  rcases hpR with hpR | hpR | hpR | hpR <;>
    rcases hE with hE | hE | hE | hE <;>
    norm_num [cofactorCollisionResidues, mod12UnitRailsFinset, hpR, hE,
      Finset.filter_insert, Finset.filter_singleton]

/-- The six native even residues give the exact four-or-two local class count. -/
theorem card_cofactorCollisionResidues {E p : ℕ}
    (hp : p.Coprime 6) (hEven : E % 2 = 0) :
    (cofactorCollisionResidues E p).card = if 3 ∣ E then 4 else 2 := by
  have hEven12 : (E % 12) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd E (by norm_num : 2 ∣ 12)]
    exact hEven
  have hThree12 : 3 ∣ E ↔ (E % 12) % 3 = 0 := by
    rw [Nat.mod_mod_of_dvd E (by norm_num : 3 ∣ 12)]
    exact Nat.dvd_iff_mod_eq_zero
  have hLt : E % 12 < 12 := Nat.mod_lt E (by norm_num)
  interval_cases hR : E % 12 <;> norm_num [hR] at hEven12 <;>
    norm_num [hR] at hThree12
  · rw [card_cofactorCollisionResidues_threeven hp (Or.inl hR)]
    simp [hThree12]
  · rw [card_cofactorCollisionResidues_nonThreeven hp (Or.inl hR)]
    simp [hThree12]
  · rw [card_cofactorCollisionResidues_nonThreeven hp (Or.inr (Or.inl hR))]
    simp [hThree12]
  · rw [card_cofactorCollisionResidues_threeven hp (Or.inr hR)]
    simp [hThree12]
  · rw [card_cofactorCollisionResidues_nonThreeven hp (Or.inr (Or.inr (Or.inl hR)))]
    simp [hThree12]
  · rw [card_cofactorCollisionResidues_nonThreeven hp (Or.inr (Or.inr (Or.inr hR)))]
    simp [hThree12]

/-- The same four-or-two count, dispatched by the kernel's native even classifier. -/
theorem card_cofactorCollisionResidues_nativeFamily {E p : ℕ}
    (hp : p.Coprime 6) (hEven : E % 2 = 0) (hE6 : 6 ≤ E) :
    (cofactorCollisionResidues E p).card =
      if ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies.evenRailOf E =
          some .E_R0 ∨
        ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies.evenRailOf E =
          some .E_R6 then 4 else 2 := by
  rw [card_cofactorCollisionResidues hp hEven]
  have hEven12 : (E % 12) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd E (by norm_num : 2 ∣ 12)]
    exact hEven
  have hThree12 : 3 ∣ E ↔ (E % 12) % 3 = 0 := by
    rw [Nat.mod_mod_of_dvd E (by norm_num : 3 ∣ 12)]
    exact Nat.dvd_iff_mod_eq_zero
  have hLt : E % 12 < 12 := Nat.mod_lt E (by norm_num)
  have hNonzero : E ≠ 0 := by linarith
  have hNotSmall : ¬ E < 6 := not_lt.mpr hE6
  interval_cases hR : E % 12 <;> norm_num [hR] at hEven12 <;>
    norm_num [hR] at hThree12 <;>
    simp [ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies.evenRailOf,
      hEven, hR, hNonzero, hNotSmall, hThree12]

private theorem cofactorSlots_eq_halfOpen (L U p : ℕ) :
    cofactorSlots L U p =
      Finset.Ico (lowerCofactor L p)
        (lowerCofactor L p + (U / p + 1 - lowerCofactor L p)) := by
  by_cases h : lowerCofactor L p ≤ U / p + 1
  · rw [Nat.add_sub_of_le h]
    ext k
    simp only [cofactorSlots, Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  · have hrev : U / p + 1 ≤ lowerCofactor L p := le_of_lt (lt_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le hrev, Nat.add_zero, Finset.Ico_self]
    exact Finset.Icc_eq_empty_of_lt (by linarith)

private theorem mod_twelve_eq_iff_clock {k r : ℕ} (hr : r < 12) :
    k % 12 = r ↔ (12 : ℤ) ∣ (1 : ℤ) * (k : ℤ) + -(r : ℤ) := by
  simp only [one_mul, ← sub_eq_add_neg]
  have hd : r % 12 = k % 12 ↔ (12 : ℤ) ∣ (k : ℤ) - (r : ℤ) := by
    simpa only [Nat.ModEq, Nat.cast_ofNat] using
      (Nat.modEq_iff_dvd (n := 12) (a := r) (b := k))
  rw [← hd]
  rw [Nat.mod_eq_of_lt hr, eq_comm]

/-- Exact finite count, not a density approximation. -/
theorem card_cofactorCollisionSlots (E L U p : ℕ) :
    (cofactorCollisionSlots E L U p).card = cofactorCollisionClockCount E L U p := by
  unfold cofactorCollisionSlots cofactorCollisionClockCount
  rw [← Finset.sum_card_fiberwise_eq_card_filter (cofactorSlots L U p)
    (cofactorCollisionResidues E p) (fun k => k % 12)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [cofactorSlots_eq_halfOpen]
  rw [(shiftedClockCountNat_eq_intFloor_and_card (A := 1) (m := 12)
    (t_0 := lowerCofactor L p) (J := U / p + 1 - lowerCofactor L p)
    (-(r : ℤ)) (by norm_num)).2]
  congr 1
  apply Finset.filter_congr
  intro k _
  exact mod_twelve_eq_iff_clock
    (unitResidue_lt_twelve (cofactorCollisionResidues_subset E p hr))

private theorem shifted_unit_clock_eq_floor {r : ℕ} (lo len : ℕ) (hr : r < 12) :
    shiftedClockCountNat 1 12 lo len (-(r : ℤ)) =
      (lo + len + 11 - r) / 12 - (lo + 11 - r) / 12 := by
  have hrZ : (r : ℤ) < 12 := by exact_mod_cast hr
  have hA : Nat.gcdA 1 12 = 1 := by
    unfold Nat.gcdA Nat.xgcd
    rw [Nat.xgcdAux_rec (by norm_num : 0 < 1)]
    norm_num
  have hphase : clockPhaseNat 1 12 (-(r : ℤ)) = r := by
    unfold clockPhaseNat clockPhaseInt clockPeriod
    norm_num [hA, Int.emod_eq_of_lt (Int.natCast_nonneg r) hrZ]
  unfold shiftedClockCountNat
  rw [hphase]
  norm_num [clockPeriod, Nat.add_sub_assoc]

/-- An explicit quotient formula for the same clipped count, with both tails retained. -/
theorem cofactorCollisionClockCount_eq_floor_sum (E L U p : ℕ) :
    cofactorCollisionClockCount E L U p =
      ∑ r ∈ cofactorCollisionResidues E p,
        ((lowerCofactor L p + (U / p + 1 - lowerCofactor L p) + 11 - r) / 12 -
          (lowerCofactor L p + 11 - r) / 12) := by
  apply Finset.sum_congr rfl
  intro r hr
  exact shifted_unit_clock_eq_floor _ _
    (unitResidue_lt_twelve (cofactorCollisionResidues_subset E p hr))

/-- The collision cap always refines the unrestricted reciprocal slot cap. -/
theorem cofactorCollisionClockCount_le_slots (E L U p : ℕ) :
    cofactorCollisionClockCount E L U p ≤ U / p + 1 - lowerCofactor L p := by
  rw [← card_cofactorCollisionSlots]
  calc
    (cofactorCollisionSlots E L U p).card ≤ (cofactorSlots L U p).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = U / p + 1 - lowerCofactor L p := Nat.card_Icc _ _

/-- Any selected rough cofactor row facing certified high prime donors inherits the cap. -/
theorem selected_cofactor_card_le_collisionClock
    (S : Finset ℕ) (E L U p : ℕ)
    (hS : S ⊆ cofactorSlots L U p)
    (hk : ∀ k ∈ S, k.Coprime 6)
    (hpk : ∀ k ∈ S, p * k ≤ E)
    (ha : ∀ k ∈ S, (E - p * k).Prime)
    (ha7 : ∀ k ∈ S, 7 ≤ E - p * k) :
    S.card ≤ cofactorCollisionClockCount E L U p := by
  rw [← card_cofactorCollisionSlots]
  apply Finset.card_le_card
  intro k h
  exact Finset.mem_filter.mpr
    ⟨hS h, cofactorResidue_mem_of_prime_donor (hk k h) (hpk k h) (ha k h) (ha7 k h)⟩

/-- The prime cofactor specialization retains its actual donor bank. -/
theorem alignedCofactors_subset_collisionSlots
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ) (hp5 : 5 ≤ p)
    (hD : ∀ a ∈ D, a.Prime) (hD7 : ∀ a ∈ D, 7 ≤ a) :
    alignedCofactors E D L U p ⊆ cofactorCollisionSlots E L U p := by
  intro q hq
  obtain ⟨hqP, hqE, hqD⟩ := Finset.mem_filter.mp hq
  have hp : 0 < p := by linarith
  obtain ⟨hqPrime, hpq, hL, hU⟩ := (mem_primeCofactors hp).mp hqP
  refine Finset.mem_filter.mpr ⟨(mem_cofactorSlots hp).mpr ⟨hpq, hL, hU⟩, ?_⟩
  apply cofactorResidue_mem_of_sum
    (prime_mod_twelve_mem_unitRails hqPrime (hp5.trans hpq))
    (prime_mod_twelve_mem_unitRails (hD _ hqD) (by have := hD7 _ hqD; linarith))
  exact Nat.sub_add_cancel hqE

/-- A usable aligned semiprime-loss bound in the six-family collision clocks. -/
theorem card_alignedCofactors_le_collisionClock
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ) (hp5 : 5 ≤ p)
    (hD : ∀ a ∈ D, a.Prime) (hD7 : ∀ a ∈ D, 7 ≤ a) :
    (alignedCofactors E D L U p).card ≤ cofactorCollisionClockCount E L U p := by
  rw [← card_cofactorCollisionSlots]
  exact Finset.card_le_card (alignedCofactors_subset_collisionSlots E D L U p hp5 hD hD7)

/-- The prime-count cap and the collision cap are both retained. -/
theorem card_alignedCofactors_le_primeCount_min_collisionClock
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ) (hp5 : 5 ≤ p)
    (hD : ∀ a ∈ D, a.Prime) (hD7 : ∀ a ∈ D, 7 ≤ a) :
    (alignedCofactors E D L U p).card ≤
      min (Nat.primeCounting (U / p) - Nat.primeCounting (lowerCofactor L p - 1))
        (cofactorCollisionClockCount E L U p) := by
  apply le_min
  · rw [← card_primeCofactors L U p]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · exact card_alignedCofactors_le_collisionClock E D L U p hp5 hD hD7

/-- Existing row caps remain available together with the exact collision cap. -/
theorem aligned_collision_cap_min
    (E : ℕ) (D : Finset ℕ) (L U p c : ℕ) (hp5 : 5 ≤ p)
    (hD : ∀ a ∈ D, a.Prime) (hD7 : ∀ a ∈ D, 7 ≤ a)
    (hc : (alignedCofactors E D L U p).card ≤ c) :
    (alignedCofactors E D L U p).card ≤ min c (cofactorCollisionClockCount E L U p) :=
  le_min hc (card_alignedCofactors_le_collisionClock E D L U p hp5 hD hD7)

/-- Sum the refined caps over disjoint prime owners to bound actual lost donor addresses. -/
theorem card_semiprimeDonorLosses_le_collision_sum
    (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (hDle : ∀ a ∈ D, a ≤ E)
    (hD : ∀ a ∈ D, a.Prime) (hD7 : ∀ a ∈ D, 7 ≤ a)
    (hOwners : ∀ p ∈ owners, p.Prime) (hOwners5 : ∀ p ∈ owners, 5 ≤ p) :
    (semiprimeDonorLosses E D owners L U).card ≤
      ∑ p ∈ owners,
        min (Nat.primeCounting (U / p) - Nat.primeCounting (lowerCofactor L p - 1))
          (cofactorCollisionClockCount E L U p) := by
  rw [card_semiprimeDonorLosses_eq_sum E D owners L U hDle hOwners]
  exact Finset.sum_le_sum fun p hp =>
    card_alignedCofactors_le_primeCount_min_collisionClock E D L U p
      (hOwners5 p hp) hD hD7

private theorem coprime_six_of_high_minFac {n : ℕ} (hn : 5 ≤ n.minFac) :
    n.Coprime 6 := by
  have h2 : n.Coprime 2 :=
    Nat.coprime_of_lt_minFac (by norm_num) (by linarith)
  have h3 : n.Coprime 3 :=
    Nat.coprime_of_lt_minFac (by norm_num) (by linarith)
  exact h2.mul_right h3

/-- Every certified prime owner from five onwards is a unit modulo six. -/
theorem prime_owner_coprime_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p.Coprime 6 := by
  have h2 : p.Coprime 2 :=
    Nat.coprime_of_lt_prime (by norm_num) (by linarith) hp
  have h3 : p.Coprime 3 :=
    Nat.coprime_of_lt_prime (by norm_num) (by linarith) hp
  exact h2.mul_right h3

/-- Native ownership excludes factors two and three from every cofactor, at every rank. -/
theorem ownedPvenCofactor_coprime_six {L U p k : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hk : k ∈ ownedPvenCofactors L U p) :
    k.Coprime 6 := by
  have hmin : (p * k).minFac = p :=
    (mem_nativeOwnedCompositeWindow.mp ((mem_ownedPvenCofactors_iff_product hp).mp hk)).2.2.2.2
  have hprod : (p * k).Coprime 6 := coprime_six_of_high_minFac (by rw [hmin]; exact hp5)
  exact hprod.coprime_dvd_left (dvd_mul_left k p)

/-- The collision filter covers the full native owned tail, including composite cofactors. -/
theorem alignedOwnedPvenCofactors_subset_collisionSlots
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : ∀ a ∈ D, a.Prime) (hD7 : ∀ a ∈ D, 7 ≤ a) :
    alignedOwnedPvenCofactors E D L U p ⊆ cofactorCollisionSlots E L U p := by
  intro k hk
  obtain ⟨hkOwned, hkE, hkD⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hkOwned).1,
      cofactorResidue_mem_of_prime_donor
        (ownedPvenCofactor_coprime_six hp hp5 hkOwned) hkE (hD _ hkD) (hD7 _ hkD)⟩

/-- An exact-clock upper bound on the full native owned cofactor row. -/
theorem card_alignedOwnedPvenCofactors_le_collisionClock
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : ∀ a ∈ D, a.Prime) (hD7 : ∀ a ∈ D, 7 ≤ a) :
    (alignedOwnedPvenCofactors E D L U p).card ≤ cofactorCollisionClockCount E L U p := by
  rw [← card_cofactorCollisionSlots]
  exact Finset.card_le_card
    (alignedOwnedPvenCofactors_subset_collisionSlots E D L U p hp hp5 hD hD7)

/-- The full owner-gate count is retained. Sources two and three are outside this unit-row claim. -/
theorem card_alignedOwnedPvenCofactors_le_owned_min_collisionClock
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : ∀ a ∈ D, a.Prime) (hD7 : ∀ a ∈ D, 7 ≤ a) :
    (alignedOwnedPvenCofactors E D L U p).card ≤
      min (ownedPvenCofactors L U p).card (cofactorCollisionClockCount E L U p) := by
  exact le_min (Finset.card_le_card (Finset.filter_subset _ _))
    (card_alignedOwnedPvenCofactors_le_collisionClock E D L U p hp hp5 hD hD7)

/-- The same full-rank cap counts actual lost prime-donor addresses. -/
theorem card_ownedPvenDonorLosses_le_owned_min_collisionClock
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : ∀ a ∈ D, a.Prime) (hD7 : ∀ a ∈ D, 7 ≤ a) :
    (ownedPvenDonorLosses E D L U p).card ≤
      min (ownedPvenCofactors L U p).card (cofactorCollisionClockCount E L U p) := by
  rw [card_ownedPvenDonorLosses E D L U p hp]
  exact card_alignedOwnedPvenCofactors_le_owned_min_collisionClock E D L U p hp hp5 hD hD7

end FiveUP.MUR.ReciprocalCofactor

