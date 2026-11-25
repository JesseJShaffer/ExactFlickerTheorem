import MURClosure.PlacedProductBudget

/-!
# Reciprocal bounds for every proper source row

The cofactor interval applies without assuming that the cofactor is prime.
Thus it remains available through the full square cutoff.  Prime-cofactor
counts are a specialization, not a replacement for higher exact species.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

/-- All ordered cofactors in the physical product window, including composites. -/
def cofactorSlots (L U p : ℕ) : Finset ℕ :=
  Finset.Icc (lowerCofactor L p) (U / p)

/-- A proper source starts at its square, preserving the prime seed. -/
def properProductRow (L U p : ℕ) : Finset ℕ :=
  (Finset.Icc L U).filter (fun n => p * p ≤ n ∧ p ∣ n)

theorem mem_cofactorSlots {L U p q : ℕ} (hp : 0 < p) :
    q ∈ cofactorSlots L U p ↔ p ≤ q ∧ L ≤ p * q ∧ p * q ≤ U := by
  simp only [cofactorSlots, Finset.mem_Icc, cofactor_window_iff_div_bounds hp]

/-- Every proper source hit is represented by its actual quotient. -/
theorem properProductRow_eq_image (L U p : ℕ) (hp : 0 < p) :
    properProductRow L U p = (cofactorSlots L U p).image (p * ·) := by
  ext n
  simp only [properProductRow, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hL, hU⟩, hsq, ⟨q, rfl⟩⟩
    have hpq : p ≤ q := Nat.le_of_mul_le_mul_left hsq hp
    exact ⟨q, (mem_cofactorSlots hp).mpr ⟨hpq, hL, hU⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hpq, hL, hU⟩ := (mem_cofactorSlots hp).mp hq
    exact ⟨⟨hL, hU⟩, Nat.mul_le_mul_left p hpq, dvd_mul_right p q⟩

/-- Exact slot count for a full physical source row, with empty intervals handled. -/
theorem card_properProductRow (L U p : ℕ) (hp : 0 < p) :
    (properProductRow L U p).card = U / p + 1 - lowerCofactor L p := by
  rw [properProductRow_eq_image L U p hp]
  have hi : Set.InjOn (p * ·) (cofactorSlots L U p) := by
    intro q _ r _ heq
    exact Nat.mul_left_cancel hp heq
  rw [Finset.card_image_of_injOn hi]
  exact Nat.card_Icc _ _

/-- Any selected source row inherits the reciprocal slot cap without a cubic guard. -/
theorem selected_proper_row_card_le (S : Finset ℕ) (L U p : ℕ)
    (hp : 0 < p) (hS : S ⊆ Finset.Icc L U) :
    (S.filter (fun n => p * p ≤ n ∧ p ∣ n)).card ≤
      U / p + 1 - lowerCofactor L p := by
  rw [← card_properProductRow L U p hp]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hnS, hs, hd⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hS hnS, hs, hd⟩

/-- A stronger existing bound on the same selected row is always retained. -/
theorem selected_proper_row_card_le_min (S : Finset ℕ) (L U p k : ℕ)
    (hp : 0 < p) (hS : S ⊆ Finset.Icc L U)
    (hk : (S.filter (fun n => p * p ≤ n ∧ p ∣ n)).card ≤ k) :
    (S.filter (fun n => p * p ≤ n ∧ p ∣ n)).card ≤
      min k (U / p + 1 - lowerCofactor L p) := by
  exact le_min hk (selected_proper_row_card_le S L U p hp hS)

/-- If a source divides the target, at most one cofactor can face a prime donor. -/
theorem card_alignedCofactors_le_one_of_dvd (E : ℕ) (D : Finset ℕ) (L U p : ℕ)
    (hp : p.Prime) (hE : p ∣ E) (hD : ∀ a ∈ D, a.Prime) :
    (alignedCofactors E D L U p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro q hq r hr
  obtain ⟨_, hqE, hqD⟩ := Finset.mem_filter.mp hq
  obtain ⟨_, hrE, hrD⟩ := Finset.mem_filter.mp hr
  have hqseed := prime_reflection_of_owner_dvd_target hp hE (hD _ hqD)
  have hrseed := prime_reflection_of_owner_dvd_target hp hE (hD _ hrD)
  have heq : p * q = p * r := by omega
  exact Nat.mul_left_cancel hp.pos heq

/-- When the only possible prime seed is outside the donor bank, the row is empty. -/
theorem alignedCofactors_eq_empty_of_seed_absent (E : ℕ) (D : Finset ℕ) (L U p : ℕ)
    (hp : p.Prime) (hE : p ∣ E) (hD : ∀ a ∈ D, a.Prime) (hseed : p ∉ D) :
    alignedCofactors E D L U p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨_, _, hqD⟩ := Finset.mem_filter.mp hq
  have heq := prime_reflection_of_owner_dvd_target hp hE (hD _ hqD)
  exact hseed (heq ▸ hqD)

end FiveUP.MUR.ReciprocalCofactor
