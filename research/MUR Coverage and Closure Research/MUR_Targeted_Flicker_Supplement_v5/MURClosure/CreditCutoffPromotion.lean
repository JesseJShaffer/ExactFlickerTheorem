import MURClosure.JointPlacementCredit
import MURClosure.NativePromotionMUR
import MURClosure.CreditBankGrowth

/-!
# Native successive-prime admission and reflected least-factor credit

The native step has consecutive primes p_next < p_after. Extending the
contiguous credit bank through p_after inserts exactly that prime. Its
previously uncounted proper strikes are the actual reflected least-factor
row, with the square onset and physical upper-bank guards retained.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)

/-- The native consecutive-prime step admits exactly p_after to the bank
that already contains every prime through p_next. -/
theorem native_creditCutoff_after_eq_insert (s : PnPlusOneEvolutionStep) :
    derivedGeneratorFinset s.p_after = insert s.p_after (derivedGeneratorFinset s.p_next) := by
  ext q
  rw [mem_derivedGeneratorFinset_iff_prime, Finset.mem_insert,
    mem_derivedGeneratorFinset_iff_prime]
  constructor
  · rintro ⟨hqafter, hqprime⟩
    by_cases heq : q = s.p_after
    · exact Or.inl heq
    · have hlt : q < s.p_after := lt_of_le_of_ne hqafter heq
      have hqnext : q ≤ s.p_next := by
        by_contra hnot
        exact s.h_adj q (lt_of_not_ge hnot) hlt hqprime
      exact Or.inr ⟨hqnext, hqprime⟩
  · rintro (rfl | ⟨hqnext, hqprime⟩)
    · exact ⟨le_rfl, s.hp_after⟩
    · exact ⟨hqnext.trans s.h_lt.le, hqprime⟩

/-- Removing the entire preceding contiguous bank makes each new proper
strike belong exactly to the reflected least-factor row. No independence
of the overlapping divisibility strikes is assumed. -/
theorem native_creditCutoff_novel_eq_minFac_filter (s : PnPlusOneEvolutionStep)
    (E L U p : ℕ) :
    jointProperCredit E L U p s.p_after \
        jointCreditUnion E L U p (derivedGeneratorFinset s.p_next) =
      (jointOwnedCofactors E L U p).filter (fun k =>
        (E - p * k).minFac = s.p_after ∧ s.p_after * s.p_after ≤ E - p * k) := by
  ext k
  constructor
  · intro hk
    obtain ⟨hknew, hkold⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hkJ, hsquare, hdiv⟩ := Finset.mem_filter.mp hknew
    have hminle : (E - p * k).minFac ≤ s.p_after :=
      Nat.minFac_le_of_dvd s.hp_after.two_le hdiv
    have hn2 : 2 ≤ E - p * k := by nlinarith [s.hp_after.two_le]
    have hminprime : (E - p * k).minFac.Prime := Nat.minFac_prime (by linarith)
    have hmin : (E - p * k).minFac = s.p_after := by
      apply le_antisymm hminle
      by_contra hnot
      have hlt : (E - p * k).minFac < s.p_after := lt_of_not_ge hnot
      have hnext : (E - p * k).minFac ≤ s.p_next := by
        by_contra hnotnext
        exact s.h_adj _ (lt_of_not_ge hnotnext) hlt hminprime
      have hminsq : (E - p * k).minFac * (E - p * k).minFac ≤ E - p * k :=
        (Nat.mul_le_mul hminle hminle).trans hsquare
      exact hkold (Finset.mem_biUnion.mpr
        ⟨(E - p * k).minFac, mem_derivedGeneratorFinset_iff_prime.mpr ⟨hnext, hminprime⟩,
          Finset.mem_filter.mpr ⟨hkJ, hminsq, Nat.minFac_dvd (E - p * k)⟩⟩)
    exact Finset.mem_filter.mpr ⟨hkJ, hmin, hsquare⟩
  · intro hk
    obtain ⟨hkJ, hmin, hsquare⟩ := Finset.mem_filter.mp hk
    have hdiv : s.p_after ∣ E - p * k := hmin ▸ Nat.minFac_dvd (E - p * k)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hkJ, hsquare, hdiv⟩, ?_⟩
    intro hkold
    obtain ⟨q, hq, hkq⟩ := Finset.mem_biUnion.mp hkold
    obtain ⟨hqnext, hqprime⟩ := mem_derivedGeneratorFinset_iff_prime.mp hq
    have hqdiv := (Finset.mem_filter.mp hkq).2.2
    have hminle := Nat.minFac_le_of_dvd hqprime.two_le hqdiv
    rw [hmin] at hminle
    exact s.h_lt.not_ge (hminle.trans hqnext)

/-- On a physical reflected carrier above one, the proper square condition
is exactly the composite least-factor ownership condition. Prime seeds remain
outside the newly admitted credit. -/
theorem native_creditCutoff_novel_eq_owner (s : PnPlusOneEvolutionStep)
    (E L U p : ℕ)
    (hphys : ∀ k ∈ jointOwnedCofactors E L U p, 2 ≤ E - p * k) :
    jointProperCredit E L U p s.p_after \
        jointCreditUnion E L U p (derivedGeneratorFinset s.p_next) =
      jointComplementOwnerRow E L U p s.p_after := by
  rw [native_creditCutoff_novel_eq_minFac_filter]
  ext k
  constructor
  · intro hk
    obtain ⟨hkJ, hmin, hsquare⟩ := Finset.mem_filter.mp hk
    have hknew : k ∈ jointProperCredit E L U p s.p_after :=
      Finset.mem_filter.mpr ⟨hkJ, hsquare, hmin ▸ Nat.minFac_dvd (E - p * k)⟩
    exact Finset.mem_filter.mpr
      ⟨jointProperCredit_subset_rejected E L U p s.p_after s.hp_after hknew, hmin⟩
  · intro hk
    obtain ⟨hkX, hmin⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkJ, hnonprime⟩ := Finset.mem_filter.mp hkX
    have hnpos : 0 < E - p * k := (by norm_num : 0 < (2 : ℕ)).trans_le (hphys k hkJ)
    have hsquare : s.p_after * s.p_after ≤ E - p * k := by
      simpa only [pow_two, hmin] using Nat.minFac_sq_le_self hnpos hnonprime
    exact Finset.mem_filter.mpr ⟨hkJ, hmin, hsquare⟩

/-- The actual native upper-product interval proves the reflection guard;
successive credit admission is exactly its full reflected composite owner row. -/
theorem murUpper_native_creditCutoff_novel_eq_owner (s : PnPlusOneEvolutionStep)
    (M p : ℕ) (hM : 3 ≤ M) (hp : p.Prime) :
    jointProperCredit (2 * M) 3 (M - 1) p s.p_after \
        jointCreditUnion (2 * M) 3 (M - 1) p (derivedGeneratorFinset s.p_next) =
      jointComplementOwnerRow (2 * M) 3 (M - 1) p s.p_after := by
  apply native_creditCutoff_novel_eq_owner
  intro k hk
  have howned := jointOwnedCofactors_subset_owned _ _ _ _ hk
  have href := (murUpper_owned_reflection_bounds hM hp howned).2.1
  linarith

/-- The native upper-bank identification in the general admission API. -/
theorem murUpper_native_jointNovelCredit_eq_owner (s : PnPlusOneEvolutionStep)
    (M p : ℕ) (hM : 3 ≤ M) (hp : p.Prime) :
    jointNovelCredit (2 * M) 3 (M - 1) p (derivedGeneratorFinset s.p_next) s.p_after =
      jointComplementOwnerRow (2 * M) 3 (M - 1) p s.p_after := by
  exact murUpper_native_creditCutoff_novel_eq_owner s M p hM hp

/-- Successive contiguous credit banks gain exactly the physical reflected
least-factor row, with overlap already removed by the old bank. -/
theorem murUpper_native_creditCutoff_card_step (s : PnPlusOneEvolutionStep)
    (M p : ℕ) (hM : 3 ≤ M) (hp : p.Prime) :
    (jointCreditUnion (2 * M) 3 (M - 1) p (derivedGeneratorFinset s.p_after)).card =
      (jointComplementOwnerRow (2 * M) 3 (M - 1) p s.p_after).card +
        (jointCreditUnion (2 * M) 3 (M - 1) p (derivedGeneratorFinset s.p_next)).card := by
  rw [native_creditCutoff_after_eq_insert, jointCreditUnion_insert_card,
    murUpper_native_jointNovelCredit_eq_owner s M p hM hp]

end FiveUP.MUR.ReciprocalCofactor
