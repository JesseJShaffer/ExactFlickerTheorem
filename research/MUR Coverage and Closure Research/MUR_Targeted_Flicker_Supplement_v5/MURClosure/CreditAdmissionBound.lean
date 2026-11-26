import MURClosure.CreditBankGrowth
import MURClosure.CreditCutoffPromotion
import Goldbach.Research.CatalanCorrelatedOwners

/-!
# Quantitative credit admission from the native first-owner cell

The existing cofactor owner is transported to its physical product.  The
native two-sided owner cell then has no lower-end veto: that ownership is
already exact.  Only earlier reflected sources are charged.  Their finite
counts retain the native signed clock phase and its gcd compatibility guard.
The resulting lower estimate bounds both new credit and usable cap gain;
no positive-margin premise is used to obtain it.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions
  (clockPeriod clockPhaseInt dvd_wave_iff_clock)
open ExactFlickerTheorem.Goldbach.Research.PairedFTDMWave (clockPulse_eq)

namespace AdmissionNative
export ExactFlickerTheorem.Goldbach.Research.CatalanCorrelatedOwners
  (rawJoint cleanJoint squareStrike vetoCount mem_cleanJoint t11_lower_le_cleanJoint)
end AdmissionNative

/-- The existing joint cofactor carrier at its actual lower endpoint. -/
def creditAdmissionProducts (E L U p : ℕ) : Finset ℕ :=
  (jointOwnedCofactors E L U p).image (p * ·)

/-- An earlier reflected source vetoes a physical proper-credit address. -/
def creditAdmissionVeto (E L U p r t : ℕ) : Finset ℕ :=
  (jointProperCredit E L U p r).filter (fun k => t ∣ E - p * k)

/-- Only earlier reflected sources remain in the native first-owner debit. -/
def creditAdmissionVetoCount (E L U p r : ℕ) : ℕ :=
  ∑ t ∈ derivedGeneratorFinset (r - 1), (creditAdmissionVeto E L U p r t).card

/-- An unconditional finite lower estimate, truncated at zero. -/
def creditAdmissionLowerBound (E L U p r : ℕ) : ℕ :=
  (jointProperCredit E L U p r).card - creditAdmissionVetoCount E L U p r

private theorem admission_product_owner {E L U p k : ℕ} (hp : p.Prime)
    (hk : k ∈ jointOwnedCofactors E L U p) :
    2 ≤ p * k ∧ ¬ (p * k).Prime ∧ (p * k).minFac = p := by
  have hn := mem_nativeOwnedCompositeWindow.mp
    ((mem_ownedPvenCofactors_iff_product hp).mp
      (jointOwnedCofactors_subset_owned E L U p hk))
  exact ⟨hn.1, hn.2.2.2.1, hn.2.2.2.2⟩

private theorem admission_image_card (p : ℕ) (hp : 0 < p) (S : Finset ℕ) :
    (S.image (p * ·)).card = S.card := by
  apply Finset.card_image_of_injOn
  intro k _ j _ h
  exact Nat.mul_left_cancel hp h

private theorem native_admission_raw_eq_image (A E L U p r : ℕ)
    (hp : p.Prime) (hr : r.Prime) :
    AdmissionNative.rawJoint A E (creditAdmissionProducts E L U p) p r =
      (jointProperCredit E L U p r).image (p * ·) := by
  ext a
  constructor
  · intro ha
    obtain ⟨haR, _, hrsq, hrpulse⟩ := Finset.mem_filter.mp ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp haR
    have hrd : r ∣ E - p * k := by
      simpa [clockPulse_eq hr.pos] using hrpulse
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
      ⟨hk, by simpa only [pow_two] using hrsq, hrd⟩, rfl⟩
  · intro ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hkJ, hrsq, hrd⟩ := Finset.mem_filter.mp hk
    have howned := jointOwnedCofactors_subset_owned E L U p hkJ
    have hpk := (mem_ownedPvenCofactors hp.pos).mp howned |>.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, hkJ, rfl⟩, ?_, ?_⟩
    · exact ⟨by simpa only [pow_two] using Nat.mul_le_mul_left p hpk,
        by simp [clockPulse_eq hp.pos, dvd_mul_right p k]⟩
    · exact ⟨by simpa only [pow_two] using hrsq, by simp [clockPulse_eq hr.pos, hrd]⟩

/-- The native clean physical cell is precisely the reflected LPF cofactor row. -/
theorem native_creditAdmission_clean_eq_image (A E L U p r : ℕ)
    (hp : p.Prime) (hr : r.Prime)
    (hphys : ∀ k ∈ jointOwnedCofactors E L U p, 2 ≤ E - p * k) :
    AdmissionNative.cleanJoint A E (creditAdmissionProducts E L U p) p r =
      (jointComplementOwnerRow E L U p r).image (p * ·) := by
  ext a
  constructor
  · intro ha
    have haR : a ∈ creditAdmissionProducts E L U p :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1
    obtain ⟨k, hkJ, rfl⟩ := Finset.mem_image.mp haR
    have ho := admission_product_owner hp hkJ
    have hc := (AdmissionNative.mem_cleanJoint hp hr ho.1 (hphys k hkJ)).mp ha
    exact Finset.mem_image.mpr ⟨k,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkJ, hc.2.2.1⟩, hc.2.2.2⟩, rfl⟩
  · intro ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hkX, hmin⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkJ, hnp⟩ := Finset.mem_filter.mp hkX
    have ho := admission_product_owner hp hkJ
    exact (AdmissionNative.mem_cleanJoint hp hr ho.1 (hphys k hkJ)).mpr
      ⟨Finset.mem_image.mpr ⟨k, hkJ, rfl⟩, ho.2, hnp, hmin⟩

private theorem native_admission_lower_veto_zero (A E L U p r : ℕ)
    (hp : p.Prime) (hr : r.Prime) :
    AdmissionNative.vetoCount A
      (AdmissionNative.rawJoint A E (creditAdmissionProducts E L U p) p r) id p = 0 := by
  unfold AdmissionNative.vetoCount
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨htlt, htprime⟩ := mem_derivedGeneratorFinset_iff_prime.mp ht
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨haR, hfire⟩ := Finset.mem_filter.mp ha
  rw [native_admission_raw_eq_image A E L U p r hp hr] at haR
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp haR
  have hkJ := (Finset.mem_filter.mp hk).1
  have hmin := (admission_product_owner hp hkJ).2.2
  have htd : t ∣ p * k := by simpa [clockPulse_eq htprime.pos] using hfire
  have hle := Nat.minFac_le_of_dvd htprime.two_le htd
  rw [hmin] at hle
  exact (not_lt_of_ge hle) (htlt.trans_lt (Nat.sub_lt hp.pos (by norm_num)))

private theorem native_admission_reflected_veto_eq (A E L U p r : ℕ)
    (hp : p.Prime) (hr : r.Prime) :
    AdmissionNative.vetoCount A
      (AdmissionNative.rawJoint A E (creditAdmissionProducts E L U p) p r)
      (E - ·) r = creditAdmissionVetoCount E L U p r := by
  unfold AdmissionNative.vetoCount creditAdmissionVetoCount
  apply Finset.sum_congr rfl
  intro t ht
  have htprime := (mem_derivedGeneratorFinset_iff_prime.mp ht).2
  have hset :
      ((AdmissionNative.rawJoint A E (creditAdmissionProducts E L U p) p r).filter
        (fun a => ExactFlickerTheorem.Goldbach.Research.PairedFTDMWave.clockPulse A t 1 (E - a) = 1)) =
        (creditAdmissionVeto E L U p r t).image (p * ·) := by
    rw [native_admission_raw_eq_image A E L U p r hp hr]
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, creditAdmissionVeto]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hfire⟩
      exact ⟨k, ⟨hk, by simpa [clockPulse_eq htprime.pos] using hfire⟩, rfl⟩
    · rintro ⟨k, ⟨hk, htd⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, by simp [clockPulse_eq htprime.pos, htd]⟩
  rw [hset, admission_image_card p hp.pos]

/-- Each retained reflected veto is the exact native clock phase, including
the gcd compatibility condition when its source divides the outer stride. -/
theorem creditAdmissionVeto_card_eq_clock_filter (E L U p r t : ℕ)
    (hr : r.Prime) (ht : 0 < t) :
    (creditAdmissionVeto E L U p r t).card =
      ((jointProperCredit E L U p r).filter (fun (k : ℕ) =>
        (p.gcd t : ℤ) ∣ -(E : ℤ) ∧
          (k : ℤ) ≡ clockPhaseInt p t (-(E : ℤ)) [ZMOD (clockPeriod p t : ℤ)])).card := by
  congr 1
  ext k
  simp only [creditAdmissionVeto, Finset.mem_filter]
  apply and_congr_right
  intro hk
  have hsq := (Finset.mem_filter.mp hk).2.1
  have hpos : 0 < E - p * k := (Nat.mul_pos hr.pos hr.pos).trans_le hsq
  have hpkE : p * k ≤ E := (Nat.sub_pos_iff_lt.mp hpos).le
  have hcast : ((E - p * k : ℕ) : ℤ) = (E : ℤ) - (p : ℤ) * k := by
    rw [Nat.cast_sub hpkE, Nat.cast_mul]
  rw [← dvd_wave_iff_clock (k : ℤ) (-(E : ℤ)) ht,
    ← Int.natCast_dvd_natCast, hcast]
  simpa only [sub_eq_add_neg, neg_add_rev, neg_mul, neg_neg] using
    (dvd_neg : (t : ℤ) ∣ -((p : ℤ) * k + -(E : ℤ)) ↔
      (t : ℤ) ∣ (p : ℤ) * k + -(E : ℤ))

/-- The native T11 estimate on the original physical row, with the already
cleared lower veto term removed exactly. -/
theorem creditAdmissionLowerBound_le_owner (E L U p r : ℕ)
    (hp : p.Prime) (hr : r.Prime)
    (hphys : ∀ k ∈ jointOwnedCofactors E L U p, 2 ≤ E - p * k) :
    creditAdmissionLowerBound E L U p r ≤ (jointComplementOwnerRow E L U p r).card := by
  have h := AdmissionNative.t11_lower_le_cleanJoint 1 E
    (creditAdmissionProducts E L U p) p r
  dsimp only at h
  rw [native_admission_lower_veto_zero 1 E L U p r hp hr, zero_add,
    native_admission_reflected_veto_eq 1 E L U p r hp hr,
    native_admission_raw_eq_image 1 E L U p r hp hr,
    native_creditAdmission_clean_eq_image 1 E L U p r hp hr hphys,
    admission_image_card p hp.pos, admission_image_card p hp.pos] at h
  exact h

/-- A consecutive-prime step turns the quantitative LPF estimate into
genuinely new credit beyond the complete preceding source bank. -/
theorem native_creditAdmissionLowerBound_le_novel (s : PnPlusOneEvolutionStep)
    (E L U p : ℕ) (hp : p.Prime)
    (hphys : ∀ k ∈ jointOwnedCofactors E L U p, 2 ≤ E - p * k) :
    creditAdmissionLowerBound E L U p s.p_after ≤
      (jointNovelCredit E L U p (derivedGeneratorFinset s.p_next) s.p_after).card := by
  rw [jointNovelCredit, native_creditCutoff_novel_eq_owner s E L U p hphys]
  exact creditAdmissionLowerBound_le_owner E L U p s.p_after hp s.hp_after hphys

/-- Existing cap headroom is paid before this quantitative admission floor
becomes usable reduction in the retained minimum cap. -/
theorem native_creditAdmissionGain_lower (s : PnPlusOneEvolutionStep)
    (E L U p b : ℕ) (hp : p.Prime)
    (hphys : ∀ k ∈ jointOwnedCofactors E L U p, 2 ≤ E - p * k) :
    creditAdmissionLowerBound E L U p s.p_after -
        ((jointUncreditedCofactors E L U p (derivedGeneratorFinset s.p_next)).card - b) ≤
      jointCreditAdmissionGain E L U p b (derivedGeneratorFinset s.p_next) s.p_after := by
  exact Nat.sub_le_sub_right
    (native_creditAdmissionLowerBound_le_novel s E L U p hp hphys) _

/-- On the native upper raster the physical guard follows from the existing
product window; every composite rank remains in the source row. -/
theorem murUpper_creditAdmissionLowerBound_le_novel (s : PnPlusOneEvolutionStep)
    (M p : ℕ) (hM : 3 ≤ M) (hp : p.Prime) :
    creditAdmissionLowerBound (2 * M) 3 (M - 1) p s.p_after ≤
      (jointNovelCredit (2 * M) 3 (M - 1) p
        (derivedGeneratorFinset s.p_next) s.p_after).card := by
  apply native_creditAdmissionLowerBound_le_novel s _ _ _ _ hp
  intro k hk
  have href := (murUpper_owned_reflection_bounds hM hp
    (jointOwnedCofactors_subset_owned _ _ _ _ hk)).2.1
  linarith

/-- Sum usable native admission floors over the unchanged earlier-owner bank. -/
def promotionCreditAdmissionFloor (s : PnPlusOneEvolutionStep)
    (A M q : ℕ) (hM : 6 ≤ M) : ℕ :=
  ∑ p ∈ promotionEarlierOwners M q,
    (creditAdmissionLowerBound (2 * M) 3 (M - 1) p s.p_after -
      ((jointUncreditedCofactors (2 * M) 3 (M - 1) p
          (derivedGeneratorFinset s.p_next)).card - murUpperCollisionRowCap A M hM p))

/-- The finite T11 floors supply an unconditional lower bound on the actual
usable reduction of the native earlier-owner cap. -/
theorem promotionCreditAdmissionFloor_le_gain (s : PnPlusOneEvolutionStep)
    (A M q : ℕ) (hM : 6 ≤ M) :
    promotionCreditAdmissionFloor s A M q hM ≤
      promotionCreditAdmissionGain A M q hM (derivedGeneratorFinset s.p_next) s.p_after := by
  unfold promotionCreditAdmissionFloor promotionCreditAdmissionGain
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1
  apply native_creditAdmissionGain_lower s _ _ _ _ _ hprime
  intro k hk
  have href := (murUpper_owned_reflection_bounds (by linarith : 3 ≤ M) hprime
    (jointOwnedCofactors_subset_owned _ _ _ _ hk)).2.1
  linarith

/-- Source renewal pays the proved admission floor in the exact native cap
recurrence.  No target-survival or strict-surplus hypothesis is needed. -/
theorem promotionEarlierCreditCap_native_admission_floor (s : PnPlusOneEvolutionStep)
    (A M q : ℕ) (hM : 6 ≤ M) :
    promotionEarlierCreditCap A M q hM (derivedGeneratorFinset s.p_after) +
      promotionCreditAdmissionFloor s A M q hM ≤
        promotionEarlierCreditCap A M q hM (derivedGeneratorFinset s.p_next) := by
  rw [native_creditCutoff_after_eq_insert]
  have hb := promotionEarlierCreditCap_admission_balance A M q hM
    (derivedGeneratorFinset s.p_next) s.p_after
  have hf := promotionCreditAdmissionFloor_le_gain s A M q hM
  linarith

end FiveUP.MUR.ReciprocalCofactor
