import MURClosure.ProperCreditClock

/-!
# Proper reflected credit from an incorporated source

A prime source below the current owner already divides the joint owner
period. Its reflected clock phase therefore filters the existing pattern
at that same period. The square onset clips the physical cofactor interval;
complete periods and the original-phase tail give the exact credit count.
Target resonance gives no credit because the owned cofactor is coprime to
every earlier source. The coefficient remains the exact filtered-pattern
cardinality; no independent-density replacement is assumed.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos prime_dvd_primorialUpTo_iff)
open ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions
  (clockPeriod clockPhaseInt clockPhaseNat clockPhaseInt_bounds
    clockPhaseNat_lt_period dvd_wave_iff_clock)

/-- An incorporated source keeps the existing period and filters its actual joint pattern. -/
def incorporatedCreditPattern (E p ell : ℕ) : Finset ℕ :=
  (properCreditJointPattern E p).filter
    (fun r => r % ell = properCreditPhase E p ell)

private theorem incorporated_source_dvd_primorial {p ell : ℕ}
    (hell : ell.Prime) (hellp : ell < p) : ell ∣ primorialUpTo (p - 1) :=
  (prime_dvd_primorialUpTo_iff hell).mpr (Nat.le_sub_one_of_lt hellp)

/-- The earlier source is already incorporated in the existing joint period. -/
theorem incorporatedCreditSource_dvd_jointPeriod {p ell : ℕ}
    (hell : ell.Prime) (hellp : ell < p) : ell ∣ properCreditJointPeriod p :=
  (incorporated_source_dvd_primorial hell hellp).trans (Nat.dvd_lcm_left _ _)

private theorem incorporated_period_pos (p : ℕ) : 0 < properCreditJointPeriod p :=
  Nat.lcm_pos (primorialUpTo_pos (p - 1)) (by norm_num)

private theorem incorporated_pattern_subset (E p ell : ℕ) :
    incorporatedCreditPattern E p ell ⊆ Finset.range (properCreditJointPeriod p) :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

private theorem incorporated_clock_phase_iff {p ell k : ℕ} (E : ℕ)
    (hell : 0 < ell) (hcop : p.Coprime ell) :
    ((ell : ℤ) ∣ (p : ℤ) * (k : ℤ) - E) ↔
      k % ell = properCreditPhase E p ell := by
  have hT : clockPeriod p ell = ell := by
    unfold clockPeriod
    rw [hcop.gcd_eq_one, Nat.div_one]
  obtain ⟨hlo, hhi⟩ := clockPhaseInt_bounds (A := p) (-(E : ℤ)) hell
  have hcast : (properCreditPhase E p ell : ℤ) = clockPhaseInt p ell (-(E : ℤ)) :=
    Int.toNat_of_nonneg hlo
  rw [sub_eq_add_neg, dvd_wave_iff_clock (k : ℤ) (-(E : ℤ)) hell,
    hcop.gcd_eq_one, hT]
  rw [hT] at hhi
  simp only [Nat.cast_one, one_dvd, true_and]
  change (k : ℤ) % (ell : ℤ) = clockPhaseInt p ell (-(E : ℤ)) % (ell : ℤ) ↔ _
  rw [Int.emod_eq_of_lt hlo hhi, ← hcast]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- The native incorporated-source phase is canonical because the two primes are distinct. -/
theorem incorporatedCreditPhase_lt (E : ℕ) {p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hellp : ell < p) :
    properCreditPhase E p ell < ell := by
  have hcop := Nat.coprime_of_lt_prime hell.ne_zero hellp hp
  have h := clockPhaseNat_lt_period (A := p) (-(E : ℤ)) hell.pos
  simpa only [properCreditPhase, clockPeriod, hcop.gcd_eq_one, Nat.div_one] using h

/-- Reflected divisibility is exactly the native phase at the incorporated source. -/
theorem incorporated_reflected_strike_iff_phase {E p ell k : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hellp : ell < p) (hpkE : p * k ≤ E) :
    ell ∣ E - p * k ↔ k % ell = properCreditPhase E p ell := by
  have hcop := Nat.coprime_of_lt_prime hell.ne_zero hellp hp
  rw [← incorporated_clock_phase_iff E hell.pos hcop]
  have hcast : ((E - p * k : ℕ) : ℤ) = (E : ℤ) - (p : ℤ) * k := by
    rw [Nat.cast_sub hpkE, Nat.cast_mul]
  rw [← Int.natCast_dvd_natCast, hcast]
  exact ⟨fun h => by simpa only [neg_sub] using dvd_neg.mpr h,
    fun h => by simpa only [neg_sub] using dvd_neg.mpr h⟩

/-- Resonance at an earlier source is incompatible with the actual owned cofactor. -/
theorem jointProperCredit_incorporated_resonance_empty (E L U : ℕ) {p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hellp : ell < p) (hres : ell ∣ E) :
    jointProperCredit E L U p ell = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hkJ, hsq, hd⟩ := Finset.mem_filter.mp hk
  have howned := jointOwnedCofactors_subset_owned E L U p hkJ
  have hkP := (mem_ownedPvenCofactors hp.pos).mp howned |>.2.2.2
  have hellP := incorporated_source_dvd_primorial hell hellp
  have hkell : k.Coprime ell := Nat.Coprime.coprime_dvd_right hellP hkP
  have hpkE : p * k ≤ E :=
    (Nat.sub_pos_iff_lt.mp ((Nat.mul_pos hell.pos hell.pos).trans_le hsq)).le
  have hsum : ell ∣ E - p * k + p * k := by rwa [Nat.sub_add_cancel hpkE]
  have hprod : ell ∣ p * k := (Nat.dvd_add_right hd).mp hsum
  have hkp : ell ∣ k :=
    (Nat.coprime_of_lt_prime hell.ne_zero hellp hp).symm.dvd_of_dvd_mul_left hprod
  exact hell.ne_one (hkell.symm.eq_one_of_dvd hkp)

private theorem incorporated_mem_inclusive_window {D a b k : ℕ} {R : Finset ℕ} :
    k ∈ residueWindow D R a (b + 1 - a) ↔ a ≤ k ∧ k ≤ b ∧ k % D ∈ R := by
  rw [mem_residueWindow]
  by_cases hab : a ≤ b + 1
  · rw [Nat.add_sub_of_le hab]
    exact and_congr_right fun _ => and_congr (by exact Nat.lt_succ_iff) Iff.rfl
  · have hba : b + 1 ≤ a := le_of_lt (lt_of_not_ge hab)
    rw [Nat.sub_eq_zero_of_le hba, Nat.add_zero]
    constructor
    · rintro ⟨hlo, hhi, _⟩
      exact False.elim (not_lt_of_ge hlo hhi)
    · rintro ⟨hlo, hhi, _⟩
      exact False.elim (by linarith)

private theorem incorporated_square_clip {E p ell k : ℕ} (hell : 0 < ell)
    (hactive : ell * ell ≤ E) :
    ell * ell ≤ E - p * k ↔ p * k ≤ E - ell * ell := by
  have hsquare : 0 < ell * ell := Nat.mul_pos hell hell
  have hE := Nat.sub_add_cancel hactive
  constructor
  · intro hsq
    have hpk : p * k ≤ E := (Nat.sub_pos_iff_lt.mp (hsquare.trans_le hsq)).le
    have hsum := Nat.sub_add_cancel hpk
    linarith
  · intro hpk
    have hpkE : p * k ≤ E := hpk.trans (Nat.sub_le E (ell * ell))
    have hsum := Nat.sub_add_cancel hpkE
    linarith

private theorem incorporated_pattern_mod_mem {E p ell k : ℕ}
    (hell : ell.Prime) (hellp : ell < p) :
    k % properCreditJointPeriod p ∈ incorporatedCreditPattern E p ell ↔
      k % properCreditJointPeriod p ∈ properCreditJointPattern E p ∧
        k % ell = properCreditPhase E p ell := by
  simp only [incorporatedCreditPattern, Finset.mem_filter,
    Nat.mod_mod_of_dvd k (incorporatedCreditSource_dvd_jointPeriod hell hellp)]

/-- The actual proper-credit row uses the original joint period, without source enlargement. -/
theorem jointProperCredit_eq_incorporatedResidueWindow (E L U : ℕ) {p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hell5 : 5 ≤ ell) (hellp : ell < p)
    (hactive : ell * ell ≤ E) :
    jointProperCredit E L U p ell =
      residueWindow (properCreditJointPeriod p) (incorporatedCreditPattern E p ell)
        (lowerCofactor L p) (properCreditClipLength E L U p ell) := by
  have hp5 : 5 ≤ p := by linarith
  ext k
  rw [jointProperCredit, Finset.mem_filter,
    jointOwnedCofactors_eq_jointResidueWindow E L U p hp5,
    incorporated_mem_inclusive_window, properCreditClipLength,
    incorporated_mem_inclusive_window, incorporated_pattern_mod_mem hell hellp, le_min_iff]
  constructor
  · rintro ⟨⟨ha, hb, hr⟩, hsq, hd⟩
    have hclip := (incorporated_square_clip hell.pos hactive).mp hsq
    have hkclip : k ≤ (E - ell * ell) / p :=
      (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [Nat.mul_comm] using hclip)
    have hpkE : p * k ≤ E := hclip.trans (Nat.sub_le E (ell * ell))
    exact ⟨ha, ⟨hb, hkclip⟩, hr,
      (incorporated_reflected_strike_iff_phase hp hell hellp hpkE).mp hd⟩
  · rintro ⟨ha, ⟨hb, hkclip⟩, hr, hphase⟩
    have hclip : p * k ≤ E - ell * ell := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hkclip
    have hpkE : p * k ≤ E := hclip.trans (Nat.sub_le E (ell * ell))
    exact ⟨⟨ha, hb, hr⟩, (incorporated_square_clip hell.pos hactive).mpr hclip,
      (incorporated_reflected_strike_iff_phase hp hell hellp hpkE).mpr hphase⟩

/-- Full periods contribute the exact filtered-pattern mass; the original-phase tail is retained. -/
theorem jointProperCredit_incorporated_exact_periods (E L U : ℕ) {p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hell5 : 5 ≤ ell) (hellp : ell < p)
    (hactive : ell * ell ≤ E) :
    let D := properCreditJointPeriod p
    let n := properCreditClipLength E L U p ell
    (jointProperCredit E L U p ell).card =
      (n / D) * (incorporatedCreditPattern E p ell).card +
        (residueWindow D (incorporatedCreditPattern E p ell)
          (lowerCofactor L p) (n % D)).card := by
  dsimp only
  rw [jointProperCredit_eq_incorporatedResidueWindow E L U hp hell hell5 hellp hactive,
    card_residueWindow_quotient_remainder _ _ (incorporated_pattern_subset E p ell)]

/-- Same-period complete-block credit floor and exact finite-tail envelope on the actual row. -/
theorem jointProperCredit_incorporated_floor_bounds (E L U : ℕ) {p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hell5 : 5 ≤ ell) (hellp : ell < p)
    (hactive : ell * ell ≤ E) :
    let D := properCreditJointPeriod p
    let n := properCreditClipLength E L U p ell
    (n / D) * (incorporatedCreditPattern E p ell).card ≤
      (jointProperCredit E L U p ell).card ∧
    (jointProperCredit E L U p ell).card ≤
      (n / D) * (incorporatedCreditPattern E p ell).card +
        min (n % D) (incorporatedCreditPattern E p ell).card := by
  dsimp only
  rw [jointProperCredit_eq_incorporatedResidueWindow E L U hp hell hell5 hellp hactive]
  exact card_residueWindow_floor_bounds (incorporated_period_pos p)
    (incorporatedCreditPattern E p ell) (incorporated_pattern_subset E p ell)
    (lowerCofactor L p) (properCreditClipLength E L U p ell)

end FiveUP.MUR.ReciprocalCofactor
