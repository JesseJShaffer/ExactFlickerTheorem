import MURClosure.ProperCreditClock

/-!
# Short-window reflected credit with explicit earlier-source vetoes

The raw carrier retains the physical interval, the mod-12 collision mask,
and the reflected source's proper square onset. Earlier cofactor sources
are removed as a union. Subtracting their summed counts is a conservative
lower bound, even when vetoes overlap. Each individual count uses only its
small joint modulus and the original clipped phase.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime
    primorialUpTo prime_dvd_primorialUpTo_iff)
open ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions
  (clockPeriod clockPhaseInt clockPhaseInt_bounds dvd_wave_iff_clock)

/-- Physical collision slots struck properly by the reflected source,
before applying any earlier-owner cofactor veto. -/
def shortCreditRaw (E L U p ell : ℕ) : Finset ℕ :=
  (cofactorCollisionSlots E L U p).filter
    (fun k => ell * ell ≤ E - p * k ∧ ell ∣ E - p * k)

/-- One earlier prime vetoes exactly the raw slots whose cofactors it divides. -/
def shortCreditVeto (E L U p ell t : ℕ) : Finset ℕ :=
  (shortCreditRaw E L U p ell).filter (fun k => t ∣ k)

/-- The reflected source's own veto is absent unless it divides the target. -/
def shortCreditVetoSources (E p ell : ℕ) : Finset ℕ :=
  (derivedGeneratorFinset (p - 1)).filter (fun t => t ≠ ell ∨ ell ∣ E)

/-- A truncated union-bound lower credit; no positive tail is assumed. -/
def shortCreditLowerBound (E L U p ell : ℕ) : ℕ :=
  (shortCreditRaw E L U p ell).card -
    ∑ t ∈ shortCreditVetoSources E p ell, (shortCreditVeto E L U p ell t).card

/-- The actual collision mask and reflected-source phase at their small joint period. -/
def shortCreditRawPattern (E p ell : ℕ) : Finset ℕ :=
  jointResiduePattern 12 (cofactorCollisionResidues E p) ell
    {properCreditPhase E p ell}

/-- Adding a single earlier-source zero phase requires only one additional lcm. -/
def shortCreditVetoPattern (E p ell t : ℕ) : Finset ℕ :=
  jointResiduePattern (Nat.lcm 12 ell) (shortCreditRawPattern E p ell) t {0}

private theorem jointProperCredit_eq_shortRaw_filter (E L U p ell : ℕ) (hp5 : 5 ≤ p) :
    jointProperCredit E L U p ell = (shortCreditRaw E L U p ell).filter
      (fun k => k.Coprime (primorialUpTo (p - 1))) := by
  ext k
  simp only [jointProperCredit, jointOwnedCofactors_eq_inter E L U p hp5,
    shortCreditRaw, ownedPvenCofactors, cofactorCollisionSlots,
    Finset.mem_filter, Finset.mem_inter]
  tauto

/-- Every actual proper credit lies in the raw physical carrier. -/
theorem jointProperCredit_subset_shortCreditRaw (E L U p ell : ℕ) (hp5 : 5 ≤ p) :
    jointProperCredit E L U p ell ⊆ shortCreditRaw E L U p ell := by
  rw [jointProperCredit_eq_shortRaw_filter E L U p ell hp5]
  exact Finset.filter_subset _ _

/-- When the reflected source does not divide the target, its zero-cofactor
phase cannot also be its proper reflected-strike phase. -/
theorem shortCreditVeto_self_empty_of_nonresonant (E L U p ell : ℕ)
    (hell : 0 < ell) (hres : ¬ ell ∣ E) :
    shortCreditVeto E L U p ell ell = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨hkraw, hdivk⟩ := Finset.mem_filter.mp hk
  obtain ⟨_, hsquare, hdivref⟩ := Finset.mem_filter.mp hkraw
  have hpos : 0 < E - p * k := (Nat.mul_pos hell hell).trans_le hsquare
  have hpkE : p * k ≤ E := (Nat.sub_pos_iff_lt.mp hpos).le
  have hsum := Nat.sub_add_cancel hpkE
  have hdivprod : ell ∣ p * k := dvd_mul_of_dvd_right hdivk p
  have hd := dvd_add hdivref hdivprod
  exact hres (hsum ▸ hd)

private theorem coprime_prior_iff_no_veto (p k : ℕ) :
    k.Coprime (primorialUpTo (p - 1)) ↔
      ∀ t ∈ derivedGeneratorFinset (p - 1), ¬ t ∣ k := by
  constructor
  · intro hcop t ht hdiv
    obtain ⟨htp, htprime⟩ := mem_derivedGeneratorFinset_iff_prime.mp ht
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨t, htprime, hdiv, (prime_dvd_primorialUpTo_iff htprime).mpr htp⟩) hcop
  · intro hclear
    by_contra hcop
    obtain ⟨t, htprime, hdiv, htW⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    exact hclear t (mem_derivedGeneratorFinset_iff_prime.mpr
      ⟨(prime_dvd_primorialUpTo_iff htprime).mp htW, htprime⟩) hdiv

/-- Exact physical identification: ownership removes the union of all earlier
cofactor strikes, with the impossible nonresonant self-veto pruned. -/
theorem jointProperCredit_eq_shortCreditRaw_sdiff (E L U p ell : ℕ)
    (hp5 : 5 ≤ p) (hell : 0 < ell) :
    jointProperCredit E L U p ell = shortCreditRaw E L U p ell \
      (shortCreditVetoSources E p ell).biUnion (shortCreditVeto E L U p ell) := by
  rw [jointProperCredit_eq_shortRaw_filter E L U p ell hp5]
  ext k
  rw [Finset.mem_filter, Finset.mem_sdiff]
  refine and_congr_right fun hkraw => ?_
  rw [coprime_prior_iff_no_veto]
  constructor
  · intro hclear hbad
    obtain ⟨t, ht, hk⟩ := Finset.mem_biUnion.mp hbad
    exact hclear t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hk).2
  · intro hout t ht hdiv
    have hk : k ∈ shortCreditVeto E L U p ell t := Finset.mem_filter.mpr ⟨hkraw, hdiv⟩
    by_cases hte : t = ell
    · subst t
      by_cases hres : ell ∣ E
      · exact hout (Finset.mem_biUnion.mpr
          ⟨ell, Finset.mem_filter.mpr ⟨ht, Or.inr hres⟩, hk⟩)
      · rw [shortCreditVeto_self_empty_of_nonresonant E L U p ell hell hres] at hk
        exact Finset.notMem_empty _ hk
    · exact hout (Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_filter.mpr ⟨ht, Or.inl hte⟩, hk⟩)

/-- Summing veto counts can overestimate removals, so truncated subtraction
is a valid lower bound on actual credit without any independence premise. -/
theorem shortCreditLowerBound_le_jointProperCredit (E L U p ell : ℕ)
    (hp5 : 5 ≤ p) (hell : 0 < ell) :
    shortCreditLowerBound E L U p ell ≤ (jointProperCredit E L U p ell).card := by
  have hsub : (shortCreditVetoSources E p ell).biUnion (shortCreditVeto E L U p ell) ⊆
      shortCreditRaw E L U p ell := by
    intro k hk
    obtain ⟨t, _, hkt⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_filter.mp hkt).1
  rw [jointProperCredit_eq_shortCreditRaw_sdiff E L U p ell hp5 hell,
    Finset.card_sdiff_of_subset hsub]
  exact Nat.sub_le_sub_left Finset.card_biUnion_le _

private theorem reflected_phase_iff_coprime {E p ell k : ℕ}
    (hell : 0 < ell) (hcop : p.Coprime ell) (hpkE : p * k ≤ E) :
    ell ∣ E - p * k ↔ k % ell = properCreditPhase E p ell := by
  have hT : clockPeriod p ell = ell := by
    unfold clockPeriod
    rw [hcop.gcd_eq_one, Nat.div_one]
  obtain ⟨hlo, hhi⟩ := clockPhaseInt_bounds (A := p) (-(E : ℤ)) hell
  have hcast : (properCreditPhase E p ell : ℤ) = clockPhaseInt p ell (-(E : ℤ)) :=
    Int.toNat_of_nonneg hlo
  have hclock : ((ell : ℤ) ∣ (p : ℤ) * k - E) ↔
      k % ell = properCreditPhase E p ell := by
    rw [sub_eq_add_neg, dvd_wave_iff_clock (k : ℤ) (-(E : ℤ)) hell,
      hcop.gcd_eq_one, hT]
    rw [hT] at hhi
    simp only [Nat.cast_one, one_dvd, true_and]
    change (k : ℤ) % (ell : ℤ) = clockPhaseInt p ell (-(E : ℤ)) % (ell : ℤ) ↔ _
    rw [Int.emod_eq_of_lt hlo hhi, ← hcast]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rw [← hclock]
  have hnat : ((E - p * k : ℕ) : ℤ) = (E : ℤ) - (p : ℤ) * k := by
    rw [Nat.cast_sub hpkE, Nat.cast_mul]
  rw [← Int.natCast_dvd_natCast, hnat]
  exact ⟨fun h => by simpa only [neg_sub] using dvd_neg.mpr h,
    fun h => by simpa only [neg_sub] using dvd_neg.mpr h⟩

private theorem short_square_clip {E p ell k : ℕ} (hell : 0 < ell)
    (hactive : ell * ell ≤ E) :
    ell * ell ≤ E - p * k ↔ p * k ≤ E - ell * ell := by
  have hsquare : 0 < ell * ell := Nat.mul_pos hell hell
  have hE := Nat.sub_add_cancel hactive
  constructor
  · intro hsq
    have hpkE : p * k ≤ E := (Nat.sub_pos_iff_lt.mp (hsquare.trans_le hsq)).le
    have hsum := Nat.sub_add_cancel hpkE
    linarith
  · intro hclip
    have hpkE : p * k ≤ E := hclip.trans (Nat.sub_le E (ell * ell))
    have hsum := Nat.sub_add_cancel hpkE
    linarith

private theorem short_mem_inclusive_window {D a b k : ℕ} {R : Finset ℕ} :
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

/-- The raw physical carrier has period lcm(12,ell), even when ell is an
earlier prime than p. Its proper square clip and starting phase are exact. -/
theorem shortCreditRaw_eq_residueWindow (E L U : ℕ) {p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hne : p ≠ ell) (hactive : ell * ell ≤ E) :
    shortCreditRaw E L U p ell =
      residueWindow (Nat.lcm 12 ell) (shortCreditRawPattern E p ell)
        (lowerCofactor L p) (properCreditClipLength E L U p ell) := by
  have hcop : p.Coprime ell := hp.coprime_iff_not_dvd.mpr
    (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hell).mp hd))
  rw [shortCreditRawPattern, ← residueWindow_intersection (by norm_num : 0 < (12 : ℕ)) hell.pos]
  ext k
  simp only [shortCreditRaw, cofactorCollisionSlots, cofactorSlots,
    Finset.mem_filter, Finset.mem_Icc, Finset.mem_inter,
    properCreditClipLength, short_mem_inclusive_window, Finset.mem_singleton, le_min_iff]
  constructor
  · rintro ⟨⟨⟨hlo, hhi⟩, hmask⟩, hsq, hd⟩
    have hclip := (short_square_clip hell.pos hactive).mp hsq
    have hquot : k ≤ (E - ell * ell) / p := (le_floorDiv_iff hp.pos).mpr hclip
    have hpkE := hclip.trans (Nat.sub_le E (ell * ell))
    exact ⟨⟨hlo, ⟨hhi, hquot⟩, hmask⟩,
      hlo, ⟨hhi, hquot⟩, (reflected_phase_iff_coprime hell.pos hcop hpkE).mp hd⟩
  · rintro ⟨⟨hlo, ⟨hhi, hquot⟩, hmask⟩, _, _, hphase⟩
    have hclip := (le_floorDiv_iff hp.pos).mp hquot
    have hpkE := hclip.trans (Nat.sub_le E (ell * ell))
    exact ⟨⟨⟨hlo, hhi⟩, hmask⟩, (short_square_clip hell.pos hactive).mpr hclip,
      (reflected_phase_iff_coprime hell.pos hcop hpkE).mpr hphase⟩

/-- One veto is an exact intersection with its zero-residue clock, with
period lcm(lcm(12,ell),t) rather than the preceding primorial. -/
theorem shortCreditVeto_eq_residueWindow (E L U : ℕ) {p ell t : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hne : p ≠ ell) (hactive : ell * ell ≤ E)
    (ht : 0 < t) :
    shortCreditVeto E L U p ell t =
      residueWindow (Nat.lcm (Nat.lcm 12 ell) t) (shortCreditVetoPattern E p ell t)
        (lowerCofactor L p) (properCreditClipLength E L U p ell) := by
  rw [shortCreditVeto, shortCreditRaw_eq_residueWindow E L U hp hell hne hactive,
    shortCreditVetoPattern, ← residueWindow_intersection (Nat.lcm_pos (by norm_num) hell.pos) ht]
  ext k
  simp only [Finset.mem_filter, Finset.mem_inter, mem_residueWindow,
    Finset.mem_singleton, Nat.dvd_iff_mod_eq_zero]
  tauto

/-- Exact raw count, preserving the entire short tail even below one period. -/
theorem shortCreditRaw_card_exact_periods (E L U : ℕ) {p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hne : p ≠ ell) (hactive : ell * ell ≤ E) :
    let D := Nat.lcm 12 ell
    let R := shortCreditRawPattern E p ell
    let n := properCreditClipLength E L U p ell
    (shortCreditRaw E L U p ell).card =
      (n / D) * R.card + (residueWindow D R (lowerCofactor L p) (n % D)).card := by
  dsimp only
  rw [shortCreditRaw_eq_residueWindow E L U hp hell hne hactive]
  exact card_residueWindow_quotient_remainder _ _ (Finset.filter_subset _ _) _ _

/-- Exact veto count at its own small modulus and the same physical phase. -/
theorem shortCreditVeto_card_exact_periods (E L U : ℕ) {p ell t : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hne : p ≠ ell) (hactive : ell * ell ≤ E)
    (ht : 0 < t) :
    let D := Nat.lcm (Nat.lcm 12 ell) t
    let R := shortCreditVetoPattern E p ell t
    let n := properCreditClipLength E L U p ell
    (shortCreditVeto E L U p ell t).card =
      (n / D) * R.card + (residueWindow D R (lowerCofactor L p) (n % D)).card := by
  dsimp only
  rw [shortCreditVeto_eq_residueWindow E L U hp hell hne hactive ht]
  exact card_residueWindow_quotient_remainder _ _ (Finset.filter_subset _ _) _ _

/-- The complete lower bound can be evaluated from only the raw source
window and one small joint-residue window for each earlier prime veto. -/
theorem shortCreditLowerBound_eq_small_windows (E L U : ℕ) {p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hne : p ≠ ell) (hactive : ell * ell ≤ E) :
    let a := lowerCofactor L p
    let n := properCreditClipLength E L U p ell
    shortCreditLowerBound E L U p ell =
      (residueWindow (Nat.lcm 12 ell) (shortCreditRawPattern E p ell) a n).card -
        ∑ t ∈ shortCreditVetoSources E p ell,
          (residueWindow (Nat.lcm (Nat.lcm 12 ell) t)
            (shortCreditVetoPattern E p ell t) a n).card := by
  dsimp only
  unfold shortCreditLowerBound
  rw [shortCreditRaw_eq_residueWindow E L U hp hell hne hactive]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have htprime := (mem_derivedGeneratorFinset_iff_prime.mp (Finset.mem_filter.mp ht).1).2
  rw [shortCreditVeto_eq_residueWindow E L U hp hell hne hactive htprime.pos]

end FiveUP.MUR.ReciprocalCofactor
