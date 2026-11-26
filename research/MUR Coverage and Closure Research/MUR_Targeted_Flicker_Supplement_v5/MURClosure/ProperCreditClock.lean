import MURClosure.JointPlacementCredit
import FlickerWaveform.PrimeFlicker_Definitions

/-!
# Exact proper reflected-credit clocks

The original joint owner/collision carrier is clipped at the reflected
square onset. A later prime source adds one native clock phase to each
joint residue through CRT. Complete periods supply exact credit mass;
the remaining physical phase is retained as a finite tail. Cofactors
have unrestricted rank, and no prime test on reflected addresses enters
the count. No uniform positive Goldbach margin is concluded.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos prime_dvd_primorialUpTo_iff)
open ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions
  (clockPeriod clockPhaseInt clockPhaseNat clockPhaseInt_bounds
    clockPhaseNat_lt_period dvd_wave_iff_clock)

/-- The joint owner and mod-12 collision period, before adding a credit source. -/
def properCreditJointPeriod (p : ℕ) : ℕ :=
  Nat.lcm (primorialUpTo (p - 1)) 12

/-- The existing joint owner/collision pattern at its canonical period. -/
def properCreditJointPattern (E p : ℕ) : Finset ℕ :=
  jointResiduePattern (primorialUpTo (p - 1)) (ownedResiduePattern p) 12
    (cofactorCollisionResidues E p)

/-- Native clock phase for the signed reflected-divisibility equation. -/
def properCreditPhase (E p q : ℕ) : ℕ :=
  clockPhaseNat p q (-(E : ℤ))

/-- Canonical joint residues with the additional reflected-source phase. -/
def properCreditLiftPattern (E p q : ℕ) : Finset ℕ :=
  (Finset.range (properCreditJointPeriod p * q)).filter fun r =>
    r % properCreditJointPeriod p ∈ properCreditJointPattern E p ∧
      r % q = properCreditPhase E p q

/-- Inclusive physical clip, with truncated length when the interval is empty. -/
def properCreditClipLength (E L U p q : ℕ) : ℕ :=
  min (U / p) ((E - q * q) / p) + 1 - lowerCofactor L p

private theorem properCreditJointPeriod_pos (p : ℕ) :
    0 < properCreditJointPeriod p :=
  Nat.lcm_pos (primorialUpTo_pos (p - 1)) (by norm_num)

private theorem properCreditJointPattern_subset (E p : ℕ) :
    properCreditJointPattern E p ⊆ Finset.range (properCreditJointPeriod p) :=
  Finset.filter_subset _ _

/-- A later prime is independent of both the prior owner primorial and mod 12. -/
theorem properCreditJointPeriod_coprime {p q : ℕ} (hp5 : 5 ≤ p)
    (hq : q.Prime) (hpq : p < q) :
    (properCreditJointPeriod p).Coprime q := by
  have hqP : q.Coprime (primorialUpTo (p - 1)) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have hle := (prime_dvd_primorialUpTo_iff hq).mp hd
    exact (not_le_of_gt hpq) (hle.trans (Nat.sub_le p 1))
  have hq6 := prime_owner_coprime_six hq (by linarith : 5 ≤ q)
  have hq2 : q.Coprime 2 := Nat.coprime_of_lt_prime (by norm_num) (by linarith) hq
  have hq12 : q.Coprime 12 := by simpa using hq2.mul_right hq6
  exact (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
    (hqP.mul_right hq12)).symm

private theorem clock_phase_iff {p q k : ℕ} (E : ℕ)
    (hq : 0 < q) (hcop : p.Coprime q) :
    ((q : ℤ) ∣ (p : ℤ) * (k : ℤ) - E) ↔ k % q = properCreditPhase E p q := by
  have hT : clockPeriod p q = q := by
    unfold clockPeriod
    rw [hcop.gcd_eq_one, Nat.div_one]
  obtain ⟨hlo, hhi⟩ := clockPhaseInt_bounds (A := p) (-(E : ℤ)) hq
  have hcast : (properCreditPhase E p q : ℤ) = clockPhaseInt p q (-(E : ℤ)) :=
    Int.toNat_of_nonneg hlo
  rw [sub_eq_add_neg, dvd_wave_iff_clock (k : ℤ) (-(E : ℤ)) hq,
    hcop.gcd_eq_one, hT]
  rw [hT] at hhi
  simp only [Nat.cast_one, one_dvd, true_and]
  change (k : ℤ) % (q : ℤ) = clockPhaseInt p q (-(E : ℤ)) % (q : ℤ) ↔ _
  rw [Int.emod_eq_of_lt hlo hhi, ← hcast]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- The source phase is the actual native Flicker clock phase, in canonical range. -/
theorem properCreditPhase_lt (E : ℕ) {p q : ℕ} (hp : 0 < p)
    (hq : q.Prime) (hpq : p < q) :
    properCreditPhase E p q < q := by
  have hcop := (Nat.coprime_of_lt_prime hp.ne' hpq hq).symm
  have h := clockPhaseNat_lt_period (A := p) (-(E : ℤ)) hq.pos
  simpa only [properCreditPhase, clockPeriod, hcop.gcd_eq_one, Nat.div_one] using h

/-- Divisibility at a guarded physical reflection is exactly its native source phase. -/
theorem proper_reflected_strike_iff_phase {E p q k : ℕ} (hp : 0 < p)
    (hq : q.Prime) (hpq : p < q) (hpkE : p * k ≤ E) :
    q ∣ E - p * k ↔ k % q = properCreditPhase E p q := by
  have hcop := (Nat.coprime_of_lt_prime hp.ne' hpq hq).symm
  rw [← clock_phase_iff E hq.pos hcop]
  have hcast : ((E - p * k : ℕ) : ℤ) = (E : ℤ) - (p : ℤ) * k := by
    rw [Nat.cast_sub hpkE, Nat.cast_mul]
  rw [← Int.natCast_dvd_natCast, hcast]
  exact ⟨fun h => by simpa only [neg_sub] using dvd_neg.mpr h,
    fun h => by simpa only [neg_sub] using dvd_neg.mpr h⟩

/-- Every existing joint residue has exactly one compatible lift in a full source period. -/
theorem card_properCreditLiftPattern (E : ℕ) {p q : ℕ} (hp5 : 5 ≤ p)
    (hq : q.Prime) (hpq : p < q) :
    (properCreditLiftPattern E p q).card = (properCreditJointPattern E p).card := by
  let D := properCreditJointPeriod p
  let R := properCreditJointPattern E p
  let phase := properCreditPhase E p q
  have hD : 0 < D := properCreditJointPeriod_pos p
  have hcop : D.Coprime q := properCreditJointPeriod_coprime hp5 hq hpq
  have hR : R ⊆ Finset.range D := properCreditJointPattern_subset E p
  have hphase : phase < q := properCreditPhase_lt E (by linarith) hq hpq
  change ((Finset.range (D * q)).filter (fun r => r % D ∈ R ∧ r % q = phase)).card = R.card
  apply Finset.card_bij (fun r _ => r % D)
  · intro r hr
    exact (Finset.mem_filter.mp hr).2.1
  · intro r hr s hs hrs
    obtain ⟨hrange, _, hrq⟩ := Finset.mem_filter.mp hr
    obtain ⟨hsrange, _, hsq⟩ := Finset.mem_filter.mp hs
    have hprod : r ≡ s [MOD D * q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hrs, hrq.trans hsq.symm⟩
    exact hprod.eq_of_lt_of_lt (Finset.mem_range.mp hrange) (Finset.mem_range.mp hsrange)
  · intro r hr
    let c := Nat.chineseRemainder hcop r phase
    have hcD : (c : ℕ) % D = r := by
      exact Eq.trans c.property.1 (Nat.mod_eq_of_lt (Finset.mem_range.mp (hR hr)))
    have hcq : (c : ℕ) % q = phase :=
      Eq.trans c.property.2 (Nat.mod_eq_of_lt hphase)
    have hclt : (c : ℕ) < D * q := Nat.chineseRemainder_lt_mul hcop r phase hD.ne' hq.ne_zero
    refine ⟨(c : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hclt, ?_, hcq⟩, hcD⟩
    exact hcD.symm ▸ hr

private theorem mem_inclusive_residueWindow {D a b k : ℕ} {R : Finset ℕ} :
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

/-- The full existing carrier, with its original physical interval and joint pattern. -/
theorem jointOwnedCofactors_eq_jointResidueWindow (E L U p : ℕ) (hp5 : 5 ≤ p) :
    jointOwnedCofactors E L U p =
      residueWindow (properCreditJointPeriod p) (properCreditJointPattern E p)
        (lowerCofactor L p) (U / p + 1 - lowerCofactor L p) := by
  rw [jointOwnedCofactors_eq_inter E L U p hp5,
    ownedPvenCofactors_eq_residueWindow, cofactorCollisionSlots_eq_residueWindow]
  exact residueWindow_intersection (primorialUpTo_pos (p - 1)) (by norm_num) _ _ _ _

private theorem square_reflection_clip {E p q k : ℕ} (hq : 0 < q) (hactive : q * q ≤ E) :
    q * q ≤ E - p * k ↔ p * k ≤ E - q * q := by
  have hsquare : 0 < q * q := Nat.mul_pos hq hq
  have hE := Nat.sub_add_cancel hactive
  constructor
  · intro hsq
    have hpk : p * k ≤ E := (Nat.sub_pos_iff_lt.mp (hsquare.trans_le hsq)).le
    have hsum := Nat.sub_add_cancel hpk
    linarith
  · intro hpk
    have hpkE : p * k ≤ E := hpk.trans (Nat.sub_le E (q * q))
    have hsum := Nat.sub_add_cancel hpkE
    linarith

private theorem liftPattern_mod_mem {E p q k : ℕ} (hq : 0 < q) :
    k % (properCreditJointPeriod p * q) ∈ properCreditLiftPattern E p q ↔
      k % properCreditJointPeriod p ∈ properCreditJointPattern E p ∧
        k % q = properCreditPhase E p q := by
  simp only [properCreditLiftPattern, Finset.mem_filter, Finset.mem_range,
    Nat.mod_lt k (Nat.mul_pos (properCreditJointPeriod_pos p) hq), true_and,
    Nat.mod_mod_of_dvd k (dvd_mul_right (properCreditJointPeriod p) q),
    Nat.mod_mod_of_dvd k (dvd_mul_left q (properCreditJointPeriod p))]

/-- Below source square onset the actual proper-credit row is empty. -/
theorem jointProperCredit_eq_empty_of_below_square (E L U p q : ℕ) (hE : E < q * q) :
    jointProperCredit E L U p q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hsq := (Finset.mem_filter.mp hk).2.1
  exact (not_le_of_gt hE) (hsq.trans (Nat.sub_le E (p * k)))

/-- Exact proper-source row: the square clip, native source phase, and original joint carrier. -/
theorem jointProperCredit_eq_residueWindow (E L U : ℕ) {p q : ℕ}
    (hp5 : 5 ≤ p) (hq : q.Prime) (hpq : p < q) (hactive : q * q ≤ E) :
    jointProperCredit E L U p q =
      residueWindow (properCreditJointPeriod p * q) (properCreditLiftPattern E p q)
        (lowerCofactor L p) (properCreditClipLength E L U p q) := by
  have hp : 0 < p := by linarith
  ext k
  rw [jointProperCredit, Finset.mem_filter,
    jointOwnedCofactors_eq_jointResidueWindow E L U p hp5,
    mem_inclusive_residueWindow, properCreditClipLength, mem_inclusive_residueWindow,
    liftPattern_mod_mem hq.pos, le_min_iff]
  constructor
  · rintro ⟨⟨ha, hb, hr⟩, hsq, hd⟩
    have hclip := (square_reflection_clip hq.pos hactive).mp hsq
    have hkclip : k ≤ (E - q * q) / p :=
      (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using hclip)
    have hpkE : p * k ≤ E := hclip.trans (Nat.sub_le E (q * q))
    exact ⟨ha, ⟨hb, hkclip⟩, hr, (proper_reflected_strike_iff_phase hp hq hpq hpkE).mp hd⟩
  · rintro ⟨ha, ⟨hb, hkclip⟩, hr, hphase⟩
    have hclip : p * k ≤ E - q * q := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hkclip
    have hpkE : p * k ≤ E := hclip.trans (Nat.sub_le E (q * q))
    exact ⟨⟨ha, hb, hr⟩, (square_reflection_clip hq.pos hactive).mpr hclip,
      (proper_reflected_strike_iff_phase hp hq hpq hpkE).mpr hphase⟩

/-- Exact full-period mass plus the untouched initial-phase tail of the proper-credit row. -/
theorem jointProperCredit_exact_periods (E L U : ℕ) {p q : ℕ}
    (hp5 : 5 ≤ p) (hq : q.Prime) (hpq : p < q) (hactive : q * q ≤ E) :
    let T := properCreditJointPeriod p * q
    let n := properCreditClipLength E L U p q
    (jointProperCredit E L U p q).card =
      (n / T) * (properCreditJointPattern E p).card +
        (residueWindow T (properCreditLiftPattern E p q)
          (lowerCofactor L p) (n % T)).card := by
  dsimp only
  have hR : properCreditLiftPattern E p q ⊆ Finset.range (properCreditJointPeriod p * q) :=
    Finset.filter_subset _ _
  rw [jointProperCredit_eq_residueWindow E L U hp5 hq hpq hactive,
    card_residueWindow_quotient_remainder _ _ hR,
    card_properCreditLiftPattern E hp5 hq hpq]

/-- A symbolic credit floor, with a sharp finite-tail envelope, on the actual joint row. -/
theorem jointProperCredit_floor_bounds (E L U : ℕ) {p q : ℕ}
    (hp5 : 5 ≤ p) (hq : q.Prime) (hpq : p < q) (hactive : q * q ≤ E) :
    let T := properCreditJointPeriod p * q
    let n := properCreditClipLength E L U p q
    (n / T) * (properCreditJointPattern E p).card ≤
      (jointProperCredit E L U p q).card ∧
    (jointProperCredit E L U p q).card ≤
      (n / T) * (properCreditJointPattern E p).card +
        min (n % T) (properCreditJointPattern E p).card := by
  dsimp only
  rw [jointProperCredit_eq_residueWindow E L U hp5 hq hpq hactive]
  have h := card_residueWindow_floor_bounds
    (Nat.mul_pos (properCreditJointPeriod_pos p) hq.pos)
    (properCreditLiftPattern E p q) (Finset.filter_subset _ _)
    (lowerCofactor L p) (properCreditClipLength E L U p q)
  rwa [card_properCreditLiftPattern E hp5 hq hpq] at h

end FiveUP.MUR.ReciprocalCofactor
