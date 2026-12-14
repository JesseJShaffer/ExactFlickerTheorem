module

public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred shellIoc)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
  (shellTop)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge
  (straddlingSemiprimePred cube_horizon_rotor shell_pair_straddles_midpoint
   properStrikeCofactor proper_strike_cofactor_spec)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
  (waveInterval waveIsDead)

/-- A row specified by a proper source pulse and its head-clear quotient.
The quotient carries no primality assumption. -/
def sourceCofactorPred (N z x : ℕ) : Prop :=
  ∃ p u : ℕ, p.Prime ∧ z < p ∧ p ≤ N ∧ 1 < u ∧ headClearPred z u ∧ x = p * u

/-- Finite source bank with the quotient read directly from the address. -/
def sourceCofactorSources (N z x : ℕ) : Finset ℕ :=
  (Finset.Ioc z N).filter
    (fun p => p.Prime ∧ 1 < x / p ∧ headClearPred z (x / p) ∧ x = p * (x / p))

theorem sourceCofactorSources_nonempty_iff (N z x : ℕ) :
    (sourceCofactorSources N z x).Nonempty ↔ sourceCofactorPred N z x := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hpIoc, pp, u1, clear, eq⟩ := Finset.mem_filter.mp hp
    exact ⟨p, x / p, pp, (Finset.mem_Ioc.mp hpIoc).1,
      (Finset.mem_Ioc.mp hpIoc).2, u1, clear, eq⟩
  · rintro ⟨p, u, pp, pz, pN, u1, clear, eq⟩
    have dvd : p ∣ x := eq.symm ▸ dvd_mul_right p u
    have divEq : x / p = u :=
      Nat.eq_of_mul_eq_mul_left pp.pos ((Nat.mul_div_cancel' dvd).trans eq)
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨pz, pN⟩,
      pp, divEq ▸ u1, divEq ▸ clear, ?_⟩⟩
    simpa only [divEq] using eq

instance decSourceCofactorPred (N z x : ℕ) : Decidable (sourceCofactorPred N z x) :=
  decidable_of_iff (sourceCofactorSources N z x).Nonempty
    (sourceCofactorSources_nonempty_iff N z x)

/-- The source and quotient readout is exact on the physical cube-cut shell. -/
theorem sourceCofactor_iff_straddling {N z x : ℕ}
    (hN : 1 ≤ N) (cut : shellTop N < (z + 1) ^ 3)
    (hx : x ∈ shellIoc N) :
    sourceCofactorPred N z x ↔ straddlingSemiprimePred N z x := by
  constructor
  · rintro ⟨p, u, pp, pz, pN, u1, uclear, eq⟩
    have x2 : 2 ≤ x := by
      have lo := (Finset.mem_Ioc.mp hx).1
      nlinarith
    have clear : headClearPred z x := by
      intro a ap az dvd
      rw [eq] at dvd
      exact (ap.dvd_mul.mp dvd).elim
        (fun d => (not_le_of_gt pz) (((Nat.prime_dvd_prime_iff_eq ap pp).mp d) ▸ az))
        (uclear a ap az)
    have composite : ¬ x.Prime := by
      rw [eq]
      exact Nat.not_prime_mul pp.ne_one (Nat.ne_of_gt u1)
    rcases cube_horizon_rotor x2 (Finset.mem_Ioc.mp hx).2 clear cut with
      ⟨prime, _⟩ | ⟨a, b, pa, pb, az, ab, prod, _⟩
    · exact False.elim (composite prime)
    · obtain ⟨aN, Nb⟩ := shell_pair_straddles_midpoint ab (prod ▸ hx)
      exact ⟨a, b, pa, pb, az, aN, Nb, prod⟩
  · rintro ⟨p, q, pp, pq, pz, pN, Nq, eq⟩
    refine ⟨p, q, pp, pz, pN, lt_of_le_of_lt hN Nq, ?_, eq⟩
    intro a ap az dvd
    have aq := (Nat.prime_dvd_prime_iff_eq ap pq).mp dvd
    exact (not_le_of_gt (pz.trans (pN.trans_lt Nq))) (aq ▸ az)

/-- A cube-frontier shell row has at most one source-bank contributor.
This is a pointwise first-owner statement, without a counting estimate. -/
theorem sourceCofactorSources_card_le_one {N z x : ℕ}
    (hN : 1 ≤ N) (cut : shellTop N < (z + 1) ^ 3)
    (hx : x ∈ shellIoc N) : (sourceCofactorSources N z x).card ≤ 1 := by
  by_cases h : (sourceCofactorSources N z x).Nonempty
  · obtain ⟨a, b, pa, pb, az, aN, Nb, eq⟩ :=
      (sourceCofactor_iff_straddling hN cut hx).mp
        ((sourceCofactorSources_nonempty_iff N z x).mp h)
    have subset : sourceCofactorSources N z x ⊆ {a} := by
      intro p hp
      obtain ⟨hpIoc, pp, _, _, pEq⟩ := Finset.mem_filter.mp hp
      have pN := (Finset.mem_Ioc.mp hpIoc).2
      have pd : p ∣ a * b := by
        rw [← eq]
        exact pEq.symm ▸ dvd_mul_right p (x / p)
      have same : p = a := (pp.dvd_mul.mp pd).elim
        (fun da => (Nat.prime_dvd_prime_iff_eq pp pa).mp da)
        (fun db => by
          have pbEq := (Nat.prime_dvd_prime_iff_eq pp pb).mp db
          exact False.elim ((not_le_of_gt Nb) (pbEq ▸ pN)))
      exact Finset.mem_singleton.mpr same
    exact (Finset.card_le_card subset).trans (by simp)
  · have zero : (sourceCofactorSources N z x).card = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      exact h (Finset.card_pos.mp pos)
    simp [zero]

/-- The same row read through the compiled FTDM square-onset pulse and quotient.
The physical address remains `A * t + r`; no quotient prime test is included. -/
def ftdmSourceCofactorPred (A : ℕ) (hA : 1 ≤ A) (N z t r : ℕ) : Prop :=
  ∃ (p : ℕ) (hp : p.Prime) (u : ℕ),
    z < p ∧ p ≤ N ∧ headClearPred z u ∧
      properStrikeCofactor A hA p hp t r = some u

/-- On a physical shell row, the FTDM source pulse and head-clear quotient
select precisely the upper-straddling semiprime species. -/
theorem ftdmSourceCofactor_iff_straddling {A N z t r : ℕ}
    (hA : 1 ≤ A) (hN : 1 ≤ N) (cut : shellTop N < (z + 1) ^ 3)
    (hx : A * t + r ∈ shellIoc N) :
    ftdmSourceCofactorPred A hA N z t r ↔
      straddlingSemiprimePred N z (A * t + r) := by
  rw [← sourceCofactor_iff_straddling hN cut hx]
  constructor
  · rintro ⟨p, pp, u, pz, pN, uclear, pulse⟩
    obtain ⟨pu, eq⟩ := (proper_strike_cofactor_spec hA pp).mp pulse
    exact ⟨p, u, pp, pz, pN, lt_of_lt_of_le pp.one_lt pu, uclear, eq⟩
  · rintro ⟨p, u, pp, pz, pN, u1, uclear, eq⟩
    have Nu : N < u := by
      by_contra h
      have bounded : p * u ≤ N * N := Nat.mul_le_mul pN (Nat.le_of_not_gt h)
      exact Nat.not_lt_of_ge bounded (eq ▸ (Finset.mem_Ioc.mp hx).1)
    refine ⟨p, pp, u, pz, pN, uclear, ?_⟩
    exact (proper_strike_cofactor_spec hA pp).mpr ⟨pN.trans_lt Nu |>.le, eq⟩

/-- The source/quotient row is exactly a head-clear composite on the shell.
This statement is pointwise and therefore remains valid after any clipping. -/
theorem sourceCofactor_iff_headClear_composite {N z x : ℕ}
    (hN : 1 ≤ N) (cut : shellTop N < (z + 1) ^ 3)
    (hx : x ∈ shellIoc N) :
    sourceCofactorPred N z x ↔ headClearPred z x ∧ ¬ x.Prime := by
  rw [sourceCofactor_iff_straddling hN cut hx]
  constructor
  · rintro ⟨p, q, pp, pq, pz, pN, Nq, eq⟩
    have lo : N < x := by
      have h := (Finset.mem_Ioc.mp hx).1
      nlinarith
    constructor
    · intro a ap az dvd
      rw [eq] at dvd
      exact (ap.dvd_mul.mp dvd).elim
        (fun d => (not_le_of_gt pz) (((Nat.prime_dvd_prime_iff_eq ap pp).mp d) ▸ az))
        (fun d => (not_le_of_gt (pz.trans (pN.trans_lt Nq)))
          (((Nat.prime_dvd_prime_iff_eq ap pq).mp d) ▸ az))
    · intro prime
      have pd : p ∣ x := eq.symm ▸ dvd_mul_right p q
      have same := (Nat.prime_dvd_prime_iff_eq pp prime).mp pd
      exact (not_le_of_gt lo) (same ▸ pN)
  · rintro ⟨clear, composite⟩
    have x2 : 2 ≤ x := by
      have h := (Finset.mem_Ioc.mp hx).1
      nlinarith
    rcases cube_horizon_rotor x2 (Finset.mem_Ioc.mp hx).2 clear cut with
      ⟨prime, _⟩ | ⟨p, q, pp, pq, pz, ordered, eq, _⟩
    · exact False.elim (composite prime)
    · obtain ⟨pN, Nq⟩ := shell_pair_straddles_midpoint ordered (eq ▸ hx)
      exact ⟨p, q, pp, pq, pz, pN, Nq, eq⟩

/-- Exact source-only species ledger on every clipped physical carrier in the
shell, including a full FTDM wave, a bisected wave, or a selected address set. -/
theorem clipped_source_species_balance {N z : ℕ} (C : Finset ℕ)
    (hN : 1 ≤ N) (hz : z ≤ N) (cut : shellTop N < (z + 1) ^ 3)
    (hC : C ⊆ shellIoc N) :
    (C.filter (headClearPred z)).card =
      (C.filter Nat.Prime).card + (C.filter (sourceCofactorPred N z)).card := by
  have primeEq : (C.filter (headClearPred z)).filter Nat.Prime = C.filter Nat.Prime := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨xc, _⟩, prime⟩
      exact ⟨xc, prime⟩
    · rintro ⟨xc, prime⟩
      refine ⟨⟨xc, ?_⟩, prime⟩
      intro p pp pz dvd
      have same := (Nat.prime_dvd_prime_iff_eq pp prime).mp dvd
      have lo := (Finset.mem_Ioc.mp (hC xc)).1
      have Nx : N < x := by nlinarith
      exact (not_le_of_gt Nx) (same ▸ pz.trans hz)
  have debitEq : (C.filter (headClearPred z)).filter (fun x => ¬ x.Prime) =
      C.filter (sourceCofactorPred N z) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨xc, clear⟩, composite⟩
      exact ⟨xc, (sourceCofactor_iff_headClear_composite hN cut (hC xc)).mpr
        ⟨clear, composite⟩⟩
    · rintro ⟨xc, source⟩
      obtain ⟨clear, composite⟩ :=
        (sourceCofactor_iff_headClear_composite hN cut (hC xc)).mp source
      exact ⟨⟨xc, clear⟩, composite⟩
  rw [← primeEq, ← debitEq, Finset.card_filter_add_card_filter_not]

/-- The physically adjacent pair is one disjoint clipped carrier; the source
and quotient ledger is evaluated on its union, not on an averaged phase. -/
def adjacentPhysicalCarrier (A δ j : ℕ) : Finset ℕ :=
  waveInterval A δ j ∪ waveInterval A δ (j + 1)

/-- Both complete waves lie in one open square shell at the stated endpoints. -/
theorem adjacentPhysicalCarrier_subset_shell {N A δ j : ℕ}
    (hlo : N * N < j * A + δ)
    (hhi : (j + 2) * A + δ ≤ (N + 1) * (N + 1)) :
    adjacentPhysicalCarrier A δ j ⊆ shellIoc N := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨xl, xu⟩ := Finset.mem_Ico.mp hx
    exact Finset.mem_Ioc.mpr ⟨by nlinarith,
      Nat.le_sub_one_of_lt (by nlinarith : x < (N + 1) * (N + 1))⟩
  · obtain ⟨xl, xu⟩ := Finset.mem_Ico.mp hx
    exact Finset.mem_Ioc.mpr ⟨by nlinarith,
      Nat.le_sub_one_of_lt (by nlinarith : x < (N + 1) * (N + 1))⟩

/-- Exact two-wave Flicker/species ledger with unique proper source readout. -/
theorem adjacent_source_species_balance {N z A δ j : ℕ}
    (hN : 1 ≤ N) (hz : z ≤ N) (cut : shellTop N < (z + 1) ^ 3)
    (hlo : N * N < j * A + δ)
    (hhi : (j + 2) * A + δ ≤ (N + 1) * (N + 1)) :
    ((adjacentPhysicalCarrier A δ j).filter (headClearPred z)).card =
      ((adjacentPhysicalCarrier A δ j).filter Nat.Prime).card +
        ((adjacentPhysicalCarrier A δ j).filter (sourceCofactorPred N z)).card :=
  clipped_source_species_balance (adjacentPhysicalCarrier A δ j)
    hN hz cut (adjacentPhysicalCarrier_subset_shell hlo hhi)

/-- A strict source/quotient surplus on the union says at least one of the
two physical waves contains a prime. This is the exact producer interface. -/
theorem adjacent_source_surplus_yields_shell_prime {N z A δ j : ℕ}
    (hN : 1 ≤ N) (hz : z ≤ N) (cut : shellTop N < (z + 1) ^ 3)
    (hlo : N * N < j * A + δ)
    (hhi : (j + 2) * A + δ ≤ (N + 1) * (N + 1))
    (hsurplus :
      ((adjacentPhysicalCarrier A δ j).filter (headClearPred z)).card >
        ((adjacentPhysicalCarrier A δ j).filter (sourceCofactorPred N z)).card) :
    ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  have balance := adjacent_source_species_balance hN hz cut hlo hhi
  have positive : 0 < ((adjacentPhysicalCarrier A δ j).filter Nat.Prime).card := by
    nlinarith
  obtain ⟨p, hp⟩ := Finset.card_pos.mp positive
  have pC := (Finset.mem_filter.mp hp).1
  have pp := (Finset.mem_filter.mp hp).2
  have shell := adjacentPhysicalCarrier_subset_shell hlo hhi pC
  obtain ⟨pLo, pHi⟩ := Finset.mem_Ioc.mp shell
  have hsqpos : 1 ≤ (N + 1) * (N + 1) := by nlinarith
  have hsub : (N + 1) * (N + 1) - 1 + 1 = (N + 1) * (N + 1) :=
    Nat.sub_add_cancel hsqpos
  exact ⟨p, pp, pLo, by nlinarith⟩

/-- Double expiration is exactly saturation of the cube-frontier source
debit on the two physical waves, with no loss from counting source overlap. -/
theorem adjacent_double_dead_iff_source_saturation {N z A δ j : ℕ}
    (hN : 1 ≤ N) (hz : z ≤ N) (cut : shellTop N < (z + 1) ^ 3)
    (hlo : N * N < j * A + δ)
    (hhi : (j + 2) * A + δ ≤ (N + 1) * (N + 1)) :
    (waveIsDead A δ j ∧ waveIsDead A δ (j + 1)) ↔
      ((adjacentPhysicalCarrier A δ j).filter (headClearPred z)).card =
        ((adjacentPhysicalCarrier A δ j).filter (sourceCofactorPred N z)).card := by
  have balance := adjacent_source_species_balance hN hz cut hlo hhi
  constructor
  · rintro ⟨leftDead, rightDead⟩
    have empty : ((adjacentPhysicalCarrier A δ j).filter Nat.Prime) = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxC, pp⟩ := Finset.mem_filter.mp hx
        rcases Finset.mem_union.mp hxC with hl | hr
        · exact (leftDead x hl) pp |>.elim
        · exact (rightDead x hr) pp |>.elim
      · simp
    have zero : ((adjacentPhysicalCarrier A δ j).filter Nat.Prime).card = 0 := by
      simp [empty]
    nlinarith
  · intro equal
    have zero : ((adjacentPhysicalCarrier A δ j).filter Nat.Prime).card = 0 := by
      nlinarith
    have empty : ((adjacentPhysicalCarrier A δ j).filter Nat.Prime) = ∅ :=
      Finset.card_eq_zero.mp zero
    constructor
    · intro x hx pp
      have inC : x ∈ adjacentPhysicalCarrier A δ j := Finset.mem_union_left _ hx
      have inFilter : x ∈ (adjacentPhysicalCarrier A δ j).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨inC, pp⟩
      simp [empty] at inFilter
    · intro x hx pp
      have inC : x ∈ adjacentPhysicalCarrier A δ j := Finset.mem_union_right _ hx
      have inFilter : x ∈ (adjacentPhysicalCarrier A δ j).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨inC, pp⟩
      simp [empty] at inFilter

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
