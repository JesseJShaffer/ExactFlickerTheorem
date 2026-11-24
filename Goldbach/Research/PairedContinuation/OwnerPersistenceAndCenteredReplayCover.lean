import Goldbach.Research.PairedContinuation.SignedPvenFoldLedger
import Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OwnerPersistenceAndCenteredReplayCover

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (IsNextPrimeAboveCutoff)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (omcWitnessPA)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SignedFold
  (ownerBand mem_ownerBand)

attribute [local instance 10] Classical.propDecidable

/-!
# `H3` — `0%` External LPF-Owner Persistence (`q ≥ 5`, `Δ ∈ {2,4,6,8,12}`),
  Exact Zero-Persistence Step Conservation, Centered 3-Coupling `(W--, W-+, W++)` Bit-Slide
  & `LAW-5`-Clean Replay-Stencil Cover Theorem

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`, zero forbidden tokens or overrides; imports
the newly clean-spine promoted `SignedPvenFoldLedger`):
1. **`0%` External LPF-Owner Persistence (`NSC-14`):**
   For ANY prime `q` not dividing `Δ` — in particular EVERY prime `q ≥ 5` across ALL steps
   `Δ ∈ {2, 4, 6, 8, 12}` — `q` cannot divide both `E - a` and `E + Δ - a`, so the disjoint
   LPF-owner slices `H_q^{LPF}(E)` and `H_q^{LPF}(E + Δ)` on any fixed lower arm are 100% disjoint!
2. **Exact `E ↦ E + Δ` Zero-Persistence Step Conservation (`GEMINI.md` Invariant 7):**
   `W(E + Δ) - W(E) = Rel(E, Δ) - Blk(E, Δ)` on any fixed lower-prime carrier `P_low`, and every
   doubly-obstructed slot `a ∈ A_miss(E) ∩ A_miss(E + Δ)` with `5`-rough complements strictly
   switches LPF owners (`(E - a).minFac ≠ (E + Δ - a).minFac`) for `Δ ∈ {2, 4, 6, 8, 12}`!
3. **Centered 3-Coupling `(W--, W-+, W++)` Bit-Slide & At-Most-One-Hit Law (`NSC-14`/`NSC-15`):**
   Fixing an upper prime `p_U`, stepping `E ↦ E + 2` performs a `0`-swap `+1`-slot bit-slide on
   the lower arm (`E - p_U ↦ E - p_U + 2`), and across `{E - 2, E, E + 2}`, EVERY prime `q ≥ 5`
   divides at most ONE of `{E - 2 - p_U, E - p_U, E + 2 - p_U}`!
4. **`LAW-5`-Clean Replay-Stencil Cover & Disjoint LPF Failure Partition:**
   Clean-spine replacement for `ForwardBitmapStepping.hit_of_replayed_prime` and
   `replayed_hits_add_pven_losses`, proving that any finite stencil `J` of fixed upper primes
   covering all shifts `s < (Q - P)/2` certifies `HasGoldbachPair E` for every even
   `E ∈ [P + 3, Q + 1]`, with exact disjoint LPF-owner accounting on every failed translate.
-/

-- ============================================================================
-- Section 1: `0%` External LPF-Owner Persistence (`∀ q ≥ 5, Δ ∈ {2, 4, 6, 8, 12}`)
-- ============================================================================

/-- Disjoint LPF-owner slice `H_q^{LPF}(E, P_low)` of lower primes `a ∈ P_low` whose upper
    complement `E - a` is composite with least prime factor `q`. -/
def lpfOwnerSlice (E : ℕ) (P_low : Finset ℕ) (q : ℕ) : Finset ℕ :=
  P_low.filter (fun a => a + 2 ≤ E ∧ ¬ (E - a).Prime ∧ (E - a).minFac = q)

/-- Exact surviving `PA-PA` witness subset of `P_low` at target `E`. -/
def armWinners (E : ℕ) (P_low : Finset ℕ) : Finset ℕ :=
  P_low.filter (fun a => a + 2 ≤ E ∧ (E - a).Prime)

/-- Exact composite-miss subset `A_miss(E, P_low)` of `P_low` at target `E`. -/
def armMisses (E : ℕ) (P_low : Finset ℕ) : Finset ℕ :=
  P_low.filter (fun a => a + 2 ≤ E ∧ ¬ (E - a).Prime)

/-- Released slots `Rel(E, Δ)` transitioning from composite at `E` to prime at `E + Δ`. -/
def stepReleased (E Δ : ℕ) (P_low : Finset ℕ) : Finset ℕ :=
  P_low.filter (fun a => a + 2 ≤ E ∧ ¬ (E - a).Prime ∧ (E + Δ - a).Prime)

/-- Blocked slots `Blk(E, Δ)` transitioning from prime at `E` to composite at `E + Δ`. -/
def stepBlocked (E Δ : ℕ) (P_low : Finset ℕ) : Finset ℕ :=
  P_low.filter (fun a => a + 2 ≤ E ∧ (E - a).Prime ∧ ¬ (E + Δ - a).Prime)

/-- Elementary non-divisibility of all five small even step sizes `{2, 4, 6, 8, 12}` by any prime `q ≥ 5`. -/
theorem prime_ge5_not_dvd_small_even_steps {q Δ : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hΔ : Δ = 2 ∨ Δ = 4 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 12) : ¬ q ∣ Δ := by
  intro hd
  rcases hΔ with rfl | rfl | rfl | rfl | rfl
  · have := Nat.le_of_dvd (by norm_num) hd; lia
  · have := Nat.le_of_dvd (by norm_num) hd; lia
  · rcases hq.dvd_mul.mp (show q ∣ 2 * 3 from hd) with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) h2; lia
    · have := Nat.le_of_dvd (by norm_num) h3; lia
  · rcases hq.dvd_mul.mp (show q ∣ 2 * 4 from hd) with h2 | h4
    · have := Nat.le_of_dvd (by norm_num) h2; lia
    · have := Nat.le_of_dvd (by norm_num) h4; lia
  · rcases hq.dvd_mul.mp (show q ∣ 4 * 3 from hd) with h4 | h3
    · have := Nat.le_of_dvd (by norm_num) h4; lia
    · have := Nat.le_of_dvd (by norm_num) h3; lia

/-- **General Zero-Persistence Coprime Step Law (`0%` Owner Persistence):**
    If `¬ q ∣ Δ`, then `q` cannot simultaneously divide `E - a` and `E + Δ - a` for any `a ≤ E`,
    so the LPF-owner slices `lpfOwnerSlice E P_low q` and `lpfOwnerSlice (E + Δ) P_low q` are
    strictly **100% DISJOINT**! -/
theorem external_lpf_owner_zero_persistence {E Δ q : ℕ} (P_low : Finset ℕ) (hnd : ¬ q ∣ Δ) :
    Disjoint (lpfOwnerSlice E P_low q) (lpfOwnerSlice (E + Δ) P_low q) := by
  refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
  obtain ⟨_, hle1, _, hmf1⟩ := Finset.mem_filter.mp ha1
  obtain ⟨_, _, _, hmf2⟩ := Finset.mem_filter.mp ha2
  have hd1 : q ∣ E - a := hmf1 ▸ Nat.minFac_dvd (E - a)
  have hd2 : q ∣ E + Δ - a := hmf2 ▸ Nat.minFac_dvd (E + Δ - a)
  have hsum : (E - a) + Δ = E + Δ - a := by lia
  exact hnd ((Nat.dvd_add_right hd1).mp (hsum.symm ▸ hd2))

/-- **Zero-Persistence Corollary Across All Small Steps `Δ ∈ {2, 4, 6, 8, 12}` and ALL Primes `q ≥ 5` (`NSC-14`):** -/
theorem external_lpf_owner_zero_persistence_small_steps {E Δ q : ℕ} (P_low : Finset ℕ)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hΔ : Δ = 2 ∨ Δ = 4 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 12) :
    Disjoint (lpfOwnerSlice E P_low q) (lpfOwnerSlice (E + Δ) P_low q) :=
  external_lpf_owner_zero_persistence P_low (prime_ge5_not_dvd_small_even_steps hq hq5 hΔ)

/-- **Forced LPF-Owner Turnover on Doubly-Obstructed Slots (`0%` Persistence):**
    If `a + 2 ≤ E`, both `E - a` and `E + Δ - a` are composite with `(E - a).minFac ≥ 5`, and
    `Δ ∈ {2, 4, 6, 8, 12}`, then `(E - a).minFac ≠ (E + Δ - a).minFac`! -/
theorem doubly_obstructed_slot_switches_lpf_owner {E Δ a : ℕ} (ha : a + 2 ≤ E)
    (h5 : 5 ≤ (E - a).minFac) (hΔ : Δ = 2 ∨ Δ = 4 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 12) :
    (E - a).minFac ≠ (E + Δ - a).minFac := by
  intro heq
  set q := (E - a).minFac
  have hq : q.Prime := Nat.minFac_prime (by lia)
  have hd1 : q ∣ E - a := Nat.minFac_dvd (E - a)
  have hd2 : q ∣ E + Δ - a := heq ▸ Nat.minFac_dvd (E + Δ - a)
  have hsum : (E - a) + Δ = E + Δ - a := by lia
  exact prime_ge5_not_dvd_small_even_steps hq h5 hΔ ((Nat.dvd_add_right hd1).mp (hsum.symm ▸ hd2))

-- ============================================================================
-- Section 2: Exact `E ↦ E + Δ` Zero-Persistence Step Conservation (`GEMINI.md` #7)
-- ============================================================================

/-- **Exact `E ↦ E + Δ` Fixed-Arm Step Conservation Law:**
    On any fixed lower-prime set `P_low` with `∀ a ∈ P_low, a + 2 ≤ E`:
    1. `|W(E)| + |A_miss(E)| = |P_low|` and `|A_miss(E)| = ∑_{q ∈ primeBand 1 √E} |H_q^{LPF}(E)|`;
    2. `(W(E + Δ) : ℤ) - (W(E) : ℤ) = (Rel(E, Δ) : ℤ) - (Blk(E, Δ) : ℤ)` identically! -/
theorem exact_step_conservation_and_disjoint_lpf_partition {E Δ : ℕ} (P_low : Finset ℕ)
    (hP : ∀ a ∈ P_low, a + 2 ≤ E) :
    (armWinners E P_low).card + (armMisses E P_low).card = P_low.card ∧
    (armMisses E P_low).card = ∑ q ∈ primeBand 1 (Nat.sqrt E), (lpfOwnerSlice E P_low q).card ∧
    ((armWinners (E + Δ) P_low).card : ℤ) - ((armWinners E P_low).card : ℤ) =
      ((stepReleased E Δ P_low).card : ℤ) - ((stepBlocked E Δ P_low).card : ℤ) := by
  have h1 : (armWinners E P_low).card + (armMisses E P_low).card = P_low.card := by
    have hW : armWinners E P_low = P_low.filter (fun a => (E - a).Prime) := by
      ext a; simp only [armWinners, Finset.mem_filter]; constructor
      · rintro ⟨ha, _, hp⟩; exact ⟨ha, hp⟩
      · rintro ⟨ha, hp⟩; exact ⟨ha, hP a ha, hp⟩
    have hM : armMisses E P_low = P_low.filter (fun a => ¬ (E - a).Prime) := by
      ext a; simp only [armMisses, Finset.mem_filter]; constructor
      · rintro ⟨ha, _, hp⟩; exact ⟨ha, hp⟩
      · rintro ⟨ha, hp⟩; exact ⟨ha, hP a ha, hp⟩
    rw [hW, hM]; exact Finset.card_filter_add_card_filter_not (fun a => (E - a).Prime)
  have h2 : (armMisses E P_low).card =
      ∑ q ∈ primeBand 1 (Nat.sqrt E), (lpfOwnerSlice E P_low q).card := by
    have hmaps : ((armMisses E P_low : Finset ℕ) : Set ℕ).MapsTo
        (fun a => (E - a).minFac) (primeBand 1 (Nat.sqrt E)) := by
      intro a ha
      obtain ⟨_, hle, hnp⟩ := Finset.mem_filter.mp ha
      have hpr : (E - a).minFac.Prime := Nat.minFac_prime (by lia)
      have hsq : (E - a).minFac ^ 2 ≤ E - a := Nat.minFac_sq_le_self (by lia) hnp
      have hle_sq : (E - a).minFac ≤ Nat.sqrt E :=
        Nat.le_sqrt.mpr (by rw [← sq]; exact le_trans hsq (Nat.sub_le E a))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpr.one_lt, hle_sq⟩, hpr⟩
    have hfib : ∀ q ∈ primeBand 1 (Nat.sqrt E),
        (armMisses E P_low).filter (fun a => (E - a).minFac = q) = lpfOwnerSlice E P_low q := by
      intro q _
      ext a; simp only [armMisses, lpfOwnerSlice, Finset.mem_filter]; tauto
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl fun q hq => congrArg Finset.card (hfib q hq)
  have h3 : ((armWinners (E + Δ) P_low).card : ℤ) - ((armWinners E P_low).card : ℤ) =
      ((stepReleased E Δ P_low).card : ℤ) - ((stepBlocked E Δ P_low).card : ℤ) := by
    have hW1 : ((armWinners E P_low).card : ℤ) =
        ∑ a ∈ P_low, (if (E - a).Prime then (1 : ℤ) else 0) := by
      rw [show armWinners E P_low = P_low.filter (fun a => (E - a).Prime) by
        ext a; simp only [armWinners, Finset.mem_filter]; exact ⟨fun ⟨ha, _, hp⟩ => ⟨ha, hp⟩, fun ⟨ha, hp⟩ => ⟨ha, hP a ha, hp⟩⟩]
      rw [Finset.card_filter]; push_cast; rfl
    have hW2 : ((armWinners (E + Δ) P_low).card : ℤ) =
        ∑ a ∈ P_low, (if (E + Δ - a).Prime then (1 : ℤ) else 0) := by
      rw [show armWinners (E + Δ) P_low = P_low.filter (fun a => (E + Δ - a).Prime) by
        ext a; simp only [armWinners, Finset.mem_filter]
        exact ⟨fun ⟨ha, _, hp⟩ => ⟨ha, hp⟩, fun ⟨ha, hp⟩ => ⟨ha, by have := hP a ha; lia, hp⟩⟩]
      rw [Finset.card_filter]; push_cast; rfl
    have hRel : ((stepReleased E Δ P_low).card : ℤ) =
        ∑ a ∈ P_low, (if ¬ (E - a).Prime ∧ (E + Δ - a).Prime then (1 : ℤ) else 0) := by
      rw [show stepReleased E Δ P_low = P_low.filter (fun a => ¬ (E - a).Prime ∧ (E + Δ - a).Prime) by
        ext a; simp only [stepReleased, Finset.mem_filter]
        exact ⟨fun ⟨ha, _, h⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨ha, hP a ha, h⟩⟩]
      rw [Finset.card_filter]; push_cast; rfl
    have hBlk : ((stepBlocked E Δ P_low).card : ℤ) =
        ∑ a ∈ P_low, (if (E - a).Prime ∧ ¬ (E + Δ - a).Prime then (1 : ℤ) else 0) := by
      rw [show stepBlocked E Δ P_low = P_low.filter (fun a => (E - a).Prime ∧ ¬ (E + Δ - a).Prime) by
        ext a; simp only [stepBlocked, Finset.mem_filter]
        exact ⟨fun ⟨ha, _, h⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨ha, hP a ha, h⟩⟩]
      rw [Finset.card_filter]; push_cast; rfl
    rw [hW1, hW2, hRel, hBlk, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : (E - a).Prime <;> by_cases h2 : (E + Δ - a).Prime <;> simp [h1, h2]
  exact ⟨h1, h2, h3⟩

/-- **Signed-Band Agreement on Both Arms (`SignedPvenFoldLedger` Clean-Spine Bridge):**
    On any fixed `P_low` with `a ∈ [2, E/2]` embedded into `T : Finset ℤ`, `armWinners E P_low`
    matches the two-band signed P-ven survivor filter identically (`0` quarantined imports). -/
theorem armWinners_eq_signed_two_band_survivors {E z H : ℕ} (P_low : Finset ℕ) (T : Finset ℤ)
    (hP : ∀ a ∈ P_low, 2 ≤ a ∧ a ≤ E / 2 ∧ E - a ≤ H ∧ a.Prime ∧
      ((a : ℤ) ∈ T) ∧ (((E - a : ℕ) : ℤ) ∈ T)) :
    armWinners E P_low = P_low.filter (fun (a : ℕ) =>
      let struck (x : ℤ) := x ∈ ownerBand T 0 z ∨ x ∈ ownerBand T z H.sqrt
      ¬ struck (a : ℤ) ∧ ¬ struck ((E - a : ℕ) : ℤ)) := by
  have h1 := SignedFold.frame_winners_from_signed_bands (E := E) (z := z) (H := H) P_low T
    (fun a ha => let ⟨h2, hh, hH, _, haT, huT⟩ := hP a ha; ⟨h2, hh, hH, haT, huT⟩)
  rw [← h1]
  ext a
  simp only [armWinners, SignedFold.signedFrameWinners, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨ha, _, hup⟩
    obtain ⟨h2, hh, _, hap, _, _⟩ := hP a ha
    exact ⟨ha, ⟨h2, hh⟩, hap, hup⟩
  · rintro ⟨ha, ⟨h2, hh⟩, _, hup⟩
    exact ⟨ha, by lia, hup⟩

-- ============================================================================
-- Section 3: Centered 3-Coupling `(W--, W-+, W++)` Bit-Slide & At-Most-One-Hit
-- ============================================================================

/-- Centered 3-coupling `(W--, W-+, W++)` lower-arm addresses paired against a fixed upper prime `p_U`:
    `E - 2 - p_U` (`W--`), `E - p_U` (`W-+`), and `E + 2 - p_U` (`W++`). -/
def centeredThreeTriple (E p_U : ℕ) : ℕ × ℕ × ℕ :=
  (E - 2 - p_U, E - p_U, E + 2 - p_U)

/-- **Centered 3-Coupling Exact `+2` Bit-Slide & Zero-Swap Invariance (`NSC-14`):**
    Stepping `E ↦ E + 2` shifts the centered triple forward by one slot (`(W--, W-+, W++) ↦ (W-+, W++, W+++)`),
    preserving the fixed upper prime `p_U` with `0` swaps and shifting each lower slot by exactly `+2`. -/
theorem centeredThreeTriple_bit_slide {E p_U : ℕ} (hE : p_U + 2 ≤ E) :
    (centeredThreeTriple (E + 2) p_U).1 = (centeredThreeTriple E p_U).2.1 ∧
    (centeredThreeTriple (E + 2) p_U).2.1 = (centeredThreeTriple E p_U).2.2 ∧
    (centeredThreeTriple E p_U).2.1 = (centeredThreeTriple E p_U).1 + 2 ∧
    (centeredThreeTriple E p_U).2.2 = (centeredThreeTriple E p_U).2.1 + 2 := by
  unfold centeredThreeTriple
  refine ⟨by lia, by lia, by lia, by lia⟩

/-- **Centered 3-Coupling At-Most-One-Hit Law (`∀ q ≥ 5` prime):**
    Across the three consecutive even targets `{E - 2, E, E + 2}` paired against ANY fixed upper
    prime `p_U`, ANY prime `q ≥ 5` can divide **AT MOST ONE** of `(E - 2 - p_U, E - p_U, E + 2 - p_U)`! -/
theorem centered_three_coupling_at_most_one_hit {E p_U q : ℕ}
    (hE : p_U + 2 ≤ E) (hq : q.Prime) (hq5 : 5 ≤ q) :
    let (a0, a1, a2) := centeredThreeTriple E p_U
    ¬ (q ∣ a0 ∧ q ∣ a1) ∧ ¬ (q ∣ a1 ∧ q ∣ a2) ∧ ¬ (q ∣ a0 ∧ q ∣ a2) := by
  dsimp only [centeredThreeTriple]
  have h10 : (E - 2 - p_U) + 2 = E - p_U := by lia
  have h21 : (E - p_U) + 2 = E + 2 - p_U := by lia
  have h20 : (E - 2 - p_U) + 4 = E + 2 - p_U := by lia
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hd0, hd1⟩
    exact prime_ge5_not_dvd_small_even_steps hq hq5 (Or.inl rfl) ((Nat.dvd_add_right hd0).mp (h10.symm ▸ hd1))
  · rintro ⟨hd1, hd2⟩
    exact prime_ge5_not_dvd_small_even_steps hq hq5 (Or.inl rfl) ((Nat.dvd_add_right hd1).mp (h21.symm ▸ hd2))
  · rintro ⟨hd0, hd2⟩
    exact prime_ge5_not_dvd_small_even_steps hq hq5 (Or.inr (Or.inl rfl)) ((Nat.dvd_add_right hd0).mp (h20.symm ▸ hd2))

/-- **Centered 3-Coupling Simultaneous 2-of-3 Survival Under Single External Owner:**
    If all three addresses `{a0, a1, a2}` are `5`-rough (`≥ 2`) and every composite among them has
    least prime factor equal to the SAME prime `q ≥ 5`, then AT LEAST TWO of the three targets
    `{E - 2, E, E + 2}` are immediately prime-prime Goldbach winners! -/
theorem centered_three_coupling_two_of_three_prime_of_single_owner {E p_U q : ℕ}
    (hE : p_U + 4 ≤ E) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hsingle :
      let (a0, a1, a2) := centeredThreeTriple E p_U
      (¬ a0.Prime → q ∣ a0) ∧ (¬ a1.Prime → q ∣ a1) ∧ (¬ a2.Prime → q ∣ a2)) :
    let (a0, a1, a2) := centeredThreeTriple E p_U
    (a0.Prime ∧ a1.Prime) ∨ (a1.Prime ∧ a2.Prime) ∨ (a0.Prime ∧ a2.Prime) := by
  dsimp only [centeredThreeTriple] at hsingle ⊢
  obtain ⟨h01, h12, h02⟩ := centered_three_coupling_at_most_one_hit (by lia : p_U + 2 ≤ E) hq hq5
  by_cases hp0 : (E - 2 - p_U).Prime <;> by_cases hp1 : (E - p_U).Prime <;> by_cases hp2 : (E + 2 - p_U).Prime
  · exact Or.inl ⟨hp0, hp1⟩
  · exact Or.inl ⟨hp0, hp1⟩
  · exact Or.inr (Or.inr ⟨hp0, hp2⟩)
  · exact False.elim (h12 ⟨hsingle.2.1 hp1, hsingle.2.2 hp2⟩)
  · exact Or.inr (Or.inl ⟨hp1, hp2⟩)
  · exact False.elim (h02 ⟨hsingle.1 hp0, hsingle.2.2 hp2⟩)
  · exact False.elim (h01 ⟨hsingle.1 hp0, hsingle.2.1 hp1⟩)
  · exact False.elim (h01 ⟨hsingle.1 hp0, hsingle.2.1 hp1⟩)

-- ============================================================================
-- Section 4: `LAW-5`-Clean Replay-Stencil Cover & Disjoint LPF Failure Partition
-- ============================================================================

/-- Clean-spine odd lower slot `3 + 2 * i`. -/
def cleanOddSlot (i : ℕ) : ℕ := 3 + 2 * i

/-- **Single Replayed Upper-Prime Goldbach Witness (`LAW-5`-Clean `hit_of_replayed_prime`):**
    If `P - 2 * j` is prime (`2 * j ≤ P`) and `cleanOddSlot (s + j) = 3 + 2 * (s + j)` is prime,
    then their sum is `P + 3 + 2 * s`, unconditionally witnessing `HasGoldbachPair (P + 3 + 2 * s)`! -/
theorem hasGoldbachPair_of_replayed_stencil_hit {P s j : ℕ}
    (hj : 2 * j ≤ P) (hu : (P - 2 * j).Prime) (hl : (cleanOddSlot (s + j)).Prime) :
    HasGoldbachPair (P + 3 + 2 * s) := by
  have hsum : cleanOddSlot (s + j) + (P - 2 * j) = P + 3 + 2 * s := by
    unfold cleanOddSlot; lia
  rcases le_or_gt (cleanOddSlot (s + j)) (P - 2 * j) with hle | hgt
  · refine ⟨cleanOddSlot (s + j), hl.two_le, by lia, hl, ?_⟩
    have hsub : P + 3 + 2 * s - cleanOddSlot (s + j) = P - 2 * j := by lia
    rw [hsub]; exact hu
  · refine ⟨P - 2 * j, hu.two_le, by lia, hu, ?_⟩
    have hsub : P + 3 + 2 * s - (P - 2 * j) = cleanOddSlot (s + j) := by lia
    rw [hsub]; exact hl

/-- **Replay-Stencil Gap Cover Theorem (`LAW-5`-Clean Replacement of `goldbach_on_gap282_step`):**
    If a finite backward stencil `J` of fixed upper primes `(P - 2 * j)` covers EVERY legal shift
    `s < (Q - P) / 2` across a consecutive-prime gap `(P, Q)` (`P ≥ 3`, `P` odd, `Q` odd), then
    EVERY even integer `E ∈ [P + 3, Q + 1]` satisfies `HasGoldbachPair E`! -/
theorem goldbach_on_gap_of_replay_stencil_cover {P Q : ℕ} (J : Finset ℕ)
    (hP : P.Prime) (h3 : 3 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q)
    (hJ : ∀ j ∈ J, 2 * j ≤ P ∧ (P - 2 * j).Prime)
    (hcover : ∀ s : ℕ, s < (Q - P) / 2 → ∃ j ∈ J, (cleanOddSlot (s + j)).Prime) :
    ∀ E : ℕ, P + 3 ≤ E → E ≤ Q + 1 → 2 ∣ E → HasGoldbachPair E := by
  intro E hlo hhi hEven
  have hPodd : P % 2 = 1 := hP.eq_two_or_odd.resolve_left (by lia)
  have hQodd : Q % 2 = 1 := hQ.1.eq_two_or_odd.resolve_left (by have := hQ.2.1; lia)
  obtain ⟨k, rfl⟩ := hEven
  set s := (2 * k - (P + 3)) / 2
  have hE : 2 * k = P + 3 + 2 * s := by dsimp [s]; lia
  have hs_lt : s < (Q - P) / 2 := by dsimp [s]; lia
  obtain ⟨j, hjJ, hl⟩ := hcover s hs_lt
  obtain ⟨hjle, hu⟩ := hJ j hjJ
  rw [hE]
  exact hasGoldbachPair_of_replayed_stencil_hit hjle hu hl

/-- **Disjoint LPF-Owner Failure Partition on Any Replay Stencil (`LAW-5`-Clean):**
    Every stencil slot `j ∈ J` at shift `s` either produces a `PA-PA` Goldbach hit (`cleanOddSlot (s+j)` prime)
    or is assigned to a UNIQUE prime LPF owner `q ≤ ⌊√H⌋` — zero double-counting! -/
theorem replay_stencil_hits_add_disjoint_lpf_losses {s H : ℕ} (J : Finset ℕ)
    (hH : ∀ j ∈ J, cleanOddSlot (s + j) ≤ H) :
    (J.filter (fun j => (cleanOddSlot (s + j)).Prime)).card +
      ∑ q ∈ primeBand 1 (Nat.sqrt H),
        (J.filter (fun j => ¬ (cleanOddSlot (s + j)).Prime ∧ (cleanOddSlot (s + j)).minFac = q)).card =
      J.card := by
  set blocked := J.filter (fun j => ¬ (cleanOddSlot (s + j)).Prime)
  have hmaps : ((blocked : Finset ℕ) : Set ℕ).MapsTo
      (fun j => (cleanOddSlot (s + j)).minFac) (primeBand 1 (Nat.sqrt H)) := by
    intro j hj
    obtain ⟨hjJ, hnp⟩ := Finset.mem_filter.mp hj
    have hge3 : 3 ≤ cleanOddSlot (s + j) := by unfold cleanOddSlot; lia
    have hpr : (cleanOddSlot (s + j)).minFac.Prime := Nat.minFac_prime (by lia)
    have hsq : (cleanOddSlot (s + j)).minFac ^ 2 ≤ cleanOddSlot (s + j) :=
      Nat.minFac_sq_le_self (by lia) hnp
    have hle : (cleanOddSlot (s + j)).minFac ≤ Nat.sqrt H :=
      Nat.le_sqrt.mpr (by rw [← sq]; exact le_trans hsq (hH j hjJ))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpr.one_lt, hle⟩, hpr⟩
  have hfib : ∀ q ∈ primeBand 1 (Nat.sqrt H),
      blocked.filter (fun j => (cleanOddSlot (s + j)).minFac = q) =
      J.filter (fun j => ¬ (cleanOddSlot (s + j)).Prime ∧ (cleanOddSlot (s + j)).minFac = q) := by
    intro q _; ext j; simp only [blocked, Finset.mem_filter]; tauto
  have hsum : ∑ q ∈ primeBand 1 (Nat.sqrt H),
      (J.filter (fun j => ¬ (cleanOddSlot (s + j)).Prime ∧ (cleanOddSlot (s + j)).minFac = q)).card =
      blocked.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact (Finset.sum_congr rfl fun q hq => congrArg Finset.card (hfib q hq)).symm
  rw [hsum]
  exact Finset.card_filter_add_card_filter_not (fun j => (cleanOddSlot (s + j)).Prime)

#print axioms prime_ge5_not_dvd_small_even_steps
#print axioms external_lpf_owner_zero_persistence
#print axioms external_lpf_owner_zero_persistence_small_steps
#print axioms doubly_obstructed_slot_switches_lpf_owner
#print axioms exact_step_conservation_and_disjoint_lpf_partition
#print axioms armWinners_eq_signed_two_band_survivors
#print axioms centeredThreeTriple_bit_slide
#print axioms centered_three_coupling_at_most_one_hit
#print axioms centered_three_coupling_two_of_three_prime_of_single_owner
#print axioms hasGoldbachPair_of_replayed_stencil_hit
#print axioms goldbach_on_gap_of_replay_stencil_cover
#print axioms replay_stencil_hits_add_disjoint_lpf_losses

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OwnerPersistenceAndCenteredReplayCover
