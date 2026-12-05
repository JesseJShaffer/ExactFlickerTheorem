module

public import Goldbach.Research.PrimorialContinuation
public import Goldbach.Research.CubicSpecies
public import Operations.MUR.MURsummation
public import FlickerWaveform.Evolution.LucasLimiters
public import LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MURPlacements

@[expose] public section

open Operations.MUR.MURsummation
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover
open Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)

/-- The MUR winner count equals the semiprime count on the specific
    difference-of-squares positions belonging to that same target and window. -/
theorem MUR_count_eq_parabolic_semiprimes {M : ℕ} (hM : 7 ≤ M) :
    (mkFiveTermMURLedger M).G_ge7 =
      ((murAdmissibleRadiiGe7 M).filter (fun r => bigOmega (M ^ 2 - r ^ 2) = 2)).card := by
  classical
  change ((murAdmissibleRadiiGe7 M).filter (fun r =>
    (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
    (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card = _
  apply congrArg Finset.card
  ext r
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun hr => ?_
  obtain ⟨hrange, hcop, _⟩ := Finset.mem_filter.mp hr
  have hrlt := Finset.mem_range.mp hrange
  have hodd : (M - r) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (M - r) with h | h
    · exact False.elim (Nat.prime_two.not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by norm_num)))
    · exact h
  have hrall : r ∈ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      linarith [Nat.sub_add_cancel (show 6 ≤ M by linarith), Nat.sub_add_cancel (show 2 ≤ M by linarith)]), hodd⟩
  have laws := v58_perfectAntiShield_v59_redundancy_and_parabola_omega_laws (r := r)
    (show 3 ≤ M by linarith) ((v56BlockedOffsets M).image (v58CanonicalOwnerKey M))
    (fun x hx => Finset.mem_image_of_mem _ hx)
  have hchar := laws.2.2.2.2.2.2.1 hrall
  constructor
  · intro hpair
    exact hchar.mp (Finset.mem_filter.mpr ⟨hrall, hpair⟩)
  · intro hsemi
    exact (Finset.mem_filter.mp (hchar.mpr hsemi)).2

/-- Each surviving lower coordinate in the high MUR window contributes a
    distinct radius to the canonical five-term count, including the diagonal. -/
theorem clipped_prime_pairs_le_MUR {M : ℕ} (T : Finset ℕ)
    (hT : ∀ p ∈ T, 7 ≤ p ∧ p ≤ M) :
    (T.filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * M - p))).card ≤
      (mkFiveTermMURLedger M).G_ge7 := by
  classical
  change _ ≤ ((murAdmissibleRadiiGe7 M).filter (fun r =>
    (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
    (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)).card
  apply Finset.card_le_card_of_injOn (fun p => M - p)
  · intro p hp
    obtain ⟨hpT, hlo, hhi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp7, hpM⟩ := hT p hpT
    have hsub := Nat.sub_add_cancel hpM
    have hsum := Nat.sub_add_cancel (show p ≤ 2 * M by linarith)
    have hflip := Nat.sub_sub_self hpM
    have hreflect : M + (M - p) = 2 * M - p := by linarith
    have h6 : 6 ≤ M := by linarith
    have cop6 (x : ℕ) (hx : Nat.Prime x) (h7 : 7 ≤ x) : Nat.Coprime x 6 :=
      hx.coprime_iff_not_dvd.mpr fun hd => by linarith [Nat.le_of_dvd (by norm_num : 0 < 6) hd]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith [Nat.sub_add_cancel h6]), ?_⟩, ?_⟩
    · rw [hflip, hreflect]
      exact ⟨cop6 p hlo hp7, cop6 _ hhi (by linarith)⟩
    · rw [hflip, hreflect]
      exact ⟨hlo, hhi⟩
  · intro p hp t ht heq
    have h₁ := Nat.sub_add_cancel (hT p (Finset.mem_filter.mp hp).1).2
    have h₂ := Nat.sub_add_cancel (hT t (Finset.mem_filter.mp ht).1).2
    change M - p = M - t at heq
    linarith

/-- A lower bound for the canonical MUR count from the clipped product table.
    Its inputs use the primorial prefix and smaller-prime factor placements. -/
theorem MUR_floor_from_exact_placements {N b M H : ℕ} (T : Finset ℕ)
    (hb : IsNextPrimeAboveCutoff N b) (hcube : H < b ^ 3)
    (hT : ∀ p ∈ T, 7 ≤ p ∧ p ≤ M ∧ 2 * M - p ≤ H ∧
      Nat.Coprime p (primorialUpTo N) ∧ Nat.Coprime (2 * M - p) (primorialUpTo N)) :
    T.card ≤ (mkFiveTermMURLedger M).G_ge7 + (PrimorialContinuation.clippedCofactorPairs T (2 * M) b H).card := by
  have hcount := PrimorialContinuation.primePair_card_floor_from_clippedCofactors
    (E := 2 * M) T hb hcube (fun p hp => by
      obtain ⟨hp7, hpM, hhi, hl, hu⟩ := hT p hp
      have hs := Nat.sub_add_cancel (show p ≤ 2 * M by linarith)
      exact ⟨by linarith, by linarith, hhi, hl, hu⟩)
  exact hcount.trans (Nat.add_le_add_right (clipped_prime_pairs_le_MUR T
    (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩)) _)

/-- Square hits with a source dividing E contribute a certified bilateral
    correction to the MUR floor on the same target, once per lower coordinate. -/
theorem MUR_floor_with_resonantSquareCredits {M z : ℕ} (hz : 6 ≤ z)
    (hcube : 2 * M < (z + 1) ^ 3) :
    (CubicSpecies.cubicRoughLowerEndpoints M z).card + (CubicSpecies.resonantSquareCredits M z).card ≤
      (mkFiveTermMURLedger M).G_ge7 + (CubicSpecies.cubicLowerComposites M z).card +
        (CubicSpecies.cubicUpperComposites M z).card := by
  let T := CubicSpecies.cubicRoughLowerEndpoints M z
  have bounds (p : ℕ) (hp : p ∈ T) : 7 ≤ p ∧ p ≤ M := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact ⟨by linarith, hhi⟩
  have hconvert : CubicSpecies.cubicSpeciesCell M z .P_A .P_A =
      T.filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * M - p)) := by
    apply Finset.filter_congr
    intro p hp
    obtain ⟨h7, hmid⟩ := bounds p hp
    have hsum := Nat.sub_add_cancel (show p ≤ 2 * M by linarith)
    exact and_congr
      (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime (by linarith))
      (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime (by linarith))
  have hz2 : 2 ≤ z := by linarith
  have hbalance := CubicSpecies.cubicSpecies_conservation hz2 hcube
  dsimp only at hbalance
  have hwin := clipped_prime_pairs_le_MUR T bounds
  rw [← hconvert] at hwin
  have hcredit := Finset.card_le_card (CubicSpecies.resonantSquareCredits_subset_overlap hz2 hcube)
  linarith

/-- With the lower prime 17 held fixed, source 3 escapes on the fourth
    Fibonacci step. The new reflected value 161 has the different owner 7. -/
theorem fibonacci_escape_with_composite_mirror :
    let X := FlickerWaveform.Evolution.LucasLimiters.reflectedFibStreamInt (17 : ℤ)
    X 7 = 9 ∧ X 8 = 25 ∧ X 9 = 51 ∧ X 10 = 93 ∧ X 11 = 161 ∧
      ¬ (3 : ℤ) ∣ X 11 ∧ (7 : ℤ) ∣ X 11 ∧ ¬ Nat.Prime 161 := by
  dsimp only
  have hx : FlickerWaveform.Evolution.LucasLimiters.reflectedFibStreamInt 17 11 = 161 := rfl
  exact ⟨rfl, rfl, rfl, rfl, hx, by rw [hx]; norm_num, by rw [hx]; norm_num, by norm_num⟩

/-- For the audit's factorization-tree weight, every composite left by the
    cube screen has Catalan weight one and contributes zero Catalan excess. -/
theorem cube_screened_composite_catalan {n b : ℕ} (hn : 2 ≤ n)
    (hrough : b ≤ n.minFac) (hsize : n < b ^ 3) (hcomp : ¬ Nat.Prime n) :
    bigOmega n = 2 ∧ catalan (bigOmega n - 1) = 1 := by
  rcases LimitsAndBounds.PrimeGaps.MaxNextPrimeGap.post_cube_root_omega_ge_three_empty
      hn hrough hsize with h | h
  · exact False.elim (hcomp
      (LimitsAndBounds.GPFownershipRules.bigOmega_eq_one_imp_prime hn h))
  · exact ⟨h, by rw [h]; exact catalan_one⟩

/-- The upward two-step twin bridge from E-2 cannot supply a high pair
    on E4 or E10. Both of those target rails equal 1 modulo 3. -/
theorem strict_forward_twin_bridge_avoids_one_mod_three {p q : ℕ}
    (hp : Nat.Prime p) (htwin : Nat.Prime (p + 2)) (hq : Nat.Prime q)
    (hp3 : 3 < p) (hq3 : 3 < q) : (p + 2 + q) % 3 ≠ 1 := by
  have avoids (n : ℕ) (hn : Nat.Prime n) (hlarge : 3 < n) : n % 3 ≠ 0 := by
    intro h
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hn).mp (Nat.dvd_of_mod_eq_zero h)
    linarith
  have h1 := avoids p hp hp3
  have h2 := avoids (p + 2) htwin (by linarith)
  have h3 := avoids q hq hq3
  have hp_mod : p % 3 = 2 := by
    have hlt := Nat.mod_lt p (by norm_num : 0 < 3)
    by_contra hne
    have hp1 : p % 3 = 1 := by
      rcases Nat.eq_zero_or_pos (p % 3) with h0 | hpos
      · exact False.elim (h1 h0)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h | h
        · exact h.symm
        · exact False.elim (hne (by linarith))
    apply h2
    rw [Nat.add_mod, hp1]
  have hq_lt := Nat.mod_lt q (by norm_num : 0 < 3)
  rw [Nat.add_mod, Nat.add_mod p 2, hp_mod]
  rcases Nat.eq_zero_or_pos (q % 3) with h0 | hpos
  · exact False.elim (h3 h0)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1' | h2'
    · rw [← h1']; norm_num
    · have hq2 : q % 3 = 2 := by linarith
      rw [hq2]; norm_num

/-- Eventual strict twin-bridge coverage of either bottleneck rail would
    itself imply arbitrarily large twin primes. A factorial translate forces
    the complement of every bounded twin endpoint to be composite. -/
theorem unbounded_twins_of_eventual_twin_bridge {a start : ℕ} (ha : a = 2 ∨ a = 8)
    (hbridge : ∀ E : ℕ, start ≤ E → E % 12 = a →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime q ∧ p + 2 + q = E)
    (K : ℕ) : ∃ p : ℕ, K < p ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by
  let c := 12 - a
  let m := K + 2 + c
  let F := m.factorial * (start + m + 2)
  let E := 12 * F - c
  have hF : start + m + 2 ≤ F := le_mul_of_one_le_left' (Nat.factorial_pos m)
  have hc : c = 10 ∨ c = 4 := by
    dsimp [c]
    rcases ha with h | h <;> simp [h]
  have hcF : c ≤ 12 * F := by
    dsimp [m] at hF
    linarith
  have hE : E + c = 12 * F := Nat.sub_add_cancel hcF
  have hstart : start ≤ E := by
    dsimp [m] at hF
    linarith
  have hrail : E % 12 = a := by
    have ha_lt : a < 12 := by rcases ha with h | h <;> linarith
    have hac : a + c = 12 := by dsimp [c]; rcases ha with h | h <;> simp [h]
    have hF1 : 1 ≤ F := by dsimp [m] at hF; linarith
    have hE_eq : E = a + 12 * (F - 1) := by
      have hFsub := Nat.sub_add_cancel hF1
      linarith
    rw [hE_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
  obtain ⟨p, q, hp, htwin, hq, hsum⟩ := hbridge E hstart hrail
  refine ⟨p, ?_, hp, htwin⟩
  by_contra! hsmall
  let d := p + 2 + c
  have hdm : d ≤ m := by dsimp [d, m]; linarith
  have hlarge : 1 < d ∧ d < q := by dsimp [d, m] at *; constructor <;> linarith
  have hdF : d ∣ F := dvd_mul_of_dvd_left (Nat.dvd_factorial (by linarith) hdm) _
  have hdq : d ∣ q := by
    have heq : d + q = 12 * F := by dsimp [d]; linarith
    exact (Nat.dvd_add_right (dvd_refl d)).mp (heq ▸ dvd_mul_of_dvd_right hdF 12)
  rcases hq.eq_one_or_self_of_dvd d hdq with h | h <;> linarith

end
end ExactFlickerTheorem.Goldbach.Research.MURPlacements
