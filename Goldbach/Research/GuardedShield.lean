module

public import Goldbach.ExactFlickerGeneralizedGoldbachBinary
public import Goldbach.Research.LocalPrimeGap

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.GuardedShield

@[expose] public section

open Topologies.Domains.NaturalNumbers (natMax)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence
  (IsFirstNonDivisorPrime InGuardedUpperShieldZone guarded_upper_shield_prime_yields_goldbach_pair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

/-- If the shield cutoff lies inside a certified consecutive-prime gap, the right
    endpoint of the gap is the first possible prime in the protected zone. -/
theorem guardedUpperShield_contains_prime_iff_next_prime_le
    {M q_E p g : ℕ} (hnext : IsNextPrimeAboveCutoff p g)
    (hp : p ≤ natMax M (2 * M - q_E ^ 2))
    (hg : natMax M (2 * M - q_E ^ 2) < g) :
    (∃ x : ℕ, InGuardedUpperShieldZone M q_E x ∧ Nat.Prime x) ↔ g ≤ 2 * M - 3 := by
  constructor
  · rintro ⟨x, ⟨hxlo, hxhi⟩, hxpr⟩
    have hgle : g ≤ x := le_of_not_gt fun hxg => hnext.2.2 x (hp.trans_lt hxlo) hxg hxpr
    exact hgle.trans hxhi
  · intro hhi
    exact ⟨g, ⟨hg, hhi⟩, hnext.1⟩

/-- An upper prime in the protected zone supplies an ordered binary Goldbach pair. -/
theorem goldbachPrimePair_of_prime_in_guardedUpperShield
    {M q_E g : ℕ} (hq_E : IsFirstNonDivisorPrime M q_E)
    (hzone : InGuardedUpperShieldZone M q_E g) (hg : Nat.Prime g) :
    ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M), G.p₂ = g := by
  obtain ⟨hprime, hsum⟩ := guarded_upper_shield_prime_yields_goldbach_pair hq_E hzone hg
  have hMg := (le_max_left M (2 * M - q_E ^ 2)).trans_lt
    (LimitsAndBounds.GPFownershipRules.natMax_eq_max _ _ ▸ hzone.1)
  exact ⟨⟨2 * M - g, g, hprime, hg, by linarith, hsum⟩, rfl⟩

/-- A positive sub-cubic species surplus in a window contained in the protected
    zone certifies a Goldbach pair for its target. -/
theorem goldbachPrimePair_of_species_surplus_in_guardedUpperShield
    {A q_next M q_E p H : ℕ}
    (hq_E : IsFirstNonDivisorPrime M q_E)
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
    (hlo : natMax M (2 * M - q_E ^ 2) ≤ p) (hhi : p + 2 * H ≤ 2 * M - 3)
    (hwindow : ∀ n ∈ S.carrier, p < n ∧ n ≤ p + 2 * H)
    (hq : 2 ≤ q_next)
    (hsub : ∀ n ∈ S.carrier, q_next ≤ LimitsAndBounds.LPFownershipRules.lpfOf n ∧ n < q_next ^ 3)
    (hsurplus : (S.speciesFiber .SQ_A).card + (S.speciesFiber .P_B).card < S.carrier.card) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  obtain ⟨g, hnext, hbound⟩ :=
    LocalPrimeGap.nextPrime_le_two_mul_of_subCubic_species_surplus
      S hwindow hq hsub hsurplus
  obtain ⟨G, _⟩ := goldbachPrimePair_of_prime_in_guardedUpperShield
    hq_E ⟨hlo.trans_lt hnext.2.1, hbound.trans hhi⟩ hnext.1
  exact ⟨G⟩

/-- This unbounded squarelike `E ≡ 4 (mod 12)` family has no prime in the
    zone protected by its first missing odd prime, even though `5² ∣ E`. -/
theorem squarelike_E4_family_empty_guardedUpperShield (k : ℕ) :
    let M := 30050 + 2850 * k
    (2 * M) % 12 = 4 ∧ 5 ^ 2 ∣ 2 * M ∧ ResidualMidpoint M ∧
      IsFirstNonDivisorPrime M 3 ∧
      ¬ ∃ g : ℕ, InGuardedUpperShieldZone M 3 g ∧ Nat.Prime g := by
  dsimp only
  generalize hM : 30050 + 2850 * k = M
  have hE : 2 * M = 60100 + 5700 * k := by rw [← hM]; ring
  have hMlarge : 30050 ≤ M := by rw [← hM]; exact Nat.le_add_right _ _
  have hMcomp : ¬ Nat.Prime M := by
    intro hprime
    have hdiv : 5 ∣ M := ⟨6010 + 570 * k, by rw [← hM]; ring⟩
    rcases hprime.eq_one_or_self_of_dvd 5 hdiv with h1 | hself <;> linarith
  have h3not : ¬ 3 ∣ M := by
    intro hdiv
    have hmod := Nat.mod_eq_zero_of_dvd hdiv
    rw [← hM, show 2850 * k = 3 * (950 * k) by ring, Nat.add_mul_mod_self_left] at hmod
    norm_num at hmod
  have hmod12 : (2 * M) % 12 = 4 := by
    rw [hE, show 5700 * k = 12 * (475 * k) by ring, Nat.add_mul_mod_self_left]
  have hsq : 5 ^ 2 ∣ 2 * M := ⟨2404 + 228 * k, by rw [hE]; ring⟩
  have hblocked :
      ∀ g : ℕ, g + 3 ≤ 2 * M → 2 * M < g + 9 → ¬ Nat.Prime g := by
    intro g hlo hhi hg_pr
    have hsum : (2 * M - g) + g = 2 * M := Nat.sub_add_cancel (by linarith)
    have hg_large : 19 < g := by linarith
    have obstruction (d p a b : ℕ) (hd : 2 * M - g = d) (hp : 2 ≤ p) (hp19 : p ≤ 19)
        (hconst : d + p * a = 60100) (hstep : p * b = 5700) : False := by
      have hshift : p * (a + b * k) = p * a + 5700 * k := by
        rw [Nat.mul_add, ← Nat.mul_assoc, hstep]
      have hp_dvd : p ∣ g := ⟨a + b * k, by linarith⟩
      rcases hg_pr.eq_one_or_self_of_dvd p hp_dvd with heq | heq <;> linarith
    have hdlo : 3 ≤ 2 * M - g := by linarith
    have hdhi : 2 * M - g < 9 := by linarith
    interval_cases (2 * M - g)
    · exact obstruction 3 19 3163 300 rfl (by norm_num) (by norm_num) rfl rfl
    · exact obstruction 4 2 30048 2850 rfl (by norm_num) (by norm_num) rfl rfl
    · exact obstruction 5 5 12019 1140 rfl (by norm_num) (by norm_num) rfl rfl
    · exact obstruction 6 2 30047 2850 rfl (by norm_num) (by norm_num) rfl rfl
    · exact obstruction 7 3 20031 1900 rfl (by norm_num) (by norm_num) rfl rfl
    · exact obstruction 8 2 30046 2850 rfl (by norm_num) (by norm_num) rfl rfl
  have hE3 : (2 * M - 3) + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
  have hres : ResidualMidpoint M :=
    ⟨by linarith, hMcomp, hblocked (2 * M - 3) (by linarith) (by linarith)⟩
  refine ⟨hmod12, hsq, hres, ⟨Nat.prime_three, le_rfl, h3not, ?_⟩, ?_⟩
  · intro ℓ _ hlo hhi
    exact False.elim (hhi.not_ge hlo)
  · rintro ⟨g, ⟨hglo, hghi⟩, hg_pr⟩
    have hlow := (le_max_right M (2 * M - 3 ^ 2)).trans_lt
      (LimitsAndBounds.GPFownershipRules.natMax_eq_max _ _ ▸ hglo)
    have hE9 : (2 * M - 9) + 9 = 2 * M := Nat.sub_add_cancel (by linarith)
    norm_num at hlow
    exact hblocked g (by linarith) (by linarith) hg_pr

open OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem gap282_interior_composite :
    (List.range 281).all (fun i => !(isPrimeSqrtExec (436273010 + i))) = true := rfl

set_option maxRecDepth 20000 in
/-- The local forward horizon at 436273009 is exactly 141 odd slots. -/
theorem consecutive_primes_at_436273009 :
    Nat.Prime 436273009 ∧ IsNextPrimeAboveCutoff 436273009 436273291 ∧
      436273291 - 436273009 = 282 := by
  refine ⟨(isPrimeSqrtExec_eq_true_iff_prime 436273009).mp rfl,
    ⟨(isPrimeSqrtExec_eq_true_iff_prime 436273291).mp rfl, by norm_num, ?_⟩, rfl⟩
  intro m hlo hhi hprime
  have hle : 436273010 ≤ m := Nat.succ_le_of_lt hlo
  have hsum := Nat.add_sub_of_le hle
  have hmem : m - 436273010 ∈ List.range 281 := List.mem_range.mpr (by linarith)
  have hfalse := List.all_eq_true.mp gap282_interior_composite _ hmem
  rw [hsum, (isPrimeSqrtExec_eq_true_iff_prime m).mpr hprime] at hfalse
  exact Bool.noConfusion (show false = true from hfalse)

/-- The certified consecutive-prime step lands inside the protected tail for this target. -/
theorem guarded_pair_at_436273320 :
    ResidualMidpoint 218136660 ∧ IsFirstNonDivisorPrime 218136660 11 ∧
      ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair 436273320,
        G.p₁ = 29 ∧ G.p₂ = 436273291 := by
  have hmissing : IsFirstNonDivisorPrime 218136660 11 := by
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    intro ℓ hp hlo hhi
    interval_cases ℓ <;> norm_num at *
  have hnext := consecutive_primes_at_436273009.2.1
  have hMq : natMax 218136660 (2 * 218136660 - 11 ^ 2) < 436273291 := by
    norm_num [natMax]
  have hhi : 436273291 ≤ 2 * 218136660 - 3 := by norm_num
  obtain ⟨G, hG⟩ := goldbachPrimePair_of_prime_in_guardedUpperShield
    hmissing ⟨hMq, hhi⟩ hnext.1
  have hcomp {n : ℕ} (h : isPrimeSqrtExec n = false) : ¬ Nat.Prime n := by
    intro hpr
    have := (isPrimeSqrtExec_eq_true_iff_prime n).mpr hpr
    simp [h] at this
  exact ⟨⟨by norm_num, hcomp rfl, hcomp rfl⟩, hmissing, G, by linarith [G.h_sum], hG⟩

end
end ExactFlickerTheorem.Goldbach.Research.GuardedShield
