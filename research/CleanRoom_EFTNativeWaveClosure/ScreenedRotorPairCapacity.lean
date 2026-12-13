import LowPairUnitCredit
import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
import ExactSpecies.FourRailPrimeSpecies
import Operations.OMC.NativeOmegaV4_OSPBridge
import Goldbach.Research.PairedContinuation.ScreenedRotorFold
import Goldbach.Research.PairedContinuation.FlickerCosetStrideLockTiltedStripAndRoute2CoupledPvenBridge
import Goldbach.Research.PairedContinuation.PvenEqualMassHarmonicPartitionBridge
import Goldbach.Research.PairedContinuation.PrimorialPillarPurePvenConservationBridge
import Goldbach.Research.PairedContinuation.PhaseSixUniversalOmegaIndexAndWallisLiftBridge
import LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactSpecies.NativeOmegaV4_QuarterTurnRotor
open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)
open LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
open LimitsAndBounds.GPFownershipRules (bigOmega_prime_eq_one)
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore (unique_odd_short_cell_quotient)
open Goldbach.Research.PairedContinuation.ScreenedRotorFold
open Goldbach.Research.PairedContinuation.PhaseSixUniversalOmegaIndexAndWallisLiftBridge
open Goldbach.Research.PairedContinuation.TelescopedLegendreShellAndWallisChebyshevBridge
  (distinctPrimeCount primeMultiplicityCount)
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.FlickerCosetStrideLockTiltedStripAndRoute2CoupledPvenBridge
open Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge (shadowMMinus)
open Goldbach.Research.PairedContinuation.PvenEqualMassHarmonicPartitionBridge
open Operations.OMC.NativeOmegaV4_OSPBridge (rough_lower_bound_pow_bigOmega)

/-- Separate the positive prime rotor mark from the triprime mark and
the two real channels before taking a signed physical sum. -/
theorem screened_fifth_rotor_species_projection {K x : ℕ} (hx : 2 ≤ x)
    (rough : ∀ p : ℕ, p.Prime → p ∣ x → K < p) (hwall : x < (K + 1) ^ 5) :
    (omegaQuarterTurnRotor (bigOmega5UP x)).im =
      (if x.Prime then 1 else 0) - (if bigOmega5UP x = 3 then 1 else 0) ∧
    (omegaQuarterTurnRotor (bigOmega5UP x)).re =
      (if bigOmega5UP x = 4 then 1 else 0) - (if bigOmega5UP x = 2 then 1 else 0) := by
  have hd : bigOmega5UP x < 5 := by
    by_contra! hh
    exact hwall.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos K) hh).trans
      (rough_lower_bound_pow_bigOmega (by linarith : 1 ≤ x) rough))
  have hp : 0 < bigOmega5UP x := by
    change 0 < Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega x
    rw [phaseSix_bigOmega_eq_primeMultiplicityCount (by linarith : 1 ≤ x), primeMultiplicityCount]
    by_contra! hnil
    have hlist : x.primeFactorsList = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hnil)
    rcases (Nat.primeFactorsList_eq_nil x).mp hlist with h | h <;> linarith
  have hflag := prime_iff_rotor_below_fifth_power hx rough hwall
  generalize hk : bigOmega5UP x = k at hd hp hflag ⊢
  have htable := omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 k
  interval_cases k
  · have hrot := htable.2.2.1 (by norm_num : (1 : ℕ) % 4 = 1)
    rw [hrot] at hflag ⊢
    have hprime : x.Prime := hflag.mpr rfl
    simp [hprime]
  · have hrot := htable.2.2.2.1 (by norm_num : (2 : ℕ) % 4 = 2)
    rw [hrot] at hflag ⊢
    have hn : ¬ x.Prime := fun h => by have := hflag.mp h; norm_num at this
    simp [hn]
  · have hrot := htable.2.2.2.2.1 (by norm_num : (3 : ℕ) % 4 = 3)
    rw [hrot] at hflag ⊢
    have hn : ¬ x.Prime := fun h => by have := hflag.mp h; norm_num at this
    simp [hn]
  · have hrot := htable.2.1 (by norm_num : (4 : ℕ) % 4 = 0)
    rw [hrot] at hflag ⊢
    have hn : ¬ x.Prime := fun h => by have := hflag.mp h; norm_num at this
    simp [hn]

/-- The product of the first two eligible native primes is enough to
certify the squarefree cofactor, with its two distinct labels excluded. -/
theorem squarefree_cofactor_below_two_korial_prime {j v : ℕ} (hv : 2 ≤ v)
    (hsq : Squarefree v)
    (hrough : ∀ p ∈ primeSupportFinset v, nativePrimeAt j ≤ p)
    (hwall : v < korialPrimeProdNat j 2) : v.Prime := by
  have hv1 : 1 ≤ v := by linarith
  have hc := korial_rough_smallOmega_le (k := 1) hv1 hrough hwall
  rw [phaseSix_smallOmega_eq_distinctPrimeCount hv1, distinctPrimeCount] at hc
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hcpos : 0 < v.primeFactors.card := by
    by_contra! he
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero he), Finset.prod_empty] at hprod
    linarith
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (le_antisymm hc hcpos)
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
  rw [hp, Finset.prod_singleton] at hprod
  exact hprod ▸ hprime

/-- Once the high pair's squarefree cofactor has the prime mark, the
three distinct labels are all proper and supply exactly two repeats. -/
theorem screened_high_pair_full_repeat_credit {N Y x p q v : ℕ}
    (hx : N ^ 2 < x) (hY : Y ≤ N)
    (hp : p.Prime) (hq : q.Prime) (hv : v.Prime)
    (hpq : p < q) (hqY : q ≤ Y) (hvY : Y < v) (hvN : v ≤ N)
    (hprod : x = p * q * v) :
    bigOmega5UP x = 3 ∧ (omegaQuarterTurnRotor (bigOmega5UP x)).im = -1 ∧
      actualProperSources x = {p, q, v} ∧ shadowMMinus x x - 1 = 2 := by
  have hx1 : 1 ≤ x := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hx)
  have hpN := (hpq.le.trans hqY).trans hY
  have hqN := hqY.trans hY
  have hlt : N * N < x := by simpa only [pow_two] using hx
  have hdep : bigOmega5UP x = 3 := by
    rw [hprod, bigOmega5UP_mul (Nat.mul_pos hp.pos hq.pos) hv.pos,
      bigOmega5UP_mul hp.pos hq.pos]
    change Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega p +
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega q +
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega v = 3
    rw [bigOmega_prime_eq_one hp, bigOmega_prime_eq_one hq, bigOmega_prime_eq_one hv]
  have hrot : (omegaQuarterTurnRotor (bigOmega5UP x)).im = -1 := by
    rw [hdep, (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 3).2.2.2.2.1 rfl]
  have hset : actualProperSources x = {p, q, v} := by
    ext s
    simp only [mem_actualProperSources_iff hx1, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, _, hd⟩
      rw [hprod] at hd
      rcases hs.dvd_mul.mp hd with hpq' | hv'
      · rcases hs.dvd_mul.mp hpq' with hp' | hq'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hp).mp hp')
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hs hq).mp hq'))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hs hv).mp hv'))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hp, (Nat.mul_le_mul hpN hpN).trans hlt.le, ⟨q * v, by rw [hprod]; ring⟩⟩
      · exact ⟨hq, (Nat.mul_le_mul hqN hqN).trans hlt.le, ⟨p * v, by rw [hprod]; ring⟩⟩
      · exact ⟨hv, (Nat.mul_le_mul hvN hvN).trans hlt.le, ⟨p * q, by rw [hprod]; ring⟩⟩
  refine ⟨hdep, hrot, hset, ?_⟩
  rw [← wave_geode_rank_eq_native_shadow hx1, hset]
  have hqv := hqY.trans_lt hvY
  simp [hpq.ne, (hpq.trans hqv).ne, hqv.ne]

/-- The exact upper and lower product gates certify the high pair's
cofactor and its full repeat credit on the same screened address. -/
theorem korial_selected_pair_double_credit {j N Y x U p q v : ℕ}
    (hx : N ^ 2 < x) (hupper : x ≤ U) (hprod : x = p * q * v)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqY : q ≤ Y) (hYN : Y ≤ N)
    (hcap : korialPrimeProdNat j 2 ≤ N)
    (hleft : Y * (p * q) < x) (hright : U < (p * q) * korialPrimeProdNat j 2)
    (hsq : Squarefree v) (hrough : ∀ r ∈ primeSupportFinset v, nativePrimeAt j ≤ r) :
    v.Prime ∧ (omegaQuarterTurnRotor (bigOmega5UP x)).im = -1 ∧ shadowMMinus x x - 1 = 2 := by
  have hvY : Y < v := by
    by_contra! hle
    rw [hprod, mul_comm Y (p * q)] at hleft
    exact hleft.not_ge (Nat.mul_le_mul_left (p * q) hle)
  have hvwall : v < korialPrimeProdNat j 2 := by
    by_contra! hge
    have hb := Nat.mul_le_mul_left (p * q) hge
    rw [← hprod] at hb
    exact hright.not_ge (hb.trans hupper)
  have hvprime := squarefree_cofactor_below_two_korial_prime
    (hq.two_le.trans (hqY.trans hvY.le)) hsq hrough hvwall
  have hcredit := screened_high_pair_full_repeat_credit hx hYN hp hq hvprime hpq hqY hvY
    (hvwall.le.trans hcap) hprod
  exact ⟨hvprime, hcredit.2.1, hcredit.2.2.2⟩

/-- A triprime in the late phase-six branch has one repeat. Its two
proper sources are exactly the factors of the bounded cofactor. -/
theorem phase_six_late_pair_credit {N p q v : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hv : v.Prime) (hpq : p ≠ q)
    (hvN : N < v) (haN : p * q ≤ N) (hx : N * N < (p * q) * v) :
    shadowMMinus ((p * q) * v) ((p * q) * v) - 1 = 1 := by
  have hprod : 2 ≤ p * q := (Nat.le_mul_of_pos_right p hq.pos).trans' hp.two_le
  have hh := phaseSix_proper_sources_rank_transfer hprod haN hv hvN hx
  rw [← wave_geode_rank_eq_native_shadow (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hx)), hh,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  simp [hpq]

/-- Complementary pair products in a square shell occupy opposite sides
of the integer square frontier. -/
theorem shell_complement_pair_products {N a b : ℕ}
    (hl : N * N < a * b) (hu : a * b ≤ phaseSixShellUpper N) :
    (a ≤ N ∧ N < b) ∨ (N < a ∧ b ≤ N) := by
  by_cases ha : a ≤ N
  · exact Or.inl ⟨ha, lt_of_not_ge fun hb => hl.not_ge (Nat.mul_le_mul ha hb)⟩
  · have han := Nat.lt_of_not_ge ha
    refine Or.inr ⟨han, le_of_not_gt fun hb => ?_⟩
    exact (phaseSix_shell_below_next_square hu).not_ge
      (Nat.mul_le_mul (Nat.succ_le_of_lt han) (Nat.succ_le_of_lt hb))

/-- Screened phase fibres count only exact tilted-lobe cells and have the
native stride capacity on the same quotient clip. -/
theorem rotor_pair_lobe_phase_capacity {W a L U r : ℕ}
    (hW : 0 < W) (hcop : Nat.Coprime W a) (ha : 0 < a)
    (b e : ℤ) (hb : 0 < b) (he : 0 < e) (S : Finset ℕ)
    (hclip : ∀ v ∈ S, L < a * v ∧ a * v ≤ U)
    (hphase : ∀ v ∈ S, (a * v) % W = r) :
    S.card ≤ (U / a - (L / a + 1)) / W + 1 ∧
    ∀ v ∈ S,
      (b * a + e * v) ^ 2 - 4 * b * e * U ≤ (b * a - e * v) ^ 2 ∧
      (b * a - e * v) ^ 2 ≤ (b * a + e * v) ^ 2 - 4 * b * e * (L + 1) := by
  refine ⟨cofactor_stride_phase_capacity hW hcop S ?_ hphase, ?_⟩
  · intro v hv
    obtain ⟨hl, hu⟩ := hclip v hv
    exact Finset.mem_Icc.mpr
      ⟨Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul ha).mpr (by simpa only [mul_comm] using hl)),
        (Nat.le_div_iff_mul_le ha).mpr (by simpa only [mul_comm] using hu)⟩
  · intro v hv
    obtain ⟨hl, hu⟩ := hclip v hv
    exact (tilted_lobe_q_interval_cover hb he
      (L := (L : ℤ) + 1) (U := (U : ℤ)) (q := (a : ℤ)) (u := (v : ℤ))
      ⟨by exact_mod_cast Nat.succ_le_of_lt hl, by exact_mod_cast hu⟩).2.1

/-- Above the integer midpoint-product threshold, the odd screened
cofactor is unique across the whole square shell. -/
theorem rotor_wide_pair_odd_cofactor_unique {N a u v : ℕ} (ha : N < a)
    (hodd_u : u % 2 = 1) (hodd_v : v % 2 = 1)
    (hu : N * N < a * u ∧ a * u ≤ phaseSixShellUpper N)
    (hv : N * N < a * v ∧ a * v ≤ phaseSixShellUpper N) : u = v := by
  have hl : N * N + 1 ≤ phaseSixShellUpper N := (Nat.succ_le_of_lt hu.1).trans hu.2
  have hwidth : phaseSixShellUpper N - (N * N + 1) < 2 * a := by
    have he := Nat.sub_add_cancel hl
    unfold phaseSixShellUpper at he ⊢
    linarith
  exact unique_odd_short_cell_quotient (Nat.zero_lt_of_lt ha) hl hwidth hodd_u hodd_v
    ⟨Nat.succ_le_of_lt hu.1, hu.2⟩ ⟨Nat.succ_le_of_lt hv.1, hv.2⟩

/-- The signed imaginary charge is conserved by the five Pven groups on
the same screened positions. -/
theorem screened_rotor_pven_charge {K : ℕ} (R : Finset ℕ) (w : ℕ → ℚ)
    (hR : ∀ x ∈ R, 2 ≤ x ∧ (∀ p : ℕ, p.Prime → p ∣ x → K < p) ∧ x < (K + 1) ^ 5) :
    (∑ s ∈ five, ∑ x ∈ R,
      portion classify s (fun x => w x * (omegaQuarterTurnRotor (bigOmega5UP x)).im) x) =
      ∑ x ∈ R, w x * ((if x.Prime then 1 else 0) - (if bigOmega5UP x = 3 then 1 else 0)) := by
  rw [five_charges]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨h2, hr, hu⟩ := hR x hx
  have h := (screened_fifth_rotor_species_projection h2 hr hu).1
  rw [h]
  split <;> split <;> norm_num

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
