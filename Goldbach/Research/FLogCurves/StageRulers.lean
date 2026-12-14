module

public import Goldbach.Research.FLogCurves.RulerCuts
public import LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
open ExactSpecies.RSC_canonicalDefinitions ExactSpecies.PrimeEX.DehydratingPrimeEx
open Topologies.Domains.ExactExponentDomains_PrimeEx
open FlickerWaveform.EuclideanAnchorBridge

/-- The generator starts at the first nonempty prefix. The cut counts primes. -/
theorem generated_mark (n : ℕ) : genPrimorial n = pexp (n+1) := by
  induction n with
  | zero =>
    rw [pexp_step, ← genPrimeAt_eq_nativePrimeAt]
    rfl
  | succ n ih =>
    rw [genPrimorial_succ, ih, pexp_step (n+1), genPrimeAt_eq_nativePrimeAt, mul_comm]

theorem generated_stage_iff (n X : ℕ) :
    plog X = n+1 ↔ genPrimorial n ≤ X ∧ X < genPrimorial (n+1) := by
  rw [generated_mark, generated_mark]
  rcases Nat.eq_zero_or_pos X with h | h
  · subst X
    have hz : plog 0 = 0 := primorialRuler.zero
    have hp : 0 < pexp (n+1) := primorialRuler.pos _
    simp only [hz, Nat.zero_ne_add_one, not_le.mpr hp, false_and]
  · exact cut_unique primorialRuler h

/-- With d = 2,3,4 these are the exact ordinary, dual and triple relay bands. -/
theorem relay_stage_iff {d : ℕ} (hd : 0 < d) (n N : ℕ) :
    plog (2*N/d) = n+1 ↔ d * genPrimorial n ≤ 2*N ∧ 2*N < d * genPrimorial (n+1) := by
  rw [generated_stage_iff, Nat.le_div_iff_mul_le hd, Nat.div_lt_iff_lt_mul hd,
    mul_comm _ d, mul_comm (genPrimorial (n+1)) d]

theorem relay_square_iff {d : ℕ} (hd : 0 < d) (n N : ℕ) :
    plog (2*N/d) = n+1 ↔
    d^2 * genPrimorial n ^ 2 ≤ 4*N^2 ∧
    4*N^2 < d^2 * (genPrimeAt (n+1) * genPrimorial n) ^ 2 := by
  rw [relay_stage_iff hd, genPrimorial_succ, ← mul_pow, ← mul_pow,
    show 4*N^2 = (2*N)^2 by ring]
  simp only [pow_two, Nat.mul_self_le_mul_self_iff, Nat.mul_self_lt_mul_self_iff]

theorem squared_relay_read {d : ℕ} (hd : 0 < d) (n N : ℕ) :
    sqPlog (4*N^2 / d^2) = n+1 ↔
      d * genPrimorial n ≤ 2*N ∧ 2*N < d * genPrimorial (n+1) := by
  have h : Nat.sqrt (4*N^2 / d^2) = 2*N/d := by
    apply eq_of_forall_le_iff
    intro a
    rw [Nat.le_sqrt', Nat.le_div_iff_mul_le (pow_pos hd 2), ← mul_pow,
      show 4*N^2 = (2*N)^2 by ring, Nat.pow_le_pow_iff_left (by norm_num : (2:ℕ) ≠ 0),
      Nat.le_div_iff_mul_le hd]
  rw [sqPlog, h, relay_stage_iff hd]

theorem distinct_source_ceiling {x : ℕ} (hx : 0 < x) : smallOmega x ≤ plog x := by
  apply (plog_galois hx _).mp
  rw [← pexp_mark, ← primorialProdNat_eq_primorialAnchor_prod]
  exact primorialProdNat_le_of_le_smallOmega hx le_rfl

theorem birth_mark (n k : ℕ) :
    pexp (n+1+k) = genPrimorial n * korialPrimeProdNat (n+1) k := by
  induction k with
  | zero => simp [korialPrimeProdNat, generated_mark]
  | succ k ih =>
    rw [← Nat.add_assoc, pexp_step, ih]
    simp only [korialPrimeProdNat, Finset.prod_range_succ, mul_assoc]

/-- Input directly matches JhIndexed.pure_k_birth. Also takes the aggregate
    birth of a disjoint column with its product bound as U. -/
theorem birth_ceiling_iff {U : ℕ} (hu : 0 < U) (n k : ℕ) :
    korialPrimeProdNat (n+1) k ≤ U ↔ k ≤ plog (genPrimorial n * U) - (n+1) := by
  have hw : 0 < genPrimorial n := by rw [generated_mark]; exact primorialRuler.pos _
  have h := plog_galois (Nat.mul_pos hw hu)
  have hl := (h (n+1)).mp (by rw [← generated_mark]; exact Nat.le_mul_of_pos_right _ hu)
  rw [Nat.le_sub_iff_add_le hl, add_comm k, ← h, birth_mark]
  exact ⟨Nat.mul_le_mul_left _, fun hmul => Nat.le_of_mul_le_mul_left hmul hw⟩

/-- Both arms of a twin candidate can use the same U and the same prefix. -/
theorem prefix_source_ceiling {x n U : ℕ} (hx : 0 < x) (hU : x ≤ U)
    (hc : x.Coprime (genPrimorial n)) :
    smallOmega x ≤ plog (genPrimorial n * U) - (n+1) := by
  have hs := genPrimeAt_and_genPrimorial_spec n
  have hbank : ∀ p ∈ primeSupportFinset x, p.Prime ∧ nativePrimeAt (n+1) ≤ p := by
    intro p hp
    obtain ⟨hpr,hdiv⟩ := (LimitsAndBounds.GPFownershipRules.mem_primeSupportFinset_iff hx).mp hp
    have hnd := hpr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hdiv hc)
    have hgt := lt_of_not_ge (fun hle => hnd ((hs.2.2.2.1 p hpr).mpr hle))
    rw [← genPrimeAt_eq_nativePrimeAt]
    exact ⟨hpr,le_of_not_gt (fun hlo => (hs.2.2.2.2.2 p hgt hlo) hpr)⟩
  apply (birth_ceiling_iff (hx.trans_le hU) n _).mp
  exact (korialPrimeProdNat_le_prod_primes _ _ _ hbank rfl).trans
    ((prod_primeSupportFinset_le_self hx).trans hU)

theorem pure_k_ceiling {x n k U : ℕ} (hp : IsPurePk k x)
    (hc : x.Coprime (genPrimorial n)) (hU : x ≤ U) :
    k ≤ plog (genPrimorial n * U) - (n+1) := by
  obtain ⟨hx,hk,hj,he⟩ := hp
  have h := indexedRSC5_omega_and_bigOmega_conservation hx
  have hs := h.2.2.2.2.1
  rw [h.2.2.1,hk,hj,he,Nat.zero_sub,add_zero,add_zero] at hs
  exact hs.trans_le (prefix_source_ceiling hx hU hc)

/-- Adjacent odd arms at distance two share no prime. Their distinct
    contributions therefore spend one common primorial budget. -/
theorem twin_source_ceiling {x n U : ℕ} (hx : 0 < x) (hu : x+2 ≤ U)
    (hl : x.Coprime (genPrimorial n)) (hr : (x+2).Coprime (genPrimorial n)) :
    smallOmega x + smallOmega (x+2) ≤ plog (genPrimorial n * (U^2)) - (n+1) := by
  have h2 : 2 ∣ genPrimorial n := by
    have hs := genPrimeAt_and_genPrimorial_spec n
    exact (hs.2.2.2.1 2 Nat.prime_two).mpr hs.2.1.two_le
  have hc := Nat.Coprime.of_dvd_right h2 hl
  have hy := Nat.add_pos_left hx 2
  have hm := Nat.mul_pos hx hy
  have hb : x * (x+2) ≤ U^2 := by rw [pow_two]; exact Nat.mul_le_mul (by linarith) hu
  refine le_trans ?_ (prefix_source_ceiling hm hb (hl.mul_left hr))
  open LimitsAndBounds.GPFownershipRules in
    have hd : Disjoint (primeSupportFinset x) (primeSupportFinset (x+2)) := by
      apply Finset.disjoint_left.mpr
      intro p ha hb'
      obtain ⟨hp,hpx⟩ := (mem_primeSupportFinset_iff hx).mp ha
      have hpy := ((mem_primeSupportFinset_iff hy).mp hb').2
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpx ((Nat.dvd_add_iff_right hpx).mpr hpy))
    have he : primeSupportFinset (x * (x+2)) =
        primeSupportFinset x ∪ primeSupportFinset (x+2) := by
      ext p
      rw [mem_primeSupportFinset_iff hm, Finset.mem_union, mem_primeSupportFinset_iff hx,
        mem_primeSupportFinset_iff hy, ← and_or_left]
      exact and_congr_right fun hp => hp.dvd_mul
    change _ ≤ (primeSupportFinset (x * (x+2))).card
    rw [he, Finset.card_union_of_disjoint hd]
    exact le_rfl

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves
