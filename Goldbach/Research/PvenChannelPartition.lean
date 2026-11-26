module

public import Goldbach.Research.PvenFlickerFTDMBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PvenChannelPartition

@[expose] public section

open PvenFlickerFTDMBridge OffsetTimingReciprocalWave
open Topologies.Domains.PvenDomains Topologies.Domains.ExactExponentDomains_PrimeEx
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open ExactSpecies.PvenDefinitions ExactSpecies.RSC_canonicalDefinitions
open ExactSpecies.ExactSpecies_canonicalDefinitions
open FlickerWaveform.Evolution.PseudoFibonacciGearTransitions
open FTDM_Orthogonal_WaveModulator
open ExactRSCBridge BurauGapRepresentation TimeDivisionGapMultiplexor FTDMPulseLocalSet

/-! Finite Pven rays, their earliest owners, and the FTDM channels on a clipped MUR window. -/

/-- Finite raw P-ven multiple stream `{q * k ≤ N : 1 ≤ k}` (un-gated periodic pulse train). -/
def rawPvenFinset (N q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => q ∣ m)

/-- Finite prior-primorial coset multiplier set `{1 ≤ k ≤ N / q : Coprime k (primorialUpTo (q - 1))}`. -/
def ownedPvenMultipliers (N q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N / q)).filter (fun k => Nat.Coprime k (primorialUpTo (q - 1)))

/-- Finite harmonic-overlap slice of raw P-ven ray `q`: multiples `q * k ≤ N` captured by an earlier LPF owner `< q`. -/
def pvenHarmonicOverlapFinset (N q : ℕ) : Finset ℕ :=
  (rawPvenFinset N q).filter (fun m => unitYV4 m < q)

/-- Gated FTDM P-ven channel indicator over `ℤ`:
    `1` iff `m` is on raw P-ven ray `q` AND `chiLPF m q = 1` (zero crosstalk across distinct primes). -/
def ftdmGatedPvenIndicator (m q : ℕ) : ℤ :=
  chiLPF m q * depthPulse q 1 (m : ℤ)

/-- FTDM-decoded species progression step along P-ven channel `q` at multiplier `k`:
    computes the exact `IndexedRSC5Tuple` of `q * k` directly from `k`'s FTDM band-decoded state. -/
def pvenChannelProgressRSC5 (q k : ℕ) : IndexedRSC5Tuple :=
  promoteExponent5Tuple (bandDecodedDepth q k k) (bandDecodedIndexedRSC5 k)

/-- FTDM-decoded `ExactSpecies14` of `q * k` along P-ven channel `q`. -/
def pvenChannelProgressSpecies14 (q k : ℕ) : ExactSpecies14 :=
  classify5Tuple (pvenChannelProgressRSC5 q k)

/-- Multiplication step on the raw ray. An owned step additionally requires the LPF gate.
    - `PrimeBirth`: `k = 1` (`m = q`, `.P_A`),
    - `NewPrimeHydration`: `k ≠ 1` and `¬ q ∣ k` (`eDepth = 1`, adds `+1` to linear register `k`),
    - `SelfPowerEscalation prevDepth`: `q ∣ k` with `prevDepth = eDepthExec k q ≥ 1` (`eDepth(m, q) = prevDepth + 1`). -/
inductive PvenChannelStepKind where
  | PrimeBirth
  | NewPrimeHydration
  | SelfPowerEscalation (prevDepth : ℕ)
  deriving DecidableEq, Repr

def classifyPvenChannelStep (q k : ℕ) : PvenChannelStepKind :=
  if k == 1 then .PrimeBirth
  else
    let e := eDepthExec k q
    if e == 0 then .NewPrimeHydration
    else .SelfPowerEscalation e

theorem ftdmGatedPvenIndicator_eq_chiLPF (m q : ℕ) :
    ftdmGatedPvenIndicator m q = chiLPF m q := by
  unfold ftdmGatedPvenIndicator chiLPF depthPulse
  by_cases h : 2 ≤ m ∧ m.minFac = q
  · rw [ite_eq_left h]
    have hdvd : (q : ℤ) ^ 1 ∣ (m : ℤ) := by
      rw [pow_one, Int.ofNat_dvd, ← h.2]
      exact Nat.minFac_dvd m
    rw [ite_eq_left hdvd, mul_one]
  · rw [ite_eq_right h, zero_mul]

/-- Exactly one prime channel fires on a coordinate in the window. -/
theorem gated_channel_sum {m N : ℕ} (hm : 2 ≤ m) (hN : m ≤ N) :
    ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime, ftdmGatedPvenIndicator m q = 1 := by
  simp_rw [ftdmGatedPvenIndicator_eq_chiLPF]
  rw [Finset.sum_eq_single m.minFac]
  · simp [chiLPF, hm]
  · intro r _ hr
    simp [chiLPF, hr.symm]
  · intro h
    exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Nat.minFac_prime (by linarith : m ≠ 1)).two_le, (Nat.minFac_le (by linarith)).trans hN⟩,
      Nat.minFac_prime (by linarith)⟩))

theorem gated_channels_disjoint (m : ℕ) {p q : ℕ} (hne : p ≠ q) :
    ftdmGatedPvenIndicator m p * ftdmGatedPvenIndicator m q = 0 := by
  simpa only [ftdmGatedPvenIndicator_eq_chiLPF] using tdm_lpf_zero_crosstalk m p q hne

/-- The raw q-ray partitions into its first-owned coordinates and its earlier-owner overlaps. -/
theorem rawPven_partition {N q : ℕ} (hq : Nat.Prime q) (hqN : q ≤ N) :
    Disjoint (firstOwnerLayerFinset N q) (pvenHarmonicOverlapFinset N q) ∧
      firstOwnerLayerFinset N q ∪ pvenHarmonicOverlapFinset N q = rawPvenFinset N q := by
  constructor
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx2 : 2 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx₁).1).1
    have hy_eq : unitYV4 x = q := ((c08_c10_ownerLayer_laws (j := q) hq.two_le hqN hx2).1.mp hx₁).2
    have hy_lt : unitYV4 x < q := (Finset.mem_filter.mp hx₂).2
    linarith
  · ext x
    rw [Finset.mem_union]
    constructor
    · rintro (hx₁ | hx₂)
      · obtain ⟨hxIcc, hfo⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨hx2, hxN⟩ := Finset.mem_Icc.mp hxIcc
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, hxN⟩, hfo.2.1⟩
      · exact (Finset.mem_filter.mp hx₂).1
    · intro hx_raw
      obtain ⟨hxIcc, hqx⟩ := Finset.mem_filter.mp hx_raw
      obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hxIcc
      have hqx_le : q ≤ x := Nat.le_of_dvd hx1 hqx
      have hx2 : 2 ≤ x := hq.two_le.trans hqx_le
      have hy_le : unitYV4 x ≤ q := by
        rw [(c03_unitYV4_eq_minFac_and_unitZV4_eq_div hx2).1]
        exact Nat.minFac_le_of_dvd hq.two_le hqx
      rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt
      · exact Or.inl ((c08_c10_ownerLayer_laws (j := q) hq.two_le hqN hx2).1.mpr ⟨hxN, hy_eq⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx_raw, hy_lt⟩)
/-- Physical positions of the channel are q times the prior-primorial unit multipliers. -/
theorem firstOwner_eq_image {N q : ℕ} (hq : Nat.Prime q) (hqN : q ≤ N) :
    firstOwnerLayerFinset N q = (ownedPvenMultipliers N q).image (fun k => q * k) := by
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    obtain ⟨hxIcc, hfo⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx2, hxN⟩ := Finset.mem_Icc.mp hxIcc
    have hqx : q ∣ x := hfo.2.1
    have hy_eq : unitYV4 x = q := ((c08_c10_ownerLayer_laws (j := q) hq.two_le hqN hx2).1.mp hx).2
    let k := x / q
    have hmul : q * k = x := Nat.mul_div_cancel' hqx
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by linarith
      rw [hk0, mul_zero] at hmul
      linarith
    have hkN : k ≤ N / q := Nat.div_le_div_right hxN
    have hchi : chiLPF (q * k) q = 1 := by
      unfold chiLPF
      rw [hmul, ← (c03_unitYV4_eq_minFac_and_unitZV4_eq_div hx2).1, hy_eq, ite_eq_left ⟨hx2, rfl⟩]
    have hcop := (chiLPF_pven_iff_prior_primorial_coset hq hk1).mp hchi
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkN⟩, hcop⟩, hmul⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hkIcc, hcop⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hkIcc
    have hqk2 : 2 ≤ q * k := by nlinarith [hq.two_le, hk1]
    have hqkN : q * k ≤ N := (Nat.mul_le_mul_left q hkN).trans (Nat.mul_div_le N q)
    have hchi : chiLPF (q * k) q = 1 :=
      (chiLPF_pven_iff_prior_primorial_coset hq hk1).mpr hcop
    have hmf : (q * k).minFac = q := by
      unfold chiLPF at hchi
      by_contra hne
      have hnot : ¬ (2 ≤ q * k ∧ (q * k).minFac = q) := fun h => hne h.2
      rw [ite_eq_right hnot] at hchi
      norm_num at hchi
    have hy_eq : unitYV4 (q * k) = q := by
      rw [(c03_unitYV4_eq_minFac_and_unitZV4_eq_div hqk2).1]
      exact hmf
    exact (c08_c10_ownerLayer_laws (j := q) hq.two_le hqN hqk2).1.mpr ⟨hqkN, hy_eq⟩

/-- A prime seed plus the owned composites gives the entire first-owner layer. -/
theorem firstOwner_eq_seed_insert_composites {N q : ℕ} (hq : Nat.Prime q) (hqN : q ≤ N) :
    firstOwnerLayerFinset N q = insert q (disjointOwnedCompositePven N q) := by
  ext x
  rw [Finset.mem_insert]
  constructor
  · intro hx
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hx
    obtain ⟨h₂, _⟩ := Finset.mem_Icc.mp hi
    obtain ⟨_, hy⟩ := (c08_c10_ownerLayer_laws (j := q) hq.two_le hqN h₂).1.mp hx
    rcases (Nat.le_of_dvd (by linarith : 0 < x) hf.2.1).eq_or_lt with he | hlt
    · exact Or.inl he.symm
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi, hlt, hy⟩)
  · rintro (he | hc)
    · subst x
      exact (c08_c10_ownerLayer_laws (j := q) hq.two_le hqN hq.two_le).1.mpr
        ⟨hqN, (c03_unitYV4_eq_minFac_and_unitZV4_eq_div hq.two_le).1.trans hq.minFac_eq⟩
    · obtain ⟨hi, _, hy⟩ := Finset.mem_filter.mp hc
      obtain ⟨h₂, hN⟩ := Finset.mem_Icc.mp hi
      exact (c08_c10_ownerLayer_laws (j := q) hq.two_le hqN h₂).1.mpr ⟨hN, hy⟩

/-- The multiplier is the seed or has no prime factor smaller than the owner. -/
theorem gated_multiplier_iff {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) :
    chiLPF (q*k) q = 1 ↔ k = 1 ∨ q ≤ k.minFac := by
  rw [chiLPF_pven_iff_prior_primorial_coset hq hk]
  rcases hk.eq_or_lt with h | hk₂
  · subst k
    simp
  · have hpred := Nat.sub_add_cancel hq.pos
    have hnext : IsNextPrimeAboveCutoff (q-1) q :=
      ⟨hq, Nat.sub_lt hq.pos Nat.one_pos, fun _ h₁ h₂ => by linarith⟩
    rw [← PrimorialContinuation.rough_iff_primorial_coprime hnext hk₂]
    simp [hk₂.ne']

/-- Between the seed and its square, each raw multiple belongs to an earlier channel. -/
theorem early_multiple_owned_earlier {q k : ℕ} (hq : Nat.Prime q) (hk : 2 ≤ k) (hlt : k < q) :
    chiLPF (q*k) q = 0 ∧ unitYV4 (q*k) < q := by
  have hm : 2 ≤ q*k := (show 2 ≤ q from hq.two_le).trans
    (by simpa using Nat.mul_le_mul_left q (show 1 ≤ k by linarith))
  have he := (Nat.minFac_le_of_dvd hk (dvd_mul_left k q)).trans_lt hlt
  simp [chiLPF, he.ne, (c03_unitYV4_eq_minFac_and_unitZV4_eq_div hm).1, he]

/-- A full period in positive multiplier coordinates has exactly phi(W) owned slots. -/
theorem count_owned_period {q a : ℕ} (hq : Nat.Prime q) (ha : 1 ≤ a) :
    let W := primorialUpTo (q-1)
    ((Finset.Ico a (a+W)).filter (fun k => chiLPF (q*k) q = 1)).card = W.totient := by
  dsimp only
  rw [← Nat.filter_coprime_Ico_eq_totient _ a]
  congr 1
  apply Finset.filter_congr
  intro k hk
  exact (chiLPF_pven_iff_prior_primorial_coset hq (ha.trans (Finset.mem_Ico.mp hk).1)).trans
    Nat.coprime_comm

/-- The product tuple and species computed from the cofactor match their canonical values. -/
theorem pven_progression_exact {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) :
    pvenChannelProgressRSC5 q k = indexedRSC5Of (q*k) ∧
    pvenChannelProgressSpecies14 q k = exactSpeciesOf (q*k) := by
  obtain ⟨hr, hs⟩ := decoded_pven_progression hq hk
  exact ⟨hr.trans (ftdm_band_decoded_rsc_eq_canonical (Nat.mul_pos hq.pos hk)).1, hs⟩

private theorem depth_zero_iff {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) :
    eDepthExec k q = 0 ↔ ¬ q ∣ k := by
  obtain ⟨hd, hn⟩ := eDepthExec_spec hk hq.two_le
  constructor
  · intro he
    simpa only [he, zero_add, pow_one] using hn
  · intro h
    by_contra he
    exact h ((dvd_pow_self q he).trans hd)

/-- The step classifier reports the cofactor's previous q-depth when q already occurs. -/
theorem classifyPvenChannelStep_spec {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) :
    classifyPvenChannelStep q k =
      if k = 1 then .PrimeBirth else if q ∣ k then .SelfPowerEscalation (eDepthExec k q)
      else .NewPrimeHydration := by
  by_cases h : q ∣ k <;> simp [classifyPvenChannelStep, depth_zero_iff hq hk, h]

/-- A new prime increases the number of singleton contributors and preserves the other registers. -/
theorem new_prime_progression {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) (hnew : ¬ q ∣ k) :
    let I := indexedRSC5Of k
    let J := pvenChannelProgressRSC5 q k
    J.k = I.k + 1 ∧ J.j = I.j ∧ J.ell = I.ell ∧ J.s = I.s ∧ J.B = I.B := by
  dsimp only
  rw [(pven_progression_exact hq hk).1, Nat.mul_comm q k,
    ← promoteExponent5Tuple_matches_indexedRSC5Of hk hq, (depth_zero_iff hq hk).mpr hnew]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Multiplying a different prime yields the distinct-prime semiprime species. -/
theorem distinct_prime_step {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r) (hqr : q ≠ r) :
    pvenChannelProgressSpecies14 q r = .P_B ∧ IsPurePk 2 (q*r) := by
  have h₂ : 2 ≤ q*r := by nlinarith [hq.two_le, hr.two_le]
  have hpure := (LimitsAndBounds.GPFownershipRules.isPurePk_two_iff h₂).mpr (by
    rcases lt_or_gt_of_ne hqr with h | h
    · exact ⟨q,r,hq,hr,h,rfl⟩
    · exact ⟨r,q,hr,hq,h,Nat.mul_comm q r⟩)
  rw [(pven_progression_exact hq hr.pos).2]
  exact ⟨by simp [exactSpeciesOf, classify5Tuple, hpure.2.1, hpure.2.2.1, hpure.2.2.2], hpure⟩

/-- Prime birth and the next two self-power steps classified by the full decoded tuple. -/
theorem prime_power_steps {q : ℕ} (hq : Nat.Prime q) :
    pvenChannelProgressSpecies14 q 1 = .P_A ∧
    pvenChannelProgressSpecies14 q q = .SQ_A ∧
    pvenChannelProgressSpecies14 q (q^2) = .C_A := by
  rw [(pven_progression_exact hq le_rfl).2, (pven_progression_exact hq hq.pos).2,
    (pven_progression_exact hq (pow_pos hq.pos 2)).2, Nat.mul_one]
  refine ⟨(FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hq.two_le).mpr hq, ?_, ?_⟩
  · rw [← sq]
    unfold exactSpeciesOf classify5Tuple indexedRSC5Of
    rw [LimitsAndBounds.PseudoGPFownershipRules.primeSupport_pow_prime hq (by norm_num : 1 ≤ 2)]
    simp only [Finset.sum_singleton, LimitsAndBounds.PseudoGPFownershipRules.eDepthExec_pow_prime hq hq]
    rfl
  · rw [← pow_succ']
    unfold exactSpeciesOf classify5Tuple indexedRSC5Of
    rw [LimitsAndBounds.PseudoGPFownershipRules.primeSupport_pow_prime hq (by norm_num : 1 ≤ 3)]
    simp only [Finset.sum_singleton, LimitsAndBounds.PseudoGPFownershipRules.eDepthExec_pow_prime hq hq]
    rfl

/-- Any scoped carrier can supply the composite FTDM channel, including a carrier
obtained by restricting the original window multiple times. -/
theorem scoped_timed_fiber {A E z q : ℕ} (S : ScopedFTDMCarrier A) (hq : Nat.Prime q)
    (hcube : E < (z+1)^3) (hS : ∀ u ∈ S.carrier, u ≤ E ∧ z < u.minFac) :
    offsetTimedFiber S.carrier q = S.lpfFiber q := by
  rw [S.h_lpf, S.h_comp]
  ext u
  by_cases hu : u ∈ S.carrier
  · have h₂ := S.h_pos u hu
    obtain ⟨hE, hz⟩ := hS u hu
    simp only [offsetTimedFiber, Finset.mem_filter, hu, true_and, Bool.not_eq_true',
      beq_eq_false_iff_ne, ← Finset.nonempty_iff_ne_empty,
      c01_detectionZeroSupport_nonempty_iff_composite h₂, (c03_unitYV4_eq_minFac_and_unitZV4_eq_div h₂).1]
    constructor
    · rintro ⟨hd, hs⟩
      obtain ⟨hc, he⟩ := unique_offsetTimed_owner_of_subcubic h₂ hz hE hcube hq hd hs
      exact ⟨hc, he.symm⟩
    · rintro ⟨hc, rfl⟩
      exact ⟨Nat.minFac_dvd _, Nat.minFac_sq_le_self (by linarith) hc⟩
  · simp [offsetTimedFiber, hu]

/-- Excluding the seed is sufficient to identify rejected strikes with earlier-owner overlaps. -/
theorem eliminated_eq_overlaps {E z q : ℕ} (U : Finset ℕ) (hq : Nat.Prime q)
    (hcube : E < (z+1)^3) (hU : ∀ u ∈ U, 2 ≤ u ∧ u ≤ E ∧ z < u.minFac) (hseed : q ∉ U) :
    eliminatedGpfFiber U q = pvenHarmonicOverlapFinset E q ∩ U := by
  ext u
  by_cases hu : u ∈ U
  · obtain ⟨h₂, hE, hz⟩ := hU u hu
    have hne : u ≠ q := fun he => hseed (he ▸ hu)
    rw [mem_eliminatedGpfFiber_iff hu h₂ hE hz hcube hq]
    simp [hne, hu, pvenHarmonicOverlapFinset, rawPvenFinset, hE,
      show 1 ≤ u by linarith, (c03_unitYV4_eq_minFac_and_unitZV4_eq_div h₂).1]
  · simp [eliminatedGpfFiber, hu]

theorem eliminated_eq_overlaps_on_upper_half {E z q : ℕ} (U : Finset ℕ)
    (hq : q ∈ hardMiddlePrimes E z) (hcube : E < (z+1)^3)
    (hU : ∀ u ∈ U, 2 ≤ u ∧ u ≤ E ∧ z < u.minFac) (hhi : ∀ u ∈ U, E/2 < u) :
    eliminatedGpfFiber U q = pvenHarmonicOverlapFinset E q ∩ U := by
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hq
  have hsq := Nat.le_sqrt.mp (Finset.mem_Icc.mp hi).2
  have hhalf : q ≤ E/2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr
    ((Nat.mul_le_mul_left q hp.two_le).trans hsq)
  exact eliminated_eq_overlaps U hp hcube hU (fun h => (hhi q h).not_ge hhalf)

/-- At targets at least six, the upper half may include the midpoint.
For q = 2 the size hypothesis places the seed strictly below the midpoint. -/
theorem eliminated_eq_overlaps_including_midpoint {E z q : ℕ} (U : Finset ℕ) (h₆ : 6 ≤ E)
    (hq : q ∈ hardMiddlePrimes E z) (hcube : E < (z+1)^3)
    (hU : ∀ u ∈ U, 2 ≤ u ∧ u ≤ E ∧ z < u.minFac) (hhi : ∀ u ∈ U, E/2 ≤ u) :
    eliminatedGpfFiber U q = pvenHarmonicOverlapFinset E q ∩ U := by
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hq
  have hsq := Nat.le_sqrt.mp (Finset.mem_Icc.mp hi).2
  have hlt : q+1 ≤ E/2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
    rcases hp.two_le.eq_or_lt with h | h
    · simpa [← h] using h₆
    · nlinarith [Nat.mul_le_mul_left q (show 3 ≤ q from h)]
  exact eliminated_eq_overlaps U hp hcube hU (fun h => (Nat.not_succ_le_self q) (hlt.trans (hhi q h)))

/-- Credits for a finite set of lower composite owners subtract exactly once
from the candidate upper-cofactor count for a fixed upper owner d. -/
theorem candidateCofactors_owner_credits (E L B d : ℕ) (T : ℕ → Prop) [DecidablePred T]
    (Q : Finset ℕ) :
    (candidateCofactors E L B d (fun p => T p ∧ ∀ q ∈ Q, p ∉ disjointOwnedCompositePven E q)).card +
      ∑ q ∈ Q, ((candidateCofactors E L B d T).filter
        (fun k => E-d*k ∈ disjointOwnedCompositePven E q)).card =
      (candidateCofactors E L B d T).card := by
  let C := candidateCofactors E L B d T
  let F := fun q => C.filter (fun k => E-d*k ∈ disjointOwnedCompositePven E q)
  have hd : (Q : Set ℕ).PairwiseDisjoint F := by
    intro q _ r _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk hr
    have hqown := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2.2
    have hrown := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).2.2
    exact hne (hqown.symm.trans hrown)
  have hsub : Q.biUnion F ⊆ C := by
    intro k hk
    obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_filter.mp h).1
  have heq : candidateCofactors E L B d (fun p => T p ∧ ∀ q ∈ Q, p ∉ disjointOwnedCompositePven E q) =
      C \ Q.biUnion F := by
    ext k
    simp only [candidateCofactors, C, F, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨hi, hp, hB, ht, hall⟩
      exact ⟨⟨hi, hp, hB, ht⟩, fun ⟨q, hq, _, hown⟩ => hall q hq hown⟩
    · rintro ⟨h, hnone⟩
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun q hq hown => hnone ⟨q, hq, h, hown⟩⟩
  rw [heq]
  change (C \ Q.biUnion F).card + ∑ q ∈ Q, (F q).card = C.card
  rw [← Finset.card_biUnion hd, Finset.card_sdiff_add_card_eq_card hsub]

/-- Removing any of the composite owner layers preserves every prime lower source. -/
theorem prime_outside_composite_owners {p : ℕ} (hp : Nat.Prime p) (E q : ℕ) :
    p ∉ disjointOwnedCompositePven E q := by
  intro h
  obtain ⟨_, hlt, he⟩ := Finset.mem_filter.mp h
  rw [(c03_unitYV4_eq_minFac_and_unitZV4_eq_div hp.two_le).1, hp.minFac_eq] at he
  exact (ne_of_lt hlt) he.symm

/-- A fixed-target lower bound credits excluded composite lower sources before
subtracting the old cofactor cap. Distinct owners never receive the same credit. -/
theorem primeMirrorCount_ge_owner_credit_floor {E z L B : ℕ} (P : Finset ℕ)
    (T : ℕ → Prop) [DecidablePred T] (Q : Finset ℕ) (hBE : B ≤ E) (hcube : E < (z+1)^3)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ L ≤ p ∧ p ≤ B ∧ T p ∧ 2 ≤ E-p ∧ z < (E-p).minFac) :
    P.card + (∑ d ∈ hardMiddlePrimes E z, ∑ q ∈ Q, ((candidateCofactors E L B d T).filter
      (fun k => E-d*k ∈ disjointOwnedCompositePven E q)).card)
      - (∑ d ∈ hardMiddlePrimes E z, (candidateCofactors E L B d T).card) ≤
      (P.filter (fun p => Nat.Prime (E-p))).card := by
  let screened := fun p => T p ∧ ∀ q ∈ Q, p ∉ disjointOwnedCompositePven E q
  have hfloor := primeMirrorCount_ge_cofactor_floor P screened hBE hcube (by
    intro p hp
    obtain ⟨hpr, hL, hB, ht, h₂, hz⟩ := hP p hp
    exact ⟨hL, hB, ⟨ht, fun q _ => prime_outside_composite_owners hpr E q⟩, h₂, hz⟩)
  have hcount := Finset.sum_congr (s₁ := hardMiddlePrimes E z) rfl
    (fun d _ => candidateCofactors_owner_credits E L B d T Q)
  rw [Finset.sum_add_distrib] at hcount
  have hbound := Nat.le_add_of_sub_le hfloor
  dsimp only [screened] at hbound
  exact Nat.sub_le_of_le_add (by linarith)

/-- Eight of every thirty consecutive positive multipliers belong to the 7-channel. -/
theorem q7_owned_count (a : ℕ) (ha : 1 ≤ a) :
    ((Finset.Ico a (a+30)).filter (fun k => chiLPF (7*k) 7 = 1)).card = 8 := by
  have hW : primorialUpTo (7-1) = 30 := rfl
  have h := count_owned_period (by norm_num : Nat.Prime 7) ha
  dsimp only at h
  rw [hW] at h
  apply h.trans
  rw [show 30 = (2*3)*5 by rfl, Nat.totient_mul (by norm_num : Nat.Coprime (2*3) 5),
    Nat.totient_mul (by norm_num : Nat.Coprime 2 3), Nat.totient_prime Nat.prime_two,
    Nat.totient_prime Nat.prime_three, Nat.totient_prime (by norm_num : Nat.Prime 5)]

/-- At q = 7, the raw hit at 14 belongs to 2. The seed, square, mixed pair
and cube have the predicted species and integer depth-band values. -/
theorem pven_bridge_worked_checkpoints_q7 :
    (depthBand 7 0 7 = 6 ∧ depthBand 7 1 7 = -1 ∧ depthBand 7 2 7 = 0) ∧
    (depthBand 7 0 49 = 6 ∧ depthBand 7 1 49 = 6 ∧ depthBand 7 2 49 = -1) ∧
    (depthBand 7 0 343 = 6 ∧ depthBand 7 1 343 = 6 ∧ depthBand 7 2 343 = 6 ∧ depthBand 7 3 343 = -1) ∧
    chiLPF 7 7 = 1 ∧ chiLPF 14 7 = 0 ∧ chiLPF 49 7 = 1 ∧ chiLPF 77 7 = 1 ∧
    pvenChannelProgressSpecies14 7 1 = .P_A ∧ pvenChannelProgressSpecies14 7 7 = .SQ_A ∧
    pvenChannelProgressSpecies14 7 11 = .P_B ∧ pvenChannelProgressSpecies14 7 49 = .C_A := by
  have h7 : Nat.Prime 7 := by norm_num
  obtain ⟨ha, hs, hc⟩ := prime_power_steps h7
  have hpair := (distinct_prime_step h7 (by norm_num : Nat.Prime 11) (by norm_num)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ha, hs, hpair, hc⟩ <;> norm_num [depthBand, depthPulse, chiLPF]

end
end ExactFlickerTheorem.Goldbach.Research.PvenChannelPartition
