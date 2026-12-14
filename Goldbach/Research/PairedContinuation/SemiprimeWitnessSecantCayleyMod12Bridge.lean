module

public import Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
public import Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
public import Goldbach.SemiprimeWitness
public import Goldbach.SecantParabola
public import Goldbach.Research.SecantCubeFloorPtolemyDecoder
public import Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
public import Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
public import Goldbach.Research.PairedContinuation.GoldbachReflectedFourthRootShadowBridge
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge (endpointSumFromTo)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
  (diff_sq_eq_two_mul_endpointSumFromTo_sub_safe same_parity_mul_eq_waveSum sHat four_mul_eq_sHat_sub
   diffSqOp sumSqOp diffSqOp_eq sumSqOp_eq rsc_three_channel_goldbach_reflection)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
  (QuadBiquadRing ringSplitCount ringRamifIndex liftedBigOmega omegaGauss omegaEisen omegaZSqrt3
   omegaCyclo12 full_mod12_omega_conservation chi3Int r8_2_guard_mod12_chi12_parity_lock)
open ExactFlickerTheorem.Goldbach.SemiprimeWitness
  (UpperCompositeFactorWitness mkUpperCompositeFactorWitness upperCompositeFactorWitness_of_ftdm_hiSample
   semiprime_plus_higherOmega_lt_supply_yields_goldbach)
open ExactFlickerTheorem.Goldbach.SecantParabola (secantProduct)
open ExactFlickerTheorem.Goldbach.Research.SecantCubeFloorPtolemyDecoder
  (secantW secantJ secantLegMinus secantLegPlus universal_odd_prime_endpoint_decoder_iff)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
  (ProjRat CayleyCone pluckerDet projDot projRat_endpoint_strike_pole_lock projRat_ofFrame_insertion_drop)
export ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
  (ProjRat CayleyCone pluckerDet projDot ProjRat.ofFrame ProjRat.cayleyCone ProjRat.projNorm)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (IsCarrierPrime HasGoldbachPair EvenMod12Subfamily classifyEvenMod12 mod30WheelSquareImmunityTier
   mod12_E4_E10_exact_eight_of_eight_square_extinction)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachReflectedFourthRootShadowBridge
  (r5_guard_gb1_mod3_rail_flip_blocking plus6_same_rail_mod3_retention plus6_goldbach_pair_roughness_retention)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (CanonicalRSC canonicalRSCOf indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 classify5Tuple exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor (bigOmega5UP bigOmega5UP_mul)
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (chi4Int GaussInt gaussNormSq)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (primeDivisorSupport eDepthExec eDepthExec_spec eDepthExec_mul mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqExp cbExp sqInd)

/-!
# Semiprime Witness (`#107`), `SecantParabola × CayleyCone` Joint Weld & Full Mod-12 Lock (`M6`)
Pure discrete `ℕ`/`ℤ`/`ℚ` bridge (`LAW-4`, constructive, zero debt).
-/

-- SECTION 0: CONSTRUCTIVE ARITHMETIC & PRIME-DEPTH HELPERS
private theorem eDepthExec_eq_zero_of_not_dvd {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (hnd : ¬ (p ∣ n)) : eDepthExec n p = 0 := by
  have hd := (eDepthExec_spec hn hp).1
  cases he : eDepthExec n p with | zero => rfl | succ k => rw [he] at hd; exact False.elim (hnd (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hd))
private theorem eDepthExec_prime_self {p : ℕ} (hp : Nat.Prime p) : eDepthExec p p = 1 := by
  have hspec := eDepthExec_spec hp.pos hp.two_le
  cases he : eDepthExec p p with
  | zero => exact False.elim (hspec.2 (by rw [he, zero_add, pow_one]))
  | succ m => cases m with | zero => rfl | succ k =>
      have hle := Nat.le_of_dvd hp.pos (dvd_trans (Nat.pow_dvd_pow p (Nat.le_add_left 2 k)) (he ▸ hspec.1))
      have hp2 := hp.two_le; nlinarith
private theorem bigOmega5UP_prime_eq_one_local {p : ℕ} (hp : Nat.Prime p) : bigOmega5UP p = 1 := by
  have hsupp : primeDivisorSupport p = {p} := by
    ext q; rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]
    exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2, fun h => by rw [h]; exact ⟨hp, dvd_refl p⟩⟩
  unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega; rw [hsupp, Finset.sum_singleton, eDepthExec_prime_self hp]
private theorem one_le_bigOmega5UP_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ bigOmega5UP n := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn; set q := n.minFac; have hq : Nat.Prime q := Nat.minFac_prime (by linarith)
  have hspec := eDepthExec_spec hn1 hq.two_le
  have he_pos : 1 ≤ eDepthExec n q := by cases he : eDepthExec n q with
    | zero => exact False.elim (hspec.2 (by rw [he, zero_add, pow_one]; exact Nat.minFac_dvd n)) | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  exact he_pos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ((mem_primeDivisorSupport_iff hn1).mpr ⟨hq, Nat.minFac_dvd n⟩))
private theorem bigOmega5UP_eq_one_iff_prime {n : ℕ} (hn : 2 ≤ n) : bigOmega5UP n = 1 ↔ Nat.Prime n := by
  refine ⟨fun hom => ?_, bigOmega5UP_prime_eq_one_local⟩
  set q := n.minFac; have hq : Nat.Prime q := Nat.minFac_prime (by linarith); set v := n / q; have hqv : q * v = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  cases hv : v with | zero => rw [hv, mul_zero] at hqv; linarith | succ m => cases m with
    | zero => exact (show n = q by rw [← hqv, hv, zero_add, mul_one]) ▸ hq
    | succ k => have hv2 : 2 ≤ v := by rw [hv]; exact Nat.le_add_left 2 k
                have hmul := bigOmega5UP_mul hq.pos (le_trans (by norm_num) hv2)
                rw [hqv, bigOmega5UP_prime_eq_one_local hq, hom] at hmul; linarith [one_le_bigOmega5UP_of_two_le hv2]
private theorem nat_mul_eq_one_iff (a b : ℕ) : a * b = 1 ↔ a = 1 ∧ b = 1 :=
  ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩, fun ⟨ha, hb⟩ => by rw [ha, hb]⟩
private theorem prod_pow_eq_one_iff_sum_eq_zero (S : Finset ℕ) (f : ℕ → ℕ) (hge2 : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, p ^ f p = 1 ↔ ∑ p ∈ S, f p = 0) := by
  induction S using Finset.induction_on with | empty => simp | @insert q s hqs ih =>
    have hq2 : 2 ≤ q := hge2 q (Finset.mem_insert_self q s)
    rw [Finset.prod_insert hqs, Finset.sum_insert hqs, nat_mul_eq_one_iff,
      show ∀ x y : ℕ, (x + y = 0 ↔ x = 0 ∧ y = 0) from fun x y => ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => by linarith⟩,
      ih fun p hp => hge2 p (Finset.mem_insert_of_mem hp)]
    refine and_congr_left fun _ => ⟨fun h => by cases hf : f q with | zero => rfl | succ m =>
      rw [hf, pow_succ'] at h; have := le_trans hq2 (Nat.le_mul_of_pos_right q (Nat.one_le_pow m q (by linarith))); linarith,
      fun h => by rw [h, pow_zero]⟩
private theorem sqInd_le_sqExp_and_zero_iff (e : ℕ) : sqInd e ≤ sqExp e ∧ (sqInd e = 0 ↔ sqExp e = 0) := by
  unfold sqInd Topologies.Domains.NaturalNumbers.natMin
  cases h : sqExp e with | zero => simp | succ m =>
    rw [Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.zero_le m)), Nat.sub_zero]; exact ⟨Nat.succ_le_succ (Nat.zero_le m), by simp⟩
private theorem prime_gt3_ge5 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) : 5 ≤ p := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp3) with h4 | h5; exact False.elim ((by norm_num : ¬ Nat.Prime 4) (by rw [show 4 = Nat.succ 3 from rfl, h4]; exact hp)); exact h5
private theorem coprime6_of_prime_gt3 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) : Nat.Coprime p 6 :=
  show Nat.Coprime p (2 * 3) from
    (hp.coprime_iff_not_dvd.mpr fun hd => by linarith [Nat.le_of_dvd (by norm_num : 0 < 2) hd, prime_gt3_ge5 hp hp3]).mul_right
      (hp.coprime_iff_not_dvd.mpr fun hd => by linarith [Nat.le_of_dvd (by norm_num : 0 < 3) hd, prime_gt3_ge5 hp hp3])

-- SECTION 1: `#107` `UpperCompositeFactorWitness` IDENTITY `#9` & 3-CH RSC
/-- **Identity `#9` on `#107` `UpperCompositeFactorWitness` & `(R_2, R_3)` Classification.** -/
theorem upperCompositeFactorWitness_identity9_waveSum {M r : ℕ} (W : UpperCompositeFactorWitness M r) :
    4 * ((M + r : ℕ) : ℤ) = sHat ((W.u : ℤ) - W.d) ((W.u : ℤ) + W.d) - 2 * W.u ∧
    ((M + r) % 2 = 1 → W.d % 2 = 1 ∧ W.u % 2 = 1 ∧
      M + r = 2 * endpointSumFromTo ((W.u - W.d) / 2) ((W.u + W.d) / 2) - W.u) ∧
    1 ≤ W.u ∧ bigOmega5UP (M + r) = 1 + bigOmega5UP W.u ∧
    (bigOmega5UP (M + r) = 2 ↔ Nat.Prime W.u) ∧ (3 ≤ bigOmega5UP (M + r) ↔ 2 ≤ bigOmega5UP W.u) := by
  have h4 := four_mul_eq_sHat_sub (W.d : ℤ) (W.u : ℤ)
  have hprodZ : (W.d : ℤ) * W.u = ((M + r : ℕ) : ℤ) := by exact_mod_cast W.h_prod
  have hu2 : 2 ≤ W.u := le_trans (by norm_num) (le_trans W.hd_odd W.h_le)
  have hu1 : 1 ≤ W.u := le_trans (by norm_num) hu2
  have hd_odd : W.d % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one W.d with h0 | h1
    · exfalso; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two W.hd_prime).mp (Nat.dvd_of_mod_eq_zero h0); linarith [W.hd_odd]
    · exact h1
  have h_op : (M + r) % 2 = 1 → W.d % 2 = 1 ∧ W.u % 2 = 1 ∧
      M + r = 2 * endpointSumFromTo ((W.u - W.d) / 2) ((W.u + W.d) / 2) - W.u := by
    intro hMr_odd
    have hu_odd : W.u % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one W.u with hu0 | hu1_m
      · exfalso; have hMr0 : (M + r) % 2 = 0 := by rw [← W.h_prod, Nat.mul_mod, hu0, mul_zero, Nat.zero_mod]
        rw [hMr_odd] at hMr0; norm_num at hMr0
      · exact hu1_m
    have hw := (same_parity_mul_eq_waveSum W.h_le (hd_odd.trans hu_odd.symm)).1
    rw [W.h_prod] at hw; exact ⟨hd_odd, hu_odd, hw⟩
  have hom_eq : bigOmega5UP (M + r) = 1 + bigOmega5UP W.u := by
    rw [← W.h_prod, bigOmega5UP_mul W.hd_prime.pos hu1, bigOmega5UP_prime_eq_one_local W.hd_prime]
  exact ⟨by rw [← hprodZ, ← mul_assoc]; exact h4, h_op, hu1, hom_eq,
    by rw [hom_eq, ← bigOmega5UP_eq_one_iff_prime hu2]; constructor <;> intro h <;> linarith,
    by rw [hom_eq]; constructor <;> intro h <;> linarith⟩

/-- Role-A `subHalfLowerPrimeRadii` wrapper for `#107` + Identity `#9` (`(M + r) % 2 = 1`). -/
theorem upperCompositeFactorWitness_of_subHalf_identity9
    {M r : ℕ} (hr : r ∈ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M)
    (hc : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r)) :
    ∃ W : UpperCompositeFactorWitness M r, W.d = (M + r).minFac ∧ ¬ (W.d ∣ 2 * M) ∧
      M + r = 2 * endpointSumFromTo ((W.u - W.d) / 2) ((W.u + W.d) / 2) - W.u := by
  obtain ⟨W, hd, hndvd⟩ := mkUpperCompositeFactorWitness hr hc
  have hcop := (limits.MidpointToPrimeComplementRelationships.mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime hr).2.2.2
  have hodd : (M + r) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (M + r) with h0 | h1
    · exfalso; exact (by norm_num : ¬ 2 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_right 2 M) (Nat.dvd_of_mod_eq_zero h0))
    · exact h1
  exact ⟨W, hd, hndvd, ((upperCompositeFactorWitness_identity9_waveSum W).2.1 hodd).2.2⟩

/-- **3-Channel RSC Reflection `2*r = tR + tS + tC` & Squarefree / `R_3` Equivalence.** -/
theorem rsc_three_channel_reflection_and_squarefree_iff {M r : ℕ} (hrM : r ≤ M) (hMr : 1 ≤ M + r) :
    let C := canonicalRSCOf hMr
    let tR : ℤ := (C.R : ℤ) - ((M - r : ℕ) : ℤ)
    let tS : ℤ := diffSqOp 1 C.S * (C.R : ℤ)
    let tC : ℤ := ((C.C : ℤ) - 1) * (sumSqOp 1 C.C + C.C) * (C.R : ℤ) * (C.S : ℤ) ^ 2
    2 * (r : ℤ) = tR + tS + tC ∧ 0 ≤ tS ∧ 0 ≤ tC ∧
    ((tS = 0 ∧ tC = 0) ↔ Squarefree (M + r)) ∧
    ((tS = 0 ∧ tC = 0) ↔ ((indexedRSC5Of (M + r)).B = 0 ∧ (indexedRSC5Of (M + r)).ell = 0)) ∧
    (0 < tC → 3 ≤ bigOmega5UP (M + r)) := by
  dsimp only; set C := canonicalRSCOf hMr
  set tR : ℤ := (C.R : ℤ) - ((M - r : ℕ) : ℤ); set tS : ℤ := diffSqOp 1 C.S * (C.R : ℤ)
  set tC : ℤ := ((C.C : ℤ) - 1) * (sumSqOp 1 C.C + C.C) * (C.R : ℤ) * (C.S : ℤ) ^ 2
  have htel := rsc_three_channel_goldbach_reflection (M - r) C.R C.S C.C
  have hprodZ : (C.R : ℤ) * (C.S : ℤ) ^ 2 * (C.C : ℤ) ^ 3 = ((M + r : ℕ) : ℤ) := by exact_mod_cast C.h_eq
  have h2r : 2 * (r : ℤ) = tR + tS + tC := by rw [← htel, hprodZ, Nat.cast_add, Int.ofNat_sub hrM]; ring
  have hR1 : 1 ≤ C.R := by cases h : C.R with | zero => have he := C.h_eq; rw [h, zero_mul, zero_mul] at he; linarith | succ _ => exact Nat.succ_pos _
  have hS1 : 1 ≤ C.S := by cases h : C.S with | zero => have he := C.h_eq; rw [h, zero_pow (by norm_num), mul_zero, zero_mul] at he; linarith | succ _ => exact Nat.succ_pos _
  have hC1 : 1 ≤ C.C := by cases h : C.C with | zero => have he := C.h_eq; rw [h, zero_pow (by norm_num), mul_zero] at he; linarith | succ _ => exact Nat.succ_pos _
  have htS_eq : tS = ((C.S : ℤ) * C.S - 1) * C.R := by dsimp only [tS]; rw [diffSqOp_eq]; ring
  have htC_eq : tC = ((C.C : ℤ) - 1) * ((C.C : ℤ) ^ 2 + C.C + 1) * C.R * (C.S : ℤ) ^ 2 := by dsimp only [tC]; rw [sumSqOp_eq]; ring
  have hRZ_pos : (0 : ℤ) < C.R := Int.natCast_pos.mpr hR1; have hSZ_pos : (0 : ℤ) < C.S := Int.natCast_pos.mpr hS1
  have hCZ1 : (1 : ℤ) ≤ C.C := by exact_mod_cast hC1
  have hSZ1 : (1 : ℤ) ≤ C.S := by exact_mod_cast hS1
  have htS_iff : tS = 0 ↔ C.S = 1 := by
    rw [htS_eq, mul_eq_zero]; exact ⟨fun h => h.elim (fun h1 => Int.ofNat.inj (by nlinarith : (C.S : ℤ) = 1)) fun _ => by linarith, fun h => Or.inl (by rw [h]; norm_num)⟩
  have htC_iff : tC = 0 ↔ C.C = 1 := by
    rw [htC_eq, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    exact ⟨fun h => h.elim (fun h1 => h1.elim (fun h2 => h2.elim (fun h3 => Int.ofNat.inj (by linarith : (C.C : ℤ) = 1))
      fun _ => by nlinarith) fun _ => by linarith) fun _ => by nlinarith, fun h => Or.inl (Or.inl (Or.inl (by rw [h]; norm_num)))⟩
  have hSC_sqf : (C.S = 1 ∧ C.C = 1) ↔ Squarefree (M + r) := ⟨fun ⟨hS, hC⟩ => (show C.R = M + r by simpa [hS, hC] using C.h_eq) ▸ C.hR_sqf,
    fun hsqf => ⟨Nat.isUnit_iff.mp (hsqf C.S ⟨C.R * C.C ^ 3, C.h_eq.symm.trans (by ring)⟩),
      Nat.isUnit_iff.mp (hsqf C.C ⟨C.R * C.S ^ 2 * C.C, C.h_eq.symm.trans (by ring)⟩)⟩⟩
  have hS_prime : ∀ p ∈ primeSupportFinset (M + r), 2 ≤ p := fun p hp => ((mem_primeDivisorSupport_iff hMr).mp hp).1.two_le
  have hSC_Bell : (C.S = 1 ∧ C.C = 1) ↔ ((indexedRSC5Of (M + r)).B = 0 ∧ (indexedRSC5Of (M + r)).ell = 0) :=
    and_congr (prod_pow_eq_one_iff_sum_eq_zero _ (fun p => sqExp (eDepthExec (M + r) p)) hS_prime)
      (prod_pow_eq_one_iff_sum_eq_zero _ (fun p => cbExp (eDepthExec (M + r) p)) hS_prime)
  have htC_R3 : 0 < tC → 3 ≤ bigOmega5UP (M + r) := fun hpos => by
    have hC2 : 2 ≤ C.C := by cases hc : C.C with
      | zero => rw [hc] at hC1; linarith
      | succ m => cases m with | zero => exfalso; linarith [htC_iff.mpr hc] | succ k => exact Nat.le_add_left 2 k
    set p := C.C.minFac; have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
    have hp3 : p ^ 3 ∣ M + r := dvd_trans (pow_dvd_pow_of_dvd (Nat.minFac_dvd C.C) 3) ⟨C.R * C.S ^ 2, C.h_eq.symm.trans (by ring)⟩
    have hspec := eDepthExec_spec hMr hp.two_le
    have he3 : 3 ≤ eDepthExec (M + r) p := by cases he : eDepthExec (M + r) p with
      | zero => exact False.elim (hspec.2 (by rw [he, zero_add]; exact dvd_trans (pow_dvd_pow p (by norm_num)) hp3))
      | succ a => cases a with
        | zero => exact False.elim (hspec.2 (by rw [he]; exact dvd_trans (pow_dvd_pow p (by norm_num)) hp3))
        | succ b => cases b with | zero => exact False.elim (hspec.2 (by rw [he]; exact hp3)) | succ c => exact Nat.le_add_left 3 c
    unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
    exact he3.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      ((mem_primeDivisorSupport_iff hMr).mpr ⟨hp, dvd_trans (dvd_pow_self p (by norm_num)) hp3⟩))
  exact ⟨h2r, by rw [htS_eq]; exact mul_nonneg (by nlinarith [hSZ1]) hRZ_pos.le,
    by rw [htC_eq]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [hCZ1]) (by positivity)) hRZ_pos.le) (sq_nonneg _),
    (and_congr htS_iff htC_iff).trans hSC_sqf, (and_congr htS_iff htC_iff).trans hSC_Bell, htC_R3⟩

-- SECTION 2: SAME-TARGET SEMIPRIME WITNESS COLLAPSE (`#2 ≡ CROSS-ORDERED #8`)
/-- **Same-Target Witness Collapse (`#2 ≡ Cross-Ordered #8`).** -/
theorem same_target_witness_collapse_nat {M r₁ r₂ : ℕ} (hr₂ : r₂ ≤ r₁) (hr₁ : r₁ ≤ M) :
    let p₁ := M - r₁; let q₁ := M + r₁; let p₂ := M - r₂; let q₂ := M + r₂
    p₁ ≤ p₂ ∧ q₂ ≤ q₁ ∧ p₂ ≤ q₁ ∧ p₁ * q₁ ≤ p₂ * q₂ ∧ p₁ + q₁ = 2 * M ∧ p₂ + q₂ = 2 * M ∧
    p₂ * q₂ - p₁ * q₁ = r₁ * r₁ - r₂ * r₂ ∧
    p₂ * q₂ - p₁ * q₁ = 2 * endpointSumFromTo r₂ r₁ - (r₂ + r₁) ∧
    p₂ * q₂ - p₁ * q₁ = (p₂ - p₁) * (q₁ - p₂) ∧
    secantProduct M r₂ - secantProduct M r₁ = 2 * endpointSumFromTo r₂ r₁ - (r₂ + r₁) ∧
    ((p₂ : ℤ) * q₂ - (p₁ : ℤ) * q₁ = ((q₂ : ℤ) - q₁) * p₂ + ((p₂ : ℤ) - p₁) * q₁) := by
  dsimp only
  have hp₁₂ : M - r₁ ≤ M - r₂ := Nat.sub_le_sub_left hr₂ M
  have hp₂q₁ : M - r₂ ≤ M + r₁ := le_trans (Nat.sub_le M r₂) (Nat.le_add_right M r₁)
  have hprod_le : (M - r₁) * (M + r₁) ≤ (M - r₂) * (M + r₂) := by zify [hr₁, le_trans hr₂ hr₁]; nlinarith
  have hdiff_sq : (M - r₂) * (M + r₂) - (M - r₁) * (M + r₁) = r₁ * r₁ - r₂ * r₂ := by
    zify [hr₁, le_trans hr₂ hr₁, hprod_le, Nat.mul_le_mul hr₂ hr₂]; ring
  have hwave := (diff_sq_eq_two_mul_endpointSumFromTo_sub_safe hr₂).1
  refine ⟨hp₁₂, Nat.add_le_add_left hr₂ M, hp₂q₁, hprod_le, by zify [hr₁]; ring,
    by zify [le_trans hr₂ hr₁]; ring, hdiff_sq, hdiff_sq.trans hwave,
    by zify [hr₁, le_trans hr₂ hr₁, hprod_le, hp₁₂, hp₂q₁]; ring,
    by unfold secantProduct; exact hdiff_sq.trans hwave, by zify [hr₁, le_trans hr₂ hr₁]; ring⟩

theorem cross_ordered_corner_hop_collapse_ring {R : Type*} [CommRing R]
    (p₁ q₁ p₂ q₂ : R) (hsum : p₁ + q₁ = p₂ + q₂) :
    p₂ * q₂ - p₁ * q₁ = (q₂ - q₁) * p₂ + (p₂ - p₁) * q₁ ∧
    p₂ * q₂ - p₁ * q₁ = (p₂ - p₁) * (q₁ - p₂) :=
  ⟨by ring, by have hq : q₂ = p₁ + q₁ - p₂ := (by rw [hsum]; ring); rw [hq]; ring⟩

-- SECTION 3: `SecantParabola × CayleyCone` WELD & UNIVERSAL `norm % 12 = 1`
def dualAreaUpper (M r : ℕ) : ℕ := r * (M + r)
def dualAreaLower (M r : ℕ) : ℕ := r * (M - r)

/-- **Exact Affine Weld `secantJ q M r = (q - 1) * norm - (q - 2) * M²` (`ℕ` & `ℤ`).** -/
theorem secantJ_affine_cayleyNorm (q M r : ℕ) :
    (2 ≤ q → (q - 1) * (M * M + r * r) - (q - 2) * (M * M) = secantJ q M r) ∧
    (1 ≤ q → ∀ hM : 0 < M, (secantJ q M r : ℤ) =
      ((q : ℤ) - 1) * (ProjRat.ofFrame M hM (r : ℤ)).cayleyCone.norm - ((q : ℤ) - 2) * (M : ℤ) ^ 2) := by
  refine ⟨fun hq2 => ?_, fun hq1 hM => ?_⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq2; unfold secantJ
    rw [show 2 + t - 1 = 1 + t by rw [show 2 + t = 1 + (1 + t) by ring, Nat.add_sub_cancel_left],
      Nat.add_sub_cancel_left, show (1 + t) * (M * M + r * r) = (M * M + (1 + t) * (r * r)) + t * (M * M) by ring,
      Nat.add_sub_cancel]
  · unfold secantJ ProjRat.cayleyCone ProjRat.ofFrame; dsimp only
    have hq1Z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub hq1; push_cast; rw [hq1Z]; ring

/-- **`SecantParabola × CayleyCone` 5-Way Joint Weld.** -/
theorem secantParabola_cayleyCone_five_way_weld {M r : ℕ} (hM : 0 < M) (hrM : r ≤ M) :
    let u := ProjRat.ofFrame M hM (r : ℤ); let z : GaussInt := ⟨(M : ℤ), (r : ℤ)⟩
    u.cayleyCone.xNum = (secantProduct M r : ℤ) ∧
    u.cayleyCone.yNum = ((dualAreaUpper M r + dualAreaLower M r : ℕ) : ℤ) ∧
    u.cayleyCone.norm - u.cayleyCone.yNum = ((M - r : ℕ) : ℤ) ^ 2 ∧
    u.cayleyCone.norm + u.cayleyCone.yNum = ((M + r : ℕ) : ℤ) ^ 2 ∧
    u.cayleyCone.norm = gaussNormSq z ∧ u.cayleyCone.xNum ^ 2 + u.cayleyCone.yNum ^ 2 = u.cayleyCone.norm ^ 2 ∧
    (z * z).re = u.cayleyCone.xNum ∧ (z * z).im = u.cayleyCone.yNum ∧ (secantW M r : ℤ) = u.cayleyCone.xNum := by
  dsimp only; unfold ProjRat.cayleyCone ProjRat.ofFrame secantProduct dualAreaUpper dualAreaLower gaussNormSq secantW; dsimp only
  refine ⟨(by zify [hrM]; ring : (((M - r) * (M + r) : ℕ) : ℤ) = _).symm,
    (by zify [hrM]; ring : ((r * (M + r) + r * (M - r) : ℕ) : ℤ) = _).symm,
    by zify [hrM]; ring, by zify [hrM]; ring, by ring, by ring, by simp; ring, by simp; ring,
    by zify [Nat.mul_le_mul hrM hrM]; ring⟩

theorem cayleyCone_pole_lock_and_ptolemy_bridge {q M r : ℕ} (hM : 0 < M) (hrM : r ≤ M) :
    (Nat.Prime q → 5 ≤ q → (q ∣ (M + r) ↔ q ∣ secantJ q M r ∧ q ∣ secantLegMinus q M r) ∧
      (q ∣ (M - r) ↔ q ∣ secantJ q M r ∧ q ∣ secantLegPlus q M r)) ∧
    (∀ d : ℤ, d ∣ ((M : ℤ) - r) ∨ d ∣ ((M : ℤ) + r) →
      let u := ProjRat.ofFrame M hM (r : ℤ)
      d ∣ u.cayleyCone.xNum ∧ (d ∣ (u.cayleyCone.yNum - u.cayleyCone.norm) ∨ d ∣ (u.cayleyCone.yNum + u.cayleyCone.norm))) :=
  ⟨fun hq hq5 => universal_odd_prime_endpoint_decoder_iff hq hq5 hrM,
   fun d hd => projRat_endpoint_strike_pole_lock d M hM (r : ℤ) hd⟩

/-- **Universal `CayleyCone.norm % 12 = 1` Lock** for every coprime-6 `(M - r, M + r)` pair. -/
theorem cayleyCone_norm_mod12_eq_one_of_coprime6 {M r : ℕ} (hM : 0 < M) (hrM : r ≤ M)
    (hcopL : Nat.Coprime (M - r) 6) (hcopU : Nat.Coprime (M + r) 6) :
    (M * M + r * r) % 12 = 1 ∧ (ProjRat.ofFrame M hM (r : ℤ)).cayleyCone.norm % 12 = 1 := by
  have hnd2L : ¬ (2 ∣ M - r) := fun h => (by norm_num : ¬ 2 ∣ 1) (hcopL.gcd_eq_one ▸ Nat.dvd_gcd h (by norm_num))
  have hnd3L : ¬ (3 ∣ M - r) := fun h => (by norm_num : ¬ 3 ∣ 1) (hcopL.gcd_eq_one ▸ Nat.dvd_gcd h (by norm_num))
  have hnd3U : ¬ (3 ∣ M + r) := fun h => (by norm_num : ¬ 3 ∣ 1) (hcopU.gcd_eq_one ▸ Nat.dvd_gcd h (by norm_num))
  have hoddL : (M - r) % 2 = 1 := by rcases Nat.mod_two_eq_zero_or_one (M - r) with h0 | h1; exact False.elim (hnd2L (Nat.dvd_of_mod_eq_zero h0)); exact h1
  have hpar_opp : (M % 2 = 0 ∧ r % 2 = 1) ∨ (M % 2 = 1 ∧ r % 2 = 0) := by
    have hM2 := congrArg (· % 2) (Nat.sub_add_cancel hrM); rw [Nat.add_mod, hoddL] at hM2
    rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1 <;> rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1 <;>
      first | (rw [hm0, hr0] at hM2; norm_num at hM2) | exact Or.inl ⟨hm0, hr1⟩ | exact Or.inr ⟨hm1, hr0⟩ | (rw [hm1, hr1] at hM2; norm_num at hM2)
  have hm4 : (M * M + r * r) % 4 = 1 := by
    rcases hpar_opp with ⟨hm0, hr1⟩ | ⟨hm1, hr0⟩
    · have hM_dm := Nat.div_add_mod M 2; rw [hm0, add_zero] at hM_dm; have hr_dm := Nat.div_add_mod r 2; rw [hr1] at hr_dm
      rw [show M * M + r * r = 1 + ((M / 2) * (M / 2) + (r / 2) * (r / 2) + r / 2) * 4 by calc M * M + r * r = (2 * (M / 2)) * (2 * (M / 2)) + (2 * (r / 2) + 1) * (2 * (r / 2) + 1) := by rw [hM_dm, hr_dm]
        _ = _ := by ring, Nat.add_mul_mod_self_right]
    · have hM_dm := Nat.div_add_mod M 2; rw [hm1] at hM_dm; have hr_dm := Nat.div_add_mod r 2; rw [hr0, add_zero] at hr_dm
      rw [show M * M + r * r = 1 + ((M / 2) * (M / 2) + M / 2 + (r / 2) * (r / 2)) * 4 by calc M * M + r * r = (2 * (M / 2) + 1) * (2 * (M / 2) + 1) + (2 * (r / 2)) * (2 * (r / 2)) := by rw [hM_dm, hr_dm]
        _ = _ := by ring, Nat.add_mul_mod_self_right]
  have sq_mod3 : ∀ x : ℕ, ¬ (3 ∣ x) → (x * x) % 3 = 1 := fun x hnd => by
    have hlt : x % 3 < 3 := Nat.mod_lt x (by norm_num); rw [Nat.mul_mod]
    match hx : x % 3 with | 0 => exact False.elim (hnd (Nat.dvd_of_mod_eq_zero hx)) | 1 | 2 => norm_num | _ + 3 => rw [hx] at hlt; linarith
  have hm3 : (M * M + r * r) % 3 = 1 := by
    have hm := congrArg (· % 3) (show 2 * (M * M + r * r) = (M - r) * (M - r) + (M + r) * (M + r) by zify [hrM]; ring)
    rw [Nat.add_mod, sq_mod3 (M - r) hnd3L, sq_mod3 (M + r) hnd3U, Nat.mul_mod] at hm
    have hlt : (M * M + r * r) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    match hN : (M * M + r * r) % 3 with | 1 => rfl | 0 | 2 => rw [hN] at hm; norm_num at hm | _ + 3 => rw [hN] at hlt; linarith
  have hm12 : (M * M + r * r) % 12 = 1 := by
    have h4 := (Nat.mod_mod_of_dvd (M * M + r * r) (⟨3, rfl⟩ : 4 ∣ 12)).trans hm4
    have h3 := (Nat.mod_mod_of_dvd (M * M + r * r) (⟨4, rfl⟩ : 3 ∣ 12)).trans hm3
    have h43 := And.intro h4 h3
    have hlt : (M * M + r * r) % 12 < 12 := Nat.mod_lt _ (by norm_num)
    match hr12 : (M * M + r * r) % 12 with
    | 1 => rfl
    | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rw [hr12] at h43; norm_num at h43
    | _ + 12 => rw [hr12] at hlt; linarith
  refine ⟨hm12, ?_⟩
  unfold ProjRat.cayleyCone ProjRat.ofFrame; dsimp only
  rw [show (M : ℤ) ^ 2 + (r : ℤ) ^ 2 = ((M * M + r * r : ℕ) : ℤ) by push_cast; ring,
    show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, ← Int.natCast_emod, hm12]; rfl

/-- **Universal `CayleyCone.norm % 12 = 1` Prime-Pair Lock** (`R_1` witnesses `p, q > 3`). -/
theorem cayleyCone_norm_mod12_eq_one_of_prime_pair {M r : ℕ} (hM : 0 < M) (hrM : r ≤ M)
    (hpL : Nat.Prime (M - r)) (hpU : Nat.Prime (M + r)) (h3L : 3 < M - r) (h3U : 3 < M + r) :
    (M * M + r * r) % 12 = 1 ∧ (ProjRat.ofFrame M hM (r : ℤ)).cayleyCone.norm % 12 = 1 :=
  cayleyCone_norm_mod12_eq_one_of_coprime6 hM hrM (coprime6_of_prime_gt3 hpL h3L) (coprime6_of_prime_gt3 hpU h3U)

/-- **Plücker–Ptolemy Insertion-Drop & Honest `R8.2-GUARD-SC1`.** -/
theorem projRat_insertion_drop_and_r8_2_guard_sc1 (M : ℕ) (hM : 0 < M) (x y z : ℤ) :
    let u := ProjRat.ofFrame M hM x; let v := ProjRat.ofFrame M hM y
    let w := ProjRat.ofFrame M hM z; let v' := ProjRat.ofFrame M hM (x + z - y)
    (4 * (pluckerDet u w) ^ 2 * v.projNorm - 4 * (pluckerDet u v) ^ 2 * w.projNorm -
       4 * (pluckerDet v w) ^ 2 * u.projNorm = 8 * (M : ℤ) ^ 2 * (y - x) * (z - y) * ((M : ℤ) ^ 2 + x * z)) ∧
    (4 * (pluckerDet u w) ^ 2 * v'.projNorm - 4 * (pluckerDet u v') ^ 2 * w.projNorm -
       4 * (pluckerDet v' w) ^ 2 * u.projNorm = 8 * (M : ℤ) ^ 2 * (y - x) * (z - y) * ((M : ℤ) ^ 2 + x * z)) ∧
    ((ProjRat.ofFrame 18 (by norm_num) 7).cayleyCone.norm % 12 = 1 ∧ Nat.Prime (18 - 7) ∧ ¬ Nat.Prime (18 + 7)) ∧
    ((ProjRat.ofFrame 30 (by norm_num) 5).cayleyCone.norm % 12 = 1 ∧ ¬ Nat.Prime (30 - 5) ∧ ¬ Nat.Prime (30 + 5)) :=
  ⟨projRat_ofFrame_insertion_drop M hM x y z,
   (projRat_ofFrame_insertion_drop M hM x (x + z - y) z).trans (by ring),
   ⟨by norm_num [ProjRat.cayleyCone, ProjRat.ofFrame], by norm_num, fun hp => absurd (hp.eq_one_or_self_of_dvd 5 (by norm_num)) (by norm_num)⟩,
   ⟨by norm_num [ProjRat.cayleyCone, ProjRat.ofFrame], fun hp => absurd (hp.eq_one_or_self_of_dvd 5 (by norm_num)) (by norm_num),
     fun hp => absurd (hp.eq_one_or_self_of_dvd 5 (by norm_num)) (by norm_num)⟩⟩

-- SECTION 4: FULL MOD-12 RANK LOCK (`E00..E10`), `E04/E10` `SQ_A = 0` & `R5-GUARD-GB1`
theorem liftedBigOmega_mul (R : QuadBiquadRing) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    liftedBigOmega R (a * b) = liftedBigOmega R a + liftedBigOmega R b := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hsub_a : primeSupportFinset a ⊆ primeSupportFinset (a * b) := fun p hp =>
    (mem_primeDivisorSupport_iff hab).mpr ⟨((mem_primeDivisorSupport_iff ha).mp hp).1, dvd_mul_of_dvd_left ((mem_primeDivisorSupport_iff ha).mp hp).2 b⟩
  have hsub_b : primeSupportFinset b ⊆ primeSupportFinset (a * b) := fun p hp =>
    (mem_primeDivisorSupport_iff hab).mpr ⟨((mem_primeDivisorSupport_iff hb).mp hp).1, dvd_mul_of_dvd_right ((mem_primeDivisorSupport_iff hb).mp hp).2 a⟩
  let c : ℕ → ℕ := fun p => ringSplitCount R p * ringRamifIndex R p
  have hsum_a : ∑ p ∈ primeSupportFinset (a * b), c p * eDepthExec a p = ∑ p ∈ primeSupportFinset a, c p * eDepthExec a p := by
    symm; refine Finset.sum_subset hsub_a fun p hp_ab hp_na => ?_
    have hpr := ((mem_primeDivisorSupport_iff hab).mp hp_ab).1
    rw [eDepthExec_eq_zero_of_not_dvd ha hpr.two_le fun hd => hp_na ((mem_primeDivisorSupport_iff ha).mpr ⟨hpr, hd⟩), mul_zero]
  have hsum_b : ∑ p ∈ primeSupportFinset (a * b), c p * eDepthExec b p = ∑ p ∈ primeSupportFinset b, c p * eDepthExec b p := by
    symm; refine Finset.sum_subset hsub_b fun p hp_ab hp_nb => ?_
    have hpr := ((mem_primeDivisorSupport_iff hab).mp hp_ab).1
    rw [eDepthExec_eq_zero_of_not_dvd hb hpr.two_le fun hd => hp_nb ((mem_primeDivisorSupport_iff hb).mpr ⟨hpr, hd⟩), mul_zero]
  unfold liftedBigOmega
  have hcongr : ∑ p ∈ primeSupportFinset (a * b), c p * eDepthExec (a * b) p =
      ∑ p ∈ primeSupportFinset (a * b), (c p * eDepthExec a p + c p * eDepthExec b p) :=
    Finset.sum_congr rfl fun p hp => by rw [eDepthExec_mul ha hb ((mem_primeDivisorSupport_iff hab).mp hp).1, mul_add]
  change (∑ p ∈ primeSupportFinset (a * b), c p * eDepthExec (a * b) p) = _
  rw [hcongr, Finset.sum_add_distrib, hsum_a, hsum_b]

def fullMod12Sig4 (n : ℕ) : ℕ × ℕ × ℕ × ℕ := (omegaGauss n, omegaEisen n, omegaZSqrt3 n, omegaCyclo12 n)

private theorem prime_gt3_mod12_sig4 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    (p % 12 = 1 ∧ fullMod12Sig4 p = (2, 2, 2, 4)) ∨ (p % 12 = 5 ∧ fullMod12Sig4 p = (2, 1, 1, 2)) ∨
    (p % 12 = 7 ∧ fullMod12Sig4 p = (1, 2, 1, 2)) ∨ (p % 12 = 11 ∧ fullMod12Sig4 p = (1, 1, 2, 2)) := by
  have hrails := Topologies.PrimeModularSignatures.prime_mod_twelve_mem_unitRails hp (prime_gt3_ge5 hp hp3)
  unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hrails; simp only [Finset.mem_insert, Finset.mem_singleton] at hrails
  have hsupp : primeSupportFinset p = {p} := by
    ext q; change q ∈ primeDivisorSupport p ↔ _; rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]
    exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2, fun h => by rw [h]; exact ⟨hp, dvd_refl p⟩⟩
  have hev : ∀ R : QuadBiquadRing, liftedBigOmega R p = ringSplitCount R p * ringRamifIndex R p := fun R => by
    unfold liftedBigOmega; rw [hsupp, Finset.sum_singleton, eDepthExec_prime_self hp, mul_one]
  have hm4 : p % 4 = (p % 12) % 4 := (Nat.mod_mod_of_dvd p ⟨3, rfl⟩).symm
  have hm3 : p % 3 = (p % 12) % 3 := (Nat.mod_mod_of_dvd p ⟨4, rfl⟩).symm
  have hne2 : p ≠ 2 := (by linarith); have hne3 : p ≠ 3 := (by linarith)
  have hsig : fullMod12Sig4 p = (ringSplitCount .gaussZ p * ringRamifIndex .gaussZ p,
      ringSplitCount .eisenZ p * ringRamifIndex .eisenZ p, ringSplitCount .sqrt3Z p * ringRamifIndex .sqrt3Z p,
      ringSplitCount .cyclo12Z p * ringRamifIndex .cyclo12Z p) := by
    unfold fullMod12Sig4 omegaGauss omegaEisen omegaZSqrt3 omegaCyclo12; rw [hev, hev, hev, hev]
  rcases hrails with h | h | h | h
  · exact Or.inl ⟨h, by rw [hsig]; simp [ringSplitCount, ringRamifIndex, hne2, hne3, hm4, hm3, h]⟩
  · exact Or.inr (Or.inl ⟨h, by rw [hsig]; simp [ringSplitCount, ringRamifIndex, hne2, hne3, hm4, hm3, h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, by rw [hsig]; simp [ringSplitCount, ringRamifIndex, hne2, hne3, hm4, hm3, h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h, by rw [hsig]; simp [ringSplitCount, ringRamifIndex, hne2, hne3, hm4, hm3, h]⟩))

/-- **Full Mod-12 `(Ω_i, Ω_ω, Ω_{√3}; Ω_{12})` Rank Lock on Goldbach `R_1` Witnesses (`p, q > 3`)
    Across All `6` Rails `E00..E10`.** -/
theorem goldbach_R1_full_mod12_rank_lock_six_rails
    {E p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3 < p) (hq3 : 3 < q) (hsum : p + q = E) :
    (classifyEvenMod12 E = .E00 → (fullMod12Sig4 (p * q) = (3, 3, 2, 4) ∨ fullMod12Sig4 (p * q) = (3, 3, 4, 6)) ∧ omegaGauss (p * q) = 3 ∧ omegaEisen (p * q) = 3) ∧
    (classifyEvenMod12 E = .E02 → (fullMod12Sig4 (p * q) = (2, 4, 2, 4) ∨ fullMod12Sig4 (p * q) = (4, 4, 4, 8)) ∧ (omegaGauss (p * q) = 2 ∨ omegaGauss (p * q) = 4) ∧ omegaEisen (p * q) = 4) ∧
    (classifyEvenMod12 E = .E04 → fullMod12Sig4 (p * q) = (3, 2, 3, 4) ∧ omegaGauss (p * q) = 3 ∧ omegaEisen (p * q) = 2) ∧
    (classifyEvenMod12 E = .E06 → (fullMod12Sig4 (p * q) = (2, 3, 3, 4) ∨ fullMod12Sig4 (p * q) = (4, 3, 3, 6)) ∧ (omegaGauss (p * q) = 2 ∨ omegaGauss (p * q) = 4) ∧ omegaEisen (p * q) = 3) ∧
    (classifyEvenMod12 E = .E08 → fullMod12Sig4 (p * q) = (3, 4, 3, 6) ∧ omegaGauss (p * q) = 3 ∧ omegaEisen (p * q) = 4) ∧
    (classifyEvenMod12 E = .E10 → (fullMod12Sig4 (p * q) = (2, 2, 4, 4) ∨ fullMod12Sig4 (p * q) = (4, 2, 2, 4)) ∧ (omegaGauss (p * q) = 2 ∨ omegaGauss (p * q) = 4) ∧ omegaEisen (p * q) = 2) := by
  have hadd : fullMod12Sig4 (p * q) =
      (omegaGauss p + omegaGauss q, omegaEisen p + omegaEisen q, omegaZSqrt3 p + omegaZSqrt3 q, omegaCyclo12 p + omegaCyclo12 q) := by
    unfold fullMod12Sig4 omegaGauss omegaEisen omegaZSqrt3 omegaCyclo12
    rw [liftedBigOmega_mul .gaussZ hp.pos hq.pos, liftedBigOmega_mul .eisenZ hp.pos hq.pos,
      liftedBigOmega_mul .sqrt3Z hp.pos hq.pos, liftedBigOmega_mul .cyclo12Z hp.pos hq.pos]
  have hE12 : E % 12 = (p % 12 + q % 12) % 12 := by rw [← hsum, Nat.add_mod]
  have hsp := prime_gt3_mod12_sig4 hp hp3; have hsq := prime_gt3_mod12_sig4 hq hq3
  unfold fullMod12Sig4 at hsp hsq
  have hmain : ∀ (rE : ℕ), E % 12 = rE →
      (rE = 0 → (fullMod12Sig4 (p * q) = (3, 3, 2, 4) ∨ fullMod12Sig4 (p * q) = (3, 3, 4, 6))) ∧
      (rE = 2 → (fullMod12Sig4 (p * q) = (2, 4, 2, 4) ∨ fullMod12Sig4 (p * q) = (4, 4, 4, 8))) ∧
      (rE = 4 → fullMod12Sig4 (p * q) = (3, 2, 3, 4)) ∧
      (rE = 6 → (fullMod12Sig4 (p * q) = (2, 3, 3, 4) ∨ fullMod12Sig4 (p * q) = (4, 3, 3, 6))) ∧
      (rE = 8 → fullMod12Sig4 (p * q) = (3, 4, 3, 6)) ∧
      (rE = 10 → (fullMod12Sig4 (p * q) = (2, 2, 4, 4) ∨ fullMod12Sig4 (p * q) = (4, 2, 2, 4))) := by
    intro rE hrE; rw [hE12] at hrE
    rcases hsp with ⟨hp12, hps⟩ | ⟨hp12, hps⟩ | ⟨hp12, hps⟩ | ⟨hp12, hps⟩ <;>
      rcases hsq with ⟨hq12, hqs⟩ | ⟨hq12, hqs⟩ | ⟨hq12, hqs⟩ | ⟨hq12, hqs⟩ <;>
      (rw [hp12, hq12] at hrE; norm_num at hrE; subst hrE; simp only [Prod.mk.injEq] at hps hqs;
       obtain ⟨hpi, hpo, hps3, hpc⟩ := hps; obtain ⟨hqi, hqo, hqs3, hqc⟩ := hqs;
       rw [hadd, hpi, hpo, hps3, hpc, hqi, hqo, hqs3, hqc];
       refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
         first | (norm_num at h; done) | exact Or.inl rfl | exact Or.inr rfl | rfl)
  have hodd : ∀ {x : ℕ}, Nat.Prime x → 3 < x → x % 2 = 1 := fun {x} hx hx3 => by
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · exfalso; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hx).mp (Nat.dvd_of_mod_eq_zero h0); linarith
    · exact h1
  have hE12_2 : (E % 12) % 2 = 0 := by rw [Nat.mod_mod_of_dvd E (⟨6, rfl⟩ : 2 ∣ 12), ← hsum, Nat.add_mod, hodd hp hp3, hodd hq hq3]
  have hcl : ∀ (s : EvenMod12Subfamily) (rE : ℕ), classifyEvenMod12 E = s →
      (match s with | .E00 => 0 | .E02 => 2 | .E04 => 4 | .E06 => 6 | .E08 => 8 | .E10 => 10) = rE → E % 12 = rE := by
    intro s rE hs hrE; have hlt : E % 12 < 12 := Nat.mod_lt E (by norm_num); unfold classifyEvenMod12 at hs
    match hm : E % 12 with
    | 0 | 2 | 4 | 6 | 8 | 10 => rw [hm] at hs; subst hs; exact hrE
    | 1 | 3 | 5 | 7 | 9 | 11 => rw [hm] at hE12_2; norm_num at hE12_2
    | _ + 12 => rw [hm] at hlt; linarith
  have hc := hmain (E % 12) rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hs := hc.1 (hcl .E00 0 h rfl); refine ⟨hs, ?_, ?_⟩ <;> rcases hs with h1 | h1 <;> [exact (Prod.mk.inj h1).1; exact (Prod.mk.inj h1).1; exact (Prod.mk.inj (Prod.mk.inj h1).2).1; exact (Prod.mk.inj (Prod.mk.inj h1).2).1]
  · have hs := hc.2.1 (hcl .E02 2 h rfl); refine ⟨hs, ?_, ?_⟩
    · rcases hs with h1 | h1 <;> [exact Or.inl (Prod.mk.inj h1).1; exact Or.inr (Prod.mk.inj h1).1]
    · rcases hs with h1 | h1 <;> [exact (Prod.mk.inj (Prod.mk.inj h1).2).1; exact (Prod.mk.inj (Prod.mk.inj h1).2).1]
  · have hs := hc.2.2.1 (hcl .E04 4 h rfl); exact ⟨hs, (Prod.mk.inj hs).1, (Prod.mk.inj (Prod.mk.inj hs).2).1⟩
  · have hs := hc.2.2.2.1 (hcl .E06 6 h rfl); refine ⟨hs, ?_, ?_⟩
    · rcases hs with h1 | h1 <;> [exact Or.inl (Prod.mk.inj h1).1; exact Or.inr (Prod.mk.inj h1).1]
    · rcases hs with h1 | h1 <;> [exact (Prod.mk.inj (Prod.mk.inj h1).2).1; exact (Prod.mk.inj (Prod.mk.inj h1).2).1]
  · have hs := hc.2.2.2.2.1 (hcl .E08 8 h rfl); exact ⟨hs, (Prod.mk.inj hs).1, (Prod.mk.inj (Prod.mk.inj hs).2).1⟩
  · have hs := hc.2.2.2.2.2 (hcl .E10 10 h rfl); refine ⟨hs, ?_, ?_⟩
    · rcases hs with h1 | h1 <;> [exact Or.inl (Prod.mk.inj h1).1; exact Or.inr (Prod.mk.inj h1).1]
    · rcases hs with h1 | h1 <;> [exact (Prod.mk.inj (Prod.mk.inj h1).2).1; exact (Prod.mk.inj (Prod.mk.inj h1).2).1]

private theorem coprime6_mod12_conservation {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n 6) :
    omegaGauss n + omegaEisen n + omegaZSqrt3 n = 2 * bigOmega5UP n + omegaCyclo12 n ∧ 2 * bigOmega5UP n ≤ omegaCyclo12 n := by
  have h2 : ¬ (2 ∣ n) := fun h => (by norm_num : ¬ 2 ∣ 1) (hcop ▸ Nat.dvd_gcd h (by norm_num))
  have h3 : ¬ (3 ∣ n) := fun h => (by norm_num : ¬ 3 ∣ 1) (hcop ▸ Nat.dvd_gcd h (by norm_num))
  have hcons := (full_mod12_omega_conservation n).2.1
  rw [eDepthExec_eq_zero_of_not_dvd hn (by norm_num) h2, eDepthExec_eq_zero_of_not_dvd hn (by norm_num) h3, add_zero, add_zero] at hcons
  have hle : 2 * bigOmega5UP n ≤ omegaCyclo12 n := by
    unfold omegaCyclo12 liftedBigOmega bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right _ ?_
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ ((mem_primeDivisorSupport_iff hn).mp hp).2)
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ ((mem_primeDivisorSupport_iff hn).mp hp).2)
    unfold ringSplitCount ringRamifIndex; simp only [hp2, hp3, or_self, ↓reduceIte]; split_ifs <;> norm_num
  exact ⟨hcons, hle⟩

/-- **100% Disjointness of Goldbach `R_1` from `R_2, R_3, CC` Across All 6 Rails + `R8.2-GUARD-MOD12`.** -/
theorem goldbach_full_mod12_R1_disjoint_and_r8_2_guard_mod12 {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (hq₁ : Nat.Prime q₁) (hp₁3 : 3 < p₁) (hq₁3 : 3 < q₁)
    (hp₂ : 1 ≤ p₂) (hq₂ : 1 ≤ q₂) (hcop_p₂ : Nat.Coprime p₂ 6) (hcop_q₂ : Nat.Coprime q₂ 6) :
    (omegaGauss (p₁ * q₁) + omegaEisen (p₁ * q₁) + omegaZSqrt3 (p₁ * q₁) - omegaCyclo12 (p₁ * q₁) = 4) ∧
    (Nat.Prime p₂ → bigOmega5UP q₂ = 2 →
      omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) - omegaCyclo12 (p₂ * q₂) = 6 ∧
      fullMod12Sig4 (p₁ * q₁) ≠ fullMod12Sig4 (p₂ * q₂)) ∧
    (Nat.Prime p₂ → 3 ≤ bigOmega5UP q₂ →
      8 ≤ omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) - omegaCyclo12 (p₂ * q₂) ∧
      fullMod12Sig4 (p₁ * q₁) ≠ fullMod12Sig4 (p₂ * q₂)) ∧
    (2 ≤ bigOmega5UP p₂ → 2 ≤ bigOmega5UP q₂ →
      8 ≤ omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) - omegaCyclo12 (p₂ * q₂) ∧
      8 ≤ omegaCyclo12 (p₂ * q₂) ∧ 16 ≤ omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) ∧
      fullMod12Sig4 (p₁ * q₁) ≠ fullMod12Sig4 (p₂ * q₂)) ∧
    ((-1 : ℤ) ^ omegaZSqrt3 (p₂ * q₂) = chi4Int ((p₂ * q₂ : ℕ) : ℤ) * chi3Int ((p₂ * q₂ : ℕ) : ℤ) ∧
      omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) - omegaCyclo12 (p₂ * q₂) = 2 * bigOmega5UP (p₂ * q₂)) := by
  have hc1 := coprime6_mod12_conservation (Nat.mul_pos hp₁.pos hq₁.pos) ((coprime6_of_prime_gt3 hp₁ hp₁3).mul_left (coprime6_of_prime_gt3 hq₁ hq₁3))
  have hc2 := coprime6_mod12_conservation (Nat.mul_pos hp₂ hq₂) (hcop_p₂.mul_left hcop_q₂)
  have hd1 : omegaGauss (p₁ * q₁) + omegaEisen (p₁ * q₁) + omegaZSqrt3 (p₁ * q₁) - omegaCyclo12 (p₁ * q₁) = 4 := by
    rw [hc1.1, bigOmega5UP_mul hp₁.pos hq₁.pos, bigOmega5UP_prime_eq_one_local hp₁, bigOmega5UP_prime_eq_one_local hq₁, Nat.add_sub_cancel]
  have hd2 : omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) - omegaCyclo12 (p₂ * q₂) = 2 * bigOmega5UP (p₂ * q₂) := by
    rw [hc2.1, Nat.add_sub_cancel]
  have hneq_of : ∀ k : ℕ, k ≠ 4 → omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) - omegaCyclo12 (p₂ * q₂) = k →
      fullMod12Sig4 (p₁ * q₁) ≠ fullMod12Sig4 (p₂ * q₂) := by
    intro k hk hdk heq; unfold fullMod12Sig4 at heq; simp only [Prod.mk.injEq] at heq; obtain ⟨hgi, hei, hsi, hci⟩ := heq
    have hsum : omegaGauss (p₁ * q₁) + omegaEisen (p₁ * q₁) + omegaZSqrt3 (p₁ * q₁) - omegaCyclo12 (p₁ * q₁) =
        omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) - omegaCyclo12 (p₂ * q₂) := by rw [hgi, hei, hsi, hci]
    rw [hd1, hdk] at hsum; exact hk hsum.symm
  refine ⟨hd1, ?_, ?_, ?_, r8_2_guard_mod12_chi12_parity_lock (Nat.mul_pos hp₂ hq₂) (hcop_p₂.mul_left hcop_q₂), hd2⟩
  · intro hp₂_pr hq₂_bo
    have h6 : omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) - omegaCyclo12 (p₂ * q₂) = 6 := by
      rw [hd2, bigOmega5UP_mul hp₂ hq₂, bigOmega5UP_prime_eq_one_local hp₂_pr, hq₂_bo]
    exact ⟨h6, hneq_of 6 (by norm_num) h6⟩
  · intro hp₂_pr hq₂_bo
    have h8 : 8 ≤ omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) - omegaCyclo12 (p₂ * q₂) := by
      rw [hd2, bigOmega5UP_mul hp₂ hq₂, bigOmega5UP_prime_eq_one_local hp₂_pr]; linarith
    exact ⟨h8, hneq_of _ (by linarith) rfl⟩
  · intro hp₂_bo hq₂_bo
    have hbo2 : 4 ≤ bigOmega5UP (p₂ * q₂) := by rw [bigOmega5UP_mul hp₂ hq₂]; linarith
    have h8 : 8 ≤ omegaGauss (p₂ * q₂) + omegaEisen (p₂ * q₂) + omegaZSqrt3 (p₂ * q₂) - omegaCyclo12 (p₂ * q₂) := by rw [hd2]; linarith
    exact ⟨h8, le_trans (by linarith) hc2.2, by rw [hc2.1]; linarith, hneq_of _ (by linarith) rfl⟩

/-- **Constructive `no_cube_on_one_mod_three` (`0` forbidden/ratchet tokens).** -/
theorem no_cube_on_one_mod_three {E p : ℕ} (hE : E % 3 = 1) : E ≠ p * (p + 1) := by
  intro he; rw [he, Nat.mul_mod, Nat.add_mod] at hE; have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
  match hr : p % 3 with | 0 | 1 | 2 => rw [hr] at hE; norm_num at hE | _ + 3 => rw [hr] at hlt; linarith

private theorem classify5Tuple_eq_SQA_imp (I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple)
    (h : classify5Tuple I = .SQ_A) : I.k = 0 ∧ I.j = 1 ∧ I.ell = 0 ∧ I.B = 1 := by
  unfold classify5Tuple at h; split_ifs at h; simp_all [Bool.and_eq_true, beq_iff_eq]

private theorem exactSpeciesOf_eq_SQA_imp_sq (n : ℕ) (hsqa : exactSpeciesOf n = .SQ_A) : ∃ T : ℕ, n = T * T := by
  cases hn : n with
  | zero =>
      have hemp : primeSupportFinset 0 = ∅ := by ext p; change p ∈ primeDivisorSupport 0 ↔ _; simp [primeDivisorSupport]
      have h0 : exactSpeciesOf 0 = .UNIT := by unfold exactSpeciesOf classify5Tuple indexedRSC5Of; rw [hemp]; simp
      rw [hn, h0] at hsqa; cases hsqa
  | succ m =>
      have hn1 : 1 ≤ m + 1 := Nat.succ_pos m; set C := canonicalRSCOf hn1
      have hI := classify5Tuple_eq_SQA_imp (indexedRSC5Of (m + 1)) (hn ▸ hsqa)
      have hS_pr : ∀ p ∈ primeSupportFinset (m + 1), 2 ≤ p := fun p hp => ((mem_primeDivisorSupport_iff hn1).mp hp).1.two_le
      have hR1 : C.R = 1 := (prod_pow_eq_one_iff_sum_eq_zero _ (fun p => linExp (eDepthExec (m + 1) p)) hS_pr).mpr hI.1
      have hC1 : C.C = 1 := (prod_pow_eq_one_iff_sum_eq_zero _ (fun p => cbExp (eDepthExec (m + 1) p)) hS_pr).mpr hI.2.2.1
      exact ⟨C.S, by have he := C.h_eq; rw [hR1, hC1, one_mul, one_pow, mul_one, sq] at he; exact he.symm⟩

/-- **`E04`/`E10` `8/8` Square Extinction, `SQ_A = 0` (`R_2` Forces `.P_B` & Squarefree), & Zero Cubes.** -/
theorem e04_e10_zero_sqa_and_no_cube {E : ℕ} (hEven : 2 ∣ E)
    (hRail : classifyEvenMod12 E = .E04 ∨ classifyEvenMod12 E = .E10) :
    E % 6 = 4 ∧ E % 3 = 1 ∧ mod30WheelSquareImmunityTier E = 8 ∧ (∀ p : ℕ, E ≠ p * (p + 1)) ∧
    (∀ a T : ℕ, a ≤ E → a % 2 = 1 → a % 3 ≠ 0 → (E - a) % 3 ≠ 0 →
      a ≠ T * T ∧ E - a ≠ T * T ∧ exactSpeciesOf a ≠ .SQ_A ∧ exactSpeciesOf (E - a) ≠ .SQ_A) ∧
    (∀ M r : ℕ, E = 2 * M → r ≤ M → (M - r) % 2 = 1 → (M - r) % 3 ≠ 0 → (M + r) % 3 ≠ 0 →
      bigOmega5UP (M + r) = 2 → exactSpeciesOf (M + r) = .P_B ∧ Squarefree (M + r)) := by
  have h140 := mod12_E4_E10_exact_eight_of_eight_square_extinction hEven hRail
  have hE3 : E % 3 = 1 := by rw [(Nat.mod_mod_of_dvd E ⟨2, rfl⟩).symm, h140.1]
  refine ⟨h140.1, hE3, h140.2.1, fun p => no_cube_on_one_mod_three hE3, ?_, ?_⟩
  · intro a T haE ha2 ha3 hu3; have hns := h140.2.2.2.2 a T haE ha2 ha3 hu3
    refine ⟨hns.1, hns.2, fun hsqa => ?_, fun hsqa => ?_⟩
    · obtain ⟨T', hT'⟩ := exactSpeciesOf_eq_SQA_imp_sq a hsqa; exact (h140.2.2.2.2 a T' haE ha2 ha3 hu3).1 hT'
    · obtain ⟨T', hT'⟩ := exactSpeciesOf_eq_SQA_imp_sq (E - a) hsqa; exact (h140.2.2.2.2 a T' haE ha2 ha3 hu3).2 hT'
  · intro M r hEM hrM hoddL h3L h3U hbo2; subst hEM
    have haE : M - r ≤ 2 * M := le_trans (Nat.sub_le M r) (by linarith)
    have hdiff : 2 * M - (M - r) = M + r := by zify [hrM, haE]; ring
    have hoddU : (M + r) % 2 = 1 := by rw [show M + r = (M - r) + 2 * r by zify [hrM]; ring, Nat.add_mul_mod_self_left, hoddL]
    have hMr1 : 1 ≤ M + r := by cases h0 : M + r with | zero => rw [h0] at hoddU; norm_num at hoddU | succ _ => exact Nat.succ_pos _
    have hns_sqa : exactSpeciesOf (M + r) ≠ .SQ_A := fun hsqa => by
      obtain ⟨T', hT'⟩ := exactSpeciesOf_eq_SQA_imp_sq (M + r) hsqa
      have h140_a := (h140.2.2.2.2 (M - r) T' haE hoddL h3L (hdiff ▸ h3U)).2; rw [hdiff] at h140_a; exact h140_a hT'
    set I := indexedRSC5Of (M + r); have hcons := indexedRSC5_omega_and_bigOmega_conservation hMr1; dsimp only at hcons
    change I.s ≤ I.j ∧ I.s ≤ I.ell ∧ I.j0 = I.j - I.s ∧ I.c0 = I.ell - I.s ∧ _ ∧ _ ∧ I.k + 2 * I.B + 3 * I.ell = bigOmega5UP (M + r) at hcons
    have hell0 : I.ell = 0 := by cases he : I.ell with | zero => rfl | succ _ => rw [he] at hcons; linarith
    have hj_le_B : I.j ≤ I.B := by
      change (∑ p ∈ primeSupportFinset (M + r), sqInd (eDepthExec (M + r) p)) ≤ ∑ p ∈ primeSupportFinset (M + r), sqExp (eDepthExec (M + r) p)
      exact Finset.sum_le_sum fun p _ => (sqInd_le_sqExp_and_zero_iff _).1
    have hj0_iff_B0 : I.j = 0 ↔ I.B = 0 := by
      change (∑ p ∈ primeSupportFinset (M + r), sqInd (eDepthExec (M + r) p)) = 0 ↔
        (∑ p ∈ primeSupportFinset (M + r), sqExp (eDepthExec (M + r) p)) = 0
      rw [Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]; exact forall₂_congr fun p _ => (sqInd_le_sqExp_and_zero_iff _).2
    have hB0 : I.B = 0 := by
      cases hB : I.B with
      | zero => rfl
      | succ b => cases b with
        | zero =>
            have hk0 : I.k = 0 := by rw [hB, hell0, hbo2] at hcons; linarith
            have hj1 : I.j = 1 := by
              cases hj : I.j with
              | zero => exact False.elim (by rw [hj0_iff_B0.mp hj] at hB; cases hB)
              | succ j' => cases j' with | zero => rfl | succ _ => rw [hj, hB] at hj_le_B; linarith
            exfalso; apply hns_sqa; unfold exactSpeciesOf classify5Tuple; change classify5Tuple I = .SQ_A
            unfold classify5Tuple; simp [hk0, hj1, hell0, hB]
        | succ _ => rw [hB] at hcons; linarith
    have hk2 : I.k = 2 := by rw [hB0, hell0, hbo2] at hcons; linarith
    have hj0 : I.j = 0 := Nat.eq_zero_of_le_zero (hB0 ▸ hj_le_B)
    have hPB : exactSpeciesOf (M + r) = .P_B := by
      unfold exactSpeciesOf classify5Tuple; change classify5Tuple I = .P_B; unfold classify5Tuple; simp [hk2, hj0, hell0]
    have hrsc := rsc_three_channel_reflection_and_squarefree_iff hrM hMr1
    exact ⟨hPB, hrsc.2.2.2.1.mp (hrsc.2.2.2.2.1.mpr ⟨hB0, hell0⟩)⟩

/-- **`+2` `R5-GUARD-GB1` vs `+6` Retention.** -/
theorem r5_guard_gb1_vs_plus6_retention {E p : ℕ} (hRail : classifyEvenMod12 E = .E02 ∨ classifyEvenMod12 E = .E08)
    (hp3 : 3 < p) (hEp3 : 3 < E - p) (hp_pr : Nat.Prime p) (hEp_pr : Nat.Prime (E - p)) :
    (3 ∣ (E + 2 - p) ∧ ¬ Nat.Prime (E + 2 - p)) ∧
    ((E + 6) % 6 = E % 6 ∧ (E + 6) % 3 = E % 3 ∧ (3 ∣ (E + 6 - p) ↔ 3 ∣ (E - p)) ∧
      ¬ (2 ∣ (E + 6 - p)) ∧ ¬ (3 ∣ (E + 6 - p))) := by
  have hpE : p ≤ E := Nat.le_of_not_lt fun h => by rw [Nat.sub_eq_zero_of_le (le_of_lt h)] at hEp3; linarith
  have hg := r5_guard_gb1_mod3_rail_flip_blocking hRail hp3 hEp3 hp_pr hEp_pr
  have h6 := plus6_same_rail_mod3_retention E p; have hr6 := plus6_goldbach_pair_roughness_retention hEp3 hEp_pr
  exact ⟨⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2⟩, ⟨h6.1, h6.2.1, (h6.2.2 hpE).2, hr6.1, hr6.2⟩⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge