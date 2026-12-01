module

public import Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
public import Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3
public import Operations.OMC.NativeOmegaV4_OSPBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreR11Mod12DualRingExclusionBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (chi4Int)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (primeDivisorSupport eDepthExec eDepthExec_spec eDepthExec_mul mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (cbExp linExp sqExp sqInd sharedInd)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple indexedRSC5Of canonicalRSCOf indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 classify5Tuple exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor (bigOmega5UP bigOmega5UP_mul)
open ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge (rough_lower_bound_pow_bigOmega)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge (QuadBiquadRing ringSplitCount ringRamifIndex liftedBigOmega omegaGauss omegaEisen omegaZSqrt3 omegaCyclo12 chi3Int full_mod12_omega_conservation r8_2_guard_mod12_chi12_parity_lock liftedSpeciesOf channel_invariance_exact_six_transitions)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3 (isRoughZ fourthRootCarrier sqCutoffPrimeBand)

/-!
# Legendre `R11` Mod-12 Dual-Ring Exclusion, `EvenΩ` Parity Flip & Guardrails (`LAW-4`)
Pure discrete `ℕ / ℤ` bridge (zero continuous/analytic imports, zero RH imports, constructive).
-/

-- SECTION 1: CORE OBSERVABLES & ADDITIVE / MOD-12 HELPERS
def deltaJoint (n : ℕ) : ℕ := omegaGauss n + omegaEisen n - 2 * bigOmega5UP n
def fullMod12Signature (n : ℕ) : ℕ × ℕ × ℕ × ℕ := (omegaGauss n, omegaEisen n, omegaZSqrt3 n, omegaCyclo12 n)
def twoDParities (n : ℕ) : ℤ × ℤ × ℤ × ℤ := ((-1 : ℤ) ^ omegaGauss n, (-1 : ℤ) ^ omegaEisen n, (-1 : ℤ) ^ omegaZSqrt3 n, (-1 : ℤ) ^ omegaCyclo12 n)
private theorem eDepthExec_eq_zero_of_not_dvd {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (hnd : ¬ (p ∣ n)) : eDepthExec n p = 0 := by
  have hd := (eDepthExec_spec hn hp).1; cases he : eDepthExec n p with
  | zero => rfl | succ k => rw [he] at hd; exact False.elim (hnd (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hd))
private theorem eDepthExec_self_prime {p : ℕ} (hp : Nat.Prime p) : eDepthExec p p = 1 := by
  obtain ⟨hd, hnot⟩ := eDepthExec_spec hp.pos hp.two_le; apply le_antisymm
  · by_contra hgt; have hle := Nat.le_of_dvd hp.pos (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd); have := hp.two_le; nlinarith
  · by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot (dvd_refl p)
private theorem primeSupportFinset_prime {p : ℕ} (hp : Nat.Prime p) : primeSupportFinset p = {p} := by
  ext q; unfold primeSupportFinset; rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]
  exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2, fun h => by rw [h]; exact ⟨hp, dvd_refl p⟩⟩
private theorem bigOmega5UP_prime_one {p : ℕ} (hp : Nat.Prime p) : bigOmega5UP p = 1 := by
  unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  change ∑ q ∈ primeSupportFinset p, eDepthExec p q = 1; rw [primeSupportFinset_prime hp, Finset.sum_singleton, eDepthExec_self_prime hp]
private theorem bigOmega5UP_eq_one_imp_prime {n : ℕ} (hn : 2 ≤ n) (hb : bigOmega5UP n = 1) : Nat.Prime n := by
  by_contra hnc; set p := n.minFac; have hp := Nat.minFac_prime (by linarith : n ≠ 1); have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hq1 : 1 ≤ n / p := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; linarith
  have hq2 : 2 ≤ n / p := Nat.succ_le_of_lt (lt_of_le_of_ne hq1 fun h1 => hnc (by rw [← hmul, ← h1, mul_one]; exact hp))
  have hq_pr := Nat.minFac_prime (by linarith : n / p ≠ 1)
  have he1 : 1 ≤ eDepthExec (n / p) (n / p).minFac := by
    by_contra h0; have hnot := (eDepthExec_spec hq1 hq_pr.two_le).2; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot (Nat.minFac_dvd _)
  have hq_min : 1 ≤ bigOmega5UP (n / p) := by
    unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
    exact le_trans he1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ((mem_primeDivisorSupport_iff hq1).mpr ⟨hq_pr, Nat.minFac_dvd _⟩))
  have hadd := bigOmega5UP_mul hp.pos hq1; rw [hmul, bigOmega5UP_prime_one hp] at hadd; linarith
theorem liftedBigOmega_mul (R : QuadBiquadRing) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    liftedBigOmega R (m * n) = liftedBigOmega R m + liftedBigOmega R n := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn; unfold liftedBigOmega primeSupportFinset
  have hsub : ∀ k : ℕ, 1 ≤ k → (∀ p ∈ primeDivisorSupport k, p ∣ m * n) →
      (∑ p ∈ primeDivisorSupport (m * n), ringSplitCount R p * ringRamifIndex R p * eDepthExec k p) =
        ∑ p ∈ primeDivisorSupport k, ringSplitCount R p * ringRamifIndex R p * eDepthExec k p := fun k hk hdiv => by
    symm; refine Finset.sum_subset (fun p hp => (mem_primeDivisorSupport_iff hmn).mpr ⟨((mem_primeDivisorSupport_iff hk).mp hp).1, hdiv p hp⟩)
      fun p hp_mn hp_not => by have hpr := ((mem_primeDivisorSupport_iff hmn).mp hp_mn).1; rw [eDepthExec_eq_zero_of_not_dvd hk hpr.two_le fun hd => hp_not ((mem_primeDivisorSupport_iff hk).mpr ⟨hpr, hd⟩), mul_zero]
  rw [Finset.sum_congr rfl (fun p hp => by rw [eDepthExec_mul hm hn ((mem_primeDivisorSupport_iff hmn).mp hp).1, Nat.mul_add]),
    Finset.sum_add_distrib, hsub m hm (fun p hp => dvd_mul_of_dvd_left ((mem_primeDivisorSupport_iff hm).mp hp).2 n),
    hsub n hn (fun p hp => dvd_mul_of_dvd_right ((mem_primeDivisorSupport_iff hn).mp hp).2 m)]
private theorem liftedBigOmega_prime (R : QuadBiquadRing) {p : ℕ} (hp : Nat.Prime p) : liftedBigOmega R p = ringSplitCount R p * ringRamifIndex R p := by
  unfold liftedBigOmega; rw [primeSupportFinset_prime hp, Finset.sum_singleton, eDepthExec_self_prime hp, mul_one]
private theorem fullMod12Signature_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    fullMod12Signature (m * n) = ((fullMod12Signature m).1 + (fullMod12Signature n).1, (fullMod12Signature m).2.1 + (fullMod12Signature n).2.1,
       (fullMod12Signature m).2.2.1 + (fullMod12Signature n).2.2.1, (fullMod12Signature m).2.2.2 + (fullMod12Signature n).2.2.2) := by
  unfold fullMod12Signature; simp only [show omegaGauss (m * n) = omegaGauss m + omegaGauss n from liftedBigOmega_mul .gaussZ hm hn,
    show omegaEisen (m * n) = omegaEisen m + omegaEisen n from liftedBigOmega_mul .eisenZ hm hn,
    show omegaZSqrt3 (m * n) = omegaZSqrt3 m + omegaZSqrt3 n from liftedBigOmega_mul .sqrt3Z hm hn,
    show omegaCyclo12 (m * n) = omegaCyclo12 m + omegaCyclo12 n from liftedBigOmega_mul .cyclo12Z hm hn]
private theorem mod12_projects_mod2_mod3_mod4 (n : ℕ) : n % 2 = (n % 12) % 2 ∧ n % 3 = (n % 12) % 3 ∧ n % 4 = (n % 12) % 4 :=
  ⟨by conv_lhs => rw [← Nat.div_add_mod n 12, show 12 * (n / 12) + n % 12 = n % 12 + (6 * (n / 12)) * 2 by ring, Nat.add_mul_mod_self_right],
   by conv_lhs => rw [← Nat.div_add_mod n 12, show 12 * (n / 12) + n % 12 = n % 12 + (4 * (n / 12)) * 3 by ring, Nat.add_mul_mod_self_right],
   by conv_lhs => rw [← Nat.div_add_mod n 12, show 12 * (n / 12) + n % 12 = n % 12 + (3 * (n / 12)) * 4 by ring, Nat.add_mul_mod_self_right]⟩
private theorem coprime6_not_dvd23 {n : ℕ} (hcop : Nat.Coprime n 6) : ¬ (2 ∣ n) ∧ ¬ (3 ∣ n) :=
  ⟨fun h2 => Nat.not_coprime_of_dvd_of_dvd (by norm_num) h2 (by norm_num) hcop, fun h3 => Nat.not_coprime_of_dvd_of_dvd (by norm_num) h3 (by norm_num) hcop⟩
private theorem coprime6_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : Nat.Coprime b 6) : Nat.Coprime a 6 :=
  Nat.coprime_of_dvd' fun _d hd hda hd6 => (Nat.not_coprime_of_dvd_of_dvd hd.one_lt (dvd_trans hda hab) hd6 hb).elim
private theorem pos_of_coprime6 {n : ℕ} (hcop : Nat.Coprime n 6) : 1 ≤ n := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hcop; norm_num at hcop
private theorem coprime6_of_mod12_unitRail {n : ℕ} (hr : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11) : 1 ≤ n ∧ Nat.Coprime n 6 := by
  have hn1 : 1 ≤ n := by by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; subst hz; rcases hr with h | h | h | h <;> norm_num at h
  obtain ⟨hm2, hm3, _⟩ := mod12_projects_mod2_mod3_mod4 n
  have hnd2 : ¬ (2 ∣ n) := fun h => by have h0 := Nat.mod_eq_zero_of_dvd h; rw [hm2] at h0; rcases hr with h' | h' | h' | h' <;> rw [h'] at h0 <;> norm_num at h0
  have hnd3 : ¬ (3 ∣ n) := fun h => by have h0 := Nat.mod_eq_zero_of_dvd h; rw [hm3] at h0; rcases hr with h' | h' | h' | h' <;> rw [h'] at h0 <;> norm_num at h0
  refine ⟨hn1, Nat.coprime_iff_gcd_eq_one.mpr ?_⟩; by_contra hne1
  have hgp := Nat.minFac_prime hne1; have hgn := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left n 6)
  rcases hgp.dvd_mul.mp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right n 6) : (n.gcd 6).minFac ∣ 2 * 3) with h2 | h3
  · exact hnd2 ((Nat.prime_dvd_prime_iff_eq hgp (by norm_num)).mp h2 ▸ hgn)
  · exact hnd3 ((Nat.prime_dvd_prime_iff_eq hgp (by norm_num)).mp h3 ▸ hgn)
private theorem coprime6_prime_mod12_cases {p : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p 6) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  obtain ⟨hnd2, hnd3⟩ := coprime6_not_dvd23 hcop
  have hp5 : 5 ≤ p := by
    by_contra hlt; have hle4 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt); rcases eq_or_lt_of_le hp.two_le with h | h; · exact hnd2 ⟨1, by rw [← h]⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact hnd3 ⟨1, by rw [← h]⟩
    exact (by norm_num : ¬ Nat.Prime 4) (le_antisymm hle4 (Nat.succ_le_of_lt h) ▸ hp)
  have hrails := Topologies.PrimeModularSignatures.prime_mod_twelve_mem_unitRails hp hp5
  unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hrails; simpa only [Finset.mem_insert, Finset.mem_singleton] using hrails
private theorem semiprime_factorization {n : ℕ} (hn2 : 2 ≤ n) (hbo : bigOmega5UP n = 2) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ n = p * q := by
  set p := n.minFac; set q := n / p; have hp := Nat.minFac_prime (by linarith : n ≠ 1); have hmul : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; linarith
  have hbo_q : bigOmega5UP q = 1 := by have ha := bigOmega5UP_mul hp.pos hq1; rw [hmul, bigOmega5UP_prime_one hp] at ha; linarith
  have hq2 : 2 ≤ q := by
    by_contra hlt; have hq_eq1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hq1
    have hemp : primeDivisorSupport 1 = ∅ := by ext r; rw [mem_primeDivisorSupport_iff le_rfl]; simp only [Finset.notMem_empty, iff_false, not_and]; exact fun hr hd => hr.not_dvd_one hd
    rw [hq_eq1] at hbo_q; change ∑ r ∈ primeDivisorSupport 1, eDepthExec 1 r = 1 at hbo_q; rw [hemp, Finset.sum_empty] at hbo_q; norm_num at hbo_q
  have hq := bigOmega5UP_eq_one_imp_prime hq2 hbo_q; exact ⟨p, q, hp, hq, Nat.minFac_le_of_dvd hq.two_le ⟨p, by rw [mul_comm, hmul]⟩, hmul.symm⟩

-- SECTION 2: `deltaJoint`, `R11` SEMIPRIME DECOMPOSITION & `r11_zero_jump_excludes_semiprimes`
theorem two_mul_bigOmega_le_omegaGauss_add_eisen (n : ℕ) : 2 * bigOmega5UP n ≤ omegaGauss n + omegaEisen n := by
  unfold omegaGauss omegaEisen liftedBigOmega bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  change 2 * ∑ p ∈ primeSupportFinset n, eDepthExec n p ≤ (∑ p ∈ primeSupportFinset n, _) + (∑ p ∈ primeSupportFinset n, _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun p _ => ?_
  have hge : 2 ≤ ringSplitCount .gaussZ p * ringRamifIndex .gaussZ p + ringSplitCount .eisenZ p * ringRamifIndex .eisenZ p := by unfold ringSplitCount ringRamifIndex; split_ifs <;> norm_num
  linarith [Nat.mul_le_mul_right (eDepthExec n p) hge]
theorem deltaJoint_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : deltaJoint (m * n) = deltaJoint m + deltaJoint n := by
  have hm_le := two_mul_bigOmega_le_omegaGauss_add_eisen m; have hn_le := two_mul_bigOmega_le_omegaGauss_add_eisen n
  have hmn_le := two_mul_bigOmega_le_omegaGauss_add_eisen (m * n); unfold deltaJoint at hm_le hn_le hmn_le ⊢
  have hg := liftedBigOmega_mul .gaussZ hm hn; have he := liftedBigOmega_mul .eisenZ hm hn; have hb := bigOmega5UP_mul hm hn
  change omegaGauss (m * n) = omegaGauss m + omegaGauss n at hg; change omegaEisen (m * n) = omegaEisen m + omegaEisen n at he
  linarith [Nat.sub_add_cancel hm_le, Nat.sub_add_cancel hn_le, Nat.sub_add_cancel hmn_le]
theorem coprime6_prime_fullMod12Signature {p : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p 6) :
    (p % 12 = 1 → fullMod12Signature p = (2, 2, 2, 4) ∧ deltaJoint p = 2) ∧ (p % 12 = 5 → fullMod12Signature p = (2, 1, 1, 2) ∧ deltaJoint p = 1) ∧
    (p % 12 = 7 → fullMod12Signature p = (1, 2, 1, 2) ∧ deltaJoint p = 1) ∧ (p % 12 = 11 → fullMod12Signature p = (1, 1, 2, 2) ∧ deltaJoint p = 0) := by
  obtain ⟨hnd2, hnd3⟩ := coprime6_not_dvd23 hcop; have hp2 : p ≠ 2 := fun h => hnd2 ⟨1, by rw [h]⟩; have hp3 : p ≠ 3 := fun h => hnd3 ⟨1, by rw [h]⟩
  obtain ⟨_, hm3, hm4⟩ := mod12_projects_mod2_mod3_mod4 p; have hg := liftedBigOmega_prime .gaussZ hp; have he := liftedBigOmega_prime .eisenZ hp
  have hz := liftedBigOmega_prime .sqrt3Z hp; have hc := liftedBigOmega_prime .cyclo12Z hp
  change omegaGauss p = _ at hg; change omegaEisen p = _ at he; change omegaZSqrt3 p = _ at hz; change omegaCyclo12 p = _ at hc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [fullMod12Signature, deltaJoint, hg, he, hz, hc, bigOmega5UP_prime_one hp, ringSplitCount, ringRamifIndex, hp2, hp3, hm3, hm4, h]
private theorem r11_pair_witness {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) (hq12 : q % 12 = 1 ∨ q % 12 = 5 ∨ q % 12 = 7 ∨ q % 12 = 11) :
    (((p % 12 = 5 ∧ q % 12 = 7) ∨ (p % 12 = 7 ∧ q % 12 = 5)) → (p * q) % 12 = 11 ∧ fullMod12Signature (p * q) = (3, 3, 2, 4) ∧ deltaJoint (p * q) = 2) ∧
    (((p % 12 = 1 ∧ q % 12 = 11) ∨ (p % 12 = 11 ∧ q % 12 = 1)) → (p * q) % 12 = 11 ∧ fullMod12Signature (p * q) = (3, 3, 4, 6) ∧ deltaJoint (p * q) = 2) := by
  have hsp := coprime6_prime_fullMod12Signature hp (coprime6_of_mod12_unitRail hp12).2; have hsq := coprime6_prime_fullMod12Signature hq (coprime6_of_mod12_unitRail hq12).2
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨by rw [Nat.mul_mod, h1, h2], ?_, ?_⟩
  · rw [fullMod12Signature_mul hp.pos hq.pos, (hsp.2.1 h1).1, (hsq.2.2.1 h2).1]; rfl
  · rw [deltaJoint_mul hp.pos hq.pos, (hsp.2.1 h1).2, (hsq.2.2.1 h2).2]
  · rw [fullMod12Signature_mul hp.pos hq.pos, (hsp.2.2.1 h1).1, (hsq.2.1 h2).1]; rfl
  · rw [deltaJoint_mul hp.pos hq.pos, (hsp.2.2.1 h1).2, (hsq.2.1 h2).2]
  · rw [fullMod12Signature_mul hp.pos hq.pos, (hsp.1 h1).1, (hsq.2.2.2 h2).1]; rfl
  · rw [deltaJoint_mul hp.pos hq.pos, (hsp.1 h1).2, (hsq.2.2.2 h2).2]
  · rw [fullMod12Signature_mul hp.pos hq.pos, (hsp.2.2.2 h1).1, (hsq.1 h2).1]; rfl
  · rw [deltaJoint_mul hp.pos hq.pos, (hsp.2.2.2 h1).2, (hsq.1 h2).2]
theorem r11_semiprime_decomposition {n : ℕ} (hbo : bigOmega5UP n = 2) (h11 : n % 12 = 11) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ Nat.Coprime p 6 ∧ Nat.Coprime q 6 ∧ n = p * q ∧
      (((p % 12 = 5 ∧ q % 12 = 7) ∨ (p % 12 = 7 ∧ q % 12 = 5)) ∧ fullMod12Signature n = (3, 3, 2, 4) ∨
       ((p % 12 = 1 ∧ q % 12 = 11) ∨ (p % 12 = 11 ∧ q % 12 = 1)) ∧ fullMod12Signature n = (3, 3, 4, 6)) ∧
      deltaJoint n = 2 ∧ omegaGauss n = 3 ∧ omegaEisen n = 3 := by
  have h12 := coprime6_of_mod12_unitRail (Or.inr (Or.inr (Or.inr h11)))
  have hcop := h12.2
  have hn2 : 2 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_ne h12.1 fun h1 => by rw [← h1] at h11; norm_num at h11)
  obtain ⟨p, q, hp, hq, hpleq, hnpq⟩ := semiprime_factorization hn2 hbo
  have hcop_p := coprime6_of_dvd ⟨q, hnpq⟩ hcop; have hcop_q := coprime6_of_dvd ⟨p, by rw [mul_comm, ← hnpq]⟩ hcop
  have hmod : ((p % 12) * (q % 12)) % 12 = 11 := by rw [← Nat.mul_mod, ← hnpq, h11]
  have hsp := coprime6_prime_mod12_cases hp hcop_p; have hsq := coprime6_prime_mod12_cases hq hcop_q; have hpw := r11_pair_witness hp hq hsp hsq
  have hvalid : ((p % 12 = 5 ∧ q % 12 = 7) ∨ (p % 12 = 7 ∧ q % 12 = 5)) ∨ ((p % 12 = 1 ∧ q % 12 = 11) ∨ (p % 12 = 11 ∧ q % 12 = 1)) := by
    rcases hsp with hp1 | hp5 | hp7 | hp11 <;> rcases hsq with hq1 | hq5 | hq7 | hq11
    all_goals first | exact Or.inl (Or.inl ⟨hp5, hq7⟩) | exact Or.inl (Or.inr ⟨hp7, hq5⟩) | exact Or.inr (Or.inl ⟨hp1, hq11⟩) | exact Or.inr (Or.inr ⟨hp11, hq1⟩) |
      ((try rw [hp1] at hmod); (try rw [hp5] at hmod); (try rw [hp7] at hmod); (try rw [hp11] at hmod); (try rw [hq1] at hmod); (try rw [hq5] at hmod); (try rw [hq7] at hmod); (try rw [hq11] at hmod); norm_num at hmod)
  rcases hvalid with h57 | h111
  · obtain ⟨_, hf, hd⟩ := hpw.1 h57; have hge := hf; unfold fullMod12Signature at hge; simp only [Prod.mk.injEq] at hge
    exact ⟨p, q, hp, hq, lt_of_le_of_ne hpleq (fun h => by subst h; rcases h57 with ⟨a, b⟩ | ⟨a, b⟩ <;> [rw [a] at b; rw [a] at b] <;> norm_num at b),
      hcop_p, hcop_q, hnpq, Or.inl ⟨h57, hnpq.symm ▸ hf⟩, hnpq.symm ▸ hd, hnpq.symm ▸ hge.1, hnpq.symm ▸ hge.2.1⟩
  · obtain ⟨_, hf, hd⟩ := hpw.2 h111; have hge := hf; unfold fullMod12Signature at hge; simp only [Prod.mk.injEq] at hge
    exact ⟨p, q, hp, hq, lt_of_le_of_ne hpleq (fun h => by subst h; rcases h111 with ⟨a, b⟩ | ⟨a, b⟩ <;> [rw [a] at b; rw [a] at b] <;> norm_num at b),
      hcop_p, hcop_q, hnpq, Or.inr ⟨h111, hnpq.symm ▸ hf⟩, hnpq.symm ▸ hd, hnpq.symm ▸ hge.1, hnpq.symm ▸ hge.2.1⟩
/-- **Flagship 1 (`r11_zero_jump_excludes_semiprimes`):** No `R11` semiprime has `Δ_joint = 0`. -/
theorem r11_zero_jump_excludes_semiprimes {n : ℕ} (hbo : bigOmega5UP n = 2) : ¬ (n % 12 = 11 ∧ deltaJoint n = 0) := by
  rintro ⟨h11, h0⟩; obtain ⟨_, _, _, _, _, _, _, _, _, hd, _, _⟩ := r11_semiprime_decomposition hbo h11; linarith

-- SECTION 3: `R11` EXCLUDES SQUARES, `SQ_A`, `SQ_B`, `SQ_SQ`, AND `B > 0` AT `Ω = 2`
theorem no_square_on_r11 {n : ℕ} (h11 : n % 12 = 11) : ¬ ∃ m : ℕ, n = m * m := by
  rintro ⟨m, rfl⟩; have hm4 : (m * m) % 4 = 3 := by rw [(mod12_projects_mod2_mod3_mod4 (m * m)).2.2, h11]
  have hlt : m % 4 < 4 := Nat.mod_lt m (by norm_num); rw [Nat.mul_mod] at hm4
  match hr : m % 4 with | 0 => rw [hr] at hm4; norm_num at hm4 | 1 => rw [hr] at hm4; norm_num at hm4 | 2 => rw [hr] at hm4; norm_num at hm4 | 3 => rw [hr] at hm4; norm_num at hm4 | _ + 4 => rw [hr] at hlt; linarith
private theorem forces_odd_exponent_source_of_non_square {n : ℕ} (hn1 : 1 ≤ n) (hnsq : ¬ ∃ m : ℕ, n = m * m) : 1 ≤ (indexedRSC5Of n).k + (indexedRSC5Of n).ell := by
  by_contra h0; obtain ⟨hk0, hell0⟩ := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0); set c := canonicalRSCOf hn1
  change (∑ p ∈ primeSupportFinset n, linExp (eDepthExec n p)) = 0 at hk0; change (∑ p ∈ primeSupportFinset n, cbExp (eDepthExec n p)) = 0 at hell0
  have hcR : c.R = 1 := by change (∏ p ∈ primeSupportFinset n, p ^ linExp (eDepthExec n p)) = 1; exact Finset.prod_eq_one fun p hp => by rw [Finset.sum_eq_zero_iff.mp hk0 p hp, pow_zero]
  have hcC : c.C = 1 := by change (∏ p ∈ primeSupportFinset n, p ^ cbExp (eDepthExec n p)) = 1; exact Finset.prod_eq_one fun p hp => by rw [Finset.sum_eq_zero_iff.mp hell0 p hp, pow_zero]
  have heq := c.h_eq; rw [hcR, hcC, one_mul, one_pow, mul_one, pow_two] at heq; exact hnsq ⟨c.S, heq.symm⟩
theorem r11_forces_odd_exponent_source {n : ℕ} (h11 : n % 12 = 11) : 1 ≤ (indexedRSC5Of n).k + (indexedRSC5Of n).ell :=
  forces_odd_exponent_source_of_non_square (coprime6_of_mod12_unitRail (Or.inr (Or.inr (Or.inr h11)))).1 (no_square_on_r11 h11)
/-- **Flagship 2 (`r11_excludes_sqA_sqB_sqSQ`):** `R11` excludes `SQ_A`, `SQ_B`, `SQ_SQ`, and `UNIT`. -/
theorem r11_excludes_sqA_sqB_sqSQ {n : ℕ} (h11 : n % 12 = 11) :
    exactSpeciesOf n ≠ .SQ_A ∧ exactSpeciesOf n ≠ .SQ_B ∧ exactSpeciesOf n ≠ .SQ_SQ ∧ exactSpeciesOf n ≠ .UNIT := by
  have hke := r11_forces_odd_exponent_source h11; unfold exactSpeciesOf classify5Tuple
  by_cases hk0 : (indexedRSC5Of n).k = 0
  · have hell_ne : (indexedRSC5Of n).ell ≠ 0 := fun h => by rw [hk0, h] at hke; norm_num at hke
    simp only [hk0, beq_self_eq_true, Bool.true_and, beq_false_of_ne hell_ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
  · simp only [beq_false_of_ne hk0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
private theorem semiprime_non_square_forces_PB {n : ℕ} (hn1 : 1 ≤ n) (hbo : bigOmega5UP n = 2) (hnsq : ¬ ∃ m : ℕ, n = m * m) :
    (indexedRSC5Of n).B = 0 ∧ (indexedRSC5Of n).j = 0 ∧ (indexedRSC5Of n).ell = 0 ∧ (indexedRSC5Of n).k = 2 ∧ exactSpeciesOf n = .P_B := by
  have hcons := (indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.2.2; have hke := forces_odd_exponent_source_of_non_square hn1 hnsq; set I := indexedRSC5Of n
  have hsum : I.k + 2 * I.B + 3 * I.ell = 2 := hcons.trans hbo
  have hell0 : I.ell = 0 := by by_contra hne; have : 1 ≤ I.ell := Nat.pos_of_ne_zero hne; linarith
  have hk_pos : 1 ≤ I.k := by rw [hell0] at hke; exact hke
  have hB0 : I.B = 0 := by by_contra hne; have : 1 ≤ I.B := Nat.pos_of_ne_zero hne; linarith
  have hk2 : I.k = 2 := (by linarith)
  have hj0 : I.j = 0 := by change (∑ p ∈ primeSupportFinset n, sqInd (eDepthExec n p)) = 0; exact Finset.sum_eq_zero fun p hp => by unfold sqInd Topologies.Domains.NaturalNumbers.natMin; rw [Finset.sum_eq_zero_iff.mp (show ∑ q ∈ primeSupportFinset n, sqExp (eDepthExec n q) = 0 from hB0) p hp]; norm_num
  refine ⟨hB0, hj0, hell0, hk2, ?_⟩; unfold exactSpeciesOf classify5Tuple; simp [show (indexedRSC5Of n).k = 2 from hk2, show (indexedRSC5Of n).j = 0 from hj0, show (indexedRSC5Of n).ell = 0 from hell0]
theorem r11_semiprime_excludes_squareful_B_and_forces_PB {n : ℕ} (hbo : bigOmega5UP n = 2) (h11 : n % 12 = 11) :
    (indexedRSC5Of n).B = 0 ∧ (indexedRSC5Of n).j = 0 ∧ (indexedRSC5Of n).ell = 0 ∧ (indexedRSC5Of n).k = 2 ∧ exactSpeciesOf n = .P_B :=
  semiprime_non_square_forces_PB (coprime6_of_mod12_unitRail (Or.inr (Or.inr (Or.inr h11)))).1 hbo (no_square_on_r11 h11)
theorem r11_fourthRootCarrier_bigOmega_le_three_and_species {S n : ℕ} (hS : 1 ≤ S) (hn : n ∈ fourthRootCarrier S) (h11 : n % 12 = 11) :
    bigOmega5UP n ≤ 3 ∧ (exactSpeciesOf n = .P_A ∨ exactSpeciesOf n = .P_B ∨ exactSpeciesOf n = .P_SQ ∨ exactSpeciesOf n = .C_A) := by
  obtain ⟨hn_Icc, hn_rough⟩ := Finset.mem_filter.mp hn; obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_Icc; have hn1 : 1 ≤ n := (by nlinarith)
  have hsub := Nat.sub_add_cancel (by nlinarith : 1 ≤ (S + 1) * (S + 1)); have hn_lt : n < (S + 1) * (S + 1) := (by linarith)
  have hpow_le := rough_lower_bound_pow_bigOmega hn1 fun p hp hpd => Nat.lt_of_not_ge fun hle => hn_rough p hp hle hpd
  have hbo3 : bigOmega5UP n ≤ 3 := by
    by_contra hgt; have hS1 : S + 1 ≤ (Nat.sqrt S + 1) * (Nat.sqrt S + 1) := Nat.lt_succ_sqrt S; have hm := Nat.mul_le_mul hS1 hS1
    have hp : ((Nat.sqrt S + 1) * (Nat.sqrt S + 1)) * ((Nat.sqrt S + 1) * (Nat.sqrt S + 1)) = (Nat.sqrt S + 1) ^ 4 := by ring
    linarith [Nat.pow_le_pow_right (Nat.succ_pos (Nat.sqrt S)) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))]
  refine ⟨hbo3, ?_⟩; have hcons := (indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.2.2
  have hke := r11_forces_odd_exponent_source h11; set I := indexedRSC5Of n; have hsum : I.k + 2 * I.B + 3 * I.ell ≤ 3 := by rw [hcons]; exact hbo3
  rcases eq_or_lt_of_le (Nat.zero_le I.ell) with hell0 | hell_pos
  · have hk1 : 1 ≤ I.k := by rw [← hell0] at hke; exact hke
    unfold exactSpeciesOf classify5Tuple; by_cases hj0 : I.j = 0
    · by_cases hk1_eq : I.k = 1
      · left; simp [show (indexedRSC5Of n).k = 1 from hk1_eq, show (indexedRSC5Of n).j = 0 from hj0, show (indexedRSC5Of n).ell = 0 from hell0.symm]
      · right; left; simp [show (indexedRSC5Of n).j = 0 from hj0, show (indexedRSC5Of n).ell = 0 from hell0.symm, beq_false_of_ne (by linarith : (indexedRSC5Of n).k ≠ 0), beq_false_of_ne (show (indexedRSC5Of n).k ≠ 1 from hk1_eq)]
    · right; right; left; simp [show (indexedRSC5Of n).ell = 0 from hell0.symm, beq_false_of_ne (by linarith : (indexedRSC5Of n).k ≠ 0), beq_false_of_ne (show (indexedRSC5Of n).j ≠ 0 from hj0)]
  · have hell1 : I.ell = 1 := (by linarith); have hk0 : I.k = 0 := (by linarith); have hB0 : I.B = 0 := (by linarith)
    have hj0 : I.j = 0 := by
      change (∑ p ∈ primeSupportFinset n, sqInd (eDepthExec n p)) = 0
      exact Finset.sum_eq_zero fun p hp => by unfold sqInd Topologies.Domains.NaturalNumbers.natMin; rw [Finset.sum_eq_zero_iff.mp (show ∑ q ∈ primeSupportFinset n, sqExp (eDepthExec n q) = 0 from hB0) p hp]; norm_num
    have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero ((indexedRSC5_omega_and_bigOmega_conservation hn1).1.trans (le_of_eq hj0))
    have hj0_eq : I.j0 = 0 := by rw [(indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.1, hj0, hs0]
    right; right; right; unfold exactSpeciesOf classify5Tuple
    simp [show (indexedRSC5Of n).k = 0 from hk0, show (indexedRSC5Of n).j = 0 from hj0, show (indexedRSC5Of n).j0 = 0 from hj0_eq, show (indexedRSC5Of n).ell = 1 from hell1, show (indexedRSC5Of n).s = 0 from hs0]

-- SECTION 4: 3-WAY FULL MOD-12 `R11` SEPARATION & `0` 4-RAIL COLLISIONS
/-- **Flagship 3a (`r11_threeway_fullMod12_separation`):** `R11` primes `(1,1,2;2)` vs `R5·R7` `(3,3,2;4)` vs `R1·R11` `(3,3,4;6)`. -/
theorem r11_threeway_fullMod12_separation :
    (∀ p : ℕ, Nat.Prime p → p % 12 = 11 → fullMod12Signature p = (1, 1, 2, 2) ∧ deltaJoint p = 0) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → ((p % 12 = 5 ∧ q % 12 = 7) ∨ (p % 12 = 7 ∧ q % 12 = 5)) → (p * q) % 12 = 11 ∧ fullMod12Signature (p * q) = (3, 3, 2, 4) ∧ deltaJoint (p * q) = 2) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → ((p % 12 = 1 ∧ q % 12 = 11) ∨ (p % 12 = 11 ∧ q % 12 = 1)) → (p * q) % 12 = 11 ∧ fullMod12Signature (p * q) = (3, 3, 4, 6) ∧ deltaJoint (p * q) = 2) ∧
    (∀ n : ℕ, bigOmega5UP n = 2 → n % 12 = 11 → fullMod12Signature n = (3, 3, 2, 4) ∨ fullMod12Signature n = (3, 3, 4, 6)) ∧
    ((1, 1, 2, 2) ≠ (3, 3, 2, 4) ∧ (1, 1, 2, 2) ≠ (3, 3, 4, 6) ∧ (3, 3, 2, 4) ≠ (3, 3, 4, 6)) :=
  ⟨fun p hp h11 => (coprime6_prime_fullMod12Signature hp (coprime6_of_mod12_unitRail (Or.inr (Or.inr (Or.inr h11)))).2).2.2.2 h11,
   fun p q hp hq h57 => (r11_pair_witness hp hq (h57.elim (fun h => Or.inr (Or.inl h.1)) (fun h => Or.inr (Or.inr (Or.inl h.1)))) (h57.elim (fun h => Or.inr (Or.inr (Or.inl h.2))) (fun h => Or.inr (Or.inl h.2)))).1 h57,
   fun p q hp hq h111 => (r11_pair_witness hp hq (h111.elim (fun h => Or.inl h.1) (fun h => Or.inr (Or.inr (Or.inr h.1)))) (h111.elim (fun h => Or.inr (Or.inr (Or.inr h.2))) (fun h => Or.inl h.2))).2 h111,
   fun n hbo h11 => by obtain ⟨_, _, _, _, _, _, _, _, h_or, _⟩ := r11_semiprime_decomposition hbo h11; exact h_or.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2),
   ⟨fun h => by simp only [Prod.mk.injEq] at h; norm_num at h, fun h => by simp only [Prod.mk.injEq] at h; norm_num at h, fun h => by simp only [Prod.mk.injEq] at h; norm_num at h⟩⟩
theorem fullMod12Signature_eq_implies_bigOmega_eq {a b : ℕ} (ha : Nat.Coprime a 6) (hb : Nat.Coprime b 6)
    (hsig : fullMod12Signature a = fullMod12Signature b) : bigOmega5UP a = bigOmega5UP b := by
  obtain ⟨ha2, ha3⟩ := coprime6_not_dvd23 ha; obtain ⟨hb2, hb3⟩ := coprime6_not_dvd23 hb
  have hca := (full_mod12_omega_conservation a).2.1; have hcb := (full_mod12_omega_conservation b).2.1
  rw [eDepthExec_eq_zero_of_not_dvd (pos_of_coprime6 ha) (by norm_num) ha2, eDepthExec_eq_zero_of_not_dvd (pos_of_coprime6 ha) (by norm_num) ha3] at hca
  rw [eDepthExec_eq_zero_of_not_dvd (pos_of_coprime6 hb) (by norm_num) hb2, eDepthExec_eq_zero_of_not_dvd (pos_of_coprime6 hb) (by norm_num) hb3] at hcb
  unfold fullMod12Signature at hsig; simp only [Prod.mk.injEq] at hsig; linarith
/-- **Flagship 3b (`zero_fourRail_prime_vs_semiprime_collisions`):** `0` 4-rail prime-vs-semiprime collisions across `R1/R5/R7/R11`. -/
theorem zero_fourRail_prime_vs_semiprime_collisions {a b : ℕ} (ha_cop : Nat.Coprime a 6) (hb_cop : Nat.Coprime b 6)
    (ha_pr : bigOmega5UP a = 1) (hb_sp : bigOmega5UP b = 2) : fullMod12Signature a ≠ fullMod12Signature b := fun hsig => by
  have := fullMod12Signature_eq_implies_bigOmega_eq ha_cop hb_cop hsig; linarith

-- SECTION 5: `EvenΩ` PARITY FLIP ON `R11` & 1D-VS-2D MIGRATION
private theorem chi4Int_mul_nat (x y : ℕ) : chi4Int ((x * y : ℕ) : ℤ) = chi4Int (x : ℤ) * chi4Int (y : ℤ) := by
  have hm4 : ∀ z : ℕ, z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := fun z => by
    have hlt := Nat.mod_lt z (by norm_num : 0 < 4); match hr : z % 4 with | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl)) | _ + 4 => rw [hr] at hlt; linarith
  have h2 : ∀ z : ℕ, z % 2 = (z % 4) % 2 := fun z => by conv_lhs => rw [← Nat.div_add_mod z 4, show 4 * (z / 4) + z % 4 = z % 4 + 2 * (2 * (z / 4)) by ring, Nat.add_mul_mod_self_left]
  unfold chi4Int; rw [show ((x * y : ℕ) : ℤ) % 4 = (((x % 4) * (y % 4) % 4 : ℕ) : ℤ) by exact_mod_cast Nat.mul_mod x y 4, show ((x * y : ℕ) : ℤ) % 2 = (((x % 2) * (y % 2) % 2 : ℕ) : ℤ) by exact_mod_cast Nat.mul_mod x y 2,
    show ((x : ℤ) % 4) = (x % 4 : ℕ) by exact_mod_cast rfl, show ((y : ℤ) % 4) = (y % 4 : ℕ) by exact_mod_cast rfl, show ((x : ℤ) % 2) = (x % 2 : ℕ) by exact_mod_cast rfl, show ((y : ℤ) % 2) = (y % 2 : ℕ) by exact_mod_cast rfl, h2 x, h2 y]
  rcases hm4 x with hx | hx | hx | hx <;> rcases hm4 y with hy | hy | hy | hy <;> (simp only [hx, hy]; norm_num)
private theorem chi3Int_mul_nat (x y : ℕ) : chi3Int ((x * y : ℕ) : ℤ) = chi3Int (x : ℤ) * chi3Int (y : ℤ) := by
  have hm3 : ∀ z : ℕ, z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := fun z => by
    have hlt := Nat.mod_lt z (by norm_num : 0 < 3); match hr : z % 3 with | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr rfl) | _ + 3 => rw [hr] at hlt; linarith
  unfold chi3Int; rw [show ((x * y : ℕ) : ℤ) % 3 = (((x % 3) * (y % 3) % 3 : ℕ) : ℤ) by exact_mod_cast Nat.mul_mod x y 3, show ((x : ℤ) % 3) = (x % 3 : ℕ) by exact_mod_cast rfl, show ((y : ℤ) % 3) = (y % 3 : ℕ) by exact_mod_cast rfl]
  rcases hm3 x with hx | hx | hx <;> rcases hm3 y with hy | hy | hy <;> (simp only [hx, hy]; norm_num)
theorem omegaGauss_and_eisen_chi_parity_lock {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n 6) :
    (-1 : ℤ) ^ omegaGauss n = chi4Int (n : ℤ) ∧ (-1 : ℤ) ^ omegaEisen n = chi3Int (n : ℤ) := by
  suffices h : ∀ m : ℕ, 1 ≤ m → Nat.Coprime m 6 → (-1 : ℤ) ^ omegaGauss m = chi4Int (m : ℤ) ∧ (-1 : ℤ) ^ omegaEisen m = chi3Int (m : ℤ) from h n hn hcop
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm hcm; rcases eq_or_lt_of_le hm with rfl | hm_gt1
    · have hemp : primeSupportFinset 1 = ∅ := by ext p; unfold primeSupportFinset; rw [mem_primeDivisorSupport_iff le_rfl]; exact ⟨fun ⟨hp, hd⟩ => False.elim (hp.not_dvd_one hd), fun h => False.elim (Finset.notMem_empty p h)⟩
      simp [omegaGauss, omegaEisen, liftedBigOmega, hemp, chi4Int, chi3Int]
    · set q := m.minFac; have hq := Nat.minFac_prime (by linarith : m ≠ 1); set u := m / q; have hmul : q * u = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; linarith
      have hcop_q := coprime6_of_dvd (Nat.minFac_dvd m) hcm; have hcop_u := coprime6_of_dvd ⟨q, by rw [mul_comm, hmul]⟩ hcm
      have hrails := coprime6_prime_mod12_cases hq hcop_q; obtain ⟨hnd2, hnd3⟩ := coprime6_not_dvd23 hcop_q
      have hq_ne2 : m.minFac ≠ 2 := fun h2 => hnd2 (by rw [h2]); have hq_ne3 : m.minFac ≠ 3 := fun h3 => hnd3 (by rw [h3])
      obtain ⟨hm2, hm3, hm4⟩ := mod12_projects_mod2_mod3_mod4 q
      have hq2Z : (q : ℤ) % 2 = ((q % 12 : ℕ) : ℤ) % 2 := (by exact_mod_cast hm2); have hq3Z : (q : ℤ) % 3 = ((q % 12 : ℕ) : ℤ) % 3 := (by exact_mod_cast hm3); have hq4Z : (q : ℤ) % 4 = ((q % 12 : ℕ) : ℤ) % 4 := (by exact_mod_cast hm4)
      have hqg : (-1 : ℤ) ^ omegaGauss q = chi4Int (q : ℤ) := by change (-1 : ℤ) ^ liftedBigOmega .gaussZ q = _; rw [liftedBigOmega_prime .gaussZ hq]; unfold chi4Int ringSplitCount ringRamifIndex; rw [hq4Z, hq2Z]; dsimp only [q] at *; rw [hm4]; rcases hrails with h | h | h | h <;> rw [h] <;> simp only [hq_ne2, ↓reduceIte] <;> norm_num
      have hqe : (-1 : ℤ) ^ omegaEisen q = chi3Int (q : ℤ) := by change (-1 : ℤ) ^ liftedBigOmega .eisenZ q = _; rw [liftedBigOmega_prime .eisenZ hq]; unfold chi3Int ringSplitCount ringRamifIndex; rw [hq3Z]; dsimp only [q] at *; rw [hm3]; rcases hrails with h | h | h | h <;> rw [h] <;> simp only [hq_ne3, ↓reduceIte] <;> norm_num
      have ih_u := ih u (by have := Nat.mul_le_mul_right u hq.two_le; linarith) hu1 hcop_u
      exact ⟨by rw [← hmul, show omegaGauss (q * u) = omegaGauss q + omegaGauss u from liftedBigOmega_mul .gaussZ hq.pos hu1, pow_add, hqg, ih_u.1, ← chi4Int_mul_nat],
        by rw [← hmul, show omegaEisen (q * u) = omegaEisen q + omegaEisen u from liftedBigOmega_mul .eisenZ hq.pos hu1, pow_add, hqe, ih_u.2, ← chi3Int_mul_nat]⟩
theorem omegaCyclo12_even_of_coprime6 {n : ℕ} (hcop : Nat.Coprime n 6) : Even (omegaCyclo12 n) := by
  have hn1 := pos_of_coprime6 hcop; obtain ⟨hnd2, hnd3⟩ := coprime6_not_dvd23 hcop
  refine Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd ?_); unfold omegaCyclo12 liftedBigOmega; refine Finset.dvd_sum fun p hp => ?_
  have hd := ((mem_primeDivisorSupport_iff hn1).mp hp).2
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by unfold ringSplitCount; simp [show p ≠ 2 from fun h => hnd2 (h ▸ hd), show p ≠ 3 from fun h => hnd3 (h ▸ hd)]; split_ifs <;> norm_num) _) _
private theorem neg_one_pow_eq_one_of_even {k : ℕ} (hk : Even k) : (-1 : ℤ) ^ k = 1 := by
  have h2 : 2 * (k / 2) = k := by have := Nat.div_add_mod k 2; rw [Nat.even_iff.mp hk, add_zero] at this; exact this
  rw [← h2, pow_mul]; norm_num
private theorem even_odd_of_neg_one_pow {k : ℕ} : ((-1 : ℤ) ^ k = 1 → Even k) ∧ ((-1 : ℤ) ^ k = -1 → Odd k) := by
  have hpow : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k % 2) := by conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul]; norm_num
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · exact ⟨fun _ => Nat.even_iff.mpr h0, fun h => by rw [hpow, h0] at h; norm_num at h⟩
  · exact ⟨fun h => by rw [hpow, h1] at h; norm_num at h, fun _ => Nat.odd_iff.mpr h1⟩
/-- **Flagship 4 (`r11_evenOmega_parity_flip`):** On ALL `R11` integers (`n % 12 = 11`, `1 ≤ n`), `Ω_i, Ω_ω` are ODD and `Ω_{√3}, Ω_{12}` are EVEN. -/
theorem r11_evenOmega_parity_flip {n : ℕ} (hn : 1 ≤ n) (h11 : n % 12 = 11) :
    Odd (omegaGauss n) ∧ Odd (omegaEisen n) ∧ Even (omegaZSqrt3 n) ∧ Even (omegaCyclo12 n) ∧
    (-1 : ℤ) ^ omegaGauss n = -1 ∧ (-1 : ℤ) ^ omegaEisen n = -1 ∧ (-1 : ℤ) ^ omegaZSqrt3 n = 1 ∧ (-1 : ℤ) ^ omegaCyclo12 n = 1 := by
  have hcop := (coprime6_of_mod12_unitRail (Or.inr (Or.inr (Or.inr h11)))).2
  obtain ⟨hg_chi, he_chi⟩ := omegaGauss_and_eisen_chi_parity_lock hn hcop; have hz_chi := r8_2_guard_mod12_chi12_parity_lock hn hcop; obtain ⟨hm2, hm3, hm4⟩ := mod12_projects_mod2_mod3_mod4 n
  have h4 : chi4Int (n : ℤ) = -1 := by unfold chi4Int; rw [show (n : ℤ) % 2 = 1 by exact_mod_cast (by rw [hm2, h11] : n % 2 = 1), show (n : ℤ) % 4 = 3 by exact_mod_cast (by rw [hm4, h11] : n % 4 = 3)]; norm_num
  have h3 : chi3Int (n : ℤ) = -1 := by unfold chi3Int; rw [show (n : ℤ) % 3 = 2 by exact_mod_cast (by rw [hm3, h11] : n % 3 = 2)]; norm_num
  have hg1 := hg_chi.trans h4; have he1 := he_chi.trans h3; have hz1 : (-1 : ℤ) ^ omegaZSqrt3 n = 1 := by rw [hz_chi, h4, h3]; norm_num
  have hc_ev := omegaCyclo12_even_of_coprime6 hcop
  exact ⟨even_odd_of_neg_one_pow.2 hg1, even_odd_of_neg_one_pow.2 he1, even_odd_of_neg_one_pow.1 hz1, hc_ev, hg1, he1, hz1, neg_one_pow_eq_one_of_even hc_ev⟩
theorem r11_semiprime_1D_evenOmega_vs_2D_parity_flip {n : ℕ} (hbo : bigOmega5UP n = 2) (h11 : n % 12 = 11) :
    Even (bigOmega5UP n) ∧ exactSpeciesOf n = .P_B ∧ omegaGauss n = 3 ∧ omegaEisen n = 3 ∧
    Odd (omegaGauss n) ∧ Odd (omegaEisen n) ∧ Even (omegaZSqrt3 n) ∧ Even (omegaCyclo12 n) ∧ liftedSpeciesOf .gaussZ n = .P_B ∧ liftedSpeciesOf .eisenZ n = .P_B := by
  obtain ⟨hn1, hcop⟩ := coprime6_of_mod12_unitRail (Or.inr (Or.inr (Or.inr h11))); obtain ⟨hnd2, hnd3⟩ := coprime6_not_dvd23 hcop
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hg_val, he_val⟩ := r11_semiprime_decomposition hbo h11
  have hpb := (r11_semiprime_excludes_squareful_B_and_forces_PB hbo h11).2.2.2.2; have hpar := r11_evenOmega_parity_flip hn1 h11
  have hinv_g : liftedSpeciesOf .gaussZ n = .P_B := by rcases channel_invariance_exact_six_transitions (R := .gaussZ) hn1 hnd2 with h | h; exact h.trans hpb; rw [hpb] at h; unfold OddChannelInvarianceMod12AndSquierConeBridge.IsExactSixIntraChannelTransition at h; simp at h
  have hinv_e : liftedSpeciesOf .eisenZ n = .P_B := by rcases channel_invariance_exact_six_transitions (R := .eisenZ) hn1 hnd3 with h | h; exact h.trans hpb; rw [hpb] at h; unfold OddChannelInvarianceMod12AndSquierConeBridge.IsExactSixIntraChannelTransition at h; simp at h
  exact ⟨by rw [hbo]; exact ⟨1, rfl⟩, hpb, hg_val, he_val, hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2.1, hinv_g, hinv_e⟩

-- SECTION 6: HONEST `R8.1-GUARD-MIG1` & `R8.2-GUARD-MOD12` LOCKS
/-- **Flagship 5a (`r8_2_guard_mod12_conservation_and_parity_lock`):** On `Nat.Coprime n 6`,
    `Ω_i + Ω_ω + Ω_{√3} = 2 Ω_ℤ + Ω_{12}`, and `twoDParities n` & `(-1)^Δ_joint n` depend purely on `n % 12`. -/
theorem r8_2_guard_mod12_conservation_and_parity_lock {n : ℕ} (hcop : Nat.Coprime n 6) :
    omegaGauss n + omegaEisen n + omegaZSqrt3 n = 2 * bigOmega5UP n + omegaCyclo12 n ∧
    twoDParities n = (chi4Int (n : ℤ), chi3Int (n : ℤ), chi4Int (n : ℤ) * chi3Int (n : ℤ), 1) ∧ (-1 : ℤ) ^ deltaJoint n = chi4Int (n : ℤ) * chi3Int (n : ℤ) ∧
    (∀ m : ℕ, Nat.Coprime m 6 → m % 12 = n % 12 → twoDParities m = twoDParities n ∧ (-1 : ℤ) ^ deltaJoint m = (-1 : ℤ) ^ deltaJoint n) := by
  have hn1 := pos_of_coprime6 hcop; obtain ⟨hnd2, hnd3⟩ := coprime6_not_dvd23 hcop; have hcons := (full_mod12_omega_conservation n).2.1
  rw [eDepthExec_eq_zero_of_not_dvd hn1 (by norm_num) hnd2, eDepthExec_eq_zero_of_not_dvd hn1 (by norm_num) hnd3, add_zero, add_zero] at hcons
  have hcore : ∀ k : ℕ, Nat.Coprime k 6 → twoDParities k = (chi4Int (k : ℤ), chi3Int (k : ℤ), chi4Int (k : ℤ) * chi3Int (k : ℤ), 1) ∧ (-1 : ℤ) ^ deltaJoint k = chi4Int (k : ℤ) * chi3Int (k : ℤ) := fun k hk => by
    have hk1 := pos_of_coprime6 hk; obtain ⟨kg, ke⟩ := omegaGauss_and_eisen_chi_parity_lock hk1 hk; have kz := r8_2_guard_mod12_chi12_parity_lock hk1 hk
    have h1 := congrArg (fun x => (-1 : ℤ) ^ x) (Nat.sub_add_cancel (two_mul_bigOmega_le_omegaGauss_add_eisen k) : deltaJoint k + 2 * bigOmega5UP k = omegaGauss k + omegaEisen k)
    rw [pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one, pow_add, kg, ke] at h1
    exact ⟨by unfold twoDParities; rw [kg, ke, kz, neg_one_pow_eq_one_of_even (omegaCyclo12_even_of_coprime6 hk)], h1⟩
  obtain ⟨hpn, hdn⟩ := hcore n hcop; refine ⟨hcons, hpn, hdn, fun m hm hmod => ?_⟩; obtain ⟨hpm, hdm⟩ := hcore m hm
  obtain ⟨hn2, hn3, hn4⟩ := mod12_projects_mod2_mod3_mod4 n; obtain ⟨mm2, mm3, mm4⟩ := mod12_projects_mod2_mod3_mod4 m
  have hchi4 : chi4Int (m : ℤ) = chi4Int (n : ℤ) := by unfold chi4Int; rw [show ((m : ℤ) % 2) = (m % 2 : ℕ) by exact_mod_cast rfl, show ((m : ℤ) % 4) = (m % 4 : ℕ) by exact_mod_cast rfl,
    show ((n : ℤ) % 2) = (n % 2 : ℕ) by exact_mod_cast rfl, show ((n : ℤ) % 4) = (n % 4 : ℕ) by exact_mod_cast rfl, mm2, mm4, hn2, hn4, hmod]
  have hchi3 : chi3Int (m : ℤ) = chi3Int (n : ℤ) := by unfold chi3Int; rw [show ((m : ℤ) % 3) = (m % 3 : ℕ) by exact_mod_cast rfl, show ((n : ℤ) % 3) = (n % 3 : ℕ) by exact_mod_cast rfl, mm3, hn3, hmod]
  exact ⟨by rw [hpm, hpn, hchi4, hchi3], by rw [hdm, hdn, hchi4, hchi3]⟩
private theorem eDepthExec_of_prime_ne {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : q ≠ p) : eDepthExec p q = 0 :=
  eDepthExec_eq_zero_of_not_dvd hp.pos hq.two_le fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
private theorem exactSpeciesOf_prime_PA {p : ℕ} (hp : Nat.Prime p) : exactSpeciesOf p = .P_A := by
  unfold exactSpeciesOf classify5Tuple indexedRSC5Of; dsimp only; rw [primeSupportFinset_prime hp]
  simp [eDepthExec_self_prime hp, linExp, sqInd, cbExp, sqExp, Topologies.Domains.NaturalNumbers.natMin]
private theorem exactSpeciesOf_PB_of_all_exp_one {n : ℕ} (hbo2 : 2 ≤ bigOmega5UP n) (he1 : ∀ x ∈ primeSupportFinset n, eDepthExec n x = 1) : exactSpeciesOf n = .P_B := by
  have hj0 : (indexedRSC5Of n).j = 0 := by
    change (∑ x ∈ primeSupportFinset n, sqInd (eDepthExec n x)) = 0
    exact Finset.sum_eq_zero fun x hx => by rw [he1 x hx]; norm_num [sqInd, sqExp, cbExp, Topologies.Domains.NaturalNumbers.natMin]
  have hell0 : (indexedRSC5Of n).ell = 0 := by
    change (∑ x ∈ primeSupportFinset n, cbExp (eDepthExec n x)) = 0
    exact Finset.sum_eq_zero fun x hx => by rw [he1 x hx]; norm_num [cbExp, Topologies.Domains.NaturalNumbers.natMin]
  have hk2 : 2 ≤ (indexedRSC5Of n).k := by
    have hk_eq : (indexedRSC5Of n).k = bigOmega5UP n := by
      unfold indexedRSC5Of bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
      change (∑ x ∈ primeSupportFinset n, linExp (eDepthExec n x)) = ∑ x ∈ primeSupportFinset n, eDepthExec n x
      exact Finset.sum_congr rfl fun x hx => by rw [he1 x hx]; norm_num [linExp, cbExp, Topologies.Domains.NaturalNumbers.natMin]
    rw [hk_eq]; exact hbo2
  unfold exactSpeciesOf classify5Tuple; simp [hj0, hell0, beq_false_of_ne (by linarith : (indexedRSC5Of n).k ≠ 0), beq_false_of_ne (by linarith : (indexedRSC5Of n).k ≠ 1)]
private theorem exactSpeciesOf_two_distinct_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : exactSpeciesOf (p * q) = .P_B :=
  exactSpeciesOf_PB_of_all_exp_one (by rw [bigOmega5UP_mul hp.pos hq.pos, bigOmega5UP_prime_one hp, bigOmega5UP_prime_one hq]) fun x hx => by
    unfold primeSupportFinset at hx; obtain ⟨hx_pr, hx_dvd⟩ := (mem_primeDivisorSupport_iff (Nat.mul_pos hp.pos hq.pos)).mp hx; rw [eDepthExec_mul hp.pos hq.pos hx_pr]
    rcases hx_pr.dvd_mul.mp hx_dvd with h | h
    · have h1 := (Nat.prime_dvd_prime_iff_eq hx_pr hp).mp h; subst h1; rw [eDepthExec_self_prime hx_pr, eDepthExec_of_prime_ne hq hx_pr hne]
    · have h2 := (Nat.prime_dvd_prime_iff_eq hx_pr hq).mp h; subst h2; rw [eDepthExec_of_prime_ne hp hx_pr hne.symm, eDepthExec_self_prime hx_pr]
private theorem exactSpeciesOf_prime_cube {p : ℕ} (hp : Nat.Prime p) : exactSpeciesOf (p ^ 3) = .C_A := by
  have hsupp : primeSupportFinset (p ^ 3) = {p} := by ext q; unfold primeSupportFinset; rw [mem_primeDivisorSupport_iff (pow_pos hp.pos 3), Finset.mem_singleton]; exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd), fun h => by rw [h]; exact ⟨hp, dvd_pow_self p (by norm_num)⟩⟩
  have he3 : eDepthExec (p ^ 3) p = 3 := by rw [show p ^ 3 = p * (p * p) by ring, eDepthExec_mul hp.pos (Nat.mul_pos hp.pos hp.pos) hp, eDepthExec_mul hp.pos hp.pos hp, eDepthExec_self_prime hp]
  unfold exactSpeciesOf classify5Tuple indexedRSC5Of; dsimp only; rw [hsupp]
  simp [he3, linExp, sqInd, cbExp, sharedInd, sqExp, Topologies.Domains.NaturalNumbers.natMin]
private theorem exactSpeciesOf_three_distinct_primes {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : exactSpeciesOf (p * q * r) = .P_B :=
  exactSpeciesOf_PB_of_all_exp_one (by rw [bigOmega5UP_mul (Nat.mul_pos hp.pos hq.pos) hr.pos, bigOmega5UP_mul hp.pos hq.pos, bigOmega5UP_prime_one hp, bigOmega5UP_prime_one hq, bigOmega5UP_prime_one hr]; norm_num) fun x hx => by
    unfold primeSupportFinset at hx; obtain ⟨hx_pr, hx_dvd⟩ := (mem_primeDivisorSupport_iff (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)).mp hx
    rw [eDepthExec_mul (Nat.mul_pos hp.pos hq.pos) hr.pos hx_pr, eDepthExec_mul hp.pos hq.pos hx_pr]
    rcases hx_pr.dvd_mul.mp hx_dvd with hxpq | hxr
    · rcases hx_pr.dvd_mul.mp hxpq with hxp | hxq
      · have h1 := (Nat.prime_dvd_prime_iff_eq hx_pr hp).mp hxp; subst h1; rw [eDepthExec_self_prime hx_pr, eDepthExec_of_prime_ne hq hx_pr hpq, eDepthExec_of_prime_ne hr hx_pr hpr]
      · have h2 := (Nat.prime_dvd_prime_iff_eq hx_pr hq).mp hxq; subst h2; rw [eDepthExec_of_prime_ne hp hx_pr hpq.symm, eDepthExec_self_prime hx_pr, eDepthExec_of_prime_ne hr hx_pr hqr]
    · have h3 := (Nat.prime_dvd_prime_iff_eq hx_pr hr).mp hxr; subst h3; rw [eDepthExec_of_prime_ne hp hx_pr hpr.symm, eDepthExec_of_prime_ne hq hx_pr hqr.symm, eDepthExec_self_prime hx_pr]
/-- **Flagship 5b (`r8_1_guard_mig1_and_r8_2_guard_mod12_non_separation`):**
    `Q_band`-free residue/parity/`Δ_joint` signatures fail to separate `P_A` primes from `P_B` or `C_A`
    (`R1` `13` vs `11*23`, `R11` `11` vs `11^3` vs `11*23*47`), while `T_{z4}(S) ∩ R11` semiprimes carry `n.minFac ∈ sqCutoffPrimeBand S`. -/
theorem r8_1_guard_mig1_and_r8_2_guard_mod12_non_separation :
    (exactSpeciesOf 13 = .P_A ∧ exactSpeciesOf (11 * 23) = .P_B ∧ exactSpeciesOf (13 * 37) = .P_B ∧ exactSpeciesOf (13 ^ 3) = .C_A ∧
      (13 : ℕ) % 12 = 1 ∧ (11 * 23) % 12 = 1 ∧ (13 * 37) % 12 = 1 ∧ (13 ^ 3) % 12 = 1 ∧ omegaGauss 13 = 2 ∧ omegaEisen 13 = 2 ∧ omegaGauss (11 * 23) = 2 ∧ omegaEisen (11 * 23) = 2 ∧
      twoDParities 13 = (1, 1, 1, 1) ∧ twoDParities (11 * 23) = (1, 1, 1, 1) ∧ twoDParities (13 * 37) = (1, 1, 1, 1) ∧ twoDParities (13 ^ 3) = (1, 1, 1, 1)) ∧
    (exactSpeciesOf 11 = .P_A ∧ exactSpeciesOf (11 ^ 3) = .C_A ∧ exactSpeciesOf (11 * 23 * 47) = .P_B ∧ (11 : ℕ) % 12 = 11 ∧ (11 ^ 3) % 12 = 11 ∧ (11 * 23 * 47) % 12 = 11 ∧
      deltaJoint 11 = 0 ∧ deltaJoint (11 ^ 3) = 0 ∧ deltaJoint (11 * 23 * 47) = 0 ∧ fullMod12Signature (11 ^ 3) = (3, 3, 6, 6) ∧ fullMod12Signature (11 * 23 * 47) = (3, 3, 6, 6) ∧
      twoDParities 11 = (-1, -1, 1, 1) ∧ twoDParities (11 ^ 3) = (-1, -1, 1, 1) ∧ twoDParities (11 * 23 * 47) = (-1, -1, 1, 1)) ∧
    (∀ {α : Type*} (F : ℕ → α) (r : ℕ), r % 12 = 11 → ∃ a b c : ℕ, a % 12 = r % 12 ∧ b % 12 = r % 12 ∧ c % 12 = r % 12 ∧
      exactSpeciesOf a = .P_A ∧ exactSpeciesOf b = .P_B ∧ exactSpeciesOf c = .C_A ∧ F (a % 12) = F (b % 12) ∧ F (a % 12) = F (c % 12)) ∧
    (∀ S n : ℕ, 1 ≤ S → n ∈ fourthRootCarrier S → bigOmega5UP n = 2 → n % 12 = 11 → n.minFac ∈ sqCutoffPrimeBand S ∧ n.minFac < n / n.minFac) := by
  have hp11 : Nat.Prime 11 := (by norm_num); have hp13 : Nat.Prime 13 := (by norm_num); have hp23 : Nat.Prime 23 := (by norm_num); have hp37 : Nat.Prime 37 := (by norm_num); have hp47 : Nat.Prime 47 := (by norm_num)
  have hs13 := (coprime6_prime_fullMod12Signature hp13 (coprime6_of_mod12_unitRail (Or.inl (by norm_num))).2).1 rfl
  have hsR := fun {p : ℕ} (hp : Nat.Prime p) (h : p % 12 = 11) => (coprime6_prime_fullMod12Signature hp (coprime6_of_mod12_unitRail (Or.inr (Or.inr (Or.inr h)))).2).2.2.2 h
  have hs11 := hsR hp11 rfl; have hs23 := hsR hp23 rfl; have hs47 := hsR hp47 rfl
  have h13_ge : omegaGauss 13 = 2 ∧ omegaEisen 13 = 2 := by have a := hs13.1; unfold fullMod12Signature at a; simp only [Prod.mk.injEq] at a; exact ⟨a.1, a.2.1⟩
  have h253_sig : fullMod12Signature (11 * 23) = (2, 2, 4, 4) := by rw [fullMod12Signature_mul hp11.pos hp23.pos, hs11.1, hs23.1]; rfl
  have h253_ge : omegaGauss (11 * 23) = 2 ∧ omegaEisen (11 * 23) = 2 := by unfold fullMod12Signature at h253_sig; simp only [Prod.mk.injEq] at h253_sig; exact ⟨h253_sig.1, h253_sig.2.1⟩
  have hpar1 : ∀ m : ℕ, m % 12 = 1 → twoDParities m = (1, 1, 1, 1) := fun m h1 => by
    have hl := (r8_2_guard_mod12_conservation_and_parity_lock (coprime6_of_mod12_unitRail (Or.inl h1)).2).2.1; obtain ⟨hm2, hm3, hm4⟩ := mod12_projects_mod2_mod3_mod4 m
    have h4 : chi4Int (m : ℤ) = 1 := by unfold chi4Int; rw [show (m : ℤ) % 2 = ((m % 2 : ℕ) : ℤ) by exact_mod_cast rfl, show (m : ℤ) % 4 = ((m % 4 : ℕ) : ℤ) by exact_mod_cast rfl, hm2, hm4, h1]; norm_num
    have h3 : chi3Int (m : ℤ) = 1 := by unfold chi3Int; rw [show (m : ℤ) % 3 = ((m % 3 : ℕ) : ℤ) by exact_mod_cast rfl, hm3, h1]; norm_num
    rw [hl, h4, h3]; norm_num
  have hpar11 : ∀ m : ℕ, 1 ≤ m → m % 12 = 11 → twoDParities m = (-1, -1, 1, 1) := fun m hm h11 => by have h := r11_evenOmega_parity_flip hm h11; unfold twoDParities; rw [h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]
  refine ⟨⟨exactSpeciesOf_prime_PA hp13, exactSpeciesOf_two_distinct_primes hp11 hp23 (by norm_num), exactSpeciesOf_two_distinct_primes hp13 hp37 (by norm_num), exactSpeciesOf_prime_cube hp13,
      by norm_num, by norm_num, by norm_num, by norm_num, h13_ge.1, h13_ge.2, h253_ge.1, h253_ge.2, hpar1 13 (by norm_num), hpar1 (11 * 23) (by norm_num), hpar1 (13 * 37) (by norm_num), hpar1 (13 ^ 3) (by norm_num)⟩,
    ⟨exactSpeciesOf_prime_PA hp11, exactSpeciesOf_prime_cube hp11, exactSpeciesOf_three_distinct_primes hp11 hp23 hp47 (by norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num, by norm_num, hs11.2, by rw [show (11 : ℕ) ^ 3 = 11 * (11 * 11) by ring, deltaJoint_mul hp11.pos (by norm_num), deltaJoint_mul hp11.pos hp11.pos, hs11.2],
      by rw [deltaJoint_mul (by norm_num) hp47.pos, deltaJoint_mul hp11.pos hp23.pos, hs11.2, hs23.2, hs47.2],
      by rw [show (11 : ℕ) ^ 3 = 11 * (11 * 11) by ring, fullMod12Signature_mul hp11.pos (by norm_num), fullMod12Signature_mul hp11.pos hp11.pos, hs11.1]; rfl,
      by rw [fullMod12Signature_mul (by norm_num) hp47.pos, fullMod12Signature_mul hp11.pos hp23.pos, hs11.1, hs23.1, hs47.1]; rfl,
      hpar11 11 (by norm_num) (by norm_num), hpar11 (11 ^ 3) (by norm_num) (by norm_num), hpar11 (11 * 23 * 47) (by norm_num) (by norm_num)⟩,
    fun F r hr => ⟨11, 11 * 23 * 47, 11 ^ 3, by norm_num [hr], by norm_num [hr], by norm_num [hr], exactSpeciesOf_prime_PA hp11,
      exactSpeciesOf_three_distinct_primes hp11 hp23 hp47 (by norm_num) (by norm_num) (by norm_num), exactSpeciesOf_prime_cube hp11,
      by rw [show (11 * 23 * 47) % 12 = 11 % 12 by norm_num], by rw [show (11 ^ 3) % 12 = 11 % 12 by norm_num]⟩, fun S n hS hn hbo h11 => ?_⟩
  obtain ⟨hn_Icc, hn_rough⟩ := Finset.mem_filter.mp hn; obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_Icc
  have hn1 : 1 ≤ n := (by nlinarith); have hn2 : 2 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_ne hn1 fun h1 => by rw [← h1] at h11; norm_num at h11)
  have hsub := Nat.sub_add_cancel (by nlinarith : 1 ≤ (S + 1) * (S + 1)); have hn_lt : n < (S + 1) * (S + 1) := (by linarith)
  obtain ⟨p, q, hp, hq, hpleq, hnpq⟩ := semiprime_factorization hn2 hbo
  have hp_min : n.minFac = p := le_antisymm (Nat.minFac_le_of_dvd hp.two_le ⟨q, hnpq⟩)
    (by have hd_min : n.minFac ∣ p * q := by rw [← hnpq]; exact Nat.minFac_dvd n
        have hmp := Nat.minFac_prime (by linarith : n ≠ 1)
        rcases hmp.dvd_mul.mp hd_min with h1 | h2
        · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hmp hp).mp h1).symm
        · exact le_trans hpleq (le_of_eq ((Nat.prime_dvd_prime_iff_eq hmp hq).mp h2).symm))
  have hpq_lt : p < q := lt_of_le_of_ne hpleq fun heq => no_square_on_r11 h11 ⟨p, by rw [hnpq, heq]⟩
  have hp_gt : Nat.sqrt S < p := Nat.lt_of_not_ge fun hle => hn_rough p hp hle ⟨q, hnpq⟩
  have hp_le_S : p ≤ S := by by_contra hgt; have hS1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); have := Nat.mul_le_mul hS1 (le_trans hS1 (le_of_lt hpq_lt)); linarith
  rw [show n / n.minFac = q by rw [hp_min, hnpq, Nat.mul_div_cancel_left q hp.pos], hp_min]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_le_S⟩, hp⟩, hpq_lt⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreR11Mod12DualRingExclusionBridge
