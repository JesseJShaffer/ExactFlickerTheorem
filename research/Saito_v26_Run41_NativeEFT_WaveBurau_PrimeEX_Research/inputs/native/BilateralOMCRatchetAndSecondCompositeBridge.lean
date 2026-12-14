module

public import Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
public import Goldbach.Research.PairedContinuation.OMCPureRatchetCore
public import Goldbach.Research.PairedContinuation.GoldbachReflectedFourthRootShadowBridge
public import Goldbach.Research.ForwardBitmapStepping
public import Operations.OMC.OMC5iBER_Definition
public import Operations.OMC.QuotientWaveShearCRT

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge (endpointSumFromTo)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
  (diff_sq_eq_two_mul_endpointSumFromTo_sub_safe same_parity_mul_eq_waveSum sHat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore
  (omcLowerPrimes omcUpperPrimes omcWitnessPA omcMissSet omcCCSet lpfOwnerSlice
   omc_six_cardinality_conservation disjoint_lpf_owner_partition chi4Sign omcChiralSignedCount
   midpoint_repeating_middle_overlap_and_growth properUpperShadowMult
   FactorialCosetSteppingSurvivalGate binary_goldbach_of_factorial_coset_stepping_above_fact6_sq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37 (HasGoldbachPair)
open ExactFlickerTheorem.Operations.OMC.OMC5iBER_Definition (omc_fundamental_obstruction_conservation_and_adapterA)
open ExactFlickerTheorem.Operations.OMC.QuotientWaveShearCRT
  (gpfMaxSupport quotientShearCofactor quotientShearUpperFiber obstructed_card_eq_quotientShear_sum_zero_slack)
open ExactFlickerTheorem.LegendreClosure.KorialFTDMFilterBank (wOrthZ wOrthZ_eq_ite_dvd)

/-!
# Bilateral OMC Ratchet, `#067`/`#068` LPF/GPF, Combined Shadow Band & Second-Composite Bridge
Pure discrete `ℕ`/`ℤ` (`LAW-4`, constructive, zero forbidden/ratchet tokens):
1. Pure `PA-PA` 6-cardinality OMC conservation + `#067`/`#068` zero-slack LPF/GPF partition & `R8.1-GUARD-GB2`.
2. Bilateral `CC = bothComposite M` on `primitiveRows M`, `odd_factor_coordinates` Wave-Sum `#2/#9`, `offDiagonalCensus`.
3. Refined universal `R_3` second-composite ceilings (`2F₂ ≤ u_cof+3`, `3F₂ ≤ u_cof+9`, `dF₂ ≤ u_cof+d^2`), `R8.2-GUARD-SW1`.
4. `phase_of_shift` primorial-aligned donor return preservation.
5. Combined Shadow Band `Φ_E^{Sh}` (`A.10`), `middleIndices`/`replayed_middle`, `E ↦ E+2` zero-persistence, `#128` `m_E^+(p) ∈ {0,1}`.
-/

-- Section 1: Pure `PA-PA` 6-Cardinality Conservation & `#067`/`#068` LPF/GPF
def omcQSUpperSlice (E : ℕ) (W_win : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (omcMissSet E W_win).filter (fun a => quotientShearCofactor (E - a) = m)

private theorem gpfMaxSupport_spec_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime (gpfMaxSupport n) ∧ gpfMaxSupport n ∣ n ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ gpfMaxSupport n := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hne : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty :=
    ⟨n.minFac, (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
      ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩⟩
  unfold gpfMaxSupport; simp only [hne, ↓reduceDIte]
  obtain ⟨hg_pr, hg_dvd⟩ :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp (Finset.max'_mem _ hne)
  exact ⟨hg_pr, hg_dvd, fun p hp hpn => Finset.le_max' _ p
    ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr ⟨hp, hpn⟩)⟩

theorem omc_six_card_and_zero_slack_lpf_gpf_partition {E : ℕ} {W_win : Finset ℕ}
    (hwin : ∀ a ∈ W_win, a + 2 ≤ E) :
    let Q := (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime
    let M_cof := Finset.Icc 2 (E / 2)
    (omcLowerPrimes W_win).card = (omcWitnessPA E W_win).card + (omcMissSet E W_win).card ∧
    ((omcWitnessPA E W_win).card : ℤ) =
      (omcLowerPrimes W_win).card + (omcUpperPrimes E W_win).card - W_win.card + (omcCCSet E W_win).card ∧
    (Q : Set ℕ).PairwiseDisjoint (lpfOwnerSlice E W_win) ∧
    (M_cof : Set ℕ).PairwiseDisjoint (omcQSUpperSlice E W_win) ∧
    (∑ q ∈ Q, (lpfOwnerSlice E W_win q).card) = (∑ m ∈ M_cof, (omcQSUpperSlice E W_win m).card) ∧
    (∑ m ∈ M_cof, (omcQSUpperSlice E W_win m).card) = (omcMissSet E W_win).card ∧
    (omcWitnessPA E W_win).card + (∑ m ∈ M_cof, (omcQSUpperSlice E W_win m).card) =
      (omcLowerPrimes W_win).card := by
  intro Q M_cof
  have hcons := omc_six_cardinality_conservation E W_win
  have hlpf := disjoint_lpf_owner_partition hwin
  have hconsZ : ((omcWitnessPA E W_win).card : ℤ) =
      (omcLowerPrimes W_win).card + (omcUpperPrimes E W_win).card - W_win.card + (omcCCSet E W_win).card := by
    have hz := congrArg (fun n : ℕ => (n : ℤ)) hcons.2; push_cast at hz; linarith
  have hdisj_qs : (M_cof : Set ℕ).PairwiseDisjoint (omcQSUpperSlice E W_win) := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h1 h2 => hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  have hbi_qs : M_cof.biUnion (omcQSUpperSlice E W_win) = omcMissSet E W_win := by
    ext a; simp only [Finset.mem_biUnion, omcQSUpperSlice, Finset.mem_filter]
    refine ⟨fun ⟨_, _, ha_m, _⟩ => ha_m, fun ha_m => ?_⟩
    have hu2 : 2 ≤ E - a := by
      have hle := hwin a (Finset.mem_filter.mp ha_m).1; zify [show a ≤ E by linarith] at hle ⊢; linarith
    obtain ⟨hg_pr, hg_dvd, _⟩ := gpfMaxSupport_spec_of_ge_two hu2
    set g := gpfMaxSupport (E - a); set m := quotientShearCofactor (E - a)
    have hmg : m * g = E - a := Nat.div_mul_cancel hg_dvd
    have hm2 : 2 ≤ m := by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) with h0 | h1
      · rw [h0, zero_mul] at hmg; linarith
      · exact (Finset.mem_filter.mp ha_m).2.2 (by rw [← hmg, h1, one_mul]; exact hg_pr)
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm2, (Nat.le_div_iff_mul_le (by norm_num)).mpr
      (le_trans (Nat.mul_le_mul_left m hg_pr.two_le) (hmg ▸ Nat.sub_le E a))⟩, ha_m, rfl⟩
  have hsum_qs : (∑ m ∈ M_cof, (omcQSUpperSlice E W_win m).card) = (omcMissSet E W_win).card := by
    rw [← Finset.card_biUnion hdisj_qs, hbi_qs]
  exact ⟨hcons.1, hconsZ, hlpf.1, hdisj_qs, hlpf.2.1.trans hsum_qs.symm, hsum_qs, by linarith⟩

theorem omc_zero_slack_links_067_068 {M W_s q_next b_hi c q : ℕ}
    (hM : 5 ≤ M) (hc : 2 ≤ c) (hq : 2 ≤ q) (hq2 : 2 ≤ q_next)
    (hq_min : ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ W_s) → q_next ≤ p)
    (R_s : Finset ℕ) (hR_rough : ∀ r ∈ R_s, r ≤ b_hi ∧ Nat.Coprime (M + r) W_s)
    {W_win : Finset ℕ} (hwin : ∀ a ∈ W_win, a + 2 ≤ 2 * M) :
    (omcLowerPrimes W_win).card = (omcWitnessPA (2 * M) W_win).card + (omcMissSet (2 * M) W_win).card ∧
    (∑ p ∈ (Finset.Icc 2 (Nat.sqrt (2 * M))).filter Nat.Prime, (lpfOwnerSlice (2 * M) W_win p).card) =
      (∑ m ∈ Finset.Icc 2 M, (omcQSUpperSlice (2 * M) W_win m).card) ∧
    ((Operations.OMC.OMC5iBER_Definition.omcStrictOddPrimeSources M).card =
      ((Operations.OMC.OMC5iBER_Definition.omcStrictOddPrimeSources M).filter (fun p => Nat.Prime (2 * M - p))).card +
      ∑ p_ow ∈ (Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime,
        (Operations.OMC.OMC5iBER_Definition.omcStrictFirstOwnerSlice M p_ow).card) ∧
    ((R_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card =
      ∑ m ∈ (Finset.Icc q_next ((M + b_hi) / q_next)).filter (fun m => Nat.Coprime m W_s),
        (quotientShearUpperFiber M R_s m).card) := by
  have hpart := omc_six_card_and_zero_slack_lpf_gpf_partition hwin
  rw [Nat.mul_div_right M (by norm_num)] at hpart
  exact ⟨hpart.1, hpart.2.2.2.2.1,
    (omc_fundamental_obstruction_conservation_and_adapterA (c := c) (q := q) hM hc hq).2.2.2.1,
    (obstructed_card_eq_quotientShear_sum_zero_slack R_s hq2 hq_min hR_rough).1⟩

private theorem properUpperShadowMult_eq_zero_iff_prime {E n : ℕ} (hn2 : 2 ≤ n) (hnE : n ≤ E) :
    ((Finset.Icc 2 (Nat.sqrt E)).filter (fun q => Nat.Prime q ∧ q * q ≤ n ∧ q ∣ n)).card = 0 ↔ Nat.Prime n := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun hempty => by
    by_contra hnp
    set q := n.minFac; have hq_pr := Nat.minFac_prime (by linarith : n ≠ 1)
    have hq_sq : q * q ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self (by linarith) hnp
    exact hempty q (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, Nat.le_sqrt.mpr (le_trans hq_sq hnE)⟩, hq_pr, hq_sq, Nat.minFac_dvd n⟩),
    fun hpr q hq => by
      obtain ⟨_, hq_pr, hq_sq, hq_dvd⟩ := Finset.mem_filter.mp hq
      have heq := (Nat.prime_dvd_prime_iff_eq hq_pr hpr).mp hq_dvd
      have hq2 := hq_pr.two_le; rw [heq] at hq_sq hq2; nlinarith⟩

def rawStrikeHits (E : ℕ) (W_win : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (omcLowerPrimes W_win).filter (fun p => q * q ≤ E - p ∧ q ∣ E - p)

/-- **`R8.1-GUARD-GB2`:** Disjoint `#067` LPF obeys `|A_miss| ≤ |𝒫_low|`, while raw strikes overcount by `∑ (m_E^+(p)-1)`. -/
theorem r8_1_guard_gb2_disjoint_vs_raw_strike {E : ℕ} {W_win : Finset ℕ}
    (hwin : ∀ a ∈ W_win, a + 2 ≤ E) :
    let Q := (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime
    (omcMissSet E W_win).card ≤ (omcLowerPrimes W_win).card ∧
    ((omcWitnessPA E W_win).Nonempty ↔ (omcMissSet E W_win).card < (omcLowerPrimes W_win).card) ∧
    (∑ q ∈ Q, (rawStrikeHits E W_win q).card) =
      (omcMissSet E W_win).card + ∑ p ∈ omcMissSet E W_win, (properUpperShadowMult E p - 1) := by
  intro Q
  have hcons := (omc_six_cardinality_conservation E W_win).1
  have hswap : (∑ q ∈ Q, (rawStrikeHits E W_win q).card) = ∑ p ∈ omcLowerPrimes W_win, properUpperShadowMult E p := by
    have hite : ∀ q : ℕ, (if Nat.Prime q then (rawStrikeHits E W_win q).card else 0) =
        ∑ p ∈ omcLowerPrimes W_win, (if Nat.Prime q ∧ q * q ≤ E - p ∧ q ∣ E - p then 1 else 0) := fun q => by
      unfold rawStrikeHits; rw [Finset.card_filter]; by_cases hpq : Nat.Prime q <;> simp [hpq]
    simp only [Q, Finset.sum_filter]; rw [Finset.sum_congr rfl (fun q _ => hite q), Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => by unfold properUpperShadowMult; rw [Finset.card_filter]
  have hdisj : Disjoint (omcWitnessPA E W_win) (omcMissSet E W_win) :=
    Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hunion : omcWitnessPA E W_win ∪ omcMissSet E W_win = omcLowerPrimes W_win := by
    ext p; simp only [Finset.mem_union, omcWitnessPA, omcMissSet, omcLowerPrimes, Finset.mem_filter]; tauto
  have hpa_zero : ∑ p ∈ omcWitnessPA E W_win, properUpperShadowMult E p = 0 :=
    Finset.sum_eq_zero fun p hp => by
      have hu2 : 2 ≤ E - p := by have := hwin p (Finset.mem_filter.mp hp).1; zify [show p ≤ E by linarith] at this ⊢; linarith
      exact (properUpperShadowMult_eq_zero_iff_prime hu2 (Nat.sub_le E p)).mpr (Finset.mem_filter.mp hp).2.2
  have hmiss_ge : ∀ p ∈ omcMissSet E W_win, 1 ≤ properUpperShadowMult E p := fun p hp => by
    have hu2 : 2 ≤ E - p := by have := hwin p (Finset.mem_filter.mp hp).1; zify [show p ≤ E by linarith] at this ⊢; linarith
    exact Nat.pos_of_ne_zero (mt (properUpperShadowMult_eq_zero_iff_prime hu2 (Nat.sub_le E p)).mp
      (Finset.mem_filter.mp hp).2.2)
  have hlt_iff : (omcWitnessPA E W_win).Nonempty ↔ (omcMissSet E W_win).card < (omcLowerPrimes W_win).card := by
    rw [← Finset.card_pos]; exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hsum_raw : (∑ q ∈ Q, (rawStrikeHits E W_win q).card) =
      (omcMissSet E W_win).card + ∑ p ∈ omcMissSet E W_win, (properUpperShadowMult E p - 1) := by
    rw [hswap, ← hunion, Finset.sum_union hdisj, hpa_zero, zero_add,
      Finset.sum_congr rfl (fun p hp => (Nat.add_sub_of_le (hmiss_ge p hp)).symm),
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  exact ⟨by linarith, hlt_iff, hsum_raw⟩

-- Section 2: Bilateral `CC = bothComposite M`, `odd_factor_coordinates` & Census
def primitiveRows (M : ℕ) : Finset ℕ := (Finset.Ico 2 M).filter fun a => (2 * M).Coprime a
def offDiagonalWinners (M : ℕ) : Finset ℕ := (primitiveRows M).filter fun a => a.Prime ∧ (2 * M - a).Prime
def bothComposite (M : ℕ) : Finset ℕ := (primitiveRows M).filter fun a => ¬ a.Prime ∧ ¬ (2 * M - a).Prime
private def cayleyEndpoints (M : ℕ) : Finset ℕ := (Finset.Icc 2 (2 * M - 2)).filter fun a => (2 * M).Coprime a

theorem primitiveRows_coprime_arms {M a : ℕ} (ha : a ∈ primitiveRows M) :
    2 ≤ a ∧ a < M ∧ a ≤ 2 * M ∧ a % 2 = 1 ∧ (2 * M - a) % 2 = 1 ∧
    Nat.Coprime a (2 * M - a) ∧ Disjoint a.primeFactors (2 * M - a).primeFactors ∧
    (∀ q : ℕ, Nat.Prime q → ¬ (q ∣ a ∧ q ∣ 2 * M - a)) := by
  obtain ⟨hico, hcop⟩ := Finset.mem_filter.mp ha; obtain ⟨ha2, haM⟩ := Finset.mem_Ico.mp hico
  have ha2M : a ≤ 2 * M := by linarith
  have ha_odd : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · exfalso; exact absurd (Nat.dvd_gcd ⟨M, rfl⟩ (Nat.dvd_of_mod_eq_zero h0)) (by rw [hcop.gcd_eq_one]; norm_num)
    · exact h1
  have hu_odd : (2 * M - a) % 2 = 1 := by
    have hadd : (a % 2 + (2 * M - a) % 2) % 2 = (2 * M) % 2 := by rw [← Nat.add_mod, Nat.add_sub_cancel' ha2M]
    rw [ha_odd, Nat.mul_mod_right] at hadd
    rcases Nat.mod_two_eq_zero_or_one (2 * M - a) with h0 | h1
    · rw [h0] at hadd; cases hadd
    · exact h1
  have hcop_arms : Nat.Coprime a (2 * M - a) := Nat.coprime_of_dvd' fun q _ hqa hqu =>
    hcop.gcd_eq_one ▸ Nat.dvd_gcd ((Nat.add_sub_cancel' ha2M) ▸ dvd_add hqa hqu) hqa
  have hdisj : Disjoint a.primeFactors (2 * M - a).primeFactors := Finset.disjoint_left.mpr fun q h1 h2 =>
    (Nat.prime_of_mem_primeFactors h1).not_dvd_one
      (hcop_arms.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h2))
  exact ⟨ha2, haM, ha2M, ha_odd, hu_odd, hcop_arms, hdisj,
    fun q hqp ⟨h1, h2⟩ => hqp.not_dvd_one (hcop_arms.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)⟩

theorem bothComposite_distinct_lpf_and_gpf {M a : ℕ} (ha : a ∈ bothComposite M) :
    a.minFac ≠ (2 * M - a).minFac ∧ gpfMaxSupport a ≠ gpfMaxSupport (2 * M - a) := by
  have hp := primitiveRows_coprime_arms (Finset.mem_filter.mp ha).1
  have hu2 : 2 ≤ 2 * M - a := by zify [hp.2.2.1] at hp ⊢; linarith [hp.2.1]
  have hg1 := gpfMaxSupport_spec_of_ge_two hp.1; have hg2 := gpfMaxSupport_spec_of_ge_two hu2
  exact ⟨fun heq => hp.2.2.2.2.2.2.2 a.minFac (Nat.minFac_prime (by linarith [hp.1]))
      ⟨Nat.minFac_dvd a, heq ▸ Nat.minFac_dvd (2 * M - a)⟩,
    fun heq => hp.2.2.2.2.2.2.2 (gpfMaxSupport a) hg1.1 ⟨hg1.2.1, heq ▸ hg2.2.1⟩⟩

theorem odd_factor_coordinates {u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) (h : u ≤ v) :
    let c := (u + v) / 2; let d := (v - u) / 2
    c - d = u ∧ c + d = v ∧ 2 * c = u + v ∧ c ^ 2 = u * v + d ^ 2 ∧
    u * v = 2 * endpointSumFromTo d c - (d + c) ∧
    ((u * v : ℕ) : ℤ) = sHat (d : ℤ) (c : ℤ) - ((d : ℤ) + c) := by
  dsimp only; set c := (u + v) / 2; set d := (v - u) / 2
  have hdiff_even : (v - u) % 2 = 0 := by
    have hadd : (u % 2 + (v - u) % 2) % 2 = v % 2 := by rw [← Nat.add_mod, Nat.add_sub_cancel' h]
    rw [hu, hv] at hadd; rcases Nat.mod_two_eq_zero_or_one (v - u) with h0 | h1
    · exact h0
    · rw [h1] at hadd; cases hadd
  have hc2 : 2 * c = u + v := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hu, hv]))
  have hd2 : 2 * d = v - u := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiff_even)
  have hsub_add := Nat.sub_add_cancel h
  have hcu : c = u + d := by linarith
  have hvc : v = c + d := by linarith
  have hsq : c ^ 2 = u * v + d ^ 2 := by rw [hvc, hcu]; ring
  have hdc : d ≤ c := by linarith
  have hle_sq : d * d ≤ c * c := Nat.mul_le_mul hdc hdc
  have hmul_eq : c * c - d * d = u * v := by
    rw [pow_two, pow_two] at hsq; exact Nat.sub_eq_of_eq_add hsq
  have hsh_eq : ((u * v : ℕ) : ℤ) = sHat (d : ℤ) (c : ℤ) - ((d : ℤ) + c) := by
    rw [← hmul_eq, Int.ofNat_sub hle_sq]; push_cast; unfold sHat; ring
  exact ⟨by rw [hcu, Nat.add_sub_cancel], hvc.symm, hc2, hsq, hmul_eq ▸ (diff_sq_eq_two_mul_endpointSumFromTo_sub_safe hdc).1, hsh_eq⟩

theorem bilateral_cc_odd_factor_wave_sum {M a d₁ u₁ d₂ u₂ : ℕ} (ha : a ∈ bothComposite M)
    (hd₁ : d₁ % 2 = 1) (hu₁ : u₁ % 2 = 1) (hle₁ : d₁ ≤ u₁) (hprod₁ : a = d₁ * u₁)
    (hd₂ : d₂ % 2 = 1) (hu₂ : u₂ % 2 = 1) (hle₂ : d₂ ≤ u₂) (hprod₂ : 2 * M - a = d₂ * u₂) :
    let c₁ := (d₁ + u₁) / 2; let r₁ := (u₁ - d₁) / 2
    let c₂ := (d₂ + u₂) / 2; let r₂ := (u₂ - d₂) / 2
    c₁ ^ 2 - r₁ ^ 2 = 2 * endpointSumFromTo r₁ c₁ - (r₁ + c₁) ∧
    c₂ ^ 2 - r₂ ^ 2 = 2 * endpointSumFromTo r₂ c₂ - (r₂ + c₂) ∧
    (c₁ ^ 2 - r₁ ^ 2) + (c₂ ^ 2 - r₂ ^ 2) = 2 * M ∧ Nat.Coprime (d₁ * u₁) (d₂ * u₂) := by
  have hp := primitiveRows_coprime_arms (Finset.mem_filter.mp ha).1
  have h1 := odd_factor_coordinates hd₁ hu₁ hle₁; have h2 := odd_factor_coordinates hd₂ hu₂ hle₂
  set c₁ := (d₁ + u₁) / 2; set r₁ := (u₁ - d₁) / 2; set c₂ := (d₂ + u₂) / 2; set r₂ := (u₂ - d₂) / 2
  have eq1 : c₁ ^ 2 - r₁ ^ 2 = d₁ * u₁ := by zify [show r₁ ^ 2 ≤ c₁ ^ 2 by nlinarith [h1.2.2.2.1]] at h1 ⊢; linarith [h1.2.2.2.1]
  have eq2 : c₂ ^ 2 - r₂ ^ 2 = d₂ * u₂ := by zify [show r₂ ^ 2 ≤ c₂ ^ 2 by nlinarith [h2.2.2.2.1]] at h2 ⊢; linarith [h2.2.2.2.1]
  exact ⟨eq1.trans h1.2.2.2.2.1, eq2.trans h2.2.2.2.2.1,
    by rw [eq1, eq2, ← hprod₁, ← hprod₂, Nat.add_sub_of_le hp.2.2.1],
    by rw [← hprod₁, ← hprod₂]; exact hp.2.2.2.2.2.1⟩

private theorem endpointFold {M : ℕ} (hM : 2 ≤ M) (P : ℕ → Prop) [DecidablePred P] :
    ((cayleyEndpoints M).filter P).card =
      ((primitiveRows M).filter P).card + ((primitiveRows M).filter (fun a => P (2 * M - a))).card := by
  let S := (cayleyEndpoints M).filter P
  have hmid : ¬ (2 * M).Coprime M := fun h => by
    have h1 : M = 1 := Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_left M 2) dvd_rfl); linarith
  have h2M2 : 2 ≤ 2 * M := by linarith
  have hleft : S.filter (· < M) = (primitiveRows M).filter P := by
    ext a; simp only [S, cayleyEndpoints, primitiveRows, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨fun ⟨⟨⟨⟨ha2, _⟩, hc⟩, hp⟩, hlt⟩ => ⟨⟨⟨ha2, hlt⟩, hc⟩, hp⟩,
      fun ⟨⟨⟨ha2, hlt⟩, hc⟩, hp⟩ => ⟨⟨⟨⟨ha2, by zify [h2M2]; linarith⟩, hc⟩, hp⟩, hlt⟩⟩
  have hright : (S.filter (fun a => ¬ a < M)).card = ((primitiveRows M).filter (fun a => P (2 * M - a))).card := by
    apply Finset.card_bij' (fun a _ => 2 * M - a) (fun a _ => 2 * M - a)
    · intro a ha; simp only [S, cayleyEndpoints, primitiveRows, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at *
      obtain ⟨⟨⟨⟨_, ha_hi⟩, hc⟩, hp⟩, hnm⟩ := ha
      have ha_le : a ≤ 2 * M := le_trans ha_hi (Nat.sub_le (2 * M) 2)
      have hMlt : M < a := lt_of_le_of_ne (Nat.le_of_not_gt hnm) (fun he => hmid (he.symm ▸ hc))
      exact ⟨⟨⟨by zify [h2M2] at ha_hi; zify [ha_le]; linarith, by zify [ha_le]; linarith⟩,
        (Nat.coprime_self_sub_right ha_le).mpr hc⟩, by rwa [Nat.sub_sub_self ha_le]⟩
    · intro a ha; simp only [S, cayleyEndpoints, primitiveRows, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at *
      obtain ⟨⟨⟨ha2, haM⟩, hc⟩, hp⟩ := ha; have ha_le : a ≤ 2 * M := by linarith
      exact ⟨⟨⟨⟨by zify [ha_le]; linarith, Nat.sub_le_sub_left ha2 (2 * M)⟩,
        (Nat.coprime_self_sub_right ha_le).mpr hc⟩, hp⟩, by zify [ha_le]; linarith⟩
    · intro a ha; exact Nat.sub_sub_self (le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1).2 (Nat.sub_le (2 * M) 2))
    · intro a ha; exact Nat.sub_sub_self (by linarith [(Finset.mem_Ico.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp ha).1).1).2])
  rw [← hleft, ← hright]; exact (Finset.card_filter_add_card_filter_not (s := S) (fun a => a < M)).symm

private theorem primeEndpointCount {M : ℕ} (hM : 2 ≤ M) :
    ((cayleyEndpoints M).filter Nat.Prime).card + (2 * M).primeFactors.card =
      ((Finset.range (2 * M - 1)).filter Nat.Prime).card := by
  let P := (Finset.range (2 * M - 1)).filter Nat.Prime
  have h1_lt : ∀ a : ℕ, a < 2 * M - 1 ↔ a ≤ 2 * M - 2 := fun a => by
    have : 2 * M - 1 = (2 * M - 2) + 1 := by zify [show 2 ≤ 2 * M by linarith, show 1 ≤ 2 * M by linarith]; ring
    rw [this, Nat.lt_succ_iff]
  have hp : P.filter (fun a => ¬ a ∣ 2 * M) = (cayleyEndpoints M).filter Nat.Prime := by
    ext a; simp only [P, cayleyEndpoints, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hh, ha⟩, hn⟩ => ⟨⟨⟨ha.two_le, (h1_lt a).mp hh⟩, (ha.coprime_iff_not_dvd.mpr hn).symm⟩, ha⟩,
      fun ⟨⟨⟨_, hh⟩, hc⟩, ha⟩ => ⟨⟨(h1_lt a).mpr hh, ha⟩, ha.coprime_iff_not_dvd.mp hc.symm⟩⟩
  have hd : P.filter (· ∣ 2 * M) = (2 * M).primeFactors := by
    ext a; simp only [P, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    refine ⟨fun ⟨⟨_, ha⟩, h⟩ => ⟨ha, h, by linarith⟩, fun ⟨ha, h, _⟩ => ?_⟩
    have ha_le : a ≤ M := (ha.dvd_mul.mp h).elim
      (fun h2 => le_trans (Nat.le_of_dvd (by norm_num) h2) hM) (Nat.le_of_dvd (by linarith))
    exact ⟨⟨by zify [show 1 ≤ 2 * M by linarith]; linarith, ha⟩, h⟩
  rw [← hp, ← hd, Nat.add_comm]; exact Finset.card_filter_add_card_filter_not (s := P) (· ∣ 2 * M)

theorem offDiagonalCensus_and_overlap_credit {M : ℕ} (hM : 2 ≤ M) :
    ((offDiagonalWinners M).card + (primitiveRows M).card + (2 * M).primeFactors.card =
      ((Finset.range (2 * M - 1)).filter Nat.Prime).card + (bothComposite M).card) ∧
    (∀ T : Finset ℕ, T ⊆ bothComposite M →
      (primitiveRows M).card + (2 * M).primeFactors.card <
        ((Finset.range (2 * M - 1)).filter Nat.Prime).card + T.card →
      (offDiagonalWinners M).Nonempty ∧ HasGoldbachPair (2 * M)) := by
  have hcons := (omc_six_cardinality_conservation (2 * M) (primitiveRows M)).2
  have hf := endpointFold hM Nat.Prime; have hp := primeEndpointCount hM
  have hmain : (offDiagonalWinners M).card + (primitiveRows M).card + (2 * M).primeFactors.card =
      ((Finset.range (2 * M - 1)).filter Nat.Prime).card + (bothComposite M).card := by
    change (offDiagonalWinners M).card + (primitiveRows M).card =
      (omcLowerPrimes (primitiveRows M)).card + (omcUpperPrimes (2 * M) (primitiveRows M)).card +
        (bothComposite M).card at hcons
    unfold omcLowerPrimes omcUpperPrimes at hcons; linarith
  refine ⟨hmain, fun T hT hlt => ?_⟩
  have hTle := Finset.card_le_card hT
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by linarith : 0 < (offDiagonalWinners M).card)
  obtain ⟨ha_p, hap, hup⟩ := Finset.mem_filter.mp ha; have hpr := primitiveRows_coprime_arms ha_p
  exact ⟨⟨a, ha⟩, ⟨a, hpr.1, by rw [Nat.mul_div_right M (by norm_num)]; exact hpr.2.1.le, hap, hup⟩⟩

-- Section 3: Refined Universal `R_3` Second-Composite Ceilings & `R8.2-GUARD-SW1`
theorem witness_sum_at_floor {b u v : ℕ} (hu : b ≤ u) (hv : b ≤ v) : b * (u + v) ≤ u * v + b ^ 2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hu; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hv
  nlinarith [Nat.zero_le (i * j)]
theorem r3_second_composite_universal_ceilings {d v₁ v₂ : ℕ}
    (hd : 3 ≤ d) (hv₁ : d ≤ v₁) (hv₂ : v₁ ≤ v₂) :
    let u_cof := v₁ * v₂
    2 * (v₁ + v₂) ≤ u_cof + 3 ∧ 3 * (v₁ + v₂) ≤ u_cof + 9 ∧ d * (v₁ + v₂) ≤ u_cof + d ^ 2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_trans hd hv₁)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_trans hd hv₁) hv₂)
  exact ⟨by nlinarith [Nat.zero_le (i * j)], by nlinarith [Nat.zero_le (i * j)],
    witness_sum_at_floor hv₁ (le_trans hv₁ hv₂)⟩
theorem r3_second_composite_fits_half_target {E M r d v₁ v₂ : ℕ}
    (hMR : M + r ≤ E) (hprod : M + r = d * (v₁ * v₂)) (hd : 3 ≤ d) (hv₁ : d ≤ v₁) (hv₂ : v₁ ≤ v₂) :
    6 * (v₁ + v₂) ≤ E + 9 ∧ v₁ + v₂ ≤ E / 2 := by
  have hc := r3_second_composite_universal_ceilings hd hv₁ hv₂; dsimp only at hc
  have hd_le := Nat.mul_le_mul_right (v₁ * v₂) hd
  have hv1_3 := le_trans hd hv₁; have hv2_3 := le_trans hv1_3 hv₂
  have hv12 : 9 ≤ v₁ * v₂ := by nlinarith
  have hE27 : 27 ≤ E := by nlinarith
  have hdm := Nat.div_add_mod E 2; have hmod := Nat.mod_lt E (by norm_num : 0 < 2)
  have h6 : 6 * (v₁ + v₂) ≤ E + 9 := by nlinarith [hc.2.1, hprod, hMR, hd_le]
  have hE2 : 13 ≤ E / 2 := by linarith
  exact ⟨h6, by linarith⟩
theorem r8_2_guard_sw1_skewed_cofactor_bounds :
    (∀ v₁ v₂ : ℕ, v₁ ≤ v₂ → (v₁ + v₂) ^ 2 = 4 * (v₁ * v₂) + (v₂ - v₁) ^ 2 ∧ 4 * (v₁ * v₂) ≤ (v₁ + v₂) ^ 2) ∧
    (∀ d v₂ : ℕ, 3 ≤ d → 10 ≤ v₂ → 4 * (d * (3 * v₂) / d) < (3 + v₂) ^ 2 ∧ 3 * (3 + v₂) ≤ 3 * v₂ + 9) :=
  ⟨fun v₁ v₂ h => ⟨by zify [h]; ring, by nlinarith [Nat.zero_le ((v₂ - v₁) ^ 2)]⟩,
   fun d v₂ hd hv₂ => by rw [Nat.mul_div_right (3 * v₂) (by linarith)]; exact ⟨by nlinarith, by linarith⟩⟩
-- Section 4: `phase_of_shift` Primorial-Aligned Donor Return Preservation
def goldbachDonors (F : ℕ) : Finset ℕ := (Finset.Icc 2 F).filter (fun x => x.Prime ∧ (F - x).Prime)
theorem phase_of_shift {F E x q : ℕ} (hx : x ≤ F) (hF : F ≤ E) (hq : q ∣ E - F) :
    q ∣ E - x ↔ q ∣ F - x := by
  have heq : E - x = (E - F) + (F - x) := by zify [hx, hF, le_trans hx hF]; ring
  rw [heq]; exact Nat.dvd_add_right hq
theorem primorial_aligned_donor_coprime_preservation {F E x m : ℕ}
    (hx : x ≤ F) (hF : F ≤ E) (hm : m ∣ E - F) (hcop : Nat.Coprime (F - x) m) :
    Nat.Coprime (E - x) m :=
  Nat.coprime_of_dvd' fun _ _ hqEx hqm =>
    hcop.gcd_eq_one ▸ Nat.dvd_gcd ((phase_of_shift hx hF (dvd_trans hqm hm)).mp hqEx) hqm
theorem primorial_aligned_donor_prime_clearance {F E x m : ℕ}
    (hx : x ∈ goldbachDonors F) (hF : F ≤ E) (hm : m ∣ E - F) :
    (∀ q : ℕ, Nat.Prime q → q ∣ m → ¬ (q ∣ F - x) → ¬ (q ∣ E - x)) ∧
    (Nat.Coprime (F - x) m → ∀ q : ℕ, Nat.Prime q → q ∣ m → ¬ (q ∣ E - x)) := by
  have hxF := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  exact ⟨fun _ _ hqm hnd hqe => hnd ((phase_of_shift hxF hF (dvd_trans hqm hm)).mp hqe),
    fun hcop q hqp hqm hqe =>
      hqp.not_dvd_one ((primorial_aligned_donor_coprime_preservation hxF hF hm hcop).gcd_eq_one ▸
        Nat.dvd_gcd hqe hqm)⟩
-- Section 5: Combined Shadow Band (`A.10`), One-Arm Ratchet, `E ↦ E + 2` & `#128`
def shadowDeltaMinus (q a : ℕ) : ℕ := if q * q ≤ a then ((wOrthZ q a + 1) / (q : ℤ)).toNat else 0
def shadowDeltaPlus (E q a : ℕ) : ℕ := shadowDeltaMinus q (E - a)
theorem shadowDeltaMinus_eq_ite {q a : ℕ} (hq : 1 ≤ q) :
    shadowDeltaMinus q a = if q * q ≤ a ∧ q ∣ a then 1 else 0 := by
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by linarith)
  by_cases hsq : q * q ≤ a <;> by_cases hdvd : q ∣ a <;>
    simp [shadowDeltaMinus, wOrthZ_eq_ite_dvd, hsq, hdvd, Int.ediv_self hq0]
def shadowMMinus (E a : ℕ) : ℕ := ∑ q ∈ (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime, shadowDeltaMinus q a
def shadowMPlus (E a : ℕ) : ℕ := ∑ q ∈ (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime, shadowDeltaPlus E q a
def shadowExcess (m : ℕ) : ℕ := m - 1
def shadowS (m : ℕ) : ℕ := m - shadowExcess m
theorem shadowMPlus_eq_properUpperShadowMult (E a : ℕ) : shadowMPlus E a = properUpperShadowMult E a := by
  unfold shadowMPlus shadowDeltaPlus properUpperShadowMult
  rw [Finset.sum_congr rfl (fun q hq => shadowDeltaMinus_eq_ite (Finset.mem_filter.mp hq).2.one_le), ← Finset.card_filter]
  congr 1; ext q; simp only [Finset.mem_filter, and_assoc]
theorem shadowMMinus_eq_zero_iff_prime {E a : ℕ} (ha2 : 2 ≤ a) (haE : a ≤ E) :
    shadowMMinus E a = 0 ↔ Nat.Prime a := by
  unfold shadowMMinus
  rw [Finset.sum_congr rfl (fun q hq => shadowDeltaMinus_eq_ite (Finset.mem_filter.mp hq).2.one_le), ← Finset.card_filter]
  have hsub : ((Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime).filter (fun q => q * q ≤ a ∧ q ∣ a) =
      (Finset.Icc 2 (Nat.sqrt E)).filter (fun q => Nat.Prime q ∧ q * q ≤ a ∧ q ∣ a) := by
    ext q; simp only [Finset.mem_filter, and_assoc]
  rw [hsub]; exact properUpperShadowMult_eq_zero_iff_prime ha2 haE
theorem shadowMPlus_eq_zero_iff_prime {E a : ℕ} (haE : a + 2 ≤ E) :
    shadowMPlus E a = 0 ↔ Nat.Prime (E - a) := by
  rw [shadowMPlus_eq_properUpperShadowMult]
  exact properUpperShadowMult_eq_zero_iff_prime
    (by zify [show a ≤ E by linarith] at haE ⊢; linarith) (Nat.sub_le E a)
theorem shadowS_minus_plus_eq {E a : ℕ} (ha2 : 2 ≤ a) (haE : a + 2 ≤ E) :
    shadowS (shadowMMinus E a) = (if Nat.Prime a then 0 else 1) ∧
    shadowS (shadowMPlus E a) = (if Nat.Prime (E - a) then 0 else 1) := by
  have hs_eq : ∀ m : ℕ, shadowS m = if m = 0 then 0 else 1 := fun m => by cases m <;> simp [shadowS, shadowExcess]
  rw [hs_eq, hs_eq]
  have hm := shadowMMinus_eq_zero_iff_prime ha2 (by linarith); have hp := shadowMPlus_eq_zero_iff_prime haE
  by_cases h1 : Nat.Prime a <;> by_cases h2 : Nat.Prime (E - a) <;> simp_all
def phiShEval (E : ℕ) (W_win : Finset ℕ) (uMinus uPlus : ℤ) (chiral : Bool) : ℤ :=
  ∑ a ∈ W_win, (if chiral then chi4Sign a else 1) * uMinus ^ shadowMMinus E a * uPlus ^ shadowMPlus E a

theorem phiShEval_six_cardinalities_and_quadrants {E : ℕ} {W_win : Finset ℕ}
    (hwin : ∀ a ∈ W_win, 2 ≤ a ∧ a + 2 ≤ E) :
    phiShEval E W_win 0 0 false = (omcWitnessPA E W_win).card ∧
    phiShEval E W_win 0 0 true = omcChiralSignedCount E W_win ∧
    phiShEval E W_win 0 1 false = (omcLowerPrimes W_win).card ∧
    phiShEval E W_win 1 0 false = (omcUpperPrimes E W_win).card ∧
    phiShEval E W_win 1 1 false = W_win.card ∧
    phiShEval E W_win 0 1 false - phiShEval E W_win 0 0 false = (omcMissSet E W_win).card ∧
    phiShEval E W_win 1 0 false - phiShEval E W_win 0 0 false =
      ((W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a))).card : ℤ) ∧
    phiShEval E W_win 1 1 false - phiShEval E W_win 0 1 false -
      phiShEval E W_win 1 0 false + phiShEval E W_win 0 0 false = (omcCCSet E W_win).card ∧
    W_win.filter (fun a => shadowMMinus E a = 0 ∧ shadowMPlus E a = 0) = omcWitnessPA E W_win ∧
    W_win.filter (fun a => shadowMMinus E a = 0 ∧ 1 ≤ shadowMPlus E a) = omcMissSet E W_win ∧
    W_win.filter (fun a => 1 ≤ shadowMMinus E a ∧ shadowMPlus E a = 0) =
      W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a)) ∧
    W_win.filter (fun a => 1 ≤ shadowMMinus E a ∧ 1 ≤ shadowMPlus E a) = omcCCSet E W_win := by
  have hz0 : ∀ m : ℕ, (0 : ℤ) ^ m = if m = 0 then 1 else 0 := fun m => by cases m <;> simp
  have hq : ∀ a ∈ W_win, ((shadowMMinus E a = 0 ↔ Nat.Prime a) ∧ (shadowMPlus E a = 0 ↔ Nat.Prime (E - a)) ∧
      (1 ≤ shadowMMinus E a ↔ ¬ Nat.Prime a) ∧ (1 ≤ shadowMPlus E a ↔ ¬ Nat.Prime (E - a))) := fun a ha => by
    have hm := shadowMMinus_eq_zero_iff_prime (E := E) (hwin a ha).1 (by linarith [(hwin a ha).2])
    have hp := shadowMPlus_eq_zero_iff_prime (hwin a ha).2
    exact ⟨hm, hp, by rw [Nat.one_le_iff_ne_zero, ne_eq, hm], by rw [Nat.one_le_iff_ne_zero, ne_eq, hp]⟩
  have h00_ind : ∀ a ∈ W_win, (0 : ℤ) ^ shadowMMinus E a * (0 : ℤ) ^ shadowMPlus E a =
      if Nat.Prime a ∧ Nat.Prime (E - a) then 1 else 0 := fun a ha => by
    rw [hz0, hz0]; have := (hq a ha).1; have := (hq a ha).2.1
    by_cases h1 : Nat.Prime a <;> by_cases h2 : Nat.Prime (E - a) <;> simp_all
  have h00_f : phiShEval E W_win 0 0 false = (omcWitnessPA E W_win).card := by
    unfold phiShEval omcWitnessPA; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [h00_ind a ha]; by_cases hp : Nat.Prime a ∧ Nat.Prime (E - a) <;> simp [hp]
  have h00_t : phiShEval E W_win 0 0 true = omcChiralSignedCount E W_win := by
    unfold phiShEval omcChiralSignedCount omcWitnessPA; simp only [↓reduceIte, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a ha => by rw [mul_assoc, h00_ind a ha]; by_cases hp : Nat.Prime a ∧ Nat.Prime (E - a) <;> simp [hp]
  have h01_f : phiShEval E W_win 0 1 false = (omcLowerPrimes W_win).card := by
    unfold phiShEval omcLowerPrimes
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, one_pow, mul_one, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [hz0]; have := (hq a ha).1; by_cases h1 : Nat.Prime a <;> simp_all
  have h10_f : phiShEval E W_win 1 0 false = (omcUpperPrimes E W_win).card := by
    unfold phiShEval omcUpperPrimes
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, one_pow, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [hz0]; have := (hq a ha).2.1; by_cases h2 : Nat.Prime (E - a) <;> simp_all
  have h11_f : phiShEval E W_win 1 1 false = W_win.card := by unfold phiShEval; simp
  have hcons := omc_six_cardinality_conservation E W_win
  have hB : (omcUpperPrimes E W_win).card = (omcWitnessPA E W_win).card +
      (W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a))).card := by
    have hd : Disjoint (omcWitnessPA E W_win) (W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a))) :=
      Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hu : omcWitnessPA E W_win ∪ W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a)) = omcUpperPrimes E W_win := by
      ext a; simp only [Finset.mem_union, omcWitnessPA, omcUpperPrimes, Finset.mem_filter]; tauto
    rw [← hu, Finset.card_union_of_disjoint hd]
  refine ⟨h00_f, h00_t, h01_f, h10_f, h11_f,
    by have := congrArg (fun n : ℕ => (n : ℤ)) hcons.1; push_cast at this; linarith,
    by have := congrArg (fun n : ℕ => (n : ℤ)) hB; push_cast at this; linarith,
    by have := congrArg (fun n : ℕ => (n : ℤ)) hcons.2; push_cast at this; linarith, ?_, ?_, ?_, ?_⟩
  · ext a; simp only [omcWitnessPA, Finset.mem_filter]; exact ⟨fun ⟨ha, h⟩ => ⟨ha, (hq a ha).1.mp h.1, (hq a ha).2.1.mp h.2⟩,
      fun ⟨ha, h⟩ => ⟨ha, (hq a ha).1.mpr h.1, (hq a ha).2.1.mpr h.2⟩⟩
  · ext a; simp only [omcMissSet, Finset.mem_filter]; exact ⟨fun ⟨ha, h⟩ => ⟨ha, (hq a ha).1.mp h.1, (hq a ha).2.2.2.mp h.2⟩,
      fun ⟨ha, h⟩ => ⟨ha, (hq a ha).1.mpr h.1, (hq a ha).2.2.2.mpr h.2⟩⟩
  · ext a; simp only [Finset.mem_filter]; exact ⟨fun ⟨ha, h⟩ => ⟨ha, (hq a ha).2.2.1.mp h.1, (hq a ha).2.1.mp h.2⟩,
      fun ⟨ha, h⟩ => ⟨ha, (hq a ha).2.2.1.mpr h.1, (hq a ha).2.1.mpr h.2⟩⟩
  · ext a; simp only [omcCCSet, Finset.mem_filter]; exact ⟨fun ⟨ha, h⟩ => ⟨ha, (hq a ha).2.2.1.mp h.1, (hq a ha).2.2.2.mp h.2⟩,
      fun ⟨ha, h⟩ => ⟨ha, (hq a ha).2.2.1.mpr h.1, (hq a ha).2.2.2.mpr h.2⟩⟩

def middleIndices (P : ℕ) : Finset ℕ := Finset.Icc (P / 8) (3 * P / 8)
def oddSlot (i : ℕ) : ℕ := 3 + 2 * i
def forwardBitmapIndicator (H i : ℕ) : ℕ := if oddSlot i ≤ H ∧ Nat.Prime (oddSlot i) then 1 else 0

theorem middleIndices_eq_forwardBitmapStepping (P : ℕ) :
    middleIndices P = Goldbach.Research.ForwardBitmapStepping.middleIndices P := rfl

theorem oddSlot_eq_forwardBitmapStepping (i : ℕ) :
    oddSlot i = Goldbach.Research.ForwardBitmapStepping.oddSlot i := rfl

theorem forwardBitmapIndicator_eq_forwardBitmapBit {P i : ℕ} (hi : oddSlot i ≤ P) :
    forwardBitmapIndicator P i = Goldbach.Research.ForwardBitmapStepping.forwardBitmapBit P i := by
  unfold forwardBitmapIndicator Goldbach.Research.ForwardBitmapStepping.forwardBitmapBit
    PrimePulseGenerator.FTDMPrimeSourceGenerator.tdmEndpointPulse
  change (if oddSlot i ≤ P ∧ Nat.Prime (oddSlot i) then 1 else 0) =
    ∏ q ∈ PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset P.sqrt,
      PrimePulseGenerator.FTDMPrimeSourceGenerator.tdmSquareOnsetFactor q (oddSlot i)
  have hodd3 : 3 ≤ oddSlot i := by unfold oddSlot; linarith
  by_cases hp : Nat.Prime (oddSlot i)
  · simp only [hi, hp, and_self, ↓reduceIte]
    symm
    refine Finset.prod_eq_one fun q hq => ?_
    obtain ⟨_, hq_pr⟩ :=
      PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hq
    unfold PrimePulseGenerator.FTDMPrimeSourceGenerator.tdmSquareOnsetFactor
    have hnot : ¬ (q * q ≤ oddSlot i ∧ oddSlot i % q = 0) := by
      rintro ⟨hq_sq, hmod0⟩
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod0) with rfl | rfl
      · exact hq_pr.ne_one rfl
      · have hq2 := hq_pr.two_le; nlinarith
    simp [hnot]
  · simp only [hp, and_false, ↓reduceIte]
    symm
    set n := oddSlot i
    set q := n.minFac
    have hn1 : n ≠ 1 := by linarith
    have hq_pr : Nat.Prime q := Nat.minFac_prime hn1
    have hq_dvd : q ∣ n := Nat.minFac_dvd n
    have hq_sq : q * q ≤ n := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by linarith) hp
    have hq_mem : q ∈ PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset P.sqrt :=
      PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mpr
        ⟨Nat.le_sqrt.mpr (le_trans hq_sq hi), hq_pr⟩
    refine Finset.prod_eq_zero hq_mem ?_
    unfold PrimePulseGenerator.FTDMPrimeSourceGenerator.tdmSquareOnsetFactor
    simp [hq_sq, Nat.mod_eq_zero_of_dvd hq_dvd]

private theorem oddSlot_le_of_mem_middle {P i : ℕ} (h5 : 5 ≤ P) (hodd : P % 2 = 1) (hi : i ≤ 3 * P / 8) : oddSlot i ≤ P := by
  unfold oddSlot; rcases lt_or_ge P 12 with hlt | hge
  · match P with
    | 5 | 7 | 9 | 11 => norm_num at hi; linarith
    | 0 | 1 | 2 | 3 | 4 => linarith
    | 6 | 8 | 10 => cases hodd
    | _ + 12 => exact False.elim (by linarith)
  · have h8 := Nat.mul_div_le (3 * P) 8; have hmul : 4 * (3 + 2 * i) ≤ 4 * P := by linarith
    linarith

theorem middle_through_resets {P T Q i : ℕ} (h5 : 5 ≤ P) (hodd : P % 2 = 1)
    (hPT : P ≤ T) (hTQ : T ≤ Q) (hi : i ∈ middleIndices P ∩ middleIndices Q) :
    i ∈ middleIndices T ∧ forwardBitmapIndicator T i = forwardBitmapIndicator P i := by
  obtain ⟨hiP, hiQ⟩ := Finset.mem_inter.mp hi
  obtain ⟨hQlo, _⟩ := Finset.mem_Icc.mp hiQ; obtain ⟨_, hPhi⟩ := Finset.mem_Icc.mp hiP
  have hle := oddSlot_le_of_mem_middle h5 hodd hPhi
  refine ⟨Finset.mem_Icc.mpr ⟨le_trans (Nat.div_le_div_right (c := 8) hTQ) hQlo,
    le_trans hPhi (Nat.div_le_div_right (c := 8) (Nat.mul_le_mul_left 3 hPT))⟩, ?_⟩
  unfold forwardBitmapIndicator; simp only [hle, le_trans hle hPT, true_and]
theorem replayed_middle {P Q B : ℕ} (h5 : 5 ≤ P) (hodd : P % 2 = 1) (hPQ : P < Q) (hgap : Q - P ≤ B) :
    let C := middleIndices P ∩ middleIndices Q
    C = Finset.Icc (Q / 8) (3 * P / 8) ∧ (∀ i ∈ C, forwardBitmapIndicator Q i = forwardBitmapIndicator P i) ∧
    2 * P + 1 ≤ 8 * C.card + B ∧ 8 * ((middleIndices P).card - C.card) ≤ B + 7 := by
  dsimp only
  have hI : middleIndices P ∩ middleIndices Q = Finset.Icc (Q / 8) (3 * P / 8) := by
    ext i; simp only [middleIndices, Finset.mem_inter, Finset.mem_Icc]
    have h1 := Nat.div_le_div_right (c := 8) hPQ.le; have h2 := Nat.div_le_div_right (c := 8) (Nat.mul_le_mul_left 3 hPQ.le)
    exact ⟨fun ⟨⟨_, hbu⟩, ⟨hal, _⟩⟩ => ⟨hal, hbu⟩, fun ⟨hal, hbu⟩ => ⟨⟨le_trans h1 hal, hbu⟩, ⟨hal, le_trans hbu h2⟩⟩⟩
  rw [hI]; have hQP : Q ≤ P + B := by zify [hPQ.le] at hgap ⊢; linarith
  have hQdiv := Nat.mul_div_le Q 8
  refine ⟨rfl, fun i hi => (middle_through_resets h5 hodd hPQ.le le_rfl (hI ▸ hi)).2, ?_, ?_⟩
  · have hPmod := Nat.div_add_mod (3 * P) 8; have hPrm := Nat.mod_lt (3 * P) (by norm_num : 0 < 8); rw [Nat.card_Icc]
    rcases le_or_gt (Q / 8) (3 * P / 8 + 1) with hle | hgt
    · have hc := Nat.sub_add_cancel hle; linarith
    · rw [Nat.sub_eq_zero_of_le hgt.le, mul_zero, zero_add]; linarith
  · have hPdiv := Nat.div_add_mod P 8; have hPrm := Nat.mod_lt P (by norm_num : 0 < 8)
    have hlo := Nat.div_le_div_right (c := 8) hPQ.le
    have hP3 : P / 8 ≤ 3 * P / 8 + 1 := le_trans (Nat.div_le_div_right (by linarith : P ≤ 3 * P)) (Nat.le_succ _)
    rw [middleIndices, Nat.card_Icc, Nat.card_Icc]
    rcases le_or_gt (Q / 8) (3 * P / 8 + 1) with hle | hgt
    · have hsub_eq : (3 * P / 8 + 1 - P / 8) - (3 * P / 8 + 1 - Q / 8) = Q / 8 - P / 8 := by
        have h1 := Nat.sub_add_cancel hle; have h2 := Nat.sub_add_cancel hP3; have h3 := Nat.sub_add_cancel hlo
        have h4 := Nat.sub_add_cancel (Nat.sub_le_sub_left hlo (3 * P / 8 + 1)); linarith
      have hd := Nat.sub_add_cancel hlo; rw [hsub_eq]; linarith
    · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.sub_zero]; have hc := Nat.sub_add_cancel hP3; linarith

theorem step2_upper_coprime_zero_persistence {E a : ℕ} (ha : a ≤ E) (hodd : (E - a) % 2 = 1) :
    Nat.Coprime (E - a) (E + 2 - a) ∧ Disjoint (E - a).primeFactors (E + 2 - a).primeFactors ∧
    (∀ q : ℕ, Nat.Prime q → ¬ (q ∣ E - a ∧ q ∣ E + 2 - a)) := by
  have hcop : Nat.Coprime (E - a) (E + 2 - a) := by
    rw [Nat.sub_add_comm ha]; apply Nat.coprime_of_dvd'; intro q hqp hq1 hq2
    have hq_eq := ((Nat.dvd_prime Nat.prime_two).mp ((Nat.dvd_add_right hq1).mp hq2)).resolve_left hqp.ne_one
    rw [hq_eq] at hq1; have h0 := Nat.mod_eq_zero_of_dvd hq1; rw [hodd] at h0; cases h0
  have hdisj : Disjoint (E - a).primeFactors (E + 2 - a).primeFactors := Finset.disjoint_left.mpr fun q h1 h2 =>
    (Nat.prime_of_mem_primeFactors h1).not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h2))
  exact ⟨hcop, hdisj, fun q hqp ⟨h1, h2⟩ => hqp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)⟩

theorem step2_window_delta_balance (E : ℕ) (W_win W_win' : Finset ℕ) :
    let W_sh := W_win ∩ W_win'
    let Rel := (W_sh.filter (fun a => Nat.Prime a ∧ ¬ Nat.Prime (E - a) ∧ Nat.Prime (E + 2 - a))).card
    let Blk := (W_sh.filter (fun a => Nat.Prime a ∧ Nat.Prime (E - a) ∧ ¬ Nat.Prime (E + 2 - a))).card
    let Ent_W := ((omcWitnessPA (E + 2) W_win') \ W_sh).card
    let Ext_W := ((omcWitnessPA E W_win) \ W_sh).card
    ((omcWitnessPA (E + 2) W_win').card : ℤ) - (omcWitnessPA E W_win).card = ((Rel : ℤ) - Blk) + ((Ent_W : ℤ) - Ext_W) := by
  intro W_sh Rel Blk Ent_W Ext_W
  let Twin := W_sh.filter (fun a => Nat.Prime a ∧ Nat.Prime (E - a) ∧ Nat.Prime (E + 2 - a))
  have hsplit_new : (omcWitnessPA (E + 2) W_win' ∩ W_sh).card + Ent_W = (omcWitnessPA (E + 2) W_win').card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_inter _ _
  have hsplit_old : (omcWitnessPA E W_win ∩ W_sh).card + Ext_W = (omcWitnessPA E W_win).card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_inter _ _
  have hinter_new : omcWitnessPA (E + 2) W_win' ∩ W_sh = Twin ∪
      W_sh.filter (fun a => Nat.Prime a ∧ ¬ Nat.Prime (E - a) ∧ Nat.Prime (E + 2 - a)) := by
    ext a; simp only [omcWitnessPA, Twin, W_sh, Finset.mem_inter, Finset.mem_filter, Finset.mem_union]; tauto
  have hinter_old : omcWitnessPA E W_win ∩ W_sh = Twin ∪
      W_sh.filter (fun a => Nat.Prime a ∧ Nat.Prime (E - a) ∧ ¬ Nat.Prime (E + 2 - a)) := by
    ext a; simp only [omcWitnessPA, Twin, W_sh, Finset.mem_inter, Finset.mem_filter, Finset.mem_union]; tauto
  have hd_new : Disjoint Twin (W_sh.filter (fun a => Nat.Prime a ∧ ¬ Nat.Prime (E - a) ∧ Nat.Prime (E + 2 - a))) :=
    Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.2.1
  have hd_old : Disjoint Twin (W_sh.filter (fun a => Nat.Prime a ∧ Nat.Prime (E - a) ∧ ¬ Nat.Prime (E + 2 - a))) :=
    Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2
  rw [hinter_new, Finset.card_union_of_disjoint hd_new] at hsplit_new
  rw [hinter_old, Finset.card_union_of_disjoint hd_old] at hsplit_old
  have h1Z := congrArg (fun n : ℕ => (n : ℤ)) hsplit_new; have h2Z := congrArg (fun n : ℕ => (n : ℤ)) hsplit_old
  push_cast at h1Z h2Z; linarith

theorem properUpperShadowMult_le_one_on_cube_screened_shell {E S z p : ℕ}
    (_hS : 1 ≤ S) (hCube : (S + 1) * (S + 1) < (z + 1) * (z + 1) * (z + 1))
    (_hpE : p ≤ E) (_hlo : S * S + 1 ≤ E - p) (hhi : E - p < (S + 1) * (S + 1))
    (hclear : ∀ r : ℕ, Nat.Prime r → r ≤ z → ¬ (r ∣ E - p)) :
    properUpperShadowMult E p ≤ 1 ∧ (properUpperShadowMult E p = 0 ∨ properUpperShadowMult E p = 1) := by
  have hle1 : properUpperShadowMult E p ≤ 1 := by
    by_contra hgt
    obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
    obtain ⟨_, hq1_pr, hq1_sq, hq1_dvd⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨_, hq2_pr, hq2_sq, hq2_dvd⟩ := Finset.mem_filter.mp hq₂
    rcases ((Nat.coprime_primes hq1_pr hq2_pr).mpr hne).mul_dvd_of_dvd_of_dvd hq1_dvd hq2_dvd with ⟨m, hm⟩
    have hm2 : 2 ≤ m := by
      cases m with
      | zero => rw [mul_zero] at hm; nlinarith
      | succ k => cases k with
        | zero =>
          simp only [zero_add, mul_one] at hm
          exact False.elim (hne (le_antisymm (Nat.le_of_mul_le_mul_left (hm ▸ hq1_sq) hq1_pr.pos)
            (Nat.le_of_mul_le_mul_left (by have h := hm ▸ hq2_sq; rwa [mul_comm q₁ q₂] at h) hq2_pr.pos)))
        | succ j => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))
    have hq1_gt : z + 1 ≤ q₁ := Nat.succ_le_of_lt (by by_contra hle; exact hclear q₁ hq1_pr (Nat.le_of_not_gt hle) hq1_dvd)
    have hq2_gt : z + 1 ≤ q₂ := Nat.succ_le_of_lt (by by_contra hle; exact hclear q₂ hq2_pr (Nat.le_of_not_gt hle) hq2_dvd)
    have hr_gt : z + 1 ≤ m.minFac := Nat.succ_le_of_lt (by
      by_contra hle; exact hclear m.minFac (Nat.minFac_prime (by linarith)) (Nat.le_of_not_gt hle)
        (hm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd m) (q₁ * q₂)))
    have hge_cube : (z + 1) * (z + 1) * (z + 1) ≤ E - p :=
      hm ▸ Nat.mul_le_mul (Nat.mul_le_mul hq1_gt hq2_gt) (le_trans hr_gt (Nat.minFac_le (by linarith)))
    linarith
  refine ⟨hle1, ?_⟩
  cases h : properUpperShadowMult E p with
  | zero => exact Or.inl rfl
  | succ k => cases k with | zero => exact Or.inr rfl | succ _ => exact False.elim (by rw [h] at hle1; linarith)

theorem bilateral_omc_ratchet_and_second_composite_summary :
    (∀ {E : ℕ} {W_win : Finset ℕ}, (∀ a ∈ W_win, a + 2 ≤ E) →
      (omcLowerPrimes W_win).card = (omcWitnessPA E W_win).card + (omcMissSet E W_win).card ∧
      (∑ m ∈ Finset.Icc 2 (E / 2), (omcQSUpperSlice E W_win m).card) = (omcMissSet E W_win).card) ∧
    (∀ {M : ℕ}, 2 ≤ M → (offDiagonalWinners M).card + (primitiveRows M).card + (2 * M).primeFactors.card =
        ((Finset.range (2 * M - 1)).filter Nat.Prime).card + (bothComposite M).card) ∧
    (∀ {d v₁ v₂ : ℕ}, 3 ≤ d → d ≤ v₁ → v₁ ≤ v₂ →
      2 * (v₁ + v₂) ≤ v₁ * v₂ + 3 ∧ 3 * (v₁ + v₂) ≤ v₁ * v₂ + 9 ∧ d * (v₁ + v₂) ≤ v₁ * v₂ + d ^ 2) ∧
    (∀ {F E x m : ℕ}, x ≤ F → F ≤ E → m ∣ E - F → Nat.Coprime (F - x) m → Nat.Coprime (E - x) m) ∧
    (∀ {E a : ℕ}, a ≤ E → (E - a) % 2 = 1 → Nat.Coprime (E - a) (E + 2 - a)) ∧
    (∀ {H Δ : ℕ}, 4 ∣ H → 4 ∣ Δ → Δ ≤ 2 * H → (3 * (H + Δ) / 4 - (H + Δ) / 4) = (3 * H / 4 - H / 4) + Δ / 2) ∧
    (FactorialCosetSteppingSurvivalGate 6 → ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E) :=
  ⟨fun h => let p := omc_six_card_and_zero_slack_lpf_gpf_partition h; ⟨p.1, p.2.2.2.2.2.1⟩,
   fun h => (offDiagonalCensus_and_overlap_credit h).1,
   fun hd hv1 hv2 => r3_second_composite_universal_ceilings hd hv1 hv2,
   fun hx hF hm hc => primorial_aligned_donor_coprime_preservation hx hF hm hc,
   fun ha ho => (step2_upper_coprime_zero_persistence ha ho).1,
   fun hH hD hle => (midpoint_repeating_middle_overlap_and_growth hH hD hle).2.2,
   binary_goldbach_of_factorial_coset_stepping_above_fact6_sq⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge
