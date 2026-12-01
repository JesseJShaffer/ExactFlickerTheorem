module

public import Operations.OvercomingSelbergParity
public import Operations.OMC.OMC5iBER_Definition
public import Operations.OMC.QuotientWaveShearCRT
public import Operations.OMC.NativeOmegaV4_OSPBridge
public import LegendreClosure.KorialFTDMFilterBank
public import Goldbach.Research.PairedContinuation.TwinPolignacCofactorAndCrossOrderingBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeOSPFtdmParsevalTypeIBridge

open scoped BigOperators
open ExactFlickerTheorem.Operations.OvercomingSelbergParity (ParityBypassMechanism ParityBypassCertificate GroundedParityBypassCertificate osp02_preclipped_cell_transpose_cap osp03_quotient_shear_zero_slack_partition osp06_winners_pos_of_parity_bypass)
open ExactFlickerTheorem.Operations.OMC.OMC5iBER_Definition (omc_fundamental_obstruction_conservation_and_adapterA)
open ExactFlickerTheorem.Operations.OMC.QuotientWaveShearCRT (gpfMaxSupport quotientShearCofactor quotientShearUpperFiber obstructed_card_eq_quotientShear_sum_zero_slack)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor (bigOmega5UP omegaQuarterTurnRotor omegaQuarterTurnRotor_sq_eq_liouville_and_mod4)
open ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge (screened_cube_frontier_prime_iff_rotor_im_one)
open ExactFlickerTheorem.LegendreClosure.KorialFTDMFilterBank (wOrthZ wOrthZ_eq_ite_dvd channelHitCount parsevalE2Q parsevalE2Q_filter_bank_additive)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3 (isRoughZ fourthRootCarrier sqCutoffPrimeBand divCount shadowS1 shadowEPairs divCount_sqCutoffPrimeBand_le_three divCount_sqCutoffPrimeBand_eq_zero_iff_prime shadowS1_eq_sum_divCount shadowEPairs_eq_sum_choose2)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch24LegendreTriprimeCeilingAndZeroLossRigidity (mixedTriprimeCap)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwinPolignacCofactorAndCrossOrderingBridge (fourthRootCarrier_odd_of_four_le tz4_polignac_cofactor_gap_and_card_le tz4_bigOmega_le_three_and_species)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf classify5Tuple)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge (exactSpeciesOf_eq_PA_iff_prime)
open ExactFlickerTheorem.LimitsAndBounds.CompositeKnowledgeRules (IsProperComposite)
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules (gpfOf)

@[expose] public section

/-!
# Native `#097` OSP + `#125` FTDM Parseval + Type-I `Q_hi` Bridge (`M5`, `LAW-4` Pure Discrete)
Pure discrete `ℕ / ℤ / ℚ` module (no continuous imports, no choice, zero ratchet tokens).
-/

-- SECTION 1: `#067`/`#068` DISJOINT LPF/GPF ZERO-SLACK & `OSP-06` `O_actual`
def lpfOwnerSliceTz4 (T : Finset ℕ) (q : ℕ) : Finset ℕ :=
  T.filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n ∧ n.minFac = q)
def gpfQuotientSliceTz4 (T : Finset ℕ) (m : ℕ) : Finset ℕ :=
  T.filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n ∧ quotientShearCofactor n = m)
def ospSupply (T : Finset ℕ) : ℕ := 3 * T.card
def ospCredit (T P : Finset ℕ) : ℕ := 2 * shadowEPairs T P
def ospWinners (T : Finset ℕ) : ℕ := 3 * (T.filter Nat.Prime).card
def ospOActual (T P : Finset ℕ) : ℕ := 3 * shadowS1 T P - (T.filter (fun n => divCount P n = 2)).card

private theorem tz4_bounds {S n : ℕ} (hS : 1 ≤ S) (hn : n ∈ fourthRootCarrier S) :
    2 ≤ n ∧ S * S < n ∧ n ≤ (S + 1) * (S + 1) - 1 ∧ n < (S + 1) * (S + 1) ∧ isRoughZ (Nat.sqrt S) n := by
  obtain ⟨hicc, hrough⟩ := Finset.mem_filter.mp hn; obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hicc
  have hsub : (S + 1) * (S + 1) - 1 + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  exact ⟨by nlinarith, hlo, hhi, by linarith, hrough⟩

private theorem gpfMaxSupport_spec_local {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime (gpfMaxSupport n) ∧ gpfMaxSupport n ∣ n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ gpfMaxSupport n := by
  have hn1 : 1 ≤ n := by linarith
  have hne : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty :=
    ⟨n.minFac, (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
      ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩⟩
  unfold gpfMaxSupport; simp only [hne, ↓reduceDIte]
  obtain ⟨hg_pr, hg_dvd⟩ :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp (Finset.max'_mem _ hne)
  exact ⟨hg_pr, hg_dvd, fun p hp hpn => Finset.le_max' _ p
    ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr ⟨hp, hpn⟩)⟩

private theorem card_filter_not_eq_sub (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter (fun n => ¬ p n)).card = s.card - (s.filter p).card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun n => ¬ p n)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : s.filter p ∪ s.filter (fun n => ¬ p n) = s := by ext x; by_cases hx : p x <;> simp [hx]
  exact Nat.eq_sub_of_add_eq (by rw [add_comm, ← Finset.card_union_of_disjoint hdisj, hu])

private theorem pointwise_osp_actual_eq (k : ℕ) (hk : k ≤ 3) :
    3 * k - (if k = 2 then 1 else 0) = (if k = 0 then 0 else 3) + 2 * (k * (k - 1) / 2) := by
  rcases k with _ | _ | _ | _ | k' <;> [norm_num; norm_num; norm_num; norm_num; (exfalso; linarith)]

private theorem composite_lpf_and_gpf_cofactor_bounds {S n : ℕ} (hS : 1 ≤ S)
    (hn : n ∈ fourthRootCarrier S) (hcomp : 2 ≤ n ∧ ¬ Nat.Prime n) :
    n.minFac ∈ sqCutoffPrimeBand S ∧ Nat.sqrt S + 1 ≤ quotientShearCofactor n ∧
    quotientShearCofactor n ≤ ((S + 1) ^ 2 - 1) / (Nat.sqrt S + 1) ∧ isRoughZ (Nat.sqrt S) (quotientShearCofactor n) := by
  obtain ⟨_, _, hhi, hlt, hrough⟩ := tz4_bounds hS hn
  have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hm_sq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hcomp.2
  have hm_gt : Nat.sqrt S < n.minFac := Nat.lt_of_not_ge fun hle => hrough n.minFac hm_pr hle (Nat.minFac_dvd n)
  have hm_le : n.minFac ≤ S := by
    by_contra hgt; have hge := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); have := Nat.mul_le_mul hge hge; linarith
  obtain ⟨hg_pr, hg_dvd, _⟩ := gpfMaxSupport_spec_local hcomp.1
  set g := gpfMaxSupport n; set m := quotientShearCofactor n; have hmg : m * g = n := Nat.div_mul_cancel hg_dvd
  have hm1 : 1 ≤ m := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmg; linarith
  have hm2 : 2 ≤ m := (eq_or_lt_of_le hm1).elim
    (fun h1 => False.elim (hcomp.2 (by rw [← hmg, ← h1, one_mul]; exact hg_pr))) Nat.succ_le_of_lt
  have hm_rough : isRoughZ (Nat.sqrt S) m := fun p hp hps hpm => hrough p hp hps (dvd_trans hpm ⟨g, by rw [← hmg]⟩)
  have hmf_gt := Nat.lt_of_not_ge fun hle => hm_rough m.minFac (Nat.minFac_prime (by linarith)) hle (Nat.minFac_dvd m)
  have hg_gt : Nat.sqrt S < g := Nat.lt_of_not_ge fun hle => hrough g hg_pr hle hg_dvd
  have hm_top : m ≤ ((S + 1) ^ 2 - 1) / (Nat.sqrt S + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos (Nat.sqrt S))]
    calc m * (Nat.sqrt S + 1) ≤ m * g := Nat.mul_le_mul_left m hg_gt
      _ = n := hmg
      _ ≤ (S + 1) ^ 2 - 1 := by simpa [sq] using hhi
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩, hm_pr⟩,
    lt_of_lt_of_le hmf_gt (Nat.minFac_le (by linarith)), hm_top, hm_rough⟩

/-- **Main `#067`/`#068`/`OSP-06` Zero-Slack Conservation Theorem on `T ⊆ fourthRootCarrier S` (`S ≥ 1`):** -/
theorem tz4_disjoint_lpf_gpf_zero_slack_and_osp06_conservation {S : ℕ} (hS : 1 ≤ S)
    {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) :
    let P := sqCutoffPrimeBand S
    let M_cof := (Finset.Icc (Nat.sqrt S + 1) (((S + 1) ^ 2 - 1) / (Nat.sqrt S + 1))).filter (fun m => isRoughZ (Nat.sqrt S) m)
    (P : Set ℕ).PairwiseDisjoint (lpfOwnerSliceTz4 T) ∧ (M_cof : Set ℕ).PairwiseDisjoint (gpfQuotientSliceTz4 T) ∧
    (∑ q ∈ P, (lpfOwnerSliceTz4 T q).card) = T.card - (T.filter Nat.Prime).card ∧
    (∑ m ∈ M_cof, (gpfQuotientSliceTz4 T m).card) = T.card - (T.filter Nat.Prime).card ∧
    (T.filter IsProperComposite).card =
      ∑ q ∈ T.image gpfOf, ((T.filter IsProperComposite).filter (fun x => gpfOf x = q)).card ∧
    ospOActual T P = 3 * (∑ q ∈ P, (lpfOwnerSliceTz4 T q).card) + ospCredit T P ∧
    ospOActual T P = 3 * (∑ m ∈ M_cof, (gpfQuotientSliceTz4 T m).card) + ospCredit T P ∧
    ospWinners T + ospOActual T P = ospSupply T + ospCredit T P ∧ ospOActual T P ≤ 3 * shadowS1 T P := by
  dsimp only; set P := sqCutoffPrimeBand S
  set M_cof := (Finset.Icc (Nat.sqrt S + 1) (((S + 1) ^ 2 - 1) / (Nat.sqrt S + 1))).filter (fun m => isRoughZ (Nat.sqrt S) m)
  set T_comp := T.filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n)
  have hcomp_card : T_comp.card = T.card - (T.filter Nat.Prime).card := by
    rw [show T_comp = T.filter (fun n => ¬ Nat.Prime n) from
      Finset.filter_congr fun n hn => ⟨fun h => h.2, fun h => ⟨(tz4_bounds hS (hT hn)).1, h⟩⟩]
    exact card_filter_not_eq_sub T Nat.Prime
  have hdisj_lpf : (P : Set ℕ).PairwiseDisjoint (lpfOwnerSliceTz4 T) := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h1 h2 => hne (((Finset.mem_filter.mp h1).2.2.2).symm.trans (Finset.mem_filter.mp h2).2.2.2)
  have hdisj_gpf : (M_cof : Set ℕ).PairwiseDisjoint (gpfQuotientSliceTz4 T) := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h1 h2 => hne (((Finset.mem_filter.mp h1).2.2.2).symm.trans (Finset.mem_filter.mp h2).2.2.2)
  have hlpf_sum : ∑ q ∈ P, (lpfOwnerSliceTz4 T q).card = T.card - (T.filter Nat.Prime).card := by
    rw [← Finset.card_biUnion hdisj_lpf, ← hcomp_card]; congr 1
    ext n; simp only [Finset.mem_biUnion, lpfOwnerSliceTz4, T_comp, Finset.mem_filter]
    exact ⟨fun ⟨_, _, h⟩ => ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨hnT, h2, hnp⟩ =>
      ⟨n.minFac, (composite_lpf_and_gpf_cofactor_bounds hS (hT hnT) ⟨h2, hnp⟩).1, hnT, h2, hnp, rfl⟩⟩
  have hgpf_sum : ∑ m ∈ M_cof, (gpfQuotientSliceTz4 T m).card = T.card - (T.filter Nat.Prime).card := by
    rw [← Finset.card_biUnion hdisj_gpf, ← hcomp_card]; congr 1
    ext n; simp only [Finset.mem_biUnion, gpfQuotientSliceTz4, T_comp, Finset.mem_filter]
    exact ⟨fun ⟨_, _, h⟩ => ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨hnT, h2, hnp⟩ => by
      obtain ⟨_, hm1, hm2, hm3⟩ := composite_lpf_and_gpf_cofactor_bounds hS (hT hnT) ⟨h2, hnp⟩
      exact ⟨quotientShearCofactor n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm2⟩, hm3⟩, hnT, h2, hnp, rfl⟩⟩
  have ho_eq : ospOActual T P = ∑ n ∈ T, (3 * divCount P n - (if divCount P n = 2 then 1 else 0)) := by
    unfold ospOActual; rw [shadowS1_eq_sum_divCount, Finset.card_filter, Finset.mul_sum]
    have hadd : (∑ n ∈ T, (3 * divCount P n - (if divCount P n = 2 then 1 else 0))) +
        (∑ n ∈ T, (if divCount P n = 2 then 1 else 0)) = ∑ n ∈ T, 3 * divCount P n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by by_cases h2 : divCount P n = 2 <;> simp [h2]
    exact (Nat.eq_sub_of_add_eq hadd).symm
  have hcons_sum : ospWinners T + ospOActual T P = ospSupply T + ospCredit T P := by
    have hpi_sum : (T.filter Nat.Prime).card = ∑ n ∈ T, (if divCount P n = 0 then 1 else 0) := by
      rw [← Finset.card_filter]; congr 1; ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hn, hp⟩ => ⟨hn, (divCount_sqCutoffPrimeBand_eq_zero_iff_prime hS (hT hn)).mpr hp⟩,
        fun ⟨hn, h0⟩ => ⟨hn, (divCount_sqCutoffPrimeBand_eq_zero_iff_prime hS (hT hn)).mp h0⟩⟩
    unfold ospWinners ospSupply ospCredit
    have h3pi : 3 * (T.filter Nat.Prime).card = ∑ n ∈ T, (if divCount P n = 0 then 3 else 0) := by
      rw [hpi_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by by_cases h0 : divCount P n = 0 <;> simp [h0]
    have h3T : 3 * T.card = ∑ _n ∈ T, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2e : 2 * shadowEPairs T P = ∑ n ∈ T, 2 * (divCount P n * (divCount P n - 1) / 2) := by rw [shadowEPairs_eq_sum_choose2, Finset.mul_sum]
    rw [h3pi, ho_eq, h3T, h2e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hpt := pointwise_osp_actual_eq (divCount P n) (divCount_sqCutoffPrimeBand_le_three hS (hT hn))
    by_cases h0 : divCount P n = 0 <;> [ (rw [h0] at hpt ⊢; norm_num at hpt ⊢); (simp only [h0, ↓reduceIte] at hpt ⊢; linarith) ]
  have ho_lpf : ospOActual T P = 3 * (∑ q ∈ P, (lpfOwnerSliceTz4 T q).card) + ospCredit T P := by
    rw [hlpf_sum]; have h1 : 3 * (T.card - (T.filter Nat.Prime).card) + 3 * (T.filter Nat.Prime).card = 3 * T.card := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Finset.card_filter_le _ _)]
    unfold ospWinners ospSupply at hcons_sum; linarith
  exact ⟨hdisj_lpf, hdisj_gpf, hlpf_sum, hgpf_sum, osp03_quotient_shear_zero_slack_partition T fun x hx => (tz4_bounds hS (hT hx)).1,
    ho_lpf, by rw [ho_lpf, hlpf_sum, hgpf_sum], hcons_sum, Nat.sub_le _ _⟩

def buildTz4G269ParityBypassCert {S : ℕ} (hS : 1 ≤ S) {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S)
    (C_asym : ℕ) (h_dom : ospOActual T (sqCutoffPrimeBand S) ≤ C_asym)
    (h_margin : C_asym < ospSupply T + ospCredit T (sqCutoffPrimeBand S)) : ParityBypassCertificate :=
  { mechanism := .M2_TopDownQuotientShearSeparation, A_supply := ospSupply T, C_credit := ospCredit T (sqCutoffPrimeBand S)
    O_actual := ospOActual T (sqCutoffPrimeBand S), C_asym := C_asym, N_winners := ospWinners T
    h_conservation := (tz4_disjoint_lpf_gpf_zero_slack_and_osp06_conservation hS hT).2.2.2.2.2.2.2.1
    h_asym_dom := h_dom, h_strict_margin := h_margin }

/-- Constructive `GroundedParityBypassCertificate` (`#067` LPF slice `O_actual`) + `#067`/`#068` bridge. -/
theorem tz4_osp06_omc_and_quotientShear_adapter {S M c q W_s q_next b_hi : ℕ}
    (hS : 1 ≤ S) {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S)
    (hM : 5 ≤ M) (hc : 2 ≤ c) (hq : 2 ≤ q) (hq2 : 2 ≤ q_next)
    (hq_min : ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ W_s) → q_next ≤ p)
    (R_s : Finset ℕ) (hR_rough : ∀ r ∈ R_s, r ≤ b_hi ∧ Nat.Coprime (M + r) W_s)
    (C_asym : ℕ) (h_dom : (T.card - (T.filter Nat.Prime).card) ≤ C_asym) (h_margin : C_asym < T.card + 0) :
    (∃ cert : GroundedParityBypassCertificate, cert.supplySet = T ∧ cert.winnerSet = T.filter Nat.Prime ∧
      cert.O_actual = ∑ p ∈ sqCutoffPrimeBand S, (lpfOwnerSliceTz4 T p).card ∧
      1 ≤ cert.N_winners ∧ ∃ p ∈ T, Nat.Prime p) ∧
    (Operations.OMC.OMC5iBER_Definition.omcStrictOddPrimeSources M).card =
      ((Operations.OMC.OMC5iBER_Definition.omcStrictOddPrimeSources M).filter (fun p => Nat.Prime (2 * M - p))).card +
      ∑ p_ow ∈ (Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime,
        (Operations.OMC.OMC5iBER_Definition.omcStrictFirstOwnerSlice M p_ow).card ∧
    (R_s.filter (fun r => IsProperComposite (M + r))).card =
      ∑ m ∈ (Finset.Icc q_next ((M + b_hi) / q_next)).filter (fun m => Nat.Coprime m W_s),
        (quotientShearUpperFiber M R_s m).card := by
  let cert : GroundedParityBypassCertificate :=
    { mechanism := .M2_TopDownQuotientShearSeparation, A_supply := T.card, C_credit := 0
      O_actual := T.card - (T.filter Nat.Prime).card, C_asym := C_asym, N_winners := (T.filter Nat.Prime).card
      h_conservation := by rw [add_zero, add_comm, Nat.sub_add_cancel (Finset.card_filter_le _ _)]
      h_asym_dom := h_dom, h_strict_margin := h_margin, supplySet := T
      winnerSet := T.filter Nat.Prime, obstructedSet := T.filter (fun n => ¬ Nat.Prime n)
      h_disj_wo := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      h_sub_w := Finset.filter_subset _ T, h_card_sup := rfl, h_card_win := rfl
      h_card_obs := card_filter_not_eq_sub T Nat.Prime }
  have hpos := osp06_winners_pos_of_parity_bypass cert.toParityBypassCertificate
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨cert, rfl, rfl, (tz4_disjoint_lpf_gpf_zero_slack_and_osp06_conservation hS hT).2.2.1.symm, hpos,
      p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩,
    (omc_fundamental_obstruction_conservation_and_adapterA hM hc hq).2.2.2.1,
    (obstructed_card_eq_quotientShear_sum_zero_slack R_s hq2 hq_min hR_rough).1⟩

-- SECTION 2: `#146` `i^Ω` QUARTER-TURN ROTOR CLASSIFICATION ON `T_{z4}`
private theorem bigOmega5UP_pos_tz4 {n : ℕ} (hn2 : 2 ≤ n) : 1 ≤ bigOmega5UP n := by
  have hn1 : 1 ≤ n := by linarith
  have hm_pr := Nat.minFac_prime (by linarith)
  have hnot := (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hm_pr.two_le).2
  have he1 : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n n.minFac := by
    by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; rw [hz, zero_add, pow_one] at hnot; exact hnot (Nat.minFac_dvd n)
  exact he1.trans (Finset.single_le_sum
    (f := fun q => Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q) (fun _ _ => Nat.zero_le _)
    ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr ⟨hm_pr, Nat.minFac_dvd n⟩))

private theorem rsc5_species_bigOmega_tz4 (I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple)
    (hsj : I.s ≤ I.j) (hsl : I.s ≤ I.ell) (hj0 : I.j0 = I.j - I.s) (hj0_B : I.j = 0 → I.B = 0) (hjb : I.j ≤ I.B)
    (hsum : I.k + 2 * I.B + 3 * I.ell ≤ 3) :
    (classify5Tuple I = .P_A → I.k + 2 * I.B + 3 * I.ell = 1) ∧
    (classify5Tuple I = .P_B → I.k + 2 * I.B + 3 * I.ell = 2 ∨ I.k + 2 * I.B + 3 * I.ell = 3) ∧
    (classify5Tuple I = .P_SQ → I.k + 2 * I.B + 3 * I.ell = 3) ∧
    (classify5Tuple I = .C_A → I.k + 2 * I.B + 3 * I.ell = 3) := by
  rcases I with ⟨k, j, j0, ell, c0, s, B⟩; dsimp only at *
  rcases ell with _ | _ | ell'
  · have hs0 : s = 0 := by linarith
    subst hs0; rw [Nat.sub_zero] at hj0; subst j0
    rcases j with _ | _ | j'
    · have hB0 : B = 0 := hj0_B rfl; subst hB0
      rcases k with _ | _ | _ | _ | k'
      · exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
      · exact ⟨fun _ => rfl, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
      · exact ⟨fun h => (by cases h), fun _ => Or.inl rfl, fun h => (by cases h), fun h => (by cases h)⟩
      · exact ⟨fun h => (by cases h), fun _ => Or.inr rfl, fun h => (by cases h), fun h => (by cases h)⟩
      · exfalso; linarith
    · have hB1 : B = 1 := by linarith
      subst hB1
      rcases k with _ | _ | k'
      · exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
      · exact ⟨fun h => (by cases h), fun h => (by cases h), fun _ => rfl, fun h => (by cases h)⟩
      · exfalso; linarith
    · exfalso; linarith
  · have hk0 : k = 0 := by linarith
    have hB0 : B = 0 := by linarith
    have hj_0 : j = 0 := by linarith
    have hs0 : s = 0 := by linarith
    subst hk0 hB0 hj_0 hs0; rw [Nat.sub_zero] at hj0; subst hj0
    exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun _ => rfl⟩
  · exfalso; linarith

/-- **`#146` `i^Ω` Classification of `T_{z4}(S)` (`S ≥ 1`):** -/
theorem tz4_quarterTurnRotor_prime_iff_and_species {S n : ℕ} (hS : 1 ≤ S) (hn : n ∈ fourthRootCarrier S) :
    (1 ≤ bigOmega5UP n ∧ bigOmega5UP n ≤ 3) ∧ ((omegaQuarterTurnRotor (bigOmega5UP n)).im = 1 ↔ Nat.Prime n) ∧
    (exactSpeciesOf n = .P_A ∨ exactSpeciesOf n = .P_B ∨ exactSpeciesOf n = .P_SQ ∨ exactSpeciesOf n = .C_A) ∧
    (exactSpeciesOf n = .P_A ↔
      Nat.Prime n ∧ omegaQuarterTurnRotor (bigOmega5UP n) = Topologies.Domains.SignedIntegerDomains.GaussInt.mk 0 1) ∧
    (exactSpeciesOf n = .P_B →
      (bigOmega5UP n = 2 ∧ omegaQuarterTurnRotor (bigOmega5UP n) = Topologies.Domains.SignedIntegerDomains.GaussInt.mk (-1) 0) ∨
      (bigOmega5UP n = 3 ∧ omegaQuarterTurnRotor (bigOmega5UP n) = Topologies.Domains.SignedIntegerDomains.GaussInt.mk 0 (-1))) ∧
    (exactSpeciesOf n = .P_SQ →
      bigOmega5UP n = 3 ∧ omegaQuarterTurnRotor (bigOmega5UP n) = Topologies.Domains.SignedIntegerDomains.GaussInt.mk 0 (-1)) ∧
    (exactSpeciesOf n = .C_A →
      bigOmega5UP n = 3 ∧ omegaQuarterTurnRotor (bigOmega5UP n) = Topologies.Domains.SignedIntegerDomains.GaussInt.mk 0 (-1)) := by
  have hn2 := (tz4_bounds hS hn).1; have hn1 : 1 ≤ n := by linarith
  obtain ⟨hbo3, hsp⟩ := tz4_bigOmega_le_three_and_species hS hn
  have hbo1 : 1 ≤ bigOmega5UP n := bigOmega5UP_pos_tz4 hn2
  have hmod := omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 (bigOmega5UP n)
  obtain ⟨hsj, hsl, hj0, _, _, _, hcons⟩ := indexedRSC5_omega_and_bigOmega_conservation hn1
  have hjB : (indexedRSC5Of n).j ≤ (indexedRSC5Of n).B := by
    unfold indexedRSC5Of; dsimp only; refine Finset.sum_le_sum fun p _ => ?_
    unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
    rcases Nat.eq_zero_or_pos (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)) with hz | hp
    · rw [hz]
    · rw [Nat.sub_eq_zero_of_le hp, Nat.sub_zero]; exact hp
  have hj0_B : (indexedRSC5Of n).j = 0 → (indexedRSC5Of n).B = 0 := fun hjz => by
    have hj_sum : ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
        ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) = 0 := hjz
    rw [Finset.sum_eq_zero_iff] at hj_sum
    exact Finset.sum_eq_zero fun p hp => by
      have hsi := hj_sum p hp; unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin at hsi
      rcases Nat.eq_zero_or_pos (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)) with hz | hp'
      · exact hz
      · exfalso; rw [Nat.sub_eq_zero_of_le hp'] at hsi; norm_num at hsi
  have hrsc := rsc5_species_bigOmega_tz4 (indexedRSC5Of n) hsj hsl hj0 hj0_B hjB (by rw [hcons]; exact hbo3)
  have hbo_eq : bigOmega5UP n = (indexedRSC5Of n).k + 2 * (indexedRSC5Of n).B + 3 * (indexedRSC5Of n).ell := hcons.symm
  have him_iff : (omegaQuarterTurnRotor (bigOmega5UP n)).im = 1 ↔ Nat.Prime n := by
    rcases Nat.le_iff_lt_or_eq.mp (hbo3 : bigOmega5UP n ≤ 3) with hlt3 | heq3
    · exact (screened_cube_frontier_prime_iff_rotor_im_one hn2 (Nat.lt_succ_iff.mp hlt3)).symm
    · have h3 : bigOmega5UP n = 3 := heq3
      have hrot3 := hmod.2.2.2.2.1 (by rw [h3])
      exact ⟨fun him1 => by rw [hrot3] at him1; norm_num at him1, fun hpr => by
        have hb1 : bigOmega5UP n = 1 := hbo_eq.trans (hrsc.1 ((exactSpeciesOf_eq_PA_iff_prime hn2).mpr hpr))
        rw [hb1] at h3; cases h3⟩
  refine ⟨⟨hbo1, hbo3⟩, him_iff, hsp,
    ⟨fun hpa => ⟨(exactSpeciesOf_eq_PA_iff_prime hn2).mp hpa, hmod.2.2.1 (by rw [hbo_eq, hrsc.1 hpa])⟩,
      fun ⟨hpr, _⟩ => (exactSpeciesOf_eq_PA_iff_prime hn2).mpr hpr⟩,
    fun hpb => (hrsc.2.1 hpb).elim
      (fun h2 => Or.inl ⟨hbo_eq.trans h2, hmod.2.2.2.1 (by rw [hbo_eq, h2])⟩)
      (fun h3 => Or.inr ⟨hbo_eq.trans h3, hmod.2.2.2.2.1 (by rw [hbo_eq, h3])⟩),
    fun hpsq => ⟨hbo_eq.trans (hrsc.2.2.1 hpsq), hmod.2.2.2.2.1 (by rw [hbo_eq, hrsc.2.2.1 hpsq])⟩,
    fun hca => ⟨hbo_eq.trans (hrsc.2.2.2 hca), hmod.2.2.2.2.1 (by rw [hbo_eq, hrsc.2.2.2 hca])⟩⟩

-- SECTION 3: `#097` `M1` MULTIPLICITY `≤ 1` (`gpf > S`) & `M4` TURNOVER (`pq > 4S + 4`)
/-- **`#097` `M1` Pre-Clipped Transpose Multiplicity `≤ 1` for `gpf > S` (`S ≥ 4`):** -/
theorem osp_m1_gpf_gt_S_multiplicity_le_one {S : ℕ} (hS : 4 ≤ S) {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) :
    (∀ d : ℕ, S < d → d % 2 = 1 → (T.filter (fun n => d ∣ n)).card ≤ 1) ∧
    (∀ g : ℕ, S < g → (T.filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n ∧ gpfMaxSupport n = g)).card ≤ 1) ∧
    (∀ c : ℕ, S < c → c % 2 = 1 → ((sqCutoffPrimeBand S).filter (fun q => q * c ∈ T)).card ≤ 1) := by
  have hd_cap : ∀ d : ℕ, S < d → d % 2 = 1 → (T.filter (fun n => d ∣ n)).card ≤ 1 := fun d hd_gt hd_odd =>
    Finset.card_le_one.mpr fun x hx y hy => by
      obtain ⟨hxT, hdx⟩ := Finset.mem_filter.mp hx; obtain ⟨hyT, hdy⟩ := Finset.mem_filter.mp hy
      have hx_b := tz4_bounds (by linarith) (hT hxT); have hy_b := tz4_bounds (by linarith) (hT hyT)
      have hx_odd := Nat.odd_iff.mp (fourthRootCarrier_odd_of_four_le hS (hT hxT))
      have hy_odd := Nat.odd_iff.mp (fourthRootCarrier_odd_of_four_le hS (hT hyT))
      have hsq : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by ring
      rcases le_total x y with hle | hle
      · exact osp02_preclipped_cell_transpose_cap hd_odd hx_odd hy_odd hdx hdy hle (by zify [hle]; linarith)
      · exact (osp02_preclipped_cell_transpose_cap hd_odd hy_odd hx_odd hdy hdx hle (by zify [hle]; linarith)).symm
  refine ⟨hd_cap, fun g hg => Finset.card_le_one.mpr fun x hx y hy => ?_, fun c hc hc_odd =>
    Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => Nat.mul_right_cancel (by linarith)
      (Finset.card_le_one.mp (hd_cap c hc hc_odd) (q₁ * c)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq₁).2, dvd_mul_left c q₁⟩) (q₂ * c)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq₂).2, dvd_mul_left c q₂⟩))⟩
  obtain ⟨hxT, hx2, _, hxg⟩ := Finset.mem_filter.mp hx; obtain ⟨hyT, hy2, _, hyg⟩ := Finset.mem_filter.mp hy
  obtain ⟨hg_pr, hgx_dvd, _⟩ := hxg ▸ gpfMaxSupport_spec_local hx2
  obtain ⟨_, hgy_dvd, _⟩ := hyg ▸ gpfMaxSupport_spec_local hy2
  exact Finset.card_le_one.mp (hd_cap g hg (hg_pr.eq_two_or_odd.resolve_left (by linarith)))
    x (Finset.mem_filter.mpr ⟨hxT, hgx_dvd⟩) y (Finset.mem_filter.mpr ⟨hyT, hgy_dvd⟩)

/-- **`#097` `M4` Multi-Step Predecessor / Consecutive-Shell Turnover (`pq > 4S + 4`):** -/
theorem osp_m4_consecutive_shell_turnover_pq_gt_4S_add_4 {S p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (hgt : 4 * S + 4 < p * q)
    (ha_lo : S ^ 2 < a) (ha_hi : a < (S + 2) ^ 2) (hb_lo : S ^ 2 < b) (hb_hi : b < (S + 2) ^ 2)
    (hpa : p ∣ a) (hqa : q ∣ a) (hpb : p ∣ b) (hqb : q ∣ b) : a = b := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hda := hcop.mul_dvd_of_dvd_of_dvd hpa hqa; have hdb := hcop.mul_dvd_of_dvd_of_dvd hpb hqb
  have hsq : (S + 2) ^ 2 = S ^ 2 + 4 * S + 4 := by ring
  rcases lt_trichotomy a b with hab | hab | hba
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (Nat.dvd_sub hdb hda)
    exfalso; zify [hab.le] at hle ha_lo hb_hi hgt hsq; linarith
  · exact hab
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hba) (Nat.dvd_sub hda hdb)
    exfalso; zify [hba.le] at hle hb_lo ha_hi hgt hsq; linarith

-- SECTION 4: `#125` `wOrthZ` (`denom = q`), FILTER-BANK SPLIT & TYPE-I `Q_hi`
def qLoBand (S : ℕ) : Finset ℕ := (sqCutoffPrimeBand S).filter (fun q => q ≤ mixedTriprimeCap S 1)
def qHiBand (S : ℕ) : Finset ℕ := (sqCutoffPrimeBand S).filter (fun q => mixedTriprimeCap S 1 < q)
def qHiK2Band (S : ℕ) : Finset ℕ := (qHiBand S).filter (fun q => S ≤ 2 * q)
def qHiK3Band (S : ℕ) : Finset ℕ := (qHiBand S).filter (fun q => S ≤ 3 * q ∧ 2 * q < S)
def qHiK4Band (S : ℕ) : Finset ℕ := (qHiBand S).filter (fun q => S ≤ 4 * q ∧ 3 * q < S)
def qHiRemBand (S : ℕ) : Finset ℕ := (qHiBand S).filter (fun q => 4 * q < S)
def orthLinearResidualQ (T Q : Finset ℕ) : ℚ := ∑ q ∈ Q, ((channelHitCount T q : ℚ) - (T.card : ℚ) / (q : ℚ))
def orthAbsResidualQ (T Q : Finset ℕ) : ℚ := ∑ q ∈ Q, |(channelHitCount T q : ℚ) - (T.card : ℚ) / (q : ℚ)|

private theorem rat_sq_sum_le_card_mul_sum_sq (s : Finset ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℚ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ i ∈ s, ∑ j ∈ s, 2 * (f i * f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
    calc ∑ i ∈ s, ∑ j ∈ s, 2 * (f i * f j)
        = 2 * ∑ i ∈ s, (f i * ∑ j ∈ s, f j) := by simp_rw [← Finset.mul_sum]
      _ = 2 * (∑ i ∈ s, f i) ^ 2 := by rw [← Finset.sum_mul]; ring
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 2 * ((s.card : ℚ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hterm : ∀ i j : ℕ, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun i j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h2, ← Finset.mul_sum]; ring
  linarith

private theorem parsevalE2Q_union_of_disjoint (T A B : Finset ℕ) (h : Disjoint A B) :
    parsevalE2Q T (A ∪ B) = parsevalE2Q T A + parsevalE2Q T B := by
  by_cases heq : A = B
  · have hA : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => Finset.disjoint_left.mp h hx (heq ▸ hx)
    subst hA; rw [← heq, Finset.union_empty]; unfold parsevalE2Q; rw [Finset.sum_empty, add_zero]
  · have hpd : (({A, B} : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint id := by
      intro x hx y hy hne; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact absurd rfl hne | exact h | exact h.symm
    have hfb := parsevalE2Q_filter_bank_additive T {A, B} hpd
    have hbi : ({A, B} : Finset (Finset ℕ)).biUnion id = A ∪ B := by ext x; simp
    rw [hbi, Finset.sum_pair heq] at hfb; exact hfb

private theorem qHiBand_four_way_split (S : ℕ) :
    Disjoint (qHiK2Band S) (qHiK3Band S) ∧ Disjoint (qHiK2Band S ∪ qHiK3Band S) (qHiK4Band S) ∧
    Disjoint (qHiK2Band S ∪ qHiK3Band S ∪ qHiK4Band S) (qHiRemBand S) ∧
    qHiK2Band S ∪ qHiK3Band S ∪ qHiK4Band S ∪ qHiRemBand S = qHiBand S := by
  refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_le_of_gt h2.2 h1,
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_le_of_gt h2.2 h1.1⟩,
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith,
       Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith⟩,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_le_of_gt h2 h1.1⟩, ?_⟩
  ext q; simp only [qHiK2Band, qHiK3Band, qHiK4Band, qHiRemBand, Finset.mem_union, Finset.mem_filter]
  refine ⟨fun h => h.elim (fun h => h.elim (fun h => h.elim And.left And.left) And.left) And.left, fun hq => ?_⟩
  rcases le_or_gt S (2 * q) with h2 | h2
  · exact Or.inl (Or.inl (Or.inl ⟨hq, h2⟩))
  · rcases le_or_gt S (3 * q) with h3 | h3
    · exact Or.inl (Or.inl (Or.inr ⟨hq, h3, h2⟩))
    · exact (le_or_gt S (4 * q)).elim (fun h4 => Or.inl (Or.inr ⟨hq, h4, h3⟩)) (fun h4 => Or.inr ⟨hq, h4⟩)

/-- **`#125` Exact `wOrthZ` (`denom = q` Strictly) First-Moment & `parsevalE2Q` Bridge:** -/
theorem worthz_first_moment_and_parsevalE2Q_denom_q_exact (T Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 ≤ q) :
    (∀ q ∈ Q, ∑ n ∈ T, wOrthZ q n = (q : ℤ) * (channelHitCount T q : ℤ) - (T.card : ℤ)) ∧
    parsevalE2Q T Q = ∑ q ∈ Q, (((∑ n ∈ T, wOrthZ q n : ℤ) : ℚ) / (q : ℚ)) ^ 2 ∧
    orthLinearResidualQ T Q = ∑ q ∈ Q, ((∑ n ∈ T, wOrthZ q n : ℤ) : ℚ) / (q : ℚ) := by
  have hw : ∀ q : ℕ, ∑ n ∈ T, wOrthZ q n = (q : ℤ) * (channelHitCount T q : ℤ) - (T.card : ℤ) := fun q => by
    have hterm : ∀ n : ℕ, wOrthZ q n = (q : ℤ) * (if q ∣ n then (1 : ℤ) else 0) - 1 := fun n => by
      rw [wOrthZ_eq_ite_dvd]; by_cases hd : q ∣ n <;> simp [hd]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hhit : (∑ n ∈ T, if q ∣ n then (1 : ℤ) else 0) = (channelHitCount T q : ℤ) := by
      unfold channelHitCount; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun n _ => by by_cases hd : q ∣ n <;> simp [hd]
    rw [hhit]
  have hdiv : ∀ q ∈ Q, ((channelHitCount T q : ℚ) - (T.card : ℚ) / (q : ℚ)) =
      ((∑ n ∈ T, wOrthZ q n : ℤ) : ℚ) / (q : ℚ) := fun q hq => by
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [hQ q hq])
    rw [hw q]; push_cast; field_simp [hq_ne]
  exact ⟨fun q _ => hw q, Finset.sum_congr rfl fun q hq => by rw [hdiv q hq],
    Finset.sum_congr rfl fun q hq => hdiv q hq⟩

/-- **`#125.10a` Filter-Bank Split & Pure-`ℚ` Cauchy–Schwarz on `Q_lo`:** -/
theorem filter_bank_split_parseval_and_qlo_cauchy_schwarz (T : Finset ℕ) (S : ℕ) :
    Disjoint (qLoBand S) (qHiBand S) ∧ qLoBand S ∪ qHiBand S = sqCutoffPrimeBand S ∧
    parsevalE2Q T (sqCutoffPrimeBand S) = parsevalE2Q T (qLoBand S) + parsevalE2Q T (qHiBand S) ∧
    parsevalE2Q T (qHiBand S) =
      parsevalE2Q T (qHiK2Band S) + parsevalE2Q T (qHiK3Band S) +
      parsevalE2Q T (qHiK4Band S) + parsevalE2Q T (qHiRemBand S) ∧
    (orthLinearResidualQ T (qLoBand S)) ^ 2 ≤ ((qLoBand S).card : ℚ) * parsevalE2Q T (qLoBand S) ∧
    (orthAbsResidualQ T (qLoBand S)) ^ 2 ≤ ((qLoBand S).card : ℚ) * parsevalE2Q T (qLoBand S) := by
  have hdisj : Disjoint (qLoBand S) (qHiBand S) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_le_of_gt h2 h1
  have hunion : qLoBand S ∪ qHiBand S = sqCutoffPrimeBand S := by
    ext q; simp only [qLoBand, qHiBand, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hq => (le_or_gt q (mixedTriprimeCap S 1)).elim (fun h => Or.inl ⟨hq, h⟩) (fun h => Or.inr ⟨hq, h⟩)⟩
  obtain ⟨h12, h123, h1234, hu4⟩ := qHiBand_four_way_split S
  have hadd4 : parsevalE2Q T (qHiBand S) =
      parsevalE2Q T (qHiK2Band S) + parsevalE2Q T (qHiK3Band S) +
      parsevalE2Q T (qHiK4Band S) + parsevalE2Q T (qHiRemBand S) := by
    rw [← hu4, parsevalE2Q_union_of_disjoint _ _ _ h1234, parsevalE2Q_union_of_disjoint _ _ _ h123,
      parsevalE2Q_union_of_disjoint _ _ _ h12]
  have hcs_abs : (orthAbsResidualQ T (qLoBand S)) ^ 2 ≤ ((qLoBand S).card : ℚ) * parsevalE2Q T (qLoBand S) := by
    have h1 := rat_sq_sum_le_card_mul_sum_sq (qLoBand S) (fun q => |(channelHitCount T q : ℚ) - (T.card : ℚ) / (q : ℚ)|)
    unfold orthAbsResidualQ parsevalE2Q; simpa only [sq_abs] using h1
  exact ⟨hdisj, hunion, hunion ▸ parsevalE2Q_union_of_disjoint T _ _ hdisj, hadd4,
    rat_sq_sum_le_card_mul_sum_sq _ _, hcs_abs⟩

private theorem shadowS1_linear_decomp (T : Finset ℕ) (S : ℕ) :
    (shadowS1 T (sqCutoffPrimeBand S) : ℚ) =
      (T.card : ℚ) * (∑ q ∈ sqCutoffPrimeBand S, (1 : ℚ) / (q : ℚ)) +
        orthLinearResidualQ T (qLoBand S) + orthLinearResidualQ T (qHiBand S) := by
  have hfb := filter_bank_split_parseval_and_qlo_cauchy_schwarz T S
  have hsplit : orthLinearResidualQ T (qLoBand S) + orthLinearResidualQ T (qHiBand S) =
      orthLinearResidualQ T (sqCutoffPrimeBand S) := by
    unfold orthLinearResidualQ; rw [← Finset.sum_union hfb.1, hfb.2.1]
  rw [add_assoc, hsplit]; unfold orthLinearResidualQ shadowS1 channelHitCount
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring

/-- **Direct Type-I Linear Summation Interface on `Q_hi = (cut, S]` (`G2.63` + `M4` `#7` + `#097` `M1`):** -/
theorem qhi_typeI_linear_interface_m1_id7_g263 {S : ℕ} (hS : 4 ≤ S) {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) :
    (shadowS1 T (sqCutoffPrimeBand S) : ℚ) =
      (T.card : ℚ) * (∑ q ∈ sqCutoffPrimeBand S, (1 : ℚ) / (q : ℚ)) +
        orthLinearResidualQ T (qLoBand S) + orthLinearResidualQ T (qHiBand S) ∧
    orthLinearResidualQ T (qHiBand S) =
      orthLinearResidualQ T (qHiK2Band S) + orthLinearResidualQ T (qHiK3Band S) +
      orthLinearResidualQ T (qHiK4Band S) + orthLinearResidualQ T (qHiRemBand S) ∧
    (∀ q ∈ qHiBand S, ∀ n ∈ T, ¬ (q ^ 2 ∣ n)) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ q ∈ qHiBand S, S ≤ k * q → channelHitCount T q ≤ k) ∧
    (let C_k2 := (Finset.Icc (S + 1) ((S + 1) ^ 2 - 1)).filter (fun c => isRoughZ (Nat.sqrt S) c)
     (∀ c ∈ C_k2, ((qHiK2Band S).filter (fun q => q * c ∈ T)).card ≤ 1) ∧
     ∑ q ∈ qHiK2Band S, channelHitCount T q = ∑ c ∈ C_k2, ((qHiK2Band S).filter (fun q => q * c ∈ T)).card ∧
     ∑ q ∈ qHiK2Band S, channelHitCount T q ≤ C_k2.card) := by
  have hS1 : 1 ≤ S := by linarith
  obtain ⟨h12, h123, h1234, hu4⟩ := qHiBand_four_way_split S
  have hlin_hi : orthLinearResidualQ T (qHiBand S) =
      orthLinearResidualQ T (qHiK2Band S) + orthLinearResidualQ T (qHiK3Band S) +
      orthLinearResidualQ T (qHiK4Band S) + orthLinearResidualQ T (qHiRemBand S) := by
    unfold orthLinearResidualQ; rw [← hu4, Finset.sum_union h1234, Finset.sum_union h123, Finset.sum_union h12]
  have hnosq : ∀ q ∈ qHiBand S, ∀ n ∈ T, ¬ (q ^ 2 ∣ n) := by
    intro q hq n hn ⟨c, hnc⟩; obtain ⟨hq_band, hq_gt⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, _, _, hlt, hrough⟩ := tz4_bounds hS1 (hT hn)
    have hc0 : c ≠ 0 := fun hz => by rw [hz, mul_zero] at hnc; nlinarith
    have hc1 : c ≠ 1 := fun h1 => by
      rw [h1, mul_one] at hnc; have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq_band).1).2
      have hqq := Nat.mul_le_mul hle hle; rw [show q * q = q ^ 2 by ring, ← hnc] at hqq; linarith
    have hc2 : 2 ≤ c := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero hc0) hc1.symm)
    have hmf_gt := Nat.lt_of_not_ge fun hle => hrough c.minFac (Nat.minFac_prime (by linarith)) hle
      (dvd_trans (Nat.minFac_dvd c) ⟨q ^ 2, by rw [mul_comm, hnc]⟩)
    have hmul_le : q ^ 2 * (1 * Nat.sqrt S + 1) ≤ (S + 1) ^ 2 := by
      rw [one_mul]; exact le_trans (Nat.mul_le_mul_left (q ^ 2)
        (lt_of_lt_of_le hmf_gt (Nat.minFac_le (by linarith)))) (hnc ▸ by simpa [sq] using hlt.le)
    exact absurd hq_gt (not_lt_of_ge (Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa [sq] using hmul_le))))
  have hid7 : ∀ k : ℕ, 2 ≤ k → ∀ q ∈ qHiBand S, S ≤ k * q → channelHitCount T q ≤ k := by
    intro k hk q _ hkq; set H := (T.filter (fun n => q ∣ n)).image (fun n => n / q)
    have hcard_eq : channelHitCount T q = H.card := by
      unfold channelHitCount; refine Finset.card_bij (fun n _ => n / q) (fun n hn => Finset.mem_image.mpr ⟨n, hn, rfl⟩)
        (fun n₁ hn₁ n₂ hn₂ heq => by rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq])
        (fun c hc => let ⟨n, hn, hnc⟩ := Finset.mem_image.mp hc; ⟨n, hn, hnc⟩)
    rw [hcard_eq]; exact (tz4_polignac_cofactor_gap_and_card_le hS hk hkq H fun c hc => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hc; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]; exact hT (Finset.mem_filter.mp hn).1).2
  set C_k2 := (Finset.Icc (S + 1) ((S + 1) ^ 2 - 1)).filter (fun c => isRoughZ (Nat.sqrt S) c)
  have hm1_c : ∀ c ∈ C_k2, ((qHiK2Band S).filter (fun q => q * c ∈ T)).card ≤ 1 := fun c hc => by
    obtain ⟨hc_icc, hc_rough⟩ := Finset.mem_filter.mp hc
    have hc_odd : c % 2 = 1 := have hnd := hc_rough 2 Nat.prime_two (Nat.le_sqrt.mpr hS)
      (Nat.mod_two_eq_zero_or_one c).elim (fun h0 => absurd (Nat.dvd_of_mod_eq_zero h0) hnd) id
    exact (Finset.card_le_card fun q hq => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1, (Finset.mem_filter.mp hq).2⟩).trans
      ((osp_m1_gpf_gt_S_multiplicity_le_one hS hT).2.2 c (Finset.mem_Icc.mp hc_icc).1 hc_odd)
  have hfub : ∑ q ∈ qHiK2Band S, channelHitCount T q = ∑ c ∈ C_k2, ((qHiK2Band S).filter (fun q => q * c ∈ T)).card := by
    have hL : ∑ q ∈ qHiK2Band S, channelHitCount T q = ∑ q ∈ qHiK2Band S, ∑ c ∈ C_k2, (if q * c ∈ T then 1 else 0) :=
      Finset.sum_congr rfl fun q hq => by
        have hq_band := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hbij : (T.filter (fun n => q ∣ n)).card = (C_k2.filter (fun c => q * c ∈ T)).card := by
          refine Finset.card_bij (fun n _ => n / q) ?_ (fun n₁ hn₁ n₂ hn₂ heq => by
              rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq])
            (fun c hc => ⟨q * c, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, dvd_mul_right q c⟩, Nat.mul_div_cancel_left c hq_band.2.pos⟩)
          intro n hn; obtain ⟨hnT, hdvd⟩ := Finset.mem_filter.mp hn; obtain ⟨_, _, hhi, _, hrough⟩ := tz4_bounds hS1 (hT hnT)
          have hqc : q * (n / q) = n := Nat.mul_div_cancel' hdvd
          have hc_gt : S + 1 ≤ n / q := by
            by_contra hle; have h1 := Nat.mul_le_mul (Finset.mem_Ioc.mp hq_band.1).2 (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)); rw [hqc] at h1; linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_gt, (Nat.div_le_self n q).trans (by simpa [sq] using hhi)⟩,
            fun p hp hps hpd => hrough p hp hps (dvd_trans hpd ⟨q, by rw [mul_comm, hqc]⟩)⟩, by rwa [hqc]⟩
        unfold channelHitCount; rw [hbij, Finset.card_filter]
    rw [hL, Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => (Finset.card_filter _ _).symm
  exact ⟨shadowS1_linear_decomp T S, hlin_hi, hnosq, hid7, hm1_c, hfub, by rw [hfub]; exact (Finset.sum_le_sum hm1_c).trans (by simp)⟩

-- SECTION 5: HONEST `R8.1-GUARD-L2` / `R7-GUARD-L2` RATIONAL ACCOUNTING
def cAsymParsevalSplit (T : Finset ℕ) (S : ℕ) (D_lo D_hi : ℚ) : ℚ :=
  3 * ((T.card : ℚ) * (∑ q ∈ sqCutoffPrimeBand S, (1 : ℚ) / (q : ℚ)) + D_lo + D_hi)
def cAsymHybridSigned (T : Finset ℕ) (S : ℕ) (D_lo : ℚ) : ℚ :=
  3 * ((T.card : ℚ) * (∑ q ∈ sqCutoffPrimeBand S, (1 : ℚ) / (q : ℚ)) + D_lo + orthLinearResidualQ T (qHiBand S))
def cAsymHybridAbs (T : Finset ℕ) (S : ℕ) (D_lo : ℚ) : ℚ :=
  3 * ((T.card : ℚ) * (∑ q ∈ sqCutoffPrimeBand S, (1 : ℚ) / (q : ℚ)) + D_lo + |orthLinearResidualQ T (qHiBand S)|)

private theorem rat_abs_le_of_sq_le_sq {x D : ℚ} (hD : 0 ≤ D) (hx : x ^ 2 ≤ D ^ 2) : |x| ≤ D := by
  by_contra hgt; have hlt : D < |x| := lt_of_not_ge hgt; have hsq : D ^ 2 < |x| ^ 2 := by nlinarith
  rw [sq_abs] at hsq; linarith

/-- **Honest `R8.1-GUARD-L2` / `R7-GUARD-L2` Accounting & Conditional `OSP-06` Discharge:** -/
theorem r81_guard_l2_honest_parseval_typeI_accounting {S : ℕ} (hS : 1 ≤ S)
    {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) {D_lo D_hi : ℚ} (hDlo : 0 ≤ D_lo) (hDhi : 0 ≤ D_hi)
    (hCS_lo : ((qLoBand S).card : ℚ) * parsevalE2Q T (qLoBand S) ≤ D_lo ^ 2)
    (hCS_hi : ((qHiBand S).card : ℚ) * parsevalE2Q T (qHiBand S) ≤ D_hi ^ 2) :
    |orthLinearResidualQ T (qLoBand S)| ≤ D_lo ∧ |orthLinearResidualQ T (qHiBand S)| ≤ D_hi ∧
    (ospOActual T (sqCutoffPrimeBand S) : ℚ) ≤ 3 * (shadowS1 T (sqCutoffPrimeBand S) : ℚ) ∧
    3 * (shadowS1 T (sqCutoffPrimeBand S) : ℚ) ≤ cAsymHybridSigned T S D_lo ∧
    cAsymHybridSigned T S D_lo ≤ cAsymHybridAbs T S D_lo ∧
    cAsymHybridAbs T S D_lo ≤ cAsymParsevalSplit T S D_lo D_hi ∧
    (0 < ospSupply T + ospCredit T (sqCutoffPrimeBand S) →
      cAsymHybridAbs T S D_lo / ((ospSupply T + ospCredit T (sqCutoffPrimeBand S) : ℕ) : ℚ) < 1 →
      ospOActual T (sqCutoffPrimeBand S) < ospSupply T + ospCredit T (sqCutoffPrimeBand S) ∧
      1 ≤ ospWinners T ∧ ∃ p ∈ T, Nat.Prime p ∧ S * S < p ∧ p < (S + 1) * (S + 1)) := by
  have hfb := filter_bank_split_parseval_and_qlo_cauchy_schwarz T S
  have hbd_lo := rat_abs_le_of_sq_le_sq hDlo (hfb.2.2.2.2.1.trans hCS_lo)
  have hbd_hi : |orthLinearResidualQ T (qHiBand S)| ≤ D_hi :=
    rat_abs_le_of_sq_le_sq hDhi ((rat_sq_sum_le_card_mul_sum_sq (qHiBand S) _).trans hCS_hi)
  have ho_le : (ospOActual T (sqCutoffPrimeBand S) : ℚ) ≤ 3 * (shadowS1 T (sqCutoffPrimeBand S) : ℚ) := by
    exact_mod_cast (tz4_disjoint_lpf_gpf_zero_slack_and_osp06_conservation hS hT).2.2.2.2.2.2.2.2
  have h3s1_le : 3 * (shadowS1 T (sqCutoffPrimeBand S) : ℚ) ≤ cAsymHybridSigned T S D_lo := by
    unfold cAsymHybridSigned; rw [shadowS1_linear_decomp]; have := (abs_le.mp hbd_lo).2; linarith
  have hsigned_abs : cAsymHybridSigned T S D_lo ≤ cAsymHybridAbs T S D_lo := by
    unfold cAsymHybridSigned cAsymHybridAbs; have := le_abs_self (orthLinearResidualQ T (qHiBand S)); linarith
  have habs_split : cAsymHybridAbs T S D_lo ≤ cAsymParsevalSplit T S D_lo D_hi := by
    unfold cAsymHybridAbs cAsymParsevalSplit; linarith
  refine ⟨hbd_lo, hbd_hi, ho_le, h3s1_le, hsigned_abs, habs_split, fun hden_pos hratio => ?_⟩
  have hlt_q := (div_lt_one (Nat.cast_pos.mpr hden_pos)).mp hratio
  have ho_lt : ospOActual T (sqCutoffPrimeBand S) < ospSupply T + ospCredit T (sqCutoffPrimeBand S) := by
    exact_mod_cast (by linarith : (ospOActual T (sqCutoffPrimeBand S) : ℚ) < ((ospSupply T + ospCredit T (sqCutoffPrimeBand S) : ℕ) : ℚ))
  have hcons := (tz4_disjoint_lpf_gpf_zero_slack_and_osp06_conservation hS hT).2.2.2.2.2.2.2.1
  have hwin_pos : 1 ≤ ospWinners T := by linarith
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by unfold ospWinners at hwin_pos; linarith : 0 < (T.filter Nat.Prime).card)
  exact ⟨ho_lt, hwin_pos, p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2,
    (tz4_bounds hS (hT (Finset.mem_filter.mp hp).1)).2.1, (tz4_bounds hS (hT (Finset.mem_filter.mp hp).1)).2.2.2.1⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeOSPFtdmParsevalTypeIBridge
