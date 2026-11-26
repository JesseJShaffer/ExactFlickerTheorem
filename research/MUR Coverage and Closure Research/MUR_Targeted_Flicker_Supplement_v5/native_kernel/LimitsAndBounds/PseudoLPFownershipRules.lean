module

public import LimitsAndBounds.LPFownershipRules
public import ExactSpecies.PseudoExactSpeciesDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PseudoLPFownershipRules

@[expose] public section

/-- Classifies whether stripping `lpfOf n` removes a singleton `R`-factor (`v_{lpf}(n) = 1`)
    or peels inside a higher PrimeEX power (`v_{lpf}(n) ≥ 2`). -/
def isSingletonLPFPeel (n : ℕ) : Bool :=
  Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n) == 1

/-- **`S02` §9.2 (`ESR4` Proper Prime Support `q < n` & Union Pair Support, `MISC-S02-006`):**
    Uses strict `q < n` so prime-self has `∅`, and unions lower/upper supports so a target-resonant prime `q ∣ 2M`
    striking both endpoints counts **once** in `pairProperSupport` (`0` single-label excess at `(9, 9)`!). -/
def properPrimeSupport (J : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n ∩ J).filter (· < n)

def pairProperSupport (M R : ℕ) (J : Finset ℕ) : Finset ℕ :=
  properPrimeSupport J (M - R) ∪ properPrimeSupport J (M + R)

/-- **Track A `U1` Upper-Prime Source Carrier `C_M = {g ∈ [M, 2M - 3] | Nat.Prime g}` & Active Nonresonant Owners (`S02` §8.1):** -/
def upperPrimeSources (M : ℕ) : Finset ℕ :=
  (Finset.Icc M (2 * M - 3)).filter Nat.Prime

def activeNonresonantLPFOwners (M : ℕ) : Finset ℕ :=
  ((Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec M)).filter Nat.Prime).filter
    (fun p => ¬ (p ∣ 2 * M))

def blockedLowerCofactorCell (M p : ℕ) : Finset ℕ :=
  (Finset.Icc p (M / p)).filter (fun c =>
    Nat.Prime (2 * M - p * c) ∧ LPFownershipRules.lpfOf (p * c) = p)

private theorem presenceCoarse9_eq_PS_SQ_imp_k_ell_zero
    {I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple}
    (h : ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of I = .PS_SQ) :
    I.k = 0 ∧ I.ell = 0 := by
  unfold ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of at h
  by_cases hk : I.k == 0 <;> by_cases hj : I.j == 0 <;> by_cases hl : I.ell == 0
  · simp [hk, hj, hl] at h
  · simp [hk, hj, hl] at h
  · exact ⟨beq_iff_eq.mp hk, beq_iff_eq.mp hl⟩
  · simp [hk, hj, hl] at h
  · by_cases hk1 : I.k == 1 <;> simp [hk, hj, hl, hk1] at h
  · simp [hk, hj, hl] at h
  · simp [hk, hj, hl] at h
  · simp [hk, hj, hl] at h

theorem lpf_cofactor_chain2PseudoSquare_imp_even_power
    {n : ℕ} (hc : CompositeKnowledgeRules.IsProperComposite n)
    (h_psq : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) :
    2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n) ∧
    (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n)) % 2 = 0 := by
  have hn1 : 1 ≤ n := by linarith [hc.1]
  set p := LPFownershipRules.lpfOf n
  set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
  have hp : Nat.Prime p := Nat.minFac_prime (by linarith [hc.1])
  have hp_mem : p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
      ⟨hp, Nat.minFac_dvd n⟩
  obtain ⟨_, hnot0⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hp.two_le
  change ¬ p ^ (e + 1) ∣ n at hnot0
  have he_pos : 1 ≤ e := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot0
    exact hnot0 (Nat.minFac_dvd n)
  obtain ⟨hk0, hell0⟩ := presenceCoarse9_eq_PS_SQ_imp_k_ell_zero h_psq
  dsimp only [ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of] at hk0 hell0
  have hlin0 : ExactSpecies.PrimeEX.PrimeExDefinitions.linExp e = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp_mem).trans hk0.le)
  have hcb0 : ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp_mem).trans hell0.le)
  have he_even : e % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one e with hm0 | hm1
    · exact hm0
    · exfalso
      rcases eq_or_lt_of_le he_pos with he1 | he_gt1
      · rw [← he1] at hlin0
        dsimp only [ExactSpecies.PrimeEX.PrimeExDefinitions.linExp,
          ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp,
          Topologies.Domains.NaturalNumbers.natMin] at hlin0
        norm_num at hlin0
      · have hdiv_pos : 1 ≤ e / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
        have hcb1 : ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e = 1 := by
          unfold ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
          rw [LPFownershipRules.natMin_eq_min, hm1]
          exact min_eq_left hdiv_pos
        linarith
  have he2 : 2 ≤ e := by
    rcases eq_or_lt_of_le he_pos with he1 | hgt1
    · rw [← he1] at he_even; norm_num at he_even
    · exact Nat.succ_le_of_lt hgt1
  exact ⟨he2, he_even⟩

private theorem properPrimeSupport_eq_of_lt_bound {J : Finset ℕ} {x : ℕ}
    (hx2 : 2 ≤ x) (hJ : ∀ q : ℕ, 2 ≤ q → q ≤ x → q ∈ J) :
    (Nat.Prime x → properPrimeSupport J x = ∅) ∧
    (CompositeKnowledgeRules.IsProperComposite x →
      properPrimeSupport J x = ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x) := by
  have hx1 : 1 ≤ x := by linarith
  refine ⟨fun hpx => ?_, fun hcx => ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨hq_inter, hq_lt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_pr, hq_dvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mp
        (Finset.mem_of_mem_inter_left hq_inter)
    rcases hpx.eq_one_or_self_of_dvd q hq_dvd with rfl | rfl
    · exact absurd hq_pr.two_le (by norm_num)
    · exact (lt_irrefl _) hq_lt
  · ext q
    simp only [properPrimeSupport, Finset.mem_filter, Finset.mem_inter]
    constructor
    · exact fun h => h.1.1
    · intro hq_mem
      obtain ⟨hq_pr, hq_dvd⟩ :=
        (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mp hq_mem
      have hq_le : q ≤ x := Nat.le_of_dvd hx1 hq_dvd
      have hq_lt : q < x := lt_of_le_of_ne hq_le (fun heq => hcx.2 (heq ▸ hq_pr))
      exact ⟨⟨hq_mem, hJ q hq_pr.two_le hq_le⟩, hq_lt⟩

private theorem min'_primeSupportFinset_eq_lpfOf {x : ℕ} (hx2 : 2 ≤ x)
    (hne : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x).Nonempty) :
    (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x).min' hne = LPFownershipRules.lpfOf x := by
  have hx1 : 1 ≤ x := by linarith
  have hp : Nat.Prime (LPFownershipRules.lpfOf x) := Nat.minFac_prime (by linarith)
  have hmem : LPFownershipRules.lpfOf x ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mpr
      ⟨hp, Nat.minFac_dvd x⟩
  apply le_antisymm
  · exact Finset.min'_le _ _ hmem
  · refine Finset.le_min' _ _ _ fun q hq => ?_
    obtain ⟨hq_pr, hq_dvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mp hq
    exact Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd

/-- **`S02.23` (`ESR4` Proper-Support Incidence = Covered + Excess & `min = pairProperOwner` Adapter):** -/
theorem esr4_stage_incidence_eq_covered_add_excess
    (M : ℕ) (S J : Finset ℕ) :
    let C := S.filter (fun R => (pairProperSupport M R J).Nonempty)
    (∑ q ∈ J, (S.filter (fun R => q ∈ pairProperSupport M R J)).card) =
      C.card + ∑ R ∈ C, ((pairProperSupport M R J).card - 1) ∧
    (∀ R ∈ LPFownershipRules.midpointOddRadiusFinset M,
      ∀ h_ne : (pairProperSupport M R (Finset.Icc 2 (2 * M))).Nonempty,
        (pairProperSupport M R (Finset.Icc 2 (2 * M))).min' h_ne =
          LPFownershipRules.pairProperOwner M R) := by
  dsimp only
  set C := S.filter (fun R => (pairProperSupport M R J).Nonempty)
  refine ⟨?_, ?_⟩
  · have hswap :
        (∑ q ∈ J, (S.filter (fun R => q ∈ pairProperSupport M R J)).card) =
          ∑ R ∈ S, (J.filter (fun q => q ∈ pairProperSupport M R J)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hsubJ : ∀ R : ℕ, J.filter (fun q => q ∈ pairProperSupport M R J) = pairProperSupport M R J := by
      intro R
      ext q
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hq
      rcases Finset.mem_union.mp hq with hL | hU
      · exact (Finset.mem_inter.mp (Finset.mem_filter.mp hL).1).2
      · exact (Finset.mem_inter.mp (Finset.mem_filter.mp hU).1).2
    rw [hswap]
    simp_rw [hsubJ]
    have hsplit : (∑ R ∈ S, (pairProperSupport M R J).card) =
        ∑ R ∈ C, (pairProperSupport M R J).card := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ S) fun R hRS hnotC => ?_
      have hne_f : ¬ (pairProperSupport M R J).Nonempty := fun hne =>
        hnotC (Finset.mem_filter.mpr ⟨hRS, hne⟩)
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne_f)
    rw [hsplit]
    have h1 : C.card + ∑ R ∈ C, ((pairProperSupport M R J).card - 1) =
        ∑ R ∈ C, (1 + ((pairProperSupport M R J).card - 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1]
    refine Finset.sum_congr rfl fun R hRC => ?_
    have hpos : 1 ≤ (pairProperSupport M R J).card :=
      Finset.card_pos.mpr (Finset.mem_filter.mp hRC).2
    exact (Nat.add_sub_of_le hpos).symm
  · intro R hR h_ne
    have hbR := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hR
    set L := M - R
    set U := M + R
    have hL2 : 2 ≤ L := by linarith [hbR.2.2.1]
    have hU2 : 2 ≤ U := by linarith [hbR.2.2.2.1]
    have hL_le_2M : L ≤ 2 * M := by linarith [hbR.2.2.2.2.2.2.1]
    have hU_le_2M : U ≤ 2 * M := hbR.2.2.2.2.1
    have hJL : ∀ q : ℕ, 2 ≤ q → q ≤ L → q ∈ Finset.Icc 2 (2 * M) :=
      fun q hq2 hqL => Finset.mem_Icc.mpr ⟨hq2, hqL.trans hL_le_2M⟩
    have hJU : ∀ q : ℕ, 2 ≤ q → q ≤ U → q ∈ Finset.Icc 2 (2 * M) :=
      fun q hq2 hqU => Finset.mem_Icc.mpr ⟨hq2, hqU.trans hU_le_2M⟩
    have hL_cases := properPrimeSupport_eq_of_lt_bound hL2 hJL
    have hU_cases := properPrimeSupport_eq_of_lt_bound hU2 hJU
    unfold LPFownershipRules.pairProperOwner
    change _ =
      if CompositeKnowledgeRules.IsProperComposite L then
        if CompositeKnowledgeRules.IsProperComposite U then
          Topologies.Domains.NaturalNumbers.natMin (LPFownershipRules.lpfOf L) (LPFownershipRules.lpfOf U)
        else LPFownershipRules.lpfOf L
      else if CompositeKnowledgeRules.IsProperComposite U then LPFownershipRules.lpfOf U
      else 0
    by_cases hcL : CompositeKnowledgeRules.IsProperComposite L
    · by_cases hcU : CompositeKnowledgeRules.IsProperComposite U
      · rw [ite_eq_left hcL, ite_eq_left hcU, LPFownershipRules.natMin_eq_min]
        have heq_supp : pairProperSupport M R (Finset.Icc 2 (2 * M)) =
            ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset L ∪
              ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset U := by
          unfold pairProperSupport
          rw [hL_cases.2 hcL, hU_cases.2 hcU]
        have hneL : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset L).Nonempty :=
          ⟨LPFownershipRules.lpfOf L,
            (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by linarith)).mpr
              ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd L⟩⟩
        have hneU : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset U).Nonempty :=
          ⟨LPFownershipRules.lpfOf U,
            (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by linarith)).mpr
              ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd U⟩⟩
        have hmin_union : (pairProperSupport M R (Finset.Icc 2 (2 * M))).min' h_ne =
            min ((ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset L).min' hneL)
                ((ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset U).min' hneU) := by
          apply le_antisymm
          · exact le_min
              (Finset.le_min' _ _ _ fun q hq => Finset.min'_le _ _ (heq_supp ▸ Finset.mem_union_left _ hq))
              (Finset.le_min' _ _ _ fun q hq => Finset.min'_le _ _ (heq_supp ▸ Finset.mem_union_right _ hq))
          · refine Finset.le_min' _ _ _ fun q hq => ?_
            rcases Finset.mem_union.mp (heq_supp ▸ hq) with hqL | hqU
            · exact (min_le_left _ _).trans (Finset.min'_le _ _ hqL)
            · exact (min_le_right _ _).trans (Finset.min'_le _ _ hqU)
        rw [hmin_union, min'_primeSupportFinset_eq_lpfOf hL2 hneL,
          min'_primeSupportFinset_eq_lpfOf hU2 hneU]
      · rw [ite_eq_left hcL, ite_eq_right hcU]
        have hpU : Nat.Prime U := by by_contra hnp; exact hcU ⟨hU2, hnp⟩
        have heq_supp : pairProperSupport M R (Finset.Icc 2 (2 * M)) =
            ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset L := by
          unfold pairProperSupport
          rw [hL_cases.2 hcL, hU_cases.1 hpU, Finset.union_empty]
        have hneL : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset L).Nonempty :=
          heq_supp ▸ h_ne
        have hcongr : (pairProperSupport M R (Finset.Icc 2 (2 * M))).min' h_ne =
            (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset L).min' hneL := by
          congr 1
        exact hcongr.trans (min'_primeSupportFinset_eq_lpfOf hL2 hneL)
    · have hpL : Nat.Prime L := by by_contra hnp; exact hcL ⟨hL2, hnp⟩
      by_cases hcU : CompositeKnowledgeRules.IsProperComposite U
      · rw [ite_eq_right hcL, ite_eq_left hcU]
        have heq_supp : pairProperSupport M R (Finset.Icc 2 (2 * M)) =
            ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset U := by
          unfold pairProperSupport
          rw [hL_cases.1 hpL, hU_cases.2 hcU, Finset.empty_union]
        have hneU : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset U).Nonempty :=
          heq_supp ▸ h_ne
        have hcongr : (pairProperSupport M R (Finset.Icc 2 (2 * M))).min' h_ne =
            (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset U).min' hneU := by
          congr 1
        exact hcongr.trans (min'_primeSupportFinset_eq_lpfOf hU2 hneU)
      · exfalso
        have hpU : Nat.Prime U := by by_contra hnp; exact hcU ⟨hU2, hnp⟩
        have hemp : pairProperSupport M R (Finset.Icc 2 (2 * M)) = ∅ := by
          unfold pairProperSupport
          rw [hL_cases.1 hpL, hU_cases.1 hpU, Finset.union_empty]
        exact Finset.not_nonempty_empty (hemp ▸ h_ne)

/-- **`S02.17`–`S02.21` (`U1` Blocked Upper-Prime Nonresonance, Exact Cofactor Inversion & `CP` vs. `PC` Orientation Bridge `TF-S02-ORIENT-01`):** -/
theorem u1_nonresonant_cofactor_inversion_and_orientation_bridge
    {M : ℕ} (hM : 3 ≤ M) :
    let R_M := LPFownershipRules.midpointOddRadiusFinset M
    let PP := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .PP)
    let PC := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .PC)
    let CP := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .CP)
    let CC := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .CC)
    (∀ g ∈ upperPrimeSources M, CompositeKnowledgeRules.IsProperComposite (2 * M - g) →
      LPFownershipRules.lpfOf (2 * M - g) ∈ activeNonresonantLPFOwners M) ∧
    PP.card + (∑ p ∈ activeNonresonantLPFOwners M, (blockedLowerCofactorCell M p).card) =
      (upperPrimeSources M).card ∧
    (upperPrimeSources M).card = PP.card + CP.card ∧
    R_M.card = (upperPrimeSources M).card + PC.card + CC.card := by
  dsimp only
  set R_M := LPFownershipRules.midpointOddRadiusFinset M
  set PP := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .PP)
  set PC := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .PC)
  set CP := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .CP)
  set CC := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .CC)
  have h2M3_eq : (2 * M - 3) + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
  have hM2_eq : (M - 2) + 2 = M := Nat.sub_add_cancel (by linarith)
  have hcof_one_iff : ∀ x : ℕ, 2 ≤ x → (LPFownershipRules.lpfCofactor x = 1 ↔ Nat.Prime x) := by
    intro x hx2
    constructor
    · intro hz1
      rcases (LPFownershipRules.firstOwned_cofactor_dichotomy_and_roughness hx2).1 with ⟨_, hp⟩ | ⟨_, hpz, _⟩
      · exact hp
      · have hp2 : 2 ≤ LPFownershipRules.lpfOf x := (Nat.minFac_prime (by linarith)).two_le
        linarith
    · intro hp
      rcases (LPFownershipRules.firstOwned_cofactor_dichotomy_and_roughness hx2).1 with ⟨hz1, _⟩ | ⟨hc, _⟩
      · exact hz1
      · exact absurd hp hc.2
  have hregime_U_prime : ∀ R ∈ R_M,
      (LPFownershipRules.classifyJointCofactorRegime M R = .PP ∨
       LPFownershipRules.classifyJointCofactorRegime M R = .CP) ↔ Nat.Prime (M + R) := by
    intro R hR
    have hbR := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hR
    have hU := hcof_one_iff (M + R) (by linarith [hbR.2.2.2.1])
    unfold LPFownershipRules.classifyJointCofactorRegime
    by_cases hz : LPFownershipRules.lpfCofactor (M - R) = 1 <;>
      by_cases hw : LPFownershipRules.lpfCofactor (M + R) = 1
    · simp [hz, hw, hU.mp hw]
    · simp only [hz, hw, beq_self_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, or_self, false_iff]
      exact fun hpU => hw (hU.mpr hpU)
    · simp [hz, hw, hU.mp hw]
    · simp only [hz, hw, beq_iff_eq, ↓reduceIte, reduceCtorEq, or_self, false_iff]
      exact fun hpU => hw (hU.mpr hpU)
  have hregime_PP : ∀ R ∈ R_M,
      LPFownershipRules.classifyJointCofactorRegime M R = .PP ↔
        Nat.Prime (M - R) ∧ Nat.Prime (M + R) := by
    intro R hR
    exact (LPFownershipRules.jointOwner_four_regimes_square_budget_and_pairProperOwner hM hR).2.1
  have hg_bounds : ∀ g ∈ upperPrimeSources M,
      M ≤ g ∧ g + 3 ≤ 2 * M ∧ (2 * M - g) + g = 2 * M ∧ (g - M) + M = g ∧
      g % 2 = 1 ∧ (2 * M - g) % 2 = 1 := by
    intro g hg
    obtain ⟨hg_icc, hg_pr⟩ := Finset.mem_filter.mp hg
    obtain ⟨hMg, hg_hi⟩ := Finset.mem_Icc.mp hg_icc
    have hg3_le : g + 3 ≤ 2 * M := by linarith
    have hs : (2 * M - g) + g = 2 * M := Nat.sub_add_cancel (by linarith)
    have hgM : (g - M) + M = g := Nat.sub_add_cancel hMg
    have hgo : g % 2 = 1 := by
      rcases hg_pr.eq_two_or_odd with rfl | ho
      · linarith
      · exact ho
    refine ⟨hMg, hg3_le, hs, hgM, hgo, ?_⟩
    have hm := congrArg (· % 2) hs
    rw [Nat.add_mod, hgo, Nat.mul_mod_right] at hm
    have hlt2 : (2 * M - g) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases ((2 * M - g) % 2) <;> simp at hm ⊢
  have hconj1 : ∀ g ∈ upperPrimeSources M,
      CompositeKnowledgeRules.IsProperComposite (2 * M - g) →
        LPFownershipRules.lpfOf (2 * M - g) ∈ activeNonresonantLPFOwners M := by
    intro g hg hc
    obtain ⟨_, hg_pr⟩ := Finset.mem_filter.mp hg
    obtain ⟨hMg, _, hs, _, _, hL_odd⟩ := hg_bounds g hg
    set p := LPFownershipRules.lpfOf (2 * M - g)
    obtain ⟨hp_pr, _, hp_sq⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor hc
    have hp_ne2 : p ≠ 2 := fun h2 => by
      have hd : 2 ∣ 2 * M - g := Eq.subst (motive := fun x => x ∣ 2 * M - g) h2 (Nat.minFac_dvd (2 * M - g))
      have := Nat.mod_eq_zero_of_dvd hd; linarith
    have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp_pr.two_le hp_ne2.symm)
    have hp_le_sqM : p ≤ Topologies.Domains.NaturalNumbers.isqrtExec M := by
      apply hp_sq.trans
      rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
        Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
      exact Nat.sqrt_le_sqrt (by linarith)
    have hp_not_2M : ¬ (p ∣ 2 * M) := by
      intro hd2M
      rw [← hs] at hd2M
      have hpg : p ∣ g := (Nat.dvd_add_right (Nat.minFac_dvd (2 * M - g))).mp hd2M
      have hpeq : p = g := (Nat.prime_dvd_prime_iff_eq hp_pr hg_pr).mp hpg
      have hpp : p * p ≤ 2 * M - g :=
        (Nat.mul_le_mul hp_sq hp_sq).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec _).1
      nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hp_le_sqM⟩, hp_pr⟩, hp_not_2M⟩
  have hbij_upper : (PP ∪ CP).image (fun R => M + R) = upperPrimeSources M := by
    ext g
    dsimp only [PP, CP]
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨R, (⟨hR, hpp⟩ | ⟨hR, hcp⟩), rfl⟩
      · have hbR := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hR
        have hpU : Nat.Prime (M + R) := (hregime_U_prime R hR).mp (Or.inl hpp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith [hbR.2.1]⟩, hpU⟩
      · have hbR := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hR
        have hpU : Nat.Prime (M + R) := (hregime_U_prime R hR).mp (Or.inr hcp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith [hbR.2.1]⟩, hpU⟩
    · intro hg
      obtain ⟨_, hg_pr⟩ := Finset.mem_filter.mp hg
      obtain ⟨hMg, hg3_le, hs, hgM, _, hL_odd⟩ := hg_bounds g hg
      have heqL : M - (g - M) = 2 * M - g := Nat.sub_eq_of_eq_add (by linarith)
      have hR_mem : g - M ∈ R_M := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), ?_⟩
        rw [heqL]; exact hL_odd
      have heqU : M + (g - M) = g := by linarith
      refine ⟨g - M, ?_, heqU⟩
      have hg_pr' : Nat.Prime (M + (g - M)) := by rwa [heqU]
      rcases (hregime_U_prime (g - M) hR_mem).mpr hg_pr' with hpp | hcp
      · exact Or.inl ⟨hR_mem, hpp⟩
      · exact Or.inr ⟨hR_mem, hcp⟩
  have hconj3 : (upperPrimeSources M).card = PP.card + CP.card := by
    rw [← hbij_upper, Finset.card_image_of_injective _ (fun x y hxy => by linarith)]
    exact Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2)
  have hconj4 : R_M.card = (upperPrimeSources M).card + PC.card + CC.card := by
    rw [hconj3]
    have hdisj1 : Disjoint PP CP :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hdisj2 : Disjoint (PP ∪ CP) PC := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; cases h2),
             Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; cases h2)⟩
    have hdisj3 : Disjoint ((PP ∪ CP) ∪ PC) CC := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; cases h2),
              Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; cases h2)⟩,
             Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; cases h2)⟩
    have hunion : ((PP ∪ CP) ∪ PC) ∪ CC = R_M := by
      ext R
      dsimp only [PP, CP, PC, CC]
      simp only [Finset.mem_union, Finset.mem_filter]
      cases LPFownershipRules.classifyJointCofactorRegime M R <;> simp
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
      ← Finset.card_union_of_disjoint hdisj3, hunion]
  refine ⟨hconj1, ?_, hconj3, hconj4⟩
  rw [hconj3]
  congr 1
  set U_comp := (upperPrimeSources M).filter
    (fun g => CompositeKnowledgeRules.IsProperComposite (2 * M - g))
  have hCP_eq_Ucomp : CP.image (fun R => M + R) = U_comp := by
    ext g
    dsimp only [U_comp, CP]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨R, ⟨hR, hcp⟩, rfl⟩
      have hbR := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hR
      have hpU : Nat.Prime (M + R) := (hregime_U_prime R hR).mp (Or.inr hcp)
      have hnot_pL : ¬ Nat.Prime (M - R) := fun hpL => by
        have hpp := (hregime_PP R hR).mpr ⟨hpL, hpU⟩
        rw [hcp] at hpp; cases hpp
      have heqL : 2 * M - (M + R) = M - R := Nat.sub_eq_of_eq_add (by linarith [hbR.2.2.2.2.2.2.1])
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith [hbR.2.1]⟩, hpU⟩,
        by rw [heqL]; exact ⟨by linarith [hbR.2.2.1], hnot_pL⟩⟩
    · rintro ⟨hg, hc⟩
      obtain ⟨_, hg_pr⟩ := Finset.mem_filter.mp hg
      obtain ⟨hMg, hg3_le, hs, hgM, _, hL_odd⟩ := hg_bounds g hg
      have heqL : M - (g - M) = 2 * M - g := Nat.sub_eq_of_eq_add (by linarith)
      have hR_mem : g - M ∈ R_M := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), ?_⟩
        rw [heqL]; exact hL_odd
      have heqU : M + (g - M) = g := by linarith
      refine ⟨g - M, ⟨hR_mem, ?_⟩, heqU⟩
      have hg_pr' : Nat.Prime (M + (g - M)) := by rwa [heqU]
      rcases (hregime_U_prime (g - M) hR_mem).mpr hg_pr' with hpp | hcp
      · exfalso
        exact hc.2 (heqL ▸ ((hregime_PP (g - M) hR_mem).mp hpp).1)
      · exact hcp
  have hCP_card : CP.card = U_comp.card := by
    rw [← hCP_eq_Ucomp, Finset.card_image_of_injective _ (fun x y hxy => by linarith)]
  rw [hCP_card]
  have hU_fiber : U_comp.card =
      ∑ p ∈ activeNonresonantLPFOwners M,
        (U_comp.filter (fun g => LPFownershipRules.lpfOf (2 * M - g) = p)).card :=
    Finset.card_eq_sum_card_fiberwise fun g hg =>
      Finset.mem_coe.mpr (hconj1 g (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2)
  rw [hU_fiber]
  refine Finset.sum_congr rfl fun p hp_act => ?_
  obtain ⟨hp_in, _⟩ := Finset.mem_filter.mp hp_act
  obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp_in
  obtain ⟨hp3, _⟩ := Finset.mem_Icc.mp hp_icc
  have hcell_bij : (blockedLowerCofactorCell M p).image (fun c => 2 * M - p * c) =
      U_comp.filter (fun g => LPFownershipRules.lpfOf (2 * M - g) = p) := by
    ext g
    dsimp only [U_comp, blockedLowerCofactorCell]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨c, ⟨⟨hpc, hc_hi⟩, hg_pr, hlpf_pc⟩, rfl⟩
      have hpc_le_M : p * c ≤ M := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp_pr.pos).mp hc_hi
      have hpc_ge9 : 9 ≤ p * c := by nlinarith
      have h2M_pc_eq : (2 * M - p * c) + p * c = 2 * M := Nat.sub_add_cancel (by linarith)
      have h2M_sub : 2 * M - (2 * M - p * c) = p * c := Nat.sub_sub_self (by linarith)
      have hc_comp : CompositeKnowledgeRules.IsProperComposite (p * c) := by
        refine ⟨by linarith, fun hpr_pc => ?_⟩
        rcases hpr_pc.eq_one_or_self_of_dvd p (dvd_mul_right p c) with rfl | heq
        · linarith
        · nlinarith
      refine ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, hg_pr⟩,
        by rw [h2M_sub]; exact hc_comp⟩, by rw [h2M_sub]; exact hlpf_pc⟩
    · rintro ⟨⟨hg_up, hc_comp⟩, hlpf_eq⟩
      obtain ⟨_, hg_pr⟩ := Finset.mem_filter.mp hg_up
      obtain ⟨hMg, _, hs, _, _, _⟩ := hg_bounds g hg_up
      set c := LPFownershipRules.lpfCofactor (2 * M - g)
      have hmul : p * c = 2 * M - g := by
        rw [← hlpf_eq]; exact LPFownershipRules.lpfOf_mul_lpfCofactor (2 * M - g)
      obtain ⟨_, hp_le_c, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor hc_comp
      rw [hlpf_eq] at hp_le_c
      have hc_le_div : c ≤ M / p :=
        (Nat.le_div_iff_mul_le hp_pr.pos).mpr (by rw [mul_comm, hmul]; linarith)
      have h2M_pc : 2 * M - p * c = g := Nat.sub_eq_of_eq_add (by linarith)
      exact ⟨c, ⟨⟨hp_le_c, hc_le_div⟩, h2M_pc ▸ hg_pr, hmul ▸ hlpf_eq⟩, h2M_pc⟩
  rw [← hcell_bij, Finset.card_image_of_injOn]
  intro c1 hc1 c2 hc2 heq
  have hc1_hi : c1 ≤ M / p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc1).1).2
  have hc2_hi : c2 ≤ M / p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc2).1).2
  have hpc1 : p * c1 ≤ M := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp_pr.pos).mp hc1_hi
  have hpc2 : p * c2 ≤ M := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp_pr.pos).mp hc2_hi
  have hs1 : (2 * M - p * c1) + p * c1 = 2 * M := Nat.sub_add_cancel (by linarith)
  have hs2 : (2 * M - p * c2) + p * c2 = 2 * M := Nat.sub_add_cancel (by linarith)
  have hmul_eq : p * c1 = p * c2 := by linarith
  exact mul_left_cancel₀ hp_pr.ne_zero hmul_eq

theorem isSingletonLPFPeel_iff_and_pseudoSq_false {n : ℕ} :
    (isSingletonLPFPeel n = true ↔
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n) = 1) ∧
    (CompositeKnowledgeRules.IsProperComposite n →
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ →
      isSingletonLPFPeel n = false) := by
  refine ⟨by unfold isSingletonLPFPeel; exact beq_iff_eq, fun hc hpsq => ?_⟩
  have he2 := (lpf_cofactor_chain2PseudoSquare_imp_even_power hc hpsq).1
  unfold isSingletonLPFPeel
  exact beq_false_of_ne (by linarith)

end

end ExactFlickerTheorem.LimitsAndBounds.PseudoLPFownershipRules
