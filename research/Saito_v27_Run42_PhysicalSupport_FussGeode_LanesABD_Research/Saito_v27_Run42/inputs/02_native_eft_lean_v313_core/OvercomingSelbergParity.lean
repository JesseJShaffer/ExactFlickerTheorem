module

public import Operations.OMC.QuotientWaveShearCRT
public import Operations.MUR.MURsummation
public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OvercomingSelbergParity

@[expose] public section

/-- **`OSP-01` (Binary Divisibility Shadow & Symmetric 1D Parity Cancellation Trap — `CANDIDATE-GUARD-43`):** -/
def binaryDivisibilityShadow (z n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 z).filter
    (fun q => (Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅) && (n % q == 0))

structure Symmetric1DSieveTrap where
  A_supply : ℕ
  T_sym_cap : ℕ
  h_blind : A_supply ≤ T_sym_cap

/-- **`OSP-05` Bilateral `Ω`-Excess (`0` iff `.P_A × .P_A`, `1` on Chen `1+2` pairs):** -/
def bilateralOmegaExcess (a b : ℕ) : ℕ :=
  (Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega a +
   Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega b) - 2

/-- **`OSP-02`–`OSP-05` Four Discrete Asymmetry-Breaking Parity-Bypass Mechanisms:** -/
inductive ParityBypassMechanism where
  | M1_PreClipped2QupFubiniTranspose
  | M2_TopDownQuotientShearSeparation
  | M3_FTDMPrimeEXPolarityDeconstruct
  | M4_MultiStepPredecessorTurnover
  deriving DecidableEq, Repr

/-- **`OSP-06` Unified `ParityBypassCertificate`:** -/
structure ParityBypassCertificate where
  mechanism : ParityBypassMechanism
  A_supply : ℕ
  C_credit : ℕ
  O_actual : ℕ
  C_asym : ℕ
  N_winners : ℕ
  h_conservation : N_winners + O_actual = A_supply + C_credit
  h_asym_dom : O_actual ≤ C_asym
  h_strict_margin : C_asym < A_supply + C_credit

/-- **`OSP-06` Grounded `ParityBypassCertificate`:**
    Extends `ParityBypassCertificate` with explicit finite carrier sets `(supplySet, winnerSet, obstructedSet)`
    certifying `Disjoint winnerSet obstructedSet`, `winnerSet ⊆ supplySet`, and exact cardinality grounding. -/
structure GroundedParityBypassCertificate extends ParityBypassCertificate where
  supplySet : Finset ℕ
  winnerSet : Finset ℕ
  obstructedSet : Finset ℕ
  h_disj_wo : Disjoint winnerSet obstructedSet
  h_sub_w : winnerSet ⊆ supplySet
  h_card_sup : supplySet.card = A_supply
  h_card_win : winnerSet.card = N_winners
  h_card_obs : obstructedSet.card = O_actual

private theorem bigOmega_prime_eq_one {p : ℕ} (hp : Nat.Prime p) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega p = 1 := by
  have hp1 : 1 ≤ p := hp.pos
  have hsupp : Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport p = {p} := by
    ext q
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hp1, Finset.mem_singleton]
    exact ⟨fun ⟨hqp, hd⟩ => (Nat.prime_dvd_prime_iff_eq hqp hp).mp hd,
      fun e => by rw [e]; exact ⟨hp, dvd_refl p⟩⟩
  obtain ⟨hd, hnot2⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hp1 hp.two_le
  have he1 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p = 1 := by
    set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p
    have he_pos : 1 ≤ e := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot2; exact hnot2 (dvd_refl p)
    apply le_antisymm _ he_pos
    by_contra hgt1
    have h2 : p ^ 2 ∣ p := (Nat.pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1))).trans hd
    have hle := Nat.le_of_dvd hp1 h2
    nlinarith [hp.two_le]
  unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  rw [hsupp, Finset.sum_singleton, he1]

private theorem bigOmega_pos_of_ge_two {n : ℕ} (hn2 : 2 ≤ n) :
    1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n := by
  have hn1 : 1 ≤ n := by linarith
  have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hm_in : n.minFac ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
      ⟨hm_pr, Nat.minFac_dvd n⟩
  obtain ⟨_, hnot⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hm_pr.two_le
  have he1 : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n n.minFac := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot (Nat.minFac_dvd n)
  unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  exact he1.trans (Finset.single_le_sum
    (f := fun q => Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q)
    (fun _ _ => Nat.zero_le _) hm_in)

private theorem bigOmega_eq_one_iff_prime_local {n : ℕ} (hn2 : 2 ≤ n) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 1 ↔ Nat.Prime n := by
  constructor
  · intro hb1
    have hn1 : 1 ≤ n := by linarith
    have hsm_le : Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n ≤
        Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n := by
      unfold Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega
        Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpp, hpd⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp
      obtain ⟨_, hnot⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hpp.two_le
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hpd
    have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    have hm_in : n.minFac ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
        ⟨hm_pr, Nat.minFac_dvd n⟩
    have hsm_pos : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n :=
      Finset.card_pos.mpr ⟨n.minFac, hm_in⟩
    have hsm1 : Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n = 1 :=
      le_antisymm (hsm_le.trans hb1.le) hsm_pos
    have hdel0 : Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta n = 0 := by
      unfold Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta; rw [hb1, hsm1]
    have hall1 := (Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta_eq_zero_iff_all_exp_one hn1).mp hdel0
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsm1
    have hq_in : q ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n :=
      hq_eq ▸ Finset.mem_singleton_self q
    have hq_pr := ((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hq_in).1
    have hprod := LimitsAndBounds.CompositeKnowledgeRules.prod_primePower_eq_self hn1
    unfold ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset at hprod
    rw [hq_eq, Finset.prod_singleton, hall1 q hq_in, pow_one] at hprod
    exact hprod ▸ hq_pr
  · exact bigOmega_prime_eq_one

theorem selberg_binary_shadow_indistinguishable {z p₁ q₁ q₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (hzp : z < p₁) (hzq : z < q₁) (hq_le : q₁ ≤ q₂) :
    binaryDivisibilityShadow z p₁ = ∅ ∧
    binaryDivisibilityShadow z (q₁ * q₂) = ∅ ∧
    Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega p₁ = 1 ∧
    Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (q₁ * q₂) = 2 := by
  have hs_p1 : binaryDivisibilityShadow z p₁ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨hq_icc, hb⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq2, hqz⟩ := Finset.mem_Icc.mp hq_icc
    obtain ⟨h0, hmod⟩ := (Bool.and_eq_true _ _).mp hb
    have hqp : Nat.Prime q :=
      (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hq2).1.mpr (beq_iff_eq.mp h0)
    rcases hp₁.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)) with rfl | heq <;> linarith
  have hs_q12 : binaryDivisibilityShadow z (q₁ * q₂) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨hq_icc, hb⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq2, hqz⟩ := Finset.mem_Icc.mp hq_icc
    obtain ⟨h0, hmod⟩ := (Bool.and_eq_true _ _).mp hb
    have hqp : Nat.Prime q :=
      (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hq2).1.mpr (beq_iff_eq.mp h0)
    rcases hqp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)) with hd1 | hd2
    · have e := (Nat.prime_dvd_prime_iff_eq hqp hq₁).mp hd1; linarith
    · have e := (Nat.prime_dvd_prime_iff_eq hqp hq₂).mp hd2; linarith
  have hbo_q12 : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (q₁ * q₂) = 2 := by
    have hn1 : 1 ≤ q₁ * q₂ := Nat.mul_pos hq₁.pos hq₂.pos
    have hsupp : Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport (q₁ * q₂) = {q₁, q₂} := by
      ext r
      rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hrp, hd⟩ => ?_, fun h => ?_⟩
      · exact (hrp.dvd_mul.mp hd).elim
          (fun h1 => Or.inl ((Nat.prime_dvd_prime_iff_eq hrp hq₁).mp h1))
          (fun h2 => Or.inr ((Nat.prime_dvd_prime_iff_eq hrp hq₂).mp h2))
      · exact h.elim (fun e => by rw [e]; exact ⟨hq₁, dvd_mul_right q₁ q₂⟩)
          (fun e => by rw [e]; exact ⟨hq₂, dvd_mul_left q₂ q₁⟩)
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
    rw [hsupp]
    rcases eq_or_lt_of_le hq_le with rfl | hlt_q
    · rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self q₁), Finset.sum_singleton,
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hq₁.pos hq₁.pos hq₁]
      have he1 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec q₁ q₁ = 1 := by
        have hb := bigOmega_prime_eq_one hq₁
        unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega at hb
        have hs1 : Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport q₁ = {q₁} := by
          ext r; rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hq₁.pos,
            Finset.mem_singleton]
          exact ⟨fun ⟨hrp, hd⟩ => (Nat.prime_dvd_prime_iff_eq hrp hq₁).mp hd,
            fun e => by rw [e]; exact ⟨hq₁, dvd_refl _⟩⟩
        rwa [hs1, Finset.sum_singleton] at hb
      rw [he1]
    · rw [Finset.sum_pair (ne_of_lt hlt_q),
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hq₁.pos hq₂.pos hq₁,
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hq₁.pos hq₂.pos hq₂]
      have he0 : ∀ {a b : ℕ}, Nat.Prime a → Nat.Prime b → a ≠ b →
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec a b = 0 ∧
          Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec a a = 1 := by
        intro a b ha hb hne
        have e0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec a b = 0 := by
          obtain ⟨hd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec ha.pos hb.two_le
          by_contra hnz
          exact hne ((Nat.prime_dvd_prime_iff_eq hb ha).mp (dvd_trans (dvd_pow_self b hnz) hd)).symm
        have e1 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec a a = 1 := by
          have hb1 := bigOmega_prime_eq_one ha
          unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega at hb1
          have hs1 : Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport a = {a} := by
            ext r; rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff ha.pos,
              Finset.mem_singleton]
            exact ⟨fun ⟨hrp, hd⟩ => (Nat.prime_dvd_prime_iff_eq hrp ha).mp hd,
              fun e => by rw [e]; exact ⟨ha, dvd_refl _⟩⟩
          rwa [hs1, Finset.sum_singleton] at hb1
        exact ⟨e0, e1⟩
      rw [(he0 hq₂ hq₁ (ne_of_gt hlt_q)).1, (he0 hq₁ hq₂ (ne_of_lt hlt_q)).2,
        (he0 hq₁ hq₂ (ne_of_lt hlt_q)).1, (he0 hq₂ hq₁ (ne_of_gt hlt_q)).2]
  exact ⟨hs_p1, hs_q12, bigOmega_prime_eq_one hp₁, hbo_q12⟩

theorem osp01_selberg_symmetric_bound_cancels_to_zero
    (T : Symmetric1DSieveTrap) {z p₁ q₁ q₂ n : ℕ}
    (hp₁ : Nat.Prime p₁) (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (hzp : z < p₁) (hzq : z < q₁) (hq_le : q₁ ≤ q₂) :
    T.A_supply - T.T_sym_cap = 0 ∧
    binaryDivisibilityShadow z p₁ = ∅ ∧
    binaryDivisibilityShadow z (q₁ * q₂) = ∅ ∧
    (-1 : ℤ) ^ (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP p₁) +
      (-1 : ℤ) ^ (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP (q₁ * q₂)) = 0 ∧
    ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
      (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP p₁) =
        Topologies.Domains.SignedIntegerDomains.gaussI ∧
    ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
      (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP (q₁ * q₂)) =
        (-1 : Topologies.Domains.SignedIntegerDomains.GaussInt) ∧
    (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n % 2 = 0 →
      (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
        (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n)).im = 0) ∧
    (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n % 2 = 1 →
      (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
        (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n)).re = 0) := by
  obtain ⟨hs_p1, hs_q12, hbo_p1, hbo_q12⟩ :=
    selberg_binary_shadow_indistinguishable hp₁ hq₁ hq₂ hzp hzq hq_le
  have hbo1 : ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP p₁ = 1 := hbo_p1
  have hbo2 : ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP (q₁ * q₂) = 2 := hbo_q12
  have hmod1 := ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 1
  have hmod2 := ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 2
  have hmodn := ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor_sq_eq_liouville_and_mod4
    (ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n)
  refine ⟨Nat.sub_eq_zero_of_le T.h_blind, hs_p1, hs_q12, ?_, ?_, ?_, hmodn.2.2.2.2.2.1, hmodn.2.2.2.2.2.2⟩
  · rw [hbo1, hbo2]; norm_num
  · rw [hbo1, hmod1.2.2.1 rfl]; rfl
  · rw [hbo2, hmod2.2.2.2.1 rfl]; ext <;> simp

theorem osp02_preclipped_cell_transpose_cap
    {d x y : ℕ} (hd_odd : d % 2 = 1) (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1)
    (hdx : d ∣ x) (hdy : d ∣ y) (hle : x ≤ y) (h_span : y - x < 2 * d) :
    x = y := by
  have hd_diff : d ∣ y - x := Nat.dvd_sub hdy hdx
  have h2_diff : 2 ∣ y - x := by
    have hs := Nat.sub_add_cancel hle
    have hm := congrArg (· % 2) hs
    rw [Nat.add_mod, hx_odd, hy_odd] at hm
    rcases Nat.mod_two_eq_zero_or_one (y - x) with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · rw [h1] at hm; norm_num at hm
  have hcop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d => by
    have := Nat.mod_eq_zero_of_dvd h2d; linarith
  have h2d_diff : 2 * d ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd h2_diff hd_diff
  exact le_antisymm hle (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt h2d_diff h_span))

theorem osp03_quotient_shear_zero_slack_partition (W : Finset ℕ) (h2 : ∀ x ∈ W, 2 ≤ x) :
    (W.filter LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite).card =
      ∑ q ∈ W.image LimitsAndBounds.GPFownershipRules.gpfOf,
        ((W.filter LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite).filter
          (fun x => LimitsAndBounds.GPFownershipRules.gpfOf x = q)).card := by
  have _ := h2
  exact Finset.card_eq_sum_card_fiberwise fun x hx =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter x hx))

private theorem pseudoSpecies_eq_PS_SQ_imp_square {x : ℕ} (hx_pos : 1 ≤ x)
    (h_psq : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf x = .PS_SQ) :
    ∃ T : ℕ, x = T * T := by
  unfold ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf
    ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of at h_psq
  set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of x
  have hk_ell_0 : I.k = 0 ∧ I.ell = 0 := by
    by_cases hk : I.k == 0 <;> by_cases hj : I.j == 0 <;> by_cases hl : I.ell == 0
    · simp [hk, hj, hl] at h_psq
    · simp [hk, hj, hl] at h_psq
    · exact ⟨beq_iff_eq.mp hk, beq_iff_eq.mp hl⟩
    · simp [hk, hj, hl] at h_psq
    · by_cases hk1 : I.k == 1 <;> simp [hk, hj, hl, hk1] at h_psq
    · simp [hk, hj, hl] at h_psq
    · simp [hk, hj, hl] at h_psq
    · simp [hk, hj, hl] at h_psq
  obtain ⟨hk0, hell0⟩ := hk_ell_0
  have hk_sum : ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x,
      ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x p) = 0 := hk0
  have hell_sum : ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x,
      ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x p) = 0 := hell0
  rw [Finset.sum_eq_zero_iff] at hk_sum hell_sum
  set T := ∏ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x,
    p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x p)
  refine ⟨T, ?_⟩
  have hprod := (LimitsAndBounds.CompositeKnowledgeRules.prod_primePower_eq_self hx_pos).symm
  rw [hprod]
  dsimp only [T]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x p
  have hrec := (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity e).1
  rw [hk_sum p hp, hell_sum p hp, zero_add, mul_zero, add_zero] at hrec
  conv_lhs => rw [← hrec, mul_comm 2 _, pow_mul, sq]

theorem osp04_chain2_polarity_exclusion {x : ℕ} (h_mod6 : x % 6 = 5) :
    ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf x ≠ .PS_SQ := by
  intro hpsq
  have hx1 : 1 ≤ x := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at h_mod6; norm_num at h_mod6
  obtain ⟨T, rfl⟩ := pseudoSpecies_eq_PS_SQ_imp_square hx1 hpsq
  exact LimitsAndBounds.UniversalModularRestrictions.mod6_five_isSquareImmune T h_mod6

theorem bilateralOmegaExcess_eq_zero_iff_pa_pair {a b : ℕ} (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) :
    (bilateralOmegaExcess a b = 0 ↔
      a ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      b ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) ∧
    ((a ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega b = 2) →
      bilateralOmegaExcess a b = 1) := by
  have ha_pos := bigOmega_pos_of_ge_two ha2
  have hb_pos := bigOmega_pos_of_ge_two hb2
  refine ⟨?_, ?_⟩
  · unfold bilateralOmegaExcess
    constructor
    · intro h0
      have hle2 : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega a +
          Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega b ≤ 2 := Nat.le_of_sub_eq_zero h0
      exact ⟨(bigOmega_eq_one_iff_prime_local ha2).mp (by linarith),
        (bigOmega_eq_one_iff_prime_local hb2).mp (by linarith)⟩
    · rintro ⟨hpa, hpb⟩
      rw [bigOmega_prime_eq_one hpa, bigOmega_prime_eq_one hpb]
  · rintro ⟨hpa, hbob⟩
    unfold bilateralOmegaExcess
    rw [bigOmega_prime_eq_one hpa, hbob]

theorem osp06_winners_pos_of_parity_bypass (P : ParityBypassCertificate) :
    1 ≤ P.N_winners := by
  have h1 := P.h_conservation
  have h2 := P.h_asym_dom
  have h3 := P.h_strict_margin
  linarith

theorem osp04_ftdm_sample_polarity_exclusion {A n : ℕ} :
    let s := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A n
    s.mod12Rail ∈ ({some .R5, some .R7, some .R11} :
      Finset (Option ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail)) →
      s.pseudo9 ≠ .PS_SQ := by
  dsimp only [FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample]
  intro hrail hpsq
  have hn1 : 1 ≤ n := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at hrail
    have hr0 : ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf 0 = none := rfl
    rw [hr0] at hrail
    simp at hrail
  have hrsc := (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hn1).1
  rw [hrsc] at hpsq
  obtain ⟨T, hn_sq⟩ := pseudoSpecies_eq_PS_SQ_imp_square hn1 hpsq
  obtain ⟨h5, h7, h11⟩ := LimitsAndBounds.UniversalModularRestrictions.mod12_five_seven_eleven_areSquareImmune
  unfold ExactSpecies.FourRailPrimeSpecies.mod12PrimeRailOf at hrail
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrail
  by_cases c1 : n % 12 = 1
  · simp [c1] at hrail
  · have b1 : (n % 12 == 1) = false := beq_false_of_ne c1
    simp only [b1, Bool.false_eq_true, ↓reduceIte] at hrail
    by_cases c5 : n % 12 = 5
    · exact h5 T (hn_sq ▸ c5)
    · have b5 : (n % 12 == 5) = false := beq_false_of_ne c5
      simp only [b5, Bool.false_eq_true, ↓reduceIte] at hrail
      by_cases c7 : n % 12 = 7
      · exact h7 T (hn_sq ▸ c7)
      · have b7 : (n % 12 == 7) = false := beq_false_of_ne c7
        simp only [b7, Bool.false_eq_true, ↓reduceIte] at hrail
        by_cases c11 : n % 12 = 11
        · exact h11 T (hn_sq ▸ c11)
        · have b11 : (n % 12 == 11) = false := beq_false_of_ne c11
          rw [b11] at hrail; simp at hrail

theorem osp05_ftdm_pair_omegaExcess_eq_zero_iff_PA_PA {A a b : ℕ}
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) :
    let lo := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A a
    let hi := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A b
    (lo.bigOmega + hi.bigOmega) - 2 = 0 ↔ lo.species14 = .P_A ∧ hi.species14 = .P_A := by
  dsimp only
  have ha1 : 1 ≤ a := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hr_a := (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical ha1).1
  have hr_b := (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hb1).1
  have hom_a := (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation ha1).2.2.2.2.2.2
  have hom_b := (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hb1).2.2.2.2.2.2
  dsimp only [FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample] at hom_a hom_b ⊢
  rw [hr_a, hr_b, hom_a, hom_b]
  change bilateralOmegaExcess a b = 0 ↔
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf a = .P_A ∧
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf b = .P_A
  rw [(bilateralOmegaExcess_eq_zero_iff_pa_pair ha2 hb2).1,
    FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime ha2,
    FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hb2]
  rfl

theorem osp06_grounded_winners_of_bilateralFTDM_margin
    {A W M C_asym : ℕ} (hW : 0 < W) (hM : 3 ≤ M)
    (R_cand : Finset ℕ) (hR : ∀ r ∈ R_cand, r ≤ M - 2)
    (h_dom : (R_cand.filter (fun r =>
      ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).loSample r).species14 = .P_A ∧
      ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).hiSample r).species14 ≠ .P_A)).card ≤ C_asym)
    (h_margin : C_asym < (R_cand.filter (fun r =>
      ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).loSample r).species14 = .P_A)).card) :
    let C := OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand
    let G_win := R_cand.filter (fun r => (C.loSample r).species14 = .P_A ∧ (C.hiSample r).species14 = .P_A)
    (∃ P : GroundedParityBypassCertificate,
      P.winnerSet = G_win ∧ P.N_winners = G_win.card ∧ 1 ≤ P.N_winners) ∧
    G_win.Nonempty ∧
    (∀ r ∈ G_win,
      (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) := by
  dsimp only
  set C := OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand
  set L_sup := R_cand.filter (fun r => (C.loSample r).species14 = .P_A)
  set G_win := R_cand.filter (fun r => (C.loSample r).species14 = .P_A ∧ (C.hiSample r).species14 = .P_A)
  set B_bad := R_cand.filter (fun r => (C.loSample r).species14 = .P_A ∧ (C.hiSample r).species14 ≠ .P_A)
  have hdisj : Disjoint G_win B_bad :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
  have hunion : G_win ∪ B_bad = L_sup := by
    ext r; simp only [G_win, B_bad, L_sup, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun ⟨hr, h1, _⟩ => ⟨hr, h1⟩) (fun ⟨hr, h1, _⟩ => ⟨hr, h1⟩),
      fun ⟨hr, h1⟩ => if h2 : (C.hiSample r).species14 = .P_A then Or.inl ⟨hr, h1, h2⟩
        else Or.inr ⟨hr, h1, h2⟩⟩
  have hcons : G_win.card + B_bad.card = L_sup.card + 0 := by
    rw [add_zero, ← Finset.card_union_of_disjoint hdisj, hunion]
  let P_cert : GroundedParityBypassCertificate :=
    { mechanism := .M2_TopDownQuotientShearSeparation
      A_supply := L_sup.card
      C_credit := 0
      O_actual := B_bad.card
      C_asym := C_asym
      N_winners := G_win.card
      h_conservation := hcons
      h_asym_dom := h_dom
      h_strict_margin := by rw [add_zero]; exact h_margin
      supplySet := L_sup
      winnerSet := G_win
      obstructedSet := B_bad
      h_disj_wo := hdisj
      h_sub_w := fun r hr => let ⟨h1, h2, _⟩ := Finset.mem_filter.mp hr; Finset.mem_filter.mpr ⟨h1, h2⟩
      h_card_sup := rfl
      h_card_win := rfl
      h_card_obs := rfl }
  have hpos := osp06_winners_pos_of_parity_bypass P_cert.toParityBypassCertificate
  refine ⟨⟨P_cert, rfl, rfl, hpos⟩, Finset.card_pos.mp hpos, ?_⟩
  intro r hr
  obtain ⟨hr_cand, hlo_pa, hhi_pa⟩ := Finset.mem_filter.mp hr
  have hr_le := hR r hr_cand
  have hM2_s : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
  have hlo2 : 2 ≤ M - r := Nat.le_sub_of_add_le (by linarith)
  have hhi2 : 2 ≤ M + r := by linarith
  have hr_lo := (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical
    (n := M - r) (by linarith)).1
  have hr_hi := (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical
    (n := M + r) (by linarith)).1
  dsimp only [C, OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier,
    FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet,
    FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample] at hlo_pa hhi_pa
  rw [hr_lo] at hlo_pa
  rw [hr_hi] at hhi_pa
  exact ⟨(FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hlo2).mp hlo_pa,
    (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hhi2).mp hhi_pa⟩

theorem osp06_winners_of_bilateralFTDM_margin
    {A W M C_asym : ℕ} (hW : 0 < W) (hM : 3 ≤ M)
    (R_cand : Finset ℕ) (hR : ∀ r ∈ R_cand, r ≤ M - 2)
    (h_dom : (R_cand.filter (fun r =>
      ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).loSample r).species14 = .P_A ∧
      ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).hiSample r).species14 ≠ .P_A)).card ≤ C_asym)
    (h_margin : C_asym < (R_cand.filter (fun r =>
      ((OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand).loSample r).species14 = .P_A)).card) :
    let C := OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier A W M hW R_cand
    let G_win := R_cand.filter (fun r => (C.loSample r).species14 = .P_A ∧ (C.hiSample r).species14 = .P_A)
    (∃ P : ParityBypassCertificate, P.N_winners = G_win.card ∧ 1 ≤ P.N_winners) ∧
    G_win.Nonempty ∧
    (∀ r ∈ G_win,
      (M - r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      (M + r) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) := by
  obtain ⟨⟨P, _, hN, hpos⟩, hne, hall⟩ :=
    osp06_grounded_winners_of_bilateralFTDM_margin hW hM R_cand hR h_dom h_margin
  exact ⟨⟨P.toParityBypassCertificate, hN, hpos⟩, hne, hall⟩

end

end ExactFlickerTheorem.Operations.OvercomingSelbergParity
