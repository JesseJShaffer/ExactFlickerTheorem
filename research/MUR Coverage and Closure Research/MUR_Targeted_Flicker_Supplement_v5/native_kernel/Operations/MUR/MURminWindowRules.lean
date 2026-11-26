module

public import Operations.OMC.OMCPairwiseOperations
public import LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.MUR.MURminWindowRules

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- Near-midpoint coprime odd-step radius window `[1, r_cap]` (`(M - r) % 2 = 1`, `Coprime M r`). -/
def murCoprimeRadiusWindow (M r_cap : ℕ) : Finset ℕ :=
  (Finset.Icc 1 r_cap).filter (fun r => (M - r) % 2 = 1 ∧ Nat.Coprime M r)

/-- **Four Exact Window-Selection Statistics `(K, I, P, G)` on Any Finite Subset `S ⊆ R_M` (`Window-Selection` §§2, 4):** -/
def windowProperPrimeSupport (J : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n ∩ J).filter (· < n)

def windowPairProperSupport (M R : ℕ) (J : Finset ℕ) : Finset ℕ :=
  windowProperPrimeSupport J (M - R) ∪ windowProperPrimeSupport J (M + R)

def windowCandidateCard (S : Finset ℕ) : ℕ := S.card

def windowRawProperIncidence (M : ℕ) (J S : Finset ℕ) : ℕ :=
  ∑ R ∈ S, (windowPairProperSupport M R J).card

def windowPriorOverlapCredit (M : ℕ) (J S : Finset ℕ) : ℕ :=
  ∑ R ∈ S, ((windowPairProperSupport M R J).card - 1)

def windowUnobstructedSurvivors (M : ℕ) (J S : Finset ℕ) : Finset ℕ :=
  S.filter (fun R => (windowPairProperSupport M R J).card = 0)

/-- **Prefix/Tail Cutoff Window Survivors `V_z(S)` & Tail-Obstructed Subset `T_z(S)` (`Window-Selection` §16):** -/
def windowPrefixSurvivors (M z : ℕ) (J S : Finset ℕ) : Finset ℕ :=
  windowUnobstructedSurvivors M (J.filter (· ≤ z)) S

def windowTailObstructed (M z : ℕ) (J S : Finset ℕ) : Finset ℕ :=
  (windowPrefixSurvivors M z J S) \ (windowUnobstructedSurvivors M J S)

/-- **Class 14 Bilateral `QRCoordinate` Proper-Divisor Admissibility `Adm_z(n)` (`MUR Review` §4.D, `GUARD-44`):** -/
def isProperPrimeAdmissible (z n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ q : ℕ, q ≤ z → Nat.Prime q →
    (Topologies.ModularTopologies.qrEncode n q).2 ≠ 0 ∨ n = q

noncomputable def murProperScreenedRadii (M z : ℕ) : Finset ℕ :=
  (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
    (fun R => isProperPrimeAdmissible z (M - R) ∧ isProperPrimeAdmissible z (M + R))

noncomputable def murRawScreenedRadii (M z : ℕ) : Finset ℕ :=
  (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
    (fun R => 2 ≤ M - R ∧ ∀ q : ℕ, q ≤ z → Nat.Prime q →
      (Topologies.ModularTopologies.qrEncode (M - R) q).2 ≠ 0 ∧
      (Topologies.ModularTopologies.qrEncode (M + R) q).2 ≠ 0)

noncomputable def murPrimeSelfRescueRadii (M z : ℕ) : Finset ℕ :=
  murProperScreenedRadii M z \ murRawScreenedRadii M z

theorem murMinWindow_upper_composites_le_two
    {M r_cap : ℕ}
    (T : LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer.FirstThreeNonDivisorPrimes M)
    (h_cap : M + r_cap < LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer.threePrimeHorizonH3 T) :
    ((murCoprimeRadiusWindow M r_cap).filter (fun r => ¬ Nat.Prime (M + r))).card ≤ 2 := by
  set C := (murCoprimeRadiusWindow M r_cap).filter (fun r => ¬ Nat.Prime (M + r))
  have hsub : C ⊆ {T.q0 * T.q0 - M, T.q0 * T.q1 - M} := by
    intro r hr
    obtain ⟨hr_win, hcomp⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_icc, hodd_lo, hcop⟩ := Finset.mem_filter.mp hr_win
    obtain ⟨hr1, hr_le⟩ := Finset.mem_Icc.mp hr_icc
    have hr_lt_M : r < M := by
      by_contra hge
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hge)] at hodd_lo
      norm_num at hodd_lo
    have hsum : (M - r) + 2 * r = M + r := by
      have := Nat.sub_add_cancel hr_lt_M.le; linarith
    have hodd_hi : (M + r) % 2 = 1 := by
      rw [← hsum, Nat.add_mul_mod_self_left, hodd_lo]
    have hlt_H3 : M + r < LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer.threePrimeHorizonH3 T :=
      lt_of_le_of_lt (Nat.add_le_add_left hr_le M) h_cap
    have hexc := (LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer.threePrimeHorizon_at_most_two_composite_exceptions
      T hr1 hodd_hi hcop hlt_H3 hcomp).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hexc with h1 | h2
    · exact Or.inl (by rw [← h1, Nat.add_sub_cancel_left])
    · exact Or.inr (by rw [← h2, Nat.add_sub_cancel_left])
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

theorem fundamental_window_identity_and_certified_selection
    {M z U_inc L_ov L_z U_z : ℕ} (J S : Finset ℕ) (hM : 3 ≤ M) :
    let K := windowCandidateCard S
    let I := windowRawProperIncidence M J S
    let P := windowPriorOverlapCredit M J S
    let G := windowUnobstructedSurvivors M J S
    K + P = I + G.card ∧
    (0 < G.card ↔ I < K + P) ∧
    (I ≤ U_inc → L_ov ≤ P → U_inc < K + L_ov → G.Nonempty) ∧
    G.card + (windowTailObstructed M z J S).card = (windowPrefixSurvivors M z J S).card ∧
    (L_z ≤ (windowPrefixSurvivors M z J S).card →
      (windowTailObstructed M z J S).card ≤ U_z → U_z < L_z → G.Nonempty) ∧
    (S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M →
      OMC.OMCPairwiseOperations.modularActiveOddStages M ⊆ J →
      ∀ R ∈ G, Nat.Prime (M - R) ∧ Nat.Prime (M + R)) := by
  dsimp only
  set kOf := fun R => (windowPairProperSupport M R J).card
  -- 1. Universal window identity K + P = I + G.card:
  have hKP : windowCandidateCard S + windowPriorOverlapCredit M J S =
      windowRawProperIncidence M J S + (windowUnobstructedSurvivors M J S).card := by
    unfold windowCandidateCard windowPriorOverlapCredit windowRawProperIncidence windowUnobstructedSurvivors
    have hpt : ∑ R ∈ S, (1 + (kOf R - 1)) = ∑ R ∈ S, (kOf R + (if kOf R = 0 then 1 else 0)) := by
      refine Finset.sum_congr rfl fun R _ => ?_
      rcases eq_or_lt_of_le (Nat.zero_le (kOf R)) with hz | hpos
      · rw [← hz]; simp
      · have hne : kOf R ≠ 0 := by linarith
        rw [ite_eq_right hne, add_zero]
        linarith [Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hpt
    have hG_card : (S.filter (fun R => kOf R = 0)).card = ∑ R ∈ S, if kOf R = 0 then 1 else 0 :=
      Finset.card_filter _ _
    dsimp only [kOf] at hpt hG_card
    linarith
  -- 2. Positivity & certified selection:
  have hpos_iff : 0 < (windowUnobstructedSurvivors M J S).card ↔
      windowRawProperIncidence M J S < windowCandidateCard S + windowPriorOverlapCredit M J S := by
    constructor <;> intro h <;> linarith
  have hsel : windowRawProperIncidence M J S ≤ U_inc →
      L_ov ≤ windowPriorOverlapCredit M J S →
      U_inc < windowCandidateCard S + L_ov →
      (windowUnobstructedSurvivors M J S).Nonempty := by
    intro h1 h2 h3
    exact Finset.card_pos.mp (hpos_iff.mpr (by linarith))
  -- 3. Prefix / tail decomposition:
  have hG_sub_pref : windowUnobstructedSurvivors M J S ⊆ windowPrefixSurvivors M z J S := by
    intro R hR
    unfold windowPrefixSurvivors
    unfold windowUnobstructedSurvivors at hR ⊢
    obtain ⟨hRS, hc0⟩ := Finset.mem_filter.mp hR
    refine Finset.mem_filter.mpr ⟨hRS, ?_⟩
    have hsub_supp : windowPairProperSupport M R (J.filter (· ≤ z)) ⊆
        windowPairProperSupport M R J := by
      intro q hq
      unfold windowPairProperSupport windowProperPrimeSupport at hq ⊢
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter] at hq ⊢
      exact hq.elim (fun ⟨⟨h1, h2, _⟩, h3⟩ => Or.inl ⟨⟨h1, h2⟩, h3⟩)
        (fun ⟨⟨h1, h2, _⟩, h3⟩ => Or.inr ⟨⟨h1, h2⟩, h3⟩)
    exact Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub_supp).trans hc0.le)
  have hpref_tail : (windowUnobstructedSurvivors M J S).card +
      (windowTailObstructed M z J S).card = (windowPrefixSurvivors M z J S).card := by
    unfold windowTailObstructed
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hG_sub_pref
  have htail_sel : L_z ≤ (windowPrefixSurvivors M z J S).card →
      (windowTailObstructed M z J S).card ≤ U_z → U_z < L_z →
      (windowUnobstructedSurvivors M J S).Nonempty := by
    intro h1 h2 h3
    exact Finset.card_pos.mp (by linarith)
  -- 4. Unobstructed survivor primality:
  have hsurv_primes : S ⊆ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M →
      OMC.OMCPairwiseOperations.modularActiveOddStages M ⊆ J →
      ∀ R ∈ windowUnobstructedSurvivors M J S, Nat.Prime (M - R) ∧ Nat.Prime (M + R) := by
    intro hS_sub hJ_sub R hRG
    obtain ⟨hRS, hc0⟩ := Finset.mem_filter.mp hRG
    have hempty : windowPairProperSupport M R J = ∅ := Finset.card_eq_zero.mp hc0
    have hRM := hS_sub hRS
    obtain ⟨hR_rng, hodd_lo⟩ := Finset.mem_filter.mp hRM
    have hR_lt : R < M - 2 := Finset.mem_range.mp hR_rng
    have hM2_sub : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
    have hlo3 : 3 ≤ M - R := Nat.le_sub_of_add_le (by linarith)
    have hhi3 : 3 ≤ M + R := by linarith
    have hhi_le : M + R ≤ 2 * M := by linarith
    have hsum : (M - R) + 2 * R = M + R := by
      have := Nat.sub_add_cancel (by linarith : R ≤ M); linarith
    have hodd_hi : (M + R) % 2 = 1 := by rw [← hsum, Nat.add_mul_mod_self_left, hodd_lo]
    have hprime_ep : ∀ x : ℕ, 3 ≤ x → x ≤ 2 * M → x % 2 = 1 →
        windowProperPrimeSupport J x = ∅ → Nat.Prime x := by
      intro x hx3 hx2M hx_odd hemp_x
      by_contra hnp
      have hm_pr : Nat.Prime x.minFac := Nat.minFac_prime (by linarith)
      have hm_dvd : x.minFac ∣ x := Nat.minFac_dvd x
      have hm_ne2 : x.minFac ≠ 2 := fun h2 => by
        have := Nat.mod_eq_zero_of_dvd (h2 ▸ hm_dvd); linarith
      have hm3 : 3 ≤ x.minFac := Nat.succ_le_of_lt (lt_of_le_of_ne hm_pr.two_le hm_ne2.symm)
      obtain ⟨_, hm_sq⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec (by linarith) hnp
      have hm_le : x.minFac ≤ Topologies.Domains.NaturalNumbers.isqrtExec (2 * M) := by
        apply hm_sq.trans
        rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
          Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
        exact Nat.sqrt_le_sqrt hx2M
      have hm_J : x.minFac ∈ J :=
        hJ_sub (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm3, hm_le⟩, hm_pr⟩)
      have hm_supp : x.minFac ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x :=
        (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by linarith)).mpr
          ⟨hm_pr, hm_dvd⟩
      have hm_lt : x.minFac < x := lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun heq => hnp (heq ▸ hm_pr)
      have hm_in : x.minFac ∈ windowProperPrimeSupport J x :=
        Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hm_supp, hm_J⟩, hm_lt⟩
      rw [hemp_x] at hm_in
      exact Finset.notMem_empty _ hm_in
    unfold windowPairProperSupport at hempty
    obtain ⟨he_lo, he_hi⟩ := Finset.union_eq_empty.mp hempty
    exact ⟨hprime_ep (M - R) hlo3 (by linarith) hodd_lo he_lo,
      hprime_ep (M + R) hhi3 hhi_le hodd_hi he_hi⟩
  exact ⟨hKP, hpos_iff, hsel, hpref_tail, htail_sel, hsurv_primes⟩

theorem properScreened_raw_rescue_split_and_sqrt_horizon
    {M z : ℕ} (hM : 3 ≤ M) :
    Disjoint (murRawScreenedRadii M z) (murPrimeSelfRescueRadii M z) ∧
    murRawScreenedRadii M z ∪ murPrimeSelfRescueRadii M z = murProperScreenedRadii M z ∧
    (murProperScreenedRadii M z).card =
      (murRawScreenedRadii M z).card + (murPrimeSelfRescueRadii M z).card ∧
    (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M - 3) ≤ z →
      murProperScreenedRadii M z =
        (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
          (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))) := by
  have hraw_sub : murRawScreenedRadii M z ⊆ murProperScreenedRadii M z := by
    intro R hR
    obtain ⟨hRM, hlo2, hall⟩ := Finset.mem_filter.mp hR
    refine Finset.mem_filter.mpr ⟨hRM, ⟨hlo2, fun q hqz hqp => Or.inl (hall q hqz hqp).1⟩,
      ⟨by linarith, fun q hqz hqp => Or.inl (hall q hqz hqp).2⟩⟩
  have hdisj : Disjoint (murRawScreenedRadii M z) (murPrimeSelfRescueRadii M z) :=
    Finset.disjoint_sdiff
  have hunion : murRawScreenedRadii M z ∪ murPrimeSelfRescueRadii M z = murProperScreenedRadii M z :=
    Finset.union_sdiff_of_subset hraw_sub
  have hcard : (murProperScreenedRadii M z).card =
      (murRawScreenedRadii M z).card + (murPrimeSelfRescueRadii M z).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  refine ⟨hdisj, hunion, hcard, ?_⟩
  intro hz_sqrt
  unfold murProperScreenedRadii
  refine Finset.filter_congr fun R hRM => ?_
  obtain ⟨hR_rng, _⟩ := Finset.mem_filter.mp hRM
  have hR_lt : R < M - 2 := Finset.mem_range.mp hR_rng
  have hM2_sub : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
  have hlo2 : 2 ≤ M - R := Nat.le_sub_of_add_le (by linarith)
  have hhi2 : 2 ≤ M + R := by linarith
  have hhi_cap : M + R ≤ 2 * M - 3 := Nat.le_sub_of_add_le (by linarith)
  have hlo_cap : M - R ≤ 2 * M - 3 := (Nat.sub_le M R).trans (Nat.le_sub_of_add_le (by linarith))
  have hadm_iff : ∀ x : ℕ, 2 ≤ x → x ≤ 2 * M - 3 → (isProperPrimeAdmissible z x ↔ Nat.Prime x) := by
    intro x hx2 hx_cap
    unfold isProperPrimeAdmissible Topologies.ModularTopologies.qrEncode
    dsimp only
    constructor
    · rintro ⟨_, hall⟩
      by_contra hnp
      have hm_pr : Nat.Prime x.minFac := Nat.minFac_prime (by linarith)
      obtain ⟨_, hm_sq⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec hx2 hnp
      have hm_z : x.minFac ≤ z := by
        apply hm_sq.trans (le_trans ?_ hz_sqrt)
        rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
          Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
        exact Nat.sqrt_le_sqrt hx_cap
      rcases hall x.minFac hm_z hm_pr with hmod_ne | heq
      · exact hmod_ne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))
      · exact hnp (heq ▸ hm_pr)
    · intro hpx
      refine ⟨hx2, fun q _ hqp => ?_⟩
      by_cases hmod : x % q = 0
      · rcases hpx.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | heq
        · linarith [hqp.two_le]
        · exact Or.inr heq.symm
      · exact Or.inl hmod
  rw [hadm_iff (M - R) hlo2 hlo_cap, hadm_iff (M + R) hhi2 hhi_cap]

end

end ExactFlickerTheorem.Operations.MUR.MURminWindowRules
