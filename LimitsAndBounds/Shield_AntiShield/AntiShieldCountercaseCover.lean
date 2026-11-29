module

public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence
public import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)

/-- Residual non-trivial Goldbach midpoint `M`: `4 ≤ M`, `M` is composite (`2M ≠ M + M` prime), and `2M - 3` is composite. -/
def ResidualMidpoint (M : ℕ) : Prop :=
  4 ≤ M ∧ ¬ Nat.Prime M ∧ ¬ Nat.Prime (2 * M - 3)

/-- Anti-Shield Countercase Hypothesis: every odd prime `p ∈ [3, M - 1]` has composite mirror `2 * M - p`. -/
def AntiShieldCountercase (M : ℕ) : Prop :=
  ResidualMidpoint M ∧ ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p < M → ¬ Nat.Prime (2 * M - p)

/-- **V58 `QRCoordinate` Proper Prime Strike & V56/V58 Coverage Objects (`Perfect Anti-Shield` §3, `GUARD-44`):**
    Uses `LPFownershipRules.midpointOddRadiusFinset M` (`= Φ_M`, exact card `(M - 1) / 2` for all `M ≥ 3`). -/
def v58PrimeProperStrike (n q : ℕ) : Prop :=
  Nat.Prime q ∧ (Topologies.ModularTopologies.qrEncode n q).2 = 0 ∧ q < n

def v58RayProperStrike (M r q : ℕ) : Prop :=
  v58PrimeProperStrike (M - r) q ∨ v58PrimeProperStrike (M + r) q

/-- **Computable V58 Canonical `(Bool × ℕ)` Blocked-Owner Key (`Perfect Anti-Shield` §4, defined before classical local instance):**
    Uses `lpfCofactor (M - r) != 1` (`0` decidability tactic!) to select `(false, lpfOf (M - r))` when `M - r` is composite,
    else `(true, lpfOf (M + r))`! -/
def v58CanonicalOwnerKey (M r : ℕ) : Bool × ℕ :=
  if LPFownershipRules.lpfCofactor (M - r) != 1 then
    (false, LPFownershipRules.lpfOf (M - r))
  else
    (true, LPFownershipRules.lpfOf (M + r))

attribute [local instance 10] Classical.propDecidable

noncomputable def v56BlockedOffsets (M : ℕ) : Finset ℕ :=
  (LPFownershipRules.midpointOddRadiusFinset M).filter
    (fun r => ¬ Nat.Prime (M - r) ∨ ¬ Nat.Prime (M + r))

noncomputable def v56GoldbachWitnesses (M : ℕ) : Finset ℕ :=
  (LPFownershipRules.midpointOddRadiusFinset M).filter
    (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))

def v56AllBlocked (M : ℕ) : Prop :=
  v56GoldbachWitnesses M = ∅

noncomputable def v58ProperBlockedOffsets (M : ℕ) : Finset ℕ :=
  (LPFownershipRules.midpointOddRadiusFinset M).filter
    (fun r => ∃ q ∈ Finset.Icc 2 (2 * M), v58RayProperStrike M r q)

noncomputable def v58RawAntiShieldIncidences (M : ℕ) : Finset (ℕ × ℕ) :=
  (LPFownershipRules.midpointOddRadiusFinset M ×ˢ Finset.Icc 2 (2 * M)).filter
    (fun rq => v58RayProperStrike M rq.1 rq.2)

noncomputable def v58RawCoveredRays (M : ℕ) : Finset ℕ :=
  (v58RawAntiShieldIncidences M).image Prod.fst

def v58PerfectAntiShield (M : ℕ) : Prop :=
  v58RawCoveredRays M = LPFownershipRules.midpointOddRadiusFinset M

noncomputable def v58OwnerFiber (M : ℕ) (key : Bool × ℕ) : Finset ℕ :=
  (v56BlockedOffsets M).filter (fun r => v58CanonicalOwnerKey M r = key)

/-- **V59 Incidence Fiber `I_M(r)` & Redundancy Excess `X_M = ∑_{r ∈ B_M} (|I_M(r)| - 1)` (`Perfect Anti-Shield` §5):** -/
noncomputable def v59IncidenceFiber (M r : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (2 * M)).filter (fun q => v58RayProperStrike M r q)

noncomputable def v59RedundancyExcess (M : ℕ) : ℕ :=
  ∑ r ∈ v58ProperBlockedOffsets M, ((v59IncidenceFiber M r).card - 1)

/-- **September `H / D / C` Anti-Shield Envelope (`Anti-Shield Review` §5 & §11.2):** -/
noncomputable def antiShieldRawSafeH {α : Type*} (P : Finset α) (Q : Finset ℕ)
    (rawHit : ℕ → α → Prop) : Finset α :=
  P.filter (fun r => ∀ q ∈ Q, ¬ rawHit q r)

noncomputable def antiShieldProperSurvC {α : Type*} (P : Finset α) (Q : Finset ℕ)
    (properHit : ℕ → α → Prop) : Finset α :=
  P.filter (fun r => ∀ q ∈ Q, ¬ properHit q r)

noncomputable def antiShieldRescueD {α : Type*} [DecidableEq α] (P : Finset α) (Q : Finset ℕ)
    (rawHit properHit : ℕ → α → Prop) : Finset α :=
  Q.biUnion (fun q => P.filter (fun r => rawHit q r ∧ ¬ properHit q r))

/-- **Master 6-Method `AntiShieldRefutationCertificate M` (`Anti-Shield Detailed Review` §6 Table):** -/
inductive AntiShieldRefutationCertificate (M : ℕ) : Prop where
  | directPhysicalCoverage (U_M : ℕ)
      (h_le : (v56BlockedOffsets M).card ≤ U_M)
      (h_lt : U_M < (LPFownershipRules.midpointOddRadiusFinset M).card)
  | firstMomentHDC (Q T : Finset ℕ) (L_tail : Finset ℕ)
      (rawHit properHit : ℕ → ℕ → Prop)
      (h_imp : ∀ q ∈ Q, ∀ r ∈ LPFownershipRules.midpointOddRadiusFinset M, properHit q r → rawHit q r)
      (hC_gold : antiShieldProperSurvC (LPFownershipRules.midpointOddRadiusFinset M) Q properHit \ L_tail ⊆
        v56GoldbachWitnesses M)
      (hL_sub : L_tail ⊆ antiShieldProperSurvC (LPFownershipRules.midpointOddRadiusFinset M) Q properHit)
      (hL_cov : L_tail ⊆ T.biUnion (fun p =>
        (antiShieldRawSafeH (LPFownershipRules.midpointOddRadiusFinset M) Q rawHit ∪
          antiShieldRescueD (LPFownershipRules.midpointOddRadiusFinset M) Q rawHit properHit).filter (rawHit p)))
      (h_b1_lt :
        (∑ p ∈ T, ((antiShieldRawSafeH (LPFownershipRules.midpointOddRadiusFinset M) Q rawHit ∪
          antiShieldRescueD (LPFownershipRules.midpointOddRadiusFinset M) Q rawHit properHit).filter
            (rawHit p)).card) <
          (antiShieldRawSafeH (LPFownershipRules.midpointOddRadiusFinset M) Q rawHit).card)
  | bilateralOverlap (A_z B_L B_U : Finset ℕ) (U_L U_U I_min : ℕ)
      (hA_sub : A_z ⊆ LPFownershipRules.midpointOddRadiusFinset M)
      (hL_sub : B_L ⊆ A_z) (hU_sub : B_U ⊆ A_z)
      (h_cov : A_z ∩ v56BlockedOffsets M ⊆ B_L ∪ B_U)
      (hUL : B_L.card ≤ U_L) (hUU : B_U.card ≤ U_U)
      (hI : I_min ≤ (B_L ∩ B_U).card)
      (h_strict : U_L + U_U < A_z.card + I_min)
  | tailOwnerSlotCapacity (RayOffsets PhaseSlots : Finset ℕ) (TailCap : ℕ)
      (h_ray_tail : v58PerfectAntiShield M → RayOffsets.card ≤ TailCap)
      (h_ray_phase : v58PerfectAntiShield M → RayOffsets.card ≤ PhaseSlots.card)
      (h_strict : Topologies.Domains.NaturalNumbers.natMin TailCap PhaseSlots.card < RayOffsets.card)
  | upperPrimeSourceBudget (U_bad L_cand : ℕ)
      (h_bad : ((BilateralShieldCoalescence.activeObstructionAlphabet M).biUnion
        (BilateralShieldCoalescence.clippedBadUpperClass M)).card ≤ U_bad)
      (h_cand : L_cand ≤ (BilateralShieldCoalescence.upperPrimeCandidates M).card)
      (h_strict : U_bad < L_cand)
  | primeMidpointDiagonal (hPrime : Nat.Prime M)

theorem residualMidpoint_six_le {M : ℕ} (hM : ResidualMidpoint M) :
    6 ≤ M ∧ M ≠ 5 := by
  obtain ⟨h4, hnpM, hnp2M3⟩ := hM
  have h6 : 6 ≤ M := by
    by_contra hlt; interval_cases M
    · exact hnp2M3 (by norm_num)
    · exact hnpM (by norm_num)
  exact ⟨h6, by linarith⟩

theorem antiShield_forces_empty_guarded_upper_shield_primes
    {M q_E : ℕ} (hAnti : AntiShieldCountercase M)
    (hqE : BilateralShieldCoalescence.IsFirstNonDivisorPrime M q_E) :
    ∀ g : ℕ, BilateralShieldCoalescence.InGuardedUpperShieldZone M q_E g → ¬ Nat.Prime g := by
  intro g hg_zone hg_pr
  obtain ⟨hp_lo, hsum⟩ := BilateralShieldCoalescence.guarded_upper_shield_prime_yields_goldbach_pair hqE hg_zone hg_pr
  obtain ⟨hmax_lt, hg_hi⟩ := hg_zone
  have hM6 := (residualMidpoint_six_le hAnti.1).1
  have hMg : M < g := (show M ≤ Topologies.Domains.NaturalNumbers.natMax M (2 * M - q_E ^ 2) by
    rw [GPFownershipRules.natMax_eq_max]; exact le_max_left _ _).trans_lt hmax_lt
  have hg_2M3 : g + 3 ≤ 2 * M := by linarith [Nat.sub_add_cancel (show 3 ≤ 2 * M by linarith)]
  have hsub_g2M : (2 * M - g) + g = 2 * M := Nat.sub_add_cancel (by linarith)
  have h2Mp : 2 * M - (2 * M - g) = g := Nat.sub_sub_self (by linarith)
  exact hAnti.2 (2 * M - g) hp_lo (by linarith) (by linarith) (by rw [h2Mp]; exact hg_pr)

private theorem bigOmega_pos_of_two_le {n : ℕ} (hn2 : 2 ≤ n) : 1 ≤ bigOmega n := by
  obtain ⟨g, hg⟩ := GPFownershipRules.primeSupport_nonempty_of_two_le hn2
  obtain ⟨hg_pr, hg_dvd⟩ := (GPFownershipRules.mem_primeSupportFinset_iff (by linarith)).mp hg
  obtain ⟨_, hnot⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (by linarith) hg_pr.two_le
  have hv1 : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n g := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hg_dvd
  rw [GPFownershipRules.bigOmega_eq_sum]
  exact hv1.trans (Finset.single_le_sum (f := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n)
    (fun _ _ => Nat.zero_le _) hg)

private theorem bigOmega_mul_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  induction a using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_lt_of_le ha with rfl | hm2
    · have h0 : bigOmega 1 = 0 := by
        rw [GPFownershipRules.bigOmega_eq_sum]
        have hemp : ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset 1 = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
            ((GPFownershipRules.mem_primeSupportFinset_iff le_rfl).mp hp).1.not_dvd_one
              ((GPFownershipRules.mem_primeSupportFinset_iff le_rfl).mp hp).2
        rw [hemp, Finset.sum_empty]
      rw [one_mul, h0, zero_add]
    · set p := m.minFac
      have hp_pr : Nat.Prime p := Nat.minFac_prime (by linarith)
      set k := m / p
      have hmul : p * k = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have hk1 : 1 ≤ k := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; linarith
      have hk_lt : k < m := by nlinarith [hp_pr.two_le]
      calc bigOmega (m * b) = bigOmega (p * (k * b)) := by rw [← mul_assoc, hmul]
        _ = bigOmega (k * b) + 1 := GPFownershipRules.bigOmega_mul_prime_gpf hp_pr (Nat.mul_pos hk1 hb)
        _ = (bigOmega k + bigOmega b) + 1 := by rw [ih k hk_lt hk1]
        _ = (bigOmega k + 1) + bigOmega b := by ring
        _ = bigOmega m + bigOmega b := by rw [← GPFownershipRules.bigOmega_mul_prime_gpf hp_pr hk1, hmul]

private theorem card_filter_add_card_filter_not (s : Finset ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; by_cases hx : p x <;> simp [hx]

private theorem properStrike_iff_not_prime {u M : ℕ} (hu3 : 3 ≤ u) (hu_hi : u ≤ 2 * M) :
    (∃ q ∈ Finset.Icc 2 (2 * M), v58PrimeProperStrike u q) ↔ ¬ Nat.Prime u := by
  constructor
  · rintro ⟨q, _, hq_pr, hmod0, hlt⟩ hpr_u
    exact (ne_of_lt hlt) ((Nat.prime_dvd_prime_iff_eq hq_pr hpr_u).mp (Nat.dvd_of_mod_eq_zero hmod0))
  · intro hnp
    obtain ⟨hq_pr, hq_cof, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor (n := u) ⟨by linarith, hnp⟩
    have hqq : u.minFac * u.minFac ≤ u :=
      (Nat.mul_le_mul_left u.minFac hq_cof).trans (LPFownershipRules.lpfOf_mul_lpfCofactor u).le
    have hlt_u : u.minFac < u := by nlinarith [hq_pr.two_le]
    exact ⟨u.minFac, Finset.mem_Icc.mpr ⟨hq_pr.two_le, hlt_u.le.trans hu_hi⟩,
      hq_pr, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd u), hlt_u⟩

theorem v58_perfectAntiShield_v59_redundancy_and_parabola_omega_laws
    {M r : ℕ} (hM : 3 ≤ M) (Keys : Finset (Bool × ℕ))
    (h_cov : ∀ x ∈ v56BlockedOffsets M, v58CanonicalOwnerKey M x ∈ Keys) :
    let Φ_M := LPFownershipRules.midpointOddRadiusFinset M
    v58ProperBlockedOffsets M = v56BlockedOffsets M ∧
    v58RawCoveredRays M = v58ProperBlockedOffsets M ∧
    Φ_M.card = (M - 1) / 2 ∧
    (v56GoldbachWitnesses M).card + (v56BlockedOffsets M).card = Φ_M.card ∧
    (v58PerfectAntiShield M ↔ v56AllBlocked M) ∧
    (v58PerfectAntiShield M → ¬ Nat.Prime M) ∧
    (r ∈ Φ_M →
      (r ∈ v56GoldbachWitnesses M ↔
        Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (M ^ 2 - r ^ 2) = 2)) ∧
    (v58PerfectAntiShield M ↔
      ∀ x ∈ Φ_M, 3 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (M ^ 2 - x ^ 2)) ∧
    (Keys : Set (Bool × ℕ)).PairwiseDisjoint (v58OwnerFiber M) ∧
    (v56BlockedOffsets M).card = (∑ k ∈ Keys, (v58OwnerFiber M k).card) ∧
    (v58RawAntiShieldIncidences M).card = (v56BlockedOffsets M).card + v59RedundancyExcess M ∧
    (v58RawAntiShieldIncidences M).card + (v56GoldbachWitnesses M).card =
      Φ_M.card + v59RedundancyExcess M := by
  dsimp only
  set Φ_M := LPFownershipRules.midpointOddRadiusFinset M
  have hprop_eq : v58ProperBlockedOffsets M = v56BlockedOffsets M := by
    ext x; simp only [v58ProperBlockedOffsets, v56BlockedOffsets, Finset.mem_filter]
    refine and_congr_right fun hx => ?_
    have hb := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hx
    rw [← properStrike_iff_not_prime (M := M) hb.2.2.1 (by linarith [hb.2.2.2.2.1]),
        ← properStrike_iff_not_prime (M := M) hb.2.2.2.1 hb.2.2.2.2.1]
    unfold v58RayProperStrike
    exact ⟨fun ⟨q, hq, h⟩ => h.elim (fun hl => Or.inl ⟨q, hq, hl⟩) (fun hr' => Or.inr ⟨q, hq, hr'⟩),
           fun h => h.elim (fun ⟨q, hq, hl⟩ => ⟨q, hq, Or.inl hl⟩) (fun ⟨q, hq, hr'⟩ => ⟨q, hq, Or.inr hr'⟩)⟩
  have hcov_eq : v58RawCoveredRays M = v58ProperBlockedOffsets M := by
    ext x; simp only [v58RawCoveredRays, v58RawAntiShieldIncidences, v58ProperBlockedOffsets,
      Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨a, q, ⟨⟨ha, hq⟩, hs⟩, heq⟩ => heq ▸ ⟨ha, q, hq, hs⟩,
           fun ⟨hx, q, hq, hs⟩ => ⟨x, q, ⟨⟨hx, hq⟩, hs⟩, rfl⟩⟩
  have hphi_card : Φ_M.card = (M - 1) / 2 := LPFownershipRules.midpointOddRadiusFinset_card hM
  have hblk_neg : v56BlockedOffsets M = Φ_M.filter (fun x => ¬ (Nat.Prime (M - x) ∧ Nat.Prime (M + x))) := by
    ext x; simp only [v56BlockedOffsets, Finset.mem_filter]; exact and_congr_right fun _ => not_and_or.symm
  have hcard_part : (v56GoldbachWitnesses M).card + (v56BlockedOffsets M).card = Φ_M.card := by
    rw [hblk_neg]; exact card_filter_add_card_filter_not _ _
  have hperf_iff : v58PerfectAntiShield M ↔ v56AllBlocked M := by
    unfold v58PerfectAntiShield v56AllBlocked
    rw [hcov_eq, hprop_eq]
    constructor
    · intro hall; rw [hall] at hcard_part
      exact Finset.card_eq_zero.mp (by linarith)
    · intro hemp; rw [hemp, Finset.card_empty, zero_add] at hcard_part
      exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_part.ge
  have hnot_prM : v58PerfectAntiShield M → ¬ Nat.Prime M := fun hperf hpM => by
    have hM_odd : M % 2 = 1 := hpM.eq_two_or_odd.resolve_left (by linarith)
    have hsub_M2 : (M - 2) + 2 = M := Nat.sub_add_cancel (by linarith)
    have h0_phi : 0 ∈ Φ_M := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by linarith), by simpa using hM_odd⟩
    have h0_win : 0 ∈ v56GoldbachWitnesses M := Finset.mem_filter.mpr ⟨h0_phi, by simpa using hpM, by simpa using hpM⟩
    rw [hperf_iff.mp hperf] at h0_win; exact Finset.notMem_empty 0 h0_win
  have hparabola : ∀ x ∈ Φ_M,
      (x ∈ v56GoldbachWitnesses M ↔ bigOmega (M ^ 2 - x ^ 2) = 2) ∧
      (x ∉ v56GoldbachWitnesses M ↔ 3 ≤ bigOmega (M ^ 2 - x ^ 2)) := fun x hx => by
    have hb := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hx
    have hsq_eq : M ^ 2 - x ^ 2 = (M - x) * (M + x) :=
      Nat.sub_eq_of_eq_add (by nlinarith [hb.2.2.2.2.2.1])
    have hom_sum : bigOmega (M ^ 2 - x ^ 2) = bigOmega (M - x) + bigOmega (M + x) := by
      rw [hsq_eq]; exact bigOmega_mul_add (by linarith [hb.2.2.1]) (by linarith [hb.2.2.2.1])
    have hlo_pos : 1 ≤ bigOmega (M - x) := bigOmega_pos_of_two_le (by linarith [hb.2.2.1])
    have hhi_pos : 1 ≤ bigOmega (M + x) := bigOmega_pos_of_two_le (by linarith [hb.2.2.2.1])
    have h1_iff : ∀ u : ℕ, 2 ≤ u → (bigOmega u = 1 ↔ Nat.Prime u) := fun u hu2 =>
      ⟨GPFownershipRules.bigOmega_eq_one_imp_prime hu2, GPFownershipRules.bigOmega_prime_eq_one⟩
    have hwin_iff : x ∈ v56GoldbachWitnesses M ↔ bigOmega (M - x) = 1 ∧ bigOmega (M + x) = 1 := by
      rw [v56GoldbachWitnesses, Finset.mem_filter, and_iff_right hx,
        h1_iff (M - x) (by linarith [hb.2.2.1]), h1_iff (M + x) (by linarith [hb.2.2.2.1])]
    have heq2_iff : bigOmega (M ^ 2 - x ^ 2) = 2 ↔ bigOmega (M - x) = 1 ∧ bigOmega (M + x) = 1 := by
      rw [hom_sum]; exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => by linarith⟩
    refine ⟨hwin_iff.trans heq2_iff.symm, ?_⟩
    rw [hwin_iff, ← heq2_iff]
    exact ⟨fun hne2 => by
      have hge2 : 2 ≤ bigOmega (M ^ 2 - x ^ 2) := by linarith
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hge2 (Ne.symm hne2)), fun h3 h2 => by linarith⟩
  have hperf_om3 : v58PerfectAntiShield M ↔ ∀ x ∈ Φ_M, 3 ≤ bigOmega (M ^ 2 - x ^ 2) := by
    rw [hperf_iff]; unfold v56AllBlocked
    rw [Finset.eq_empty_iff_forall_notMem]
    exact ⟨fun hall x hx => (hparabola x hx).2.mp (hall x),
           fun hall x hx_win => ((hparabola x (Finset.mem_filter.mp hx_win).1).2.mpr (hall x (Finset.mem_filter.mp hx_win).1)) hx_win⟩
  have hdisj_own : (Keys : Set (Bool × ℕ)).PairwiseDisjoint (v58OwnerFiber M) :=
    fun k1 _ k2 _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hsum_own : (v56BlockedOffsets M).card = ∑ k ∈ Keys, (v58OwnerFiber M k).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx => Finset.mem_coe.mpr (h_cov x hx)
  have hinc_card : (v58RawAntiShieldIncidences M).card = (v56BlockedOffsets M).card + v59RedundancyExcess M := by
    set B_M := v58ProperBlockedOffsets M
    have hmap_in : ∀ rq ∈ v58RawAntiShieldIncidences M, rq.1 ∈ B_M := fun rq hrq => by
      obtain ⟨hrq_prod, hs⟩ := Finset.mem_filter.mp hrq
      obtain ⟨hr_phi, hq_icc⟩ := Finset.mem_product.mp hrq_prod
      simp only [B_M, v58ProperBlockedOffsets, Finset.mem_filter]
      exact ⟨hr_phi, rq.2, hq_icc, hs⟩
    rw [Finset.card_eq_sum_card_fiberwise fun rq hrq => Finset.mem_coe.mpr (hmap_in rq hrq)]
    have hfib_card : ∀ x ∈ B_M,
        ((v58RawAntiShieldIncidences M).filter (fun rq => rq.1 = x)).card =
          1 + ((v59IncidenceFiber M x).card - 1) := fun x hx => by
      have hx' := hx
      simp only [B_M, v58ProperBlockedOffsets, Finset.mem_filter] at hx'
      obtain ⟨hx_phi, q_w, hqw_in, hqw_s⟩ := hx'
      have hbij : (v58RawAntiShieldIncidences M).filter (fun rq => rq.1 = x) =
          (v59IncidenceFiber M x).image (fun q => (x, q)) := by
        ext ⟨x', q⟩
        rw [Finset.mem_filter, v58RawAntiShieldIncidences, Finset.mem_filter, Finset.mem_product,
          Finset.mem_image]
        dsimp only
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨⟨_, hq_in⟩, hs⟩, rfl⟩
          exact ⟨q, Finset.mem_filter.mpr ⟨hq_in, hs⟩, rfl⟩
        · rintro ⟨q', hq_fib, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
          obtain ⟨hq_in, hs⟩ := Finset.mem_filter.mp hq_fib
          exact ⟨⟨⟨hx_phi, hq_in⟩, hs⟩, rfl⟩
      have hpos_f : 1 ≤ (v59IncidenceFiber M x).card :=
        Finset.card_pos.mpr ⟨q_w, Finset.mem_filter.mpr ⟨hqw_in, hqw_s⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      linarith [Nat.sub_add_cancel hpos_f]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← hprop_eq]
    rfl
  exact ⟨hprop_eq, hcov_eq, hphi_card, hcard_part, hperf_iff, hnot_prM,
    fun hr => (hparabola r hr).1, hperf_om3, hdisj_own, hsum_own, hinc_card, by linarith⟩

theorem september_HDC_v68_compensated_and_bilateral_overlap_laws
    {α : Type*} [DecidableEq α] (P L_tail : Finset α) (Q T : Finset ℕ)
    (rawHit properHit : ℕ → α → Prop)
    (A_z B_L B_U : Finset ℕ)
    {G tailLoss S shUnion B J X S_min B_max J_min U_L U_U I_min : ℕ}
    (h_imp : ∀ q ∈ Q, ∀ x ∈ P, properHit q x → rawHit q x)
    (hL_sub : L_tail ⊆ antiShieldProperSurvC P Q properHit)
    (hL_cov : L_tail ⊆ T.biUnion (fun p =>
      (antiShieldRawSafeH P Q rawHit ∪ antiShieldRescueD P Q rawHit properHit).filter (rawHit p)))
    (h_src : G + tailLoss = S) (h_un : shUnion = tailLoss + J) (h_bud : B = shUnion + X)
    (hB_L : B_L ⊆ A_z) (hB_U : B_U ⊆ A_z) :
    let H := antiShieldRawSafeH P Q rawHit
    let C := antiShieldProperSurvC P Q properHit
    let D := antiShieldRescueD P Q rawHit properHit
    let B₁ := ∑ p ∈ T, ((H ∪ D).filter (rawHit p)).card
    let F_ov := A_z \ (B_L ∪ B_U)
    Disjoint H D ∧ H ⊆ C ∧ C ⊆ H ∪ D ∧ L_tail.card ≤ B₁ ∧
    (B₁ < H.card → (C \ L_tail).Nonempty) ∧
    G + B = S + J + X ∧
    (S_min ≤ S → B ≤ B_max → J_min ≤ J + X → B_max < S_min + J_min → 0 < G) ∧
    F_ov.card + B_L.card + B_U.card = A_z.card + (B_L ∩ B_U).card ∧
    (B_L.card ≤ U_L → B_U.card ≤ U_U → I_min ≤ (B_L ∩ B_U).card →
      U_L + U_U < A_z.card + I_min → F_ov.Nonempty) := by
  dsimp only
  set H := antiShieldRawSafeH P Q rawHit
  set C := antiShieldProperSurvC P Q properHit
  set D := antiShieldRescueD P Q rawHit properHit
  set B₁ := ∑ p ∈ T, ((H ∪ D).filter (rawHit p)).card
  set F_ov := A_z \ (B_L ∪ B_U)
  have hdisj : Disjoint H D := Finset.disjoint_left.mpr fun x hxH hxD => by
    obtain ⟨_, hno⟩ := Finset.mem_filter.mp hxH
    obtain ⟨q, hqQ, hxf⟩ := Finset.mem_biUnion.mp hxD
    exact hno q hqQ (Finset.mem_filter.mp hxf).2.1
  have hHC : H ⊆ C := fun x hxH => by
    obtain ⟨hxP, hno⟩ := Finset.mem_filter.mp hxH
    exact Finset.mem_filter.mpr ⟨hxP, fun q hqQ hpr => hno q hqQ (h_imp q hqQ x hxP hpr)⟩
  have hCHD : C ⊆ H ∪ D := fun x hxC => by
    obtain ⟨hxP, hno_pr⟩ := Finset.mem_filter.mp hxC
    by_cases hall : ∀ q ∈ Q, ¬ rawHit q x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxP, hall⟩)
    · push Not at hall
      obtain ⟨q, hqQ, hraw⟩ := hall
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q, hqQ, Finset.mem_filter.mpr ⟨hxP, hraw, hno_pr q hqQ⟩⟩)
  have hL_le : L_tail.card ≤ B₁ := (Finset.card_le_card hL_cov).trans Finset.card_biUnion_le
  have hne_C : B₁ < H.card → (C \ L_tail).Nonempty := fun hlt => by
    have hHC_card : H.card ≤ C.card := Finset.card_le_card hHC
    have hsdiff := Finset.card_sdiff_add_card_eq_card hL_sub
    exact Finset.card_pos.mp (by linarith)
  have hov_eq : F_ov.card + B_L.card + B_U.card = A_z.card + (B_L ∩ B_U).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hB_L hB_U)
    have h2 := Finset.card_union_add_card_inter B_L B_U
    linarith
  exact ⟨hdisj, hHC, hCHD, hL_le, hne_C, by linarith,
    fun _ _ _ _ => by linarith, hov_eq, fun _ _ _ _ => Finset.card_pos.mp (by linarith)⟩

theorem master_antiShield_refutation_guarantees_goldbach
    {M : ℕ} (hM : 3 ≤ M) (h_cert : AntiShieldRefutationCertificate M) :
    ¬ v58PerfectAntiShield M ∧ (v56GoldbachWitnesses M).Nonempty := by
  have hv58 := v58_perfectAntiShield_v59_redundancy_and_parabola_omega_laws (r := 0) hM
    ((v56BlockedOffsets M).image (v58CanonicalOwnerKey M))
    (fun x hx => Finset.mem_image_of_mem _ hx)
  have hcard_part := hv58.2.2.2.1
  have hperf_iff := hv58.2.2.2.2.1
  have hfrom_ne : (v56GoldbachWitnesses M).Nonempty → ¬ v58PerfectAntiShield M ∧ (v56GoldbachWitnesses M).Nonempty :=
    fun hne => ⟨fun hp => (Finset.nonempty_iff_ne_empty.mp hne) (hperf_iff.mp hp), hne⟩
  have hfrom_not : ¬ v58PerfectAntiShield M → ¬ v58PerfectAntiShield M ∧ (v56GoldbachWitnesses M).Nonempty :=
    fun hnp => ⟨hnp, Finset.nonempty_iff_ne_empty.mpr fun hemp => hnp (hperf_iff.mpr hemp)⟩
  cases h_cert with
  | directPhysicalCoverage U_M h_le h_lt =>
    exact hfrom_ne (Finset.card_pos.mp (by linarith))
  | firstMomentHDC Q T L_tail rawHit properHit h_imp hC_gold hL_sub hL_cov h_b1_lt =>
    have hlaw := september_HDC_v68_compensated_and_bilateral_overlap_laws
      (LPFownershipRules.midpointOddRadiusFinset M) L_tail Q T rawHit properHit ∅ ∅ ∅
      (G := 0) (tailLoss := 0) (S := 0) (shUnion := 0) (B := 0) (J := 0) (X := 0)
      (S_min := 0) (B_max := 0) (J_min := 0) (U_L := 0) (U_U := 0) (I_min := 0)
      h_imp hL_sub hL_cov rfl rfl rfl (Finset.empty_subset _) (Finset.empty_subset _)
    exact hfrom_ne ((hlaw.2.2.2.2.1 h_b1_lt).mono hC_gold)
  | bilateralOverlap A_z B_L B_U U_L U_U I_min hA_sub hL_sub hU_sub h_cov hUL hUU hI h_strict =>
    have hlaw := september_HDC_v68_compensated_and_bilateral_overlap_laws
      (∅ : Finset ℕ) ∅ ∅ ∅ (fun _ _ => False) (fun _ _ => False) A_z B_L B_U
      (G := 0) (tailLoss := 0) (S := 0) (shUnion := 0) (B := 0) (J := 0) (X := 0)
      (S_min := 0) (B_max := 0) (J_min := 0) (U_L := U_L) (U_U := U_U) (I_min := I_min)
      (by simp) (Finset.empty_subset _) (by simp) rfl rfl rfl hL_sub hU_sub
    obtain ⟨r_w, hr_fov⟩ := hlaw.2.2.2.2.2.2.2.2 hUL hUU hI h_strict
    obtain ⟨hr_Az, hr_not_un⟩ := Finset.mem_sdiff.mp hr_fov
    have hr_phi : r_w ∈ LPFownershipRules.midpointOddRadiusFinset M := hA_sub hr_Az
    have hr_not_blk : r_w ∉ v56BlockedOffsets M :=
      fun hblk => hr_not_un (h_cov (Finset.mem_inter.mpr ⟨hr_Az, hblk⟩))
    have hpr_both : Nat.Prime (M - r_w) ∧ Nat.Prime (M + r_w) := by
      by_contra hnb
      exact hr_not_blk (Finset.mem_filter.mpr ⟨hr_phi, not_and_or.mp hnb⟩)
    exact hfrom_ne ⟨r_w, Finset.mem_filter.mpr ⟨hr_phi, hpr_both⟩⟩
  | tailOwnerSlotCapacity RayOffsets PhaseSlots TailCap h_ray_tail h_ray_phase h_strict =>
    apply hfrom_not; intro hperf
    have h1 := h_ray_tail hperf; have h2 := h_ray_phase hperf
    rw [Topologies.Domains.NaturalNumbers.natMin_eq_min] at h_strict
    exact (not_le_of_gt h_strict) (le_min h1 h2)
  | upperPrimeSourceBudget U_bad L_cand h_bad h_cand h_strict =>
    set r0 := if M % 2 = 1 then 0 else 1
    have hr0_le : r0 ≤ M := by dsimp only [r0]; split_ifs <;> linarith
    have hr0_odd : (M - r0) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
      · have hne1 : ¬ M % 2 = 1 := by linarith
        dsimp only [r0]; rw [ite_eq_right hne1]
        have hdm := congrArg (· % 2) (Nat.sub_add_cancel (show 1 ≤ M by linarith))
        rw [Nat.add_mod, hm0] at hdm
        rcases Nat.mod_two_eq_zero_or_one (M - 1) with h0 | h1; (rw [h0] at hdm; norm_num at hdm); exact h1
      · dsimp only [r0]; rw [ite_eq_left hm1, Nat.sub_zero]; exact hm1
    have hcov_up := (BilateralShieldCoalescence.quotientOne_twelve_rules_and_active_alphabet_coverage
      (M := M) (ℓ₁ := M + 1) (ℓ₂ := M + 1) (r := r0) (d := 1) (q := 2) (a := 1)
      ⟨by linarith, le_rfl, by linarith⟩ hr0_le hr0_odd le_rfl le_rfl).2.2.2.2.2.2
    obtain ⟨g, hg_win⟩ := Finset.card_pos.mp (show 0 < (BilateralShieldCoalescence.upperPrimeGoldbachWinners M).card by linarith)
    obtain ⟨hg_cand, hp_lo⟩ := Finset.mem_filter.mp hg_win
    obtain ⟨hg_icc, hp_hi⟩ := Finset.mem_filter.mp hg_cand
    obtain ⟨hg_lo, hg_hi⟩ := Finset.mem_Icc.mp hg_icc
    have hg_2M3 : g + 3 ≤ 2 * M := by linarith [Nat.sub_add_cancel (show 3 ≤ 2 * M by linarith)]
    set R := g - M
    have hR_sum : R + M = g := Nat.sub_add_cancel (by linarith)
    have hMR : M - R = 2 * M - g := Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel (show g ≤ 2 * M by linarith)])
    have hMR_odd : (M - R) % 2 = 1 := by
      rw [hMR]; exact (hp_lo.eq_two_or_odd.resolve_left (by linarith [Nat.sub_add_cancel (show g ≤ 2 * M by linarith)]))
    have hsub_M2 : (M - 2) + 2 = M := Nat.sub_add_cancel (by linarith)
    have hR_phi : R ∈ LPFownershipRules.midpointOddRadiusFinset M := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by linarith), hMR_odd⟩
    exact hfrom_ne ⟨R, Finset.mem_filter.mpr ⟨hR_phi, hMR ▸ hp_lo, by rw [add_comm, hR_sum]; exact hp_hi⟩⟩
  | primeMidpointDiagonal hPrime =>
    exact hfrom_not fun hp => hv58.2.2.2.2.2.1 hp hPrime

end

end ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover
