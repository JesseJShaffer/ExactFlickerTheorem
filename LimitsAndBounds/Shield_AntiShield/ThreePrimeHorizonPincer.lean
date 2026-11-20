module

public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence
public import LimitsAndBounds.PrimeProgressionPnPlusOneRules

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)

/-- Ordered triad `(q_0, q_1, q_2)` of the first three odd primes not dividing `M`. -/
structure FirstThreeNonDivisorPrimes (M : ℕ) where
  q0 : ℕ
  q1 : ℕ
  q2 : ℕ
  h_primes : Nat.Prime q0 ∧ Nat.Prime q1 ∧ Nat.Prime q2
  h_order : 3 ≤ q0 ∧ q0 < q1 ∧ q1 < q2
  h_ndvd : ¬ (q0 ∣ M) ∧ ¬ (q1 ∣ M) ∧ ¬ (q2 ∣ M)
  h_complete : ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q2 → ℓ = q0 ∨ ℓ = q1 ∨ ℓ ∣ M

/-- **Exact Three-Prime Horizon `H_3(M) = natMin (natMin (q_1 ^ 2) (q_0 * q_2)) (q_0 ^ 3)` & Catalog Onsets `(s_1, s_2, s_3)` (`BC25` Routes 1–3, 6):** -/
def threePrimeHorizonH3 {M : ℕ} (T : FirstThreeNonDivisorPrimes M) : ℕ :=
  natMin (natMin (T.q1 * T.q1) (T.q0 * T.q2)) (T.q0 * T.q0 * T.q0)

def catalogOnsetS1 {M : ℕ} (T : FirstThreeNonDivisorPrimes M) : ℕ := T.q0 * T.q0 - M
def catalogOnsetS2 {M : ℕ} (T : FirstThreeNonDivisorPrimes M) : ℕ := T.q0 * T.q1 - M
def catalogOnsetS3 {M : ℕ} (T : FirstThreeNonDivisorPrimes M) : ℕ := threePrimeHorizonH3 T - M

/-- **Master 10-Route Shield Certificate Portfolio (`BC25` `MasterTenRouteClassIndex` / `Step67`):** -/
inductive TenRouteShieldCertificate (M : ℕ) : Prop where
  | route1_window1InitialScreened (T : FirstThreeNonDivisorPrimes M) (r : ℕ)
      (hr_mem : r ∈ LPFownershipRules.midpointOddRadiusFinset M)
      (hr_pos : 1 ≤ r) (hr_cop : Nat.Coprime M r) (hp_low : Nat.Prime (M - r))
      (h_lt_s1 : M + r < T.q0 * T.q0)
  | route2_window2InterchannelScreened (T : FirstThreeNonDivisorPrimes M) (r : ℕ)
      (hr_mem : r ∈ LPFownershipRules.midpointOddRadiusFinset M)
      (hr_pos : 1 ≤ r) (hr_cop : Nat.Coprime M r) (hp_low : Nat.Prime (M - r))
      (h_gt_s1 : T.q0 * T.q0 < M + r) (h_lt_s2 : M + r < T.q0 * T.q1)
      (h_lt_H3 : M + r < threePrimeHorizonH3 T)
  | route3_window3SecondGapScreened (T : FirstThreeNonDivisorPrimes M) (r : ℕ)
      (hr_mem : r ∈ LPFownershipRules.midpointOddRadiusFinset M)
      (hr_pos : 1 ≤ r) (hr_cop : Nat.Coprime M r) (hp_low : Nat.Prime (M - r))
      (h_gt_s2 : T.q0 * T.q1 < M + r) (h_lt_s3 : M + r < threePrimeHorizonH3 T)
  | route4_obstructionFreePrefix (r_E g : ℕ)
      (h_fmp : BilateralShieldCoalescence.IsFirstMissingPrime (2 * M) r_E)
      (hg_mem : g ∈ BilateralShieldCoalescence.shieldProtectedTail M r_E)
  | route5_positiveStridePrefix (StrideCeiling : ℕ) (PrefixUpperPrimes Obstructed : Finset ℕ)
      (h_sub : PrefixUpperPrimes ⊆ BilateralShieldCoalescence.upperPrimeCandidates M)
      (h_cov : (PrefixUpperPrimes.filter (fun g => ¬ Nat.Prime (2 * M - g))) ⊆ Obstructed)
      (h_ceil : Obstructed.card ≤ StrideCeiling)
      (h_surplus : StrideCeiling + 1 ≤ PrefixUpperPrimes.card)
  | route6_physicalCoalescence (T : FirstThreeNonDivisorPrimes M) (K_scr : Finset ℕ)
      (h_sub : K_scr ⊆ LPFownershipRules.midpointOddRadiusFinset M)
      (h_valid : ∀ r ∈ K_scr, 1 ≤ r ∧ Nat.Coprime M r ∧ Nat.Prime (M - r) ∧ M + r < threePrimeHorizonH3 T)
      (h_card3 : 3 ≤ K_scr.card)
  | route7_strictCountBounds (U_block L_cand : ℕ)
      (h_block : ((BilateralShieldCoalescence.activeObstructionAlphabet M).biUnion
        (BilateralShieldCoalescence.clippedBadUpperClass M)).card ≤ U_block)
      (h_cand : L_cand ≤ (BilateralShieldCoalescence.upperPrimeCandidates M).card)
      (h_strict : U_block < L_cand)
  | route8_rawCatalogCardLtScreened (K_scr H_cat : Finset ℕ)
      (h_sub : K_scr ⊆ LPFownershipRules.midpointOddRadiusFinset M)
      (h_low : ∀ r ∈ K_scr, Nat.Prime (M - r))
      (h_cov : (K_scr.filter (fun r => ¬ Nat.Prime (M + r))) ⊆ H_cat)
      (h_route8 : H_cat.card + 1 ≤ K_scr.card)
  | route9_disjointCatalogExcessCredit (K_scr K_comp H_rad : Finset ℕ)
      (h_sub : K_scr ⊆ LPFownershipRules.midpointOddRadiusFinset M)
      (h_low : ∀ r ∈ K_scr, Nat.Prime (M - r))
      (h_comp : K_scr.filter (fun r => ¬ Nat.Prime (M + r)) ⊆ K_comp)
      (h_rad : K_comp ⊆ H_rad)
      (h_route9 : H_rad.card + 1 ≤ K_scr.card + (H_rad \ K_comp).card)
  | route10_primeCofactorWindowEnvelope (K_scr K_comp H_rad : Finset ℕ) (EnvSum Credit : ℕ)
      (h_sub : K_scr ⊆ LPFownershipRules.midpointOddRadiusFinset M)
      (h_low : ∀ r ∈ K_scr, Nat.Prime (M - r))
      (h_comp : K_scr.filter (fun r => ¬ Nat.Prime (M + r)) ⊆ K_comp)
      (h_rad : K_comp ⊆ H_rad)
      (h_env : H_rad.card ≤ EnvSum)
      (h_cred : Credit ≤ (H_rad \ K_comp).card)
      (h_route10 : EnvSum + 1 ≤ K_scr.card + Credit)
  | route0_primeMidpointDiagonal (hPrime : Nat.Prime M)

private theorem two_mul_sq (c : ℕ) : (2 * c) * (2 * c) = 4 * (c * c) := by ring

theorem threePrimeHorizon_at_most_two_composite_exceptions
    {M r : ℕ} (T : FirstThreeNonDivisorPrimes M)
    (hr_pos : 1 ≤ r) (h_odd : (M + r) % 2 = 1) (hr_cop : Nat.Coprime M r)
    (h_lt_H3 : M + r < threePrimeHorizonH3 T)
    (h_comp : ¬ Nat.Prime (M + r)) :
    (T.q1 < 2 * T.q0 → 5 ≤ T.q0 → threePrimeHorizonH3 T = natMin (T.q1 * T.q1) (T.q0 * T.q2)) ∧
    (M + r = T.q0 * T.q0 ∨ M + r = T.q0 * T.q1) := by
  have hdrop_cb : T.q1 < 2 * T.q0 → 5 ≤ T.q0 →
      threePrimeHorizonH3 T = natMin (T.q1 * T.q1) (T.q0 * T.q2) := fun h2q h5 => by
    unfold threePrimeHorizonH3
    rw [Topologies.Domains.NaturalNumbers.natMin_eq_min]
    apply min_eq_left
    refine (Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans ?_
    calc T.q1 * T.q1 ≤ (2 * T.q0) * (2 * T.q0) := Nat.mul_le_mul h2q.le h2q.le
      _ = 4 * (T.q0 * T.q0) := two_mul_sq T.q0
      _ ≤ T.q0 * (T.q0 * T.q0) := Nat.mul_le_mul_right _ ((by norm_num : 4 ≤ 5).trans h5)
      _ = T.q0 * T.q0 * T.q0 := (mul_assoc _ _ _).symm
  refine ⟨hdrop_cb, ?_⟩
  have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero fun h0 => T.h_ndvd.1 ⟨0, h0.trans (mul_zero T.q0).symm⟩
  set u := M + r
  have hu3 : 3 ≤ u := by
    have hu2 : 2 ≤ u := by dsimp only [u]; linarith
    rcases eq_or_lt_of_le hu2 with heq2 | hgt2
    · rw [← heq2] at h_odd; norm_num at h_odd
    · exact Nat.succ_le_of_lt hgt2
  have hH3_q1 : threePrimeHorizonH3 T ≤ T.q1 * T.q1 :=
    (Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans
      (Topologies.Domains.NaturalNumbers.natMin_le_left _ _)
  have hH3_q0q2 : threePrimeHorizonH3 T ≤ T.q0 * T.q2 :=
    (Topologies.Domains.NaturalNumbers.natMin_le_left _ _).trans
      (Topologies.Domains.NaturalNumbers.natMin_le_right _ _)
  have hH3_cb : threePrimeHorizonH3 T ≤ T.q0 * T.q0 * T.q0 :=
    Topologies.Domains.NaturalNumbers.natMin_le_right _ _
  have hndvd_M_of_dvd_u : ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ u → 3 ≤ ℓ ∧ ¬ (ℓ ∣ M) := fun ℓ hℓ hd_u => by
    have hℓ_ne2 : ℓ ≠ 2 := fun h2 => by have := Nat.mod_eq_zero_of_dvd (h2 ▸ hd_u); linarith
    refine ⟨Nat.succ_le_of_lt (lt_of_le_of_ne hℓ.two_le hℓ_ne2.symm), fun hdM => ?_⟩
    have hdr : ℓ ∣ r := (show u - M = r by dsimp only [u]; exact Nat.add_sub_cancel_left M r) ▸
      Nat.dvd_sub hd_u hdM
    exact hℓ.not_dvd_one (hr_cop.gcd_eq_one ▸ Nat.dvd_gcd hdM hdr)
  obtain ⟨hp_pr, hp_cof, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor (n := u) ⟨by linarith, h_comp⟩
  set p := LPFownershipRules.lpfOf u
  set k := LPFownershipRules.lpfCofactor u
  have hmul : p * k = u := LPFownershipRules.lpfOf_mul_lpfCofactor u
  have hpp_u : p * p ≤ u := (Nat.mul_le_mul_left p hp_cof).trans hmul.le
  have hp_lt_q1 : p < T.q1 := by
    by_contra hge
    have hsq_ge : T.q1 * T.q1 ≤ p * p := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
    exact (not_lt_of_ge (hsq_ge.trans hpp_u)) (h_lt_H3.trans_le hH3_q1)
  obtain ⟨hp3, hp_ndM⟩ := hndvd_M_of_dvd_u p hp_pr (Nat.minFac_dvd u)
  have hp_eq_q0 : p = T.q0 := by
    rcases T.h_complete p hp_pr hp3 (hp_lt_q1.trans T.h_order.2.2) with h0 | h1 | hdM
    · exact h0
    · exact False.elim ((ne_of_lt hp_lt_q1) h1)
    · exact False.elim (hp_ndM hdM)
  have hk3 : 3 ≤ k := T.h_order.1.trans (hp_eq_q0 ▸ hp_cof)
  have hk_pr : Nat.Prime k := by
    by_contra hnp_k
    obtain ⟨_, hkm_cof, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor (n := k) ⟨by linarith, hnp_k⟩
    have hkm_ge_p : p ≤ k.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by linarith : k ≠ 1)).two_le
      (by rw [← hmul]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd k) p)
    have hkk : p * p ≤ k := (Nat.mul_le_mul hkm_ge_p (hkm_ge_p.trans hkm_cof)).trans
      (LPFownershipRules.lpfOf_mul_lpfCofactor k).le
    have hppp : T.q0 * T.q0 * T.q0 ≤ u := by
      calc T.q0 * T.q0 * T.q0 = p * (p * p) := by rw [hp_eq_q0, mul_assoc]
        _ ≤ p * k := Nat.mul_le_mul_left p hkk
        _ = u := hmul
    exact (not_lt_of_ge hppp) (h_lt_H3.trans_le hH3_cb)
  obtain ⟨hk3', hk_ndM⟩ := hndvd_M_of_dvd_u k hk_pr ⟨p, by rw [mul_comm, hmul]⟩
  have hk_lt_q2 : k < T.q2 := by
    have hlt_mul : T.q0 * k < T.q0 * T.q2 := by
      have hmul_q0 : T.q0 * k = u := by rw [← hp_eq_q0]; exact hmul
      rw [hmul_q0]; exact h_lt_H3.trans_le hH3_q0q2
    exact lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _)
  rcases T.h_complete k hk_pr hk3' hk_lt_q2 with hk0 | hk1 | hdM
  · exact Or.inl (by rw [← hmul, hp_eq_q0, hk0])
  · exact Or.inr (by rw [← hmul, hp_eq_q0, hk1])
  · exact False.elim (hk_ndM hdM)

private theorem card_filter_add_card_filter_not (s : Finset ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; by_cases hx : p x <;> simp [hx]

/-- **Condition F Positive Prefix Surplus & Condition J ESR6 Signed Midpoint-Transport Shield (`Step67` Rules S7, S10):** -/
theorem positive_prefix_surplus_and_esr6_transport_shield
    {M StrideCeiling W_curr W_next Loss Gain Entrants LossCeiling GainFloor EntrantFloor : ℕ}
    (PrefixUpperPrimes Obstructed : Finset ℕ) :
    (PrefixUpperPrimes ⊆ BilateralShieldCoalescence.upperPrimeCandidates M →
      (PrefixUpperPrimes.filter (fun g => ¬ Nat.Prime (2 * M - g))) ⊆ Obstructed →
      Obstructed.card ≤ StrideCeiling →
      StrideCeiling + 1 ≤ PrefixUpperPrimes.card →
      ∃ g ∈ PrefixUpperPrimes, Nat.Prime g ∧ Nat.Prime (2 * M - g)) ∧
    (W_next + Loss = W_curr + Gain + Entrants →
      Loss ≤ LossCeiling → GainFloor ≤ Gain → EntrantFloor ≤ Entrants →
      LossCeiling < W_curr + GainFloor + EntrantFloor →
      (W_curr + GainFloor + EntrantFloor) - LossCeiling ≤ W_next ∧ 0 < W_next) := by
  constructor
  · intro h_sub h_cov h_ceil h_surp
    set W_good := PrefixUpperPrimes.filter (fun g => Nat.Prime (2 * M - g))
    set W_bad := PrefixUpperPrimes.filter (fun g => ¬ Nat.Prime (2 * M - g))
    have hpart : W_good.card + W_bad.card = PrefixUpperPrimes.card :=
      card_filter_add_card_filter_not _ _
    have hbad_le : W_bad.card ≤ StrideCeiling := (Finset.card_le_card h_cov).trans h_ceil
    obtain ⟨g, hg_good⟩ := Finset.card_pos.mp (show 0 < W_good.card by linarith)
    obtain ⟨hg_in, hp_lo⟩ := Finset.mem_filter.mp hg_good
    exact ⟨g, hg_in, (Finset.mem_filter.mp (h_sub hg_in)).2, hp_lo⟩
  · intro h_bal hL hG hE h_lt
    have hpos : 0 < W_next := by linarith
    refine ⟨?_, hpos⟩
    have := Nat.sub_add_cancel h_lt.le; linarith

private theorem goldbach_radius_of_upper_winner {M g : ℕ}
    (hg_cand : g ∈ BilateralShieldCoalescence.upperPrimeCandidates M)
    (hp_lo : Nat.Prime (2 * M - g)) :
    ∃ R ∈ LPFownershipRules.midpointOddRadiusFinset M,
      Nat.Prime (M - R) ∧ Nat.Prime (M + R) := by
  obtain ⟨hg_icc, hp_hi⟩ := Finset.mem_filter.mp hg_cand
  obtain ⟨hg_lo, hg_hi⟩ := Finset.mem_Icc.mp hg_icc
  have h3_2M : 3 ≤ 2 * M := by
    by_contra h; rw [Nat.sub_eq_zero_of_le (by linarith)] at hg_hi; linarith [hp_hi.two_le]
  have hg_2M3 : g + 3 ≤ 2 * M := by linarith [Nat.sub_add_cancel h3_2M]
  have hsub_g2M : (2 * M - g) + g = 2 * M := Nat.sub_add_cancel (by linarith)
  have hM2 : 2 ≤ M := by linarith
  have hsub_M2 : (M - 2) + 2 = M := Nat.sub_add_cancel hM2
  set R := g - M
  have hR_sum : R + M = g := Nat.sub_add_cancel (by linarith)
  have hMR : M - R = 2 * M - g := Nat.sub_eq_of_eq_add (by linarith)
  have hMR_odd : (M - R) % 2 = 1 := by
    rw [hMR]; exact hp_lo.eq_two_or_odd.resolve_left (by linarith)
  refine ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), hMR_odd⟩,
    hMR ▸ hp_lo, by rw [add_comm, hR_sum]; exact hp_hi⟩

/-- **Master 10-Route Shield Portfolio Theorem (`BC25` `master_ten_route_class_eliminates_midpoint` / `Step67`):** -/
theorem master_ten_route_shield_guarantees_goldbach
    {M : ℕ} (hM : 3 ≤ M) (h_cert : TenRouteShieldCertificate M) :
    ∃ R ∈ LPFownershipRules.midpointOddRadiusFinset M,
      Nat.Prime (M - R) ∧ Nat.Prime (M + R) := by
  have hroute8_helper : ∀ (K_scr H_cat : Finset ℕ),
      K_scr ⊆ LPFownershipRules.midpointOddRadiusFinset M →
      (∀ r ∈ K_scr, Nat.Prime (M - r)) →
      (K_scr.filter (fun r => ¬ Nat.Prime (M + r))) ⊆ H_cat →
      H_cat.card + 1 ≤ K_scr.card →
      ∃ R ∈ LPFownershipRules.midpointOddRadiusFinset M, Nat.Prime (M - R) ∧ Nat.Prime (M + R) := by
    intro K_scr H_cat h_sub h_low h_cov h_r8
    set K_good := K_scr.filter (fun r => Nat.Prime (M + r))
    set K_bad := K_scr.filter (fun r => ¬ Nat.Prime (M + r))
    have hpart : K_good.card + K_bad.card = K_scr.card := card_filter_add_card_filter_not _ _
    have hbad_le : K_bad.card ≤ H_cat.card := Finset.card_le_card h_cov
    obtain ⟨R, hR_good⟩ := Finset.card_pos.mp (show 0 < K_good.card by linarith)
    obtain ⟨hR_in, hp_hi⟩ := Finset.mem_filter.mp hR_good
    exact ⟨R, h_sub hR_in, h_low R hR_in, hp_hi⟩
  cases h_cert with
  | route1_window1InitialScreened T r hr_mem hr_pos hr_cop hp_low h_lt_s1 =>
    have hb := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hr_mem
    have hq0_le_H3 : T.q0 * T.q0 ≤ threePrimeHorizonH3 T := by
      unfold threePrimeHorizonH3
      rw [Topologies.Domains.NaturalNumbers.natMin_eq_min, Topologies.Domains.NaturalNumbers.natMin_eq_min]
      refine le_min (le_min (Nat.mul_le_mul T.h_order.2.1.le T.h_order.2.1.le)
        (Nat.mul_le_mul_left T.q0 (T.h_order.2.1.trans T.h_order.2.2).le)) ?_
      calc T.q0 * T.q0 = 1 * (T.q0 * T.q0) := (one_mul _).symm
        _ ≤ T.q0 * (T.q0 * T.q0) := Nat.mul_le_mul_right _ ((by norm_num : 1 ≤ 3).trans T.h_order.1)
        _ = T.q0 * T.q0 * T.q0 := (mul_assoc _ _ _).symm
    refine ⟨r, hr_mem, hp_low, ?_⟩
    by_contra hnp
    rcases (threePrimeHorizon_at_most_two_composite_exceptions T hr_pos hb.2.2.2.2.2.2.2.2 hr_cop
      (h_lt_s1.trans_le hq0_le_H3) hnp).2 with h1 | h2
    · exact (ne_of_lt h_lt_s1) h1
    · have hlt_sq : T.q0 * T.q0 < T.q0 * T.q1 :=
        Nat.mul_lt_mul_of_pos_left T.h_order.2.1 ((by norm_num : 0 < 3).trans_le T.h_order.1)
      exact (ne_of_lt (h_lt_s1.trans hlt_sq)) h2
  | route2_window2InterchannelScreened T r hr_mem hr_pos hr_cop hp_low h_gt_s1 h_lt_s2 h_lt_H3 =>
    have hb := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hr_mem
    refine ⟨r, hr_mem, hp_low, ?_⟩
    by_contra hnp
    rcases (threePrimeHorizon_at_most_two_composite_exceptions T hr_pos hb.2.2.2.2.2.2.2.2 hr_cop h_lt_H3 hnp).2 with h1 | h2
    · exact (ne_of_gt h_gt_s1) h1
    · exact (ne_of_lt h_lt_s2) h2
  | route3_window3SecondGapScreened T r hr_mem hr_pos hr_cop hp_low h_gt_s2 h_lt_s3 =>
    have hb := LPFownershipRules.mem_midpointOddRadiusFinset_bounds hr_mem
    refine ⟨r, hr_mem, hp_low, ?_⟩
    by_contra hnp
    rcases (threePrimeHorizon_at_most_two_composite_exceptions T hr_pos hb.2.2.2.2.2.2.2.2 hr_cop h_lt_s3 hnp).2 with h1 | h2
    · have hlt_sq : T.q0 * T.q0 < T.q0 * T.q1 :=
        Nat.mul_lt_mul_of_pos_left T.h_order.2.1 ((by norm_num : 0 < 3).trans_le T.h_order.1)
      exact (ne_of_gt (hlt_sq.trans h_gt_s2)) h1
    · exact (ne_of_gt h_gt_s2) h2
  | route4_obstructionFreePrefix r_E g h_fmp hg_mem =>
    have hp_lo := ((BilateralShieldCoalescence.protective_and_complete_shield_laws
      (E := 2 * M) (g := g) (q := 2) (r_E := r_E) (R := 1) (B := 0) (by linarith) le_rfl).2.2.2.1 h_fmp).1 g hg_mem |>.1
    exact goldbach_radius_of_upper_winner (Finset.mem_filter.mp hg_mem).1 hp_lo
  | route5_positiveStridePrefix StrideCeiling PrefixUpperPrimes Obstructed h_sub h_cov h_ceil h_surplus =>
    obtain ⟨g, hg_in, _, hp_lo⟩ := (positive_prefix_surplus_and_esr6_transport_shield
      (W_curr := 0) (W_next := 0) (Loss := 0) (Gain := 0) (Entrants := 0)
      (LossCeiling := 0) (GainFloor := 0) (EntrantFloor := 0)
      PrefixUpperPrimes Obstructed).1 h_sub h_cov h_ceil h_surplus
    exact goldbach_radius_of_upper_winner (h_sub hg_in) hp_lo
  | route6_physicalCoalescence T K_scr h_sub h_valid h_card3 =>
    set K_bad := K_scr.filter (fun r => ¬ Nat.Prime (M + r))
    have himg_sub : K_bad.image (fun r => M + r) ⊆ {T.q0 * T.q0, T.q0 * T.q1} := fun u hu => by
      obtain ⟨r, hr_bad, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hr_in, hnp⟩ := Finset.mem_filter.mp hr_bad
      have hb := LPFownershipRules.mem_midpointOddRadiusFinset_bounds (h_sub hr_in)
      obtain ⟨hr1, hr_cop, _, hr_H3⟩ := h_valid r hr_in
      rcases (threePrimeHorizon_at_most_two_composite_exceptions T hr1 hb.2.2.2.2.2.2.2.2 hr_cop hr_H3 hnp).2 with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl h1)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h2))
    have hbad_le2 : K_bad.card ≤ 2 := by
      calc K_bad.card = (K_bad.image (fun r => M + r)).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)).symm
        _ ≤ ({T.q0 * T.q0, T.q0 * T.q1} : Finset ℕ).card := Finset.card_le_card himg_sub
        _ ≤ 2 := Finset.card_insert_le _ _
    set K_good := K_scr.filter (fun r => Nat.Prime (M + r))
    have hpart : K_good.card + K_bad.card = K_scr.card := card_filter_add_card_filter_not _ _
    obtain ⟨R, hR_good⟩ := Finset.card_pos.mp (show 0 < K_good.card by linarith)
    obtain ⟨hR_in, hp_hi⟩ := Finset.mem_filter.mp hR_good
    exact ⟨R, h_sub hR_in, (h_valid R hR_in).2.2.1, hp_hi⟩
  | route7_strictCountBounds U_block L_cand h_block h_cand h_strict =>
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
    exact goldbach_radius_of_upper_winner (Finset.mem_filter.mp hg_win).1 (Finset.mem_filter.mp hg_win).2
  | route8_rawCatalogCardLtScreened K_scr H_cat h_sub h_low h_cov h_route8 =>
    exact hroute8_helper K_scr H_cat h_sub h_low h_cov h_route8
  | route9_disjointCatalogExcessCredit K_scr K_comp H_rad h_sub h_low h_comp h_rad h_route9 =>
    have hsdiff := Finset.card_sdiff_add_card_eq_card h_rad
    exact hroute8_helper K_scr K_comp h_sub h_low h_comp (by linarith)
  | route10_primeCofactorWindowEnvelope K_scr K_comp H_rad EnvSum Credit h_sub h_low h_comp h_rad h_env h_cred h_route10 =>
    have hsdiff := Finset.card_sdiff_add_card_eq_card h_rad
    exact hroute8_helper K_scr K_comp h_sub h_low h_comp (by linarith)
  | route0_primeMidpointDiagonal hPrime =>
    have hM_odd : M % 2 = 1 := hPrime.eq_two_or_odd.resolve_left (by linarith)
    have hsub_M2 : (M - 2) + 2 = M := Nat.sub_add_cancel (by linarith)
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), by simpa using hM_odd⟩,
      by simpa using hPrime, by simpa using hPrime⟩

theorem catalogOnset_order_and_horizon_eq {M : ℕ} (T : FirstThreeNonDivisorPrimes M) :
    catalogOnsetS1 T ≤ catalogOnsetS2 T ∧
    (T.q1 ≤ T.q0 * T.q0 → catalogOnsetS2 T ≤ catalogOnsetS3 T) ∧
    (M ≤ T.q0 * T.q0 → M + catalogOnsetS1 T = T.q0 * T.q0) ∧
    (M ≤ T.q0 * T.q1 → M + catalogOnsetS2 T = T.q0 * T.q1) ∧
    (M ≤ threePrimeHorizonH3 T → M + catalogOnsetS3 T = threePrimeHorizonH3 T) := by
  unfold catalogOnsetS1 catalogOnsetS2 catalogOnsetS3
  refine ⟨Nat.sub_le_sub_right (Nat.mul_le_mul_left T.q0 T.h_order.2.1.le) M,
    fun hq1_le => ?_, Nat.add_sub_of_le, Nat.add_sub_of_le, Nat.add_sub_of_le⟩
  apply Nat.sub_le_sub_right _ M
  unfold threePrimeHorizonH3
  rw [Topologies.Domains.NaturalNumbers.natMin_eq_min, Topologies.Domains.NaturalNumbers.natMin_eq_min]
  refine le_min (le_min (Nat.mul_le_mul_right T.q1 T.h_order.2.1.le)
    (Nat.mul_le_mul_left T.q0 T.h_order.2.2.le)) ?_
  calc T.q0 * T.q1 ≤ T.q0 * (T.q0 * T.q0) := Nat.mul_le_mul_left T.q0 hq1_le
    _ = T.q0 * T.q0 * T.q0 := (mul_assoc _ _ _).symm

end

end ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer
