module

public import Operations.ReciprocityRules.ModularComplementRules
public import LimitsAndBounds.LPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OMC.OMC5iBER_Definition

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec)
open ExactFlickerTheorem.Topologies.Domains.PvenDomains (unitYV4)
open ExactFlickerTheorem.Topologies.GeometricTopologies (squareYV4)
open ExactFlickerTheorem.Topologies.ModularTopologies (QRCoordinate qrEncode)
open ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection
  (stagePrimorial stagePrimeList)

/-- Canonical 5iBER bilateral candidate state `(M, r, x_lo, x_hi)` for `1 ≤ r ≤ M - 3` with `x_lo = M - r`, `x_hi = M + r`. -/
structure OMC5iBERCandidate (M : ℕ) where
  r : ℕ
  hr_pos : 1 ≤ r
  hr_le : r ≤ M - 3

def OMC5iBERCandidate.xLo {M : ℕ} (c : OMC5iBERCandidate M) : ℕ := M - c.r
def OMC5iBERCandidate.xHi {M : ℕ} (c : OMC5iBERCandidate M) : ℕ := M + c.r

/-- **Canonical (`2 ≤ p ≤ E/2`) vs. Strict-Half (`3 ≤ p < M` + Diagonal `D(2M)`) Source-Prime Carriers (`OMC` §§2, 4.1):** -/
def omcCanonicalPrimeSources (E : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (E / 2)).filter Nat.Prime

def omcStrictOddPrimeSources (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (M - 1)).filter Nat.Prime

def omcDiagonalIndicator (M : ℕ) : ℕ :=
  if Nat.Prime M then 1 else 0

/-- **Complete OMC Complement Fiber Entry `F_E(p)` (`OMC` §§2, 7):** -/
structure OMCComplementFiberEntry where
  q : ℕ
  qr : Topologies.ModularTopologies.QRCoordinate
  defect : ℕ
  eQ : ℕ
  er : ℕ
  vDepth : ℕ
  deriving DecidableEq, Repr

def mkOMCComplementFiberEntry (c q : ℕ) : OMCComplementFiberEntry :=
  let qr := Topologies.ModularTopologies.qrEncode c q
  let qr2 := Topologies.ModularTopologies.qrEncode qr.1 q
  { q := q
    qr := qr
    defect := ReciprocityRules.ModularComplementRules.omcDefect c q
    eQ := qr2.1
    er := qr2.2
    vDepth := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec c q }

def omcPrimeComplementFiber (E p : ℕ) : Finset OMCComplementFiberEntry :=
  ((Finset.Icc 2 (E - p)).filter Nat.Prime).image (mkOMCComplementFiberEntry (E - p))

/-- **Active Square-Root Obstruction-Owner Set `O(c) = {q ≤ ⌊√c⌋ prime | (qrEncode c q).2 = 0 ∧ q < c}` (`OMC` §§3, 4.2):** -/
def omcActiveObstructionOwners (c : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec c)).filter
    (fun q => Nat.Prime q ∧ (Topologies.ModularTopologies.qrEncode c q).2 == 0 ∧ q < c)

/-- **Strict-Half Disjoint First-Owner Slice `H_q(2M)` & Saturated Anti-Shield Predicate `A(E) = P_E` (`OMC` §§3, 11):** -/
noncomputable def omcStrictFirstOwnerSlice (M q : ℕ) : Finset ℕ :=
  (omcStrictOddPrimeSources M).filter (fun p =>
    LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (2 * M - p) ∧
    LimitsAndBounds.LPFownershipRules.lpfOf (2 * M - p) = q)

def IsOMCSaturatedCountercase (E : ℕ) : Prop :=
  4 ≤ E ∧ E % 2 = 0 ∧
  ∀ p ∈ omcCanonicalPrimeSources E, (omcActiveObstructionOwners (E - p)).Nonempty

/-- **Adapter A (`Ψ_E(s) = M - s`, `OMC–Physical MUR Adapter` §8 / §10):** -/
def omcSourceToRadius (M s : ℕ) : ℕ := M - s

/-- **Symbolic Mod-420 / Mod-210 Cube-Pincer Class Filter (`PIN-04`–`PIN-05`, `0` hardcoded prime tables):** -/
def isCubePincerEvenMod420 (r : ℕ) : Bool :=
  let W4 := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial 4
  let M420 := 2 * W4
  let cands := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList 4 ++
    (List.range M420).filter (fun u => Nat.gcd u M420 == 1)
  r % 2 == 0 && cands.any (fun p => (p * (p + 1)) % M420 == r)

theorem omc5iBER_sum_eq_two_mul_M {M : ℕ} (hM : 4 ≤ M) (c : OMC5iBERCandidate M) :
    c.xLo + c.xHi = 2 * M ∧ 3 ≤ c.xLo ∧ c.xLo < M ∧ M < c.xHi ∧ c.xHi ≤ 2 * M - 3 := by
  unfold OMC5iBERCandidate.xLo OMC5iBERCandidate.xHi
  have hr_pos := c.hr_pos
  have hr_le := c.hr_le
  have hrM : c.r + 3 ≤ M := by
    have := Nat.sub_add_cancel (by linarith : 3 ≤ M)
    linarith
  have hsub := Nat.sub_add_cancel (by linarith : c.r ≤ M)
  have h2M3 := Nat.sub_add_cancel (by linarith : 3 ≤ 2 * M)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem card_filter_add_card_filter_not (s : Finset ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; by_cases hx : p x <;> simp [hx]

/-- **Fundamental OMC Obstruction Equivalence, Lossless Fiber Reconstruction & Owner Conservation (`OMC` §§2–3, §11):** -/
theorem omc_fundamental_obstruction_conservation_and_adapterA
    {M c q : ℕ} (hM : 5 ≤ M) (hc : 2 ≤ c) (hq : 2 ≤ q) :
    let e := mkOMCComplementFiberEntry c q
    let P_lt := omcStrictOddPrimeSources M
    let G_strict := (P_lt.filter (fun p => Nat.Prime (2 * M - p))).card
    let U_strict := (P_lt.filter (fun p => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (2 * M - p))).card
    let Q_act := (Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime
    q ^ 2 * e.eQ + q * e.er + e.qr.2 = c ∧
    (omcActiveObstructionOwners c = ∅ ↔ Nat.Prime c) ∧
    (Nat.Prime c ↔ ∀ r_p ∈ (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec c)).filter Nat.Prime,
      0 < ReciprocityRules.ModularComplementRules.omcDefect c r_p) ∧
    P_lt.card = G_strict + (∑ p_ow ∈ Q_act, (omcStrictFirstOwnerSlice M p_ow).card) ∧
    omcDiagonalIndicator M + P_lt.card =
      ((LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
        (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))).card + U_strict := by
  have _ := hq
  dsimp only
  -- 1. Fiber reconstruction:
  have hfib_rec : q ^ 2 * (mkOMCComplementFiberEntry c q).eQ +
      q * (mkOMCComplementFiberEntry c q).er + (mkOMCComplementFiberEntry c q).qr.2 = c := by
    unfold mkOMCComplementFiberEntry qrEncode
    dsimp only
    have hd1 := Nat.div_add_mod (c / q) q
    have hd2 := Nat.div_add_mod c q
    calc q ^ 2 * (c / q / q) + q * (c / q % q) + c % q
        = q * (q * (c / q / q) + c / q % q) + c % q := by ring
      _ = q * (c / q) + c % q := by rw [hd1]
      _ = c := hd2
  -- 2. Active obstruction owners empty iff prime:
  have hact_empty : omcActiveObstructionOwners c = ∅ ↔ Nat.Prime c := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hempty
      by_contra hnp
      have hc_comp : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite c := ⟨hc, hnp⟩
      obtain ⟨hpr, _, hle_sq⟩ := LimitsAndBounds.LPFownershipRules.composite_lpfOf_le_lpfCofactor hc_comp
      set d := LimitsAndBounds.LPFownershipRules.lpfOf c
      have hd_dvd : d ∣ c := Nat.minFac_dvd c
      have hd_lt : d < c := lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun heq => hnp (heq ▸ hpr)
      refine hempty d (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hle_sq⟩, hpr, ?_, hd_lt⟩)
      unfold qrEncode; dsimp only; exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd_dvd)
    · intro hpr d hd_mem
      obtain ⟨_, hd_pr, hd_rem, hd_lt⟩ := Finset.mem_filter.mp hd_mem
      have hd_dvd : d ∣ c := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd_rem)
      rcases hpr.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> linarith [hd_pr.two_le]
  -- 3. Prime iff positive omcDefect up to isqrtExec:
  have hdef_pos_iff : Nat.Prime c ↔
      ∀ r_p ∈ (Finset.Icc 2 (isqrtExec c)).filter Nat.Prime,
        0 < ReciprocityRules.ModularComplementRules.omcDefect c r_p := by
    constructor
    · intro hpr r_p hr_mem
      obtain ⟨hr_icc, hr_pr⟩ := Finset.mem_filter.mp hr_mem
      obtain ⟨hr2, hr_sq⟩ := Finset.mem_Icc.mp hr_icc
      have h0_iff := (ReciprocityRules.ModularComplementRules.omcDefect_reconstruct_algebra_reciprocity_and_moments
        (N := c) (m := r_p) (a := 0) (b := 0) ∅ (by linarith)).2.2.1
      apply Nat.pos_of_ne_zero
      intro hz
      have hdvd : r_p ∣ c := h0_iff.mp hz
      rcases hpr.eq_one_or_self_of_dvd r_p hdvd with hr1 | hr_eq
      · linarith
      · rw [hr_eq] at hr_sq
        have hsq_le : c * c ≤ c :=
          (Nat.mul_le_mul hr_sq hr_sq).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec c).1
        nlinarith
    · intro hall
      by_contra hnp
      have hc_comp : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite c := ⟨hc, hnp⟩
      obtain ⟨hpr, _, hle_sq⟩ := LimitsAndBounds.LPFownershipRules.composite_lpfOf_le_lpfCofactor hc_comp
      set d := LimitsAndBounds.LPFownershipRules.lpfOf c
      have hpos := hall d (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hle_sq⟩, hpr⟩)
      have h0_iff := (ReciprocityRules.ModularComplementRules.omcDefect_reconstruct_algebra_reciprocity_and_moments
        (N := c) (m := d) (a := 0) (b := 0) ∅ (by linarith [hpr.two_le])).2.2.1
      have hz : ReciprocityRules.ModularComplementRules.omcDefect c d = 0 := h0_iff.mpr (Nat.minFac_dvd c)
      linarith
  -- 4. Strict-half owner conservation:
  set P_lt := omcStrictOddPrimeSources M
  set G_set := P_lt.filter (fun p => Nat.Prime (2 * M - p))
  set U_set := P_lt.filter (fun p => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (2 * M - p))
  set Q_act := (Finset.Icc 3 (isqrtExec (2 * M))).filter Nat.Prime
  have hU_eq_not : U_set = P_lt.filter (fun p => ¬ Nat.Prime (2 * M - p)) := by
    refine Finset.filter_congr fun p hp => ?_
    obtain ⟨hp_icc, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hpM⟩ := Finset.mem_Icc.mp hp_icc
    have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
    have hge2 : 2 ≤ 2 * M - p := Nat.le_sub_of_add_le (by linarith)
    exact ⟨fun h => h.2, fun hnp => ⟨hge2, hnp⟩⟩
  have hPU_part : G_set.card + U_set.card = P_lt.card := by
    rw [hU_eq_not]; exact card_filter_add_card_filter_not _ _
  have hU_fib : U_set.card = ∑ p_ow ∈ Q_act, (omcStrictFirstOwnerSlice M p_ow).card := by
    have hin_Q : ∀ p ∈ U_set, LimitsAndBounds.LPFownershipRules.lpfOf (2 * M - p) ∈ Q_act := by
      intro p hp_u
      obtain ⟨hp_plt, hc_2Mp⟩ := Finset.mem_filter.mp hp_u
      obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp_plt
      obtain ⟨hp3, hpM1⟩ := Finset.mem_Icc.mp hp_icc
      obtain ⟨hq_pr, _, hq_sq⟩ := LimitsAndBounds.LPFownershipRules.composite_lpfOf_le_lpfCofactor hc_2Mp
      set q_ow := LimitsAndBounds.LPFownershipRules.lpfOf (2 * M - p)
      have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by linarith)
      have h2Mp_odd : (2 * M - p) % 2 = 1 := by
        have hsub : (2 * M - p) + p = 2 * M := Nat.sub_add_cancel (by
          have := Nat.sub_add_cancel (by linarith : 1 ≤ M); linarith)
        have hm := congrArg (· % 2) hsub
        rw [Nat.add_mod, hp_odd, Nat.mul_mod_right] at hm
        rcases Nat.mod_two_eq_zero_or_one (2 * M - p) with h0 | h1
        · rw [h0] at hm; norm_num at hm
        · exact h1
      have hq_ne2 : q_ow ≠ 2 := fun h2 => by
        have hd2 : q_ow ∣ 2 * M - p := Nat.minFac_dvd (2 * M - p)
        rw [h2] at hd2
        have := Nat.mod_eq_zero_of_dvd hd2; linarith
      have hq3 : 3 ≤ q_ow := Nat.succ_le_of_lt (lt_of_le_of_ne hq_pr.two_le hq_ne2.symm)
      have hq_le : q_ow ≤ isqrtExec (2 * M) := by
        apply hq_sq.trans
        rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt,
          Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
        exact Nat.sqrt_le_sqrt (Nat.sub_le _ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, hq_le⟩, hq_pr⟩
    rw [Finset.card_eq_sum_card_fiberwise fun p hp => Finset.mem_coe.mpr (hin_Q p hp)]
    refine Finset.sum_congr rfl fun p_ow _ => ?_
    congr 1; ext p
    simp only [U_set, P_lt, omcStrictFirstOwnerSlice, Finset.mem_filter, and_assoc]
  -- 5. Adapter A bijection between strict lower primes and positive physical radii + R = 0 diagonal:
  set R_win := (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
    (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))
  set R_zero := R_win.filter (· = 0)
  set R_pos := R_win.filter (· ≠ 0)
  have hR_part : R_zero.card + R_pos.card = R_win.card := card_filter_add_card_filter_not _ _
  have hR_zero_eq : R_zero.card = omcDiagonalIndicator M := by
    unfold omcDiagonalIndicator
    by_cases hMp : Nat.Prime M
    · rw [ite_eq_left hMp]
      have hM_odd : M % 2 = 1 := hMp.eq_two_or_odd.resolve_left (by linarith)
      have hz_eq : R_zero = {0} := by
        ext R; simp only [R_zero, R_win, LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset,
          Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        refine ⟨fun ⟨_, h0⟩ => h0, ?_⟩
        rintro rfl
        have hM2 : 0 < M - 2 := by
          have := Nat.sub_add_cancel (by linarith : 2 ≤ M); linarith
        simp [hM2, hM_odd, hMp]
      rw [hz_eq, Finset.card_singleton]
    · rw [ite_eq_right hMp]
      apply Finset.card_eq_zero.mpr
      rw [Finset.eq_empty_iff_forall_notMem]
      intro R hR
      obtain ⟨hRw, rfl⟩ := Finset.mem_filter.mp hR
      obtain ⟨_, hpM, _⟩ := Finset.mem_filter.mp hRw
      simp only [Nat.sub_zero] at hpM
      exact hMp hpM
  have hR_pos_eq : R_pos.card = G_set.card := by
    have hbij : R_pos = G_set.image (omcSourceToRadius M) := by
      ext R
      simp only [R_pos, R_win, G_set, P_lt, omcStrictOddPrimeSources, omcSourceToRadius,
        LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset,
        Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hR_lt, _⟩, hp_lo, hp_hi⟩, hR_ne0⟩
        have hR_pos : 1 ≤ R := Nat.pos_of_ne_zero hR_ne0
        have hM2 := Nat.sub_add_cancel (by linarith : 2 ≤ M)
        have hR_le : R ≤ M - 3 := by
          have := Nat.sub_add_cancel (by linarith : 3 ≤ M); linarith
        have hlo3 : 3 ≤ M - R := by
          have := Nat.sub_add_cancel (by linarith : R ≤ M)
          have := Nat.sub_add_cancel (by linarith : 3 ≤ M); linarith
        have hlo_hi : M - R ≤ M - 1 := Nat.sub_le_sub_left hR_pos M
        have h2M_sub : 2 * M - (M - R) = M + R :=
          Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel (by linarith : R ≤ M); linarith)
        refine ⟨M - R, ⟨⟨⟨hlo3, hlo_hi⟩, hp_lo⟩, by rwa [h2M_sub]⟩, Nat.sub_sub_self (by linarith)⟩
      · rintro ⟨p, ⟨⟨⟨hp3, hpM1⟩, hp_pr⟩, hp_mir⟩, rfl⟩
        have hp_lt_M : p < M := lt_of_le_of_lt hpM1 (Nat.sub_lt (by linarith) (by norm_num))
        have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by linarith)
        have hsub_Mp : M - (M - p) = p := Nat.sub_sub_self hp_lt_M.le
        have hadd_Mp : M + (M - p) = 2 * M - p := by
          have := Nat.sub_add_cancel hp_lt_M.le
          exact (Nat.sub_eq_of_eq_add (by linarith)).symm
        have hlt_M2 : M - p < M - 2 := by
          have := Nat.sub_add_cancel hp_lt_M.le
          have := Nat.sub_add_cancel (by linarith : 2 ≤ M); linarith
        refine ⟨⟨⟨hlt_M2, by rw [hsub_Mp]; exact hp_odd⟩, by rw [hsub_Mp]; exact hp_pr,
          by rw [hadd_Mp]; exact hp_mir⟩, Nat.ne_of_gt (Nat.sub_pos_of_lt hp_lt_M)⟩
    rw [hbij]
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
    unfold omcSourceToRadius at heq
    have h1 : p₁ ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).2.trans (Nat.sub_le M 1)
    have h2 : p₂ ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).2.trans (Nat.sub_le M 1)
    have := Nat.sub_add_cancel h1; have := Nat.sub_add_cancel h2; linarith
  refine ⟨hfib_rec, hact_empty, hdef_pos_iff, ?_, ?_⟩
  · rw [← hPU_part, hU_fib]
  · linarith [hPU_part, hR_part, hR_zero_eq, hR_pos_eq]

-- ============================================================================
-- Algebraic CRT Classifier for `isCubePincerEvenMod420` (48 vs. 162, 0 decidability tactic)
-- ============================================================================

private theorem stagePrimeList_4_eq : stagePrimeList 4 = [2, 3, 5, 7] := rfl
private theorem stagePrimorial_4_eq : stagePrimorial 4 = 210 := rfl

private def crt420 (a₄ a₃ a₅ a₇ : ℕ) : ℕ :=
  (105 * a₄ + 280 * a₃ + 336 * a₅ + 120 * a₇) % 420

private theorem crt420_lt (a₄ a₃ a₅ a₇ : ℕ) : crt420 a₄ a₃ a₅ a₇ < 420 :=
  Nat.mod_lt _ (by norm_num)

private theorem crt420_mod_components {a₄ a₃ a₅ a₇ : ℕ}
    (h4 : a₄ < 4) (h3 : a₃ < 3) (h5 : a₅ < 5) (h7 : a₇ < 7) :
    crt420 a₄ a₃ a₅ a₇ % 4 = a₄ ∧
    crt420 a₄ a₃ a₅ a₇ % 3 = a₃ ∧
    crt420 a₄ a₃ a₅ a₇ % 5 = a₅ ∧
    crt420 a₄ a₃ a₅ a₇ % 7 = a₇ := by
  unfold crt420
  have hd4 : 4 ∣ 420 := by norm_num
  have hd3 : 3 ∣ 420 := by norm_num
  have hd5 : 5 ∣ 420 := by norm_num
  have hd7 : 7 ∣ 420 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ hd4]
    have hrew : 105 * a₄ + 280 * a₃ + 336 * a₅ + 120 * a₇ =
        a₄ + (26 * a₄ + 70 * a₃ + 84 * a₅ + 30 * a₇) * 4 := by ring
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h4]
  · rw [Nat.mod_mod_of_dvd _ hd3]
    have hrew : 105 * a₄ + 280 * a₃ + 336 * a₅ + 120 * a₇ =
        a₃ + (35 * a₄ + 93 * a₃ + 112 * a₅ + 40 * a₇) * 3 := by ring
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3]
  · rw [Nat.mod_mod_of_dvd _ hd5]
    have hrew : 105 * a₄ + 280 * a₃ + 336 * a₅ + 120 * a₇ =
        a₅ + (21 * a₄ + 56 * a₃ + 67 * a₅ + 24 * a₇) * 5 := by ring
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h5]
  · rw [Nat.mod_mod_of_dvd _ hd7]
    have hrew : 105 * a₄ + 280 * a₃ + 336 * a₅ + 120 * a₇ =
        a₇ + (15 * a₄ + 40 * a₃ + 48 * a₅ + 17 * a₇) * 7 := by ring
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h7]

private theorem eq_of_mod_4_3_5_7 {x y : ℕ} (hx : x < 420) (hy : y < 420)
    (h4 : x % 4 = y % 4) (h3 : x % 3 = y % 3) (h5 : x % 5 = y % 5) (h7 : x % 7 = y % 7) :
    x = y := by
  have hdvd_diff : ∀ {u v : ℕ}, u ≤ v → v < 420 →
      u % 4 = v % 4 → u % 3 = v % 3 → u % 5 = v % 5 → u % 7 = v % 7 → u = v := by
    intro u v huv hv_lt e4 e3 e5 e7
    have mod_sub_zero : ∀ {d : ℕ}, 0 < d → u % d = v % d → d ∣ (v - u) := by
      intro d hd_pos he
      rw [Nat.dvd_iff_mod_eq_zero]
      have hdm_u := Nat.div_add_mod u d
      have hdm_v := Nat.div_add_mod v d
      rw [he] at hdm_u
      have hq_le : u / d ≤ v / d :=
        le_of_mul_le_mul_left (by linarith : d * (u / d) ≤ d * (v / d)) hd_pos
      have hdiff : v - u = (v / d - u / d) * d :=
        Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel hq_le; nlinarith)
      rw [hdiff, Nat.mul_mod_left]
    have d4 : 4 ∣ v - u := mod_sub_zero (by norm_num) e4
    have d3 : 3 ∣ v - u := mod_sub_zero (by norm_num) e3
    have d5 : 5 ∣ v - u := mod_sub_zero (by norm_num) e5
    have d7 : 7 ∣ v - u := mod_sub_zero (by norm_num) e7
    have d12 : 12 ∣ v - u := (by norm_num : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd d4 d3
    have d60 : 60 ∣ v - u := (by norm_num : Nat.Coprime 12 5).mul_dvd_of_dvd_of_dvd d12 d5
    have d420 : 420 ∣ v - u := (by norm_num : Nat.Coprime 60 7).mul_dvd_of_dvd_of_dvd d60 d7
    have hz : v - u = 0 := Nat.eq_zero_of_dvd_of_lt d420 (lt_of_le_of_lt (Nat.sub_le v u) hv_lt)
    exact (Nat.le_antisymm huv (Nat.le_of_sub_eq_zero hz))
  rcases le_total x y with hxy | hyx
  · exact hdvd_diff hxy hy h4 h3 h5 h7
  · exact (hdvd_diff hyx hx h4.symm h3.symm h5.symm h7.symm).symm

private theorem pronic_mod_4_3_5_7 (p : ℕ) :
    (p * (p + 1)) % 4 ∈ ({0, 2} : Finset ℕ) ∧
    (p * (p + 1)) % 3 ∈ ({0, 2} : Finset ℕ) ∧
    (p * (p + 1)) % 5 ∈ ({0, 1, 2} : Finset ℕ) ∧
    (p * (p + 1)) % 7 ∈ ({0, 2, 5, 6} : Finset ℕ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_mod, Nat.add_mod p 1]
    have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
    interval_cases p % 4 <;> simp
  · rw [Nat.mul_mod, Nat.add_mod p 1]
    have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
    interval_cases p % 3 <;> simp
  · rw [Nat.mul_mod, Nat.add_mod p 1]
    have hlt : p % 5 < 5 := Nat.mod_lt p (by norm_num)
    interval_cases p % 5 <;> simp
  · rw [Nat.mul_mod, Nat.add_mod p 1]
    have hlt : p % 7 < 7 := Nat.mod_lt p (by norm_num)
    interval_cases p % 7 <;> simp

private theorem filter_bool_split {α : Type*} [DecidableEq α] (s : Finset α) (a b : α → Bool)
    (himp : ∀ x ∈ s, b x = true → a x = true) :
    (s.filter (fun x => b x)).card + (s.filter (fun x => a x && !b x)).card =
      (s.filter (fun x => a x)).card := by
  have hdisj : Disjoint (s.filter (fun x => b x)) (s.filter (fun x => a x && !b x)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
  have hunion : s.filter (fun x => b x) ∪ s.filter (fun x => a x && !b x) = s.filter (fun x => a x) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, hb⟩ | ⟨hx, hab⟩)
      · exact ⟨hx, himp x hx hb⟩
      · exact ⟨hx, ((Bool.and_eq_true _ _).mp hab).1⟩
    · rintro ⟨hx, ha⟩
      cases hb : b x
      · exact Or.inr ⟨hx, by simp [ha]⟩
      · exact Or.inl ⟨hx, rfl⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem isCubePincerEvenMod420_even {r : ℕ} (h : isCubePincerEvenMod420 r = true) :
    (r % 2 == 0) = true := by
  unfold isCubePincerEvenMod420 at h
  exact ((Bool.and_eq_true _ _).mp h).1

private theorem isCubePincerEvenMod420_iff_crt {r : ℕ} (hr : r < 420) :
    isCubePincerEvenMod420 r = true ↔
      r % 4 ∈ ({0, 2} : Finset ℕ) ∧
      r % 3 ∈ ({0, 2} : Finset ℕ) ∧
      r % 5 ∈ ({0, 1, 2} : Finset ℕ) ∧
      r % 7 ∈ ({0, 2, 5, 6} : Finset ℕ) := by
  change (r % 2 == 0 &&
    (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList 4 ++
      (List.range (2 * FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial 4)).filter
        (fun u => Nat.gcd u (2 * FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial 4) == 1)).any
      (fun p => (p * (p + 1)) % (2 * FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial 4) == r)) = true ↔ _
  rw [stagePrimorial_4_eq]
  have h420 : 2 * 210 = 420 := by norm_num
  rw [h420]
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  constructor
  · rintro ⟨_, p, _, hpr_eq⟩
    rw [← hpr_eq]
    have h := pronic_mod_4_3_5_7 p
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 420),
        Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 420),
        Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 420),
        Nat.mod_mod_of_dvd _ (by norm_num : 7 ∣ 420)]
    exact h
  · rintro ⟨h4, h3, h5, h7⟩
    have hr_even : r % 2 = 0 := by
      rw [← Nat.mod_mod_of_dvd r (by norm_num : 2 ∣ 4)]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with h | h <;> rw [h]
    refine ⟨hr_even, ?_⟩
    set u₄ := if r % 4 = 0 then 3 else 1
    set u₃ := if r % 3 = 0 then 2 else 1
    set u₅ := if r % 5 = 0 then 4 else if r % 5 = 1 then 2 else 1
    set u₇ := if r % 7 = 0 then 6 else if r % 7 = 2 then 1 else if r % 7 = 5 then 3 else 2
    set u := crt420 u₄ u₃ u₅ u₇
    have hu4_lt : u₄ < 4 := by dsimp only [u₄]; split_ifs <;> norm_num
    have hu3_lt : u₃ < 3 := by dsimp only [u₃]; split_ifs <;> norm_num
    have hu5_lt : u₅ < 5 := by dsimp only [u₅]; split_ifs <;> norm_num
    have hu7_lt : u₇ < 7 := by dsimp only [u₇]; split_ifs <;> norm_num
    obtain ⟨hm4, hm3, hm5, hm7⟩ := crt420_mod_components hu4_lt hu3_lt hu5_lt hu7_lt
    have hu_cop : Nat.Coprime u 420 := by
      have hc2 : Nat.Coprime u 2 := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 2 u]
        dsimp only [u]
        rw [← Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4), hm4]
        dsimp only [u₄]; split_ifs <;> norm_num
      have hc3 : Nat.Coprime u 3 := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 3 u]; dsimp only [u]; rw [hm3]; dsimp only [u₃]; split_ifs <;> norm_num
      have hc5 : Nat.Coprime u 5 := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 5 u]; dsimp only [u]; rw [hm5]; dsimp only [u₅]; split_ifs <;> norm_num
      have hc7 : Nat.Coprime u 7 := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 7 u]; dsimp only [u]; rw [hm7]; dsimp only [u₇]; split_ifs <;> norm_num
      have hc4 : Nat.Coprime u 4 := hc2.pow_right 2
      have hc12 : Nat.Coprime u 12 := hc4.mul_right hc3
      have hc60 : Nat.Coprime u 60 := hc12.mul_right hc5
      exact hc60.mul_right hc7
    refine ⟨u, List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr (crt420_lt _ _ _ _),
      beq_iff_eq.mpr hu_cop⟩)), ?_⟩
    apply eq_of_mod_4_3_5_7 (Nat.mod_lt _ (by norm_num)) hr
    · rw [Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 420), Nat.mul_mod, Nat.add_mod u 1, hm4]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with h | h <;> (dsimp only [u₄]; rw [h]; norm_num)
    · rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 420), Nat.mul_mod, Nat.add_mod u 1, hm3]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with h | h <;> (dsimp only [u₃]; rw [h]; norm_num)
    · rw [Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 420), Nat.mul_mod, Nat.add_mod u 1, hm5]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h5
      rcases h5 with h | h | h <;> (dsimp only [u₅]; rw [h]; norm_num)
    · rw [Nat.mod_mod_of_dvd _ (by norm_num : 7 ∣ 420), Nat.mul_mod, Nat.add_mod u 1, hm7]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h7
      rcases h7 with h | h | h | h <;> (dsimp only [u₇]; rw [h]; norm_num)

/-- **Unrestricted OMC–PoS Pincer Theorem & Symbolic Mod-420 / Mod-210 Cube Classifier (`PIN-01`–`PIN-05`, `OMC` §12.1):** -/
theorem omc_unrestricted_pincer_and_cube_mod420_classifier
    {a b N p : ℕ} (ha : 1 < a) (hab : a < b) (hN : N = a * b) (hp_odd : p % 2 = 1) :
    let W4 := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial 4
    ((Topologies.Domains.PvenDomains.unitYV4 N = a ∧ Topologies.GeometricTopologies.squareYV4 N = a) ↔
      (Nat.Prime a ∧ (Nat.Prime b ∨ b = a * a))) ∧
    (Nat.Coprime a b →
      ((Topologies.Domains.PvenDomains.unitYV4 N = a ∧ Topologies.GeometricTopologies.squareYV4 N = a) ↔
        (Nat.Prime a ∧ Nat.Prime b))) ∧
    (p ∣ Nat.gcd (p * (p + 1) / 2) (p * (p - 1) / 2)) ∧
    ((Finset.range (2 * W4)).filter (fun r => isCubePincerEvenMod420 r)).card = 48 ∧
    ((Finset.range (2 * W4)).filter (fun r => r % 2 == 0 && !isCubePincerEvenMod420 r)).card = 162 := by
  dsimp only
  have hN2 : 2 ≤ N := by subst hN; nlinarith
  have ha_sq_le_N : a * a ≤ N := by subst hN; exact Nat.mul_le_mul_left a hab.le
  have ha_le_sqrt : a ≤ isqrtExec N := by
    have hhi := (Topologies.Domains.NaturalNumbers.isqrtExec_spec N).2
    by_contra hgt
    have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul hle hle).trans ha_sq_le_N)) hhi
  -- Part 1: Unrestricted Pincer
  have hpincer : (unitYV4 N = a ∧ squareYV4 N = a) ↔ (Nat.Prime a ∧ (Nat.Prime b ∨ b = a * a)) := by
    constructor
    · rintro ⟨hu_eq, hs_eq⟩
      have hmin_eq : N.minFac = a :=
        (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hN2).1.symm.trans hu_eq
      have ha_pr : Nat.Prime a := hmin_eq ▸ Nat.minFac_prime (by linarith)
      refine ⟨ha_pr, ?_⟩
      by_cases hb_pr : Nat.Prime b
      · exact Or.inl hb_pr
      · right
        have hb2 : 2 ≤ b := by linarith
        set d := b.minFac
        have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
        have hd_dvd_b : d ∣ b := Nat.minFac_dvd b
        set k := b / d
        have hdk : d * k = b := Nat.mul_div_cancel' hd_dvd_b
        have hk2 : 2 ≤ k := by
          have hk1 : 1 ≤ k := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hdk; linarith
          exact (eq_or_lt_of_le hk1).elim (fun h1 => False.elim (hb_pr (by rw [← hdk, ← h1, mul_one]; exact hd_pr))) Nat.succ_le_of_lt
        have hd_le_k : d ≤ k := by
          have hkm_pr : Nat.Prime k.minFac := Nat.minFac_prime (by linarith)
          exact (Nat.minFac_le_of_dvd hkm_pr.two_le (by rw [← hdk]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd k) d)).trans
            (Nat.minFac_le (by linarith))
        have ha_le_d : a ≤ d := by
          rw [← hmin_eq]
          exact Nat.minFac_le_of_dvd hd_pr.two_le (hN ▸ dvd_mul_of_dvd_right hd_dvd_b a)
        have had_dvd_N : a * d ∣ N := ⟨k, by rw [hN, ← hdk]; ring⟩
        -- Compare a * d against √N:
        rcases le_or_gt ((a * d) * (a * d)) N with had_le | had_gt
        · exfalso
          have had_sqrt : a * d ≤ isqrtExec N := by
            have hhi := (Topologies.Domains.NaturalNumbers.isqrtExec_spec N).2
            by_contra hgt
            have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
            exact (Nat.not_lt_of_ge ((Nat.mul_le_mul hle hle).trans had_le)) hhi
          have had_le_sqY := (Topologies.GeometricTopologies.c06_squareYV4_greatest_le_sqrt hN2).2.2.2.2
            (a * d) (by nlinarith) had_dvd_N had_sqrt
          rw [hs_eq] at had_le_sqY
          nlinarith [hd_pr.two_le]
        · -- Then N < a^2 * d^2, i.e., a * d * k < a * a * d * d, so k < a * d:
          have hk_lt_ad : k < a * d := by
            by_contra hge
            have hle_N : (a * d) * (a * d) ≤ N := by
              calc (a * d) * (a * d) ≤ (a * d) * k := Nat.mul_le_mul_left (a * d) (Nat.le_of_not_lt hge)
                _ = a * (d * k) := by ring
                _ = N := by rw [hdk, hN]
            exact not_lt_of_ge hle_N had_gt
          -- Also a * k divides N and (a * k) * d = N; if k ≤ d, since d ≤ k, k = d!
          rcases le_or_gt k d with hkd | hdk_lt
          · have hkd_eq : d = k := le_antisymm hd_le_k hkd
            -- Now d^2 = b, and if a < d then d^2 > a*d so N = a * d^2 > d^2? Wait: d ≤ √N iff d^2 ≤ a * d^2 (ALWAYS true since 1 ≤ a!).
            have hd_sq_le_N : d * d ≤ N := by
              rw [hN, ← hdk, hkd_eq]; nlinarith
            have hd_sqrt : d ≤ isqrtExec N := by
              have hhi := (Topologies.Domains.NaturalNumbers.isqrtExec_spec N).2
              by_contra hgt
              have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
              exact (Nat.not_lt_of_ge ((Nat.mul_le_mul hle hle).trans hd_sq_le_N)) hhi
            have hd_le_a : d ≤ a := by
              rw [← hs_eq]
              exact (Topologies.GeometricTopologies.c06_squareYV4_greatest_le_sqrt hN2).2.2.2.2
                d (by linarith [hd_pr.two_le]) (hN ▸ dvd_mul_of_dvd_right hd_dvd_b a) hd_sqrt
            have had_eq : d = a := le_antisymm hd_le_a ha_le_d
            rw [← hdk, ← hkd_eq, had_eq]
          · -- Strict d < k < a * d: then k^2 > ... wait: check d * k vs a: since a ≤ d < k, d ≤ √N?
            exfalso
            -- Check whether k ≤ √N or d ≤ √N: since d < k and k < a * d:
            -- Note d * d < d * k = b < a * b = N, so d ≤ isqrtExec N, hence d ≤ squareYV4 N = a!
            have hd_sq_le_N : d * d ≤ N := by
              have : d * d ≤ d * k := Nat.mul_le_mul_left d hd_le_k
              rw [hdk] at this
              exact this.trans (by subst hN; nlinarith)
            have hd_sqrt : d ≤ isqrtExec N := by
              have hhi := (Topologies.Domains.NaturalNumbers.isqrtExec_spec N).2
              by_contra hgt
              have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
              exact (Nat.not_lt_of_ge ((Nat.mul_le_mul hle hle).trans hd_sq_le_N)) hhi
            have hd_le_a : d ≤ a := by
              rw [← hs_eq]
              exact (Topologies.GeometricTopologies.c06_squareYV4_greatest_le_sqrt hN2).2.2.2.2
                d (by linarith [hd_pr.two_le]) (hN ▸ dvd_mul_of_dvd_right hd_dvd_b a) hd_sqrt
            have had_eq : d = a := le_antisymm hd_le_a ha_le_d
            -- With d = a, we have a < k < a * a and k ∣ N (since a * k = b divides N).
            -- And k * k ≤ a * (a * k) = N iff k ≤ a^2, wait: k < a^2 so k ≤ a^2 - 1, is k * k ≤ a^2 * k? YES, because k < a^2 => k * k < a^2 * k = a * (d * k) = N!!
            have hk_sq_le_N : k * k ≤ N := by
              have hk_le_aa : k ≤ a * a := by rw [had_eq] at hk_lt_ad; exact hk_lt_ad.le
              calc k * k ≤ (a * a) * k := Nat.mul_le_mul_right k hk_le_aa
                _ = a * (d * k) := by rw [had_eq]; ring
                _ = N := by rw [hdk, hN]
            have hk_sqrt : k ≤ isqrtExec N := by
              have hhi := (Topologies.Domains.NaturalNumbers.isqrtExec_spec N).2
              by_contra hgt
              have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
              exact (Nat.not_lt_of_ge ((Nat.mul_le_mul hle hle).trans hk_sq_le_N)) hhi
            have hk_dvd_N : k ∣ N := ⟨a * d, by rw [hN, ← hdk]; ring⟩
            have hk_le_a : k ≤ a := by
              rw [← hs_eq]
              exact (Topologies.GeometricTopologies.c06_squareYV4_greatest_le_sqrt hN2).2.2.2.2
                k (by linarith) hk_dvd_N hk_sqrt
            linarith
    · rintro ⟨ha_pr, hb_pr | rfl⟩
      · -- Semiprime N = a * b with a < b both prime:
        have hmin_eq : N.minFac = a := by
          subst hN
          exact (LimitsAndBounds.GPFownershipRules.minFac_and_gpfOf_semiprime ha_pr hb_pr hab.le).1
        have hu_eq : unitYV4 N = a :=
          (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hN2).1.trans hmin_eq
        refine ⟨hu_eq, ?_⟩
        obtain ⟨hdvd_sq, hle_sq, _, _, hmax_sq⟩ := Topologies.GeometricTopologies.c06_squareYV4_greatest_le_sqrt hN2
        have ha_le_sqY : a ≤ squareYV4 N := hmax_sq a (by linarith) ⟨b, hN⟩ ha_le_sqrt
        -- Every divisor d ≤ √N of a * b is either 1 or a (since b > √N and a * b > √N):
        apply le_antisymm _ ha_le_sqY
        set y := squareYV4 N
        have hy_sq_le : y * y ≤ a * b :=
          hN ▸ (Nat.mul_le_mul hle_sq hle_sq).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec N).1
        -- Since y ∣ a * b and a, b are prime:
        have hy_pos : 1 ≤ y := by linarith
        by_cases hya : a ∣ y
        · obtain ⟨c, hyc⟩ := hya
          have hc_dvd_b : c ∣ b := by
            obtain ⟨u, hu⟩ := hdvd_sq
            rw [hN, hyc, mul_assoc] at hu
            exact ⟨u, mul_left_cancel₀ ha_pr.ne_zero hu⟩
          rcases hb_pr.eq_one_or_self_of_dvd c hc_dvd_b with rfl | rfl
          · linarith [hyc]
          · exfalso; rw [hyc] at hy_sq_le; nlinarith [ha_pr.two_le]
        · have hcop_ay : Nat.Coprime a y := ha_pr.coprime_iff_not_dvd.mpr hya
          have hy_dvd_b : y ∣ b := hcop_ay.symm.dvd_of_dvd_mul_left (hN ▸ hdvd_sq)
          rcases hb_pr.eq_one_or_self_of_dvd y hy_dvd_b with hy1 | hyb
          · linarith
          · exfalso; rw [hyb] at hy_sq_le; nlinarith
      · -- Prime cube N = a * (a * a) = a ^ 3:
        have hmin_eq : N.minFac = a := by
          have hm_pr : Nat.Prime N.minFac := Nat.minFac_prime (by linarith)
          have hm_dvd_a3 : N.minFac ∣ a ^ 3 := by rw [show a ^ 3 = a * (a * a) by ring, ← hN]; exact Nat.minFac_dvd N
          exact (Nat.prime_dvd_prime_iff_eq hm_pr ha_pr).mp (hm_pr.dvd_of_dvd_pow hm_dvd_a3)
        have hu_eq : unitYV4 N = a :=
          (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hN2).1.trans hmin_eq
        refine ⟨hu_eq, ?_⟩
        obtain ⟨hdvd_sq, hle_sq, _, _, hmax_sq⟩ := Topologies.GeometricTopologies.c06_squareYV4_greatest_le_sqrt hN2
        have ha_le_sqY : a ≤ squareYV4 N := hmax_sq a (by linarith) ⟨a * a, hN⟩ ha_le_sqrt
        apply le_antisymm _ ha_le_sqY
        set y := squareYV4 N
        have hy_sq_le : y * y ≤ a * (a * a) :=
          hN ▸ (Nat.mul_le_mul hle_sq hle_sq).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec N).1
        -- Any divisor y of a^3 is 1, a, a^2, or a^3; if a^2 ∣ y then a^4 ≤ y^2 ≤ a^3, impossible for a > 1!
        by_contra hgt_a
        have hy_gt_a : a < y := Nat.lt_of_not_ge hgt_a
        -- Since y ∣ a^3 and y > 1, a ∣ y:
        have hy_gt1 : 1 < y := lt_trans ha hy_gt_a
        have hm_pr : Nat.Prime y.minFac := Nat.minFac_prime (by linarith)
        have hm_eq_a : y.minFac = a := (Nat.prime_dvd_prime_iff_eq hm_pr ha_pr).mp
          (hm_pr.dvd_of_dvd_pow (dvd_trans (Nat.minFac_dvd y) (by rw [show a ^ 3 = a * (a * a) by ring, ← hN]; exact hdvd_sq)))
        obtain ⟨c, hyc⟩ := hm_eq_a ▸ Nat.minFac_dvd y
        have hc_gt1 : 1 < c := by nlinarith
        have hc_dvd_a2 : c ∣ a ^ 2 := by
          obtain ⟨u, hu⟩ := hdvd_sq
          rw [hN, hyc] at hu
          exact ⟨u, by rw [sq]; exact mul_left_cancel₀ ha_pr.ne_zero (by linarith)⟩
        have hcm_pr : Nat.Prime c.minFac := Nat.minFac_prime (by linarith)
        have hcm_eq_a : c.minFac = a := (Nat.prime_dvd_prime_iff_eq hcm_pr ha_pr).mp
          (hcm_pr.dvd_of_dvd_pow (dvd_trans (Nat.minFac_dvd c) hc_dvd_a2))
        have ha_le_c : a ≤ c := hcm_eq_a ▸ Nat.minFac_le (by linarith)
        have ha2_le_y : a * a ≤ y := by rw [hyc]; exact Nat.mul_le_mul_left a ha_le_c
        have ha4_le : (a * a) * (a * a) ≤ a * (a * a) := (Nat.mul_le_mul ha2_le_y ha2_le_y).trans hy_sq_le
        nlinarith
  -- Part 2: Coprime pincer lock
  have hcop_lock : Nat.Coprime a b → ((unitYV4 N = a ∧ squareYV4 N = a) ↔ (Nat.Prime a ∧ Nat.Prime b)) := by
    intro hcop
    rw [hpincer]
    refine ⟨fun ⟨hpa, hpb_or⟩ => ⟨hpa, hpb_or.elim id fun hsq => ?_⟩, fun ⟨hpa, hpb⟩ => ⟨hpa, Or.inl hpb⟩⟩
    exfalso
    have hd : a ∣ Nat.gcd a b := Nat.dvd_gcd (dvd_refl a) ⟨a, hsq⟩
    rw [hcop.gcd_eq_one] at hd
    linarith [Nat.le_of_dvd zero_lt_one hd]
  -- Part 3: Odd p divides gcd(p(p+1)/2, p(p-1)/2)
  have hodd_gcd : p ∣ Nat.gcd (p * (p + 1) / 2) (p * (p - 1) / 2) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by have := Nat.div_add_mod p 2; linarith⟩
    have h1 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
      have hexp : (2 * k + 1) * (2 * k + 1 + 1) = ((2 * k + 1) * (k + 1)) * 2 := by ring
      rw [hexp, Nat.mul_div_cancel _ (by norm_num)]
    have h2 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
      rw [Nat.add_sub_cancel]
      have hexp : (2 * k + 1) * (2 * k) = ((2 * k + 1) * k) * 2 := by ring
      rw [hexp, Nat.mul_div_cancel _ (by norm_num)]
    rw [h1, h2]
    exact Nat.dvd_gcd ⟨k + 1, rfl⟩ ⟨k, rfl⟩
  -- Part 4 & 5: Mod-420 48 and 162 counts
  have hcards :
      ((Finset.range (2 * FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial 4)).filter
        (fun r => isCubePincerEvenMod420 r)).card = 48 ∧
      ((Finset.range (2 * FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial 4)).filter
        (fun r => r % 2 == 0 && !isCubePincerEvenMod420 r)).card = 162 := by
    rw [stagePrimorial_4_eq]
    have h420 : 2 * 210 = 420 := by norm_num
    rw [h420]
    set S₄ : Finset ℕ := {0, 2}
    set S₃ : Finset ℕ := {0, 2}
    set S₅ : Finset ℕ := {0, 1, 2}
    set S₇ : Finset ℕ := {0, 2, 5, 6}
    set P_grid := S₄ ×ˢ (S₃ ×ˢ (S₅ ×ˢ S₇))
    have hgrid_card : P_grid.card = 48 := by
      dsimp only [P_grid, S₄, S₃, S₅, S₇]
      rw [Finset.card_product, Finset.card_product, Finset.card_product]
      have c4 : ({0, 2} : Finset ℕ).card = 2 := by norm_num
      have c5 : ({0, 1, 2} : Finset ℕ).card = 3 := by norm_num
      have c7 : ({0, 2, 5, 6} : Finset ℕ).card = 4 := by norm_num
      rw [c4, c5, c7]
    have him_eq : (Finset.range 420).filter (fun r => isCubePincerEvenMod420 r) =
        P_grid.image (fun t => crt420 t.1 t.2.1 t.2.2.1 t.2.2.2) := by
      ext r
      simp only [P_grid, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hr_lt, hcube⟩
        obtain ⟨m4, m3, m5, m7⟩ := (isCubePincerEvenMod420_iff_crt hr_lt).mp hcube
        refine ⟨(r % 4, r % 3, r % 5, r % 7), ⟨m4, m3, m5, m7⟩, ?_⟩
        obtain ⟨c4, c3, c5, c7⟩ := crt420_mod_components
          (Nat.mod_lt r (by norm_num)) (Nat.mod_lt r (by norm_num))
          (Nat.mod_lt r (by norm_num)) (Nat.mod_lt r (by norm_num))
        exact eq_of_mod_4_3_5_7 (crt420_lt _ _ _ _) hr_lt c4 c3 c5 c7
      · rintro ⟨⟨a₄, a₃, a₅, a₇⟩, ⟨m4, m3, m5, m7⟩, rfl⟩
        have lt4 : a₄ < 4 := by simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at m4; rcases m4 with rfl | rfl <;> norm_num
        have lt3 : a₃ < 3 := by simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at m3; rcases m3 with rfl | rfl <;> norm_num
        have lt5 : a₅ < 5 := by simp only [S₅, Finset.mem_insert, Finset.mem_singleton] at m5; rcases m5 with rfl | rfl | rfl <;> norm_num
        have lt7 : a₇ < 7 := by simp only [S₇, Finset.mem_insert, Finset.mem_singleton] at m7; rcases m7 with rfl | rfl | rfl | rfl <;> norm_num
        obtain ⟨c4, c3, c5, c7⟩ := crt420_mod_components lt4 lt3 lt5 lt7
        refine ⟨crt420_lt _ _ _ _, (isCubePincerEvenMod420_iff_crt (crt420_lt _ _ _ _)).mpr ?_⟩
        rw [c4, c3, c5, c7]; exact ⟨m4, m3, m5, m7⟩
    have hinj_grid : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => crt420 t.1 t.2.1 t.2.2.1 t.2.2.2) (↑P_grid) := by
      rintro ⟨a₄, a₃, a₅, a₇⟩ ha ⟨b₄, b₃, b₅, b₇⟩ hb heq
      simp only [P_grid, Finset.mem_coe, Finset.mem_product] at ha hb
      have la4 : a₄ < 4 := by obtain ⟨m, _⟩ := ha; simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at m; rcases m with rfl | rfl <;> norm_num
      have la3 : a₃ < 3 := by obtain ⟨_, m, _⟩ := ha; simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at m; rcases m with rfl | rfl <;> norm_num
      have la5 : a₅ < 5 := by obtain ⟨_, _, m, _⟩ := ha; simp only [S₅, Finset.mem_insert, Finset.mem_singleton] at m; rcases m with rfl | rfl | rfl <;> norm_num
      have la7 : a₇ < 7 := by obtain ⟨_, _, _, m⟩ := ha; simp only [S₇, Finset.mem_insert, Finset.mem_singleton] at m; rcases m with rfl | rfl | rfl | rfl <;> norm_num
      have lb4 : b₄ < 4 := by obtain ⟨m, _⟩ := hb; simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at m; rcases m with rfl | rfl <;> norm_num
      have lb3 : b₃ < 3 := by obtain ⟨_, m, _⟩ := hb; simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at m; rcases m with rfl | rfl <;> norm_num
      have lb5 : b₅ < 5 := by obtain ⟨_, _, m, _⟩ := hb; simp only [S₅, Finset.mem_insert, Finset.mem_singleton] at m; rcases m with rfl | rfl | rfl <;> norm_num
      have lb7 : b₇ < 7 := by obtain ⟨_, _, _, m⟩ := hb; simp only [S₇, Finset.mem_insert, Finset.mem_singleton] at m; rcases m with rfl | rfl | rfl | rfl <;> norm_num
      obtain ⟨ca4, ca3, ca5, ca7⟩ := crt420_mod_components la4 la3 la5 la7
      obtain ⟨cb4, cb3, cb5, cb7⟩ := crt420_mod_components lb4 lb3 lb5 lb7
      dsimp only at heq
      have e4 : a₄ = b₄ := ca4.symm.trans ((congrArg (· % 4) heq).trans cb4)
      have e3 : a₃ = b₃ := ca3.symm.trans ((congrArg (· % 3) heq).trans cb3)
      have e5 : a₅ = b₅ := ca5.symm.trans ((congrArg (· % 5) heq).trans cb5)
      have e7 : a₇ = b₇ := ca7.symm.trans ((congrArg (· % 7) heq).trans cb7)
      subst e4; subst e3; subst e5; subst e7; rfl
    have hcard48 : ((Finset.range 420).filter (fun r => isCubePincerEvenMod420 r)).card = 48 := by
      rw [him_eq, Finset.card_image_of_injOn hinj_grid, hgrid_card]
    have heven210 : ((Finset.range 420).filter (fun r => r % 2 == 0)).card = 210 := by
      have hev_im : (Finset.range 420).filter (fun r => r % 2 == 0) = (Finset.range 210).image (2 * ·) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, beq_iff_eq]
        refine ⟨fun ⟨hlt, hev⟩ => ⟨r / 2, by have := Nat.div_add_mod r 2; linarith,
          by have := Nat.div_add_mod r 2; linarith⟩, ?_⟩
        rintro ⟨k, hk, rfl⟩
        exact ⟨by linarith, Nat.mul_mod_right 2 k⟩
      rw [hev_im, Finset.card_image_of_injective _ (fun x y h => by linarith), Finset.card_range]
    have hpart210 : ((Finset.range 420).filter (fun r => isCubePincerEvenMod420 r)).card +
        ((Finset.range 420).filter (fun r => r % 2 == 0 && !isCubePincerEvenMod420 r)).card = 210 := by
      rw [filter_bool_split (Finset.range 420) (fun r => r % 2 == 0) isCubePincerEvenMod420
        (fun _ _ h => isCubePincerEvenMod420_even h), heven210]
    rw [hcard48] at hpart210
    exact ⟨hcard48, Nat.add_left_cancel (hpart210.trans (by norm_num : 210 = 48 + 162))⟩
  exact ⟨hpincer, hcop_lock, hodd_gcd, hcards.1, hcards.2⟩

theorem isOMCSaturatedCountercase_iff_and_adapterA_injOn {E M : ℕ} :
    (IsOMCSaturatedCountercase E ↔
      4 ≤ E ∧ E % 2 = 0 ∧ ∀ p ∈ omcCanonicalPrimeSources E, ¬ Nat.Prime (E - p)) ∧
    Set.InjOn (omcSourceToRadius M) (↑(omcStrictOddPrimeSources M) : Set ℕ) := by
  refine ⟨?_, ?_⟩
  · unfold IsOMCSaturatedCountercase
    refine and_congr_right fun hE4 => and_congr_right fun _ => forall₂_congr fun p hp => ?_
    have hp_le : p ≤ E / 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hdiv2 : 2 ≤ E / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr hE4
    have hmul_le : 2 * (E / 2) ≤ E := Nat.mul_div_le E 2
    have hEp2 : 2 ≤ E - p := Nat.le_sub_of_add_le (by linarith)
    have hobs := (omc_fundamental_obstruction_conservation_and_adapterA
      (M := 5) (c := E - p) (q := 2) (by norm_num) hEp2 le_rfl).2.1
    rw [Finset.nonempty_iff_ne_empty, ne_eq, hobs]
  · intro p₁ hp₁ p₂ hp₂ heq
    unfold omcSourceToRadius at heq
    have h1 : p₁ ≤ M := ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2).trans (Nat.sub_le M 1)
    have h2 : p₂ ≤ M := ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).2).trans (Nat.sub_le M 1)
    linarith [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]

end

end ExactFlickerTheorem.Operations.OMC.OMC5iBER_Definition
