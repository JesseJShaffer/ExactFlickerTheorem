module

public import Operations.OMC.OMCsubgroupDefinitions
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OMC.QuotientWaveShearCRT

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- Largest prime factor `gpfMaxSupport n` and top-down Quotient-Shear cofactor `m(n) = n / gpfMaxSupport n` (`Step253a`). -/
def gpfMaxSupport (n : ℕ) : ℕ :=
  if h : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty then
    (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).max' h
  else 1

def quotientShearCofactor (n : ℕ) : ℕ := n / gpfMaxSupport n

/-- **Disjoint Top-Down Quotient-Shear Fiber (`Step253a.quotientShearCofactorFiber`, `ResearchConvoBisections.pdf` p. 73):** -/
noncomputable def quotientShearUpperFiber (M : ℕ) (R_s : Finset ℕ) (m : ℕ) : Finset ℕ :=
  R_s.filter (fun r =>
    LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r) ∧
    quotientShearCofactor (M + r) = m)

/-- Computable `≤ ⌊√n⌋` prime-power peeled divisor (`Stage07_088_Prime_Self_Review` Repair 2, `0` decidability tactic). -/
def sqrtPeeledDivisor (n : ℕ) : ℕ :=
  if n == 0 then 1
  else
    let P_le := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec n)).filter
      (fun p => Topologies.Domains.PvenDomains.detectionZeroSupport p == ∅)
    ∏ p ∈ P_le, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p

/-- Computable `≤ ⌊√n⌋` surviving quotient shear `n / sqrtPeeledDivisor n`. -/
def sqrtQuotientShear (n : ℕ) : ℕ := n / sqrtPeeledDivisor n

/-- **Division-Free Quotient-Wave-Shear Peeling State (`Q_shear`):** -/
structure QuotientShearPeelState (n : ℕ) where
  d_peeled : ℕ
  q_shear : ℕ
  witness : Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness
  h_cardinal : witness.cardinal = n
  h_prod : d_peeled * q_shear = n
  h_peeled_le_sqrt : ∀ p : ℕ, Nat.Prime p → p ∣ d_peeled → d_peeled ≠ 0 →
    p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n

theorem prime_of_mem_sqrt_filter {Q p : ℕ}
    (hp : p ∈ (Finset.Icc 2 Q).filter (fun q => Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅)) :
    Nat.Prime p ∧ p ≤ Q := by
  obtain ⟨hp_icc, h0⟩ := Finset.mem_filter.mp hp; obtain ⟨hp2, hpQ⟩ := Finset.mem_Icc.mp hp_icc
  exact ⟨(Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hp2).1.mpr (beq_iff_eq.mp h0), hpQ⟩

theorem prime_dvd_finset_prod_pow {S : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hp : Nat.Prime p) (hS : ∀ r ∈ S, Nat.Prime r) (hdvd : p ∣ ∏ r ∈ S, r ^ f r) : p ∈ S := by
  induction S using Finset.cons_induction with
  | empty => exact False.elim (hp.not_dvd_one hdvd)
  | cons a s has ih =>
    rw [Finset.prod_cons] at hdvd; have ha_pr := hS a (Finset.mem_cons_self a s)
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ((Nat.prime_dvd_prime_iff_eq hp ha_pr).mp (hp.dvd_of_dvd_pow hpa)) ▸ Finset.mem_cons_self a s
    · exact Finset.mem_cons_of_mem (ih (fun r hr => hS r (Finset.mem_cons_of_mem hr)) hps)

theorem sqrtPeeledDivisor_dvd_and_pos {n : ℕ} (hn : 1 ≤ n) :
    sqrtPeeledDivisor n ∣ n ∧ 1 ≤ sqrtPeeledDivisor n := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by linarith)
  unfold sqrtPeeledDivisor; rw [hn0]; dsimp only
  set P_le := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec n)).filter
    (fun p => Topologies.Domains.PvenDomains.detectionZeroSupport p == ∅)
  have hP_pr : ∀ r ∈ P_le, Nat.Prime r := fun r hr => (prime_of_mem_sqrt_filter hr).1
  have hdvd_sub : ∀ S : Finset ℕ, S ⊆ P_le →
      (∏ p ∈ S, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) ∣ n := by
    intro S; induction S using Finset.cons_induction with
    | empty => intro _; exact one_dvd n
    | cons a s has ih =>
      intro hsub; rw [Finset.prod_cons]
      have ha_pr : Nat.Prime a := hP_pr a (hsub (Finset.mem_cons_self a s))
      have hs_sub : s ⊆ P_le := fun x hx => hsub (Finset.mem_cons_of_mem hx)
      have ha_dvd := (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn ha_pr.two_le).1
      have hcop : Nat.Coprime (a ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n a)
          (∏ p ∈ s, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := by
        apply Nat.Coprime.pow_left; rw [ha_pr.coprime_iff_not_dvd]
        exact fun hd => has (prime_dvd_finset_prod_pow ha_pr (fun r hr => hP_pr r (hs_sub hr)) hd)
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd (ih hs_sub)
  have hd := hdvd_sub P_le Finset.Subset.rfl
  exact ⟨hd, Nat.pos_of_dvd_of_pos hd hn⟩

/-- Computable canonical `≤ ⌊√n⌋` peel state constructor (`4 ↦ (4, 1)`, `6 ↦ (2, 3)`, `7 ↦ (1, 7)` by `rfl`). -/
def buildSqrtQuotientShearPeelState (A : ℕ) (hA : 1 ≤ A) (n : ℕ) (hn : 1 ≤ n) :
    QuotientShearPeelState n :=
  let d := sqrtPeeledDivisor n
  let q := sqrtQuotientShear n
  have hd_spec := sqrtPeeledDivisor_dvd_and_pos hn
  have hprod : d * q = n := Nat.mul_div_cancel' hd_spec.1
  { d_peeled := d, q_shear := q
    witness := { A := A, t_wave := n / A, r_slot := n % A, d := d, u_cof := q, rem := 0
                 hA := hA, hd := hd_spec.2, hr_lt := Nat.mod_lt n hA, hrem_lt := hd_spec.2
                 h_grid_eq := (Nat.div_add_mod n A).trans (by rw [add_zero]; exact hprod.symm) }
    h_cardinal := Nat.div_add_mod n A, h_prod := hprod
    h_peeled_le_sqrt := by
      intro p hp hpd _; dsimp only [d] at hpd
      have hn0 : (n == 0) = false := beq_false_of_ne (by linarith)
      unfold sqrtPeeledDivisor at hpd; rw [hn0] at hpd; dsimp only at hpd
      exact (prime_of_mem_sqrt_filter
        (prime_dvd_finset_prod_pow hp (fun r hr => (prime_of_mem_sqrt_filter hr).1) hpd)).2 }

theorem buildSqrtQuotientShearPeelState_sqrt_clear {A n : ℕ} (hA : 1 ≤ A) (hn : 1 ≤ n) :
    let S := buildSqrtQuotientShearPeelState A hA n hn
    S.d_peeled = sqrtPeeledDivisor n ∧ S.q_shear = sqrtQuotientShear n ∧
    ∀ p : ℕ, Nat.Prime p → p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n → ¬ (p ∣ S.q_shear) := by
  dsimp only [buildSqrtQuotientShearPeelState]; refine ⟨rfl, rfl, ?_⟩
  intro p hp hp_le ⟨c, hqc⟩
  have hn0 : (n == 0) = false := beq_false_of_ne (by linarith)
  set P_le := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec n)).filter
    (fun r => Topologies.Domains.PvenDomains.detectionZeroSupport r == ∅)
  have hp_mem : p ∈ P_le := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩,
    beq_iff_eq.mpr ((Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hp.two_le).1.mp hp)⟩
  have hd_eq : sqrtPeeledDivisor n = p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p *
      ∏ r ∈ P_le.erase p, r ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n r := by
    unfold sqrtPeeledDivisor; rw [hn0]; dsimp only; exact (Finset.mul_prod_erase P_le _ hp_mem).symm
  have hdq : sqrtPeeledDivisor n * sqrtQuotientShear n = n := Nat.mul_div_cancel' (sqrtPeeledDivisor_dvd_and_pos hn).1
  refine (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn hp.two_le).2 ?_
  refine ⟨(∏ r ∈ P_le.erase p, r ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n r) * c, ?_⟩
  calc n = sqrtPeeledDivisor n * sqrtQuotientShear n := hdq.symm
    _ = (p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p *
          ∏ r ∈ P_le.erase p, r ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n r) * (p * c) := by
          rw [hd_eq, hqc]
    _ = p ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p + 1) *
          ((∏ r ∈ P_le.erase p, r ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n r) * c) := by
          rw [pow_succ]; ring

/-- **`GUARD-44` Complete Paired Prefix / Wave / Shear Address (`TrackBC_V58PhysicalWaveShear` + `WaveSegmentDefinition`):** -/
structure PairedWaveShearAddress (A W M R : ℕ) where
  lower3 : FlickerWaveform.WaveSegmentDefinition.ThreeLevelWaveCosetCoord A W
  upper3 : FlickerWaveform.WaveSegmentDefinition.ThreeLevelWaveCosetCoord A W
  lowerQR : Topologies.ModularTopologies.QRCoordinate
  upperQR : Topologies.ModularTopologies.QRCoordinate
  deriving DecidableEq, Repr

def mkPairedWaveShearAddress (A W M R : ℕ) : PairedWaveShearAddress A W M R :=
  { lower3 := FlickerWaveform.WaveSegmentDefinition.toThreeLevelWaveCoset A W (M - R)
    upper3 := FlickerWaveform.WaveSegmentDefinition.toThreeLevelWaveCoset A W (M + R)
    lowerQR := Topologies.ModularTopologies.qrEncode (M - R) W
    upperQR := Topologies.ModularTopologies.qrEncode (M + R) W }

/-- **`ℕ`-Safe Clipped Progression Slot Count (`0` `ℤ` underflow, `OMC` §10.3 & `Composite-Modulus CRT` §8):** -/
def progSlotCount (W lo hi s : ℕ) : ℕ :=
  if lo ≤ hi ∧ s < W ∧ 1 ≤ W then
    ((hi + W - s) / W) - ((lo + W - 1 - s) / W)
  else 0

/-- **Exact Placed-Prefix Wave/Shear Window Breakdown (`TrackA_ExactPlacedPrefix_v0_2_1`, `OMC` §10.3):** -/
noncomputable def placedWaveWindowBreakdown (s M a len : ℕ) : ℕ × ℕ × ℕ :=
  let W := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s
  let rawAllowed := fun x : ℕ => Nat.Coprime x W ∧ Nat.Coprime (2 * M - x) W
  let properAllowed := fun x : ℕ =>
    FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s x ∧
    FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (2 * M - x)
  let qrLen := Topologies.ModularTopologies.qrEncode len W
  let fullBlockCard := ((Finset.range W).filter (fun r => Nat.Coprime r W ∧
    Nat.Coprime (Topologies.ModularTopologies.modularReflect W (2 * M) r) W)).card
  let completeCnt := qrLen.1 * fullBlockCard
  let remCnt := ((Finset.Ico (a + qrLen.1 * W) (a + len)).filter rawAllowed).card
  let rescueCnt := ((Finset.Ico a (a + len)).filter (fun x => properAllowed x ∧ ¬ rawAllowed x)).card
  (completeCnt, remCnt, rescueCnt)

/-- **Typed Split-Endpoint Owner Allocation (`R13A`, `Composite-Modulus CRT` §§18–19):** -/
structure SplitEndpointOwnerAllocation (E a : ℕ) (T : Finset ℕ) where
  L_T : Finset ℕ := T.filter (fun q => q ∣ a ∧ ¬ (q ∣ (E - a)))
  R_T : Finset ℕ := T.filter (fun q => ¬ (q ∣ a) ∧ q ∣ (E - a))
  C_T : Finset ℕ := T.filter (fun q => q ∣ a ∧ q ∣ (E - a))

/-- **`v1.5.5` Bilateral Modulated Pair Carrier (`BilateralFTDMPairCarrier`, `PREF-1/2/4` + `GUARD-44`):** -/
structure BilateralFTDMPairCarrier (A W M : ℕ) where
  window : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMLocalWindowSet A 2 (2 * M)
  radii : Finset ℕ
  loSample : ℕ → FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A
  hiSample : ℕ → FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A
  waveShearAddr : (r : ℕ) → PairedWaveShearAddress A W M r
  tdmSlot : ℕ → FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor.TDMTimeSlot

def buildBilateralFTDMPairCarrier (A W M : ℕ) (hW : 0 < W) (R_adm : Finset ℕ) :
    BilateralFTDMPairCarrier A W M :=
  let win := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet A 2 (2 * M) le_rfl
  { window := win
    radii := R_adm
    loSample := fun r => win.sampleAt (M - r)
    hiSample := fun r => win.sampleAt (M + r)
    waveShearAddr := fun r => mkPairedWaveShearAddress A W M r
    tdmSlot := fun r =>
      FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor.mkBurauDepthTimeSlot W M (M - r) hW }

private theorem gpfMaxSupport_spec {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime (gpfMaxSupport n) ∧ gpfMaxSupport n ∣ n ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ gpfMaxSupport n := by
  have hn1 : 1 ≤ n := by linarith
  have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hne : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty :=
    ⟨n.minFac, (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
      ⟨hm_pr, Nat.minFac_dvd n⟩⟩
  unfold gpfMaxSupport; simp only [hne, ↓reduceDIte]
  obtain ⟨hg_pr, hg_dvd⟩ :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp
      (Finset.max'_mem _ hne)
  refine ⟨hg_pr, hg_dvd, fun p hp hpn => Finset.le_max' _ p ?_⟩
  exact (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr ⟨hp, hpn⟩

theorem q_shear_gt_one_above_sqrt_is_prime {n : ℕ} (S : QuotientShearPeelState n)
    (hn : 2 ≤ n)
    (h_sqrt_peeled : ∀ p : ℕ, Nat.Prime p → p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
      ¬ (p ∣ S.q_shear))
    (h_gt_one : 1 < S.q_shear) :
    S.q_shear ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
    S.q_shear = gpfMaxSupport n := by
  have hprod := S.h_prod
  have hd_pos : 1 ≤ S.d_peeled := by
    by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; rw [hz, zero_mul] at hprod; linarith
  have hq_le_n : S.q_shear ≤ n := (Nat.le_mul_of_pos_left S.q_shear hd_pos).trans hprod.le
  have hq_pr : Nat.Prime S.q_shear := by
    by_contra hnp
    have hm_pr : Nat.Prime S.q_shear.minFac := Nat.minFac_prime (by linarith)
    have hm_sq0 : S.q_shear.minFac ^ 2 ≤ S.q_shear := Nat.minFac_sq_le_self (by linarith : 0 < S.q_shear) hnp
    have hm_sq : S.q_shear.minFac * S.q_shear.minFac ≤ n := by nlinarith
    have hm_le_sqrt : S.q_shear.minFac ≤ Topologies.Domains.NaturalNumbers.isqrtExec n := by
      have hhi := (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).2
      by_contra hgt
      have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul hle hle).trans hm_sq)) hhi
    exact h_sqrt_peeled _ hm_pr hm_le_sqrt (Nat.minFac_dvd S.q_shear)
  refine ⟨hq_pr, ?_⟩
  obtain ⟨hg_pr, hg_dvd, hg_max⟩ := gpfMaxSupport_spec hn
  apply le_antisymm (hg_max S.q_shear hq_pr ⟨S.d_peeled, by rw [mul_comm]; exact hprod.symm⟩)
  have hq_gt_sqrt : Topologies.Domains.NaturalNumbers.isqrtExec n < S.q_shear := by
    by_contra hle; exact h_sqrt_peeled S.q_shear hq_pr (Nat.le_of_not_gt hle) (dvd_refl _)
  have hq_sq_gt : n < S.q_shear * S.q_shear :=
    lt_of_lt_of_le (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).2
      (Nat.mul_le_mul (Nat.succ_le_of_lt hq_gt_sqrt) (Nat.succ_le_of_lt hq_gt_sqrt))
  have hd_lt_q : S.d_peeled < S.q_shear := by
    by_contra hge
    have hsq_le : S.q_shear * S.q_shear ≤ n :=
      (Nat.mul_le_mul_right S.q_shear (Nat.le_of_not_lt hge)).trans hprod.le
    exact not_lt_of_ge hsq_le hq_sq_gt
  have hg_dvd_prod : gpfMaxSupport n ∣ S.d_peeled * S.q_shear := by
    obtain ⟨c, hc⟩ := hg_dvd; exact ⟨c, hprod.trans hc⟩
  rcases hg_pr.dvd_mul.mp hg_dvd_prod with hgd | hgq
  · exact le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd hd_pos hgd) hd_lt_q)
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hg_pr hq_pr).mp hgq)

theorem q_shear_eq_n_iff_prime {n : ℕ} (S : QuotientShearPeelState n)
    (hn : 2 ≤ n)
    (h_sqrt_peeled : ∀ p : ℕ, Nat.Prime p → p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
      ¬ (p ∣ S.q_shear)) :
    (S.d_peeled = 1 ∧ S.q_shear = n) ↔
      n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier := by
  constructor
  · rintro ⟨_, hqn⟩
    have hp := (q_shear_gt_one_above_sqrt_is_prime S hn h_sqrt_peeled (by linarith)).1
    rwa [hqn] at hp
  · intro hn_pr
    have hprod := S.h_prod
    have hd_dvd : S.d_peeled ∣ n := ⟨S.q_shear, hprod.symm⟩
    rcases hn_pr.eq_one_or_self_of_dvd S.d_peeled hd_dvd with hd1 | hdn
    · refine ⟨hd1, ?_⟩; rw [hd1, one_mul] at hprod; exact hprod
    · exfalso
      have hn_dvd_d : n ∣ S.d_peeled := by rw [hdn]
      have hn_le_sqrt : n ≤ Topologies.Domains.NaturalNumbers.isqrtExec n :=
        S.h_peeled_le_sqrt n hn_pr hn_dvd_d (by linarith)
      have hsq : n * n ≤ n :=
        (Nat.mul_le_mul hn_le_sqrt hn_le_sqrt).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).1
      nlinarith

theorem obstructed_card_eq_quotientShear_sum_zero_slack
    {W_s q_next M b_hi : ℕ} (R_s : Finset ℕ)
    (hq2 : 2 ≤ q_next)
    (hq_min : ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ W_s) → q_next ≤ p)
    (hR_rough : ∀ r ∈ R_s, r ≤ b_hi ∧ Nat.Coprime (M + r) W_s) :
    let M_cof := (Finset.Icc q_next ((M + b_hi) / q_next)).filter (fun m => Nat.Coprime m W_s)
    (R_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r))).card =
      (∑ m ∈ M_cof, (quotientShearUpperFiber M R_s m).card) ∧
    (∀ r ∈ R_s, ExactSpecies.RSC_canonicalDefinitions.IsPurePk 2 (M + r) →
      quotientShearCofactor (M + r) < gpfMaxSupport (M + r)) := by
  dsimp only
  set M_cof := (Finset.Icc q_next ((M + b_hi) / q_next)).filter (fun m => Nat.Coprime m W_s)
  refine ⟨?_, ?_⟩
  · have hin_M : ∀ r ∈ R_s.filter (fun r => LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r)),
        quotientShearCofactor (M + r) ∈ M_cof := by
      intro r hr
      obtain ⟨hr_in, hx2, hx_np⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr_le, hx_cop⟩ := hR_rough r hr_in
      set x := M + r
      obtain ⟨hg_pr, hg_dvd, _⟩ := gpfMaxSupport_spec hx2
      set g := gpfMaxSupport x
      set m := quotientShearCofactor x
      have hmg : m * g = x := Nat.div_mul_cancel hg_dvd
      have hm2 : 2 ≤ m := by
        have hm1 : 1 ≤ m := by
          by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmg; linarith
        exact (eq_or_lt_of_le hm1).elim
          (fun h1 => False.elim (hx_np (by rw [← hmg, ← h1, one_mul]; exact hg_pr))) Nat.succ_le_of_lt
      have hm_cop : Nat.Coprime m W_s :=
        Nat.coprime_of_dvd' fun c _ hcm hcW =>
          hx_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans hcm ⟨g, by rw [← hmg]⟩) hcW
      have hg_ndvdW : ¬ (g ∣ W_s) := fun hgW =>
        hg_pr.not_dvd_one (hx_cop.gcd_eq_one ▸ Nat.dvd_gcd hg_dvd hgW)
      have hq_le_g : q_next ≤ g := hq_min g hg_pr hg_ndvdW
      have hm_pr0 : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
      have hm0_ndvdW : ¬ (m.minFac ∣ W_s) := fun h0W =>
        hm_pr0.not_dvd_one (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd m) h0W)
      have hq_le_m : q_next ≤ m :=
        (hq_min m.minFac hm_pr0 hm0_ndvdW).trans (Nat.minFac_le (by linarith))
      have hm_le_top : m ≤ (M + b_hi) / q_next := by
        rw [Nat.le_div_iff_mul_le (by linarith)]
        exact (Nat.mul_le_mul_left m hq_le_g).trans (hmg ▸ Nat.add_le_add_left hr_le M)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_le_m, hm_le_top⟩, hm_cop⟩
    rw [Finset.card_eq_sum_card_fiberwise fun r hr => Finset.mem_coe.mpr (hin_M r hr)]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1; ext r; simp only [quotientShearUpperFiber, Finset.mem_filter, and_assoc]
  · intro r _ hp2
    set x := M + r
    obtain ⟨hx1, hk2, hj0_z, hell0⟩ := hp2
    have hom := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hx1
    set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of x
    have hB0 : I.B = 0 := by
      have hj_eq : I.j = ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x,
          ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x p) := rfl
      rw [hj_eq, Finset.sum_eq_zero_iff] at hj0_z
      change ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x,
        ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
          (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x p) = 0
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsi0 := hj0_z p hp
      unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
        Topologies.Domains.NaturalNumbers.natMin at hsi0
      rcases eq_or_lt_of_le (Nat.zero_le
          (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x p))) with hz | hpos
      · exact hz.symm
      · exfalso
        rw [Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hpos)] at hsi0; norm_num at hsi0
    have hj0_zero : I.j0 = 0 := by
      change I.j - I.s = 0; rw [hj0_z, Nat.zero_sub]
    have hbig2 : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega x = 2 := by
      have hb := hom.2.2.2.2.2.2; rw [← hb, hk2, hB0, hell0]
    have hsmall2 : Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega x = 2 := by
      have hs := hom.2.2.2.2.1; rw [← hs, hk2, hj0_zero, hell0]
    have hdel0 : Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta x = 0 := by
      unfold Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta
      rw [hbig2, hsmall2]
    have hall_exp1 := (Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta_eq_zero_iff_all_exp_one hx1).mp hdel0
    have hx2 : 2 ≤ x := by
      rcases eq_or_lt_of_le hx1 with h1 | hgt1
      · rw [← h1] at hsmall2
        have : Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega 1 = 0 := rfl
        linarith
      · exact Nat.succ_le_of_lt hgt1
    obtain ⟨hg_pr, hg_dvd, hg_max⟩ := gpfMaxSupport_spec hx2
    set S_x := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset x
    have hcard_Sx : S_x.card = 2 := hsmall2
    have hg_mem : gpfMaxSupport x ∈ S_x :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mpr ⟨hg_pr, hg_dvd⟩
    have hx_prod : ∏ p ∈ S_x, p = x := by
      have hp_self := LimitsAndBounds.CompositeKnowledgeRules.prod_primePower_eq_self hx1
      rw [← hp_self]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hall_exp1 p hp, pow_one]
    have her_card : (S_x.erase (gpfMaxSupport x)).card = 1 := by
      rw [Finset.card_erase_of_mem hg_mem, hcard_Sx]
    obtain ⟨m₀, hm₀_eq⟩ := Finset.card_eq_one.mp her_card
    have hm₀_in_er : m₀ ∈ S_x.erase (gpfMaxSupport x) := hm₀_eq ▸ Finset.mem_singleton_self m₀
    obtain ⟨hm₀_ne, hm₀_Sx⟩ := Finset.mem_erase.mp hm₀_in_er
    obtain ⟨hm₀_pr, hm₀_dvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mp hm₀_Sx
    have hx_gm : gpfMaxSupport x * m₀ = x := by
      have hmpe := Finset.mul_prod_erase S_x (fun p => p) hg_mem
      rw [hx_prod, hm₀_eq, Finset.prod_singleton] at hmpe
      exact hmpe
    have hcof_eq : quotientShearCofactor x = m₀ :=
      calc quotientShearCofactor x = (gpfMaxSupport x * m₀) / gpfMaxSupport x :=
            congrArg (· / gpfMaxSupport x) hx_gm.symm
        _ = m₀ := Nat.mul_div_right m₀ hg_pr.pos
    rw [hcof_eq]
    exact lt_of_le_of_ne (hg_max m₀ hm₀_pr hm₀_dvd) hm₀_ne

private theorem prefix_mod_slot_card {W s : ℕ} (N : ℕ) (hW : 1 ≤ W) (hs : s < W) :
    ((Finset.range N).filter (fun x => x % W = s)).card = (N + W - 1 - s) / W := by
  have him : (Finset.range N).filter (fun x => x % W = s) =
      (Finset.range ((N + W - 1 - s) / W)).image (fun k => k * W + s) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    have h1 : s + 1 ≤ N + W := by linarith
    have h2 : N + W - 1 - s = N + W - (s + 1) := by rw [Nat.sub_sub, add_comm 1 s]
    have hsub : (N + W - 1 - s) + (s + 1) = N + W := by rw [h2, Nat.sub_add_cancel h1]
    constructor
    · rintro ⟨hxN, hmod⟩
      refine ⟨x / W, ?_, ?_⟩
      · apply Nat.lt_of_succ_le
        rw [Nat.le_div_iff_mul_le hW]
        have hdm := Nat.div_add_mod x W
        rw [hmod] at hdm
        nlinarith
      · have hdm := Nat.div_add_mod x W; rw [hmod] at hdm; linarith
    · rintro ⟨k, hk, rfl⟩
      have hk_mul : (k + 1) * W ≤ N + W - 1 - s :=
        (Nat.le_div_iff_mul_le hW).mp (Nat.succ_le_of_lt hk)
      exact ⟨by nlinarith, by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]⟩
  rw [him, Finset.card_image_of_injective _ (fun k₁ k₂ h => by nlinarith), Finset.card_range]

private theorem reflect_sub_mod_eq {W M x : ℕ} (hW : 1 ≤ W) (hx : x ≤ 2 * M) :
    (2 * M - x) % W = Topologies.ModularTopologies.modularReflect W (2 * M) (x % W) := by
  unfold Topologies.ModularTopologies.modularReflect
  have hr_lt : x % W < W := Nat.mod_lt x hW
  have hy_lt : (2 * M - x) % W < W := Nat.mod_lt _ hW
  rw [Nat.mod_eq_of_lt hr_lt]
  have hmod_sum : (x % W + (2 * M - x) % W) % W = (2 * M) % W := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hx]
  rw [← hmod_sum]
  rcases lt_or_ge (x % W + (2 * M - x) % W) W with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    have hrew : x % W + (2 * M - x) % W + W - x % W = (2 * M - x) % W + 1 * W :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
  · have hdm := Nat.div_add_mod (x % W + (2 * M - x) % W) W
    have hdiv1 : (x % W + (2 * M - x) % W) / W = 1 := by
      apply le_antisymm _ (Nat.div_pos hge hW)
      by_contra hgt1
      have hge2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1)
      have hle_s := Nat.mul_div_le (x % W + (2 * M - x) % W) W
      have hmul2 := Nat.mul_le_mul_left W hge2
      linarith
    rw [hdiv1, mul_one] at hdm
    have hnn := Nat.zero_le ((x % W + (2 * M - x) % W) % W)
    have hrew : (x % W + (2 * M - x) % W) % W + W - x % W = (2 * M - x) % W :=
      Nat.sub_eq_of_eq_add (by linarith)
    rw [hrew, Nat.mod_eq_of_lt hy_lt]

private theorem raw_block_card_eq_fullBlockCard {W M b : ℕ}
    (hW : 1 ≤ W) (hbW : b + W ≤ 2 * M) :
    ((Finset.Ico b (b + W)).filter (fun x => Nat.Coprime x W ∧ Nat.Coprime (2 * M - x) W)).card =
      ((Finset.range W).filter (fun r => Nat.Coprime r W ∧
        Nat.Coprime (Topologies.ModularTopologies.modularReflect W (2 * M) r) W)).card := by
  have hcop_mod : ∀ z : ℕ, Nat.Coprime z W ↔ Nat.Coprime (z % W) W := fun z => by
    rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm z W, Nat.gcd_rec W z, Nat.gcd_comm]
  refine Finset.card_bij (fun x _ => x % W) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxb, hx1, hx2⟩ := Finset.mem_filter.mp hx
    have hx_le : x ≤ 2 * M := (le_of_lt (Finset.mem_Ico.mp hxb).2).trans hbW
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hW),
      (hcop_mod x).mp hx1, reflect_sub_mod_eq hW hx_le ▸ (hcop_mod (2 * M - x)).mp hx2⟩
  · intro x₁ hx₁ x₂ hx₂ hmod_eq
    obtain ⟨hb₁, hlt₁⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁).1
    obtain ⟨hb₂, hlt₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂).1
    have hclose : ∀ u v : ℕ, b ≤ u → v < b + W → u ≤ v → u % W = v % W → u = v := by
      intro u v hbu hvb huv hm
      have hdvd : W ∣ v - u := by
        refine ⟨v / W - u / W, ?_⟩
        have d1 := Nat.div_add_mod u W; have d2 := Nat.div_add_mod v W
        rw [hm] at d1
        have := Nat.sub_add_cancel (Nat.mul_le_mul_left W (Nat.div_le_div_right (c := W) huv))
        rw [Nat.mul_sub_left_distrib]; exact Nat.sub_eq_of_eq_add (by linarith)
      exact le_antisymm huv (Nat.le_of_sub_eq_zero
        (Nat.eq_zero_of_dvd_of_lt hdvd (Nat.sub_lt_left_of_lt_add huv (by linarith))))
    rcases le_total x₁ x₂ with hle | hle
    · exact hclose x₁ x₂ hb₁ hlt₂ hle hmod_eq
    · exact (hclose x₂ x₁ hb₂ hlt₁ hle hmod_eq.symm).symm
  · intro r hr
    obtain ⟨hr_rng, hrcop, hrefl_cop⟩ := Finset.mem_filter.mp hr
    have hr_lt : r < W := Finset.mem_range.mp hr_rng
    set d := (r + W - b % W) % W
    have hd_lt : d < W := Nat.mod_lt _ hW
    set x := b + d
    have hx_mod : x % W = r := by
      have hb_lt : b % W < W := Nat.mod_lt b hW
      have hrew : b % W + (r + W - b % W) = r + 1 * W := by
        have := Nat.sub_add_cancel (by linarith : b % W ≤ r + W); linarith
      calc x % W = (b % W + d % W) % W := Nat.add_mod b d W
        _ = ((b % W) % W + (r + W - b % W) % W) % W := by
            dsimp only [d]; rw [Nat.mod_eq_of_lt hb_lt, Nat.mod_mod]
        _ = (b % W + (r + W - b % W)) % W := (Nat.add_mod (b % W) (r + W - b % W) W).symm
        _ = r := by rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    have hx_le : x ≤ 2 * M := (by dsimp only [x]; linarith : x ≤ b + W).trans hbW
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp only [x]; linarith,
      by dsimp only [x]; linarith⟩, (hcop_mod x).mpr (hx_mod ▸ hrcop), ?_⟩, hx_mod⟩
    exact (hcop_mod (2 * M - x)).mpr (by rw [reflect_sub_mod_eq hW hx_le, hx_mod]; exact hrefl_cop)

private theorem getLastD_append_singleton_local : ∀ (xs : List ℕ) (a d : ℕ),
    (xs ++ [a]).getLastD d = a
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: y :: ys, a, d => getLastD_append_singleton_local (y :: ys) a d

private theorem composite_coprime_gt_stageMaxPrime {s y : ℕ}
    (hs1 : 1 ≤ s) (hy2 : 2 ≤ y) (hnp : ¬ Nat.Prime y)
    (hcop : Nat.Coprime y (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s)) :
    FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageMaxPrime s < y := by
  rcases s with _ | _ | k
  · linarith
  · have hm1 : FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageMaxPrime 1 = 2 := rfl
    rw [hm1]; exact lt_of_le_of_ne hy2 fun h2 => hnp (h2 ▸ Nat.prime_two)
  · set prev := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList (k + 1)
    set W_prev := prev.prod
    set U_nonunit := (Topologies.ModularTopologies.unitResidueFinset W_prev).erase 1
    set p_next := if h : U_nonunit.Nonempty then U_nonunit.min' h else W_prev + 1
    have hmax_eq : FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageMaxPrime (k + 2) = p_next := by
      unfold FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageMaxPrime
      exact getLastD_append_singleton_local prev p_next 1
    have hprim_eq : FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial (k + 2) = W_prev * p_next := by
      unfold FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial
      change (prev ++ [p_next]).prod = W_prev * p_next; rw [List.prod_append, List.prod_singleton]
    rw [hmax_eq]; rw [hprim_eq] at hcop
    by_contra hle; have hy_le : y ≤ p_next := Nat.le_of_not_gt hle
    set d := y.minFac; have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
    have hd_sq : d * d ≤ y := by simpa [sq] using Nat.minFac_sq_le_self (by linarith : 0 < y) hnp
    have hd_lt_p : d < p_next := lt_of_lt_of_le (by nlinarith [hd_pr.two_le] : d < y) hy_le
    have hd_cop_prev : Nat.Coprime d W_prev := Nat.coprime_of_dvd' fun c _ hcd hcW =>
      hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans hcd (Nat.minFac_dvd y)) (dvd_mul_of_dvd_left hcW p_next)
    by_cases hne : U_nonunit.Nonempty
    · have hp_def : p_next = U_nonunit.min' hne := by simp only [p_next, hne, ↓reduceDIte]
      have hp_lt_W : p_next < W_prev := by
        rw [hp_def]; exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.min'_mem _ hne)).2).1
      have hd_in : d ∈ U_nonunit := Finset.mem_erase.mpr ⟨by linarith [hd_pr.two_le],
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hd_lt_p hp_lt_W), hd_cop_prev⟩⟩
      have hp_le_d : p_next ≤ d := hp_def ▸ Finset.min'_le U_nonunit d hd_in
      linarith
    · have hp_def : p_next = W_prev + 1 := by simp only [p_next, hne, ↓reduceDIte]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (hp_def ▸ hd_lt_p)) with hd_lt_W | hd_eq_W
      · exact hne ⟨d, Finset.mem_erase.mpr ⟨by linarith [hd_pr.two_le],
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt_W, hd_cop_prev⟩⟩⟩
      · rw [← hd_eq_W, Nat.coprime_self] at hd_cop_prev; linarith [hd_pr.two_le]

private theorem raw_complete_blocks_card {W M : ℕ} (hW : 1 ≤ W) (a : ℕ) : ∀ q : ℕ,
    a + q * W ≤ 2 * M →
    ((Finset.Ico a (a + q * W)).filter (fun x => Nat.Coprime x W ∧ Nat.Coprime (2 * M - x) W)).card =
      q * ((Finset.range W).filter (fun r => Nat.Coprime r W ∧
        Nat.Coprime (Topologies.ModularTopologies.modularReflect W (2 * M) r) W)).card
  | 0, _ => by simp
  | q + 1, hle => by
    have hsplit : Finset.Ico a (a + (q + 1) * W) =
        Finset.Ico a (a + q * W) ∪ Finset.Ico (a + q * W) (a + q * W + W) := by
      rw [show a + (q + 1) * W = a + q * W + W by ring]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a (q * W))
        (Nat.le_add_right (a + q * W) W)).symm
    have hdisj := Finset.Ico_disjoint_Ico_consecutive a (a + q * W) (a + q * W + W)
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      raw_complete_blocks_card hW a q (by nlinarith),
      raw_block_card_eq_fullBlockCard hW (by nlinarith)]
    ring

private theorem list_prod_pos : ∀ {L : List ℕ}, (∀ p ∈ L, 0 < p) → 0 < L.prod
  | [], _ => zero_lt_one
  | a :: _tl, h => Nat.mul_pos (h a List.mem_cons_self)
      (list_prod_pos fun p hp => h p (List.mem_cons_of_mem a hp))

theorem pairedWaveShear_placed_prefix_and_transduction
    {s A W M R lo hi r_s a len m c k : ℕ}
    (hs1 : 1 ≤ s) (hW : 1 ≤ W) (hWA : W ∣ A) (hM2 : 2 ≤ M) (hRM : R ≤ M)
    (ha2 : 2 ≤ a) (ha_len : a + len ≤ M + 1) (hm1 : 1 ≤ m) (hmA : m ∣ A) :
    let addr := mkPairedWaveShearAddress A W M R
    let (completeCnt, remCnt, rescueCnt) := placedWaveWindowBreakdown s M a len
    Topologies.ModularTopologies.qrDecode W addr.lowerQR = M - R ∧
    Topologies.ModularTopologies.qrDecode W addr.upperQR = M + R ∧
    addr.upperQR =
      Topologies.ModularTopologies.qrSubBorrow W
        (Topologies.ModularTopologies.qrEncode (2 * M) W) addr.lowerQR ∧
    (3 ≤ M - R → 6 * M - 9 ≤ (M - R) * (M + R) ∧ (M - R) * (M + R) ≤ M ^ 2) ∧
    (lo ≤ hi → r_s < W → progSlotCount W lo hi r_s = ((Finset.Icc lo hi).filter (fun x => x % W = r_s)).card) ∧
    completeCnt + remCnt + rescueCnt =
      ((Finset.Ico a (a + len)).filter (fun x =>
        FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s x ∧
        FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (2 * M - x))).card ∧
    Topologies.ModularTopologies.qrEncode (k * (A + c)) m = (k * (A / m) + (k * c) / m, (k * c) % m) := by
  have _ := hWA; have _ := hM2
  have hRM_sub := Nat.sub_add_cancel hRM
  dsimp only [mkPairedWaveShearAddress, placedWaveWindowBreakdown]
  refine ⟨Topologies.ModularTopologies.qrDecode_qrEncode _ _,
    Topologies.ModularTopologies.qrDecode_qrEncode _ _, ?_, ?_, ?_, ?_, ?_⟩
  · have h2M_sub : 2 * M - (M - R) = M + R := Nat.sub_eq_of_eq_add (by linarith)
    have hbor := LimitsAndBounds.CompositeKnowledgeRules.signature_complement_qr_with_borrow
      (E := 2 * M) (L := M - R) (d := W) hW (Nat.sub_le M R |>.trans (by linarith))
    rw [h2M_sub] at hbor; exact Prod.ext hbor.1 hbor.2
  · intro hMR3
    have hsec : (M - R) * (M + R) + R ^ 2 = M ^ 2 := by
      have h1 : M + R = (M - R) + 2 * R := by linarith
      calc (M - R) * (M + R) + R ^ 2
          = (M - R) * ((M - R) + 2 * R) + R ^ 2 := by rw [h1]
        _ = ((M - R) + R) ^ 2 := by ring
        _ = M ^ 2 := by rw [hRM_sub]
    refine ⟨?_, le_self_add.trans hsec.le⟩
    have hs1_eq : (M - R - 3) + 3 = M - R := Nat.sub_add_cancel hMR3
    have hs2_eq : (M + R - 3) + 3 = M + R := Nat.sub_add_cancel (by linarith)
    have hring : (M - R) * (M + R) + 9 = (M - R - 3) * (M + R - 3) + 6 * M := by
      calc (M - R) * (M + R) + 9
          = ((M - R - 3) + 3) * ((M + R - 3) + 3) + 9 := by rw [hs1_eq, hs2_eq]
        _ = (M - R - 3) * (M + R - 3) + 3 * (((M - R - 3) + 3) + ((M + R - 3) + 3)) := by ring
        _ = (M - R - 3) * (M + R - 3) + 3 * ((M - R) + (M + R)) := by rw [hs1_eq, hs2_eq]
        _ = (M - R - 3) * (M + R - 3) + 6 * M := by rw [show (M - R) + (M + R) = 2 * M by linarith]; ring
    exact Nat.sub_le_of_le_add (by linarith [Nat.zero_le ((M - R - 3) * (M + R - 3))])
  · intro hlo_hi hrs_lt
    unfold progSlotCount
    simp only [hlo_hi, hrs_lt, hW, and_self, ↓reduceIte]
    have hdisj : Disjoint (Finset.range lo) (Finset.Icc lo hi) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        not_le_of_gt (Finset.mem_range.mp hx1) (Finset.mem_Icc.mp hx2).1
    have hunion : Finset.range lo ∪ Finset.Icc lo hi = Finset.range (hi + 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun h => h.elim (fun hlt => by linarith) (fun ⟨_, hle⟩ => Nat.lt_succ_of_le hle),
        fun hlt => (lt_or_ge x lo).elim Or.inl (fun hge => Or.inr ⟨hge, Nat.le_of_lt_succ hlt⟩)⟩
    have hcard_add : ((Finset.range lo).filter (fun x => x % W = r_s)).card +
        ((Finset.Icc lo hi).filter (fun x => x % W = r_s)).card =
        ((Finset.range (hi + 1)).filter (fun x => x % W = r_s)).card := by
      rw [← hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    rw [prefix_mod_slot_card lo hW hrs_lt, prefix_mod_slot_card (hi + 1) hW hrs_lt] at hcard_add
    have htop : hi + 1 + W - 1 - r_s = hi + W - r_s := by
      rw [add_right_comm hi 1 W, Nat.add_sub_cancel]
    rw [htop] at hcard_add
    exact (Nat.eq_sub_of_add_eq' hcard_add).symm
  · set W_s := FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial s
    set rawAllowed := fun x : ℕ => Nat.Coprime x W_s ∧ Nat.Coprime (2 * M - x) W_s
    set properAllowed := fun x : ℕ =>
      FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s x ∧
      FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (2 * M - x)
    have hW_s_pos : 1 ≤ W_s := by
      have hpr_all := (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
        (n := 2) hs1).1
      unfold W_s FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial
      exact Nat.succ_le_of_lt (list_prod_pos fun p hp => (hpr_all p hp).pos)
    have hraw_imp_prop : ∀ x ∈ Finset.Ico a (a + len), rawAllowed x → properAllowed x := by
      intro x hx ⟨hc1, hc2⟩
      obtain ⟨hax, hxl⟩ := Finset.mem_Ico.mp hx
      have hx2 : 2 ≤ x := ha2.trans hax
      have hxM : x ≤ M := Nat.le_of_lt_succ (lt_of_lt_of_le hxl ha_len)
      have hy2 : 2 ≤ 2 * M - x := Nat.le_sub_of_add_le (by linarith)
      have himp : ∀ y : ℕ, 2 ≤ y → Nat.Coprime y W_s →
          FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s y := by
        intro y hy2_in hy_cop
        by_cases hy_pr : Nat.Prime y
        · exact (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
            hs1).2.2.1 hy_pr
        · exact Or.inr ⟨composite_coprime_gt_stageMaxPrime hs1 hy2_in hy_pr hy_cop, hy_cop⟩
      exact ⟨himp x hx2 hc1, himp (2 * M - x) hy2 hc2⟩
    have hprop_split : ((Finset.Ico a (a + len)).filter properAllowed).card =
        ((Finset.Ico a (a + len)).filter rawAllowed).card +
          ((Finset.Ico a (a + len)).filter (fun x => properAllowed x ∧ ¬ rawAllowed x)).card := by
      have hdisj : Disjoint ((Finset.Ico a (a + len)).filter rawAllowed)
          ((Finset.Ico a (a + len)).filter (fun x => properAllowed x ∧ ¬ rawAllowed x)) :=
        Finset.disjoint_filter.mpr fun _ _ hr ⟨_, hnr⟩ => hnr hr
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ⟨hx, hp⟩ => (em (rawAllowed x)).elim (fun hr => Or.inl ⟨hx, hr⟩) (fun hnr => Or.inr ⟨hx, hp, hnr⟩),
        fun h => h.elim (fun ⟨hx, hr⟩ => ⟨hx, hraw_imp_prop x hx hr⟩) (fun ⟨hx, hp, _⟩ => ⟨hx, hp⟩)⟩
    have hq_le : (Topologies.ModularTopologies.qrEncode len W_s).1 * W_s ≤ len := by
      unfold Topologies.ModularTopologies.qrEncode; dsimp only
      rw [mul_comm]; exact Nat.mul_div_le len W_s
    have hraw_split : ((Finset.Ico a (a + len)).filter rawAllowed).card =
        (Topologies.ModularTopologies.qrEncode len W_s).1 *
          ((Finset.range W_s).filter (fun r => Nat.Coprime r W_s ∧
            Nat.Coprime (Topologies.ModularTopologies.modularReflect W_s (2 * M) r) W_s)).card +
        ((Finset.Ico (a + (Topologies.ModularTopologies.qrEncode len W_s).1 * W_s) (a + len)).filter rawAllowed).card := by
      have hico_u : Finset.Ico a (a + len) =
          Finset.Ico a (a + (Topologies.ModularTopologies.qrEncode len W_s).1 * W_s) ∪
            Finset.Ico (a + (Topologies.ModularTopologies.qrEncode len W_s).1 * W_s) (a + len) :=
        (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a _) (Nat.add_le_add_left hq_le a)).symm
      have hdisj := Finset.Ico_disjoint_Ico_consecutive a
        (a + (Topologies.ModularTopologies.qrEncode len W_s).1 * W_s) (a + len)
      rw [hico_u, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        raw_complete_blocks_card hW_s_pos a (Topologies.ModularTopologies.qrEncode len W_s).1 (by linarith)]
    rw [hprop_split, hraw_split, add_assoc]
  · unfold Topologies.ModularTopologies.qrEncode
    have hA_eq : m * (A / m) = A := Nat.mul_div_cancel' hmA
    have hrew : k * (A + c) = k * c + (k * (A / m)) * m := by
      calc k * (A + c) = k * (m * (A / m) + c) := by rw [hA_eq]
        _ = k * c + (k * (A / m)) * m := by ring
    rw [hrew, Nat.add_mul_div_right _ _ hm1, Nat.add_mul_mod_self_right]
    exact Prod.ext (add_comm _ _) rfl

private theorem prod_primes_coprime_of_disjoint {S₁ S₂ : Finset ℕ}
    (h1 : ∀ q ∈ S₁, Nat.Prime q) (h2 : ∀ q ∈ S₂, Nat.Prime q)
    (hdisj : Disjoint S₁ S₂) :
    Nat.Coprime (∏ q ∈ S₁, q) (∏ q ∈ S₂, q) := by
  induction S₁ using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have ha_pr : Nat.Prime a := h1 a (Finset.mem_cons_self a s)
    have ha_not_S2 : a ∉ S₂ := fun hm =>
      Finset.disjoint_left.mp hdisj (Finset.mem_cons_self a s) hm
    have hcop_a : Nat.Coprime a (∏ q ∈ S₂, q) := by
      rw [ha_pr.coprime_iff_not_dvd]; intro hdvd
      have hdvd_pow : a ∣ ∏ q ∈ S₂, q ^ 1 := by simpa using hdvd
      exact ha_not_S2 (prime_dvd_finset_prod_pow ha_pr h2 hdvd_pow)
    exact hcop_a.mul_left (ih (fun q hq => h1 q (Finset.mem_cons_of_mem hq))
      (Finset.disjoint_of_subset_left (fun _ hq => Finset.mem_cons_of_mem hq) hdisj))

private theorem prod_primes_dvd_of_all_dvd {S : Finset ℕ} {E : ℕ}
    (hpr : ∀ q ∈ S, Nat.Prime q) (hdvd : ∀ q ∈ S, q ∣ E) :
    (∏ q ∈ S, q) ∣ E := by
  induction S using Finset.cons_induction with
  | empty => exact one_dvd E
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have ha_pr : Nat.Prime a := hpr a (Finset.mem_cons_self a s)
    have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hpr q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      rw [ha_pr.coprime_iff_not_dvd]; intro hd
      have hd1 : a ∣ ∏ q ∈ s, q ^ 1 := by simpa using hd
      exact has (prime_dvd_finset_prod_pow ha_pr hs_pr hd1)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_cons_self a s))
      (ih hs_pr (fun q hq => hdvd q (Finset.mem_cons_of_mem hq)))

theorem noncoprime_wave_clock_discrepancy_and_splitEndpoint_crt
    {A_anc W m c E a : ℕ} (T : Finset ℕ) (Q_prev A_prev S_prev S_j L q_j ν_j : ℤ)
    (hm1 : 1 ≤ m) (haE : a ≤ E)
    (hT_primes : ∀ q ∈ T, Nat.Prime q ∧ (q ∣ a ∨ q ∣ (E - a))) :
    let alloc : SplitEndpointOwnerAllocation E a T := {}
    let u := ∏ q ∈ (alloc.L_T ∪ alloc.C_T), q
    let v := ∏ q ∈ (alloc.R_T ∪ alloc.C_T), q
    let P_T := ∏ q ∈ T, q
    let R_ET := ∏ q ∈ alloc.C_T, q
    ((∃ j : ℕ, (Topologies.ModularTopologies.qrEncode (A_anc + j * W) m).2 = c % m) ↔
      Nat.gcd W m ∣ (c % m + m - A_anc % m)) ∧
    ((q_j * Q_prev) * S_j - L * ((q_j - ν_j) * A_prev) =
      (q_j - ν_j) * (Q_prev * S_prev - L * A_prev) + Q_prev * (ν_j * S_prev - q_j * (S_prev - S_j))) ∧
    alloc.C_T = T.filter (fun q => q ∣ E) ∧
    alloc.L_T.card + alloc.R_T.card + alloc.C_T.card = T.card ∧
    Nat.gcd u v = R_ET ∧ R_ET ∣ E ∧ Nat.lcm u v = P_T ∧ u * v = P_T * R_ET := by
  dsimp only
  set alloc : SplitEndpointOwnerAllocation E a T := {}
  have hclock : (∃ j : ℕ, (Topologies.ModularTopologies.qrEncode (A_anc + j * W) m).2 = c % m) ↔
      Nat.gcd W m ∣ (c % m + m - A_anc % m) := by
    unfold Topologies.ModularTopologies.qrEncode; dsimp only
    set g := Nat.gcd W m
    have hgW : g ∣ W := Nat.gcd_dvd_left W m
    have hgm : g ∣ m := Nat.gcd_dvd_right W m
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgm hm1
    have hAm_lt : A_anc % m < m := Nat.mod_lt A_anc hm1
    have hcm_nn : 0 ≤ c % m := Nat.zero_le _
    have hsub_eq : (c % m + m - A_anc % m) + A_anc % m = c % m + m :=
      Nat.sub_add_cancel (by linarith)
    constructor
    · rintro ⟨j, hj⟩
      have hmod_g : (A_anc + j * W) % g = c % g := by
        have := congrArg (· % g) hj
        rwa [Nat.mod_mod_of_dvd _ hgm, Nat.mod_mod_of_dvd _ hgm] at this
      obtain ⟨w₀, hw₀⟩ := hgW
      have hAg : (A_anc + j * W) % g = A_anc % g := by
        rw [hw₀, show j * (g * w₀) = (j * w₀) * g by ring, Nat.add_mul_mod_self_right]
      have hAc_g : A_anc % g = c % g := hAg.symm.trans hmod_g
      rw [Nat.dvd_iff_mod_eq_zero]
      have hm_g : m % g = 0 := Nat.mod_eq_zero_of_dvd hgm
      have hcon := congrArg (· % g) hsub_eq
      rw [Nat.add_mod, Nat.mod_mod_of_dvd A_anc hgm, hAc_g,
        Nat.add_mod (c % m) m, hm_g, add_zero, Nat.mod_mod, Nat.mod_mod_of_dvd c hgm] at hcon
      set dg := (c % m + m - A_anc % m) % g
      have hdg_lt : dg < g := Nat.mod_lt _ hg_pos
      have hcg_lt : c % g < g := Nat.mod_lt _ hg_pos
      have hcg_nn : 0 ≤ c % g := Nat.zero_le _
      rcases lt_or_ge (dg + c % g) g with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hcon; linarith
      · exfalso
        have hdm := Nat.div_add_mod (dg + c % g) g
        have hdiv1 : (dg + c % g) / g = 1 := by
          apply le_antisymm _ (Nat.div_pos hge hg_pos)
          by_contra hgt1
          have hge2 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1)
          have hle_s := Nat.mul_div_le (dg + c % g) g
          have hmul2 := Nat.mul_le_mul_left g hge2
          linarith
        rw [hdiv1, mul_one, hcon] at hdm; linarith
    · rintro ⟨t, hdt⟩
      set a_bez := Nat.gcdA W m
      set b_bez := Nat.gcdB W m
      have hbez : (g : ℤ) = (W : ℤ) * a_bez + (m : ℤ) * b_bez := Nat.gcd_eq_gcd_ab W m
      have hm_posZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm1
      set jZ := ((t : ℤ) * a_bez) % (m : ℤ)
      have hjZ_nn : 0 ≤ jZ := Int.emod_nonneg _ (by linarith)
      set j := jZ.toNat
      have hj_cast : (j : ℤ) = jZ := Int.toNat_of_nonneg hjZ_nn
      refine ⟨j, ?_⟩
      apply Nat.cast_injective (R := ℤ)
      rw [Int.natCast_emod, Int.natCast_emod]; push_cast
      change (A_anc : ℤ) + (j : ℤ) * (W : ℤ) ≡ (c : ℤ) [ZMOD (m : ℤ)]
      rw [hj_cast]
      have hstep1 : (A_anc : ℤ) + jZ * (W : ℤ) ≡ (A_anc : ℤ) + ((t : ℤ) * a_bez) * (W : ℤ) [ZMOD (m : ℤ)] :=
        ((Int.mod_modEq ((t : ℤ) * a_bez) (m : ℤ)).mul_right (W : ℤ)).add_left (A_anc : ℤ)
      have htg_eq : (t : ℤ) * (g : ℤ) = ((c % m + m - A_anc % m : ℕ) : ℤ) := by rw [hdt]; push_cast; ring
      have hsubZ : ((c % m + m - A_anc % m : ℕ) : ℤ) + ((A_anc % m : ℕ) : ℤ) =
          ((c % m : ℕ) : ℤ) + (m : ℤ) := by exact_mod_cast hsub_eq
      have hA_dm : (m : ℤ) * ((A_anc / m : ℕ) : ℤ) + ((A_anc % m : ℕ) : ℤ) = (A_anc : ℤ) := by
        exact_mod_cast Nat.div_add_mod A_anc m
      have hc_dm : (m : ℤ) * ((c / m : ℕ) : ℤ) + ((c % m : ℕ) : ℤ) = (c : ℤ) := by
        exact_mod_cast Nat.div_add_mod c m
      have hdvd_diff : (m : ℤ) ∣ ((A_anc : ℤ) + ((t : ℤ) * a_bez) * (W : ℤ)) - (c : ℤ) := by
        refine ⟨((A_anc / m : ℕ) : ℤ) + 1 - ((c / m : ℕ) : ℤ) - (t : ℤ) * b_bez, ?_⟩
        linear_combination -hA_dm + hc_dm + hsubZ + htg_eq - (t : ℤ) * hbez
      have h0 : ((A_anc : ℤ) + ((t : ℤ) * a_bez) * (W : ℤ)) - (c : ℤ) ≡ 0 [ZMOD (m : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr hdvd_diff
      exact hstep1.trans (by simpa using h0.add_right (c : ℤ))
  have hsum_a : a + (E - a) = E := Nat.add_sub_of_le haE
  have hCT_eq : alloc.C_T = T.filter (fun q => q ∣ E) := by
    ext q; simp only [alloc, Finset.mem_filter]
    refine ⟨fun ⟨hqT, hqa, hqEa⟩ => ⟨hqT, hsum_a ▸ dvd_add hqa hqEa⟩, fun ⟨hqT, hqE⟩ => ⟨hqT, ?_⟩⟩
    rcases (hT_primes q hqT).2 with hqa | hqEa
    · exact ⟨hqa, (Nat.dvd_add_right hqa).mp (hsum_a.symm ▸ hqE)⟩
    · exact ⟨(Nat.dvd_add_left hqEa).mp (hsum_a.symm ▸ hqE), hqEa⟩
  have hd_LR : Disjoint alloc.L_T alloc.R_T := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
  have hd_LC : Disjoint alloc.L_T alloc.C_T := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
  have hd_RC : Disjoint alloc.R_T alloc.C_T := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
  have hu_LRC : alloc.L_T ∪ alloc.R_T ∪ alloc.C_T = T := by
    ext q; simp only [alloc, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim (fun h' => h'.elim And.left And.left) And.left, fun hqT => ?_⟩
    rcases (hT_primes q hqT).2 with hqa | hqEa
    · exact (em (q ∣ E - a)).elim (fun h2 => Or.inr ⟨hqT, hqa, h2⟩) (fun h2 => Or.inl (Or.inl ⟨hqT, hqa, h2⟩))
    · exact (em (q ∣ a)).elim (fun h1 => Or.inr ⟨hqT, h1, hqEa⟩) (fun h1 => Or.inl (Or.inr ⟨hqT, h1, hqEa⟩))
  have hcard_T : alloc.L_T.card + alloc.R_T.card + alloc.C_T.card = T.card := by
    rw [← Finset.card_union_of_disjoint hd_LR,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_LC, hd_RC⟩), hu_LRC]
  set pL := ∏ q ∈ alloc.L_T, q
  set pR := ∏ q ∈ alloc.R_T, q
  set R_ET := ∏ q ∈ alloc.C_T, q
  have hu_prod : (∏ q ∈ alloc.L_T ∪ alloc.C_T, q) = pL * R_ET := Finset.prod_union hd_LC
  have hv_prod : (∏ q ∈ alloc.R_T ∪ alloc.C_T, q) = pR * R_ET := Finset.prod_union hd_RC
  have hPT_prod : (∏ q ∈ T, q) = pL * pR * R_ET := by
    rw [← hu_LRC, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd_LC, hd_RC⟩),
      Finset.prod_union hd_LR]
  have hcop_LR : Nat.Coprime pL pR :=
    prod_primes_coprime_of_disjoint
      (fun q hq => (hT_primes q (Finset.mem_of_mem_filter q hq)).1)
      (fun q hq => (hT_primes q (Finset.mem_of_mem_filter q hq)).1) hd_LR
  have hgcd_uv : Nat.gcd (pL * R_ET) (pR * R_ET) = R_ET := by
    rw [Nat.gcd_mul_right, hcop_LR.gcd_eq_one, one_mul]
  have hRET_pos : 0 < R_ET :=
    Finset.prod_pos fun q hq => (hT_primes q (Finset.mem_of_mem_filter q hq)).1.pos
  have hRET_dvd_E : R_ET ∣ E := by
    dsimp only [R_ET]; rw [hCT_eq]
    exact prod_primes_dvd_of_all_dvd
      (fun q hq => (hT_primes q (Finset.mem_of_mem_filter q hq)).1)
      (fun _ hq => (Finset.mem_filter.mp hq).2)
  have huv_mul : (pL * R_ET) * (pR * R_ET) = (pL * pR * R_ET) * R_ET := by ring
  have hlcm_uv : Nat.lcm (pL * R_ET) (pR * R_ET) = pL * pR * R_ET := by
    have hgl := Nat.gcd_mul_lcm (pL * R_ET) (pR * R_ET)
    rw [hgcd_uv, huv_mul, mul_comm (pL * pR * R_ET) R_ET] at hgl
    exact mul_left_cancel₀ (by linarith : R_ET ≠ 0) hgl
  rw [hu_prod, hv_prod, hPT_prod]
  exact ⟨hclock, by ring, hCT_eq, hcard_T, hgcd_uv, hRET_dvd_E, hlcm_uv, huv_mul⟩

theorem bilateralFTDMPairCarrier_quotientShear_and_address_sound
    {A W M m : ℕ} (hA : 1 ≤ A) (hW : 0 < W) (hM : 2 ≤ M)
    (R_s : Finset ℕ) (hR : ∀ r ∈ R_s, r ≤ M - 2) :
    let C := buildBilateralFTDMPairCarrier A W M hW R_s
    quotientShearUpperFiber M R_s m =
      R_s.filter (fun r => (C.hiSample r).species14 ≠ .P_A ∧ (C.hiSample r).gpfCofactor = m) ∧
    (∀ r ∈ R_s,
      A * (C.loSample r).waveQuot + (C.loSample r).waveSlot = M - r ∧
      A * (C.hiSample r).waveQuot + (C.hiSample r).waveSlot = M + r ∧
      Topologies.ModularTopologies.qrDecode W (C.waveShearAddr r).lowerQR = M - r ∧
      Topologies.ModularTopologies.qrDecode W (C.waveShearAddr r).upperQR = M + r ∧
      W * (C.tdmSlot r).Qref + (C.tdmSlot r).rref = M + r) := by
  dsimp only [buildBilateralFTDMPairCarrier, FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet]
  refine ⟨?_, ?_⟩
  · unfold quotientShearUpperFiber; refine Finset.filter_congr fun r _ => ?_
    have hMr2 : 2 ≤ M + r := by linarith
    have hsnd := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound hA hMr2
    have hpa_iff : (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A (M + r)).species14 = .P_A ↔
        Nat.Prime (M + r) := hsnd.2.2.2.2.2.2.2.2.2.1.1
    have hgpf_eq : (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A (M + r)).gpfCofactor =
        quotientShearCofactor (M + r) := rfl
    rw [hgpf_eq]; unfold LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite
    change (2 ≤ M + r ∧ ¬ Nat.Prime (M + r)) ∧ _ ↔ _; rw [← hpa_iff]
    exact ⟨fun ⟨⟨_, hne⟩, hm⟩ => ⟨hne, hm⟩, fun ⟨hne, hm⟩ => ⟨⟨hMr2, hne⟩, hm⟩⟩
  · intro r hr
    have hr_le : r ≤ M - 2 := hR r hr; have hM2_s : M - 2 + 2 = M := Nat.sub_add_cancel hM
    have hlo_snd := (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
      hA (Nat.le_sub_of_add_le (by linarith) : 2 ≤ M - r)).1
    have hhi_snd := (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
      hA (by linarith : 2 ≤ M + r)).1
    have h2M_sub : 2 * M - (M - r) = M + r :=
      Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel (by linarith : r ≤ M); linarith)
    exact ⟨hlo_snd, hhi_snd, Topologies.ModularTopologies.qrDecode_qrEncode _ _,
      Topologies.ModularTopologies.qrDecode_qrEncode _ _,
      (FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor.mkBurauDepthTimeSlot W M (M - r) hW).h_reflected.trans
        h2M_sub⟩

theorem gpfMaxSupport_eq_gpfOf (n : ℕ) :
    gpfMaxSupport n = LimitsAndBounds.GPFownershipRules.gpfOf n := rfl

end

end ExactFlickerTheorem.Operations.OMC.QuotientWaveShearCRT
