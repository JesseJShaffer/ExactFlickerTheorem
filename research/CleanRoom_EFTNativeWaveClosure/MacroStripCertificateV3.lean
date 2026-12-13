module

public import AllLaneCofactorCapacity
public import Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonSingletonMacroStripAndPrefixSufficiencyBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

def macroEarlierProjection (I : Finset ℕ) (hit : ℕ → Finset ℕ) (i : ℕ) : Finset ℕ :=
  (I.filter (fun a => a < i)).biUnion hit

def macroFirstProjection (I : Finset ℕ) (hit : ℕ → Finset ℕ) (i : ℕ) : Finset ℕ :=
  hit i \ macroEarlierProjection I hit i

def macroRepeatProjection (I : Finset ℕ) (hit : ℕ → Finset ℕ) (i : ℕ) : Finset ℕ :=
  hit i ∩ macroEarlierProjection I hit i

/-- The first physical appearance partitions the projected strike union.
A row occurring in three source blocks has one first and two additional appearances. -/
theorem macro_first_projection_partition (I : Finset ℕ) (hit : ℕ → Finset ℕ) :
    I.biUnion (macroFirstProjection I hit) = I.biUnion hit ∧
      Set.PairwiseDisjoint (I : Set ℕ) (macroFirstProjection I hit) := by
  have hleft : ∀ i, macroFirstProjection I hit i ⊆ hit i := fun _ => Finset.sdiff_subset
  constructor
  · apply Finset.Subset.antisymm
    · exact Finset.biUnion_subset.mpr (fun i hi x hx => Finset.mem_biUnion.mpr ⟨i, hi, hleft i hx⟩)
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      let J := I.filter (fun j => x ∈ hit j)
      have hJ : J.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
      let j := J.min' hJ
      obtain ⟨hjI, hxj⟩ := Finset.mem_filter.mp (Finset.min'_mem J hJ)
      refine Finset.mem_biUnion.mpr ⟨j, hjI, Finset.mem_sdiff.mpr ⟨hxj, ?_⟩⟩
      intro hprevious
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hprevious
      obtain ⟨haI, haj⟩ := Finset.mem_filter.mp ha
      exact (Nat.not_lt_of_ge (Finset.min'_le J a (Finset.mem_filter.mpr ⟨haI, hxa⟩))) haj
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hxi, hnxi⟩ := Finset.mem_sdiff.mp hxi
    obtain ⟨hxj, hnxj⟩ := Finset.mem_sdiff.mp hxj
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hnxj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨by assumption, hij⟩, hxi⟩)
    · exact hnxi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨by assumption, hji⟩, hxj⟩)

/-- Addition form of the collision ledger, with the credit on the same
projected incidence used for the cap. -/
theorem macro_repeat_ledger (I : Finset ℕ) (hit : ℕ → Finset ℕ) :
    (I.biUnion hit).card + (∑ i ∈ I, (macroRepeatProjection I hit i).card) =
      ∑ i ∈ I, (hit i).card := by
  obtain ⟨heq, hdisj⟩ := macro_first_projection_partition I hit
  rw [← heq, Finset.card_biUnion hdisj, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let O := macroRepeatProjection I hit i
  have hO : O ⊆ hit i := Finset.inter_subset_left
  have hfirst : hit i \ O = macroFirstProjection I hit i := by
    ext x
    simp [O, macroRepeatProjection, macroFirstProjection]
  simpa only [Finset.sdiff_empty, Finset.empty_union, hfirst] using
    conditional_residual_card_add (hit i) ∅ O hO

/-- V3 stores a cover and cap on projected physical addresses. Each
credit marks a retained row that is also retained by an earlier block. -/
structure MacroStripCertificateV3 (R I : Finset ℕ) (hit : ℕ → Finset ℕ)
    (cap : ℕ → ℕ) (credit : ℕ → Finset ℕ) : Prop where
  covers : R.filter (fun x => ¬ x.Prime) ⊆ I.biUnion hit
  cap_valid : ∀ i ∈ I, (hit i).card ≤ cap i
  credit_valid : ∀ i ∈ I, credit i ⊆ macroRepeatProjection I hit i

theorem MacroStripCertificateV3.prime_floor_add {R I : Finset ℕ} {hit : ℕ → Finset ℕ}
    {cap : ℕ → ℕ} {credit : ℕ → Finset ℕ} (C : MacroStripCertificateV3 R I hit cap credit) :
    R.card + (∑ i ∈ I, (credit i).card) ≤ (R.filter Nat.Prime).card + (∑ i ∈ I, cap i) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := R) (p := Nat.Prime)
  have hcover := Finset.card_le_card C.covers
  have hcap : (∑ i ∈ I, (hit i).card) ≤ ∑ i ∈ I, cap i := Finset.sum_le_sum C.cap_valid
  have hcredit : (∑ i ∈ I, (credit i).card) ≤ ∑ i ∈ I, (macroRepeatProjection I hit i).card :=
    Finset.sum_le_sum (fun i hi => Finset.card_le_card (C.credit_valid i hi))
  rw [← macro_repeat_ledger I hit] at hcap
  linarith

theorem MacroStripCertificateV3.prime_floor {R I : Finset ℕ} {hit : ℕ → Finset ℕ}
    {cap : ℕ → ℕ} {credit : ℕ → Finset ℕ} (C : MacroStripCertificateV3 R I hit cap credit) :
    R.card - ((∑ i ∈ I, cap i) - ∑ i ∈ I, (credit i).card) ≤ (R.filter Nat.Prime).card := by
  have h := C.prime_floor_add
  have hsub : (∑ i ∈ I, (credit i).card) ≤ ∑ i ∈ I, cap i :=
    Finset.sum_le_sum (fun i hi => (Finset.card_le_card ((C.credit_valid i hi).trans
      Finset.inter_subset_left)).trans (C.cap_valid i hi))
  have he := Nat.sub_add_cancel hsub
  apply Nat.sub_le_of_le_add
  linarith

theorem MacroStripCertificateV3.prime_at_strict_margin {R I : Finset ℕ} {hit : ℕ → Finset ℕ}
    {cap : ℕ → ℕ} {credit : ℕ → Finset ℕ} (C : MacroStripCertificateV3 R I hit cap credit)
    (hstrict : (∑ i ∈ I, cap i) < R.card + ∑ i ∈ I, (credit i).card) :
    ∃ p ∈ R, p.Prime := by
  have h := C.prime_floor_add
  have hpos : 0 < (R.filter Nat.Prime).card := by linarith
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

/-- Harden V3's caps on a fixed projected carrier. A new projection
after a cap change requires credits certified on that projection. -/
theorem MacroStripCertificateV3.harden_caps {R I : Finset ℕ} {hit : ℕ → Finset ℕ}
    {cap C_sp C_cof C_ph C_ov C_ch : ℕ → ℕ} {credit : ℕ → Finset ℕ}
    (C : MacroStripCertificateV3 R I hit cap credit)
    (h_sp : ∀ i ∈ I, (hit i).card ≤ C_sp i) (h_cof : ∀ i ∈ I, (hit i).card ≤ C_cof i)
    (h_ph : ∀ i ∈ I, (hit i).card ≤ C_ph i) (h_ov : ∀ i ∈ I, (hit i).card ≤ C_ov i)
    (h_ch : ∀ i ∈ I, (hit i).card ≤ C_ch i) :
    MacroStripCertificateV3 R I hit (hardenedBlockCap cap C_sp C_cof C_ph C_ov C_ch) credit :=
  ⟨C.covers, fun i hi => le_min (C.cap_valid i hi) (le_min (h_sp i hi) (le_min (h_cof i hi)
    (le_min (h_ph i hi) (le_min (h_ov i hi) (h_ch i hi))))), C.credit_valid⟩

/-- The existing V2 producer embeds by projecting its physical pairs.
Its exact shear and evaluator trace remain available through V2. -/
theorem macro_strip_v3_from_v2 {a U q0 cutoff : ℕ} {τ σ : Type} {I : Finset ℕ}
    {B : ℕ → Finset (ℕ × ℕ)} {cap : ℕ → ℕ} {R : Finset ℕ}
    {pre : ℕ → Finset ℕ} {pred : ℕ → ℕ → Prop} {A : ℕ}
    {elem : ℕ × ℕ → WaveShearTuple} {inp : ℕ → σ} {tr : ℕ → τ}
    {eval : σ → τ → Finset (ℕ × ℕ)} {ops : τ → ℕ} {work naive : ℕ}
    (C : MacroStripCertificateV2 a U q0 cutoff I B cap R pre pred A elem inp tr eval ops work naive)
    (credit : ℕ → Finset ℕ)
    (hcredit : ∀ i ∈ I, credit i ⊆ macroRepeatProjection I (fun j => (B j).image (fun z => z.1 * z.2)) i) :
    MacroStripCertificateV3 R I (fun j => (B j).image (fun z => z.1 * z.2)) cap credit := by
  refine ⟨?_, fun i hi => Finset.card_image_le.trans (C.hBase.2.2.2 i hi), hcredit⟩
  intro x hx
  have hpair := (macroStripCertificate_composite_injection C.toV1).2.1 x hx
  obtain ⟨i, hi, hmem⟩ := Finset.mem_biUnion.mp hpair
  refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨_, hmem, ?_⟩⟩
  exact Nat.mul_div_cancel' (Nat.minFac_dvd x)

/-- The screened Tail 4 producer covers the full physical wave carrier.
Tail 8 may refund any certified subset of repeated, still retained rows. -/
theorem macro_strip_v3_of_screened_cofactors {W q K L U : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hhead : ∀ p : ℕ, p.Prime → p < q → p ∣ W)
    (credit : ℕ → Finset ℕ)
    (hc : ∀ i ∈ waveCofactorSources W q U, credit i ⊆ macroRepeatProjection
      (waveCofactorSources W q U) (waveCofactorProjectedRows W K L U) i) :
    MacroStripCertificateV3 (waveCofactorCarrier W L U) (waveCofactorSources W q U)
      (waveCofactorProjectedRows W K L U) (fun p => (waveCofactorCell W K L U p).card) credit :=
  ⟨wave_cofactor_covers_composites hW hL hhead,
    fun p _ => Finset.card_image_le.trans_eq (wave_cofactor_pair_card W K L U p), hc⟩

/-- Charge a collision between two retained sources only when the first
owner is above the predecessor screen. This is the credit still present
after Tail 4, including when the same address has several extra sources. -/
theorem macro_screened_repeat_iff {W q K L U p x : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hhead : ∀ r : ℕ, r.Prime → r < q → r ∣ W)
    (hp : p ∈ waveCofactorSources W q U) :
    x ∈ macroRepeatProjection (waveCofactorSources W q U) (waveCofactorProjectedRows W K L U) p ↔
      x ∈ waveCofactorCarrier W L U ∧ K < x.minFac ∧
        p ∈ nativeProperShadowSources x ∧ x.minFac < p := by
  constructor
  · intro h
    obtain ⟨hcur, hprior⟩ := Finset.mem_inter.mp h
    obtain ⟨hx, hpf, hadm⟩ := (wave_cofactor_projected_row_iff hW hL hp).mp hcur
    obtain ⟨s, hmem, hpre⟩ := Finset.mem_biUnion.mp hprior
    obtain ⟨hs, hsp⟩ := Finset.mem_filter.mp hmem
    have hsf := ((wave_cofactor_projected_row_iff hW hL hs).mp hpre).2.1
    have hx1 : 1 ≤ x := (by norm_num : 1 ≤ 2).trans
      (hL.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1)
    have hsd := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mp
      (Finset.mem_filter.mp hsf).1
    have hlt := (Nat.minFac_le_of_dvd hsd.1.two_le hsd.2).trans_lt hsp
    exact ⟨hx, hadm.resolve_left hlt.ne.symm, hpf, hlt⟩
  · rintro ⟨hx, hK, hpf, hlt⟩
    have h2 := hL.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have h1 : 1 ≤ x := (by norm_num : 1 ≤ 2).trans h2
    have hcomp : ¬ x.Prime := by
      intro hprime
      have hm := (shadowMMinus_eq_zero_iff_prime h2 le_rfl).mpr hprime
      rw [native_shadow_multiplicity_eq_full_profile x h1] at hm
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨p, hpf⟩)) hm
    obtain ⟨hfirst, hrow⟩ := wave_first_owner_in_projection (K := K) hW hL hhead
      (Finset.mem_filter.mpr ⟨hx, hcomp⟩)
    exact Finset.mem_inter.mpr ⟨(wave_cofactor_projected_row_iff hW hL hp).mpr
      ⟨hx, hpf, Or.inr hK⟩, Finset.mem_biUnion.mpr
      ⟨x.minFac, Finset.mem_filter.mpr ⟨hfirst, hlt⟩, hrow⟩⟩

/-- Square-frontier completeness on the all-lane carrier. -/
theorem macro_proper_sources_in_bank {W q L U x : ℕ} (hL : 2 ≤ L)
    (hhead : ∀ r : ℕ, r.Prime → r < q → r ∣ W) (hx : x ∈ waveCofactorCarrier W L U) :
    nativeProperShadowSources x ⊆ waveCofactorSources W q U := by
  intro p hp
  obtain ⟨hspan, hcop⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hspan
  obtain ⟨hs, hsq⟩ := Finset.mem_filter.mp hp
  have hx1 : 1 ≤ x := (by norm_num : 1 ≤ 2).trans (hL.trans hl)
  obtain ⟨hp', hd⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mp hs
  have hq : q ≤ p := by
    by_contra h
    exact hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (hhead p hp' (Nat.lt_of_not_ge h)))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, Nat.le_sqrt.mpr (hsq.trans hu)⟩,
    hp', hcop.coprime_dvd_left hd⟩

/-- For one physical address, the repeat credit in the screened ledger
is precisely the native excess if its first owner has cleared the screen. -/
theorem macro_screened_repeat_card_at {W q K L U x : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hhead : ∀ r : ℕ, r.Prime → r < q → r ∣ W) (hx : x ∈ waveCofactorCarrier W L U) :
    let I := waveCofactorSources W q U
    let D := waveCofactorProjectedRows W K L U
    (I.filter (fun p => x ∈ macroRepeatProjection I D p)).card =
      if K < x.minFac then shadowExcess (shadowMMinus x x) else 0 := by
  dsimp only
  let T := nativeProperShadowSources x
  let I := waveCofactorSources W q U
  let D := waveCofactorProjectedRows W K L U
  have hx2 := hL.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
  have hx1 : 1 ≤ x := (by norm_num : 1 ≤ 2).trans hx2
  have hsub : T ⊆ I := macro_proper_sources_in_bank hL hhead hx
  change (I.filter (fun p => x ∈ macroRepeatProjection I D p)).card = _
  by_cases hK : K < x.minFac
  · rw [ite_eq_left hK, native_shadow_multiplicity_eq_full_profile x hx1]
    have heq : I.filter (fun p => x ∈ macroRepeatProjection I D p) = T.erase x.minFac := by
      ext p
      constructor
      · intro hp
        obtain ⟨hb, hm⟩ := Finset.mem_filter.mp hp
        have h := (macro_screened_repeat_iff hW hL hhead hb).mp hm
        exact Finset.mem_erase.mpr ⟨h.2.2.2.ne.symm, h.2.2.1⟩
      · intro hp
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
        have hpf := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mp
          (Finset.mem_filter.mp hm).1
        have hlt := lt_of_le_of_ne (Nat.minFac_le_of_dvd hpf.1.two_le hpf.2) hne.symm
        exact Finset.mem_filter.mpr ⟨hsub hm,
          (macro_screened_repeat_iff hW hL hhead (hsub hm)).mpr ⟨hx, hK, hm, hlt⟩⟩
    rw [heq]
    change (T.erase x.minFac).card = T.card - 1
    by_cases hprime : x.Prime
    · have ht : T = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [← native_shadow_multiplicity_eq_full_profile x hx1]
        exact (shadowMMinus_eq_zero_iff_prime hx2 le_rfl).mpr hprime
      simp [ht]
    · have hxn : x ≠ 1 := by intro e; rw [e] at hx2; norm_num at hx2
      have hsq : x.minFac * x.minFac ≤ x := by
        simpa only [pow_two] using Nat.minFac_sq_le_self (by nlinarith : 0 < x) hprime
      have hm : x.minFac ∈ T := Finset.mem_filter.mpr ⟨
        (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx1).mpr
          ⟨Nat.minFac_prime hxn, Nat.minFac_dvd x⟩, hsq⟩
      exact Finset.card_erase_of_mem hm
  · rw [ite_eq_right hK]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hsrc, hrep⟩ := Finset.mem_filter.mp hp
    exact hK ((macro_screened_repeat_iff hW hL hhead hsrc).mp hrep).2.1

/-- Transpose the incidences on the same carrier. The all-lane credit is
the sum of native shadow excess only at addresses that clear the screen. -/
theorem macro_all_lane_screened_credit {W q K L U : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hhead : ∀ r : ℕ, r.Prime → r < q → r ∣ W) :
    let I := waveCofactorSources W q U
    let D := waveCofactorProjectedRows W K L U
    (∑ p ∈ I, (macroRepeatProjection I D p).card) =
      ∑ x ∈ waveCofactorCarrier W L U, if K < x.minFac then shadowExcess (shadowMMinus x x) else 0 := by
  dsimp only
  let I := waveCofactorSources W q U
  let D := waveCofactorProjectedRows W K L U
  let R := waveCofactorCarrier W L U
  let O := macroRepeatProjection I D
  change (∑ p ∈ I, (O p).card) = ∑ x ∈ R, _
  have hsub : ∀ p ∈ I, O p ⊆ R := by
    intro p hp x hx
    exact ((macro_screened_repeat_iff hW hL hhead hp).mp hx).1
  calc
    _ = ∑ p ∈ I, (R.filter (fun x => x ∈ O p)).card := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub p hp)]
    _ = ∑ x ∈ R, (I.filter (fun p => x ∈ O p)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun x hx => macro_screened_repeat_card_at hW hL hhead hx)

/-- With every retained repeat credited, the cofactor ledger recovers
the exact prime count on the original wave carrier. -/
theorem macro_all_lane_exact_balance {W q K L U : ℕ} (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hhead : ∀ r : ℕ, r.Prime → r < q → r ∣ W) :
    let R := waveCofactorCarrier W L U
    let I := waveCofactorSources W q U
    let D := waveCofactorProjectedRows W K L U
    R.card + (∑ p ∈ I, (macroRepeatProjection I D p).card) =
      (R.filter Nat.Prime).card + waveCofactorDebit W q K L U := by
  dsimp only
  let R := waveCofactorCarrier W L U
  let I := waveCofactorSources W q U
  let D := waveCofactorProjectedRows W K L U
  have hbad : I.biUnion D = R.filter (fun x => ¬ x.Prime) := by
    apply Finset.Subset.antisymm _ (wave_cofactor_covers_composites hW hL hhead)
    intro x hx
    obtain ⟨p, hp, hd⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hr, hs, _⟩ := (wave_cofactor_projected_row_iff hW hL hp).mp hd
    have hx2 : 2 ≤ x := hL.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hx1 : 1 ≤ x := (by norm_num : 1 ≤ 2).trans hx2
    refine Finset.mem_filter.mpr ⟨hr, fun hp' => ?_⟩
    have hz := (shadowMMinus_eq_zero_iff_prime hx2 le_rfl).mpr hp'
    rw [native_shadow_multiplicity_eq_full_profile x hx1] at hz
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨p, hs⟩)) hz
  have hsum : (∑ p ∈ I, (D p).card) = waveCofactorDebit W q K L U := by
    apply Finset.sum_congr rfl
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2.1
    change ((waveCofactorPairRows W K L U p).image (fun z => z.1 * z.2)).card = _
    rw [waveCofactorPairRows, Finset.image_image]
    exact Finset.card_image_of_injective _
      (fun _ _ h => Nat.eq_of_mul_eq_mul_left hprime.pos h)
  have hrep := macro_repeat_ledger I D
  rw [hbad, hsum] at hrep
  have hsplit := Finset.card_filter_add_card_filter_not (s := R) (p := Nat.Prime)
  change R.card + (∑ p ∈ I, (macroRepeatProjection I D p).card) = _
  linarith

theorem wave_geode_rank_eq_native_shadow {x : ℕ} (hx : 1 ≤ x) :
    (actualProperSources x).card = shadowMMinus x x := by
  rw [native_shadow_multiplicity_eq_full_profile x hx]
  have he : actualProperSources x = nativeProperShadowSources x := by
    ext p
    simp only [mem_actualProperSources_iff hx, Finset.mem_filter, nativeProperShadowSources,
      ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset,
      Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hx]
    constructor
    · rintro ⟨hpr, hsq, hdvd⟩
      exact ⟨⟨hpr, hdvd⟩, hsq⟩
    · rintro ⟨⟨hpr, hdvd⟩, hsq⟩
      exact ⟨hpr, hsq, hdvd⟩
  rw [he]

/-- The Tail 2 rank correction for the part of the ledger above the
predecessor cutoff. Only repeated and squarefree triprimes can add credit
under the fourth-power wall, with coefficients one and two. -/
theorem macro_quartic_screened_excess {K U x : ℕ} (hx : 2 ≤ x)
    (hU : x ≤ U) (hK : K < x.minFac) (hwall : U < (K + 1) ^ 4) :
    let r := shadowMMinus x x
    r ≤ 3 ∧ shadowExcess r = faceSquareFlag r + 2 * (if r = 3 then 1 else 0) := by
  have hr := fourth_root_actual_rank_le_three hx hU (Nat.lt_succ_self K)
    (fun p _ hp hd => (Nat.not_lt_of_ge (Nat.succ_le_of_lt hp)) hd)
    (fun p hp hle hd => (Nat.not_lt_of_ge ((Nat.minFac_le_of_dvd hp.two_le hd).trans hle)) hK) hwall
  rw [wave_geode_rank_eq_native_shadow ((by norm_num : 1 ≤ 2).trans hx)] at hr
  dsimp only
  refine ⟨hr, ?_⟩
  generalize he : shadowMMinus x x = r at hr ⊢
  rcases r with _ | _ | _ | _ | r <;> first | linarith | norm_num [shadowExcess, faceSquareFlag]

/-- The older release law gives a second cap on raw hits in a lane. Its
output counts source appearances with the full native shadow multiplicity. -/
theorem macro_lane_raw_debit_le_bank (n t r : ℕ) (B : Finset ℕ)
    (ht : 1 ≤ t) (hr : r ∈ (generatedStage n).rawUnitCoset)
    (hbank : ∀ i ∈ Finset.range (genPrimeAt (n + 1)),
      nativeProperShadowSources ((generatedStage n).primorial * (t + i) + r) ⊆ B) :
    (∑ i ∈ Finset.range (genPrimeAt (n + 1)),
      shadowMMinus ((generatedStage n).primorial * (t + i) + r)
        ((generatedStage n).primorial * (t + i) + r)) ≤ B.card := by
  rw [← native_q_run_shadow_multiplicity_conservation n t r ht hr]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr hbank)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
