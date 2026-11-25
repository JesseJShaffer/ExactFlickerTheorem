module

public import Goldbach.Research.ForwardBitmapStepping

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.CatalanCorrelatedOwners

@[expose] public section

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open FTDM_Orthogonal_WaveModulator
open FTDMPulseLocalSet (FTDMCodedSample decodeFTDMSample)
open BurauGapRepresentation (readTDMBurauState)
open FlickerFTDMTransmission (pairedRead pairedRead_at frameWinners)
open PairedFTDMWave (clockPulse clockPulse_eq)

/-! CatalanResearch T11 counts joint composite owners on the two physical endpoints.
The two orientations are retained even when the same prime owns both endpoints. -/

/-- The square test is an onset in the physical endpoint. The depth-one clock
tests divisibility there, including squarefree products with least factor p. -/
def squareStrike (A p n : ℕ) : Prop := p^2 ≤ n ∧ clockPulse A p 1 n = 1

instance (A p n : ℕ) : Decidable (squareStrike A p n) :=
  inferInstanceAs (Decidable (_ ∧ _))

def rawJoint (A E : ℕ) (R : Finset ℕ) (p q : ℕ) : Finset ℕ :=
  R.filter fun a => squareStrike A p a ∧ squareStrike A q (E-a)

def earlierStrikes (A : ℕ) (J : Finset ℕ) (endpoint : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  (derivedGeneratorFinset (p-1)).biUnion fun r =>
    J.filter fun a => clockPulse A r 1 (endpoint a) = 1

/-- Remove the union of all earlier vetoes once in the clipped raw joint cell. -/
def cleanJoint (A E : ℕ) (R : Finset ℕ) (p q : ℕ) : Finset ℕ :=
  let J := rawJoint A E R p q
  J \ (earlierStrikes A J id p ∪ earlierStrikes A J (E-·) q)

private theorem squareStrike_no_earlier {A n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) :
    (squareStrike A p n ∧ ∀ r ∈ derivedGeneratorFinset (p-1), clockPulse A r 1 n ≠ 1) ↔
      ¬ n.Prime ∧ n.minFac = p := by
  have hf := Nat.minFac_prime (show n ≠ 1 by omega)
  constructor
  · rintro ⟨⟨hs, hc⟩, hprev⟩
    have hd : p ∣ n := by simpa [clockPulse_eq hp.pos] using hc
    have hl := Nat.minFac_le_of_dvd hp.two_le hd
    have he : n.minFac = p := by
      by_contra h
      have hm := mem_derivedGeneratorFinset_iff_prime.mpr
        (show n.minFac ≤ p-1 ∧ n.minFac.Prime from ⟨by omega, hf⟩)
      exact hprev n.minFac hm (by simp [clockPulse_eq hf.pos, Nat.minFac_dvd])
    refine ⟨?_, he⟩
    intro hprime
    have hpn := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hd
    have hlt : p < p^2 := by nlinarith [hp.two_le]
    omega
  · rintro ⟨hc, he⟩
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hc
    have hd := Nat.minFac_dvd n
    rw [he] at hsq hd
    refine ⟨⟨by simpa [sq] using hsq, by simp [clockPulse_eq hp.pos, hd]⟩, ?_⟩
    intro r hr hfire
    obtain ⟨hrlt, hrp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hr
    have hrd : r ∣ n := by simpa [clockPulse_eq hrp.pos] using hfire
    have hle : p ≤ r := he ▸ Nat.minFac_le_of_dvd hrp.two_le hrd
    exact (not_lt_of_ge hle) (hrlt.trans_lt (Nat.sub_lt hp.pos (by decide)))

private theorem earlierStrikes_subset (A : ℕ) (J : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) :
    earlierStrikes A J f p ⊆ J := by
  intro a ha
  obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp ha
  exact (Finset.mem_filter.mp h).1

private theorem absent_earlier_iff {A a p : ℕ} {J : Finset ℕ} (f : ℕ → ℕ) (ha : a ∈ J) :
    a ∉ earlierStrikes A J f p ↔
      ∀ r ∈ derivedGeneratorFinset (p-1), clockPulse A r 1 (f a) ≠ 1 := by
  simp [earlierStrikes, ha]

theorem mem_cleanJoint {A E a p q : ℕ} {R : Finset ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 2 ≤ a) (hb : 2 ≤ E-a) :
    a ∈ cleanJoint A E R p q ↔
      a ∈ R ∧ (¬ a.Prime ∧ a.minFac = p) ∧ (¬ (E-a).Prime ∧ (E-a).minFac = q) := by
  rw [← squareStrike_no_earlier (A := A) ha hp, ← squareStrike_no_earlier (A := A) hb hq]
  simp only [cleanJoint, Finset.mem_sdiff, Finset.mem_union, not_or]
  constructor
  · rintro ⟨hj, hl, hu⟩
    obtain ⟨hr, hpulse, hqpulse⟩ := Finset.mem_filter.mp hj
    exact ⟨hr, ⟨hpulse, (absent_earlier_iff id hj).mp hl⟩,
      hqpulse, (absent_earlier_iff (E-·) hj).mp hu⟩
  · rintro ⟨hr, ⟨hpulse, hl⟩, hqpulse, hu⟩
    have hj : a ∈ rawJoint A E R p q := Finset.mem_filter.mpr ⟨hr, hpulse, hqpulse⟩
    exact ⟨hj, (absent_earlier_iff id hj).mpr hl, (absent_earlier_iff (E-·) hj).mpr hu⟩

/-- The earlier-veto sum used for each side of T11.3. -/
def vetoCount (A : ℕ) (J : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) : ℕ :=
  ∑ r ∈ derivedGeneratorFinset (p-1), (J.filter fun a => clockPulse A r 1 (f a) = 1).card

theorem t11_lower_le_cleanJoint (A E : ℕ) (R : Finset ℕ) (p q : ℕ) :
    let J := rawJoint A E R p q
    J.card - (vetoCount A J id p + vetoCount A J (E-·) q) ≤ (cleanJoint A E R p q).card := by
  intro J
  have hl : (earlierStrikes A J id p).card ≤ vetoCount A J id p := Finset.card_biUnion_le
  have hu : (earlierStrikes A J (E-·) q).card ≤ vetoCount A J (E-·) q := Finset.card_biUnion_le
  have hsum := Finset.card_union_le (earlierStrikes A J id p) (earlierStrikes A J (E-·) q)
  have hsub := Finset.union_subset (earlierStrikes_subset A J id p)
    (earlierStrikes_subset A J (E-·) q)
  have heq := Finset.card_sdiff_add_card_eq_card hsub
  change J.card - _ ≤ (J \ (earlierStrikes A J id p ∪ earlierStrikes A J (E-·) q)).card
  omega

/-- The two records received at a physical lower address and its reflected address. -/
abbrev readPair (A E a : ℕ) := pairedRead A E (readTDMBurauState A a)

def cutoffRows {A : ℕ} (R Q : Finset ℕ) (read : ℕ → FTDMCodedSample A) : Finset ℕ :=
  R.filter fun a => (read a).species14 ≠ .P_A ∧ (read a).lpfDivisor ∈ Q

private theorem decoded_species_iff {A n : ℕ} (hn : 2 ≤ n) :
    (decodeFTDMSample A n).species14 = .P_A ↔ n.Prime := by
  change ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
    (ExactRSCBridge.bandDecodedIndexedRSC5 n) = .P_A ↔ _
  rw [(ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical (by omega : 1 ≤ n)).1]
  exact FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn

private theorem decoded_lpf {A n : ℕ} (hn : 2 ≤ n) :
    (decodeFTDMSample A n).lpfDivisor = n.minFac :=
  (Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn).1

/-- The union-corrected cells partition the actual two-sided cutoff overlap.
The key is ordered, so it also carries the equal-owner diagonal once. -/
theorem sum_cleanJoint_eq_ftdm_overlap {A E : ℕ} (hA : 0 < A) (R Q : Finset ℕ)
    (hR : ∀ a ∈ R, 2 ≤ a ∧ 2 ≤ E-a) (hQ : ∀ p ∈ Q, p.Prime) :
    let L := cutoffRows R Q (fun a => (readPair A E a).1)
    let U := cutoffRows R Q (fun a => (readPair A E a).2)
    ∑ k ∈ Q ×ˢ Q, (cleanJoint A E R k.1 k.2).card = (L ∩ U).card := by
  intro L U
  let key := fun a => ((readPair A E a).1.lpfDivisor, (readPair A E a).2.lpfDivisor)
  have hm : (↑(L ∩ U) : Set ℕ).MapsTo key (↑(Q ×ˢ Q : Finset (ℕ × ℕ))) := by
    intro a ha
    obtain ⟨hl, hu⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hl).2.2, (Finset.mem_filter.mp hu).2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hk
  congr 1
  ext a
  by_cases ha : a ∈ R
  · obtain ⟨hla, hua⟩ := hR a ha
    rw [mem_cleanJoint (hQ _ hp) (hQ _ hq) hla hua]
    simp only [L, U, key, cutoffRows, Finset.mem_filter, Finset.mem_inter, ha, true_and,
      readPair, pairedRead_at hA (by omega : a ≤ E), decoded_species_iff hla,
      decoded_species_iff hua, decoded_lpf hla, decoded_lpf hua, Prod.ext_iff, ne_eq]
    aesop
  · simp [cleanJoint, rawJoint, L, U, cutoffRows, ha]

/-- Survivors of both cutoff channels that still carry a proper composite owner. -/
def residualRows (A E : ℕ) (R Q : Finset ℕ) : Finset ℕ :=
  let L := cutoffRows R Q (fun a => (readPair A E a).1)
  let U := cutoffRows R Q (fun a => (readPair A E a).2)
  (R \ (L ∪ U)).filter fun a =>
    ¬ ((readPair A E a).1.species14 = .P_A ∧ (readPair A E a).2.species14 = .P_A)

/-- A physical upper bound on the remaining tail gives a lower bound on
the existing FTDM winner set. R may be any clipped subset of the lower half. -/
theorem frameWinners_lower_of_tail {A E T : ℕ} (hA : 0 < A) (R Q : Finset ℕ)
    (hR : R ⊆ Finset.Icc 2 (E/2)) (hQ : ∀ p ∈ Q, p.Prime)
    (htail : (residualRows A E R Q).card ≤ T) :
    let L := cutoffRows R Q (fun a => (readPair A E a).1)
    let U := cutoffRows R Q (fun a => (readPair A E a).2)
    R.card - (L.card + U.card - ∑ k ∈ Q ×ˢ Q, (cleanJoint A E R k.1 k.2).card) - T ≤
      (frameWinners A E).card := by
  intro L U
  have hphys (a : ℕ) (ha : a ∈ R) : 2 ≤ a ∧ 2 ≤ E-a := by
    obtain ⟨h₂, hm⟩ := Finset.mem_Icc.mp (hR ha)
    exact ⟨h₂, by omega⟩
  rw [sum_cleanJoint_eq_ftdm_overlap hA R Q hphys hQ]
  let C := L ∪ U
  have hcover : C ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hi := Finset.card_union_add_card_inter L U
  have hrem := Finset.card_sdiff_add_card_eq_card hcover
  let win := fun a => (readPair A E a).1.species14 = .P_A ∧ (readPair A E a).2.species14 = .P_A
  have hpart := (R \ C).card_filter_add_card_filter_not win
  have hsub : ((R \ C).filter win) ⊆ frameWinners A E := by
    intro a ha
    obtain ⟨hr, hw⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hR (Finset.mem_sdiff.mp hr).1, hw⟩
  have hw := Finset.card_le_card hsub
  change ((R \ C).filter (fun a => ¬ win a)).card ≤ T at htail
  change C.card + (L ∩ U).card = _ at hi
  change R.card - (L.card + U.card - (L ∩ U).card) - T ≤ _
  omega

theorem mem_residualRows_iff {A E a : ℕ} (hA : 0 < A) (R Q : Finset ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ E-a) :
    a ∈ residualRows A E R Q ↔ a ∈ R ∧
      (¬ a.Prime → a.minFac ∉ Q) ∧ (¬ (E-a).Prime → (E-a).minFac ∉ Q) ∧
      (¬ a.Prime ∨ ¬ (E-a).Prime) := by
  by_cases hl : a.Prime <;> by_cases hu : (E-a).Prime <;>
    simp [residualRows, cutoffRows, readPair, pairedRead_at hA (by omega : a ≤ E),
      decoded_species_iff ha, decoded_species_iff hb, decoded_lpf ha, decoded_lpf hb, hl, hu] <;>
    tauto

def wheelClear (A E : ℕ) (R S : Finset ℕ) : Finset ℕ :=
  R.filter fun a => ∀ r ∈ S, clockPulse A r 1 a ≠ 1 ∧ clockPulse A r 1 (E-a) ≠ 1

def wheelSeeds (E : ℕ) (R S : Finset ℕ) : Finset ℕ :=
  R.filter fun a => a ∈ S ∨ E-a ∈ S

/-- T11.5 evaluated on the physical pulse rows. H bounds both endpoints and
the seed correction is charged once for a row with either endpoint in S. -/
def tailBudget (A E H z : ℕ) (R S : Finset ℕ) : ℕ :=
  let V := wheelClear A E R S
  let D := derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z
  if H.sqrt ≤ z then 0 else min R.card ((wheelSeeds E R S).card +
    ∑ p ∈ D, ((V.filter fun a => squareStrike A p a).card +
      (V.filter fun a => squareStrike A p (E-a)).card))

private theorem tail_owner {A H z n : ℕ} (hn : 2 ≤ n) (hb : n ≤ H) (hc : ¬ n.Prime)
    (hout : n.minFac ∉ derivedGeneratorFinset z) :
    n.minFac ∈ derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z ∧
      squareStrike A n.minFac n := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hs : n.minFac^2 ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hc
  have hh := Nat.le_sqrt.mpr (by simpa only [sq] using hs.trans hb)
  exact ⟨Finset.mem_sdiff.mpr ⟨mem_derivedGeneratorFinset_iff_prime.mpr ⟨hh, hp⟩, hout⟩,
    hs, by simp [clockPulse_eq hp.pos, Nat.minFac_dvd]⟩

private theorem wheel_hit_eq_seed {A n z r : ℕ} (hn : 2 ≤ n)
    (hout : ¬ n.Prime → n.minFac ∉ derivedGeneratorFinset z)
    (hr : r ∈ derivedGeneratorFinset z) (hh : clockPulse A r 1 n = 1) : n = r := by
  obtain ⟨hrz, hp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hr
  have hd : r ∣ n := by simpa [clockPulse_eq hp.pos] using hh
  by_cases hpr : n.Prime
  · exact ((Nat.prime_dvd_prime_iff_eq hp hpr).mp hd).symm
  · exact False.elim (hout hpr (mem_derivedGeneratorFinset_iff_prime.mpr
      ⟨(Nat.minFac_le_of_dvd hp.two_le hd).trans hrz, Nat.minFac_prime (by omega)⟩))

theorem residualRows_le_tailBudget {A E H z : ℕ} (hA : 0 < A) (R S : Finset ℕ)
    (hR : ∀ a ∈ R, (2 ≤ a ∧ a ≤ H) ∧ (2 ≤ E-a ∧ E-a ≤ H))
    (hS : S ⊆ derivedGeneratorFinset z) :
    (residualRows A E R (derivedGeneratorFinset z)).card ≤ tailBudget A E H z R S := by
  let Q := derivedGeneratorFinset z
  let D := derivedGeneratorFinset H.sqrt \ Q
  let V := wheelClear A E R S
  let T := residualRows A E R Q
  let hits := fun p => (V.filter fun a => squareStrike A p a) ∪
    (V.filter fun a => squareStrike A p (E-a))
  have hsub : T ⊆ R := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  have hrow (a : ℕ) (ha : a ∈ T) : (a ∈ wheelSeeds E R S ∨ a ∈ V) ∧
      ∃ p ∈ D, squareStrike A p a ∨ squareStrike A p (E-a) := by
    have haR := hsub ha
    obtain ⟨⟨hl, hlH⟩, hu, huH⟩ := hR a haR
    obtain ⟨_, hlo, huo, hc⟩ := (mem_residualRows_iff hA R Q hl hu).mp ha
    constructor
    · by_cases hseed : a ∈ wheelSeeds E R S
      · exact Or.inl hseed
      · refine Or.inr (Finset.mem_filter.mpr ⟨haR, ?_⟩)
        intro r hr
        constructor
        · intro hh
          have he := wheel_hit_eq_seed hl hlo (hS hr) hh
          exact hseed (Finset.mem_filter.mpr ⟨haR, Or.inl (he ▸ hr)⟩)
        · intro hh
          have he := wheel_hit_eq_seed hu huo (hS hr) hh
          exact hseed (Finset.mem_filter.mpr ⟨haR, Or.inr (he ▸ hr)⟩)
    · rcases hc with hc | hc
      · obtain ⟨hp, hh⟩ := tail_owner (A := A) hl hlH hc (hlo hc)
        exact ⟨_, hp, Or.inl hh⟩
      · obtain ⟨hp, hh⟩ := tail_owner (A := A) hu huH hc (huo hc)
        exact ⟨_, hp, Or.inr hh⟩
  unfold tailBudget
  split
  · rename_i h
    have he : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro a ha
      obtain ⟨p, hp, _⟩ := (hrow a ha).2
      obtain ⟨hpH, hpz⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hle, hpr⟩ := mem_derivedGeneratorFinset_iff_prime.mp hpH
      exact hpz (mem_derivedGeneratorFinset_iff_prime.mpr ⟨hle.trans h, hpr⟩))
    change T.card ≤ 0
    simp [he]
  · refine le_min (Finset.card_le_card hsub) ?_
    have hcover : T ⊆ wheelSeeds E R S ∪ D.biUnion hits := by
      intro a ha
      obtain ⟨hside, p, hp, hh⟩ := hrow a ha
      apply Finset.mem_union.mpr
      rcases hside with hs | hv
      · exact Or.inl hs
      · refine Or.inr (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union.mpr ?_⟩)
        exact hh.imp (fun h => Finset.mem_filter.mpr ⟨hv, h⟩) (fun h => Finset.mem_filter.mpr ⟨hv, h⟩)
    have hsum : (D.biUnion hits).card ≤ ∑ p ∈ D, (hits p).card := Finset.card_biUnion_le
    exact (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left (hsum.trans (Finset.sum_le_sum fun p _ => Finset.card_union_le ..)) _))

/-- The evaluated certificate uses only first-owner overlap, retained source
populations and square-onset tail strikes on a chosen wheel. -/
theorem t11_frame_floor {A E H z : ℕ} (hA : 0 < A) (R S : Finset ℕ)
    (hR : R ⊆ Finset.Icc 2 (E/2)) (hH : ∀ a ∈ R, a ≤ H ∧ E-a ≤ H)
    (hS : S ⊆ derivedGeneratorFinset z) :
    let Q := derivedGeneratorFinset z
    let L := cutoffRows R Q (fun a => (readPair A E a).1)
    let U := cutoffRows R Q (fun a => (readPair A E a).2)
    R.card - (L.card + U.card - ∑ k ∈ Q ×ˢ Q, (cleanJoint A E R k.1 k.2).card) -
      tailBudget A E H z R S ≤ (frameWinners A E).card := by
  apply frameWinners_lower_of_tail hA R _ hR (fun _ h => (mem_derivedGeneratorFinset_iff_prime.mp h).2)
  apply residualRows_le_tailBudget hA R S _ hS
  intro a ha
  obtain ⟨h₂, hm⟩ := Finset.mem_Icc.mp (hR ha)
  exact ⟨⟨h₂, (hH a ha).1⟩, by omega, (hH a ha).2⟩

/-- One-sided physical coverage can be calculated from the generated square-onset rays. -/
def cutoffPulseRows (A z : ℕ) (R : Finset ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  (derivedGeneratorFinset z).biUnion fun p => R.filter fun a => squareStrike A p (f a)

theorem cutoffRows_eq_cutoffPulseRows {A z : ℕ} (R : Finset ℕ) (f : ℕ → ℕ)
    (read : ℕ → FTDMCodedSample A)
    (hr : ∀ a ∈ R, read a = decodeFTDMSample A (f a) ∧ 2 ≤ f a) :
    cutoffRows R (derivedGeneratorFinset z) read = cutoffPulseRows A z R f := by
  ext a
  constructor
  · intro ha
    obtain ⟨haR, hc, hm⟩ := Finset.mem_filter.mp ha
    obtain ⟨he, hn⟩ := hr a haR
    rw [he, ne_eq, decoded_species_iff hn] at hc
    rw [he, decoded_lpf hn] at hm
    have hp := Nat.minFac_prime (show f a ≠ 1 by omega)
    have hs := ((squareStrike_no_earlier (A := A) hn hp).mpr ⟨hc, rfl⟩).1
    exact Finset.mem_biUnion.mpr ⟨_, hm, Finset.mem_filter.mpr ⟨haR, hs⟩⟩
  · intro h
    obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨haR, hsq, hh⟩ := Finset.mem_filter.mp ha
    obtain ⟨he, hn⟩ := hr a haR
    obtain ⟨hpz, hpr⟩ := mem_derivedGeneratorFinset_iff_prime.mp hp
    have hd : p ∣ f a := by simpa [clockPulse_eq hpr.pos] using hh
    have hc : ¬ (f a).Prime := by
      intro hprime
      have heq := (Nat.prime_dvd_prime_iff_eq hpr hprime).mp hd
      have hlt : p < p^2 := by nlinarith [hpr.two_le]
      omega
    apply Finset.mem_filter.mpr
    rw [he, ne_eq, decoded_species_iff hn, decoded_lpf hn]
    exact ⟨haR, hc, mem_derivedGeneratorFinset_iff_prime.mpr
      ⟨(Nat.minFac_le_of_dvd hpr.two_le hd).trans hpz, Nat.minFac_prime (by omega)⟩⟩

/-- Numerically cheaper evaluation of the exact oriented overlap and T11 tail.
This calculation requests divisor pulses at candidate addresses and never queries a winner. -/
def pulseFloor (A E H z : ℕ) (R S : Finset ℕ) : ℕ :=
  (R \ (cutoffPulseRows A z R id ∪ cutoffPulseRows A z R (E-·))).card -
    tailBudget A E H z R S

theorem pulseFloor_le_frameWinners {A E H z : ℕ} (hA : 0 < A) (R S : Finset ℕ)
    (hR : R ⊆ Finset.Icc 2 (E/2)) (hH : ∀ a ∈ R, a ≤ H ∧ E-a ≤ H)
    (hS : S ⊆ derivedGeneratorFinset z) :
    pulseFloor A E H z R S ≤ (frameWinners A E).card := by
  let Q := derivedGeneratorFinset z
  let L := cutoffRows R Q (fun a => (readPair A E a).1)
  let U := cutoffRows R Q (fun a => (readPair A E a).2)
  have hphys (a : ℕ) (ha : a ∈ R) : 2 ≤ a ∧ 2 ≤ E-a := by
    obtain ⟨h₂, hm⟩ := Finset.mem_Icc.mp (hR ha)
    exact ⟨h₂, by omega⟩
  have hl : L = cutoffPulseRows A z R id := cutoffRows_eq_cutoffPulseRows R id _ (by
    intro a ha
    obtain ⟨h₂, hb⟩ := hphys a ha
    exact ⟨by simp only [readPair, pairedRead_at hA (by omega : a ≤ E), id_eq], h₂⟩)
  have hu : U = cutoffPulseRows A z R (E-·) := cutoffRows_eq_cutoffPulseRows R _ _ (by
    intro a ha
    obtain ⟨_, hb⟩ := hphys a ha
    exact ⟨by simp only [readPair, pairedRead_at hA (by omega : a ≤ E)], hb⟩)
  have hc : L ∪ U ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold pulseFloor
  rw [← hl, ← hu, Finset.card_sdiff_of_subset hc, Finset.card_union, ← sum_cleanJoint_eq_ftdm_overlap
    hA R Q hphys (fun _ h => (mem_derivedGeneratorFinset_iff_prime.mp h).2)]
  exact t11_frame_floor hA R S hR hH hS

/-- On a target 2M every prime-pair product is at most M². Thus the unsigned
pulse floor also bounds the project's positive Catalan Goldbach mass from below. -/
theorem pulseFloor_le_catalanMass {A M H z : ℕ} (hA : 0 < A) (hM : 3 ≤ M) (R S : Finset ℕ)
    (hR : R ⊆ Finset.Icc 2 M) (hH : ∀ a ∈ R, a ≤ H ∧ 2*M-a ≤ H)
    (hS : S ⊆ derivedGeneratorFinset z) :
    (pulseFloor A (2*M) H z R S : ℚ) / (M : ℚ)^4 ≤
      FlickerWaveform.ExactSpeciesBridge.catalanGoldbachPairMassK M := by
  let W := ((Finset.Icc 3 M).filter Nat.Prime).filter fun p => (2*M-p).Prime
  have hclip : R ⊆ Finset.Icc 2 ((2*M)/2) := by simpa using hR
  have hw : frameWinners A (2*M) ⊆ W := by
    rw [FlickerFTDMTransmission.frameWinners_eq_pulsePrimePairs hA]
    intro p hp
    obtain ⟨hi, hleft, hright⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₂, hpm⟩ := Finset.mem_Icc.mp hi
    have hl := (PairedFTDMWave.pulse_species_prime_iff A p h₂).mp hleft
    have hu := (PairedFTDMWave.pulse_species_prime_iff A (2*M-p) (by omega)).mp hright
    have h₃ : 3 ≤ p := by
      rcases hu.eq_two_or_odd with h | h <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₃, by omega⟩, hl⟩, hu⟩
  have hc := (pulseFloor_le_frameWinners hA R S hclip hH hS).trans (Finset.card_le_card hw)
  calc
    _ ≤ (W.card : ℚ) / (M : ℚ)^4 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = ∑ _p ∈ W, 1 / (M : ℚ)^4 := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hl, hu⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp hl
      obtain ⟨_, hpm⟩ := Finset.mem_Icc.mp hi
      have hprod : (p : ℚ) * ((2*M-p : ℕ) : ℚ) ≤ (M : ℚ)^2 := by
        rw [Nat.cast_sub (by omega : p ≤ 2*M), Nat.cast_mul, Nat.cast_ofNat]
        nlinarith [sq_nonneg ((M : ℚ) - p)]
      have hpos : 0 < (p : ℚ)^2 * ((2*M-p : ℕ) : ℚ)^2 := by
        have h₁ : 0 < (p : ℚ) := by exact_mod_cast hpr.pos
        have h₂ : 0 < ((2*M-p : ℕ) : ℚ) := by exact_mod_cast hu.pos
        positivity
      apply one_div_le_one_div_of_le hpos
      calc
        (p : ℚ)^2 * ((2*M-p : ℕ) : ℚ)^2 = ((p : ℚ) * ((2*M-p : ℕ) : ℚ))^2 := (mul_pow ..).symm
        _ ≤ ((M : ℚ)^2)^2 := by gcongr
        _ = _ := by ring

/-- Full T11 test window, with an odd midpoint occurring once. -/
def oddLowerHalf (E : ℕ) : Finset ℕ := (Finset.Icc 3 (E/2)).filter fun a => a%2 = 1

/-- At E=120, the earlier prime 3 fires on both sides of (45,75).
The (5,5) raw cell has four rows, two veto incidences and three owned rows. -/
theorem target120_equal_owner_veto :
    let R := oddLowerHalf 120
    let J := rawJoint 30 120 R 5 5
    (J.card, vetoCount 30 J id 5 + vetoCount 30 J (120-·) 5, (cleanJoint 30 120 R 5 5).card)
      = (4, 2, 3) := by decide +kernel

/-- Physical pulse counts alone certify twelve unordered pairs at this target. -/
theorem target120_pulse_floor :
    pulseFloor 30 120 117 13 (oddLowerHalf 120) {3, 5, 7, 11} = 12 := by decide +kernel

/-- (3,25) is the sole residual row at E=28, z=3. The wheel removes the
row at its prime seed, and the separate seed term restores the tail budget. -/
theorem target28_wheel_seed_tail :
    let R := oddLowerHalf 28
    wheelSeeds 28 R {3} = {3} ∧ 3 ∉ wheelClear 30 28 R {3} ∧
      tailBudget 30 28 25 3 R {3} = 1 ∧ pulseFloor 30 28 25 3 R {3} = 2 ∧
      3 ∈ residualRows 30 28 R (derivedGeneratorFinset 3) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [mem_residualRows_iff (by decide) _ _ (by decide) (by decide)]
  decide +kernel

open ForwardBitmapStepping (shiftedOverlapHits oddSlot)

/-- A pulse floor on a legal P(n+1) step counts distinct hits even after
restricting to the orientation which represents each unordered pair once. -/
theorem pulseFloor_le_oriented_hits {A P Q s H z : ℕ} (hA : 0 < A) (hp : P.Prime)
    (h3 : 3 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q) (hstop : P+3+2*s ≤ Q+1)
    (R S : Finset ℕ) (hR : R ⊆ Finset.Icc 2 ((P+3+2*s)/2))
    (hH : ∀ a ∈ R, a ≤ H ∧ P+3+2*s-a ≤ H) (hS : S ⊆ derivedGeneratorFinset z) :
    pulseFloor A (P+3+2*s) H z R S ≤
      ((shiftedOverlapHits P s).filter fun j => oddSlot (s+j) ≤ P-2*j).card := by
  have hf := pulseFloor_le_frameWinners hA R S hR hH hS
  rw [← ForwardBitmapStepping.forward_eq_frameWinners hA hp h3 hQ hstop] at hf
  exact hf.trans Finset.card_image_le

/-- A family of positive pulse certificates for the residual shifts supplies the
existing forward-frame capstone. The family is an explicit hypothesis. -/
theorem binary_goldbach_of_step_floors
    (floors : ∀ P Q s, P.Prime → 3 ≤ P → IsNextPrimeAboveCutoff P Q →
      4194304 < P+3+2*s → P+3+2*s ≤ Q+1 → ¬ (oddSlot s).Prime →
      ∃ (A H z : ℕ) (R S : Finset ℕ), 0 < A ∧ R ⊆ Finset.Icc 2 ((P+3+2*s)/2) ∧
        (∀ a ∈ R, a ≤ H ∧ P+3+2*s-a ≤ H) ∧ S ⊆ derivedGeneratorFinset z ∧
        0 < pulseFloor A (P+3+2*s) H z R S) {E : ℕ} (h4 : 4 ≤ E) (he : E%2 = 0) :
    Nonempty (Goldbach.limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  apply ForwardBitmapStepping.binary_goldbach_of_composite_step_hits _ h4 he
  intro P Q s hp h3 hQ hlarge hstop hc
  obtain ⟨A, H, z, R, S, hA, hR, hH, hS, hpos⟩ := floors P Q s hp h3 hQ hlarge hstop hc
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (hpos.trans_le
    (pulseFloor_le_oriented_hits hA hp h3 hQ hstop R S hR hH hS))
  exact ⟨j, (Finset.mem_filter.mp hj).1⟩

end

end ExactFlickerTheorem.Goldbach.Research.CatalanCorrelatedOwners
