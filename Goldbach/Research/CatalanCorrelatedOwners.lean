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

private theorem le_of_two_le_sub {a E : ℕ} (h : 2 ≤ E - a) : a ≤ E := by
  by_contra hlt
  have h0 : E - a = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (lt_of_not_ge hlt))
  linarith

private theorem two_le_sub_of_le_half {a E : ℕ} (h₂ : 2 ≤ a) (hm : a ≤ E / 2) : 2 ≤ E - a :=
  Nat.le_sub_of_add_le (by linarith [Nat.mul_div_le E 2])

private theorem squareStrike_no_earlier {A n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) :
    (squareStrike A p n ∧ ∀ r ∈ derivedGeneratorFinset (p-1), clockPulse A r 1 n ≠ 1) ↔
      ¬ n.Prime ∧ n.minFac = p := by
  have hf := Nat.minFac_prime (show n ≠ 1 by linarith)
  constructor
  · rintro ⟨⟨hs, hc⟩, hprev⟩
    have hd : p ∣ n := by simpa [clockPulse_eq hp.pos] using hc
    have hl := Nat.minFac_le_of_dvd hp.two_le hd
    have he : n.minFac = p := by
      by_contra h
      have hm := mem_derivedGeneratorFinset_iff_prime.mpr
        (show n.minFac ≤ p-1 ∧ n.minFac.Prime from ⟨Nat.le_sub_one_of_lt (lt_of_le_of_ne hl h), hf⟩)
      exact hprev n.minFac hm (by simp [clockPulse_eq hf.pos, Nat.minFac_dvd])
    refine ⟨?_, he⟩
    intro hprime
    have hpn := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hd
    have hlt : p < p^2 := by nlinarith [hp.two_le]
    linarith
  · rintro ⟨hc, he⟩
    have hsq := Nat.minFac_sq_le_self (show 0 < n by linarith) hc
    have hd := Nat.minFac_dvd n
    rw [he] at hsq hd
    refine ⟨⟨by simpa [sq] using hsq, by simp [clockPulse_eq hp.pos, hd]⟩, ?_⟩
    intro r hr hfire
    obtain ⟨hrlt, hrp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hr
    have hrd : r ∣ n := by simpa [clockPulse_eq hrp.pos] using hfire
    have hle : p ≤ r := he ▸ Nat.minFac_le_of_dvd hrp.two_le hrd
    exact (not_lt_of_ge hle) (hrlt.trans_lt (Nat.sub_lt hp.pos (by norm_num)))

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
  exact Nat.sub_le_iff_le_add.mpr (by linarith)

/-- The two records received at a physical lower address and its reflected address. -/
abbrev readPair (A E a : ℕ) := pairedRead A E (readTDMBurauState A a)

def cutoffRows {A : ℕ} (R Q : Finset ℕ) (read : ℕ → FTDMCodedSample A) : Finset ℕ :=
  R.filter fun a => (read a).species14 ≠ .P_A ∧ (read a).lpfDivisor ∈ Q

private theorem decoded_species_iff {A n : ℕ} (hn : 2 ≤ n) :
    (decodeFTDMSample A n).species14 = .P_A ↔ n.Prime := by
  change ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
    (ExactRSCBridge.bandDecodedIndexedRSC5 n) = .P_A ↔ _
  rw [(ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical (by linarith : 1 ≤ n)).1]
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
      readPair, pairedRead_at hA (le_of_two_le_sub hua), decoded_species_iff hla,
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
    exact ⟨h₂, two_le_sub_of_le_half h₂ hm⟩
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
  rw [← hi, Nat.add_sub_cancel, ← hrem, Nat.add_sub_cancel]
  exact Nat.sub_le_iff_le_add.mpr (by linarith)

theorem mem_residualRows_iff {A E a : ℕ} (hA : 0 < A) (R Q : Finset ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ E-a) :
    a ∈ residualRows A E R Q ↔ a ∈ R ∧
      (¬ a.Prime → a.minFac ∉ Q) ∧ (¬ (E-a).Prime → (E-a).minFac ∉ Q) ∧
      (¬ a.Prime ∨ ¬ (E-a).Prime) := by
  by_cases hl : a.Prime <;> by_cases hu : (E-a).Prime <;>
    simp [residualRows, cutoffRows, readPair, pairedRead_at hA (le_of_two_le_sub hb),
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
  have hp := Nat.minFac_prime (show n ≠ 1 by linarith)
  have hs : n.minFac^2 ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hc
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
      ⟨(Nat.minFac_le_of_dvd hp.two_le hd).trans hrz, Nat.minFac_prime (by linarith)⟩))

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
  exact ⟨⟨h₂, (hH a ha).1⟩, two_le_sub_of_le_half h₂ hm, (hH a ha).2⟩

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
    have hp := Nat.minFac_prime (show f a ≠ 1 by linarith)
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
      linarith
    apply Finset.mem_filter.mpr
    rw [he, ne_eq, decoded_species_iff hn, decoded_lpf hn]
    exact ⟨haR, hc, mem_derivedGeneratorFinset_iff_prime.mpr
      ⟨(Nat.minFac_le_of_dvd hpr.two_le hd).trans hpz, Nat.minFac_prime (by linarith)⟩⟩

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
    exact ⟨h₂, two_le_sub_of_le_half h₂ hm⟩
  have hl : L = cutoffPulseRows A z R id := cutoffRows_eq_cutoffPulseRows R id _ (by
    intro a ha
    obtain ⟨h₂, hb⟩ := hphys a ha
    exact ⟨by simp only [readPair, pairedRead_at hA (le_of_two_le_sub hb), id_eq], h₂⟩)
  have hu : U = cutoffPulseRows A z R (E-·) := cutoffRows_eq_cutoffPulseRows R _ _ (by
    intro a ha
    obtain ⟨_, hb⟩ := hphys a ha
    exact ⟨by simp only [readPair, pairedRead_at hA (le_of_two_le_sub hb)], hb⟩)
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
    rw [Nat.mul_div_cancel_left M Nat.zero_lt_two] at hpm
    have hl := (PairedFTDMWave.pulse_species_prime_iff A p h₂).mp hleft
    have hu := (PairedFTDMWave.pulse_species_prime_iff A (2*M-p)
      (Nat.le_sub_of_add_le (by linarith))).mp hright
    have h₃ : 3 ≤ p := by
      rcases lt_or_eq_of_le h₂ with hlt | h2
      · exact Nat.succ_le_of_lt hlt
      · rw [← h2] at hu
        have hd : 2 ∣ 2 * M - 2 := ⟨M - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
        have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hu).mp hd
        linarith [Nat.sub_add_cancel (show 2 ≤ 2 * M by linarith)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₃, hpm⟩, hl⟩, hu⟩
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
        rw [Nat.cast_sub (by linarith : p ≤ 2*M), Nat.cast_mul, Nat.cast_ofNat]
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

private def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range n).all (fun d => Nat.blt d 2 || !(n % d == 0))

private theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  rw [Nat.prime_def_lt]
  refine and_congr_right fun h2 => ⟨fun hall m hmn hd => ?_, fun h d hdn => ?_⟩
  · rcases hall m hmn with hm2 | hne
    · cases m with
      | zero => exact absurd (Nat.zero_dvd.mp hd ▸ h2) (by norm_num)
      | succ k =>
        cases k with
        | zero => rfl
        | succ _ => exact absurd hm2 (by norm_num)
    · exact absurd (Nat.mod_eq_zero_of_dvd hd) hne
  · by_cases hd2 : d < 2
    · exact Or.inl hd2
    · exact Or.inr fun h0 => by
        have h1 : d = 1 := h d hdn (Nat.dvd_of_mod_eq_zero h0)
        subst h1; exact hd2 (by norm_num)

private def iccList (lo hi : ℕ) : List ℕ :=
  (List.range (hi + 1 - lo)).map (lo + ·)

private theorem iccList_nodup (lo hi : ℕ) : (iccList lo hi).Nodup :=
  List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)

private theorem iccList_toFinset (lo hi : ℕ) : (iccList lo hi).toFinset = Finset.Icc lo hi := by
  ext x
  simp only [iccList, List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Nat.le_add_right lo k, ?_⟩
    by_cases h : lo ≤ hi
    · have hk' : lo + k < lo + (hi + 1 - lo) := Nat.add_lt_add_left hk lo
      rw [Nat.add_sub_of_le (le_trans h (Nat.le_succ hi))] at hk'
      exact Nat.lt_succ_iff.mp hk'
    · have h0 : hi + 1 - lo = 0 := Nat.sub_eq_zero_of_le (lt_of_not_ge h)
      rw [h0] at hk; exact absurd hk (Nat.not_lt_zero _)
  · rintro ⟨hlo, hhi⟩
    refine ⟨x - lo, ?_, Nat.add_sub_of_le hlo⟩
    exact Nat.sub_lt_sub_right hlo (Nat.lt_succ_of_le hhi)

private def genList (N : ℕ) : List ℕ :=
  (iccList 2 N).filter isPrimeB

private theorem genList_nodup (N : ℕ) : (genList N).Nodup :=
  (iccList_nodup 2 N).filter _

private theorem genList_toFinset (N : ℕ) : (genList N).toFinset = derivedGeneratorFinset N := by
  ext q
  simp only [genList, List.mem_toFinset, List.mem_filter, isPrimeB_iff,
    mem_derivedGeneratorFinset_iff_prime]
  rw [← List.mem_toFinset, iccList_toFinset, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨hle, hp⟩, fun ⟨hle, hp⟩ => ⟨⟨hp.two_le, hle⟩, hp⟩⟩

private theorem clockPulse_one_iff {A r n : ℕ} (hr : 0 < r) :
    clockPulse A r 1 n = 1 ↔ n % r = 0 := by
  rw [clockPulse_eq hr, pow_one]
  by_cases h : n % r = 0 <;> simp [h, Nat.dvd_iff_mod_eq_zero]

private def sqStrikeB (q n : ℕ) : Bool :=
  Nat.ble (q * q) n && (n % q == 0)

private theorem sqStrikeB_iff {A q n : ℕ} (hq : 0 < q) :
    sqStrikeB q n = true ↔ squareStrike A q n := by
  simp only [sqStrikeB, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, squareStrike,
    clockPulse_one_iff (A := A) hq, sq]

private theorem nat_sqrt_eq {n r : ℕ} (hlo : r * r ≤ n) (hhi : n < (r + 1) * (r + 1)) :
    n.sqrt = r :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr hhi)) (Nat.le_sqrt.mpr hlo)

private def oddLowerHalfList (E : ℕ) : List ℕ :=
  (iccList 3 (E / 2)).filter fun a => a % 2 == 1

private theorem oddLowerHalfList_nodup (E : ℕ) : (oddLowerHalfList E).Nodup :=
  (iccList_nodup 3 (E / 2)).filter _

private theorem oddLowerHalfList_toFinset (E : ℕ) :
    (oddLowerHalfList E).toFinset = oddLowerHalf E := by
  ext a
  simp only [oddLowerHalfList, oddLowerHalf, List.mem_toFinset, List.mem_filter,
    Finset.mem_filter, beq_iff_eq]
  rw [← List.mem_toFinset, iccList_toFinset]

private def rawJointList (E : ℕ) (rList : List ℕ) (p q : ℕ) : List ℕ :=
  rList.filter fun a => sqStrikeB p a && sqStrikeB q (E - a)

private theorem rawJointList_nodup (E : ℕ) {rList : List ℕ} (hr : rList.Nodup) (p q : ℕ) :
    (rawJointList E rList p q).Nodup :=
  hr.filter _

private theorem rawJointList_toFinset {A E p q : ℕ} (hp : 0 < p) (hq : 0 < q) (rList : List ℕ) :
    (rawJointList E rList p q).toFinset = rawJoint A E rList.toFinset p q := by
  ext a
  simp only [rawJointList, rawJoint, List.mem_toFinset, List.mem_filter, Finset.mem_filter,
    Bool.and_eq_true, sqStrikeB_iff (A := A) hp, sqStrikeB_iff (A := A) hq]

private def vetoCountEval (jList : List ℕ) (f : ℕ → ℕ) (p : ℕ) : ℕ :=
  ((genList (p - 1)).map fun r => (jList.filter fun a => f a % r == 0).length).sum

private theorem vetoCount_eq_eval {A p : ℕ} {jList : List ℕ} (hj : jList.Nodup) (f : ℕ → ℕ) :
    vetoCount A jList.toFinset f p = vetoCountEval jList f p := by
  unfold vetoCount vetoCountEval
  rw [← genList_toFinset (p - 1), List.sum_toFinset _ (genList_nodup (p - 1))]
  have hmap : ∀ r ∈ genList (p - 1),
      (jList.toFinset.filter fun a => clockPulse A r 1 (f a) = 1).card =
      (jList.filter fun a => f a % r == 0).length := by
    intro r hr
    have hrm : r ∈ derivedGeneratorFinset (p - 1) := by
      rw [← genList_toFinset]; exact List.mem_toFinset.mpr hr
    have hrpos : 0 < r := (mem_derivedGeneratorFinset_iff_prime.mp hrm).2.pos
    have hset : (jList.toFinset.filter fun a => clockPulse A r 1 (f a) = 1) =
        (jList.filter fun a => f a % r == 0).toFinset := by
      ext a
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, beq_iff_eq,
        clockPulse_one_iff (A := A) hrpos]
    rw [hset, List.toFinset_card_of_nodup (hj.filter _)]
  exact congrArg List.sum (List.map_congr_left hmap)

private def cleanJointList (E : ℕ) (rList : List ℕ) (p q : ℕ) : List ℕ :=
  (rawJointList E rList p q).filter fun a =>
    !((genList (p - 1)).any fun r => a % r == 0) &&
    !((genList (q - 1)).any fun r => (E - a) % r == 0)

private theorem cleanJointList_nodup (E : ℕ) {rList : List ℕ} (hr : rList.Nodup) (p q : ℕ) :
    (cleanJointList E rList p q).Nodup :=
  (rawJointList_nodup E hr p q).filter _

private theorem cleanJointList_toFinset {A E p q : ℕ} (hp : 0 < p) (hq : 0 < q) (rList : List ℕ) :
    (cleanJointList E rList p q).toFinset = cleanJoint A E rList.toFinset p q := by
  ext a
  simp only [cleanJointList, cleanJoint, earlierStrikes, List.mem_toFinset, List.mem_filter,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, not_or,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  rw [← List.mem_toFinset, rawJointList_toFinset (A := A) hp hq rList]
  refine and_congr_right fun haJ => ?_
  have hside (f : ℕ → ℕ) (m : ℕ) :
      ((genList (m - 1)).any fun r => f a % r == 0) ≠ true ↔
        ¬∃ r ∈ derivedGeneratorFinset (m - 1), a ∈ rawJoint A E rList.toFinset p q ∧
          clockPulse A r 1 (f a) = 1 := by
    refine not_congr ?_
    rw [List.any_eq_true]
    constructor
    · rintro ⟨r, hr, hmod⟩
      have hrm : r ∈ derivedGeneratorFinset (m - 1) := by
        rw [← genList_toFinset]; exact List.mem_toFinset.mpr hr
      have hrpos : 0 < r := (mem_derivedGeneratorFinset_iff_prime.mp hrm).2.pos
      exact ⟨r, hrm, haJ, (clockPulse_one_iff (A := A) hrpos).mpr (beq_iff_eq.mp hmod)⟩
    · rintro ⟨r, hrm, _, hcp⟩
      have hrpos : 0 < r := (mem_derivedGeneratorFinset_iff_prime.mp hrm).2.pos
      have hr : r ∈ genList (m - 1) := List.mem_toFinset.mp (genList_toFinset (m - 1) ▸ hrm)
      exact ⟨r, hr, beq_iff_eq.mpr ((clockPulse_one_iff (A := A) hrpos).mp hcp)⟩
  exact and_congr (hside id p) (hside (E - ·) q)

private def wheelClearList (E : ℕ) (rList sList : List ℕ) : List ℕ :=
  rList.filter fun a => sList.all fun r => !(a % r == 0) && !((E - a) % r == 0)

private theorem wheelClearList_nodup (E : ℕ) {rList : List ℕ} (hr : rList.Nodup) (sList : List ℕ) :
    (wheelClearList E rList sList).Nodup :=
  hr.filter _

private theorem wheelClearList_toFinset {A E : ℕ} (rList sList : List ℕ)
    (hs : ∀ r ∈ sList, 0 < r) :
    (wheelClearList E rList sList).toFinset = wheelClear A E rList.toFinset sList.toFinset := by
  ext a
  simp only [wheelClearList, wheelClear, List.mem_toFinset, List.mem_filter, Finset.mem_filter,
    List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  refine and_congr_right fun _ => forall_congr' fun r => imp_congr_right fun hr => ?_
  have hrpos := hs r hr
  simp only [ne_eq, clockPulse_one_iff (A := A) hrpos]

private def wheelSeedsList (E : ℕ) (rList sList : List ℕ) : List ℕ :=
  rList.filter fun a => sList.contains a || sList.contains (E - a)

private theorem wheelSeedsList_nodup (E : ℕ) {rList : List ℕ} (hr : rList.Nodup) (sList : List ℕ) :
    (wheelSeedsList E rList sList).Nodup :=
  hr.filter _

private theorem wheelSeedsList_toFinset (E : ℕ) (rList sList : List ℕ) :
    (wheelSeedsList E rList sList).toFinset = wheelSeeds E rList.toFinset sList.toFinset := by
  ext a
  simp only [wheelSeedsList, wheelSeeds, List.mem_toFinset, List.mem_filter, Finset.mem_filter,
    Bool.or_eq_true, List.contains_iff_mem]

private def tailBudgetEval (E hSqrt z : ℕ) (rList sList : List ℕ) : ℕ :=
  let vList := wheelClearList E rList sList
  let dList := (genList hSqrt).filter fun p => Nat.blt z p
  if hSqrt ≤ z then 0 else min rList.length ((wheelSeedsList E rList sList).length +
    (dList.map fun p => (vList.filter fun a => sqStrikeB p a).length +
      (vList.filter fun a => sqStrikeB p (E - a)).length).sum)

private theorem tailBudget_eq_eval {A E H hSqrt z : ℕ} (hsq : H.sqrt = hSqrt)
    {rList : List ℕ} (hr : rList.Nodup) (sList : List ℕ) (hs : ∀ r ∈ sList, 0 < r) :
    tailBudget A E H z rList.toFinset sList.toFinset = tailBudgetEval E hSqrt z rList sList := by
  unfold tailBudget tailBudgetEval
  dsimp only
  rw [hsq]
  split_ifs with hle
  · rfl
  · have hv_set : wheelClear A E rList.toFinset sList.toFinset = (wheelClearList E rList sList).toFinset :=
      (wheelClearList_toFinset (A := A) rList sList hs).symm
    have hv_nodup : (wheelClearList E rList sList).Nodup := wheelClearList_nodup E hr sList
    have hd_nodup : ((genList hSqrt).filter fun p => Nat.blt z p).Nodup :=
      (genList_nodup hSqrt).filter _
    have hd_set : derivedGeneratorFinset hSqrt \ derivedGeneratorFinset z =
        ((genList hSqrt).filter fun p => Nat.blt z p).toFinset := by
      ext q
      rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_filter, ← List.mem_toFinset,
        genList_toFinset, mem_derivedGeneratorFinset_iff_prime, mem_derivedGeneratorFinset_iff_prime,
        Nat.blt_eq]
      constructor
      · rintro ⟨⟨hqle, hp⟩, hnot⟩
        exact ⟨⟨hqle, hp⟩, lt_of_not_ge fun hqz => hnot ⟨hqz, hp⟩⟩
      · rintro ⟨⟨hqle, hp⟩, hgt⟩
        exact ⟨⟨hqle, hp⟩, fun ⟨hqz, _⟩ => not_le_of_gt hgt hqz⟩
    rw [List.toFinset_card_of_nodup hr, ← wheelSeedsList_toFinset E rList sList,
      List.toFinset_card_of_nodup (wheelSeedsList_nodup E hr sList), hv_set, hd_set,
      List.sum_toFinset _ hd_nodup]
    congr 2
    have hmap : ∀ p ∈ (genList hSqrt).filter fun p => Nat.blt z p,
        ((wheelClearList E rList sList).toFinset.filter fun a => squareStrike A p a).card +
          ((wheelClearList E rList sList).toFinset.filter fun a => squareStrike A p (E - a)).card =
        ((wheelClearList E rList sList).filter fun a => sqStrikeB p a).length +
          ((wheelClearList E rList sList).filter fun a => sqStrikeB p (E - a)).length := by
      intro p hp
      have hpm : p ∈ derivedGeneratorFinset hSqrt := by
        rw [← genList_toFinset]; exact List.mem_toFinset.mpr (List.mem_filter.mp hp).1
      have hppos : 0 < p := (mem_derivedGeneratorFinset_iff_prime.mp hpm).2.pos
      have hside (f : ℕ → ℕ) :
          ((wheelClearList E rList sList).toFinset.filter fun a => squareStrike A p (f a)).card =
          ((wheelClearList E rList sList).filter fun a => sqStrikeB p (f a)).length := by
        have hfilt : ((wheelClearList E rList sList).toFinset.filter fun a => squareStrike A p (f a)) =
            ((wheelClearList E rList sList).filter fun a => sqStrikeB p (f a)).toFinset := by
          ext a
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter,
            sqStrikeB_iff (A := A) hppos]
        rw [hfilt, List.toFinset_card_of_nodup (hv_nodup.filter _)]
      rw [hside (fun a => a), hside (E - ·)]
    exact congrArg List.sum (List.map_congr_left hmap)

private def pulseFloorEval (E hSqrt z : ℕ) (rList sList : List ℕ) : ℕ :=
  let surv := rList.filter fun a => !((genList z).any fun p => sqStrikeB p a || sqStrikeB p (E - a))
  surv.length - tailBudgetEval E hSqrt z rList sList

private theorem pulseFloor_eq_eval {A E H hSqrt z : ℕ} (hsq : H.sqrt = hSqrt)
    {rList : List ℕ} (hr : rList.Nodup) (sList : List ℕ) (hs : ∀ r ∈ sList, 0 < r) :
    pulseFloor A E H z rList.toFinset sList.toFinset = pulseFloorEval E hSqrt z rList sList := by
  unfold pulseFloor pulseFloorEval
  dsimp only
  rw [tailBudget_eq_eval (A := A) hsq hr sList hs]
  congr 1
  have hsurv : rList.toFinset \ (cutoffPulseRows A z rList.toFinset id ∪
      cutoffPulseRows A z rList.toFinset (E - ·)) =
      (rList.filter fun a => !((genList z).any fun p => sqStrikeB p a || sqStrikeB p (E - a))).toFinset := by
    ext a
    simp only [cutoffPulseRows, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
      Bool.eq_false_iff, id_eq]
    refine and_congr_right fun haR => not_congr ?_
    rw [List.any_eq_true]
    constructor
    · rintro (⟨p, hpm, _, hl⟩ | ⟨p, hpm, _, hr'⟩)
      · have hppos : 0 < p := (mem_derivedGeneratorFinset_iff_prime.mp hpm).2.pos
        have hp : p ∈ genList z := List.mem_toFinset.mp (genList_toFinset z ▸ hpm)
        exact ⟨p, hp, (Bool.or_eq_true _ _).mpr (Or.inl ((sqStrikeB_iff (A := A) hppos).mpr hl))⟩
      · have hppos : 0 < p := (mem_derivedGeneratorFinset_iff_prime.mp hpm).2.pos
        have hp : p ∈ genList z := List.mem_toFinset.mp (genList_toFinset z ▸ hpm)
        exact ⟨p, hp, (Bool.or_eq_true _ _).mpr (Or.inr ((sqStrikeB_iff (A := A) hppos).mpr hr'))⟩
    · rintro ⟨p, hp, hhit⟩
      have hpm : p ∈ derivedGeneratorFinset z := by
        rw [← genList_toFinset]; exact List.mem_toFinset.mpr hp
      have hppos : 0 < p := (mem_derivedGeneratorFinset_iff_prime.mp hpm).2.pos
      rw [Bool.or_eq_true, sqStrikeB_iff (A := A) hppos, sqStrikeB_iff (A := A) hppos] at hhit
      rcases hhit with hl | hr'
      · exact Or.inl ⟨p, hpm, haR, hl⟩
      · exact Or.inr ⟨p, hpm, haR, hr'⟩
  rw [hsurv, List.toFinset_card_of_nodup (hr.filter _)]

/-- At E=120, the earlier prime 3 fires on both sides of (45,75).
The (5,5) raw cell has four rows, two veto incidences and three owned rows. -/
theorem target120_equal_owner_veto :
    let R := oddLowerHalf 120
    let J := rawJoint 30 120 R 5 5
    (J.card, vetoCount 30 J id 5 + vetoCount 30 J (120-·) 5, (cleanJoint 30 120 R 5 5).card)
      = (4, 2, 3) := by
  dsimp only
  have h5 : 0 < 5 := by norm_num
  have hR : oddLowerHalf 120 = (oddLowerHalfList 120).toFinset := (oddLowerHalfList_toFinset 120).symm
  have hJ : rawJoint 30 120 (oddLowerHalfList 120).toFinset 5 5 =
      (rawJointList 120 (oddLowerHalfList 120) 5 5).toFinset :=
    (rawJointList_toFinset h5 h5 _).symm
  have hJnd := rawJointList_nodup 120 (oddLowerHalfList_nodup 120) 5 5
  have hC : cleanJoint 30 120 (oddLowerHalfList 120).toFinset 5 5 =
      (cleanJointList 120 (oddLowerHalfList 120) 5 5).toFinset :=
    (cleanJointList_toFinset h5 h5 _).symm
  have hCnd := cleanJointList_nodup 120 (oddLowerHalfList_nodup 120) 5 5
  rw [hR, hJ, hC, List.toFinset_card_of_nodup hJnd, List.toFinset_card_of_nodup hCnd,
    vetoCount_eq_eval hJnd, vetoCount_eq_eval hJnd]
  rfl

/-- Physical pulse counts alone certify twelve unordered pairs at this target. -/
theorem target120_pulse_floor :
    pulseFloor 30 120 117 13 (oddLowerHalf 120) {3, 5, 7, 11} = 12 := by
  have hsq : Nat.sqrt 117 = 10 := nat_sqrt_eq (by norm_num) (by norm_num)
  have hS : ({3, 5, 7, 11} : Finset ℕ) = ([3, 5, 7, 11] : List ℕ).toFinset := by ext x; simp
  have hs : ∀ r ∈ ([3, 5, 7, 11] : List ℕ), 0 < r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  rw [← oddLowerHalfList_toFinset 120, hS,
    pulseFloor_eq_eval hsq (oddLowerHalfList_nodup 120) [3, 5, 7, 11] hs]
  rfl

/-- (3,25) is the sole residual row at E=28, z=3. The wheel removes the
row at its prime seed, and the separate seed term restores the tail budget. -/
theorem target28_wheel_seed_tail :
    let R := oddLowerHalf 28
    wheelSeeds 28 R {3} = {3} ∧ 3 ∉ wheelClear 30 28 R {3} ∧
      tailBudget 30 28 25 3 R {3} = 1 ∧ pulseFloor 30 28 25 3 R {3} = 2 ∧
      3 ∈ residualRows 30 28 R (derivedGeneratorFinset 3) := by
  dsimp only
  have hsq : Nat.sqrt 25 = 5 := nat_sqrt_eq (by norm_num) (by norm_num)
  have hS : ({3} : Finset ℕ) = ([3] : List ℕ).toFinset := by ext x; simp
  have hs : ∀ r ∈ ([3] : List ℕ), 0 < r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← oddLowerHalfList_toFinset 28, hS, ← wheelSeedsList_toFinset 28 (oddLowerHalfList 28) [3]]
    have heq : wheelSeedsList 28 (oddLowerHalfList 28) [3] = [3] := rfl
    rw [heq]
  · intro h
    have h3 := (Finset.mem_filter.mp h).2 3 (Finset.mem_singleton_self 3)
    exact h3.1 ((clockPulse_one_iff (by norm_num : 0 < 3)).mpr (by norm_num))
  · rw [← oddLowerHalfList_toFinset 28, hS,
      tailBudget_eq_eval hsq (oddLowerHalfList_nodup 28) [3] hs]
    rfl
  · rw [← oddLowerHalfList_toFinset 28, hS,
      pulseFloor_eq_eval hsq (oddLowerHalfList_nodup 28) [3] hs]
    rfl
  · rw [mem_residualRows_iff (by norm_num) _ _ (by norm_num) (by norm_num)]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩,
      fun h => absurd (by norm_num) h, ?_, Or.inr (by norm_num)⟩
    intro _ hmem
    obtain ⟨hle, hpr⟩ := mem_derivedGeneratorFinset_iff_prime.mp hmem
    have hd := Nat.minFac_dvd (28 - 3)
    have h2 : 2 ≤ (28 - 3).minFac := hpr.two_le
    interval_cases (28 - 3).minFac <;> norm_num at hd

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
