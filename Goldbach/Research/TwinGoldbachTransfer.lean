module

public import Goldbach.Research.CatalanCorrelatedOwners
public import LimitsAndBounds.UniversalExactSpeciesDensities
public import TwinPrimes.TwinSegmentRelayAndBisection

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TwinGoldbachTransfer

@[expose] public section

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open CatalanCorrelatedOwners (squareStrike cutoffPulseRows readPair)
open PairedFTDMWave (clockPulse clockPulse_eq)
open FlickerFTDMTransmission (frameWinners pairedRead_at)
open ForwardBitmapStepping (mem_frameWinners)
open TwinPrimes.TwinWaveFunctions (TwinAt)
open TwinPrimes.TwinSegmentRelayAndBisection (twinCandidates twinSurvivors)
open TwinPrimes.TwinReciprocalSegmentReduction (cofactorMaskForbiddenSet semiprimeRailLower semiprimeRailSideOf)
open ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 classify5Tuple exactSpeciesOf)
open Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)
open LimitsAndBounds.GPFownershipRules (bigOmega_mul_prime_gpf bigOmega_prime_eq_one bigOmega_eq_one_imp_prime)

/-! The functions f and g give physical endpoint addresses for the same candidate.
At a fixed source a double hit removes that candidate once. -/

def cleared (A z : ℕ) (R : Finset ℕ) (f g : ℕ → ℕ) : Finset ℕ :=
  R \ (cutoffPulseRows A z R f ∪ cutoffPulseRows A z R g)

def sourceHits (A : ℕ) (V : Finset ℕ) (f g : ℕ → ℕ) (q : ℕ) : Finset ℕ :=
  V.filter fun x => squareStrike A q (f x) ∨ squareStrike A q (g x)

/-- Count the later strikes only on rows still present after both proper head screens. -/
def clippedFloor (A H z : ℕ) (R : Finset ℕ) (f g : ℕ → ℕ) : ℕ :=
  let V := cleared A z R f g
  V.card - ∑ q ∈ derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z, (sourceHits A V f g q).card

/-- On the outer cone the lower endpoint of every head survivor lies below
the square of the first possible tail source. Only the upper address can fire there. -/
theorem clippedFloor_eq_upper_tail {A H z b : ℕ} (R : Finset ℕ) (f g : ℕ → ℕ)
    (hfirst : ∀ q ∈ derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z, b ≤ q)
    (hsmall : ∀ x ∈ cleared A z R f g, f x < b^2) :
    let V := cleared A z R f g
    clippedFloor A H z R f g =
      V.card - ∑ q ∈ derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z,
        (V.filter fun x => squareStrike A q (g x)).card := by
  intro V
  apply congrArg (V.card - ·)
  apply Finset.sum_congr rfl
  intro q hq
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x hx
  have hlu := hsmall x hx
  have hsq := Nat.pow_le_pow_left (hfirst q hq) 2
  have hmiss : ¬ squareStrike A q (f x) := fun h => by have := h.1; omega
  exact or_iff_right hmiss

private theorem prime_misses {A n q : ℕ} (hn : n.Prime) (hq : q.Prime) :
    ¬ squareStrike A q n := by
  rintro ⟨hs, hh⟩
  have hd : q ∣ n := by simpa [clockPulse_eq hq.pos] using hh
  have he := (Nat.prime_dvd_prime_iff_eq hq hn).mp hd
  have hlt : q < q^2 := by nlinarith [hq.two_le]
  omega

private theorem least_strike {A H n : ℕ} (hn : 2 ≤ n) (hb : n ≤ H) (hc : ¬ n.Prime) :
    n.minFac ∈ derivedGeneratorFinset H.sqrt ∧ squareStrike A n.minFac n := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hs : n.minFac^2 ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hc
  have hh := Nat.le_sqrt.mpr (by simpa only [sq] using hs.trans hb)
  exact ⟨mem_derivedGeneratorFinset_iff_prime.mpr ⟨hh, hp⟩, hs,
    by simp [clockPulse_eq hp.pos, Nat.minFac_dvd]⟩

/-- The square-root tail union removes exactly the remaining composite rows.
Both endpoints may use any address map satisfying the physical bounds. -/
theorem tail_survivors_eq {A H z : ℕ} (R : Finset ℕ) (f g : ℕ → ℕ)
    (hr : ∀ x ∈ R, (2 ≤ f x ∧ f x ≤ H) ∧ (2 ≤ g x ∧ g x ≤ H)) :
    let V := cleared A z R f g
    let D := derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z
    V \ D.biUnion (sourceHits A V f g) = R.filter fun x => (f x).Prime ∧ (g x).Prime := by
  intro V D
  ext x
  constructor
  · intro hx
    obtain ⟨hv, htail⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hR, hn⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hf, hg⟩ := hr x hR
    have hclear (q : ℕ) (hq : q ∈ derivedGeneratorFinset H.sqrt)
        (hit : squareStrike A q (f x) ∨ squareStrike A q (g x)) : False := by
      by_cases hhead : q ∈ derivedGeneratorFinset z
      · apply hn
        exact Finset.mem_union.mpr (hit.imp
          (fun h => Finset.mem_biUnion.mpr ⟨q, hhead, Finset.mem_filter.mpr ⟨hR, h⟩⟩)
          (fun h => Finset.mem_biUnion.mpr ⟨q, hhead, Finset.mem_filter.mpr ⟨hR, h⟩⟩))
      · exact htail (Finset.mem_biUnion.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hq, hhead⟩,
          Finset.mem_filter.mpr ⟨hv, hit⟩⟩)
    refine Finset.mem_filter.mpr ⟨hR, ?_, ?_⟩
    · by_contra hc
      obtain ⟨hp, hs⟩ := least_strike (A := A) hf.1 hf.2 hc
      exact hclear _ hp (Or.inl hs)
    · by_contra hc
      obtain ⟨hp, hs⟩ := least_strike (A := A) hg.1 hg.2 hc
      exact hclear _ hp (Or.inr hs)
  · intro hx
    obtain ⟨hR, hf, hg⟩ := Finset.mem_filter.mp hx
    have miss (u : ℕ → ℕ) (hp : (u x).Prime) : x ∉ cutoffPulseRows A z R u := by
      intro hh
      obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hh
      exact prime_misses hp (mem_derivedGeneratorFinset_iff_prime.mp hq).2 (Finset.mem_filter.mp hv).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hR, fun h => (Finset.mem_union.mp h).elim (miss f hf) (miss g hg)⟩, ?_⟩
    intro h
    obtain ⟨q, hq, hh⟩ := Finset.mem_biUnion.mp h
    have hp := (mem_derivedGeneratorFinset_iff_prime.mp (Finset.mem_sdiff.mp hq).1).2
    exact (Finset.mem_filter.mp hh).2.elim (prime_misses hf hp) (prime_misses hg hp)

theorem clippedFloor_le_pairs {A H z : ℕ} (R : Finset ℕ) (f g : ℕ → ℕ)
    (hr : ∀ x ∈ R, (2 ≤ f x ∧ f x ≤ H) ∧ (2 ≤ g x ∧ g x ≤ H)) :
    clippedFloor A H z R f g ≤ (R.filter fun x => (f x).Prime ∧ (g x).Prime).card := by
  let V := cleared A z R f g
  let D := derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z
  let hits := sourceHits A V f g
  have hsub : D.biUnion hits ⊆ V := by
    intro x hx
    obtain ⟨_, _, hh⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hh).1
  rw [← tail_survivors_eq (A := A) (z := z) R f g hr]
  change V.card - (∑ q ∈ D, (hits q).card) ≤ (V \ D.biUnion hits).card
  rw [Finset.card_sdiff_of_subset hsub]
  exact Nat.sub_le_sub_left Finset.card_biUnion_le _

/-- TwinPrimesv2 R6 receiver on the structural carrier of the existing twin library. -/
theorem clippedFloor_le_twinSurvivors (A z W lo hi : ℕ) (hlo : 2 ≤ lo) :
    clippedFloor A (hi+2) z (twinCandidates W lo hi) id (·+2) ≤ (twinSurvivors W lo hi).card := by
  classical
  unfold twinSurvivors
  have heq : (twinCandidates W lo hi).filter TwinAt =
      (twinCandidates W lo hi).filter (fun x => x.Prime ∧ (x+2).Prime) :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [heq]
  apply clippedFloor_le_pairs (f := id) (g := (·+2))
  intro x hx
  obtain ⟨hxlo, hxhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  dsimp
  omega

/-- The count belongs to the chosen lower coordinates of the native Goldbach frame. -/
theorem clippedFloor_le_frame_rows {A E H z : ℕ} (hA : 0 < A) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 2 (E/2)) (hH : ∀ a ∈ R, a ≤ H ∧ E-a ≤ H) :
    clippedFloor A H z R id (E-·) ≤ (R ∩ frameWinners A E).card := by
  have hf := clippedFloor_le_pairs (A := A) (H := H) (z := z) R id (E-·) (by
    intro a ha
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hR ha)
    exact ⟨⟨hl, (hH a ha).1⟩, by omega, (hH a ha).2⟩)
  apply hf.trans
  apply Finset.card_le_card
  intro a ha
  obtain ⟨haR, hl, hu⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_inter.mpr ⟨haR, (mem_frameWinners hA).mpr ⟨Finset.mem_Icc.mp (hR haR), hl, hu⟩⟩

/-- Place the clipped pulse floor on the assigned P(n+1) forward MUR step. -/
theorem clippedFloor_le_oriented_hits {A P Q s H z : ℕ} (hA : 0 < A) (hp : P.Prime)
    (h3 : 3 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q) (hstop : P+3+2*s ≤ Q+1)
    (R : Finset ℕ) (hR : R ⊆ Finset.Icc 2 ((P+3+2*s)/2))
    (hH : ∀ a ∈ R, a ≤ H ∧ P+3+2*s-a ≤ H) :
    clippedFloor A H z R id (P+3+2*s-·) ≤
      ((ForwardBitmapStepping.shiftedOverlapHits P s).filter fun j =>
        ForwardBitmapStepping.oddSlot (s+j) ≤ P-2*j).card := by
  have hf := (clippedFloor_le_frame_rows (z := z) hA R hR hH).trans
    (Finset.card_le_card Finset.inter_subset_right)
  rw [← ForwardBitmapStepping.forward_eq_frameWinners hA hp h3 hQ hstop] at hf
  exact hf.trans Finset.card_image_le

/-- On the shared lower coordinates, the upper complement advances by two. -/
def carried (A E : ℕ) : Finset ℕ := (frameWinners A (E+2)).filter fun a => a ≤ E/2

def retained (A E : ℕ) : Finset ℕ := (carried A E).filter fun a => a ∈ frameWinners A E

def released (A E : ℕ) : Finset ℕ := (carried A E).filter fun a => a ∉ frameWinners A E

def entrants (A E : ℕ) : Finset ℕ := (frameWinners A (E+2)).filter fun a => ¬ a ≤ E/2

theorem mem_retained_iff_twin {A E a : ℕ} (hA : 0 < A) :
    a ∈ retained A E ↔ (2 ≤ a ∧ a ≤ E/2) ∧ a.Prime ∧ TwinAt (E-a) := by
  simp only [retained, carried, Finset.mem_filter, mem_frameWinners hA, TwinAt]
  by_cases ha : a ≤ E/2
  · have hnew : a ≤ (E+2)/2 := by omega
    simp [ha, show E+2-a = (E-a)+2 by omega]
    tauto
  · simp [ha]

theorem mem_released {A E a : ℕ} (hA : 0 < A) :
    a ∈ released A E ↔ (2 ≤ a ∧ a ≤ E/2) ∧ a.Prime ∧ ¬ (E-a).Prime ∧ ((E-a)+2).Prime := by
  simp only [released, carried, Finset.mem_filter, mem_frameWinners hA]
  by_cases ha : a ≤ E/2
  · have hnew : a ≤ (E+2)/2 := by omega
    simp [ha, show E+2-a = (E-a)+2 by omega]
    tauto
  · simp [ha]

theorem mem_entrants_even {A M a : ℕ} (hA : 0 < A) :
    a ∈ entrants A (2*M) ↔ a = M+1 ∧ (M+1).Prime := by
  simp only [entrants, Finset.mem_filter, mem_frameWinners hA]
  constructor
  · rintro ⟨⟨⟨_, h₁⟩, hp, _⟩, h₂⟩
    have he : a = M+1 := by omega
    exact ⟨he, he ▸ hp⟩
  · rintro ⟨rfl, hp⟩
    refine ⟨⟨⟨hp.two_le, by omega⟩, hp, ?_⟩, by omega⟩
    simpa only [show 2*M+2-(M+1) = M+1 by omega] using hp

/-- Track A ET4 transport of the physical rectangle product with lower coordinate fixed. -/
theorem rectangle_on_transfer {E a : ℕ} (h : ℕ) (ha : a ≤ E) :
    a*(E+h-a) = a*(E-a)+h*a := by
  rw [show E+h-a = (E-a)+h by omega]
  ring

/-- A release crosses into order two on the moving semiprime-witness parabola. -/
theorem released_iff_rectangle_orders {A E a : ℕ} (hA : 0 < A)
    (hwin : 2 ≤ a ∧ a ≤ E/2) (hp : a.Prime) :
    a ∈ released A E ↔ bigOmega (a*(E-a)) ≠ 2 ∧ bigOmega (a*(E+2-a)) = 2 := by
  have hrect {b : ℕ} (hb : 2 ≤ b) : bigOmega (a*b) = 2 ↔ b.Prime := by
    rw [bigOmega_mul_prime_gpf hp (by omega)]
    exact ⟨fun h => bigOmega_eq_one_imp_prime hb (by omega),
      fun h => by rw [bigOmega_prime_eq_one h]⟩
  rw [ne_eq, hrect (by omega : 2 ≤ E-a), hrect (by omega : 2 ≤ E+2-a),
    show E+2-a = (E-a)+2 by omega, mem_released hA]
  simp [hwin, hp]

/-- Read the old upper endpoint on the borrowed quotient and divisor grid. -/
abbrev oldUpper (A E a : ℕ) := (readPair A E a).2

def releaseKey (A E a : ℕ) : ℕ × ExactSpecies14 :=
  ((oldUpper A E a).lpfDivisor, (oldUpper A E a).species14)

theorem released_owner_cofactor {A E a : ℕ} (hA : 0 < A) (ha : a ∈ released A E) :
    let u := oldUpper A E a
    u.lpfDivisor = (E-a).minFac ∧ u.lpfCofactor = (E-a)/(E-a).minFac ∧
      u.lpfDivisor*u.lpfCofactor = E-a ∧ u.lpfDivisor^2 ≤ E-a := by
  obtain ⟨⟨hl, hm⟩, _, hc, _⟩ := (mem_released hA).mp ha
  obtain ⟨hf, hk, hmul⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div
    (by omega : 2 ≤ E-a)
  simp only [oldUpper, readPair, pairedRead_at hA (by omega : a ≤ E)]
  change _ ∧ _ ∧ _ ∧ (Topologies.Domains.PvenDomains.unitYV4 (E-a))^2 ≤ E-a
  exact ⟨hf, hk, hmul, by simpa only [hf, sq] using Nat.minFac_sq_le_self (by omega) hc⟩

/-- A square at least four can move to a prime two places later only on the zero rail modulo three. -/
theorem three_dvd_root_of_prime_square_add_two {t : ℕ} (ht : 2 ≤ t) (hp : (t^2+2).Prime) :
    3 ∣ t := by
  by_contra hn
  have hr : t%3 = 1 ∨ t%3 = 2 := by omega
  have hs : t^2%3 = 1 := by
    rw [Nat.pow_mod]
    rcases hr with h | h <;> rw [h]
  have hd : 3 ∣ t^2+2 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hs])
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  nlinarith

/-- The same obstruction applies to every positive even exponent of a prime base. -/
theorem prime_even_power_release_base {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hnext : (p^(m*2)+2).Prime) : p = 3 := by
  rw [pow_mul] at hnext
  have ht : 2 ≤ p^m := by
    calc
      2 ≤ p := hp.two_le
      _ = p^1 := (pow_one p).symm
      _ ≤ p^m := Nat.pow_le_pow_right hp.pos hm
  have hd := Nat.prime_three.dvd_of_dvd_pow (three_dvd_root_of_prime_square_add_two ht hnext)
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm

/-- The received SQ-A label at a released old endpoint is possible exactly at nine. -/
theorem released_sqA_iff_nine {A E a : ℕ} (hA : 0 < A) (ha : a ∈ released A E) :
    (oldUpper A E a).species14 = .SQ_A ↔ E-a = 9 := by
  obtain ⟨⟨hlo, hmid⟩, _, _, hnext⟩ := (mem_released hA).mp ha
  have hn : 1 ≤ E-a := by omega
  have hread : (oldUpper A E a).species14 = exactSpeciesOf (E-a) := by
    simp only [oldUpper, readPair, pairedRead_at hA (by omega : a ≤ E)]
    change classify5Tuple (FTDM_Orthogonal_WaveModulator.ExactRSCBridge.bandDecodedIndexedRSC5 _) = _
    rw [(FTDM_Orthogonal_WaveModulator.ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hn).1]
    rfl
  rw [hread, LimitsAndBounds.UniversalExactSpeciesDensities.single_prime_power_species_iff.2.1]
  constructor
  · rintro ⟨p, hp, hsq⟩
    rw [hsq] at hnext
    have hthree := three_dvd_root_of_prime_square_add_two hp.two_le hnext
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hthree
    simpa [← he] using hsq
  · intro h
    exact ⟨3, Nat.prime_three, h⟩

/-- On even targets, the complete list of old prime-square releases is
(12,3), (14,5), (16,7), in (target, fixed lower prime) coordinates. -/
theorem released_sqA_even_iff {A E a : ℕ} (hA : 0 < A) (hE : E%2 = 0) :
    a ∈ released A E ∧ (oldUpper A E a).species14 = .SQ_A ↔
      E = a+9 ∧ (a = 3 ∨ a = 5 ∨ a = 7) := by
  constructor
  · rintro ⟨ha, hs⟩
    have hu := (released_sqA_iff_nine hA ha).mp hs
    obtain ⟨⟨hl, hm⟩, hp, _, _⟩ := (mem_released hA).mp ha
    refine ⟨by omega, ?_⟩
    have hb : a ≤ 9 := by omega
    have ho : a%2 = 1 := by omega
    clear ha hs hu hm hE
    interval_cases a <;> norm_num at *
  · rintro ⟨rfl, h⟩
    have hr : a ∈ released A (a+9) := by
      apply (mem_released hA).mpr
      rcases h with rfl | rfl | rfl <;> decide
    exact ⟨hr, (released_sqA_iff_nine hA hr).mpr (by omega)⟩

/-- Every destination winner is retained, released by one old owner/species
cell, or admitted at the new midpoint. The full species label is kept as received. -/
theorem next_frame_partition (A E : ℕ) :
    let N := released A E
    (frameWinners A (E+2)).card = (retained A E).card +
      (∑ k ∈ N.image (releaseKey A E), (N.filter fun a => releaseKey A E a = k).card) +
      (entrants A E).card := by
  intro N
  rw [← Finset.card_eq_sum_card_image (releaseKey A E) N]
  have h₁ := (frameWinners A (E+2)).card_filter_add_card_filter_not (fun a => a ≤ E/2)
  have h₂ := (carried A E).card_filter_add_card_filter_not (fun a => a ∈ frameWinners A E)
  change (carried A E).card + (entrants A E).card = _ at h₁
  change (retained A E).card + N.card = _ at h₂
  omega

/-- The original R3 plus-two cofactor mask looks at the same moving upper
endpoint as the Goldbach step. Earlier primes cannot divide the old product
on this prime-cofactor rail. The mod-3 condition fixes the R3 orientation. -/
theorem r3_plus_mask_iff_pulse {A q k r : ℕ} (K : Finset ℕ) (hq : q.Prime)
    (hk : k.Prime) (hr : r.Prime) (hrq : r < q) (hqk : q ≤ k) (hside : (q*k)%3 = 2) :
    k ∈ cofactorMaskForbiddenSet q r K ↔ k ∈ K ∧ clockPulse A r 1 (q*k+2) = 1 := by
  have hnq : ¬ r ∣ q := fun h => hrq.ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)
  have hnk : ¬ r ∣ k := fun h => (hrq.trans_le hqk).ne ((Nat.prime_dvd_prime_iff_eq hr hk).mp h)
  have hn : ¬ r ∣ q*k := fun h => (hr.dvd_mul.mp h).elim hnq hnk
  simp [cofactorMaskForbiddenSet, semiprimeRailLower, semiprimeRailSideOf, hside, hn, clockPulse_eq hr.pos]

/-- Given a raw depth-one strike at E-qk, the moving upper endpoint fires at
the same prime precisely when it divides the destination target. -/
theorem cofactor_double_strike_iff {A E q k r : ℕ} (hr : r.Prime) (hclip : q*k ≤ E)
    (hl : clockPulse A r 1 (E-q*k) = 1) :
    clockPulse A r 1 (q*k+2) = 1 ↔ r ∣ E+2 := by
  have hd : r ∣ E-q*k := by simpa [clockPulse_eq hr.pos] using hl
  have he : E+2 = (E-q*k)+(q*k+2) := by omega
  simp [clockPulse_eq hr.pos, he, Nat.dvd_add_right hd]

/-- When the old owner q divides E, its only possible new prime lower endpoint is q itself. -/
theorem cofactor_target_divisor_seed {E q k : ℕ} (hq : q.Prime) (he : q ∣ E)
    (hl : (E-q*k).Prime) : E-q*k = q :=
  ((Nat.prime_dvd_prime_iff_eq hq hl).mp (Nat.dvd_sub he (dvd_mul_right q k))).symm

private theorem minFac_on_owner_ray {q k : ℕ} (hq : q.Prime) (hk : 2 ≤ k)
    (hfirst : q ≤ k.minFac) : (q*k).minFac = q := by
  let r := (q*k).minFac
  have hr : r.Prime := Nat.minFac_prime (by nlinarith [hq.two_le])
  have hle : r ≤ q := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q k)
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (q*k)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp h
  · exact le_antisymm hle (hfirst.trans (Nat.minFac_le_of_dvd hr.two_le h))

/-- Evaluate both new endpoint strikes on the old cofactor coordinate k.
Every certified row is a distinct release with the old FTDM owner q.
A composite cofactor is allowed when q is still the least factor. -/
theorem cofactor_floor_le_released {A E H z q : ℕ} (hA : 0 < A) (hq : q.Prime)
    (K : Finset ℕ) (hK : ∀ k ∈ K, (2 ≤ k ∧ q ≤ k.minFac) ∧
      (2 ≤ E-q*k ∧ E-q*k ≤ E/2) ∧ E-q*k ≤ H ∧ q*k+2 ≤ H) :
    clippedFloor A H z K (fun k => E-q*k) (fun k => q*k+2) ≤
      ((released A E).filter fun a => (oldUpper A E a).lpfDivisor = q).card := by
  let f := fun k => E-q*k
  let g := fun k => q*k+2
  let wins := K.filter fun k => (f k).Prime ∧ (g k).Prime
  have hfloor : clippedFloor A H z K f g ≤ wins.card := clippedFloor_le_pairs K f g (by
    intro k hk
    obtain ⟨_, ⟨hl, _⟩, hH, huH⟩ := hK k hk
    exact ⟨⟨hl, hH⟩, by dsimp [g]; omega, huH⟩)
  apply hfloor.trans
  apply Finset.card_le_card_of_injOn f
  · intro k h
    obtain ⟨hk, hl, hu⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨h₂, hfirst⟩, ⟨hlo, hmid⟩, _, _⟩ := hK k hk
    have hold : E-f k = q*k := by dsimp [f]; omega
    have hrel : f k ∈ released A E := (mem_released hA).mpr ⟨⟨hlo, hmid⟩, hl,
      hold ▸ Nat.not_prime_mul hq.ne_one (by omega), hold ▸ hu⟩
    have ho := (released_owner_cofactor hA hrel).1
    exact Finset.mem_filter.mpr ⟨hrel, ho.trans (hold ▸ minFac_on_owner_ray hq h₂ hfirst)⟩
  · intro k hk l hl heq
    have ha := (hK k (Finset.mem_filter.mp hk).1).2.1.1
    have hb := (hK l (Finset.mem_filter.mp hl).1).2.1.1
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    dsimp [f] at heq
    omega

/-- Add the cofactor bounds without double counting releases from distinct owners. -/
theorem sum_cofactor_floors_le_released {A E H z : ℕ} (hA : 0 < A) (Q : Finset ℕ)
    (K : ℕ → Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (hK : ∀ q ∈ Q, ∀ k ∈ K q,
      (2 ≤ k ∧ q ≤ k.minFac) ∧ (2 ≤ E-q*k ∧ E-q*k ≤ E/2) ∧ E-q*k ≤ H ∧ q*k+2 ≤ H) :
    ∑ q ∈ Q, clippedFloor A H z (K q) (fun k => E-q*k) (fun k => q*k+2) ≤
      (released A E).card := by
  apply (Finset.sum_le_sum (fun q hq => cofactor_floor_le_released hA (hQ q hq) (K q) (hK q hq))).trans
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- All old odd lower coordinates whose composite upper partner has first owner q,
indexed by its cofactor. Selection uses only the old product and the physical half-window. -/
def oddOwnerCofactors (E q : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (E/q)).filter fun k =>
    q ≤ k.minFac ∧ (2 ≤ E-q*k ∧ E-q*k ≤ E/2) ∧ (E-q*k)%2 = 1

/-- One fully specified release budget, obtained before testing either destination endpoint for primality. -/
def oddReleaseFloor (A E z : ℕ) : ℕ :=
  ∑ q ∈ derivedGeneratorFinset E.sqrt,
    clippedFloor A (E+2) z (oddOwnerCofactors E q) (fun k => E-q*k) (fun k => q*k+2)

theorem oddReleaseFloor_le_released {A E z : ℕ} (hA : 0 < A) :
    oddReleaseFloor A E z ≤ (released A E).card := by
  apply sum_cofactor_floors_le_released hA
  · exact fun _ hq => (mem_derivedGeneratorFinset_iff_prime.mp hq).2
  · intro q _ k hk
    obtain ⟨hb, hfirst, hwin, _⟩ := Finset.mem_filter.mp hk
    exact ⟨⟨(Finset.mem_Icc.mp hb).1, hfirst⟩, hwin, by omega, by omega⟩

/-- A positive owner-cofactor budget certifies destination winners even on a
step with no retained twin pair. The two additional terms are exact. -/
theorem next_frame_lower_bound {A E H z : ℕ} (hA : 0 < A) (Q : Finset ℕ)
    (K : ℕ → Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (hK : ∀ q ∈ Q, ∀ k ∈ K q,
      (2 ≤ k ∧ q ≤ k.minFac) ∧ (2 ≤ E-q*k ∧ E-q*k ≤ E/2) ∧ E-q*k ≤ H ∧ q*k+2 ≤ H) :
    (retained A E).card +
      (∑ q ∈ Q, clippedFloor A H z (K q) (fun k => E-q*k) (fun k => q*k+2)) +
      (entrants A E).card ≤ (frameWinners A (E+2)).card := by
  have h := sum_cofactor_floors_le_released (z := z) hA Q K hQ hK
  have hpartition := next_frame_partition A E
  dsimp only at hpartition
  rw [← Finset.card_eq_sum_card_image] at hpartition
  omega

/-- R6 pilot on [501,700], with both physical endpoints bounded by 702. -/
theorem twin_pilot_clipped_floors :
    let R := twinCandidates 30 501 700
    (clippedFloor 30 702 5 R id (·+2), clippedFloor 30 702 17 R id (·+2)) = (2, 6) := by
  decide +kernel

/-- At 68 → 70 the 3-ray includes the composite cofactor 15 giving 45 → 47. -/
theorem target68_owner_floors :
    (clippedFloor 30 67 7 {13,15,17,19} (fun k => 68-3*k) (fun k => 3*k+2),
     clippedFloor 30 67 7 {13} (fun k => 68-5*k) (fun k => 5*k+2)) = (4, 1) := by
  decide +kernel

/-- Using all eligible old cofactors and head cutoff two also certifies the five destination winners. -/
theorem target70_five_from_cofactors : 5 ≤ (frameWinners 30 70).card := by
  have hn : oddReleaseFloor 30 68 2 = 5 := by decide +kernel
  have hf := oddReleaseFloor_le_released (E := 68) (z := 2) (by decide : 0 < 30)
  rw [hn] at hf
  have hs : released 30 68 ⊆ frameWinners 30 70 :=
    fun _ ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  exact hf.trans (Finset.card_le_card hs)

/-- A higher square survives the modular-three test and releases on this step, 81 → 83. -/
theorem target110_fourth_power_release : 29 ∈ released 30 110 := by
  rw [mem_released (by decide : 0 < 30)]
  decide +kernel

end

end ExactFlickerTheorem.Goldbach.Research.TwinGoldbachTransfer
