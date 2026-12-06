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
  have hmiss : ¬ squareStrike A q (f x) := fun h => not_lt_of_ge (hsq.trans h.1) hlu
  exact or_iff_right hmiss

private theorem prime_misses {A n q : ℕ} (hn : n.Prime) (hq : q.Prime) :
    ¬ squareStrike A q n := by
  rintro ⟨hs, hh⟩
  have hd : q ∣ n := by simpa [clockPulse_eq hq.pos] using hh
  have he := (Nat.prime_dvd_prime_iff_eq hq hn).mp hd
  have hlt : q < q^2 := by nlinarith [hq.two_le]
  rw [← he] at hs
  exact not_lt_of_ge hs hlt

private theorem least_strike {A H n : ℕ} (hn : 2 ≤ n) (hb : n ≤ H) (hc : ¬ n.Prime) :
    n.minFac ∈ derivedGeneratorFinset H.sqrt ∧ squareStrike A n.minFac n := by
  have hp := Nat.minFac_prime (show n ≠ 1 by linarith)
  have hs : n.minFac^2 ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith : 0 < n) hc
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
  exact ⟨⟨hlo.trans hxlo, hxhi.trans (Nat.le_add_right hi 2)⟩,
    ⟨Nat.le_add_left 2 x, Nat.add_le_add_right hxhi 2⟩⟩

private theorem le_of_le_half {E a : ℕ} (ha : a ≤ E / 2) : a ≤ E :=
  ha.trans (Nat.div_le_self E 2)

private theorem le_sub_of_le_half {E a : ℕ} (ha : a ≤ E / 2) : a ≤ E - a := by
  have hm : 2 * (E / 2) ≤ E := Nat.mul_div_le E 2
  exact Nat.le_sub_of_add_le (by linarith)

/-- The count belongs to the chosen lower coordinates of the native Goldbach frame. -/
theorem clippedFloor_le_frame_rows {A E H z : ℕ} (hA : 0 < A) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 2 (E/2)) (hH : ∀ a ∈ R, a ≤ H ∧ E-a ≤ H) :
    clippedFloor A H z R id (E-·) ≤ (R ∩ frameWinners A E).card := by
  have hf := clippedFloor_le_pairs (A := A) (H := H) (z := z) R id (E-·) (by
    intro a ha
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hR ha)
    exact ⟨⟨hl, (hH a ha).1⟩, hl.trans (le_sub_of_le_half hu), (hH a ha).2⟩)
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
  · have hnew : a ≤ (E+2)/2 := ha.trans (Nat.div_le_div_right (Nat.le_add_right E 2))
    simp [ha, show E+2-a = (E-a)+2 from Nat.sub_add_comm (le_of_le_half ha)]
    tauto
  · simp [ha]

theorem mem_released {A E a : ℕ} (hA : 0 < A) :
    a ∈ released A E ↔ (2 ≤ a ∧ a ≤ E/2) ∧ a.Prime ∧ ¬ (E-a).Prime ∧ ((E-a)+2).Prime := by
  simp only [released, carried, Finset.mem_filter, mem_frameWinners hA]
  by_cases ha : a ≤ E/2
  · have hnew : a ≤ (E+2)/2 := ha.trans (Nat.div_le_div_right (Nat.le_add_right E 2))
    simp [ha, show E+2-a = (E-a)+2 from Nat.sub_add_comm (le_of_le_half ha)]
    tauto
  · simp [ha]

theorem mem_entrants_even {A M a : ℕ} (hA : 0 < A) :
    a ∈ entrants A (2*M) ↔ a = M+1 ∧ (M+1).Prime := by
  have hd1 : (2 * M) / 2 = M := Nat.mul_div_cancel_left M Nat.two_pos
  have hd2 : (2 * M + 2) / 2 = M + 1 := by
    rw [show 2 * M + 2 = 2 * (M + 1) by ring, Nat.mul_div_cancel_left _ Nat.two_pos]
  simp only [entrants, Finset.mem_filter, mem_frameWinners hA, hd1, hd2]
  constructor
  · rintro ⟨⟨⟨_, h₁⟩, hp, _⟩, h₂⟩
    have he : a = M+1 := le_antisymm h₁ (Nat.succ_le_of_lt (lt_of_not_ge h₂))
    exact ⟨he, he ▸ hp⟩
  · rintro ⟨rfl, hp⟩
    refine ⟨⟨⟨hp.two_le, le_rfl⟩, hp, ?_⟩, Nat.not_succ_le_self M⟩
    simpa only [show 2*M+2-(M+1) = M+1 from Nat.sub_eq_of_eq_add (by ring)] using hp

/-- Track A ET4 transport of the physical rectangle product with lower coordinate fixed. -/
theorem rectangle_on_transfer {E a : ℕ} (h : ℕ) (ha : a ≤ E) :
    a*(E+h-a) = a*(E-a)+h*a := by
  rw [show E+h-a = (E-a)+h from Nat.sub_add_comm ha]
  ring

/-- A release crosses into order two on the moving semiprime-witness parabola. -/
theorem released_iff_rectangle_orders {A E a : ℕ} (hA : 0 < A)
    (hwin : 2 ≤ a ∧ a ≤ E/2) (hp : a.Prime) :
    a ∈ released A E ↔ bigOmega (a*(E-a)) ≠ 2 ∧ bigOmega (a*(E+2-a)) = 2 := by
  have hrect {b : ℕ} (hb : 2 ≤ b) : bigOmega (a*b) = 2 ↔ b.Prime := by
    rw [bigOmega_mul_prime_gpf hp (by linarith : 1 ≤ b)]
    exact ⟨fun h => bigOmega_eq_one_imp_prime hb (by linarith),
      fun h => by rw [bigOmega_prime_eq_one h]⟩
  have hsub : E + 2 - a = (E - a) + 2 := Nat.sub_add_comm (le_of_le_half hwin.2)
  have hge : 2 ≤ E - a := hwin.1.trans (le_sub_of_le_half hwin.2)
  rw [ne_eq, hsub, hrect hge, hrect (hge.trans (Nat.le_add_right (E - a) 2)), mem_released hA]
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
  have hge : 2 ≤ E - a := hl.trans (le_sub_of_le_half hm)
  obtain ⟨hf, hk, hmul⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hge
  simp only [oldUpper, readPair, pairedRead_at hA (le_of_le_half hm)]
  change _ ∧ _ ∧ _ ∧ (Topologies.Domains.PvenDomains.unitYV4 (E-a))^2 ≤ E-a
  exact ⟨hf, hk, hmul, by simpa only [hf, sq] using Nat.minFac_sq_le_self (lt_of_lt_of_le Nat.two_pos hge) hc⟩

/-- A square at least four can move to a prime two places later only on the zero rail modulo three. -/
theorem three_dvd_root_of_prime_square_add_two {t : ℕ} (ht : 2 ≤ t) (hp : (t^2+2).Prime) :
    3 ∣ t := by
  by_contra hn
  have hr : t%3 = 1 ∨ t%3 = 2 := by
    have hlt : t % 3 < 3 := Nat.mod_lt t (Nat.succ_pos 2)
    have hne : t % 3 ≠ 0 := fun h0 => hn (Nat.dvd_of_mod_eq_zero h0)
    match h : t % 3 with
    | 0 => exact False.elim (hne h)
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr rfl
    | n + 3 => exact False.elim (by rw [h] at hlt; linarith)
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
  have hn : 1 ≤ E-a := le_trans (by norm_num : 1 ≤ 2) (hlo.trans (le_sub_of_le_half hmid))
  have hread : (oldUpper A E a).species14 = exactSpeciesOf (E-a) := by
    simp only [oldUpper, readPair, pairedRead_at hA (le_of_le_half hmid)]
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
    have hEa : E = a + 9 := by rw [← Nat.sub_add_cancel (le_of_le_half hm), hu, Nat.add_comm 9 a]
    refine ⟨hEa, ?_⟩
    have hb : a ≤ 9 := (le_sub_of_le_half hm).trans (le_of_eq hu)
    have hmod : (a + 9) % 2 = 0 := hEa ▸ hE
    clear ha hs hu hm hE hEa
    interval_cases a <;> norm_num at *
  · rintro ⟨rfl, h⟩
    have hr : a ∈ released A (a+9) := by
      apply (mem_released hA).mpr
      rcases h with rfl | rfl | rfl <;>
        exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
    exact ⟨hr, (released_sqA_iff_nine hA hr).mpr (Nat.add_sub_cancel_left a 9)⟩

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
  linarith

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
  have he : E+2 = (E-q*k)+(q*k+2) := by linarith [Nat.sub_add_cancel hclip]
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
    exact ⟨⟨hl, hH⟩, Nat.le_add_left 2 (q * k), huH⟩)
  apply hfloor.trans
  apply Finset.card_le_card_of_injOn f
  · intro k h
    obtain ⟨hk, hl, hu⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨h₂, hfirst⟩, ⟨hlo, hmid⟩, _, _⟩ := hK k hk
    have hqkE : q * k ≤ E := Nat.le_of_lt (Nat.lt_of_sub_pos (lt_of_lt_of_le Nat.two_pos hlo))
    have hold : E-f k = q*k := Nat.sub_sub_self hqkE
    have hrel : f k ∈ released A E := (mem_released hA).mpr ⟨⟨hlo, hmid⟩, hl,
      hold ▸ Nat.not_prime_mul hq.ne_one (show k ≠ 1 by linarith), hold ▸ hu⟩
    have ho := (released_owner_cofactor hA hrel).1
    exact Finset.mem_filter.mpr ⟨hrel, ho.trans (hold ▸ minFac_on_owner_ray hq h₂ hfirst)⟩
  · intro k hk l hl heq
    have ha := (hK k (Finset.mem_filter.mp hk).1).2.1.1
    have hb := (hK l (Finset.mem_filter.mp hl).1).2.1.1
    have hle_k : q * k ≤ E := Nat.le_of_lt (Nat.lt_of_sub_pos (lt_of_lt_of_le Nat.two_pos ha))
    have hle_l : q * l ≤ E := Nat.le_of_lt (Nat.lt_of_sub_pos (lt_of_lt_of_le Nat.two_pos hb))
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    dsimp [f] at heq
    rw [← Nat.sub_sub_self hle_k, ← Nat.sub_sub_self hle_l, heq]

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
    exact ⟨⟨(Finset.mem_Icc.mp hb).1, hfirst⟩, hwin,
      (Nat.sub_le E (q * k)).trans (Nat.le_add_right E 2),
      Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_sub_pos (lt_of_lt_of_le Nat.two_pos hwin.1))) 2⟩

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
  linarith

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
    have hx : x < hi + 1 := Nat.lt_succ_of_le hhi
    exact Nat.sub_lt_sub_right hlo hx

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

private def sqStrikeB (q n : ℕ) : Bool :=
  Nat.ble (q * q) n && (n % q == 0)

private theorem sqStrikeB_iff {A q n : ℕ} (hq : 0 < q) :
    sqStrikeB q n = true ↔ squareStrike A q n := by
  simp only [sqStrikeB, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, squareStrike,
    clockPulse_eq hq, sq, pow_one]
  refine and_congr_right fun _ => ?_
  by_cases h : n % q = 0 <;> simp [h, Nat.dvd_iff_mod_eq_zero]

private def clearedList (z : ℕ) (rList : List ℕ) (f g : ℕ → ℕ) : List ℕ :=
  let head := genList z
  rList.filter fun x => !(head.any fun q => sqStrikeB q (f x) || sqStrikeB q (g x))

private theorem clearedList_nodup (z : ℕ) {rList : List ℕ} (hr : rList.Nodup) (f g : ℕ → ℕ) :
    (clearedList z rList f g).Nodup :=
  hr.filter _

private theorem clearedList_toFinset (A z : ℕ) (rList : List ℕ) (f g : ℕ → ℕ) :
    (clearedList z rList f g).toFinset = cleared A z rList.toFinset f g := by
  ext x
  simp only [clearedList, cleared, cutoffPulseRows, List.mem_toFinset, List.mem_filter,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Bool.not_eq_true', Bool.eq_false_iff]
  refine and_congr_right fun hxR => not_congr ?_
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q, hq, hhit⟩
    have hqm : q ∈ derivedGeneratorFinset z := by
      rw [← genList_toFinset]; exact List.mem_toFinset.mpr hq
    have hpos : 0 < q := (mem_derivedGeneratorFinset_iff_prime.mp hqm).2.pos
    rw [Bool.or_eq_true, sqStrikeB_iff (A := A) hpos, sqStrikeB_iff (A := A) hpos] at hhit
    rcases hhit with hl | hr
    · exact Or.inl ⟨q, hqm, hxR, hl⟩
    · exact Or.inr ⟨q, hqm, hxR, hr⟩
  · rintro (⟨q, hqm, _, hl⟩ | ⟨q, hqm, _, hr⟩)
    · have hpos : 0 < q := (mem_derivedGeneratorFinset_iff_prime.mp hqm).2.pos
      have hq : q ∈ genList z := List.mem_toFinset.mp (genList_toFinset z ▸ hqm)
      exact ⟨q, hq, (Bool.or_eq_true _ _).mpr (Or.inl ((sqStrikeB_iff (A := A) hpos).mpr hl))⟩
    · have hpos : 0 < q := (mem_derivedGeneratorFinset_iff_prime.mp hqm).2.pos
      have hq : q ∈ genList z := List.mem_toFinset.mp (genList_toFinset z ▸ hqm)
      exact ⟨q, hq, (Bool.or_eq_true _ _).mpr (Or.inr ((sqStrikeB_iff (A := A) hpos).mpr hr))⟩

private def clippedFloorEval (hSqrt z : ℕ) (rList : List ℕ) (f g : ℕ → ℕ) : ℕ :=
  let vList := clearedList z rList f g
  let dList := (genList hSqrt).filter (fun q => Nat.blt z q)
  vList.length - (dList.map fun q =>
    (vList.filter fun x => sqStrikeB q (f x) || sqStrikeB q (g x)).length).sum

private theorem clippedFloor_eq_eval {A H hSqrt z : ℕ} (hs : H.sqrt = hSqrt)
    {rList : List ℕ} (hr : rList.Nodup) (f g : ℕ → ℕ) :
    clippedFloor A H z rList.toFinset f g = clippedFloorEval hSqrt z rList f g := by
  unfold clippedFloor clippedFloorEval
  dsimp only
  have hv_set : cleared A z rList.toFinset f g = (clearedList z rList f g).toFinset :=
    (clearedList_toFinset A z rList f g).symm
  have hv_nodup : (clearedList z rList f g).Nodup := clearedList_nodup z hr f g
  have hd_nodup : ((genList hSqrt).filter (fun q => Nat.blt z q)).Nodup :=
    (genList_nodup hSqrt).filter _
  have hd_set : derivedGeneratorFinset H.sqrt \ derivedGeneratorFinset z =
      ((genList hSqrt).filter (fun q => Nat.blt z q)).toFinset := by
    ext q
    rw [hs, Finset.mem_sdiff, List.mem_toFinset, List.mem_filter, ← List.mem_toFinset,
      genList_toFinset, mem_derivedGeneratorFinset_iff_prime, mem_derivedGeneratorFinset_iff_prime,
      Nat.blt_eq]
    constructor
    · rintro ⟨⟨hle, hp⟩, hnot⟩
      refine ⟨⟨hle, hp⟩, ?_⟩
      exact lt_of_not_ge fun hqz => hnot ⟨hqz, hp⟩
    · rintro ⟨⟨hle, hp⟩, hgt⟩
      exact ⟨⟨hle, hp⟩, fun ⟨hqz, _⟩ => not_le_of_gt hgt hqz⟩
  rw [hv_set, List.toFinset_card_of_nodup hv_nodup, hd_set]
  congr 1
  rw [List.sum_toFinset _ hd_nodup]
  have hmap : ∀ q ∈ (genList hSqrt).filter (fun q => Nat.blt z q),
      (sourceHits A (clearedList z rList f g).toFinset f g q).card =
      ((clearedList z rList f g).filter fun x => sqStrikeB q (f x) || sqStrikeB q (g x)).length := by
    intro q hq
    have hqm : q ∈ derivedGeneratorFinset hSqrt := by
      rw [← genList_toFinset]; exact List.mem_toFinset.mpr (List.mem_filter.mp hq).1
    have hpos : 0 < q := (mem_derivedGeneratorFinset_iff_prime.mp hqm).2.pos
    have hfilt : sourceHits A (clearedList z rList f g).toFinset f g q =
        ((clearedList z rList f g).filter fun x => sqStrikeB q (f x) || sqStrikeB q (g x)).toFinset := by
      ext x
      simp only [sourceHits, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
        Bool.or_eq_true, sqStrikeB_iff (A := A) hpos]
    rw [hfilt, List.toFinset_card_of_nodup (hv_nodup.filter _)]
  exact congrArg List.sum (List.map_congr_left hmap)

private def oddOwnerCofactorsList (E q : ℕ) : List ℕ :=
  (iccList 2 (E / q)).filter fun k =>
    (List.range q).all (fun d => Nat.blt d 2 || !(k % d == 0)) &&
    Nat.ble 2 (E - q * k) && Nat.ble (E - q * k) (E / 2) && ((E - q * k) % 2 == 1)

private theorem oddOwnerCofactorsList_nodup (E q : ℕ) : (oddOwnerCofactorsList E q).Nodup :=
  (iccList_nodup 2 (E / q)).filter _

private theorem oddOwnerCofactorsList_toFinset (E q : ℕ) :
    (oddOwnerCofactorsList E q).toFinset = oddOwnerCofactors E q := by
  ext k
  simp only [oddOwnerCofactorsList, oddOwnerCofactors, List.mem_toFinset, List.mem_filter,
    Finset.mem_filter, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq, beq_iff_eq]
  rw [← List.mem_toFinset, iccList_toFinset]
  refine and_congr_right fun hk => ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hmin : (∀ d < q, d < 2 ∨ k % d ≠ 0) ↔ q ≤ k.minFac := by
    constructor
    · intro hall
      by_contra hlt
      have hmf := Nat.minFac_prime (ne_of_gt (lt_of_lt_of_le (by norm_num) hk2))
      rcases hall k.minFac (lt_of_not_ge hlt) with hm2 | hne
      · exact not_le_of_gt hm2 hmf.two_le
      · exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k))
    · intro hle d hdq
      by_cases hd2 : d < 2
      · exact Or.inl hd2
      · exact Or.inr fun h0 =>
          not_lt_of_ge (hle.trans (Nat.minFac_le_of_dvd (le_of_not_gt hd2) (Nat.dvd_of_mod_eq_zero h0))) hdq
  tauto

private theorem nat_sqrt_eq {n r : ℕ} (hlo : r * r ≤ n) (hhi : n < (r + 1) * (r + 1)) :
    n.sqrt = r :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr hhi)) (Nat.le_sqrt.mpr hlo)

/-- R6 pilot on [501,700], with both physical endpoints bounded by 702. -/
theorem twin_pilot_clipped_floors :
    let R := twinCandidates 30 501 700
    (clippedFloor 30 702 5 R id (·+2), clippedFloor 30 702 17 R id (·+2)) = (2, 6) := by
  dsimp only
  let rList := (iccList 501 700).filter fun p => (Nat.gcd p 30 == 1) && (Nat.gcd (p + 2) 30 == 1)
  have hr_nodup : rList.Nodup := (iccList_nodup 501 700).filter _
  have hr_set : twinCandidates 30 501 700 = rList.toFinset := by
    ext p
    simp only [twinCandidates, rList, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq, Nat.coprime_iff_gcd_eq_one]
    rw [← List.mem_toFinset, iccList_toFinset]
  have hs : Nat.sqrt 702 = 26 := nat_sqrt_eq (by norm_num) (by norm_num)
  rw [hr_set, clippedFloor_eq_eval hs hr_nodup, clippedFloor_eq_eval hs hr_nodup]
  rfl

/-- At 68 → 70 the 3-ray includes the composite cofactor 15 giving 45 → 47. -/
theorem target68_owner_floors :
    (clippedFloor 30 67 7 {13,15,17,19} (fun k => 68-3*k) (fun k => 3*k+2),
     clippedFloor 30 67 7 {13} (fun k => 68-5*k) (fun k => 5*k+2)) = (4, 1) := by
  have hs : Nat.sqrt 67 = 8 := nat_sqrt_eq (by norm_num) (by norm_num)
  have h1 : ({13, 15, 17, 19} : Finset ℕ) = ([13, 15, 17, 19] : List ℕ).toFinset := by
    ext x; simp
  have h2 : ({13} : Finset ℕ) = ([13] : List ℕ).toFinset := by ext x; simp
  have hn1 : ([13, 15, 17, 19] : List ℕ).Nodup := by simp
  have hn2 : ([13] : List ℕ).Nodup := by simp
  rw [h1, h2, clippedFloor_eq_eval hs hn1, clippedFloor_eq_eval hs hn2]
  rfl

/-- Using all eligible old cofactors and head cutoff two also certifies the five destination winners. -/
theorem target70_five_from_cofactors : 5 ≤ (frameWinners 30 70).card := by
  have hn : oddReleaseFloor 30 68 2 = 5 := by
    unfold oddReleaseFloor
    have hs68 : Nat.sqrt 68 = 8 := nat_sqrt_eq (by norm_num) (by norm_num)
    have hs70 : Nat.sqrt 70 = 8 := nat_sqrt_eq (by norm_num) (by norm_num)
    rw [hs68, ← genList_toFinset 8, List.sum_toFinset _ (genList_nodup 8)]
    have hmap : ∀ q ∈ genList 8,
        clippedFloor 30 (68 + 2) 2 (oddOwnerCofactors 68 q) (fun k => 68 - q * k) (fun k => q * k + 2) =
        clippedFloorEval 8 2 (oddOwnerCofactorsList 68 q) (fun k => 68 - q * k) (fun k => q * k + 2) := by
      intro q _
      rw [← oddOwnerCofactorsList_toFinset 68 q]
      exact clippedFloor_eq_eval hs70 (oddOwnerCofactorsList_nodup 68 q) _ _
    rw [congrArg List.sum (List.map_congr_left hmap)]
    rfl
  have hf := oddReleaseFloor_le_released (E := 68) (z := 2) (by norm_num : 0 < 30)
  rw [hn] at hf
  have hs : released 30 68 ⊆ frameWinners 30 70 :=
    fun _ ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  exact hf.trans (Finset.card_le_card hs)

/-- A higher square survives the modular-three test and releases on this step, 81 → 83. -/
theorem target110_fourth_power_release : 29 ∈ released 30 110 := by
  rw [mem_released (by norm_num : 0 < 30)]
  exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

end

end ExactFlickerTheorem.Goldbach.Research.TwinGoldbachTransfer
