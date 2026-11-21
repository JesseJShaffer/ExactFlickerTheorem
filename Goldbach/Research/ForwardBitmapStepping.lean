module

public import Goldbach.Research.SquareTailCoverage
public import Goldbach.Research.KRootReciprocalPlacement
public import Goldbach.Research.GuardedShield
public import LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping

@[expose] public section

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open PrimePulseGenerator.FTDMPrimeSourceGenerator
open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet (decodeFTDMSample)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open FlickerFTDMTransmission (pairedRead pairedRead_at frameWinners frameWinners_eq_pulsePrimePairs)
open PairedFTDMWave (pulsePrimePairs pulse_species_prime_iff)
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)
open LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator

/-! The odd prefix at an anchor P is read forward and in reverse. At shift s the
two addresses are 3 + 2(s+j) and P - 2j. The usable shifts end at the
successor prime plus one, before the successor can occur as a summand. -/

def bitmapLen (P : ℕ) : ℕ := (P - 1) / 2

def oddSlot (i : ℕ) : ℕ := 3 + 2*i

def forwardBitmapBit (P i : ℕ) : ℕ := tdmEndpointPulse P.sqrt (oddSlot i)

def shiftedOverlapHits (P s : ℕ) : Finset ℕ :=
  (Finset.range (bitmapLen P - s)).filter fun j =>
    forwardBitmapBit P (s+j) = 1 ∧ forwardBitmapBit P (bitmapLen P-1-j) = 1

private theorem square_bit {P i : ℕ} (hi : oddSlot i ≤ P) :
    forwardBitmapBit P i = (if (oddSlot i).Prime then 1 else 0) := by
  unfold forwardBitmapBit
  rw [tdmEndpointPulse_eq_primeIndicator (by unfold oddSlot; omega)
    (hi.trans_lt (Nat.lt_succ_sqrt P))]
  by_cases hp : (oddSlot i).Prime <;> simp [UnifiedPrimeCarrier, hp]

theorem mem_shiftedOverlapHits {P s j : ℕ} (hodd : P % 2 = 1) (hP : 3 ≤ P) :
    j ∈ shiftedOverlapHits P s ↔
      j < bitmapLen P - s ∧ (oddSlot (s+j)).Prime ∧ (P-2*j).Prime := by
  simp only [shiftedOverlapHits, Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hj
  unfold bitmapLen at hj ⊢
  have hrev : oddSlot ((P-1)/2-1-j) = P-2*j := by unfold oddSlot; omega
  rw [square_bit (by unfold oddSlot; omega), square_bit (hrev ▸ Nat.sub_le _ _), hrev]
  simp

/-- A shift reads both FTDM records, including their quotients, species and multiplicities. -/
def frameRow (A P s j : ℕ) :=
  pairedRead A (P+3+2*s) (readTDMBurauState A (oddSlot (s+j)))

theorem frameRow_at {A P s j : ℕ} (hA : 0 < A) (hj : 2*j ≤ P) :
    frameRow A P s j = (decodeFTDMSample A (oddSlot (s+j)), decodeFTDMSample A (P-2*j)) := by
  unfold frameRow
  rw [pairedRead_at hA (by unfold oddSlot; omega)]
  congr 2
  unfold oddSlot
  omega

theorem slide_frameRow {A P s j : ℕ} (hA : 0 < A) (hj : 2*(j+1) ≤ P) :
    (frameRow A P (s+1) j).1 = (frameRow A P s (j+1)).1 ∧
    (frameRow A P (s+1) j).2 = (frameRow A P s j).2 := by
  rw [frameRow_at hA (by omega : 2*j ≤ P), frameRow_at hA hj, frameRow_at hA (by omega : 2*j ≤ P)]
  simp only [show s+1+j = s+(j+1) by omega, and_self]

theorem frameRow_root_bounds {A P s j : ℕ} (hA : 0 < A) (hj : 2*j+2 ≤ P) :
    let row := frameRow A P s j
    row.1.lpfDivisor ^ row.1.bigOmega ≤ oddSlot (s+j) ∧
      row.2.lpfDivisor ^ row.2.bigOmega ≤ P-2*j := by
  have h := KRootReciprocalPlacement.received_pair_roots (E := P+3+2*s)
    (a := oddSlot (s+j)) hA (by unfold oddSlot; omega) (by unfold oddSlot; omega)
  simpa only [frameRow, show P+3+2*s-oddSlot (s+j) = P-2*j by unfold oddSlot; omega] using h

/-- Both endpoint phases repeat at depth modulus d on a K-orial stride R exactly
when d divides the physical displacement. This also covers higher prime powers. -/
theorem stride_phase_iff {d P s j R m : ℕ} (hj : 2*(j+m*R) ≤ P) :
    (oddSlot (s+j) ≡ oddSlot (s+(j+m*R)) [MOD d] ∧
      P-2*(j+m*R) ≡ P-2*j [MOD d]) ↔ d ∣ 2*(m*R) := by
  have hleft : oddSlot (s+(j+m*R)) = oddSlot (s+j)+2*(m*R) := by unfold oddSlot; omega
  rw [hleft, Nat.left_modEq_add_iff, Nat.modEq_iff_dvd' (by omega)]
  simp only [show P-2*j-(P-2*(j+m*R)) = 2*(m*R) by omega, and_self]

private theorem mem_frameWinners {A E a : ℕ} (hA : 0 < A) :
    a ∈ frameWinners A E ↔ (2 ≤ a ∧ a ≤ E/2) ∧ a.Prime ∧ (E-a).Prime := by
  rw [frameWinners_eq_pulsePrimePairs hA]
  simp only [pulsePrimePairs, Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  rintro ⟨ha, hm⟩
  exact and_congr (pulse_species_prime_iff _ _ ha) (pulse_species_prime_iff _ _ (by omega))

/-- Orient each hit at its smaller endpoint. This gives exactly the native
unordered FTDM winner set, including prime seeds and the diagonal. -/
theorem forward_eq_frameWinners {P Q A s : ℕ} (hA : 0 < A) (hP : P.Prime) (h3 : 3 ≤ P)
    (hQ : IsNextPrimeAboveCutoff P Q) (hstop : P+3+2*s ≤ Q+1) :
    ((shiftedOverlapHits P s).filter (fun j => oddSlot (s+j) ≤ P-2*j)).image
      (fun j => oddSlot (s+j)) = frameWinners A (P+3+2*s) := by
  have hodd : P%2 = 1 := hP.eq_two_or_odd.resolve_left (by omega)
  ext a
  rw [Finset.mem_image, mem_frameWinners hA]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj, hord⟩ := Finset.mem_filter.mp hj
    obtain ⟨hr, hl, hp⟩ := (mem_shiftedOverlapHits hodd h3).mp hj
    unfold bitmapLen at hr
    unfold oddSlot at *
    have heq : P+3+2*s-(3+2*(s+j)) = P-2*j := by omega
    exact ⟨⟨by omega, by omega⟩, hl, heq ▸ hp⟩
  · rintro ⟨⟨ha, hm⟩, hp, hb⟩
    have he : (P+3+2*s)%2 = 0 := by omega
    have hoa : a%2 = 1 := by
      rcases hp.eq_two_or_odd with h|h <;> rcases hb.eq_two_or_odd with h'|h' <;> omega
    have hup : P+3+2*s-a ≤ P := by
      by_contra! hg
      exact hQ.2.2 _ hg (by omega) hb
    let j := (a-(3+2*s))/2
    have hslot : oddSlot (s+j) = a := by dsimp [j, oddSlot]; omega
    have hrev : P-2*j = P+3+2*s-a := by dsimp [j]; omega
    refine ⟨j, Finset.mem_filter.mpr ⟨(mem_shiftedOverlapHits hodd h3).mpr
      ⟨?_, hslot ▸ hp, hrev ▸ hb⟩, ?_⟩, hslot⟩
    · dsimp [j, bitmapLen]; omega
    · rw [hslot, hrev]; omega

theorem goldbach_of_shifted_hit {P s : ℕ} (hodd : P%2 = 1) (h3 : 3 ≤ P)
    (hh : (shiftedOverlapHits P s).Nonempty) : Nonempty (GoldbachPrimePair (P+3+2*s)) := by
  obtain ⟨j, hj⟩ := hh
  obtain ⟨hr, hl, hu⟩ := (mem_shiftedOverlapHits hodd h3).mp hj
  have hsum : oddSlot (s+j) + (P-2*j) = P+3+2*s := by
    unfold bitmapLen at hr
    unfold oddSlot
    omega
  rcases le_total (oddSlot (s+j)) (P-2*j) with h|h
  · exact ⟨⟨_, _, hl, hu, h, hsum⟩⟩
  · exact ⟨⟨_, _, hu, hl, h, (Nat.add_comm ..).trans hsum⟩⟩

theorem prime_offset_hits {P Q s : ℕ} (hP : P.Prime) (h3 : 3 ≤ P)
    (hQ : IsNextPrimeAboveCutoff P Q) (hstop : P+3+2*s ≤ Q+1) (hc : (oddSlot s).Prime) :
    0 ∈ shiftedOverlapHits P s := by
  have hodd := hP.eq_two_or_odd.resolve_left (by omega : P ≠ 2)
  have hle : oddSlot s ≤ P := by
    by_contra! h
    exact hQ.2.2 _ h (by unfold oddSlot; omega) hc
  apply (mem_shiftedOverlapHits hodd h3).mpr
  exact ⟨by unfold bitmapLen; unfold oddSlot at hle; omega, by simpa using hc, by simpa using hP⟩

/-- The last prime at or below E-3 supplies the unique anchor of every even E ≥ 6. -/
theorem unique_step {E : ℕ} (h6 : 6 ≤ E) (he : E%2 = 0) :
    ∃! P, P.Prime ∧ 3 ≤ P ∧ ∃ Q s, IsNextPrimeAboveCutoff P Q ∧ E = P+3+2*s ∧ E ≤ Q+1 := by
  let P := Nat.findGreatest Nat.Prime (E-3)
  have hp : P.Prime := Nat.findGreatest_spec (by omega : 3 ≤ E-3) Nat.prime_three
  have h3 : 3 ≤ P := Nat.le_findGreatest (by omega : 3 ≤ E-3) Nat.prime_three
  have hle : P ≤ E-3 := Nat.findGreatest_le _
  obtain ⟨Q, hQ, _⟩ := exists_unique_nextPrimeAboveCutoff P
  have hq : E-3 < Q := by
    by_contra! h
    have := Nat.le_findGreatest h hQ.1
    change Q ≤ P at this
    exact (Nat.not_le_of_gt hQ.2.1) this
  have ho := hp.eq_two_or_odd.resolve_left (by omega : P ≠ 2)
  have hqo := hQ.1.eq_two_or_odd.resolve_left (by have := hQ.2.1; omega : Q ≠ 2)
  refine ⟨P, ⟨hp, h3, Q, (E-P-3)/2, hQ, by omega, by omega⟩, ?_⟩
  rintro p ⟨hp', _, q, s, hnext, hE, hstop⟩
  have hle' : p ≤ P := Nat.le_findGreatest (by omega : p ≤ E-3) hp'
  apply le_antisymm hle'
  by_contra! hlt
  exact hnext.2.2 P hlt (by omega) hp

/-- There are exactly (Q-P)/2 shifts, starting at zero. -/
theorem legal_shift_iff {P Q s : ℕ} :
    P+3+2*s ≤ Q+1 ↔ s < (Q-P)/2 := by omega

theorem reset_length {P Q : ℕ} (hP : P.Prime) (h3 : 3 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q) :
    bitmapLen Q = bitmapLen P + (Q-P)/2 := by
  have hp := hP.eq_two_or_odd.resolve_left (by omega : P ≠ 2)
  have hlt := hQ.2.1
  have hq := hQ.1.eq_two_or_odd.resolve_left (by omega : Q ≠ 2)
  unfold bitmapLen
  omega

/-- Every old bit survives, the gap interior reads zero, and the landing prime reads one. -/
theorem reset_bits {P Q i : ℕ} (h3 : 3 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q)
    (hi : i < bitmapLen Q) :
    forwardBitmapBit Q i = if i < bitmapLen P then forwardBitmapBit P i
      else if oddSlot i = Q then 1 else 0 := by
  have hlt := hQ.2.1
  have hqo := hQ.1.eq_two_or_odd.resolve_left (by omega : Q ≠ 2)
  have hle : oddSlot i ≤ Q := by unfold bitmapLen at hi; unfold oddSlot; omega
  rw [square_bit hle]
  by_cases hold : i < bitmapLen P
  · rw [ite_eq_left hold, square_bit (by unfold bitmapLen at hold; unfold oddSlot; omega)]
  · rw [ite_eq_right hold]
    by_cases heq : oddSlot i = Q
    · simp [heq, hQ.1]
    · have hlo : P < oddSlot i := by unfold bitmapLen at hold; unfold oddSlot; omega
      simp [heq, hQ.2.2 _ hlo (lt_of_le_of_ne hle heq)]

/-- On the old addresses the transition from the last shift to shift zero at Q
obeys the same two record equalities as an ordinary slide. The reversed row
moves right by exactly (Q-P)/2 indices. -/
theorem reset_frameRow {A P Q j : ℕ} (hA : 0 < A) (hP : P.Prime) (h3 : 3 ≤ P)
    (hQ : IsNextPrimeAboveCutoff P Q) (hj : 2*(j+1) ≤ P) :
    let k := (Q-P)/2
    (frameRow A Q 0 (k+j)).1 = (frameRow A P (k-1) (j+1)).1 ∧
      (frameRow A Q 0 (k+j)).2 = (frameRow A P (k-1) j).2 := by
  dsimp only
  have hp := hP.eq_two_or_odd.resolve_left (by omega : P ≠ 2)
  have hlt := hQ.2.1
  have hq := hQ.1.eq_two_or_odd.resolve_left (by omega : Q ≠ 2)
  have hk : P+2*((Q-P)/2) = Q := by omega
  rw [frameRow_at hA (by omega : 2*((Q-P)/2+j) ≤ Q), frameRow_at hA hj,
    frameRow_at hA (by omega : 2*j ≤ P)]
  simp only [Nat.zero_add, show (Q-P)/2-1+(j+1) = (Q-P)/2+j by omega,
    show Q-2*((Q-P)/2+j) = P-2*j by omega, and_self]

/-- Middle indices in the convention on pp. 141–147 of the forward-frame draft. -/
def middleIndices (P : ℕ) : Finset ℕ := Finset.Icc (P/8) (3*P/8)

/-- A physical middle index retained at the first and last anchors was present
at every intermediate anchor. Its square-root pulse has the same value there. -/
theorem middle_through_resets {P T Q i : ℕ} (hp : P.Prime) (h5 : 5 ≤ P)
    (hPT : P ≤ T) (hTQ : T ≤ Q) (hi : i ∈ middleIndices P ∩ middleIndices Q) :
    i ∈ middleIndices T ∧ forwardBitmapBit T i = forwardBitmapBit P i := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega : P ≠ 2)
  obtain ⟨⟨_, hu⟩, ⟨hl, _⟩⟩ := (by
    simpa only [middleIndices, Finset.mem_inter, Finset.mem_Icc] using hi :
      (P/8 ≤ i ∧ i ≤ 3*P/8) ∧ (Q/8 ≤ i ∧ i ≤ 3*Q/8))
  have hle : oddSlot i ≤ P := by unfold oddSlot; omega
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [square_bit (hle.trans hPT), square_bit hle]

/-- Exact replay interval and retention for a reset with certified width B.
The intersection identity also holds when the two intervals are disjoint. -/
theorem replayed_middle {P Q B : ℕ} (hp : P.Prime) (h5 : 5 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q)
    (hgap : Q-P ≤ B) :
    let C := middleIndices P ∩ middleIndices Q
    C = Finset.Icc (Q/8) (3*P/8) ∧
      (∀ i ∈ C, forwardBitmapBit Q i = forwardBitmapBit P i) ∧
      2*P+1 ≤ 8*C.card+B ∧ 8*((middleIndices P).card-C.card) ≤ B+7 := by
  dsimp only
  have hlt := hQ.2.1
  have hI : middleIndices P ∩ middleIndices Q = Finset.Icc (Q/8) (3*P/8) := by
    ext i
    simp only [middleIndices, Finset.mem_inter, Finset.mem_Icc]
    omega
  rw [hI]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i hi
    exact (middle_through_resets hp h5 hlt.le le_rfl (hI ▸ hi)).2
  · rw [Nat.card_Icc]
    omega
  · rw [middleIndices, Nat.card_Icc, Nat.card_Icc]
    omega

/-- A gap at an odd prime whose width reaches d, including gaps wider than d. -/
def gapReaches (d P : ℕ) : Prop :=
  P.Prime ∧ 3 ≤ P ∧ ∃ Q, IsNextPrimeAboveCutoff P Q ∧ d ≤ Q-P

/-- The first anchor reaching the threshold for shift s is within X exactly
when some step anchored through X actually uses that shift. -/
theorem shift_occurs_iff_first_incidence (X s : ℕ) :
    (∃ P ≤ X, P.Prime ∧ 3 ≤ P ∧ ∃ Q, IsNextPrimeAboveCutoff P Q ∧ P+3+2*s ≤ Q+1) ↔
    ∃ F ≤ X, IsLeast {P | gapReaches (2*(s+1)) P} F := by
  classical
  constructor
  · rintro ⟨P, hPX, hp, h3, Q, hQ, hstop⟩
    have hreach : gapReaches (2*(s+1)) P := ⟨hp, h3, Q, hQ, by omega⟩
    have hex : ∃ p, gapReaches (2*(s+1)) p := ⟨P, hreach⟩
    exact ⟨Nat.find hex, (Nat.find_min' hex hreach).trans hPX,
      Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
  · rintro ⟨F, hFX, hfirst⟩
    obtain ⟨hp, h3, Q, hQ, hgap⟩ := hfirst.1
    exact ⟨F, hFX, hp, h3, Q, hQ, by omega⟩

/-- Gate 1 on a wheel-rough physical slot in a consecutive-prime gap.
The least owner is external to W and its square has already appeared. -/
theorem gate_one_owner_floor {P Q W n : ℕ} (hQ : IsNextPrimeAboveCutoff P Q)
    (hlo : P < n) (hhi : n < Q) (hn : 2 ≤ n) (hrough : n.Coprime W) :
    n.minFac.Prime ∧ ¬ n.minFac ∣ W ∧ n.minFac^2 ≤ n ∧ n.minFac^2+1 ≤ Q := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) (hQ.2.2 n hlo hhi)
  exact ⟨hp, fun hd => Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd _) hd hrough,
    hsq, by omega⟩

/-- A local first-incidence exclusion bounds the legal shifts and the loss of
middle indices at the same reset. F is the first gap of width at least 2(H+1). -/
theorem shift_and_middle_before_first_incidence {P Q F H s : ℕ}
    (hp : P.Prime) (h5 : 5 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q)
    (hfirst : IsLeast {p | gapReaches (2*(H+1)) p} F) (hbefore : P < F)
    (hstop : P+3+2*s ≤ Q+1) :
    s < H ∧ Q-P ≤ 2*H ∧
      8*((middleIndices P).card-(middleIndices P ∩ middleIndices Q).card) ≤ 2*H+7 := by
  have hgap : Q-P < 2*(H+1) := by
    by_contra! hg
    exact hbefore.not_ge (hfirst.2 (show gapReaches _ P from ⟨hp, by omega, Q, hQ, hg⟩))
  have hlt := hQ.2.1
  have ho := hp.eq_two_or_odd.resolve_left (by omega : P ≠ 2)
  have hqo := hQ.1.eq_two_or_odd.resolve_left (by omega : Q ≠ 2)
  have hb : Q-P ≤ 2*H := by omega
  exact ⟨by omega, hb, (replayed_middle hp h5 hQ hb).2.2.2⟩

/-- Source #080 provides a local upper horizon directly from the actual forward
strikes and survivors in (P,P+2H]. The same H controls every legal shift. -/
theorem shift_bound_of_rq_tq {P Q z H s : ℕ} (hQ : IsNextPrimeAboveCutoff P Q)
    (hstop : P+3+2*s ≤ Q+1)
    (hcert : rawFutureStrikeBudgetTQ z (P+1) (P+2*H) <
      (smallRootSurvivorSetRQ z (P+1) (P+2*H)).card) : Q ≤ P+2*H ∧ s < H := by
  have hcount := rq_minus_tq_certifies_prime_survivors (Q := z) (lo := P+1) (hi := P+2*H)
  obtain ⟨n, hn⟩ := Finset.card_pos.mp ((Nat.sub_pos_of_lt hcert).trans_le hcount)
  obtain ⟨hnI, _, hp⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hnI
  have hle : Q ≤ n := by
    by_contra! h
    exact hQ.2.2 n (by omega) h hp
  exact ⟨by omega, by omega⟩

/-- The sub-cubic Exact Species ledger gives the same shift bound when its
survivors outnumber the prime squares and distinct-prime semiprimes. -/
theorem shift_bound_of_species_surplus {A q P Q H s : ℕ}
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
    (hQ : IsNextPrimeAboveCutoff P Q) (hstop : P+3+2*s ≤ Q+1)
    (hwindow : ∀ n ∈ S.carrier, P < n ∧ n ≤ P+2*H) (hq : 2 ≤ q)
    (hsub : ∀ n ∈ S.carrier, q ≤ LimitsAndBounds.LPFownershipRules.lpfOf n ∧ n < q^3)
    (hsurplus : (S.speciesFiber .SQ_A).card + (S.speciesFiber .P_B).card < S.carrier.card) :
    Q ≤ P+2*H ∧ s < H := by
  obtain ⟨g, hg, hle⟩ := LocalPrimeGap.nextPrime_le_two_mul_of_subCubic_species_surplus
    S hwindow hq hsub hsurplus
  have heq := (exists_unique_nextPrimeAboveCutoff P).unique hQ hg
  omega

/-- Sufficiency of hits at the composite offsets above the current checked
prefix. Prime offsets are automatic at j=0. -/
theorem binary_goldbach_of_composite_step_hits
    (hh : ∀ P Q s, P.Prime → 3 ≤ P → IsNextPrimeAboveCutoff P Q →
      4194304 < P+3+2*s → P+3+2*s ≤ Q+1 → ¬ (oddSlot s).Prime →
        (shiftedOverlapHits P s).Nonempty) {E : ℕ} (h4 : 4 ≤ E) (he : E%2 = 0) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases hsmall : E ≤ 4194304
  · exact SquareTailCoverage.goldbach_through_4194304 h4 hsmall he
  obtain ⟨P, ⟨hp, h3, Q, s, hQ, hE, hstop⟩, _⟩ := unique_step (by omega : 6 ≤ E) he
  subst E
  apply goldbach_of_shifted_hit (hp.eq_two_or_odd.resolve_left (by omega)) h3
  by_cases hc : (oddSlot s).Prime
  · exact ⟨0, prime_offset_hits hp h3 hQ hstop hc⟩
  · exact hh P Q s hp h3 hQ (by omega) hstop hc

set_option maxRecDepth 4000 in
private theorem short_gaps_before_113 :
    (List.range 113).all (fun p => !isPrimeSqrtExec p ||
      (List.range 9).any (fun i => isPrimeSqrtExec (p+1+i))) = true := rfl

/-- The gap 113 to 127 is the first to reach width ten. This certifies the
threshold even though the first gap of exactly ten starts later. -/
theorem first_gap_reaching_ten : IsLeast {p | gapReaches 10 p} 113 := by
  have hnext : IsNextPrimeAboveCutoff 113 127 := by
    refine ⟨by decide, by decide, ?_⟩
    intro n hlo hhi hn
    interval_cases n <;> norm_num at hn
  refine ⟨⟨by decide, by decide, 127, hnext, by decide⟩, ?_⟩
  rintro p ⟨hp, _, Q, hQ, hgap⟩
  by_contra! hsmall
  have hv := List.all_eq_true.mp short_gaps_before_113 p (List.mem_range.mpr hsmall)
  rw [(isPrimeSqrtExec_eq_true_iff_prime _).mpr hp] at hv
  obtain ⟨i, hi, hl⟩ := List.any_eq_true.mp hv
  have h9 := List.mem_range.mp hi
  exact hQ.2.2 _ (by omega) (by omega) ((isPrimeSqrtExec_eq_true_iff_prime _).mp hl)

/-- A prime already present at backward slot j can be reused at any legal
shift for which its new complement is prime. Both addresses then belong to
the old frame by consecutiveness, without a separate clipping test. -/
theorem hit_of_replayed_prime {P Q s j : ℕ} (hp : P.Prime) (h3 : 3 ≤ P)
    (hQ : IsNextPrimeAboveCutoff P Q) (hstop : P+3+2*s ≤ Q+1)
    (hu : (P-2*j).Prime) (hl : (oddSlot (s+j)).Prime) : j ∈ shiftedOverlapHits P s := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega : P ≠ 2)
  have h2 := hu.two_le
  have hle : oddSlot (s+j) ≤ P := by
    by_contra! h
    exact hQ.2.2 _ h (by unfold oddSlot; omega) hl
  exact (mem_shiftedOverlapHits hodd h3).mpr
    ⟨by unfold bitmapLen; unfold oddSlot at hle; omega, hl, hu⟩

/-- The seven backward distances are 2j. At the last shift the largest lower
translate is 3 + 2*(140+139) = 561, so one square-onset mask serves the whole step. -/
private def backwardSlots282 : List ℕ := [24, 33, 49, 76, 103, 105, 139]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem upper_primes282 :
    backwardSlots282.all (fun j => isPrimeSqrtExec (436273009-2*j)) = true := rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 2048 in
private theorem lower_cover282 :
    (List.range 141).all (fun s => backwardSlots282.any (fun j =>
      (SquareTailCoverage.primeMask 561).testBit (oddSlot (s+j)))) = true := by decide +kernel

theorem gap282_every_shift {s : ℕ} (hs : s < 141) : (shiftedOverlapHits 436273009 s).Nonempty := by
  obtain ⟨j, hj, hl⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp lower_cover282 s (List.mem_range.mpr hs))
  have hu := List.all_eq_true.mp upper_primes282 j hj
  obtain ⟨hp, hnext, _⟩ := GuardedShield.consecutive_primes_at_436273009
  exact ⟨j, hit_of_replayed_prime hp (by decide) hnext (by omega)
    ((isPrimeSqrtExec_eq_true_iff_prime _).mp hu) ((SquareTailCoverage.primeMask_bit 561 _).mp hl).2⟩

theorem goldbach_on_gap282_step {E : ℕ} (hlo : 436273012 ≤ E) (hhi : E ≤ 436273292)
    (he : E%2 = 0) : Nonempty (GoldbachPrimePair E) := by
  let s := (E-436273012)/2
  have hE : E = 436273009+3+2*s := by dsimp [s]; omega
  rw [hE]
  exact goldbach_of_shifted_hit (by decide) (by decide) (gap282_every_shift (by omega))

open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet (buildFTDMLocalWindowSet)

/-- A prime divisor of the translated lower endpoint also divides the target
exactly when it is the prime on the reversed row. -/
theorem replay_divisor_dvd_target_iff {P s j q : ℕ} (hu : (P-2*j).Prime)
    (hq : q.Prime) (hd : q ∣ oddSlot (s+j)) :
    q ∣ P+3+2*s ↔ q = P-2*j := by
  have h₂ := hu.two_le
  have he : oddSlot (s+j) + (P-2*j) = P+3+2*s := by unfold oddSlot; omega
  rw [← he, Nat.dvd_add_right hd, Nat.prime_dvd_prime_iff_eq hq hu]

/-- Possible proper owners of the lower translates bounded by H. A divisor of
the target can occur only if its prime is one of the selected upper endpoints. -/
def replayOwnerSources (P s H : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (derivedGeneratorFinset H.sqrt).filter fun q =>
    ¬ q ∣ P+3+2*s ∨ q ∈ J.image (fun j => P-2*j)

/-- Each failed translated slot on a finite set of replayed upper primes has
one proper composite Pven owner. Prime seeds remain in the hit count. -/
theorem replayed_hits_add_pven_losses {P Q s H : ℕ} (A : ℕ) (J : Finset ℕ)
    (hp : P.Prime) (h3 : 3 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q)
    (hstop : P+3+2*s ≤ Q+1)
    (hJ : ∀ j ∈ J, (P-2*j).Prime ∧ oddSlot (s+j) ≤ H) :
    (J ∩ shiftedOverlapHits P s).card +
      ∑ q ∈ replayOwnerSources P s H J, (J.filter fun j =>
        oddSlot (s+j) ∈ (buildFTDMLocalWindowSet A 2 H le_rfl).lpfFiber q).card = J.card := by
  let a := fun j => oddSlot (s+j)
  let blocked := J.filter fun j => ¬ (a j).Prime
  have h₂ (j : ℕ) : 2 ≤ a j := by dsimp [a, oddSlot]; omega
  have hw : J ∩ shiftedOverlapHits P s = J.filter (fun j => (a j).Prime) := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_filter, and_congr_right_iff]
    intro hj
    exact ⟨fun hh => ((mem_shiftedOverlapHits
      (hp.eq_two_or_odd.resolve_left (by omega)) h3).mp hh).2.1,
      hit_of_replayed_prime hp h3 hQ hstop (hJ j hj).1⟩
  have hm : (blocked : Set ℕ).MapsTo (fun j => (a j).minFac) (replayOwnerSources P s H J) := by
    intro j hj
    obtain ⟨hjJ, hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨hu, hH⟩ := hJ j hjJ
    have ha := h₂ j
    have hpr := Nat.minFac_prime (by omega : a j ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < a j) hc
    have hle : (a j).minFac ≤ H.sqrt := Nat.le_sqrt.mpr (by simpa only [sq] using hs.trans hH)
    refine Finset.mem_filter.mpr ⟨mem_derivedGeneratorFinset_iff_prime.mpr ⟨hle, hpr⟩, ?_⟩
    by_cases hd : (a j).minFac ∣ P+3+2*s
    · have he := (replay_divisor_dvd_target_iff hu hpr (Nat.minFac_dvd (a j))).mp hd
      exact Or.inr (Finset.mem_image.mpr ⟨j, hjJ, he.symm⟩)
    · exact Or.inl hd
  have hf (q : ℕ) : (blocked.filter fun j => (a j).minFac = q) =
      J.filter (fun j => oddSlot (s+j) ∈ (buildFTDMLocalWindowSet A 2 H le_rfl).lpfFiber q) := by
    rw [PvenFlickerFTDMBridge.window_lpfFiber_eq_owned]
    ext j
    by_cases hj : j ∈ J
    · simp only [blocked, Finset.mem_filter, hj, true_and, a,
        PvenFlickerFTDMBridge.mem_owned_iff (h₂ j) (hJ j hj).2]
    · simp [blocked, hj]
  rw [hw]
  simp_rw [← hf]
  rw [← Finset.card_eq_sum_card_fiberwise hm]
  exact Finset.card_filter_add_card_filter_not (fun j => (a j).Prime)

end
end ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping

