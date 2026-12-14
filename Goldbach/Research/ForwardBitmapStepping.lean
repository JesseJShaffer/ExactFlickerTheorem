module

public import Goldbach.Research.SquareTailCoverage
public import Goldbach.Research.KRootReciprocalPlacement
public import Goldbach.Research.GuardedShield
public import LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
import Mathlib.Tactic.Primality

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
  rw [tdmEndpointPulse_eq_primeIndicator (by unfold oddSlot; linarith)
    (hi.trans_lt (Nat.lt_succ_sqrt P))]
  by_cases hp : (oddSlot i).Prime <;> simp [UnifiedPrimeCarrier, hp]

private theorem even_pred_two_mul_div {P : ℕ} (hP : 1 ≤ P) (hodd : P % 2 = 1) :
    2 * ((P - 1) / 2) = P - 1 := by
  have hm := Nat.add_mod (P - 1) 1 2
  rw [Nat.sub_add_cancel hP, hodd] at hm
  rcases Nat.mod_two_eq_zero_or_one (P - 1) with h0 | h1
  · exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
  · rw [h1] at hm; norm_num at hm

private theorem odd_diff_two_mul_div {P Q : ℕ} (hPQ : P ≤ Q) (hp : P % 2 = 1) (hq : Q % 2 = 1) :
    2 * ((Q - P) / 2) = Q - P := by
  have hm := Nat.add_mod (Q - P) P 2
  rw [Nat.sub_add_cancel hPQ, hq, hp] at hm
  rcases Nat.mod_two_eq_zero_or_one (Q - P) with h0 | h1
  · exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
  · rw [h1] at hm; norm_num at hm

private theorem oddSlot_le_of_lt_bitmapLen {P i : ℕ} (hP : 1 ≤ P) (hi : i < bitmapLen P) :
    oddSlot i ≤ P := by
  unfold bitmapLen at hi; unfold oddSlot
  have hmul : 2 * i + 2 ≤ 2 * ((P - 1) / 2) := by linarith
  have hdiv := Nat.mul_div_le (P - 1) 2
  zify [hP] at hmul hdiv ⊢; linarith

theorem mem_shiftedOverlapHits {P s j : ℕ} (hodd : P % 2 = 1) (hP : 3 ≤ P) :
    j ∈ shiftedOverlapHits P s ↔
      j < bitmapLen P - s ∧ (oddSlot (s+j)).Prime ∧ (P-2*j).Prime := by
  simp only [shiftedOverlapHits, Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hj
  have h2len := even_pred_two_mul_div (by linarith) hodd
  have hj_lt : j < (P - 1) / 2 := lt_of_lt_of_le hj (Nat.sub_le _ _)
  have h2j_le : 2 * j + 2 ≤ P - 1 := by
    have : 2 * j + 2 ≤ 2 * ((P - 1) / 2) := by linarith
    linarith [h2len]
  have h3 : 2 * j ≤ P := le_trans (by linarith) (Nat.sub_le P 1)
  have hrev : oddSlot ((P-1)/2-1-j) = P-2*j := by
    unfold oddSlot
    have h2' : 2 * ((P - 1) / 2 - 1 - j) = P - 1 - 2 - 2 * j := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, h2len, mul_one]
    rw [h2']
    zify [show 1 ≤ P by linarith, Nat.le_sub_of_add_le (by linarith : 2 + 1 ≤ P),
      Nat.le_sub_of_add_le h2j_le, h3]
    ring
  have hsj : oddSlot (s + j) ≤ P :=
    oddSlot_le_of_lt_bitmapLen (by linarith) (Nat.lt_sub_iff_add_lt'.mp hj)
  rw [square_bit hsj]
  unfold bitmapLen
  rw [square_bit (hrev ▸ Nat.sub_le _ _), hrev]
  simp

/-- A shift reads both FTDM records, including their quotients, species and multiplicities. -/
def frameRow (A P s j : ℕ) :=
  pairedRead A (P+3+2*s) (readTDMBurauState A (oddSlot (s+j)))

theorem frameRow_at {A P s j : ℕ} (hA : 0 < A) (hj : 2*j ≤ P) :
    frameRow A P s j = (decodeFTDMSample A (oddSlot (s+j)), decodeFTDMSample A (P-2*j)) := by
  unfold frameRow
  have h2s : 2 * (s + j) = 2 * s + 2 * j := by ring
  have hle : oddSlot (s + j) ≤ P + 3 + 2 * s := by unfold oddSlot; linarith
  rw [pairedRead_at hA hle]
  congr 2; unfold oddSlot
  zify [hj, show 3 + 2 * (s + j) ≤ P + 3 + 2 * s by linarith]; ring

theorem slide_frameRow {A P s j : ℕ} (hA : 0 < A) (hj : 2*(j+1) ≤ P) :
    (frameRow A P (s+1) j).1 = (frameRow A P s (j+1)).1 ∧
    (frameRow A P (s+1) j).2 = (frameRow A P s j).2 := by
  have h2j : 2 * j ≤ P := by
    have : 2 * (j + 1) = 2 * j + 2 := by ring
    linarith
  rw [frameRow_at hA h2j, frameRow_at hA hj, frameRow_at hA h2j]
  simp only [show s+1+j = s+(j+1) by ring, and_self]

theorem frameRow_root_bounds {A P s j : ℕ} (hA : 0 < A) (hj : 2*j+2 ≤ P) :
    let row := frameRow A P s j
    row.1.lpfDivisor ^ row.1.bigOmega ≤ oddSlot (s+j) ∧
      row.2.lpfDivisor ^ row.2.bigOmega ≤ P-2*j := by
  have h2s : 2 * (s + j) = 2 * s + 2 * j := by ring
  have h := KRootReciprocalPlacement.received_pair_roots (E := P+3+2*s)
    (a := oddSlot (s+j)) hA (by unfold oddSlot; linarith) (by unfold oddSlot; linarith)
  have hsub : P + 3 + 2 * s - oddSlot (s + j) = P - 2 * j := by
    unfold oddSlot
    zify [show 2 * j ≤ P by linarith, show 3 + 2 * (s + j) ≤ P + 3 + 2 * s by linarith]; ring
  simpa only [frameRow, hsub] using h

/-- Both endpoint phases repeat at depth modulus d on a K-orial stride R exactly
when d divides the physical displacement. This also covers higher prime powers. -/
theorem stride_phase_iff {d P s j R m : ℕ} (hj : 2*(j+m*R) ≤ P) :
    (oddSlot (s+j) ≡ oddSlot (s+(j+m*R)) [MOD d] ∧
      P-2*(j+m*R) ≡ P-2*j [MOD d]) ↔ d ∣ 2*(m*R) := by
  have hleft : oddSlot (s+(j+m*R)) = oddSlot (s+j)+2*(m*R) := by unfold oddSlot; ring
  have h2j : 2 * j ≤ P := le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_right j (m * R))) hj
  have hle : P - 2 * (j + m * R) ≤ P - 2 * j :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 (Nat.le_add_right j (m * R))) P
  have hdiff : P - 2 * j - (P - 2 * (j + m * R)) = 2 * (m * R) := by
    zify [hj, h2j, hle]; ring
  rw [hleft, Nat.left_modEq_add_iff, Nat.modEq_iff_dvd' hle, hdiff, and_self]

theorem mem_frameWinners {A E a : ℕ} (hA : 0 < A) :
    a ∈ frameWinners A E ↔ (2 ≤ a ∧ a ≤ E/2) ∧ a.Prime ∧ (E-a).Prime := by
  rw [frameWinners_eq_pulsePrimePairs hA]
  simp only [pulsePrimePairs, Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  rintro ⟨ha, hm⟩
  have haE : a ≤ E := le_trans hm (Nat.div_le_self E 2)
  have h2 : 2 ≤ E - a := by have := Nat.mul_div_le E 2; zify [haE]; linarith
  exact and_congr (pulse_species_prime_iff _ _ ha) (pulse_species_prime_iff _ _ h2)

/-- Orient each hit at its smaller endpoint. This gives exactly the native
unordered FTDM winner set, including prime seeds and the diagonal. -/
theorem forward_eq_frameWinners {P Q A s : ℕ} (hA : 0 < A) (hP : P.Prime) (h3 : 3 ≤ P)
    (hQ : IsNextPrimeAboveCutoff P Q) (hstop : P+3+2*s ≤ Q+1) :
    ((shiftedOverlapHits P s).filter (fun j => oddSlot (s+j) ≤ P-2*j)).image
      (fun j => oddSlot (s+j)) = frameWinners A (P+3+2*s) := by
  have hodd : P%2 = 1 := hP.eq_two_or_odd.resolve_left (by linarith)
  have h2len := even_pred_two_mul_div (by linarith) hodd
  ext a; rw [Finset.mem_image, mem_frameWinners hA]; constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj, hord⟩ := Finset.mem_filter.mp hj
    obtain ⟨hr, hl, hp⟩ := (mem_shiftedOverlapHits hodd h3).mp hj
    unfold bitmapLen at hr; unfold oddSlot at *
    have hjs : 2 * (j + s) + 2 ≤ P - 1 := by
      have : 2 * (j + s) + 2 ≤ 2 * ((P - 1) / 2) := by
        have := Nat.lt_sub_iff_add_lt.mp hr; linarith
      linarith [h2len]
    have hexp : 2 * (j + s) = 2 * j + 2 * s := by ring
    have h2j : 2 * j ≤ P := by linarith [Nat.sub_le P 1]
    have heq : P+3+2*s-(3+2*(s+j)) = P-2*j := by
      zify [h2j, show 3 + 2 * (s + j) ≤ P + 3 + 2 * s by linarith]; ring
    have hhalf : 3 + 2 * (s + j) ≤ (P + 3 + 2 * s) / 2 :=
      Nat.le_div_iff_mul_le (by norm_num : 0 < 2) |>.mpr (by zify [h2j] at hord ⊢; linarith)
    exact ⟨⟨by linarith, hhalf⟩, hl, heq ▸ hp⟩
  · rintro ⟨⟨ha, hm⟩, hp, hb⟩
    have he : (P+3+2*s)%2 = 0 := by
      have hp1 : (P + 1) % 2 = 0 := by
        have h' := Nat.add_mod P 1 2; rw [hodd] at h'; exact h'
      rw [show P + 3 + 2 * s = (P + 1) + 2 * (s + 1) by ring,
        Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, hp1]
    have haE : a ≤ P + 3 + 2 * s := le_trans hm (Nat.div_le_self _ 2)
    have h2a : 2 * a ≤ P + 3 + 2 * s := by
      linarith [(Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hm]
    have hoa : a%2 = 1 := by
      rcases hp.eq_two_or_odd with h2a_eq | hoa'
      · have hne2 : P + 3 + 2 * s - a ≠ 2 := by zify [haE]; linarith
        have hodd_b := hb.eq_two_or_odd.resolve_left hne2
        have hm2 := Nat.add_mod a (P + 3 + 2 * s - a) 2
        rw [Nat.add_sub_cancel' haE, he, hodd_b, h2a_eq] at hm2; norm_num at hm2
      · exact hoa'
    have hup : P+3+2*s-a ≤ P := by
      by_contra! hg
      exact hQ.2.2 _ hg (by zify [haE] at hg ⊢; linarith) hb
    have ha_lo : 3 + 2 * s ≤ a := by zify [haE] at hup ⊢; linarith
    have ha_even : (a - (3 + 2 * s)) % 2 = 0 := by
      have hm2 := Nat.add_mod (a - (3 + 2 * s)) (3 + 2 * s) 2
      have h32s : (3 + 2 * s) % 2 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right, add_zero]
      rw [Nat.sub_add_cancel ha_lo, hoa, h32s] at hm2
      rcases Nat.mod_two_eq_zero_or_one (a - (3 + 2 * s)) with h0 | h1
      · exact h0
      · rw [h1] at hm2; norm_num at hm2
    let j := (a-(3+2*s))/2
    have h2j : 2 * j = a - (3 + 2 * s) := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha_even)
    have hslot : oddSlot (s+j) = a := by
      dsimp [j, oddSlot]; rw [show 3 + 2 * (s + j) = 3 + 2 * s + 2 * j by ring,
        h2j, Nat.add_sub_cancel' ha_lo]
    have h2j_z := h2j; zify [ha_lo] at h2j_z
    have h2j_le : 2 * j ≤ P := by zify [haE] at hup ⊢; linarith [h2j_z]
    have hrev : P-2*j = P+3+2*s-a := by zify [h2j_le, haE]; linarith [h2j_z]
    have hj_lt : j < bitmapLen P - s := by
      unfold bitmapLen
      have hjs : (j + s + 1) * 2 ≤ P - 1 := by
        zify [show 1 ≤ P by linarith] at h2j_z ⊢; linarith [h2j_z]
      exact Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_div_iff_mul_le (by norm_num : 0 < 2) |>.mpr hjs))
    refine ⟨j, Finset.mem_filter.mpr ⟨(mem_shiftedOverlapHits hodd h3).mpr
      ⟨hj_lt, hslot ▸ hp, hrev ▸ hb⟩, ?_⟩, hslot⟩
    rw [hslot, hrev]; zify [haE]; linarith

theorem goldbach_of_shifted_hit {P s : ℕ} (hodd : P%2 = 1) (h3 : 3 ≤ P)
    (hh : (shiftedOverlapHits P s).Nonempty) : Nonempty (GoldbachPrimePair (P+3+2*s)) := by
  obtain ⟨j, hj⟩ := hh
  obtain ⟨hr, hl, hu⟩ := (mem_shiftedOverlapHits hodd h3).mp hj
  have hsj := oddSlot_le_of_lt_bitmapLen (by linarith) (lt_of_lt_of_le hr (Nat.sub_le _ _))
  have h2j : 2 * j ≤ P := by
    have : oddSlot j ≤ P := oddSlot_le_of_lt_bitmapLen (by linarith) (lt_of_lt_of_le hr (Nat.sub_le _ _))
    unfold oddSlot at this; linarith
  have hsum : oddSlot (s+j) + (P-2*j) = P+3+2*s := by unfold oddSlot; zify [h2j]; ring
  rcases le_total (oddSlot (s+j)) (P-2*j) with h|h
  · exact ⟨⟨_, _, hl, hu, h, hsum⟩⟩
  · exact ⟨⟨_, _, hu, hl, h, (Nat.add_comm ..).trans hsum⟩⟩

theorem prime_offset_hits {P Q s : ℕ} (hP : P.Prime) (h3 : 3 ≤ P)
    (hQ : IsNextPrimeAboveCutoff P Q) (hstop : P+3+2*s ≤ Q+1) (hc : (oddSlot s).Prime) :
    0 ∈ shiftedOverlapHits P s := by
  have hodd := hP.eq_two_or_odd.resolve_left (by linarith : P ≠ 2)
  have hle : oddSlot s ≤ P := by
    by_contra! h
    exact hQ.2.2 _ h (by unfold oddSlot; linarith) hc
  have h2len := even_pred_two_mul_div (by linarith) hodd
  have hslt : s < (P - 1) / 2 := by
    unfold oddSlot at hle; zify [show 1 ≤ P by linarith] at hle h2len ⊢; linarith
  apply (mem_shiftedOverlapHits hodd h3).mpr
  exact ⟨by unfold bitmapLen; exact Nat.sub_pos_of_lt hslt, by simpa using hc, by simpa using hP⟩

/-- The last prime at or below E-3 supplies the unique anchor of every even E ≥ 6. -/
theorem unique_step {E : ℕ} (h6 : 6 ≤ E) (he : E%2 = 0) :
    ∃! P, P.Prime ∧ 3 ≤ P ∧ ∃ Q s, IsNextPrimeAboveCutoff P Q ∧ E = P+3+2*s ∧ E ≤ Q+1 := by
  let P := Nat.findGreatest Nat.Prime (E-3)
  have h3E : 3 ≤ E - 3 := Nat.le_sub_of_add_le (by linarith)
  have hp : P.Prime := Nat.findGreatest_spec h3E Nat.prime_three
  have h3 : 3 ≤ P := Nat.le_findGreatest h3E Nat.prime_three
  have hle : P ≤ E-3 := Nat.findGreatest_le _
  obtain ⟨Q, hQ, _⟩ := exists_unique_nextPrimeAboveCutoff P
  have hq : E-3 < Q := by
    by_contra! h
    exact (Nat.not_le_of_gt hQ.2.1) (Nat.le_findGreatest h hQ.1)
  have ho := hp.eq_two_or_odd.resolve_left (by linarith : P ≠ 2)
  have hqo := hQ.1.eq_two_or_odd.resolve_left (by linarith [hQ.2.1] : Q ≠ 2)
  have hEP3 : P + 3 ≤ E := Nat.add_le_of_le_sub (by linarith) hle
  have hrem_even : (E - P - 3) % 2 = 0 := by
    have hm := Nat.add_mod (E - (P + 3)) (P + 3) 2
    have hp3 : (P + 3) % 2 = 0 := by have h' := Nat.add_mod P 3 2; rw [ho] at h'; exact h'
    rw [Nat.sub_add_cancel hEP3, he, hp3] at hm
    rcases Nat.mod_two_eq_zero_or_one (E - (P + 3)) with h0 | h1
    · rwa [← Nat.sub_sub] at h0
    · rw [h1] at hm; norm_num at hm
  have hEeq : E = P + 3 + 2 * ((E - P - 3) / 2) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrem_even), Nat.sub_sub,
      Nat.add_comm (P + 3), Nat.sub_add_cancel hEP3]
  have hEQ : E ≤ Q + 1 := by
    have hE_lt : E ≤ Q + 2 := by zify [show 3 ≤ E by linarith] at hq ⊢; linarith
    rcases eq_or_lt_of_le hE_lt with hbad | hlt
    · have hQ2 : (Q + 2) % 2 = 1 := by rw [Nat.add_mod, hqo]
      rw [← hbad, he] at hQ2; norm_num at hQ2
    · exact Nat.lt_succ_iff.mp hlt
  refine ⟨P, ⟨hp, h3, Q, (E-P-3)/2, hQ, hEeq, hEQ⟩, ?_⟩
  rintro p ⟨hp', _, q, s, hnext, hE, hstop⟩
  apply le_antisymm (Nat.le_findGreatest (by zify [show 3 ≤ E by linarith]; linarith) hp')
  by_contra! hlt
  exact hnext.2.2 P hlt (by zify [show 3 ≤ E by linarith] at hle hlt ⊢; linarith) hp

/-- There are exactly (Q-P)/2 shifts, starting at zero. -/
theorem legal_shift_iff {P Q s : ℕ} :
    P+3+2*s ≤ Q+1 ↔ s < (Q-P)/2 := by
  constructor
  · intro h
    have h2 : (s + 1) * 2 ≤ Q - P := by zify [show P ≤ Q by linarith]; linarith
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_div_iff_mul_le (by norm_num) |>.mpr h2)
  · intro h
    have hmul : 2 * s + 2 ≤ 2 * ((Q - P) / 2) := by linarith
    have hdiv := Nat.mul_div_le (Q - P) 2
    have h2 : 2 ≤ Q - P := by linarith
    have hPQ : P ≤ Q := by
      by_contra! hlt; rw [Nat.sub_eq_zero_of_le hlt.le] at h2; norm_num at h2
    zify [hPQ] at hmul hdiv ⊢; linarith

theorem reset_length {P Q : ℕ} (hP : P.Prime) (h3 : 3 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q) :
    bitmapLen Q = bitmapLen P + (Q-P)/2 := by
  have hp := hP.eq_two_or_odd.resolve_left (by linarith : P ≠ 2)
  have hlt := hQ.2.1
  have hq := hQ.1.eq_two_or_odd.resolve_left (by linarith : Q ≠ 2)
  have h1 := even_pred_two_mul_div (by linarith) hp
  have h2 := even_pred_two_mul_div (by linarith) hq
  have h3d := odd_diff_two_mul_div hlt.le hp hq
  unfold bitmapLen
  zify [show 1 ≤ P by linarith, show 1 ≤ Q by linarith, hlt.le] at h1 h2 h3d ⊢; linarith

/-- Every old bit survives, the gap interior reads zero, and the landing prime reads one. -/
theorem reset_bits {P Q i : ℕ} (h3 : 3 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q)
    (hi : i < bitmapLen Q) :
    forwardBitmapBit Q i = if i < bitmapLen P then forwardBitmapBit P i
      else if oddSlot i = Q then 1 else 0 := by
  have hlt := hQ.2.1
  have hle : oddSlot i ≤ Q := oddSlot_le_of_lt_bitmapLen (by linarith) hi
  rw [square_bit hle]
  by_cases hold : i < bitmapLen P
  · rw [ite_eq_left hold, square_bit (oddSlot_le_of_lt_bitmapLen (by linarith) hold)]
  · rw [ite_eq_right hold]
    by_cases heq : oddSlot i = Q
    · simp [heq, hQ.1]
    · have hlo : P < oddSlot i := by
        unfold bitmapLen at hold; unfold oddSlot
        have hlen : (P - 1) / 2 ≤ i := le_of_not_gt hold
        have hlt' : P - 1 < 2 * ((P - 1) / 2) + 2 := by
          have := Nat.div_add_mod (P - 1) 2
          have := Nat.mod_lt (P - 1) (by norm_num : 0 < 2)
          linarith
        zify [show 1 ≤ P by linarith] at hlt' hlen ⊢; linarith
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
  have hp := hP.eq_two_or_odd.resolve_left (by linarith : P ≠ 2)
  have hlt := hQ.2.1
  have hq := hQ.1.eq_two_or_odd.resolve_left (by linarith : Q ≠ 2)
  have hk : P + 2 * ((Q - P) / 2) = Q := by
    rw [odd_diff_two_mul_div hlt.le hp hq, Nat.add_sub_cancel' hlt.le]
  have hk_pos : 1 ≤ (Q - P) / 2 := by
    have h2 : 2 ≤ Q - P := by
      rcases eq_or_lt_of_le (show P + 1 ≤ Q from hlt) with hbad | hgt
      · have hP2 : (P + 1) % 2 = 0 := by rw [Nat.add_mod, hp]
        rw [hbad, hq] at hP2; norm_num at hP2
      · zify [hlt.le] at hgt ⊢; linarith
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
  have h2j : 2 * j ≤ P := by
    have : 2 * (j + 1) = 2 * j + 2 := by ring
    linarith
  have h2kj : 2 * ((Q - P) / 2 + j) ≤ Q := by
    have : 2 * ((Q - P) / 2 + j) = 2 * ((Q - P) / 2) + 2 * j := by ring
    linarith
  rw [frameRow_at hA h2kj, frameRow_at hA hj, frameRow_at hA h2j]
  have hs1 : (Q - P) / 2 - 1 + (j + 1) = (Q - P) / 2 + j := by zify [hk_pos]; ring
  have hs2 : Q - 2 * ((Q - P) / 2 + j) = P - 2 * j := by zify [h2j, h2kj] at hk ⊢; linarith
  simp only [Nat.zero_add, hs1, hs2, and_self]

/-- Middle indices in the convention on pp. 141–147 of the forward-frame draft. -/
def middleIndices (P : ℕ) : Finset ℕ := Finset.Icc (P/8) (3*P/8)

/-- A physical middle index retained at the first and last anchors was present
at every intermediate anchor. Its square-root pulse has the same value there. -/
theorem middle_through_resets {P T Q i : ℕ} (hp : P.Prime) (h5 : 5 ≤ P)
    (hPT : P ≤ T) (hTQ : T ≤ Q) (hi : i ∈ middleIndices P ∩ middleIndices Q) :
    i ∈ middleIndices T ∧ forwardBitmapBit T i = forwardBitmapBit P i := by
  have ho := hp.eq_two_or_odd.resolve_left (by linarith : P ≠ 2)
  obtain ⟨⟨_, hu⟩, ⟨hl, _⟩⟩ := (by
    simpa only [middleIndices, Finset.mem_inter, Finset.mem_Icc] using hi :
      (P/8 ≤ i ∧ i ≤ 3*P/8) ∧ (Q/8 ≤ i ∧ i ≤ 3*Q/8))
  have hle : oddSlot i ≤ P := by
    unfold oddSlot
    have h8i : 8 * i ≤ 3 * P := le_trans (Nat.mul_le_mul_left 8 hu) (Nat.mul_div_le (3 * P) 8)
    rcases lt_or_ge P 12 with h12 | h12
    · obtain ⟨k, hk⟩ : ∃ k, P = 5 + 2 * k :=
        ⟨(P - 5) / 2, by
          have hm := Nat.add_mod (P - 5) 5 2
          rw [Nat.sub_add_cancel h5, ho] at hm
          rcases Nat.mod_two_eq_zero_or_one (P - 5) with h0 | h1
          · rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0), Nat.add_sub_cancel' h5]
          · rw [h1] at hm; norm_num at hm⟩
      subst P
      rcases k with _ | _ | _ | _ | k
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
    · linarith
  refine ⟨Finset.mem_Icc.mpr ⟨le_trans (Nat.div_le_div_right hTQ) hl,
    le_trans hu (Nat.div_le_div_right (Nat.mul_le_mul_left 3 hPT))⟩, ?_⟩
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
    ext i; simp only [middleIndices, Finset.mem_inter, Finset.mem_Icc]
    have hP8 : P / 8 ≤ Q / 8 := Nat.div_le_div_right hlt.le
    have hQ8 : 3 * P / 8 ≤ 3 * Q / 8 := Nat.div_le_div_right (Nat.mul_le_mul_left 3 hlt.le)
    exact ⟨fun ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ => ⟨h3, h2⟩,
      fun ⟨h1, h2⟩ => ⟨⟨le_trans hP8 h1, h2⟩, ⟨h1, le_trans h2 hQ8⟩⟩⟩
  rw [hI]
  have hdivP : 8 * (P / 8) ≤ P := Nat.mul_div_le P 8
  have hdivP' : P < 8 * (P / 8) + 8 := by
    have := Nat.div_add_mod P 8; have := Nat.mod_lt P (by norm_num : 0 < 8); linarith
  have hdivQ : 8 * (Q / 8) ≤ Q := Nat.mul_div_le Q 8
  have hdivQ' : Q < 8 * (Q / 8) + 8 := by
    have := Nat.div_add_mod Q 8; have := Nat.mod_lt Q (by norm_num : 0 < 8); linarith
  have hdiv3P : 8 * (3 * P / 8) ≤ 3 * P := Nat.mul_div_le (3 * P) 8
  have hdiv3P' : 3 * P < 8 * (3 * P / 8) + 8 := by
    have := Nat.div_add_mod (3 * P) 8; have := Nat.mod_lt (3 * P) (by norm_num : 0 < 8); linarith
  refine ⟨rfl, fun i hi => (middle_through_resets hp h5 hlt.le le_rfl (hI ▸ hi)).2, ?_, ?_⟩
  · rw [Nat.card_Icc]
    rcases le_or_gt (Q / 8) (3 * P / 8 + 1) with hle_q | hgt_q
    · zify [hlt.le, hle_q] at hgap ⊢
      zify at hdivQ hdiv3P'
      linarith
    · rw [Nat.sub_eq_zero_of_le hgt_q.le]
      have h8 : 8 * (3 * P / 8 + 1) ≤ 8 * (Q / 8) := Nat.mul_le_mul_left 8 hgt_q.le
      zify [hlt.le] at hgap ⊢
      zify at hdiv3P' hdivQ h8
      linarith
  · rw [middleIndices, Nat.card_Icc, Nat.card_Icc]
    have hP_le : P / 8 ≤ 3 * P / 8 + 1 :=
      le_trans (Nat.div_le_div_right (by linarith : P ≤ 3 * P)) (Nat.le_succ _)
    rcases le_or_gt (Q / 8) (3 * P / 8 + 1) with hle_q | hgt_q
    · have hsub_le : 3 * P / 8 + 1 - Q / 8 ≤ 3 * P / 8 + 1 - P / 8 :=
        Nat.sub_le_sub_left (Nat.div_le_div_right hlt.le) _
      have hpq8 : P / 8 ≤ Q / 8 := Nat.div_le_div_right hlt.le
      have h8pq : 8 * (P / 8) ≤ 8 * (Q / 8) := Nat.mul_le_mul_left 8 hpq8
      zify [hP_le, hle_q, hsub_le, hlt.le] at hgap ⊢
      zify at hdivP' hdivQ h8pq
      linarith
    · rw [Nat.sub_eq_zero_of_le hgt_q.le, Nat.sub_zero]
      have h8 : 8 * (3 * P / 8 + 1) ≤ 8 * (Q / 8) := Nat.mul_le_mul_left 8 hgt_q.le
      zify [hP_le, hlt.le] at hgap ⊢
      zify at hdivP hdivQ' hdiv3P h8
      linarith

/-- A gap at an odd prime whose width reaches d, including gaps wider than d. -/
def gapReaches (d P : ℕ) : Prop :=
  P.Prime ∧ 3 ≤ P ∧ ∃ Q, IsNextPrimeAboveCutoff P Q ∧ d ≤ Q-P

private theorem gapReaches_iff_bounded (d P : ℕ) :
    gapReaches d P ↔ P.Prime ∧ 3 ≤ P ∧
      ∃ Q ∈ Finset.Icc (P + 1) (P.factorial + 1),
        (Q.Prime ∧ P < Q ∧ ∀ n ∈ Finset.Ioo P Q, ¬ n.Prime) ∧ d ≤ Q - P := by
  constructor
  · rintro ⟨hp, h3, Q, hQ, hd⟩
    refine ⟨hp, h3, Q, Finset.mem_Icc.mpr ⟨hQ.2.1, ?_⟩, ⟨hQ.1, hQ.2.1, fun n hn => by
      have hn' := Finset.mem_Ioo.mp hn; exact hQ.2.2 n hn'.1 hn'.2⟩, hd⟩
    let M := P.factorial + 1
    have hM2 : 2 ≤ M := Nat.succ_le_succ (Nat.factorial_pos P)
    have hMp : M.minFac.Prime := Nat.minFac_prime (by linarith)
    have hP_lt : P < M.minFac := by
      by_contra! hle
      exact hMp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.dvd_factorial hMp.pos hle)).mp
        (Nat.minFac_dvd M)))
    have hQM : Q ≤ M.minFac := by
      by_contra! hlt; exact hQ.2.2 M.minFac hP_lt hlt hMp
    exact le_trans hQM (Nat.minFac_le (by linarith))
  · rintro ⟨hp, h3, Q, _, ⟨hQp, hPQ, hmid⟩, hd⟩
    exact ⟨hp, h3, Q, ⟨hQp, hPQ, fun n h1 h2 => hmid n (Finset.mem_Ioo.mpr ⟨h1, h2⟩)⟩, hd⟩

/-- The first anchor reaching the threshold for shift s is within X exactly
when some step anchored through X actually uses that shift. -/
theorem shift_occurs_iff_first_incidence (X s : ℕ) :
    (∃ P ≤ X, P.Prime ∧ 3 ≤ P ∧ ∃ Q, IsNextPrimeAboveCutoff P Q ∧ P+3+2*s ≤ Q+1) ↔
    ∃ F ≤ X, IsLeast {P | gapReaches (2*(s+1)) P} F := by
  let _ : DecidablePred (gapReaches (2 * (s + 1))) :=
    fun P => decidable_of_iff' _ (gapReaches_iff_bounded (2 * (s + 1)) P)
  constructor
  · rintro ⟨P, hPX, hp, h3, Q, hQ, hstop⟩
    have hreach : gapReaches (2*(s+1)) P := ⟨hp, h3, Q, hQ, by
      zify [hQ.2.1.le]; linarith⟩
    have hex : ∃ p, gapReaches (2*(s+1)) p := ⟨P, hreach⟩
    exact ⟨Nat.find hex, (Nat.find_min' hex hreach).trans hPX,
      Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
  · rintro ⟨F, hFX, hfirst⟩
    obtain ⟨hp, h3, Q, hQ, hgap⟩ := hfirst.1
    exact ⟨F, hFX, hp, h3, Q, hQ, by zify [hQ.2.1.le] at hgap ⊢; linarith⟩

/-- Gate 1 on a wheel-rough physical slot in a consecutive-prime gap.
The least owner is external to W and its square has already appeared. -/
theorem gate_one_owner_floor {P Q W n : ℕ} (hQ : IsNextPrimeAboveCutoff P Q)
    (hlo : P < n) (hhi : n < Q) (hn : 2 ≤ n) (hrough : n.Coprime W) :
    n.minFac.Prime ∧ ¬ n.minFac ∣ W ∧ n.minFac^2 ≤ n ∧ n.minFac^2+1 ≤ Q := by
  have hp := Nat.minFac_prime (by linarith : n ≠ 1)
  have hsq := Nat.minFac_sq_le_self (by linarith : 0 < n) (hQ.2.2 n hlo hhi)
  exact ⟨hp, fun hd => Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd _) hd hrough,
    hsq, by linarith⟩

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
    exact hbefore.not_ge (hfirst.2 (show gapReaches _ P from ⟨hp, by linarith, Q, hQ, hg⟩))
  have hlt := hQ.2.1
  have ho := hp.eq_two_or_odd.resolve_left (by linarith : P ≠ 2)
  have hqo := hQ.1.eq_two_or_odd.resolve_left (by linarith : Q ≠ 2)
  have hQP_even : (Q - P) % 2 = 0 := by
    have hm := Nat.add_mod (Q - P) P 2
    rw [Nat.sub_add_cancel hlt.le, hqo, ho] at hm
    rcases Nat.mod_two_eq_zero_or_one (Q - P) with h0 | h1
    · exact h0
    · rw [h1] at hm; norm_num at hm
  have hb : Q-P ≤ 2*H := by
    have hle1 : Q - P ≤ 2 * H + 1 := Nat.lt_succ_iff.mp (by linarith)
    rcases eq_or_lt_of_le hle1 with hbad | hok
    · have hm1 : (2 * H + 1) % 2 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [← hbad, hQP_even] at hm1; norm_num at hm1
    · exact Nat.lt_succ_iff.mp hok
  have hs_lt : s < H := by zify [hlt.le] at hstop hb ⊢; linarith
  exact ⟨hs_lt, hb, (replayed_middle hp h5 hQ hb).2.2.2⟩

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
  have hle : Q ≤ n := by by_contra! h; exact hQ.2.2 n (by linarith) h hp
  exact ⟨le_trans hle hhi, by linarith⟩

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
  rw [← (exists_unique_nextPrimeAboveCutoff P).unique hQ hg] at hle
  exact ⟨hle, by linarith⟩

/-- Sufficiency of hits at the composite offsets above the current checked
prefix. Prime offsets are automatic at j=0. -/
theorem binary_goldbach_of_composite_step_hits
    (hh : ∀ P Q s, P.Prime → 3 ≤ P → IsNextPrimeAboveCutoff P Q →
      4194304 < P+3+2*s → P+3+2*s ≤ Q+1 → ¬ (oddSlot s).Prime →
        (shiftedOverlapHits P s).Nonempty) {E : ℕ} (h4 : 4 ≤ E) (he : E%2 = 0) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases hsmall : E ≤ 4194304
  · exact SquareTailCoverage.goldbach_through_4194304 h4 hsmall he
  have h6 : 6 ≤ E := by have := lt_of_not_ge hsmall; linarith
  obtain ⟨P, ⟨hp, h3, Q, s, hQ, hE, hstop⟩, _⟩ := unique_step h6 he
  subst E
  apply goldbach_of_shifted_hit (hp.eq_two_or_odd.resolve_left (by linarith)) h3
  by_cases hc : (oddSlot s).Prime
  · exact ⟨0, prime_offset_hits hp h3 hQ hstop hc⟩
  · exact hh P Q s hp h3 hQ (lt_of_not_ge hsmall) hstop hc

private def allTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | d + 1, s => allTree f d s && allTree f d (s + 2 ^ d)

private theorem allTree_sound (f : ℕ → Bool) :
    ∀ d s i : ℕ, allTree f d s = true → s ≤ i → i < s + 2 ^ d → f i = true
  | 0, s, i, h, hlo, hhi => by
    have : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rwa [this]
  | d + 1, s, i, h, hlo, hhi => by
    simp only [allTree, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with hlt | hge
    · exact allTree_sound f d s i h.1 hlo hlt
    · exact allTree_sound f d (s + 2 ^ d) i h.2 hge (by rw [pow_succ] at hhi; linarith)

private def chkGap113 (p : ℕ) : Bool :=
  !Nat.blt p 113 || !isPrimeSqrtExec p ||
    (List.range 9).any (fun i => isPrimeSqrtExec (p + 1 + i))

private theorem cg113_0 : allTree chkGap113 5 0 = true := rfl
private theorem cg113_1 : allTree chkGap113 5 32 = true := rfl
private theorem cg113_2 : allTree chkGap113 5 64 = true := rfl
private theorem cg113_3 : allTree chkGap113 5 96 = true := rfl

private theorem short_gaps_before_113 {p : ℕ} (hp : p < 113) : chkGap113 p = true := by
  rcases lt_or_ge p 64 with h2 | h2
  · rcases lt_or_ge p 32 with h1 | h1
    · exact allTree_sound chkGap113 5 0 p cg113_0 (Nat.zero_le p) h1
    · exact allTree_sound chkGap113 5 32 p cg113_1 h1 h2
  · rcases lt_or_ge p 96 with h3 | h3
    · exact allTree_sound chkGap113 5 64 p cg113_2 h2 h3
    · exact allTree_sound chkGap113 5 96 p cg113_3 h3 (lt_of_lt_of_le hp (by norm_num))

/-- The gap 113 to 127 is the first to reach width ten. This certifies the
threshold even though the first gap of exactly ten starts later. -/
theorem first_gap_reaching_ten : IsLeast {p | gapReaches 10 p} 113 := by
  have hp113 : (113 : ℕ).Prime := by norm_num
  have hp127 : (127 : ℕ).Prime := by norm_num
  have hnext : IsNextPrimeAboveCutoff 113 127 := by
    refine ⟨hp127, by norm_num, ?_⟩
    intro n hlo hhi hn
    interval_cases n <;> norm_num at hn
  refine ⟨⟨hp113, by norm_num, 127, hnext, by norm_num⟩, ?_⟩
  rintro p ⟨hp, _, Q, hQ, hgap⟩
  by_contra! hsmall
  have hv := short_gaps_before_113 hsmall
  simp only [chkGap113, Bool.or_eq_true, Bool.not_eq_true'] at hv
  rcases hv with (hv | hv) | hv
  · rw [Nat.blt_eq.mpr hsmall] at hv; exact Bool.noConfusion hv
  · rw [(isPrimeSqrtExec_eq_true_iff_prime _).mpr hp] at hv; exact Bool.noConfusion hv
  · obtain ⟨i, hi, hl⟩ := List.any_eq_true.mp hv
    have h9 := List.mem_range.mp hi
    exact hQ.2.2 _ (by linarith) (by zify [hQ.2.1.le] at hgap ⊢; linarith)
      ((isPrimeSqrtExec_eq_true_iff_prime _).mp hl)

/-- A prime already present at backward slot j can be reused at any legal
shift for which its new complement is prime. Both addresses then belong to
the old frame by consecutiveness, without a separate clipping test. -/
theorem hit_of_replayed_prime {P Q s j : ℕ} (hp : P.Prime) (h3 : 3 ≤ P)
    (hQ : IsNextPrimeAboveCutoff P Q) (hstop : P+3+2*s ≤ Q+1)
    (hu : (P-2*j).Prime) (hl : (oddSlot (s+j)).Prime) : j ∈ shiftedOverlapHits P s := by
  have hodd := hp.eq_two_or_odd.resolve_left (by linarith : P ≠ 2)
  have h2j_lt : 2 * j + 2 ≤ P := by
    by_contra! hlt
    have h0 : P - 2 * j ≤ 1 := Nat.sub_le_iff_le_add.mpr (by linarith)
    linarith [hu.two_le]
  have h3_le : 3 ≤ P - 2 * j := by
    rcases hu.eq_two_or_odd with h2 | hodd_u
    · have hm := Nat.add_mod (P - 2 * j) (2 * j) 2
      rw [Nat.sub_add_cancel (by linarith), hodd, h2, Nat.mul_mod_right] at hm
      norm_num at hm
    · have := hu.two_le; rcases eq_or_lt_of_le this with heq | hgt
      · rw [← heq] at hodd_u; norm_num at hodd_u
      · exact hgt
  have hltQ : oddSlot (s + j) < Q := by
    unfold oddSlot
    have : 2 * (s + j) = 2 * s + 2 * j := by ring
    zify [show 2 * j ≤ P by linarith] at h3_le; linarith
  have hle : oddSlot (s+j) ≤ P := by
    by_contra! h
    exact hQ.2.2 _ h hltQ hl
  have h2len := even_pred_two_mul_div (by linarith) hodd
  have hjs : s + j < (P - 1) / 2 := by
    unfold oddSlot at hle; zify [show 1 ≤ P by linarith] at hle h2len ⊢; linarith
  exact (mem_shiftedOverlapHits hodd h3).mpr
    ⟨by unfold bitmapLen; exact Nat.lt_sub_of_add_lt (by linarith), hl, hu⟩

/-- The seven backward distances are 2j. At the last shift the largest lower
translate is 3 + 2*(140+139) = 561, so explicit per-shift witnesses serve the whole step. -/
private def backwardSlots282 : List ℕ := [24, 33, 49, 76, 103, 105, 139]

private theorem upper_primes282_prop :
    (436273009 - 2 * 24 : ℕ).Prime ∧ (436273009 - 2 * 33 : ℕ).Prime ∧
    (436273009 - 2 * 49 : ℕ).Prime ∧ (436273009 - 2 * 76 : ℕ).Prime ∧
    (436273009 - 2 * 103 : ℕ).Prime ∧ (436273009 - 2 * 105 : ℕ).Prime ∧
    (436273009 - 2 * 139 : ℕ).Prime := by
  change (436272961 : ℕ).Prime ∧ (436272943 : ℕ).Prime ∧ (436272911 : ℕ).Prime ∧
    (436272857 : ℕ).Prime ∧ (436272803 : ℕ).Prime ∧ (436272799 : ℕ).Prime ∧
    (436272731 : ℕ).Prime
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 37]}, .lucas {root := 2, primeFactors := [2, 5, 61, 149]},
      .lucas {root := 7, primeFactors := [2, 3, 5, 454451]}, .lucas {root := 3, primeFactors := [2, 149]},
      .lucas {root := 2, primeFactors := [2, 5, 29]}, .lucas {root := 5, primeFactors := [2, 3, 1451]},
      .lucas {root := 3, primeFactors := [2, 3, 7, 1193, 8707]}, .lucas {root := 2, primeFactors := [2, 3, 23]},
      .lucas {root := 3, primeFactors := [2, 3, 139]}, .lucas {root := 2, primeFactors := [2, 3, 5, 7, 83, 2503]},
      .lucas {root := 14, primeFactors := [2, 5, 43627291]}, .lucas {root := 5, primeFactors := [2, 3, 13]},
      .lucas {root := 2, primeFactors := [2, 11, 19]}, .lucas {root := 3, primeFactors := [2, 157, 419, 829]},
      .lucas {root := 3, primeFactors := [2, 3, 5, 11]}, .lucas {root := 17, primeFactors := [2, 3, 13, 71, 331]},
      .lucas {root := 6, primeFactors := [2, 7, 17, 1833079]}, .lucas {root := 12, primeFactors := [2, 3, 5, 59, 79]},
      .lucas {root := 3, primeFactors := [2, 5, 139831]}, .lucas {root := 6, primeFactors := [2, 3, 13, 5593241]},
      .lucas {root := 5, primeFactors := [2, 3, 13, 139831]}, .lucas {root := 2, primeFactors := [2, 5, 43627273]}])

private theorem upper_prime_at {j : ℕ} (hj : j ∈ backwardSlots282) :
    (436273009 - 2 * j).Prime := by
  simp only [backwardSlots282, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upper_primes282_prop.1
  · exact upper_primes282_prop.2.1
  · exact upper_primes282_prop.2.2.1
  · exact upper_primes282_prop.2.2.2.1
  · exact upper_primes282_prop.2.2.2.2.1
  · exact upper_primes282_prop.2.2.2.2.2.1
  · exact upper_primes282_prop.2.2.2.2.2.2

private def wj0 : List ℕ := [49, 24, 33, 49, 24, 24, 49, 33, 24, 76, 24, 24, 76, 49, 24, 49, 24, 33, 49, 24, 33, 76, 33, 24, 49, 24, 24, 103, 24, 24, 103, 24, 105, 49, 33, 33]
private def wj1 : List ℕ := [49, 76, 24, 49, 24, 33, 76, 24, 24, 49, 49, 33, 49, 24, 24, 76, 33, 24, 76, 33, 24, 76, 24, 105, 139, 24, 33, 49, 24, 24, 49, 105, 105, 49, 24, 24]
private def wj2 : List ℕ := [103, 24, 24, 49, 76, 33, 49, 33, 24, 49, 33, 105, 49, 33, 24, 103, 24, 24, 49, 24, 105, 139, 24, 24, 49, 33, 105, 76, 24, 33, 76, 24, 33, 49, 24, 33]
private def wj3 : List ℕ := [49, 24, 24, 103, 33, 24, 76, 24, 24, 76, 49, 33, 103, 24, 33, 49, 33, 105, 49, 76, 24, 49, 24, 24, 76, 24, 33, 103, 49, 105, 76, 33, 24]

private def chkWJ (base len : ℕ) (wj : List ℕ) : Bool :=
  (wj.length == len) &&
    (List.zipWith (fun i j => backwardSlots282.contains j &&
      isPrimeSqrtExec (oddSlot (base + i + j))) (List.range len) wj).all id

private theorem wj0_chk : chkWJ 0 36 wj0 = true := rfl
private theorem wj1_chk : chkWJ 36 36 wj1 = true := rfl
private theorem wj2_chk : chkWJ 72 36 wj2 = true := rfl
private theorem wj3_chk : chkWJ 108 33 wj3 = true := rfl

private theorem witness_of_chkWJ {base len : ℕ} {wj : List ℕ}
    (hchk : chkWJ base len wj = true) {i : ℕ} (hi : i < len) :
    ∃ j ∈ backwardSlots282, (oddSlot (base + i + j)).Prime := by
  simp only [chkWJ, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, id_eq] at hchk
  have hzi : i < (List.range len).length := by rw [List.length_range]; exact hi
  have hzj : i < wj.length := by rw [hchk.1]; exact hi
  have hmem : (backwardSlots282.contains wj[i] &&
      isPrimeSqrtExec (oddSlot (base + (List.range len)[i] + wj[i]))) ∈
      List.zipWith (fun i j => backwardSlots282.contains j &&
        isPrimeSqrtExec (oddSlot (base + i + j))) (List.range len) wj :=
    List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zipWith, List.length_range, hchk.1, min_self]; exact hi, by simp⟩
  have hval := hchk.2 _ hmem
  simp only [Bool.and_eq_true, List.contains_iff_mem, isPrimeSqrtExec_eq_true_iff_prime,
    List.getElem_range] at hval
  exact ⟨wj[i], hval.1, hval.2⟩

private theorem lower_cover282_prop {s : ℕ} (hs : s < 141) :
    ∃ j ∈ backwardSlots282, (oddSlot (s + j)).Prime := by
  rcases lt_or_ge s 72 with h2 | h2
  · rcases lt_or_ge s 36 with h1 | h1
    · simpa using witness_of_chkWJ wj0_chk h1
    · obtain ⟨j, hj, hp⟩ := witness_of_chkWJ wj1_chk (Nat.sub_lt_left_of_lt_add h1 h2)
      rw [Nat.add_sub_cancel' h1] at hp; exact ⟨j, hj, hp⟩
  · rcases lt_or_ge s 108 with h3 | h3
    · obtain ⟨j, hj, hp⟩ := witness_of_chkWJ wj2_chk (Nat.sub_lt_left_of_lt_add h2 h3)
      rw [Nat.add_sub_cancel' h2] at hp; exact ⟨j, hj, hp⟩
    · obtain ⟨j, hj, hp⟩ := witness_of_chkWJ wj3_chk (Nat.sub_lt_left_of_lt_add h3 hs)
      rw [Nat.add_sub_cancel' h3] at hp; exact ⟨j, hj, hp⟩

theorem gap282_every_shift {s : ℕ} (hs : s < 141) : (shiftedOverlapHits 436273009 s).Nonempty := by
  obtain ⟨j, hj, hl⟩ := lower_cover282_prop hs
  obtain ⟨hp, hnext, _⟩ := GuardedShield.consecutive_primes_at_436273009
  exact ⟨j, hit_of_replayed_prime hp (by norm_num) hnext (by linarith) (upper_prime_at hj) hl⟩

theorem goldbach_on_gap282_step {E : ℕ} (hlo : 436273012 ≤ E) (hhi : E ≤ 436273292)
    (he : E%2 = 0) : Nonempty (GoldbachPrimePair E) := by
  let s := (E-436273012)/2
  have hev : (E - 436273012) % 2 = 0 := by
    have hm := Nat.add_mod (E - 436273012) 436273012 2
    rw [Nat.sub_add_cancel hlo, he] at hm
    rcases Nat.mod_two_eq_zero_or_one (E - 436273012) with h0 | h1
    · exact h0
    · rw [h1] at hm; norm_num at hm
  have h2s : 2 * s = E - 436273012 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)
  have hE : E = 436273009+3+2*s := by zify [hlo] at h2s ⊢; linarith
  have hs_lt : s < 141 := by zify [hlo] at h2s ⊢; linarith
  rw [hE]
  exact goldbach_of_shifted_hit (by norm_num) (by norm_num) (gap282_every_shift hs_lt)

open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet (buildFTDMLocalWindowSet)

/-- A prime divisor of the translated lower endpoint also divides the target
exactly when it is the prime on the reversed row. -/
theorem replay_divisor_dvd_target_iff {P s j q : ℕ} (hu : (P-2*j).Prime)
    (hq : q.Prime) (hd : q ∣ oddSlot (s+j)) :
    q ∣ P+3+2*s ↔ q = P-2*j := by
  have h₂ := hu.two_le
  have h2j : 2 * j ≤ P := by
    by_contra! hlt
    have h0 : P - 2 * j = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [h0] at h₂; norm_num at h₂
  have he : oddSlot (s+j) + (P-2*j) = P+3+2*s := by unfold oddSlot; zify [h2j]; ring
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
  have h₂ (j : ℕ) : 2 ≤ a j := by dsimp [a, oddSlot]; linarith
  have hw : J ∩ shiftedOverlapHits P s = J.filter (fun j => (a j).Prime) := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_filter, and_congr_right_iff]
    intro hj
    exact ⟨fun hh => ((mem_shiftedOverlapHits
      (hp.eq_two_or_odd.resolve_left (by linarith)) h3).mp hh).2.1,
      hit_of_replayed_prime hp h3 hQ hstop (hJ j hj).1⟩
  have hm : (blocked : Set ℕ).MapsTo (fun j => (a j).minFac) (replayOwnerSources P s H J) := by
    intro j hj
    obtain ⟨hjJ, hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨hu, hH⟩ := hJ j hjJ
    have ha := h₂ j
    have hpr := Nat.minFac_prime (by linarith : a j ≠ 1)
    have hs := Nat.minFac_sq_le_self (by linarith : 0 < a j) hc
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

