import PowerHalf
import MirrorDigits
import PowerSubsets
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}
variable {c d : ℕ}

open PowerBitmapAndBackfillClock

/-- The short subsets whose complete prime powers lie below the cut.
    Their product may exceed c. The empty subset is included. -/
def cutMarks (N c x : ℕ) :=
  (shortPowers N x).filter fun T => ∀ p ∈ T, sourcePower x p ≤ c

def crossedMarks (N c x : ℕ) :=
  (shortPowers N x).filter fun T => ¬∀ p ∈ T, sourcePower x p ≤ c

def laterBlocks (N c x : ℕ) :=
  (shortSources N x).filter fun p => c < sourcePower x p

def cutBit (N c x : ℕ) := (cutMarks N c x).card % 2
def crossedBit (N c x : ℕ) := (crossedMarks N c x).card % 2
def cutBalance (N c x : ℕ) := (cutBit N c x : ℤ) - (laterBlocks N c x).card

theorem cut_short_count (hi : x ∈ shellSet N) :
    (cutMarks N c x).card = ((unitaryDigits N x).filter fun d =>
      ∀ p ∈ primeDivisorSupport d, sourcePower d p ≤ c).card := by
  have ht (d : ℕ) (hd : d ∈ unitaryDigits N x) :
      (∀ p ∈ primeDivisorSupport d, sourcePower d p ≤ c) ↔
      ∀ p ∈ primeDivisorSupport d, sourcePower x p ≤ c := by
    obtain ⟨ha,hc⟩ := mem_filter.mp hd
    obtain ⟨hp,_,dv⟩ := (placed_digit_iff hi).mp ha
    have hu := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt (mem_Ioc.mp hi).1) dv) hp
    have he (p : ℕ) (h : p ∈ primeDivisorSupport d) := whole_powers_read hp hu hc h
    simp only [Nat.mul_div_cancel' dv] at he
    exact ⟨fun h p hq => by rw [he p hq]; exact h p hq,
      fun h p hq => by rw [←he p hq]; exact h p hq⟩
  symm
  refine card_bij' (fun d _ => primeDivisorSupport d) (fun T _ => sourceProduct x T) ?_ ?_
    (fun _ h => (unitary_source hi (mem_filter.mp h).1).2)
    (fun _ h => (unitary_address hi (mem_filter.mp h).1).2)
  · intro v hv
    obtain ⟨h1,h2⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(unitary_source hi h1).1,(ht _ h1).mp h2⟩
  intro T hT
  obtain ⟨h1,h2⟩ := mem_filter.mp hT
  obtain ⟨ha,hb⟩ := unitary_address hi h1
  exact mem_filter.mpr ⟨ha,(ht _ ha).mpr (by rwa [hb])⟩

theorem later_witness (hi : x ∈ shellSet N) (hs : S ∈ crossedMarks N c x) :
    ∃ p ∈ S, p ∈ laterBlocks N c x := by
  obtain ⟨ht,h⟩ := mem_filter.mp hs
  push Not at h
  obtain ⟨p,hp,hc⟩ := h
  exact ⟨p,hp,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mp (mem_filter.mp ht).1 hp,source_at_most hi ht hp⟩,hc⟩⟩

theorem cut_bits_exact (hi : x ∈ shellSet N) (h2 : 2 ≤ x) :
    cutBit N c x = (if smallOmega x = 1 then 1 else 0) + crossedBit N c x := by
  have hs : (cutMarks N c x).card + (crossedMarks N c x).card = (shortPowers N x).card :=
    card_filter_add_card_filter_not ..
  have hh := power_half_count hi
  split
  · next h =>
      have hz : crossedMarks N c x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T ht
        obtain ⟨p,_,hp⟩ := later_witness hi ht
        rw [laterBlocks,single_no_short hi h,filter_empty] at hp
        exact notMem_empty _ hp
      rw [h,pow_one] at hh
      rw [hz,card_empty] at hs
      rw [cutBit,crossedBit,hz,show (cutMarks N c x).card = 1 by linarith]
      rfl
  next h =>
    have hw : 2 ≤ smallOmega x := lt_of_le_of_ne (clock_nonunit h2) (Ne.symm h)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hw
    rw [hj,pow_add] at hh
    have he : Even ((cutMarks N c x).card + (crossedMarks N c x).card) :=
      ⟨2^j,by norm_num at hh;linarith⟩
    have hv := Nat.even_add.mp he
    rw [zero_add,cutBit,crossedBit]
    simp only [Nat.even_iff] at hv
    rcases Nat.mod_two_eq_zero_or_one (cutMarks N c x).card with ha|ha
    · exact ha.trans (hv.mp ha).symm
    exact ha.trans ((Nat.mod_two_eq_zero_or_one _).resolve_left
      (fun h0 => (by norm_num : (1:ℕ) ≠ 0) (ha.symm.trans (hv.mpr h0)))).symm


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
