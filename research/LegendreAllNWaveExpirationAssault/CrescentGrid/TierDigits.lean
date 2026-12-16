import TierThreshold
import MirrorDigits
import PowerSubsets
import PowerHalf
import PowerGuard

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

variable {i j : ℕ}

def tierBlocks (N x j : ℕ) :=
  (primeDivisorSupport x).filter fun p => oddHeight N (sourcePower x p) = j

def tierRead (N x j : ℕ) : ℤ :=
  ∑ S ∈ shortPowers N x with S ⊆ tierBlocks N x j, (-1:ℤ)^S.card

/-- These are columns d, not entire x. The unit belongs to every tier. -/
def tierDigits (N x j : ℕ) :=
  (unitaryDigits N x).filter fun d =>
    ∀ p ∈ primeDivisorSupport d, oddHeight N (sourcePower d p) = j

def tierProduct (N b x : ℕ) : ℤ :=
  ∏ j ∈ Icc 0 (powerRungs N b), tierRead N x j

theorem tier_digit_read (hx : x ∈ shellSet N) :
    (∑ d ∈ tierDigits N x j, (-1:ℤ)^smallOmega d) = tierRead N x j := by
  have ht (d : ℕ) (hd : d ∈ unitaryDigits N x) :
      (∀ p ∈ primeDivisorSupport d, oddHeight N (sourcePower d p) = j) ↔
        primeDivisorSupport d ⊆ tierBlocks N x j := by
    obtain ⟨hi,hc⟩ := mem_filter.mp hd
    obtain ⟨hp,_,dv⟩ := (placed_digit_iff hx).mp hi
    have hu := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt (mem_Ioc.mp hx).1) dv) hp
    have he (p : ℕ) (h : p ∈ primeDivisorSupport d) := whole_powers_read hp hu hc h
    simp only [Nat.mul_div_cancel' dv] at he
    have hs := mem_powerset.mp (mem_filter.mp (unitary_source hx hd).1).1
    exact ⟨fun h p hq => mem_filter.mpr ⟨hs hq,by rw [he p hq]; exact h p hq⟩,
      fun h p hq => by rw [←he p hq]; exact (mem_filter.mp (h hq)).2⟩
  refine sum_bij' (fun d _ => primeDivisorSupport d) (fun T _ => sourceProduct x T) ?_ ?_
    (fun _ h => (unitary_source hx (mem_filter.mp h).1).2)
    (fun _ h => (unitary_address hx (mem_filter.mp h).1).2)
    (fun _ _ => rfl)
  · intro d hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(unitary_source hx h1).1,(ht _ h1).mp h2⟩
  intro T hT
  obtain ⟨h1,h2⟩ := mem_filter.mp hT
  obtain ⟨ha,hb⟩ := unitary_address hx h1
  exact mem_filter.mpr ⟨ha,(ht _ ha).mpr (by rwa [hb])⟩

theorem tier_short_complete (hx : x ∈ shellSet N) (hs : sourceProduct x (tierBlocks N x i) ≤ N) :
    tierRead N x i = ∏ _p ∈ tierBlocks N x i, (1 + (-1:ℤ)) := by
  have ht : tierBlocks N x i ⊆ primeDivisorSupport x := filter_subset ..
  have he : ((shortPowers N x).filter fun T => T ⊆ tierBlocks N x i)
      = (tierBlocks N x i).powerset := by
    ext T
    refine ⟨fun h => mem_powerset.mpr (mem_filter.mp h).2,fun h => ?_⟩
    have hh := mem_powerset.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hh.trans ht),
      (source_mono (Nat.one_le_of_lt (mem_Ioc.mp hx).1) hh ht).trans hs⟩,hh⟩
  rw [tierRead,he,prod_one_add]
  simp only [prod_const]

theorem tier_other_side (hx : x ∈ shellSet N) (hne : i ≠ j) :
    sourceProduct x (tierBlocks N x i) ≤ N ∨ sourceProduct x (tierBlocks N x j) ≤ N := by
  have hs : tierBlocks N x j ⊆ primeDivisorSupport x \ tierBlocks N x i := by
    intro p hp
    obtain ⟨hv,ht⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨hv,fun h => hne ((mem_filter.mp h).2.symm.trans ht)⟩
  rcases le_or_gt (sourceProduct x (tierBlocks N x j)) N with ht|ht
  · exact Or.inr ht
  exact Or.inl ((power_horizon hx (filter_subset ..)).mpr (ht.trans_le
    (source_mono (Nat.one_le_of_lt (mem_Ioc.mp hx).1) hs sdiff_subset)))


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
