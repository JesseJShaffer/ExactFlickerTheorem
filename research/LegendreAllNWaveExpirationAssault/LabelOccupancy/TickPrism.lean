import LabelTicks
import EvenLabelEnergy
import LiftedColumns
import LiftedSupply
import LabelPulses
import Topologies.ModularTopologies
import FlickerWaveform.PrefixCoset_Definition
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock Topologies.ModularTopologies
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FlickerWaveform.PrefixCoset_Definition
variable {N b H k n : ℕ} {i j : Contact}

/-- Contacts contributing to one and the same window. -/
def tickRows (N b H k : ℕ) :=
  (contacts N b).filter fun i => k ∈ labelTicks H i

def tickCofactor (i : Contact) := i.2/(i.1+1)

theorem tick_diameter (hn : 64 ≤ N) (h2 : 2 ≤ b) (hh : H ≤ N.sqrt+1)
    (hi : i ∈ tickRows N b H k) (hj : j ∈ tickRows N b H k) :
    i.1 = j.1 ∧ tickCofactor i < tickCofactor j + 2*H := by
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have he := tick_owner hn h2 hh hi hj hi' hj'
  refine ⟨he,?_⟩
  have h : evenLabel i < evenLabel j+2*H := by
    rw [←double_label h2 hi,←double_label h2 hj]
    linarith only [(mem_Ico.mp hi').1,(mem_Ico.mp hj').2]
  change i.1+1+tickCofactor i < j.1+1+tickCofactor j+2*H at h
  rw [he,add_assoc (j.1+1) (tickCofactor j)] at h
  exact Nat.lt_of_add_lt_add_left h

theorem cofactor_prefix (hb : genPrimeAt n ≤ b) (hi : i ∈ contacts N b) :
    (tickCofactor i).Coprime (genPrimorial n) := by
  have hr := (mem_filter.mp (mem_filter.mp (mem_sigma.mp hi).2).1).2
  refine Nat.coprime_of_dvd' fun p hp hd hw => False.elim ?_
  have he := ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp).mp hw
  exact (above_bank_iff.mp hr p hp (hd.trans (Nat.div_dvd_of_dvd
    (mem_filter.mp (mem_sigma.mp hi).2).2))).not_ge (he.trans hb)

/-- Quotient slots project injectively to a generated prefix. -/
theorem tick_unit_bound (hn : 64 ≤ N) (h2 : 2 ≤ b) (hh : H ≤ N.sqrt+1)
    (hb : genPrimeAt n ≤ b) (hw : 2*H ≤ genPrimorial n) (k : ℕ) :
    (tickRows N b H k).card ≤ (genPrimorial n).totient := by
  let W := genPrimorial n
  rw [←unitResidueFinset_card_eq_totient]
  apply card_le_card_of_injOn (fun i => tickCofactor i % W)
  · intro i hi
    have hc := cofactor_prefix hb (mem_filter.mp hi).1
    have hw' : 0 < W := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le n)
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw'),?_⟩
    rwa [Nat.Coprime,←Nat.gcd_rec,Nat.gcd_comm]
  intro i hi j hj he
  obtain ⟨ht,hu⟩ := tick_diameter hn h2 hh hi hj
  have hv := (tick_diameter hn h2 hh hj hi).2
  have eq : tickCofactor i = tickCofactor j := by
    apply Nat.ModEq.eq_of_abs_lt (show Nat.ModEq W (tickCofactor i) (tickCofactor j) from he)
    have h1 : (tickCofactor i:ℤ) < tickCofactor j + W := by
      exact_mod_cast hu.trans_le (Nat.add_le_add_left hw _)
    have h2' : (tickCofactor j:ℤ) < tickCofactor i + W := by
      exact_mod_cast hv.trans_le (Nat.add_le_add_left hw _)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  apply contact_injection hn h2 (mem_filter.mp hi).1 (mem_filter.mp hj).1
  exact congrArg₂ (· + ·) (congrArg Nat.succ ht) eq

theorem tick_digit_balance (hn : 64 ≤ N) (h2 : 2 ≤ b) (hs : b ≤ N.sqrt)
    (hh : H ≤ N.sqrt+1) (k : ℕ) :
    tickSum N H (contacts N b) k =
      ((tickRows N b H k).card:ℤ) - ((tickRows N b H k).biUnion (complementDigits N b)).card := by
  have hd : (tickRows N b H k : Set Contact).PairwiseDisjoint (complementDigits N b) := by
    intro i hi j hj h
    have ht := (tick_diameter hn h2 hh hi hj).1
    exact disjoint_complement_digits h2 j.1 (mem_filter.mpr ⟨(mem_filter.mp hi).1,ht⟩)
      (mem_filter.mpr ⟨(mem_filter.mp hj).1,rfl⟩) h
  rw [tickSum,←sum_filter,card_biUnion hd]
  change ∑ i ∈ tickRows N b H k, upperSign N i.2 = _
  rw [sum_congr (s₁:=tickRows N b H k) rfl (fun _ hi => complement_sign_read h2 hs (mem_filter.mp hi).1),
    sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_sum]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
