import ReturnFactorial
import ReturnPairs
import ReturnPrice
import PowerZero
import PowerSubsets
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N b c d u : ℕ} {a : ℕ × ℕ}

theorem return_base_unique (hs : N ≤ 2*c) {a d : ℕ}
    (ha : a ∈ returnBases N c) (hd : d ∈ returnBases N c) (he : a.minFac = d.minFac) :
    a = d := by
  have hp (v : ℕ) (hv : v ∈ returnBases N c) : 1 < v := by
    have h := mem_Ioc.mp (mem_filter.mp hv).1
    linarith only [hs,h.1,h.2]
  obtain ⟨e1,h1⟩ := single_source_depth (hp a ha) (mem_filter.mp ha).2.2
  have e2 := (single_source_depth (hp d hd) (mem_filter.mp hd).2.2).1
  rw [sourcePower] at e1 e2
  rw [←he] at e2
  have ht {v w l k : ℕ} (hv : v ∈ returnBases N c) (hw : w ∈ returnBases N c)
      (h : a.minFac^l = v) (h' : a.minFac^k = w) : k ≤ l := by
    by_contra! h0
    have h2 := Nat.pow_le_pow_right h1.pos (show l+1 ≤ k from h0)
    rw [pow_succ,h,h'] at h2
    have hh := (mem_Ioc.mp (mem_filter.mp hw).1).2
    have hc := (mem_Ioc.mp (mem_filter.mp hv).1).1
    have hj := Nat.mul_le_mul_left v h1.two_le
    linarith only [hc,hj,h2,hs,hh]
  exact e1.symm.trans ((congrArg (a.minFac^·)
    (le_antisymm (ht hd ha e2 e1) (ht ha hd e1 e2))).trans e2)

theorem return_base_limit (hs : N ≤ 2*c) :
    (returnBases N c).card ≤ (gapPrimes c N).card + Nat.sqrt N := by
  rw [←card_filter_add_card_filter_not Nat.Prime]
  refine Nat.add_le_add (card_le_card ?_) ?_
  · intro d hd
    obtain ⟨hh,hp⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(mem_filter.mp hh).1,hp⟩
  rw [←Nat.sub_zero (Nat.sqrt N),←Nat.card_Ioc]
  refine card_le_card_of_injOn Nat.minFac ?_ (fun _ ha _ hd => return_base_unique hs
    (mem_filter.mp ha).1 (mem_filter.mp hd).1)
  intro v hv
  obtain ⟨hh,hp⟩ := mem_filter.mp hv
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hh).1
  refine mem_Ioc.mpr ⟨Nat.minFac_pos _,Nat.le_sqrt.mpr ?_⟩
  rw [←sq]
  exact (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hl) hp).trans hu

theorem return_rungs {k j R : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hN : c+R=N)
    (hs : R ≤ c) (ht : N ≤ 2^j*R) (hk : 2^k ≤ c+1) :
    k*laterCount N b c ≤ (j+2)*R + k*(Nat.sqrt N + returnRoom N c) := by
  have hu := return_base_limit (show N ≤ 2*c by linarith)
  have hh := (return_price (N:=N) hb hc).trans (Nat.add_le_add_right hu _)
  rw [add_assoc] at hh
  refine (Nat.mul_le_mul_left k hh).trans ?_
  rw [mul_add]
  exact Nat.add_le_add_right (return_rung_price hN hs ht hk) _


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
