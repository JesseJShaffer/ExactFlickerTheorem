import OddReturn
import ReturnPairs
import CutPrice
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N b c d u : ℕ} {a : ℕ × ℕ}

def returnRoom (N c : ℕ) := ((N-c)^2-1)/(2*(c+1))

def earlyHit (N : ℕ) (a : ℕ × ℕ) := a.1*a.2 + 2*a.1 ≤ N*N+2*N

instance (N : ℕ) : DecidablePred (earlyHit N) :=
  fun a => inferInstanceAs (Decidable (a.1*a.2 + 2*a.1 ≤ N*N+2*N))

theorem early_price (N b c : ℕ) :
    ((returnPairs N b c).filter (earlyHit N)).card ≤ returnRoom N c := by
  rw [←Nat.sub_zero (returnRoom N c),←Nat.card_Ioc]
  refine card_le_card_of_injOn (fun a => (encode N a).1) ?_ ?_
  · rintro ⟨d,u⟩ ha
    obtain ⟨hh,hr⟩ := mem_filter.mp ha
    have hf := (mem_filter.mp hh).1
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (return_base hh).1).1
    change c < d at h1
    obtain ⟨_,ht⟩ := return_top hf rfl hr
    have hs : N-d+1 ≤ N-c := by
      change d ≤ N at h2
      linarith only [h1,Nat.sub_add_cancel (h1.le.trans h2),Nat.sub_add_cancel h2]
    refine mem_Ioc.mpr ⟨(encode_read (dvd_refl 2) hf).2.2.1,
      (Nat.le_div_iff_mul_le (by positivity : 0 < 2*(c+1))).mpr ?_⟩
    rw [Nat.mul_comm]
    exact Nat.le_sub_one_of_lt ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)).trans_lt
      (ht.trans_le (Nat.pow_le_pow_left hs _)))
  rintro ⟨d,u⟩ ha ⟨e,v⟩ hb he
  obtain ⟨hh,hr⟩ := mem_filter.mp ha
  obtain ⟨hk,hs⟩ := mem_filter.mp hb
  have hf := (mem_filter.mp hh).1
  have hg := (mem_filter.mp hk).1
  have h1 := (return_top (δ:=(encode N (d,u)).1) (y:=(encode N (d,u)).2) hf rfl hr).1
  have h2 := (return_top (δ:=(encode N (e,v)).1) (y:=(encode N (e,v)).2) hg rfl hs).1
  dsimp only at he
  rw [he] at h1
  have hv := Prod.ext he (h1.trans h2.symm)
  exact (encode_read (dvd_refl 2) hf).1.symm.trans
    ((congrArg (sides N) hv).trans (encode_read (dvd_refl 2) hg).1)

theorem last_price (N b c : ℕ) :
    ((returnPairs N b c).filter fun a => ¬ earlyHit N a).card ≤ (returnBases N c).card := by
  refine card_le_card_of_injOn Prod.fst (fun a ha => (return_base (mem_filter.mp ha).1).1) ?_
  have hu {d u v : ℕ} (ha : (d,u) ∈ returnPairs N b c)
      (hh : (d,v) ∈ returnPairs N b c) (hr : ¬earlyHit N (d,u)) : v ≤ u := by
    obtain ⟨i,hi⟩ := (return_base ha).2
    obtain ⟨j,hj⟩ := (return_base hh).2
    have ht := (mem_Ioc.mp (mem_filter.mp
      (mem_factorPairs.mp (mem_filter.mp hh).1).1).1).2
    by_contra! h
    change u = _ at hi
    change v = _ at hj
    have h2 : u+2 ≤ v := by linarith [show i+1 ≤ j from Nat.succ_le_of_lt (by linarith)]
    apply hr
    change d*u+2*d ≤ _
    rw [mul_comm 2 d, ←mul_add]
    exact (Nat.mul_le_mul_left d h2).trans ht
  rintro ⟨d,u⟩ ha ⟨e,v⟩ hb he
  change d = e at he
  subst e
  obtain ⟨hf,hs⟩ := mem_filter.mp ha
  obtain ⟨hg,ht⟩ := mem_filter.mp hb
  exact Prod.ext rfl (le_antisymm (hu hg hf ht) (hu hf hg hs))

theorem return_price (hb : 2 ≤ b) (hc : 1 ≤ c) :
    laterCount N b c ≤ (returnBases N c).card + returnRoom N c := by
  rw [←return_card hb hc,←card_filter_add_card_filter_not (earlyHit N),add_comm]
  exact Nat.add_le_add (last_price ..) (early_price ..)


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
