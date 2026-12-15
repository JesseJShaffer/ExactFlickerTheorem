import SupportCombs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {S T : Finset ℕ} {A B p : ℕ}

def combGram (S T : Finset ℕ) (A B : ℕ) : ℤ :=
  ∑ x ∈ Ioc A B, combTrack S x * combTrack T x

theorem hit_quotient_gram (hS : primeRails S) (hT : primeRails T)
    (hp : p.Prime) (hs : p ∉ S) (ht : p ∉ T) :
    (∑ x ∈ (Ioc A B).filter (p ∣ ·), combTrack S x * combTrack T x) =
      combGram S T (A/p) (B/p) := by
  symm
  apply sum_bij' (fun u _ => p*u) (fun x _ => x/p)
  · intro u hu
    obtain ⟨hl,hb⟩ := mem_Ioc.mp hu
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩, dvd_mul_right ..⟩
    · simpa [mul_comm] using ((Nat.div_lt_iff_lt_mul hp.pos).mp hl)
    simpa [mul_comm] using ((Nat.le_div_iff_mul_le hp.pos).mp hb)
  · intro x hx
    obtain ⟨hi,hd⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr
      (by rwa [mul_comm, Nat.mul_div_cancel' hd]),Nat.div_le_div_right h2⟩
  · exact fun i _ => Nat.mul_div_cancel_left i hp.pos
  · exact fun i hi => Nat.mul_div_cancel' (mem_filter.mp hi).2
  intro u _
  rw [comb_remove hS hp hs,comb_remove hT hp ht]

/-- A prime occurring on one track gives a signed carry. On both
tracks it leaves the squared comb response. -/
theorem comb_gram_step (hS : primeRails S) (hT : primeRails T)
    (hp : p.Prime) (hs : p ∉ S) (ht : p ∉ T) (A B : ℕ) :
    combGram (insert p S) T A B =
      combGram S T A B - p*combGram S T (A/p) (B/p) ∧
    combGram (insert p S) (insert p T) A B =
      combGram S T A B + (p:ℤ)*(p-2)*combGram S T (A/p) (B/p) := by
  rw [←hit_quotient_gram hS hT hp hs ht,sum_filter]
  constructor
  · rw [combGram,combGram,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [comb_insert hs]
    split <;> ring
  rw [combGram,combGram,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [comb_insert hs,comb_insert ht]
  split <;> ring

theorem comb_gram_swap (S T : Finset ℕ) (A B : ℕ) : combGram S T A B = combGram T S A B :=
  sum_congr rfl fun _ _ => mul_comm ..

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
