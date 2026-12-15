import LagClipped
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairRowSpaceDualAndQOuterDispersion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset LegendreClosure.KorialFTDMFilterBank GoldbachCondX1RowSpaceAndBDHFano

def netSlots (A : Finset ℕ) (f : ℕ → ℤ) (p : ℕ) := (strikeMass f A p).toNat

/-- Falling second moment after opposite signs in the column have paired. -/
def pairExposure (A S : Finset ℕ) (f : ℕ → ℤ) : ℕ :=
  ∑ p ∈ S, p * (netSlots A f p * (netSlots A f p - 1))

def afterFirst (A S : Finset ℕ) (f : ℕ → ℤ) : ℕ :=
  ∑ p ∈ S, (netSlots A f p - 1)

variable {A S : Finset ℕ} {p : ℕ} {f : ℕ → ℤ}

theorem net_slots_le (A : Finset ℕ) (p : ℕ) (hf : ∀ x, f x ≤ 1) :
    netSlots A f p ≤ channelHitCount A p := by
  apply Int.toNat_le.mpr
  have hi := sum_le_sum (s:=strikeOn A p) (fun x _ => hf x)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hi
  unfold strikeMass strikeOn channelHitCount
  exact hi

theorem charge_after_first (A S : Finset ℕ) (hf : ∀ x, f x ≤ 1) :
    ∑ p ∈ S, strikeMass f A p ≤ (firstHits A S 1:ℤ) + afterFirst A S f := by
  rw [firstHits,afterFirst,Nat.cast_sum,Nat.cast_sum,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  refine (Int.self_le_toNat _).trans ?_
  change (netSlots A f p:ℤ) ≤ _
  rw [←Nat.cast_add,Int.ofNat_le]
  have h := net_slots_le A p hf
  rcases Nat.eq_zero_or_pos (netSlots A f p) with he|he
  · rw [he]; exact Nat.zero_le _
  rw [min_eq_left (le_trans he h),Nat.add_sub_of_le he]

theorem after_first_square (A : Finset ℕ) (f : ℕ → ℤ) (hp : ∀ p ∈ S, 0 < p) :
    (afterFirst A S f:ℚ)^2 ≤ (∑ p ∈ S, (1:ℚ)/p) * pairExposure A S f := by
  have hq (p) (h : p ∈ S) : 0 < (1:ℚ)/p := by have := hp p h; positivity
  have he := mass_cs S (fun p => ((netSlots A f p - 1:ℕ):ℚ)) (fun p => 1/(p:ℚ))
    (fun p h => (hq p h).le) (fun p h hh => False.elim ((hq p h).ne' hh))
  rw [afterFirst,Nat.cast_sum]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg (fun p h => (hq p h).le)))
  rw [pairExposure,Nat.cast_sum]
  apply sum_le_sum
  intro p _
  rw [div_div_eq_mul_div,div_one,mul_comm]
  have h := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (netSlots A f p-1)
    (Nat.sub_le (netSlots A f p) 1))
  rw [sq]
  exact_mod_cast h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
