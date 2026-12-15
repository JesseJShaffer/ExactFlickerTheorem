import PairBandRead
import PairBalance
import PairExposure
import LiftedSupply
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairRowSpaceDualAndQOuterDispersion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset GoldbachCondX1RowSpaceAndBDHFano

def repeatKeys (A S : Finset ℕ) (f : ℕ → ℤ) :=
  S.filter (fun p => 1 < netSlots A f p)

def firstHalves (A S : Finset ℕ) (f : ℕ → ℤ) : ℚ :=
  ∑ p ∈ S, if 1 < netSlots A f p then (1:ℚ) else 2*(netSlots A f p:ℚ)

def oddRemainder (A S : Finset ℕ) (f : ℕ → ℤ) : ℚ :=
  ∑ p ∈ repeatKeys A S f, (2*(netSlots A f p:ℚ)-1)

theorem twice_charge (A S : Finset ℕ) (f : ℕ → ℤ) :
    2*(∑ p ∈ S, (strikeMass f A p:ℚ)) ≤ firstHalves A S f + oddRemainder A S f := by
  rw [firstHalves,oddRemainder,repeatKeys,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hh : (strikeMass f A p:ℚ) ≤ netSlots A f p := by
    exact_mod_cast Int.self_le_toNat (strikeMass f A p)
  split <;> linarith

theorem net_repeat_square (A S : Finset ℕ) (f : ℕ → ℤ) :
    ∑ p ∈ repeatKeys A S f, (2*(netSlots A f p:ℚ)-1)^2 / (1/(p:ℚ)) =
      4*(pairExposure A S f:ℚ) + ∑ p ∈ repeatKeys A S f, (p:ℚ) := by
  rw [repeatKeys,pairExposure,Nat.cast_sum,mul_sum,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  split
  · rename_i hp
    rw [div_div_eq_mul_div,div_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.le]
    push_cast
    ring
  · rename_i hp
    have hh := Nat.sub_eq_zero_of_le (le_of_not_gt hp)
    simp [hh]

theorem repeat_bound (A S : Finset ℕ) (f : ℕ → ℤ) (hp : ∀ p ∈ S, 0 < p) :
    oddRemainder A S f ^ 2 ≤ (∑ p ∈ repeatKeys A S f, (1:ℚ)/p) *
      (4*(pairExposure A S f:ℚ) + ∑ p ∈ repeatKeys A S f, (p:ℚ)) := by
  have hpos p (h : p ∈ repeatKeys A S f) : 0 < (1:ℚ)/p := by
    have := hp p (mem_filter.mp h).1
    positivity
  rw [←net_repeat_square]
  exact mass_cs _ _ _ (fun p h => (hpos p h).le)
    (fun p h he => False.elim ((hpos p h).ne' he))

/-- The lower input can come from the clipped strike bound. Only columns
with a surviving pair take part in the reciprocal sum. -/
theorem centered_pair_bound {N t : ℕ} (b : ℕ) (ht : t ≤ N) {L : ℕ}
    (hs : L ≤ (headRows N b).card) :
    let A := headRows N b
    let H := gapPrimes (gridRoot N) N
    let D := gapPrimes b t
    let f := fun _ : ℕ => (1:ℤ)
    let g := upperSign N
    let P := repeatKeys A H f
    let Q := repeatKeys A D g
    (max 0 (2*((L:ℚ) - bandRead N b t) - firstHalves A H f - firstHalves A D g))^2 ≤
      ((∑ p ∈ P, (1:ℚ)/p)/3 + (∑ p ∈ Q, (1:ℚ)/p)/5) *
      (4*(jointExposure N b t:ℚ) + 3*(∑ p ∈ P, (p:ℚ)) + 5*∑ p ∈ Q, (p:ℚ)) := by
  intro A H D f g P Q
  have hu := twice_charge A H f
  have hv := twice_charge A D g
  have ht' := congrArg (fun x : ℤ => (x:ℚ)) (band_read_split b ht)
  push_cast at ht'
  have hL : (L:ℚ) ≤ A.card := by exact_mod_cast hs
  have hh : 2*((L:ℚ) - bandRead N b t) - firstHalves A H f - firstHalves A D g ≤
      oddRemainder A H f + oddRemainder A D g := by
    unfold A H D f g at *
    linarith only [hu,hv,ht',hL]
  have hpos (a c : ℕ) p (h : p ∈ gapPrimes a c) := (mem_filter.mp h).2.pos
  have hsum (S : Finset ℕ) : 0 ≤ ∑ p ∈ S, (1:ℚ)/p := sum_nonneg fun _ _ => by positivity
  have hnr (S : Finset ℕ) : 0 ≤ ∑ p ∈ S, (p:ℚ) := sum_nonneg fun _ _ => by positivity
  have hp := cross_price (repeat_bound A H f (hpos _ _)) (repeat_bound A D g (hpos _ _))
    (add_nonneg (by positivity) (hnr _)) (add_nonneg (by positivity) (hnr _)) (hsum P) (hsum Q)
  have he := pow_le_pow_left₀ (le_max_left ..)
    (max_le (abs_nonneg _) (hh.trans (le_abs_self _))) 2
  rw [sq_abs] at he
  refine he.trans (hp.trans_eq ?_)
  unfold P Q H D f g A jointExposure
  push_cast
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
