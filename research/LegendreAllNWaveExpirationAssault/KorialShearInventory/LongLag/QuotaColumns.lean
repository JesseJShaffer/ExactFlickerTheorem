import LagClipped
import PairExposure
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairRowSpaceDualAndQOuterDispersion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset LegendreClosure.KorialFTDMFilterBank GoldbachCondX1RowSpaceAndBDHFano
variable {A S : Finset ℕ} {f : ℕ → ℤ} {M : ℕ}

def liveKeys (A S : Finset ℕ) (f : ℕ → ℤ) (M : ℕ) :=
  S.filter fun p => M < netSlots A f p

def clippedRate (A S : Finset ℕ) (f : ℕ → ℤ) (M : ℕ) :=
  ∑ p ∈ liveKeys A S f M, (1:ℚ)/p

def clippedSquare (A S : Finset ℕ) (f : ℕ → ℤ) (M : ℕ) :=
  ∑ p ∈ S, p * (netSlots A f p-M)^2

def clippedHits (A S : Finset ℕ) (f : ℕ → ℤ) (M : ℕ) :=
  ∑ p ∈ S, min M (netSlots A f p)

def clippedTail (A S : Finset ℕ) (f : ℕ → ℤ) (M : ℕ) :=
  ∑ p ∈ liveKeys A S f M, (netSlots A f p-M)

theorem clipped_head_le (A S : Finset ℕ) (M : ℕ) (hf : ∀ x, f x ≤ 1) :
    clippedHits A S f M ≤ firstHits A S M := by
  change clippedHits A S f M ≤ ∑ p ∈ S, min M (channelHitCount A p)
  exact sum_le_sum fun p _ => min_le_min_left M (net_slots_le A p hf)

theorem clipped_total (A S : Finset ℕ) (f : ℕ → ℤ) (M : ℕ) :
    ∑ p ∈ S, strikeMass f A p ≤ ((clippedHits A S f M : ℕ):ℤ) + clippedTail A S f M := by
  rw [clippedTail,liveKeys,sum_filter,clippedHits,←Nat.cast_add,←sum_add_distrib,Nat.cast_sum]
  apply sum_le_sum
  intro p _
  refine (Int.self_le_toNat _).trans ?_
  change (netSlots A f p:ℤ) ≤ _
  rcases le_or_gt (netSlots A f p) M with h|h
  · simp [min_eq_right h,h.not_gt]
  rw [ite_eq_left h,min_eq_left h.le,Nat.add_sub_of_le h.le]

theorem clipped_rate_le (A S : Finset ℕ) (f : ℕ → ℤ) (M : ℕ) :
    clippedRate A S f M ≤ ∑ p ∈ S, (1:ℚ)/p :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)

theorem clipped_pair_square (A : Finset ℕ) (f : ℕ → ℤ) (M : ℕ) (hp : ∀ p ∈ S, 0 < p) :
    (clippedTail A S f M:ℚ)^2 ≤ clippedRate A S f M * clippedSquare A S f M := by
  have hq (p) (h : p ∈ liveKeys A S f M) : 0 < (1:ℚ)/p := by
    have := hp p (mem_filter.mp h).1
    positivity
  have he := mass_cs (liveKeys A S f M) (fun p => ((netSlots A f p-M:ℕ):ℚ))
    (fun p => 1/(p:ℚ)) (fun p h => (hq p h).le) (fun p h hh => False.elim ((hq p h).ne' hh))
  rw [clippedTail,Nat.cast_sum]
  refine he.trans_eq ?_
  rw [clippedRate,clippedSquare,Nat.cast_sum]
  congr 1
  rw [liveKeys,sum_filter]
  apply sum_congr rfl
  intro p _
  split
  · rw [div_div_eq_mul_div,div_one,mul_comm]
    simp only [Nat.cast_mul,Nat.cast_pow]
  rename_i h
  simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
