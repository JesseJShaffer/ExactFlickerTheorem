import StripContact
import StripLadder
import StripCounts
import QuotaColumns
import QuotaBalance
import PairExposure
import PairBandRead
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N M b l r : ℕ}

def stripKeys (l r M : ℕ) := gapPrimes (2*M*l) r

def stripStarts (N b M : ℕ) :=
  clippedHits (headRows N b) (stripKeys (gridRoot N) N M) (fun _ => 1) M +
  clippedHits (headRows N b) (stripKeys b (gridRoot N) M) (upperSign N) M

def stripRest (N b M : ℕ) :=
  clippedTail (headRows N b) (stripKeys (gridRoot N) N M) (fun _ => 1) M +
  clippedTail (headRows N b) (stripKeys b (gridRoot N) M) (upperSign N) M

def stripCost (N b M : ℕ) :=
  3 * clippedSquare (headRows N b) (stripKeys (gridRoot N) N M) (fun _ => 1) M +
  5 * clippedSquare (headRows N b) (stripKeys b (gridRoot N) M) (upperSign N) M

theorem strip_subset (hm : 1 ≤ M) (l r : ℕ) : stripKeys l r M ⊆ gapPrimes l r := by
  intro p hp
  obtain ⟨h,hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity))
    (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩,hd⟩

theorem strip_first_le (hm : 1 ≤ M) (N b : ℕ) : stripStarts N b M ≤ quotaStarts N b M :=
  Nat.add_le_add (sum_le_sum_of_subset (strip_subset hm _ _))
    (sum_le_sum_of_subset (strip_subset hm _ _))

theorem strip_partition (hm : 1 ≤ M) (l r : ℕ) :
    gapPrimes l r = gapPrimes l (min (2*M*l) r) ∪ stripKeys l r M ∧
      Disjoint (gapPrimes l (min (2*M*l) r)) (stripKeys l r M) := by
  rcases le_or_gt (2*M*l) r with h|h
  · rw [min_eq_left h]
    exact gap_cut (Nat.le_mul_of_pos_left l (by positivity)) h
  have he : stripKeys l r M = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    exact h.not_ge (ha.le.trans hb)
  simp [he,min_eq_right h.le]

theorem strip_column_sum (hm : 1 ≤ M) (l r : ℕ) {f : ℕ → ℤ} (hf : ∀ x, f x ≤ 1) :
    clippedHits (headRows N b) (gapPrimes l r) f M +
      clippedTail (headRows N b) (gapPrimes l r) f M ≤
    stripBill N b l (min (2*M*l) r) + clippedHits (headRows N b) (stripKeys l r M) f M +
      clippedTail (headRows N b) (stripKeys l r M) f M := by
  have hc (S : Finset ℕ) :
      clippedHits (headRows N b) S f M + clippedTail (headRows N b) S f M =
        ∑ p ∈ S, netSlots (headRows N b) f p := by
    rw [clippedHits,clippedTail,liveKeys,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split
    · rename_i hp
      rw [min_eq_left hp.le,Nat.add_sub_of_le hp.le]
    rename_i hp
    rw [min_eq_right (le_of_not_gt hp),add_zero]
  obtain ⟨he,hd⟩ := strip_partition hm l r
  rw [hc,add_assoc,hc,he,sum_union hd]
  exact Nat.add_le_add_right (sum_le_sum fun p _ => net_slots_le _ p hf) _

theorem strip_balance (hm : 1 ≤ M) (N b : ℕ) :
    ((headRows N b).card:ℤ) ≤ bandRead N b (gridRoot N) + stripContact N b M +
      stripStarts N b M + stripRest N b M := by
  have ha := strip_column_sum (N:=N) (b:=b) hm (gridRoot N) N (f:=fun _ => 1) (fun _ => le_rfl)
  have hd := strip_column_sum (N:=N) (b:=b) hm b (gridRoot N) (f:=upperSign N)
    (fun _ => sub_le_self _ (Int.natCast_nonneg _))
  have ht : quotaStarts N b M + quotaRest N b M ≤
      stripContact N b M + stripStarts N b M + stripRest N b M := by
    unfold quotaStarts quotaRest stripContact stripStarts stripRest
    linarith only [ha,hd]
  have hh : ((quotaStarts N b M:ℤ) + quotaRest N b M) ≤
      stripContact N b M + (stripStarts N b M:ℤ) + stripRest N b M := by exact_mod_cast ht
  linarith only [hh,quota_balance N b M]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
