import OwnerPriorGram
import ContactPriorPrice
import ContactScale
import ReciprocalPhaseDepth
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

/-- A symmetric neighborhood of radius L on the physical shell. -/
def closePeer (L x v : ℕ) := x < v+L ∧ v < x+L

instance closePeerInst (L x v : ℕ) : Decidable (closePeer L x v) :=
  inferInstanceAs (Decidable (x < v+L ∧ v < x+L))

def closeOwnerPairs (Y : Finset ℕ) (L : ℕ) :=
  ∑ x ∈ Y, (Y.filter (closePeer L x)).card

def distantOwnerPairs (Y : Finset ℕ) (L : ℕ) :=
  ∑ x ∈ Y, (Y.filter fun v => ¬ closePeer L x v).card

def ownerPairPrice (X A S : Finset ℕ) (L : ℕ) (f : Finset ℕ → ℕ → ℕ) :=
  ∑ p ∈ S, (f (priorOwner A p) L:ℚ) / (priorOwner X p).card

def ownerBoard (N : ℕ) := (shellSet N).filter (isZRough (phaseHead N))
def ownerLabels (N : ℕ) := gapPrimes (phaseHead N) (contactTop N)
def ownerBill (N L : ℕ) (f : Finset ℕ → ℕ → ℕ) : ℚ :=
  (priorMass (ownerBoard N) (ownerLabels N):ℚ) *
    ownerPairPrice (ownerBoard N) (contactWindow N) (ownerLabels N) L f

theorem owner_window_sub (N : ℕ) : contactWindow N ⊆ ownerBoard N := by
  intro x hx
  obtain ⟨hs,hb,_⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs,hb⟩

theorem owner_pair_all (Y : Finset ℕ) (L : ℕ) :
    closeOwnerPairs Y L + distantOwnerPairs Y L = Y.card^2 := by
  rw [closeOwnerPairs,distantOwnerPairs,←sum_add_distrib]
  simp only [card_filter_add_card_filter_not,sum_const,smul_eq_mul,sq]

theorem owner_pair_split (X A S : Finset ℕ) (L : ℕ) :
    priorGram X A S = ownerPairPrice X A S L closeOwnerPairs +
      ownerPairPrice X A S L distantOwnerPairs := by
  rw [priorGram,ownerPairPrice,ownerPairPrice,←sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [←add_div,←Nat.cast_add,owner_pair_all,Nat.cast_pow]

theorem owner_pair_budget {N : ℕ} (hy : contactTop N ≤ N) (L : ℕ) :
    let A := contactWindow N
    ((A.card:ℚ) - (A.filter Nat.Prime).card)^2 ≤
      ownerBill N L closeOwnerPairs + ownerBill N L distantOwnerPairs := by
  intro A
  have h := prior_gram_bound (owner_window_sub N) (ownerLabels N)
  rw [owner_pair_split _ _ _ L,mul_add] at h
  have hc : priorMass A (ownerLabels N) + (A.filter Nat.Prime).card = A.card :=
    owner_sweep_total (Subset.refl _) hy
  have hc' := congrArg (Nat.cast (R:=ℚ)) hc
  rw [Nat.cast_add] at hc'
  rw [←hc',add_sub_cancel_right]
  exact h

/-- A close contact of owner p lies in its p-cofactor grid on a translated
    interval of length 2L. The lower and upper tests keep their physical offset. -/
theorem owner_clip_subset {A : Finset ℕ} {b p L x : ℕ}
    (ha : ∀ v ∈ A, isZRough b v) (hx : L ≤ x) :
    (priorOwner A p).filter (closePeer L x) ⊆
      (Ioc (x-L) (x-L+2*L)).filter (fun v => p ∣ v ∧ isZRough b v) := by
  intro v hv
  obtain ⟨ha',ht⟩ := mem_filter.mp hv
  obtain ⟨hm,hd⟩ := mem_filter.mp (prior_owner_support A p ha')
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hd,ha v hm⟩
  · exact lt_of_add_lt_add_right (by rw [Nat.sub_add_cancel hx]; exact ht.1 : x-L+L < v+L)
  · linarith only [Nat.sub_add_cancel hx,ht.2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
