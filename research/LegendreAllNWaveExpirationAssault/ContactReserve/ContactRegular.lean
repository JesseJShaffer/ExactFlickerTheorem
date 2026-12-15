import ContactEnds
import ContactTiles
import ContactStack
import ContactScale
import ContactStackScale
import ReciprocalPhaseDepth
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

/-- At the address x, read the same lifted remainder in both directions. -/
def stackMatches (A : Finset ℕ) (p x W : ℕ) :=
  A.filter fun v => v % (W*p) = x % (W*p)

def stackLoss (A : Finset ℕ) (b y K H M : ℕ) :=
  stackHigh A K y ∪ stackRims A b K H M

def stackWhole (N k : ℕ) :=
  contactStack (contactWindow N) (phaseHead N) (contactTop N) (stackWidth N k) (stackDepth N k)

def stackExceptions (N k : ℕ) :=
  stackLoss (contactWindow N) (phaseHead N) (contactTop N) (stackCut N k)
    (stackWidth N k) (stackDepth N k)

variable {A : Finset ℕ} {b N M H W p x y K : ℕ}

/-- The same p works simultaneously on all rulers. In fact the assertion
    is universal in the proper source, including on mixed species. -/
theorem contact_every_source (ha : A ⊆ rootWindow N b y) (hh : H ≤ b) (hx : x ∈ A)
    (he : x ∉ stackLoss A b y K H M) (hp : p ∈ actualProperSources x) :
    p ≤ K ∧ ∀ W ∈ Icc 1 H,
      M ≤ ((stackMatches A p x W).filter (· < x)).card ∧
      M ≤ ((stackMatches A p x W).filter (x < ·)).card := by
  obtain ⟨hs,hb,_⟩ := mem_filter.mp (ha hx)
  obtain ⟨hp,hpN,hd⟩ := (proper_read_on_shell hs).mp hp
  obtain ⟨hlo,hhi⟩ := window_source (ha hx) hp hd hpN
  have hk : p ≤ K := by
    by_contra! h
    exact he <| mem_union_left _ (mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hhi⟩,hp⟩,mem_filter.mpr ⟨hx,hd⟩⟩)
  refine ⟨hk,?_⟩
  intro W hw
  let r := x / p % W
  have hr : contactRuler b W := ⟨(mem_Icc.mp hw).1, fun _ _ hj =>
    (Nat.le_of_dvd (mem_Icc.mp hw).1 hj).trans ((mem_Icc.mp hw).2.trans hh)⟩
  have hc : x ∈ contactColumn A W (p,r) := mem_filter.mpr ⟨hx,hd,rfl⟩
  have hn : x ∉ contactEnds (contactColumn A W (p,r)) M := by
    intro ht
    apply he
    exact mem_union_right _ (mem_biUnion.mpr ⟨W,hw,mem_biUnion.mpr ⟨(p,r),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hk⟩,hp⟩,contact_slot hr hb hd⟩,ht⟩⟩)
  have heq : stackMatches A p x W = contactColumn A W (p,r) := by
    ext v
    rw [stackMatches,mem_filter,contact_lift_iff hr.1 hp.pos,
      ((contact_lift_iff hr.1 hp.pos).mp hc).2]
  rw [heq]
  exact ⟨le_of_not_gt fun h => hn (mem_filter.mpr ⟨hc,Or.inl h⟩),
    le_of_not_gt fun h => hn (mem_filter.mpr ⟨hc,Or.inr h⟩)⟩

theorem stack_loss_price (A : Finset ℕ) (b y K H M : ℕ) :
    (stackLoss A b y K H M).card ≤ (stackHigh A K y).card + 2*M*H^2*K :=
  (card_union_le ..).trans (Nat.add_le_add_left (stack_rims_price ..) _)

theorem stack_whole_bounds {k : ℕ} (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    ((contactWindow N).filter Nat.Prime).card ≤ (stackWhole N k).card ∧
    (stackWhole N k).card ≤ ((contactWindow N).filter Nat.Prime).card + (stackExceptions N k).card := by
  have hy := contact_top_le hl
  have hw : contactRuler (phaseHead N) 1 := by
    refine ⟨Nat.zero_lt_one,fun p hp hd => ?_⟩
    exact (hp.one_lt.not_ge (Nat.le_of_dvd (by norm_num) hd)).elim
  have hi := (contact_tile_bounds (N:=N) (b:=phaseHead N) (y:=contactTop N)
    (Subset.refl _) hy hw (stackDepth N k)).1
  have hh := (stack_cut_exact h).2.2
  refine ⟨hi.trans (card_le_card ?_),?_⟩
  · intro x hx
    exact mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.one_le_two_pow⟩,hx⟩
  · exact (card_le_card (stack_cover (Subset.refl _) hy hh _ _)).trans (card_union_le ..)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
