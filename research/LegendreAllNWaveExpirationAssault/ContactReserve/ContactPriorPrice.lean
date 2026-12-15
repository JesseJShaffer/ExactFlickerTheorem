import ContactCommonEnds
import ContactTopRulers
import ContactStack
import ContactTiles
import LimitsAndBounds.LPFownershipRules
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset LimitsAndBounds.LPFownershipRules LegendreClosure.KorialFTDMFilterBank
open FirstWave CubicRSCTrapezoidGrammar

/-- Allocate physical addresses before the upper strike clock starts. -/
def priorOwner (X : Finset ℕ) (p : ℕ) := X.filter (fun x => lpfOf x = p)

def priorPrice (X : Finset ℕ) (b y H M : ℕ) :=
  ∑ p ∈ gapPrimes b y, min (priorOwner X p).card (sourcePrice H M)

variable {N b y H M : ℕ} {A X : Finset ℕ}

theorem prior_owner_support (X : Finset ℕ) (p : ℕ) :
    priorOwner X p ⊆ X.filter (p ∣ ·) := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,he ▸ Nat.minFac_dvd x⟩

theorem prior_owner_price (X : Finset ℕ) (b y H M : ℕ) :
    priorPrice X b y H M ≤ ∑ p ∈ gapPrimes b y, min (channelHitCount X p) (sourcePrice H M) :=
  sum_le_sum fun p _ => min_le_min_right _ (card_le_card (prior_owner_support X p))

/-- On one witnessing ruler, a composite must expose even its least label.
    Its column is read on A before restricting the charge to that owner. -/
theorem prior_owner_cover (ha : A ⊆ rootWindow N b y) (hx : A ⊆ X)
    (hy : y ≤ N) (hh : H ≤ b) (M : ℕ) :
    contactStack A b y H M ⊆ (A.filter Nat.Prime) ∪
      (gapPrimes b y).biUnion (fun p => priorOwner X p ∩ sourceFront A p H M) := by
  rw [contact_stack_top ha hh]
  intro x ht
  obtain ⟨W,hw,ht⟩ := mem_biUnion.mp ht
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  by_cases hp : x.Prime
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,hp⟩)
  obtain ⟨hs,hb,_⟩ := mem_filter.mp (ha ht)
  have hW : contactRuler b W :=
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hw).1,fun _ _ hd =>
      (Nat.le_of_dvd (Nat.zero_lt_of_lt (mem_Ioc.mp hw).1) hd).trans
        ((mem_Ioc.mp hw).2.trans hh)⟩
  obtain ⟨⟨q,r⟩,hj,hc⟩ := (contact_key_cover ha hy hW x ht).mp hp
  obtain ⟨hi,hq⟩ := mem_filter.mp (mem_product.mp hj).1
  have hl : lpfOf x ≤ N := (Nat.minFac_le_of_dvd hq.two_le (mem_filter.mp hc).2.1).trans
    ((mem_Ioc.mp hi).2.trans hy)
  have hlp : Nat.Prime (lpfOf x) := Nat.minFac_prime (show 1 < x from (shell_bounds hs).1).ne'
  have hd : lpfOf x ∣ x := Nat.minFac_dvd x
  have hg : lpfOf x ∈ gapPrimes b y := mem_filter.mpr
    ⟨mem_Ioc.mpr (window_source (ha ht) hlp hd hl),hlp⟩
  have hr := contact_slot hW hb hd
  refine mem_union_right _ (mem_biUnion.mpr ⟨lpfOf x,hg,mem_inter.mpr
    ⟨mem_filter.mpr ⟨hx ht,rfl⟩,mem_biUnion.mpr ⟨W,hw,mem_biUnion.mpr ⟨_,hr,?_⟩⟩⟩⟩)
  by_contra he
  exact hn (mem_biUnion.mpr ⟨(lpfOf x,x/lpfOf x%W),mem_product.mpr ⟨hg,hr⟩,
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,hd,rfl⟩,he⟩⟩)

theorem contact_prior_price (ha : A ⊆ rootWindow N b y) (hx : A ⊆ X)
    (hy : y ≤ N) (hh : H ≤ b) (M : ℕ) :
    (contactStack A b y H M).card ≤ (A.filter Nat.Prime).card + priorPrice X b y H M := by
  refine (card_le_card (prior_owner_cover ha hx hy hh M)).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum ?_)) _))
  intro p _
  exact le_min (card_le_card inter_subset_left)
    ((card_le_card inter_subset_right).trans
      ((source_front_cap ha hh hx p M).trans (min_le_right ..)))

theorem contact_prior_survives (hy : y ≤ N) (hh : H ≤ b)
    (he : priorPrice ((shellSet N).filter (isZRough b)) b y H M <
      (contactStack (rootWindow N b y) b y H M).card) : ShellPrime N := by
  have hs : rootWindow N b y ⊆ (shellSet N).filter (isZRough b) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have hp := he.trans_le (contact_prior_price (Subset.refl _) hs hy hh M)
  have ht : 0 < ((rootWindow N b y).filter Nat.Prime).card := by
    exact Nat.lt_of_add_lt_add_right (by simpa only [zero_add] using hp)
  obtain ⟨x,hx⟩ := card_pos.mp ht
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  exact ⟨x,hn,hl,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
