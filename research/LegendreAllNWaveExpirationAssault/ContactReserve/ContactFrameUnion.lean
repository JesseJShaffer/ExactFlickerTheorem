import ContactStack
import ContactTiles
import ContactCover
import ContactPriorPrice
import ContactCommonEnds
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {ι : Type} {J : Finset ι} {A : ι → Finset ℕ} {N b y H M : ℕ} {X : Finset ℕ}

def frameExposure (J : Finset ι) (A : ι → Finset ℕ) (b y H M : ℕ) :=
  J.biUnion fun i => contactStack (A i) b y H M

def frameCharge (J : Finset ι) (A : ι → Finset ℕ) (X : Finset ℕ) (b y H M : ℕ) :=
  (gapPrimes b y).biUnion fun p =>
    priorOwner X p ∩ J.biUnion (fun i => sourceFront (A i) p H M)

theorem source_price_scale (H M m : ℕ) :
    sourcePrice H (m*M) = m*sourcePrice H M := by
  unfold sourcePrice
  rw [mul_add,mul_sum]
  refine congrArg₂ (· + ·) (by ring) (sum_congr rfl ?_)
  intro W _
  rw [Nat.mul_sub]
  congr 1 <;> ring

/-- Different clips can overlap. The high owner limit is shared by every
    clip and every choice of ruler at the same physical address. -/
theorem frame_charge_cost (ha : ∀ i ∈ J, A i ⊆ rootWindow N b y)
    (hx : ∀ i ∈ J, A i ⊆ X) (hh : H ≤ b) (M : ℕ) :
    (frameCharge J A X b y H M).card ≤ priorPrice X b y H (J.card*M) := by
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro p _
  refine le_min (card_le_card inter_subset_left)
    ((card_le_card inter_subset_right).trans (card_biUnion_le.trans ?_))
  rw [source_price_scale]
  refine (sum_le_card_nsmul _ _ (sourcePrice H M) ?_).trans_eq (smul_eq_mul ..)
  intro i hi
  exact (source_front_cap (ha i hi) hh (hx i hi) p M).trans (min_le_right ..)

theorem frame_exposure_cover (ha : ∀ i ∈ J, A i ⊆ rootWindow N b y)
    (hx : ∀ i ∈ J, A i ⊆ X) (hy : y ≤ N) (hh : H ≤ b) (M : ℕ) :
    frameExposure J A b y H M ⊆
      (J.biUnion A).filter Nat.Prime ∪ frameCharge J A X b y H M := by
  intro x he
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
  rcases mem_union.mp (prior_owner_cover (ha i hi) (hx i hi) hy hh M he) with hp|hp
  · obtain ⟨hx,hp⟩ := mem_filter.mp hp
    exact mem_union_left _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hx⟩,hp⟩)
  obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hp
  obtain ⟨ho,hr⟩ := mem_inter.mp hc
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨p,hp,mem_inter.mpr ⟨ho,mem_biUnion.mpr ⟨i,hi,hr⟩⟩⟩)

theorem frame_upper (ha : ∀ i ∈ J, A i ⊆ rootWindow N b y)
    (hx : ∀ i ∈ J, A i ⊆ X) (hy : y ≤ N) (hh : H ≤ b) (M : ℕ) :
    (frameExposure J A b y H M).card ≤ ((J.biUnion A).filter Nat.Prime).card +
      priorPrice X b y H (J.card*M) :=
  (card_le_card (frame_exposure_cover ha hx hy hh M)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (frame_charge_cost ha hx hh M) _))

/-- Splitting a window can only expose additional addresses, provided
    the chosen clips cover it. No common choice of clip is required. -/
theorem contact_stack_refine (J : Finset ι) (A : ι → Finset ℕ) (b y H M : ℕ) :
    contactStack (J.biUnion A) b y H M ⊆ frameExposure J A b y H M := by
  intro x hx
  obtain ⟨W,hw,hx⟩ := mem_biUnion.mp hx
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
  refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨W,hw,mem_sdiff.mpr ⟨ha,fun he => hn ?_⟩⟩⟩
  obtain ⟨j,hj,hc,hl,hr⟩ := contact_interior_iff.mp he
  have hs : contactColumn (A i) W j ⊆ contactColumn (J.biUnion A) W j :=
    filter_subset_filter _ (fun _ hh => mem_biUnion.mpr ⟨i,hi,hh⟩)
  exact contact_interior_iff.mpr ⟨j,hj,hs hc,hl.trans (card_le_card (filter_subset_filter _ hs)),
    hr.trans (card_le_card (filter_subset_filter _ hs))⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
