import ContactEnds
import ContactCover
import ContactTiles
import Topologies.ModularTopologies
import FlickerWaveform.PrefixCoset_Definition
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LegendreClosure.KorialFTDMFilterBank

/-- One lifted column for each cofactor slot at this prime. -/
def sourceRims (A : Finset ℕ) (p W M : ℕ) :=
  contactRim (unitResidueFinset W) (fun r => contactColumn A W (p,r)) M

def sourceFront (A : Finset ℕ) (p H M : ℕ) :=
  (Ioc (H/2) H).biUnion fun W => sourceRims A p W M

/-- Count the common ends once. Only additional slots cost more. -/
def sourcePrice (H M : ℕ) :=
  2*M + ∑ W ∈ Ioc (H/2) H, (2*M*W.totient - 2*M)

variable {N b y W H M p : ℕ} {A X : Finset ℕ}

theorem contact_ends_restrict {C D : Finset ℕ} (h : C ⊆ D) (M : ℕ) :
    C ∩ contactEnds D M ⊆ contactEnds C M := by
  intro x hx
  obtain ⟨hc,he⟩ := mem_inter.mp hx
  refine mem_filter.mpr ⟨hc,?_⟩
  exact (mem_filter.mp he).2.imp
    (lt_of_le_of_lt (card_le_card (filter_subset_filter _ h)))
    (lt_of_le_of_lt (card_le_card (filter_subset_filter _ h)))

theorem source_common_ends (ha : A ⊆ rootWindow N b y) (hw : contactRuler b W)
    (p M : ℕ) : contactEnds (A.filter (p ∣ ·)) M ⊆ sourceRims A p W M := by
  intro x hx
  obtain ⟨he,hd⟩ := mem_filter.mp (mem_filter.mp hx).1
  refine mem_biUnion.mpr ⟨x/p%W,contact_slot hw (mem_filter.mp (ha he)).2.1 hd,?_⟩
  have hs : contactColumn A W (p,x/p%W) ⊆ A.filter (p ∣ ·) := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.1⟩
  exact contact_ends_restrict hs M (mem_inter.mpr ⟨mem_filter.mpr ⟨he,hd,rfl⟩,hx⟩)

theorem source_rim_cap (A : Finset ℕ) (p W M : ℕ) :
    (sourceRims A p W M).card ≤ 2*M*W.totient := by
  unfold sourceRims
  exact (contact_rim_price ..).trans_eq
    (congrArg (2*M * ·) (unitResidueFinset_card_eq_totient W))

theorem source_front_support (A : Finset ℕ) (p H M : ℕ) :
    sourceFront A p H M ⊆ A.filter (p ∣ ·) := by
  intro x hx
  obtain ⟨W,_,hw⟩ := mem_biUnion.mp hx
  obtain ⟨r,_,he⟩ := mem_biUnion.mp hw
  obtain ⟨ha,hd,_⟩ := mem_filter.mp (mem_filter.mp he).1
  exact mem_filter.mpr ⟨ha,hd⟩

theorem source_front_cap (ha : A ⊆ rootWindow N b y) (hh : H ≤ b)
    (hx : A ⊆ X) (p M : ℕ) :
    (sourceFront A p H M).card ≤ min (channelHitCount X p) (sourcePrice H M) := by
  have h := card_le_card (source_front_support A p H M)
  refine le_min (h.trans (card_le_card (filter_subset_filter _ hx))) ?_
  unfold sourcePrice
  rcases le_total (A.filter (p ∣ ·)).card (2*M) with hg|hg
  · exact h.trans (hg.trans (Nat.le_add_right ..))
  let F := contactEnds (A.filter (p ∣ ·)) M
  have hf : F.card = 2*M := (contact_ends_exact ..).trans (min_eq_left hg)
  have he : sourceFront A p H M ⊆
      F ∪ (Ioc (H/2) H).biUnion (fun W => sourceRims A p W M \ F) := by
    intro x ht
    by_cases hF : x ∈ F
    · exact mem_union_left _ hF
    obtain ⟨W,hW,hw⟩ := mem_biUnion.mp ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨W,hW,mem_sdiff.mpr ⟨hw,hF⟩⟩)
  refine (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add hf.le
    (card_biUnion_le.trans (sum_le_sum ?_))))
  intro W hW
  obtain ⟨hp,he⟩ := mem_Ioc.mp hW
  have hw : contactRuler b W :=
    ⟨Nat.zero_lt_of_lt hp,fun _ _ hd => (Nat.le_of_dvd (Nat.zero_lt_of_lt hp) hd).trans
      (he.trans hh)⟩
  have hs : F ⊆ sourceRims A p W M := source_common_ends ha hw p M
  rw [card_sdiff_of_subset hs,hf]
  exact Nat.sub_le_sub_right (source_rim_cap ..) _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
