import ContactCover
import ContactTiles
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset LegendreClosure.KorialFTDMFilterBank

def contactStack (A : Finset ℕ) (b y H M : ℕ) :=
  (Icc 1 H).biUnion fun W => contactExposed A b y W M

def stackRims (A : Finset ℕ) (b K H M : ℕ) :=
  (Icc 1 H).biUnion fun W => contactRim (contactKeys b K W) (contactColumn A W) M

def stackHigh (A : Finset ℕ) (K y : ℕ) :=
  (gapPrimes K y).biUnion fun p => A.filter (p ∣ ·)

variable {A : Finset ℕ} {b y H M N K x : ℕ}

theorem stack_high_price (A : Finset ℕ) (K y : ℕ) :
    (stackHigh A K y).card ≤ ∑ p ∈ gapPrimes K y, channelHitCount A p :=
  card_biUnion_le

theorem stack_rims_price (A : Finset ℕ) (b K H M : ℕ) :
    (stackRims A b K H M).card ≤ 2*M*H^2*K := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _W ∈ Icc 1 H, 2*M*(K*H) := by
      refine sum_le_sum fun W hW => (contact_rim_price ..).trans ?_
      rw [contactKeys,card_product]
      have hc : (gapPrimes b K).card ≤ K :=
        (card_le_card (filter_subset ..)).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le ..)
      have hu : (Topologies.ModularTopologies.unitResidueFinset W).card ≤ W :=
        (card_le_card (filter_subset ..)).trans_eq (card_range _)
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hc (hu.trans (mem_Icc.mp hW).2))
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]; ring

/-- All rulers share one high set. On a low label an exposed composite
    witnesses an actual end of its own column on the chosen ruler. -/
theorem stack_cover (ha : A ⊆ rootWindow N b y) (hy : y ≤ N) (hh : H ≤ b)
    (K M : ℕ) : contactStack A b y H M ⊆
    A.filter Nat.Prime ∪ (stackHigh A K y ∪ stackRims A b K H M) := by
  intro x hx
  obtain ⟨W,hw,he⟩ := mem_biUnion.mp hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp he
  by_cases hp : x.Prime
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,hp⟩)
  have hW : contactRuler b W := ⟨(mem_Icc.mp hw).1,fun p _ hd =>
    (Nat.le_of_dvd (mem_Icc.mp hw).1 hd).trans ((mem_Icc.mp hw).2.trans hh)⟩
  obtain ⟨⟨p,r⟩,hj,ht⟩ := (contact_key_cover ha hy hW x hx).mp hp
  obtain ⟨hi,hr⟩ := mem_product.mp hj
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  obtain ⟨hb,hy⟩ := mem_Ioc.mp hi
  apply mem_union_right
  rcases le_or_gt p K with he|he
  · apply mem_union_right
    refine mem_biUnion.mpr ⟨W,hw,mem_biUnion.mpr ⟨(p,r),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hb,he⟩,hp⟩,hr⟩,?_⟩⟩
    by_contra hu
    exact hn (mem_biUnion.mpr ⟨(p,r),hj,mem_sdiff.mpr ⟨ht,hu⟩⟩)
  · exact mem_union_left _ (mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨he,hy⟩,hp⟩,mem_filter.mpr ⟨hx,(mem_filter.mp ht).2.1⟩⟩)

theorem stack_price (ha : A ⊆ rootWindow N b y) (hy : y ≤ N) (hh : H ≤ b)
    (K M : ℕ) :
    (contactStack A b y H M).card ≤ (A.filter Nat.Prime).card +
      ((stackHigh A K y).card + 2*M*H^2*K) :=
  (card_le_card (stack_cover ha hy hh K M)).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans
      (Nat.add_le_add_left (stack_rims_price ..) _)) _))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
