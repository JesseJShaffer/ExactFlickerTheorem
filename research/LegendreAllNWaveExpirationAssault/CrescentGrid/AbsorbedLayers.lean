import BundleDepth
import SquareBitmapCost
import Goldbach.Research.LegendreShortGrid.ShortSquareColumns
import Goldbach.Research.LegendreShortGrid.ShortRotorInjection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx ExactSpecies.RSC_canonicalDefinitions
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b x : ℕ}

theorem short_embeds_bundle (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (hx : x ∈ headRows N b) :
    (shortEdges N b x).card ≤ (bankProductsAt N N x).card := by
  apply card_le_card_of_injOn (fun e : ℕ × ℕ => e.1*e.2)
  · intro e he
    have hh := mem_image_of_mem (fun e : ℕ × ℕ => e.1*e.2) he
    rw [←square_removed_pairs hb hz,mem_filter] at hh
    obtain ⟨hm,hc⟩ := mem_filter.mp hh.1
    have hi := (mem_filter.mp hm).1
    exact mem_filter.mpr ⟨hi,short_composite_absorbed (mem_filter.mp hx).1
      (mem_filter.mp hx).2 hb hc (mem_Ioc.mp hi).2 hh.2⟩
  rintro ⟨p,q⟩ h ⟨i,j⟩ g he
  obtain ⟨hp,_⟩ := mem_product.mp (mem_filter.mp h).1
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp g).1
  exact short_sorted_unique he (digit_read hp).1 (digit_read hi).1 (digit_read hj).1
    (mem_filter.mp h).2.1 (mem_filter.mp g).2.1

theorem all_absorbed_pure (hx : x ∈ headRows N b) (hd : shellBank N x = x)
    (ho : x ∉ squareShadow N b (gridRoot N)) : IsPurePk (bigOmega x) x := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hi).1
  refine (clock_pure_iff h0).mpr ⟨(repeatIndexDelta_eq_zero_iff_all_exp_one h0).mpr ?_,rfl⟩
  intro p hp
  obtain ⟨pp,dp⟩ := (mem_primeDivisorSupport_iff h0).mp hp
  have hu := ((bank_support (z:=gridRoot N) h0 pp).mp
    (show p ∣ shellBank N x by rw [hd]; exact dp)).2
  refine le_antisymm (le_of_not_gt fun h => ?_) ((depth_gate pp h0).mpr (by rwa [pow_one]))
  exact ho (visible_square_row hi
    (mem_filter.mpr ⟨mem_Ioc.mpr ⟨above_bank_iff.mp hr _ pp dp,hu⟩,pp⟩)
    ((depth_gate (k:=2) pp h0).mp h))

theorem absorbed_triple_visible (h2 : 2 ≤ b) (hx : x ∈ headRows N b)
    (h3 : axisDepth N x = 3) (hd : shellBank N x = x) :
    x ∈ squareShadow N b (gridRoot N) := by
  by_contra ho
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have he : bigOmega x = 3 := by rw [←hd]; exact h3
  have hc := (pure_support_read (all_absorbed_pure hx hd ho)).1
  have ht : (lowerBand (gridRoot N) x).card = 3 := by
    rw [←bank_rank_read hi (grid_root_le N)]
    change (primeDivisorSupport (shellBank N x)).card = 3
    rw [hd,hc,he]
  have hodd : Odd x := Nat.not_even_iff_odd.mp fun h =>
    h2.not_gt (above_bank_iff.mp hr _ Nat.prime_two (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp h)))
  have h4 := bank_full_needs_four (z:=gridRoot N) hi hodd (icbrtNat_spec _).1
    (by rw [ht]; norm_num) hd
  exact (by norm_num : ¬4 ≤ (3:ℕ)) (h4.trans h3.le)

theorem full_bundle_counts (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (hx : x ∈ headRows N b) (ho : x ∉ squareShadow N b (gridRoot N)) :
    (axisDepth N x = 4 → (bankProductsAt N N x).card = 3) ∧
    (axisDepth N x = 5 → (bankProductsAt N N x).card = 10) := by
  have hp (k : ℕ) (hk : axisDepth N x = k) (h4 : 4 ≤ k) : IsPurePk k x := by
    have hd : shellBank N x = x := bank_four_absorbs (mem_filter.mp hx).1
      (mem_filter.mp hx).2 (paired_cube_cut hb) hb (h4.trans hk.ge)
    have he := all_absorbed_pure hx hd ho
    have ha : bigOmega x = k := by rw [←hd]; exact hk
    rwa [ha] at he
  have hl := short_embeds_bundle hb hz hx
  constructor
  · intro h
    rw [pure_four_short_exact hx (hp 4 h le_rfl)] at hl
    exact le_antisymm (bundle_four_cap hb hz hx h) hl
  intro h
  rw [pure_five_short_exact hb hx (hp 5 h (by norm_num))] at hl
  have ht := bundle_pascal_cap hb hz hx
  rw [h] at ht
  exact le_antisymm ht hl

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
