import ResidualRead
import ShortDepth
import ProjectedLadder

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx ExactSpecies.RSC_canonicalDefinitions
variable {N b x : ℕ}

/-- Thirty clears the exact half, third and tenth weights. -/
def pairUnits (N b x : ℕ) :=
  (if bigOmega x = 3 then 30 else if bigOmega x = 4 then 10 else 3) * (shortEdges N b x).card

def contactUnits (N b x : ℕ) := 15 * singletonCost N N x + pairUnits N b x

def weightedContacts (N b : ℕ) := ∑ x ∈ headRows N b, contactUnits N b x

theorem support_pair_cap (hx : x ∈ headRows N b) :
    (shortEdges N b x).card ≤ (smallOmega x).choose 2 := by
  rw [short_edges_subset_read hx (Nat.one_le_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1)]
  exact (card_filter_le ..).trans (card_powersetCard ..).le

theorem pair_price (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (he : 0 < (shortEdges N b x).card) :
    pairUnits N b x ≤ 30 ∧ 30 ≤ pairUnits N b x +
      (if x ∈ squareShadow N b (gridRoot N) then 27 else 0) := by
  obtain ⟨⟨p,q⟩,hp⟩ := card_pos.mp he
  obtain ⟨hl,h3⟩ := edge_depth_read hx hp
  have ht := screened_depth hb hx
  have hd := (support_pair_cap hx).trans (Nat.choose_le_choose 2 (clock_bounds
    (Nat.one_le_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1)))
  unfold pairUnits
  by_cases hv : bigOmega x = 3
  · simp only [ite_eq_left hv,h3 hv,mul_one]
    exact ⟨le_rfl,Nat.le_add_right ..⟩
  have h4 : 4 ≤ bigOmega x := lt_of_le_of_ne hl (Ne.symm hv)
  by_cases hm : x ∈ squareShadow N b (gridRoot N)
  · rw [ite_eq_left hm,ite_eq_right hv]
    by_cases h : bigOmega x = 4
    · have hu := Nat.one_le_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1
      have hlt : smallOmega x < bigOmega x := by
        by_contra hn
        have hr := (repeatIndexDelta_eq_zero_iff_all_exp_one hu).mp
          (Nat.sub_eq_zero_of_le (not_lt.mp hn))
        obtain ⟨a,hp,ha⟩ := mem_biUnion.mp hm
        have pp := (mem_filter.mp hp).2
        have hg := (visible_square_slot x a).mpr (mem_filter.mp ha).2
        have hgt := (depth_gate pp hu).mpr hg
        have hh := hr a ((mem_primeDivisorSupport_iff hu).mpr
          ⟨pp,(dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hg⟩)
        linarith only [hh,hgt]
      rw [h] at hlt
      have hd := (support_pair_cap hx).trans (Nat.choose_le_choose 2
        (Nat.le_of_lt_succ hlt : smallOmega x ≤ 3))
      rw [ite_eq_left h]
      change (shortEdges N b x).card ≤ 3 at hd
      constructor <;> linarith only [he,hd]
    have h5 : bigOmega x = 5 := le_antisymm ht (lt_of_le_of_ne h4 (Ne.symm h))
    rw [h5] at hd
    rw [ite_eq_right h]
    change (shortEdges N b x).card ≤ 10 at hd
    constructor <;> linarith only [he,hd]
  have hpure := heavy_pure_off_bitmap hb hx h4 hm
  rcases h4.eq_or_lt with h|h
  · rw [←h] at hpure
    simp [hm,←h,pure_four_short_exact hx hpure]
  have h5 := le_antisymm ht h
  rw [h5] at hpure
  simp [hm,h5,pure_five_short_exact hb hx hpure]

theorem row_price (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N) (hx : x ∈ headRows N b) :
    let w := if 0 < earlyContacts N b x then 30 else 0
    contactUnits N b x ≤ w ∧ w ≤ contactUnits N b x +
      (if x ∈ squareShadow N b (gridRoot N) then 27 else 0) +
      (if x ∈ foldedSingles N b then 15 else 0) := by
  dsimp only [contactUnits,earlyContacts]
  rcases Nat.eq_zero_or_pos (shortEdges N b x).card with h|h
  · simp only [pairUnits,h,mul_zero,add_zero,foldedSingles,mem_filter,hx,true_and]
    rcases singleton_exception hb hx with hs|hs|hs
    · simp [hs]
    · simp [hs]
    · simp only [hs.1,ite_eq_left Nat.zero_lt_one,ite_true]
      split <;> norm_num
  obtain ⟨_,hs⟩ := short_forces_heavy hb hz hx h
  have hp := pair_price hb hx h
  simp only [hs,mul_zero,zero_add,ite_eq_left h]
  exact ⟨hp.1,hp.2.trans (Nat.le_add_right ..)⟩

theorem contact_price_bracket (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hz : b ≤ gridRoot N) :
    weightedContacts N b ≤ 30 * (earlyRows N b).card ∧
    30 * (earlyRows N b).card + 27 * (2*N / gridRoot N) ≤
      weightedContacts N b + 27 * (2*N/b) + 42 * (gapPrimes b (gridRoot N)).card := by
  have hw : 30 * (earlyRows N b).card =
      ∑ x ∈ headRows N b, if 0 < earlyContacts N b x then 30 else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl
  rw [hw]
  refine ⟨sum_le_sum fun _ hx => (row_price hb (h1.trans hz) hx).1,?_⟩
  have he := sum_le_sum (s := headRows N b) fun _ hx => (row_price hb (h1.trans hz) hx).2
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,←sum_filter, sum_const,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at he
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have hm (s : Finset ℕ) : ((headRows N b).filter (· ∈ s)).card ≤ s.card :=
    card_le_card fun _ hx => (mem_filter.mp hx).2
  unfold weightedContacts
  linarith only [he,hm (squareShadow N b (gridRoot N)),hm (foldedSingles N b),
    square_shadow_bound (N:=N) h1 hz,folded_single_bound hb]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
