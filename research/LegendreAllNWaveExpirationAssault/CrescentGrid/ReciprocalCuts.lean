import IndexedPairs
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx ExactSpecies.RSC_canonicalDefinitions
variable {x N b : ℕ} {s t : Finset ℕ}

theorem shell_reciprocal_iff {u v : ℕ} (hx : x ∈ shellSet N) (he : u*v = x) :
    u ≤ N ↔ N < v := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  constructor
  · exact fun h => lt_of_not_ge fun g => hl.not_ge (he ▸ Nat.mul_le_mul h g)
  · intro h
    exact le_of_not_gt fun g => (show N*N+2*N < (N+1)*(N+1) by nlinarith).not_ge
      ((Nat.mul_le_mul g h).trans (he.le.trans hu))

theorem four_reverse (hs : s.card = 4) (ht : t ∈ s.powersetCard 2) :
    s \ t ∈ s.powersetCard 2 := by
  obtain ⟨h,u⟩ := mem_powersetCard.mp ht
  refine mem_powersetCard.mpr ⟨sdiff_subset,?_⟩
  rw [card_sdiff_of_subset h, hs, u]

/-- The reciprocal involution swaps the two halves of the six pair columns. -/
theorem pure_four_short_exact (hx : x ∈ headRows N b) (h4 : IsPurePk 4 x) :
    (shortEdges N b x).card = 3 := by
  obtain ⟨hs,he⟩ := pure_support_read h4
  let S := primeDivisorSupport x
  let F := S.powersetCard 2
  let P (t : Finset ℕ) := ∏ a ∈ t, a ≤ N
  have h (t : Finset ℕ) (ht : t ∈ F) : P (S \ t) ↔ ¬P t := by
    have hd := (prod_sdiff (f := fun p => p) (mem_powersetCard.mp ht).1).trans he
    exact (shell_reciprocal_iff (mem_filter.mp hx).1 hd).trans not_le.symm
  have hc : (F.filter P).card = (F.filter fun t => ¬P t).card := by
    apply card_bij' (fun t _ => S \ t) (fun t _ => S \ t)
    · intro t ht
      obtain ⟨hm,hp⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨four_reverse hs hm,fun hn => (h t hm).mp hn hp⟩
    · intro t ht
      obtain ⟨hm,hp⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨four_reverse hs hm,(h t hm).mpr hp⟩
    · exact fun _ ht => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp ht).1).1
    · exact fun _ ht => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp ht).1).1
  have hf : F.card = 6 := by
    rw [show F = (primeDivisorSupport x).powersetCard 2 from rfl,card_powersetCard,hs]; rfl
  rw [short_edges_subset_read hx h4.1]
  change (F.filter P).card = 3
  linarith only [hc,hf,card_filter_add_card_filter_not (s:=F) P]

/-- Every complementary triple is long on the screened carrier. -/
theorem pure_five_short_exact (hb : N < (b+1)^3)
    (hx : x ∈ headRows N b) (h5 : IsPurePk 5 x) : (shortEdges N b x).card = 10 := by
  obtain ⟨hs,he⟩ := pure_support_read h5
  rw [short_edges_subset_read hx h5.1,filter_true_of_mem,card_powersetCard,hs]
  · rfl
  intro t ht
  obtain ⟨hm,hc⟩ := mem_powersetCard.mp ht
  have hd := (prod_sdiff (f := fun p => p) hm).trans he
  apply (shell_reciprocal_iff (mem_filter.mp hx).1 ((mul_comm _ _).trans hd)).mpr
  have hk : (primeDivisorSupport x \ t).card = 3 := by
    rw [card_sdiff_of_subset hm,hs,hc]
  refine hb.trans_le ?_
  rw [←hk,←prod_const]
  refine prod_le_prod fun p hp => ?_
  obtain ⟨pp,dp⟩ := (mem_primeDivisorSupport_iff h5.1).mp (mem_sdiff.mp hp).1
  exact above_bank_iff.mp (mem_filter.mp hx).2 p pp dp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
