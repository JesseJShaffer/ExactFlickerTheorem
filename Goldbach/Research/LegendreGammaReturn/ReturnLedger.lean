import Goldbach.Research.LegendreGammaReturn.ScaleHead
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaReturn.CrescentReturn
import Goldbach.Research.LegendreGammaReturn.ReturnSet
import Goldbach.Research.LegendreGammaReturn.ReturnPhase
import Goldbach.Research.LegendreGammaReturn.ReturnInject
import Goldbach.Research.LegendreGammaReturn.FourthScale
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N r v : ℕ}

def offPrime (N r : ℕ) :=
  offParents N r ∩ pulseBank ((N*N+2*N)/(r+1)^2)

theorem off_prime_read (hv : v ∈ offParents N r) :
    v ∈ offPrime N r ↔ v.Prime := by
  have ht := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hv).1).1).2
  exact ⟨fun h => (mem_filter.mp (mem_inter.mp h).2).2,
    fun hp => mem_inter.mpr ⟨hv,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,ht⟩,hp⟩⟩⟩

theorem off_single_image (hn : N < (r+1)^2) (hr : 3 ≤ r) :
    (offPrime N r).image (returnSlot N) = markedSingles N r \ fullRows N := by
  ext x
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    have ho := (mem_inter.mp hv).1
    obtain ⟨hs,hf⟩ := mem_filter.mp ho
    have hi := (mem_filter.mp hs).2.2.2.1
    have hu := mt (return_full_iff hn hr hs).mp hf
    have hh := unique_parent_cell hi hu (parent_scale_prime hn hr hs).1
      ((off_prime_read ho).mp hv) rfl
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨lift_parent_mark hs,
      fun hd => hh.not_gt (mem_filter.mp hd).2⟩,hu⟩
  intro h
  obtain ⟨ht,hf⟩ := mem_sdiff.mp h
  obtain ⟨hh,hd⟩ := mem_sdiff.mp ht
  obtain ⟨v,hv,he,hp,_⟩ := marked_parent (mem_sdiff.mpr ⟨hh,hf⟩)
  have ho : v ∈ offParents N r := mem_filter.mpr
    ⟨hv,fun h => hf (he ▸ (return_full_iff hn hr hv).mpr h)⟩
  exact mem_image.mpr ⟨v,(off_prime_read ho).mpr (hp hd),he⟩

/-- Every extra singleton is paid by an actual hit on the smaller prime ruler. -/
theorem single_return_balance (hN : 2 ≤ N) (hn : N < (r+1)^2) (hr : 3 ≤ r) :
    ((shellSet N).filter Nat.Prime).card + (offPrime N r).card =
      (markedSingles N r).card := by
  have hi : Set.InjOn (returnSlot N) ↑(offPrime N r) := fun _ hv _ hw =>
    small_parent_inj hn hr (mem_filter.mp (mem_inter.mp hv).1).1
      (mem_filter.mp (mem_inter.mp hw).1).1
  have hf : markedSingles N r ∩ fullRows N = fullRows N \ repeatedRows N := by
    ext x
    simp only [markedSingles,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨full_marked N r h.1,h.2⟩,h.1⟩⟩
  rw [←card_image_iff.mpr hi,off_single_image hn hr,←crossover_exact hN,←hf,add_comm]
  exact card_sdiff_add_card_inter _ _

/-- The remaining parents are precisely the overcharge of the clipped repeat cost. -/
theorem double_return_balance (hN : 2 ≤ N) (hn : N < (r+1)^2) (hr : 3 ≤ r) :
    ((shellSet N).filter Nat.Prime).card + (markedCost N r).card =
      (fullRows N).card + (offParents N r \ offPrime N r).card := by
  have hs : offPrime N r ⊆ offParents N r := inter_subset_left
  have hm : (markedSingles N r).card + (markedCost N r).card =
      (markedRows N r).card := card_sdiff_add_card_inter _ _
  linarith only [single_return_balance hN hn hr,off_parent_card hn hr,hm,
    card_sdiff_add_card_eq_card hs]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
