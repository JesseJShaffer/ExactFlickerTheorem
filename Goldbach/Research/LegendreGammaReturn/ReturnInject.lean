import Goldbach.Research.LegendreGammaReturn.ReturnSet
import Goldbach.Research.LegendreGammaReturn.ReturnPhase
import Goldbach.Research.LegendreGammaReturn.CrescentReturn
import Goldbach.Research.LegendreGammaReturn.ScaleHead
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N r v w : ℕ}

def offParents (N r : ℕ) :=
  (smallParents N r).filter fun v => ¬ phaseAllow v (parentLift N v)

theorem small_parent_bound (hn : N < (r+1)^2)
    (hv : v ∈ smallParents N r) : v < (r+1)^2 := by
  have h1 : N+1 ≤ (r+1)^2 := hn
  have h2 : N*N+2*N < (r+1)^2*(r+1)^2 := by
    exact (show N*N+2*N < (N+1)*(N+1) by nlinarith).trans_le (Nat.mul_le_mul h1 h1)
  have hu := (mem_Icc.mp (mem_filter.mp hv).1).2
  exact hu.trans_lt ((Nat.div_lt_iff_lt_mul (by positivity : 0 < (r+1)^2)).mpr h2)

theorem small_parent_inj (hn : N < (r+1)^2) (hr : 3 ≤ r)
    (hv : v ∈ smallParents N r) (hw : w ∈ smallParents N r)
    (he : returnSlot N v = returnSlot N w) : v = w := by
  obtain ⟨hp,_⟩ := parent_scale_prime hn hr hv
  obtain ⟨hq,_⟩ := parent_scale_prime hn hr hw
  change (parentLift N v)^2*v = (parentLift N w)^2*w at he
  have ha : parentLift N v = parentLift N w := by
    by_contra h
    have hc := ((Nat.coprime_primes hp hq).mpr h).pow 2 2
    have hd : (parentLift N v)^2 ∣ w := hc.dvd_of_dvd_mul_left ⟨v,he.symm⟩
    have hh := (mem_filter.mp hv).2.1
    exact (small_parent_bound hn hw).not_ge
      ((Nat.pow_le_pow_left hh 2).trans (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hw).1).1 hd))
  rw [ha] at he
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) he

theorem off_parent_image (hn : N < (r+1)^2) (hr : 3 ≤ r) :
    (offParents N r).image (returnSlot N) = markedRows N r \ fullRows N := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hp⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨lift_parent_mark hs,mt (return_full_iff hn hr hs).mp hp⟩
  intro hx
  obtain ⟨v,hv,he,_⟩ := marked_parent hx
  refine mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,fun h => ?_⟩,he⟩
  exact (mem_sdiff.mp hx).2 (he ▸ (return_full_iff hn hr hv).mpr h)

theorem off_parent_card (hn : N < (r+1)^2) (hr : 3 ≤ r) :
    (offParents N r).card + (fullRows N).card = (markedRows N r).card := by
  have hi : Set.InjOn (returnSlot N) ↑(offParents N r) := fun _ hv _ hw =>
    small_parent_inj hn hr (mem_filter.mp hv).1 (mem_filter.mp hw).1
  rw [←card_image_iff.mpr hi,off_parent_image hn hr]
  exact card_sdiff_add_card_eq_card (full_marked N r)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
