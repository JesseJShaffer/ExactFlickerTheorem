import Goldbach.Research.LegendreGammaReturn.ParentShell
import Goldbach.Research.LegendreGammaReturn.ScaleHead
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaReturn.CrescentReturn
import Goldbach.Research.LegendreGammaCrossing.GammaAddress
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x g t v a b r : ℕ}

theorem scale_prime (hn : N < (r+1)^2) (hx : x ∈ railRows N)
    (hf : x ∉ fullRows N) (h : railCell x a b) (hc : legClear r a b) :
    (parentLift N (gammaEntry x a b).den).Prime := by
  have ht := scale_gap hx h hf
  have hs := above_head ht ((leg_clear_read hx h).mp hc)
  have ha := (gamma_decode hx h).2
  obtain ⟨c,_,he,_⟩ := ha
  have hd := (Nat.le_of_dvd (rail_cell_positive h).1 ⟨c,he⟩).trans
    (rail_cell_bounds (mem_filter.mp hx).1 h).1
  by_contra hnp
  exact hn.not_ge (((Nat.pow_le_pow_left hs 2).trans
    (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt ht) hnp)).trans hd)

theorem scale_unique (hg : g.Prime) (hv : Squarefree v) (ht : 1 < t)
    (hd : t^2 ∣ g^2*v) : t = g := by
  by_cases he : g ∣ t
  · obtain ⟨m,rfl⟩ := he
    rw [mul_pow] at hd
    have hm := Nat.dvd_of_mul_dvd_mul_left (pow_pos hg.pos _) hd
    rw [sq] at hm
    rw [Nat.isUnit_iff.mp (hv m hm),mul_one]
  have hc := (hg.coprime_iff_not_dvd.mpr he).symm.pow 2 2
  have hm := hc.dvd_of_dvd_mul_left hd
  rw [sq] at hm
  exact False.elim (ht.ne' (Nat.isUnit_iff.mp (hv _ hm)))

theorem unique_parent_cell (hx : x ∈ railRows N) (hf : x ∉ fullRows N)
    (hg : g.Prime) (hv : v.Prime) (he : x = g^2*v) :
    (railCells N x).card ≤ 1 := by
  obtain ⟨hr,hn⟩ := parent_rail hx hg.pos he
  obtain ⟨hi,hu⟩ := mem_filter.mp hr
  obtain ⟨i,j,_,_,hs⟩ := (rail_cell_read hi hn hu).mpr hv
  have go (w : ℕ × ℕ) (hw : w ∈ railCells N x) : w = (g*i,g*j) := by
    have hm := (mem_rail_cells (mem_filter.mp hx).1 w).mp hw
    obtain ⟨hk,c,d,ha,hb,_,hc⟩ := gamma_decode hx hm
    have ht := scale_unique hg (Nat.prime_iff.mp hv).squarefree (scale_gap hx hm hf)
      (show _ ∣ g^2*v by rw [←he]; exact ⟨_,hk⟩)
    rw [ht] at ha hb hk
    rw [Nat.eq_of_mul_eq_mul_left (pow_pos hg.pos 2) (hk.symm.trans he)] at hc
    obtain ⟨rfl,rfl⟩ := hs _ _ hc
    exact Prod.ext ha hb
  exact card_le_one.mpr fun w hw t ht => (go w hw).trans (go t ht).symm

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
