import PowerZero
import PowerSubsets
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
open LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
variable {N b x : ℕ}

def isolatedPowers (N b : ℕ) :=
  (headRows N b).filter fun x => smallOmega x = 1 ∧ ¬x.Prime

def powerRungs (N b : ℕ) := (Nat.log (b+1) (N*N+2*N) - 1)/2

theorem isolated_power_rung (hb : 1 ≤ b) (hx : x ∈ isolatedPowers N b) :
    let p := x.minFac
    let j := eDepthExec x p / 2
    p.Prime ∧ b < p ∧ j ∈ Ioc 0 (powerRungs N b) ∧ p^(2*j+1) = x := by
  intro p j
  obtain ⟨hg,hw,hn⟩ := mem_filter.mp hx
  obtain ⟨hi,hr⟩ := mem_filter.mp hg
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h => by
    subst N
    norm_num at hl hu
    exact hl.not_ge hu.le)
  obtain ⟨he,hp⟩ := single_source_depth (show 2 ≤ x by nlinarith only [hl,hN]) hw
  have hgt : b < p := above_bank_iff.mp hr _ hp (Nat.minFac_dvd x)
  let e := eDepthExec x p
  change p^e = x at he
  have hd : Odd e := Nat.not_even_iff_odd.mp (by
    rintro ⟨a,ha⟩
    rw [ha,pow_add] at he
    rcases le_or_gt (p^a) N with hs|hs
    · exact hl.not_ge (he.ge.trans (Nat.mul_self_le_mul_self hs))
    exact (by nlinarith only [hu] : x < (N+1)*(N+1)).not_ge
      ((Nat.mul_self_le_mul_self hs).trans he.le))
  have hj : 2*j+1 = e := by
    have hm := Nat.mod_add_div e 2
    rw [Nat.odd_iff.mp hd] at hm
    exact (Nat.add_comm ..).trans hm
  have h1 : 0 < j := Nat.pos_of_ne_zero fun h => by
    rw [h] at hj
    rw [←hj] at he
    norm_num at he
    exact hn (he ▸ hp)
  have h2 := Nat.le_log_of_pow_le (Nat.succ_lt_succ hb)
    ((Nat.pow_le_pow_left hgt e).trans (he.le.trans hu))
  refine ⟨hp,hgt,mem_Ioc.mpr ⟨h1,(Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr ?_⟩,
    by rwa [hj]⟩
  exact Nat.le_sub_of_add_le (by linarith only [h2,hj])

theorem isolated_power_count (hb : 1 ≤ b) :
    (isolatedPowers N b).card ≤ powerRungs N b := by
  have hc : (Ioc 0 (powerRungs N b)).card = powerRungs N b := by simp
  refine le_trans (card_le_card_of_injOn (fun x => eDepthExec x x.minFac / 2)
    (fun _ h => (isolated_power_rung hb h).2.2.1) ?_) hc.le
  intro x hx y hy he
  obtain ⟨hp,_,hj,hxp⟩ := isolated_power_rung hb hx
  obtain ⟨hq,_,_,hyq⟩ := isolated_power_rung hb hy
  obtain ⟨hx1,hx2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1
  obtain ⟨hy1,hy2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hy).1).1
  dsimp only at he
  rw [←he] at hyq
  let e := 2*(eDepthExec x x.minFac/2)+1
  have he2 : 2 ≤ e := by unfold e; linarith only [(mem_Ioc.mp hj).1]
  have hup : x.minFac ^ e * 1 = x := (mul_one _).trans hxp
  have huq : y.minFac ^ e * 1 = y := (mul_one _).trans hyq
  have h := shell_fixed_cofactor_power_unique he2 le_rfl hp.pos hq.pos
    (hx1.trans_eq hup.symm) (hup.le.trans hx2) (hy1.trans_eq huq.symm) (huq.le.trans hy2)
  rw [h] at hup
  exact hup.symm.trans huq

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
