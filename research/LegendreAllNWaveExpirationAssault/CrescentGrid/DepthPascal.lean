import AxisDepth
import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock LimitsAndBounds.GPFownershipRules
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x d u p : ℕ}

/-- Divisors of a prescribed total depth, each included once even on the diagonal. -/
def depthSlice (x j : ℕ) := x.divisors.filter fun d => bigOmega d = j

theorem depth_slice_step (hp : p.Prime) (hu : 1 ≤ u) (j : ℕ) :
    depthSlice (p*u) (j+1) ⊆ depthSlice u (j+1) ∪ (depthSlice u j).image (p*·) := by
  intro d hd
  obtain ⟨hm,hk⟩ := mem_filter.mp hd
  have hv := (Nat.mem_divisors.mp hm).1
  by_cases hl : p ∣ d
  · obtain ⟨a,rfl⟩ := hl
    have ha := Nat.dvd_of_mul_dvd_mul_left hp.pos hv
    rw [bigOmega_mul_prime_gpf hp (Nat.pos_of_dvd_of_pos ha hu)] at hk
    exact mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha,Nat.ne_of_gt hu⟩,Nat.succ.inj hk⟩,rfl⟩)
  have hg := ((hp.coprime_iff_not_dvd.mpr hl).symm).dvd_of_dvd_mul_left hv
  exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg,Nat.ne_of_gt hu⟩,hk⟩)

theorem depth_pascal (hx : 1 ≤ x) (j : ℕ) :
    (depthSlice x j).card ≤ (bigOmega x).choose j := by
  induction x using Nat.strong_induction_on generalizing j with
  | ind x ih =>
    rcases j with _|j
    · rw [show (bigOmega x).choose 0 = 1 by simp,card_le_one]
      intro a ha b hb
      exact ((depth_zero_iff_unit (Nat.pos_of_mem_divisors (mem_filter.mp ha).1)).mp
        (mem_filter.mp ha).2).trans ((depth_zero_iff_unit
          (Nat.pos_of_mem_divisors (mem_filter.mp hb).1)).mp (mem_filter.mp hb).2).symm
    rcases eq_or_ne x 1 with h|h
    · subst x
      have hz : bigOmega 1 = 0 := (depth_zero_iff_unit le_rfl).mpr rfl
      simp [depthSlice,hz]
    have hp := Nat.minFac_prime h
    have hd := Nat.minFac_dvd x
    let u := x/x.minFac
    have hu : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hx hd) hp.pos
    have hi := Nat.div_lt_self hx hp.one_lt
    have hm : x.minFac*u = x := Nat.mul_div_cancel' hd
    have e := (card_le_card (depth_slice_step hp hu j)).trans (card_union_le ..)
    have hs := Nat.add_le_add (ih u hi hu (j+1))
      ((card_image_le (f:=(x.minFac*·))).trans (ih u hi hu j))
    have ht := e.trans hs
    rw [hm] at ht
    have he := bigOmega_mul_prime_gpf hp hu
    rw [hm] at he
    rw [he,Nat.choose_succ_succ,add_comm (Nat.choose _ j)]
    exact ht

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
