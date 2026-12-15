import ExteriorFloor
import SignedCrest
import SourceExchange
import VerticalCrest
import WaveBirthDemand
import PowerChange
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem fixed_above {p x y Y : ℕ} (hp : p.Prime) (he : x ≤ y) (hu : y ≤ Y)
    (hb : Y/6 < p) :
    firstMark x p + (if p ≤ y then if x < p then 1 else 0 else 0) ≤ firstMark y p := by
  by_cases hy : p ≤ y
  · rw [ite_eq_left hy]
    by_cases hx : x < p
    · rw [ite_eq_left hx,mark_above hx]
      have h := crest_middle_vanishes hp.pos hy ((Nat.div_le_div_right hu).trans_lt hb) le_rfl
      rw [firstMark,h,Nat.div_self hp.pos]
      norm_num [crest30]
    · rw [ite_eq_right hx,add_zero,firstMark,firstMark,
        crest_middle_vanishes hp.pos he ((Nat.div_le_div_right hu).trans_lt hb) (le_of_not_gt hx)]
  · rw [ite_eq_right hy,mark_above (he.trans_lt (lt_of_not_ge hy))]
    simp

/-- A single frozen source bank works throughout the top five sixths
of the prefix. All higher powers are charged once at the earlier mark. -/
theorem fixed_exchange {N x y : ℕ} (hx : shellTop N / 6 ≤ x)
    (hl : N ≤ x) (he : x ≤ y) (hu : y ≤ shellTop N) :
    crestValue x * newSources x y * exteriorPhase N y ∣
      crestValue y * exteriorPhase N x * towerCap (shellTop N) := by
  have h0 := Nat.mul_pos (crest_pos x) (newSources_pos x y)
  have h1 : 0 < exteriorPhase N x := depth_pos _ _
  have h2 : 0 < exteriorPhase N y := depth_pos _ _
  have ha := Nat.mul_pos (crest_pos y) h1
  rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos h0 h2).ne'
    (Nat.mul_pos ha (tower_pos _)).ne']
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul h0.ne' h2.ne',
        Nat.factorization_mul (crest_pos _).ne' (newSources_pos _ _).ne',
        Nat.factorization_mul ha.ne' (tower_pos _).ne',
        Nat.factorization_mul (crest_pos _).ne' h1.ne']
    simp only [Finsupp.add_apply,newSources,exteriorPhase,depth_at hp]
    by_cases h : N < p
    · have hh := Nat.sqrt_lt.mp (show (shellTop N).sqrt < p by rwa [shell_top_root])
      rw [crest_split x hp,above_below_square hp ((he.trans hu).trans_lt hh),add_zero,
        crest_split y hp,above_below_square hp (hu.trans_lt hh),add_zero,ite_eq_left h,ite_eq_left h]
      by_cases hh' : p ≤ shellTop N / 6
      · simp only [ite_eq_left hh',ite_eq_right (not_lt_of_ge (hh'.trans hx)),ite_self,add_zero]
        exact (Nat.add_comm _ _).le.trans (Nat.le_add_right _ _)
      simp only [ite_eq_right hh',add_zero]
      exact (fixed_above hp he hu (lt_of_not_ge hh')).trans (Nat.le_add_right _ _)
    · have hs : p ≤ N := le_of_not_gt h
      have hm := height_in_tower hp (show p ≤ (shellTop N).sqrt by rwa [shell_top_root])
      simp only [ite_eq_right h,ite_self,ite_eq_right (not_lt_of_ge (hs.trans hl)),add_zero]
      exact ((crest_height_cap x hp).trans (Nat.log_mono_right (he.trans hu))).trans
        (hm.trans (Nat.le_add_left _ _))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
