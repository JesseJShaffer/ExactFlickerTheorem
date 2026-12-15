import AnalyticContactLog
import AnalyticBandReserve
import AnalyticPhaseRays
import CrossingRulerThreshold
import ContactScale
import LagScale
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import ReciprocalPhaseDepth

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N : ℕ}

theorem contact_prefix_cost {F : ℕ} (hf : 32 ≤ F) :
    24600 * Real.log F * ((F:ℝ)^1230) ≤ (F:ℝ)^1260 := by
  have hp := Nat.zero_lt_of_lt hf
  have hr : 0 < (F:ℝ) := by exact_mod_cast hp
  have hl := Real.log_le_sub_one_of_pos hr
  have hh : 24600 ≤ (F:ℝ)^29 := by
    apply le_trans (b := (F:ℝ)^3)
    · exact le_trans (by norm_num : (24600:ℝ) ≤ 32^3)
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hf) _)
    exact pow_le_pow_right₀ (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 32) hf))
      (by norm_num)
  rw [show (1260:ℕ) = 30+1230 from rfl,pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [show (30:ℕ) = 29+1 from rfl,pow_succ]
  exact mul_le_mul (le_refl 24600) (hl.trans (sub_le_self _ zero_le_one)) (by
    exact Real.log_natCast_nonneg _) (by norm_num) |>.trans (mul_le_mul_of_nonneg_right hh hr.le)

/-- A fixed supply of keys can be reused across every subset of the window. -/
theorem contact_label_price (hl : 4000000000 ≤ Nat.log 2 N) :
    lagScale N * (gapPrimes (phaseHead N) (contactTop N)).card ≤ 7 * contactTop N := by
  let F := phaseFactor N
  let d := F^1230
  let y := contactTop N
  obtain ⟨hf,hg⟩ := phase_bank_size hl
  have ht : 2 ≤ d := by
    unfold d
    generalize h : (1230:ℕ) = j
    exact (le_trans (by norm_num : 2 ≤ 32) hf).trans
      (Nat.le_self_pow (show j ≠ 0 by linarith only [h]) F)
  have hp := priceBand_card ht y
  have hd : (d:ℝ) = (F:ℝ)^1230 := Nat.cast_pow ..
  have hlg : Real.log d = 1230 * Real.log F := by rw [hd,Real.log_pow,Nat.cast_ofNat]
  rw [hlg] at hp
  let J := gapPrimes (phaseHead N) y
  have hs : J ⊆ Ioc 0 d ∪ priceBand d y := by
    intro p h
    obtain ⟨hi,hp⟩ := mem_filter.mp h
    exact (le_or_gt p d).elim (fun hj => mem_union_left _ (mem_Ioc.mpr ⟨hp.pos,hj⟩))
      (fun hj => mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨hj,(mem_Ioc.mp hi).2⟩,hp⟩))
  have hc := (card_le_card hs).trans (card_union_le ..)
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  have hc' : (J.card:ℝ) ≤ d + ((priceBand d y).card:ℝ) := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hc' (Real.log_natCast_nonneg F)
  have h2 := contact_prefix_cost hf
  have hy : (y:ℝ) = (F:ℝ)^1260 := by rw [show y = contactTop N from rfl,contactTop,Nat.cast_pow]
  change 24600 * Real.log F * ((F:ℝ)^1230) ≤ (F:ℝ)^1260 at h2
  rw [←hd,←hy] at h2
  have h3 := mul_le_mul_of_nonneg_right (contact_log_scale hl).2
    (Nat.cast_nonneg (α:=ℝ) J.card)
  change (lagScale N:ℝ) * J.card ≤ 4200 * Real.log F * J.card at h3
  suffices h : (lagScale N:ℝ) * J.card ≤ 7 * (y:ℝ) by exact_mod_cast h
  linarith only [hp,h1,h2,h3]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
