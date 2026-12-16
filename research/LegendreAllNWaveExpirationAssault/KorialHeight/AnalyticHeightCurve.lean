import AnalyticHeadDrop
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}

def curvatureGap (u : ℝ) :=
  Real.log u + (1-u) + (1-u)^2/2 + (1-u)^3/3 + (1-u)^4/(4*u)

theorem height_derivative (hu : 0<t) :
    HasDerivAt curvatureGap (-((1-t)^4)/(4*t^2)) t := by
  have h := (hasDerivAt_id' t).const_sub 1
  have h1 := (((((Real.hasDerivAt_log hu.ne').add h).add ((h.pow 2).div_const 2)).add
    ((h.pow 3).div_const 3)).add
    ((h.pow 4).div ((hasDerivAt_id' t).const_mul 4) (by dsimp; positivity)))
  convert h1 using 1
  · funext x
    simp [curvatureGap]
  norm_num only [Pi.pow_apply, Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  ring

theorem curvature_gap_pos (hu : 0<t) (hh : t ≤ 1) : 0 ≤ curvatureGap t := by
  have he (u : ℝ) (h : u ∈ Set.Ici t) := height_derivative (hu.trans_le (Set.mem_Ici.mp h))
  have ha : AntitoneOn curvatureGap (Set.Ici t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (continuousOn_of_forall_continuousAt fun u h => (he u h).continuousAt)
      (fun u h => (he u (interior_subset h)).differentiableAt.differentiableWithinAt)
      fun u h => ?_
    rw [(he u (interior_subset h)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have h := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
  rwa [show curvatureGap 1=0 by simp [curvatureGap]] at h

theorem height_log_ratio (hx : 0<X) (h : 59999994*X ≤ 70000000*L) :
    Real.log (X/L) ≤ 155/1000 := by
  have hl : 0<L := by linarith
  have hh : X/L ≤ (1+155/16000:ℝ)^16 := by
    rw [div_le_iff₀ hl]
    linarith
  have he := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at he
  push_cast at he
  linarith only [he,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+155/16000)]

def heightPrice (u : ℝ) :=
  -(u/4) - 293/600*u^2 + 3/2*u^3 - u^4/2 + u^5/12

theorem height_poly_lower (hx : 0<X) (h : 59999994*X ≤ 70000000*L)
    (ht : 0 ≤ t) (hu : t ≤ L) :
    L^2 * heightPrice (t/L) ≤ t^2/2 - t^2 * Real.log (X/t) := by
  rcases ht.eq_or_lt with he|hp
  · subst t
    norm_num [heightPrice]
  have hl : 0<L := hp.trans_le hu
  have h1 := curvature_gap_pos (div_pos hp hl) ((div_le_one hl).mpr hu)
  have h2 := height_log_ratio hx h
  have he : Real.log (X/t) = Real.log (X/L) - Real.log (t/L) := by
    rw [Real.log_div hx.ne' hp.ne',Real.log_div hx.ne' hl.ne',Real.log_div hp.ne' hl.ne']
    ring
  rw [he]
  have h3 : L^2 * heightPrice (t/L) =
      t^2/2 - t^2*(155/1000 - Real.log (t/L)) - t^2*curvatureGap (t/L) := by
    unfold heightPrice curvatureGap
    field_simp
    ring
  rw [h3]
  linarith only [mul_nonneg (sq_nonneg t) h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

theorem height_price_read (hx : 10^12 ≤ Real.log b) (h : 59999994*Real.log b ≤ 70000000*L)
    (hl : L ≤ Real.log b) (ht : 0 ≤ t) (hu : t ≤ L) :
    L^2 * heightPrice (t/L) - (Real.log b/500000+7)*t ≤
      t^2 - ∑ p ∈ pulseBank b, dropCost t p := by
  linarith only [height_poly_lower (by linarith) h ht hu,drop_full_cost hx ht (hu.trans hl)]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
