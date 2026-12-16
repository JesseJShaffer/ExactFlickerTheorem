import AxisAnchor
import AxisBound
import AxisSupports
import WaveHeadHarmonic
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {A W R P U : ℕ}

theorem axis_budget_room (ha : 2 ≤ A) (hw : A^102*R^18 ≤ W)
    (hl : W ≤ P*A^3) (hu : U ≤ (A*W)^2) :
    8*(R^2*A^12)^7*R^4*(A^2)^2*U ≤ P^3 := by
  have ha0 : 0 < A := by linarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A^9 by positivity)
  calc
    _ ≤ 8*(R^2*A^12)^7*R^4*(A^2)^2*(A*W)^2*A^9 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
    _ = (8*A^99)*R^18*W^2 := by ring
    _ ≤ A^102*R^18*W^2 := by
      rw [show A^102 = A^3*A^99 from pow_add A 3 99]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha 3)))
    _ ≤ W*W^2 := Nat.mul_le_mul_right _ hw
    _ = W^3 := by ring
    _ ≤ (P*A^3)^3 := Nat.pow_le_pow_left hl _
    _ = P^3*A^9 := by ring

theorem axis_budget_width (ha : 2 ≤ A) (hr : 1 ≤ R)
    (hw : A^102*R^18 ≤ W) (hl : W ≤ P*A^3) :
    R^2*A ≤ P := by
  have ha0 : 0 < A := by linarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A^3 by positivity)
  refine le_trans ?_ (hw.trans hl)
  rw [show R^2*A*A^3 = A^4*R^2 by ring]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right ha0 (by norm_num))
    (Nat.pow_le_pow_right hr (by norm_num))

theorem axis_budget_error (ha : 3 ≤ A) (hr : 1 ≤ R)
    (hw : W ≤ W.totient*A) (hp : P ≤ A*W) :
    (R:ℚ)^2 * ((A^2:ℕ):ℚ)^2 * (74*P/((R^2*A^12:ℕ):ℚ)) ≤ W.totient/(A:ℚ) := by
  have ha0 : (0:ℚ) < A := Nat.cast_pos.mpr (by linarith)
  have hr0 : (0:ℚ) < R := Nat.cast_pos.mpr hr
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) ha0]
  suffices h : R^2*(A^2)^2*(74*P)*A ≤ W.totient*(R^2*A^12) by exact_mod_cast h
  calc
    _ ≤ R^2*(A^2)^2*(74*(A*(W.totient*A)))*A :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (hp.trans (Nat.mul_le_mul_left _ hw))))
    _ = 74*(W.totient*R^2*A^7) := by ring
    _ ≤ A^5*(W.totient*R^2*A^7) :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num : 74 ≤ 3^5) (Nat.pow_le_pow_left ha 5))
    _ = _ := by ring

open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {L T g : ℕ}

theorem axis_band_price (ha : 3 ≤ A) (hg : 1 ≤ g) (hr : 4^g = R)
    (hf : Squarefree W) (hw0 : 0 < W) (hc : 16*W.divisors.card ≤ A^2)
    (hw : A^102*R^18 ≤ W) (ht : W ≤ W.totient*A) (hl : W ≤ P*A^3)
    (hP : P ≤ T) (hT : T ≤ 2*P) (hx : T^2 ≤ L)
    (hu : U ≤ (A*W)^2) (hsize : L+2*W = U) :
    axialContacts W L U P T ≤ 2*(W.totient:ℚ)*((16/15)/g + 3/A) := by
  have ha0 : 0 < A := by linarith
  have hr0 : 1 ≤ R := hr ▸ Nat.one_le_pow _ _ (by norm_num)
  have hB : 2 ≤ R^2*A^12 :=
    le_trans (by linarith : 2 ≤ A) ((Nat.le_self_pow (by norm_num) A).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  have hle : L ≤ U := hsize ▸ Nat.le_add_right _ _
  have hp := axis_budget_width (by linarith : 2 ≤ A) hr0 hw hl
  have hp' : R ≤ P := ((Nat.le_self_pow (by norm_num : 2 ≠ 0) R).trans
    (Nat.le_mul_of_pos_right _ ha0)).trans hp
  have hpp : P ≤ A*W := hP.trans ((Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp
    (hx.trans (hle.trans hu)))
  have ha1 : 1 ≤ A^2 := Nat.one_le_pow _ _ ha0
  refine (axial_contacts_uniform (axis_quad 0 hr0) (axis_subset _ _)
    (axis_quad W ha1) (axis_subset _ _) (fun _ h => (mem_filter.mp h).2.2) hB hp' hP hT
    hle hx (axis_budget_room (by linarith) hw hl hu)).trans ?_
  have hd := totalG_pos (axis_quad 0 hr0)
  have he := totalG_pos (axis_quad W ha1)
  have h1 : ((U-L:ℕ):ℚ)/totalG (axisSupport W (A^2)) idQ ≤ (32/15)*W.totient := by
    rw [← hsize,Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ he]
    have hh := anchor_reserve hf hw0 (by norm_num : 2 ≤ 16) hc
    push_cast at hh
    linarith only [hh]
  have h2 : (1:ℚ)/totalG (axisSupport 0 R) idQ ≤ 1/g :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hg) ((wave_four_harmonic g).trans
      (by rw [hr]; exact axis_harmonic R))
  have h3 : (R:ℚ)^2/P ≤ 1/A := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hr0.trans hp')) (Nat.cast_pos.mpr ha0),one_mul]
    exact_mod_cast hp
  have h4 := mul_le_mul h1 (add_le_add h2 h3) (by positivity) (by positivity)
  have h5 := axis_budget_error ha hr0 ht hpp
  have ha' : (0:ℚ) ≤ W.totient/A := by positivity
  simp only [div_eq_mul_inv] at h4 h5 ha' ⊢
  linarith only [h4,h5,ha']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
