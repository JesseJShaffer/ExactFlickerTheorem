import SparseBand
import SparseSpace
import AxisBound
import AxisSupports
import AxisCover
import WaveHeadHarmonic
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {N g R P T V : ℕ}

theorem height_axis_width (hg : 4 ≤ g) (hr : R=4^g) (hn : R^64 ≤ N)
    (hl : N ≤ P*(2*R)) : R^2*g ≤ P := by
  have ⟨h1,h2⟩ := sparse_room hg hr
  have h0 : 0 < R := by linarith
  have gR := (Nat.le_self_pow (by norm_num : 2≠0) g).trans h2
  apply Nat.le_of_mul_le_mul_right _ (show 0<2*R by positivity)
  calc
    _ ≤ R^2*R*(R*R) := Nat.mul_le_mul (Nat.mul_le_mul_left _ gR)
      (Nat.mul_le_mul (by linarith) le_rfl)
    _ = R^5 := by ring
    _ ≤ R^64 := Nat.pow_le_pow_right (by linarith) (by norm_num)
    _ ≤ _ := hn.trans hl

theorem height_axis_room (hg : 4 ≤ g) (hr : R=4^g) (hn : R^64 ≤ N)
    (hl : N ≤ P*(2*R)) : 8*(R^6)^7*R^4*R^2*(N^2+2*N) ≤ P^3 := by
  have h1 := (sparse_room hg hr).1
  have hN : 2 ≤ N := (show 2≤R by linarith).trans
    ((Nat.le_self_pow (by norm_num : 64≠0) R).trans hn)
  apply Nat.le_of_mul_le_mul_right _ (show 0<(2*R)^3 by positivity)
  calc
    _ ≤ 8*(R^6)^7*R^4*R^2*(2*N^2)*(2*R)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by nlinarith only [hN]))
        le_rfl
    _ = 128*R^51*N^2 := by ring
    _ ≤ R*R^51*N^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    _ = R^52*N^2 := by ring
    _ ≤ N*N^2 := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right
      (by linarith : 0<R) (by norm_num : 52≤64)).trans hn)
    _ = N^3 := by ring
    _ ≤ _ := by rw [←mul_pow]; exact Nat.pow_le_pow_left hl 3

/-- Apply the joint reciprocal sweep only on a power range.
Both support axes grow as 4^g and both actual factors clear the same factorial. -/
theorem height_band_cost (hg : 4 ≤ g) (hr : R=4^g) (hn : R^64 ≤ N)
    (hl : N ≤ P*(2*R)) (hpt : P ≤ T) (ht : T ≤ 2*P) (hu : T ≤ N) :
    axialContacts R.factorial (N^2) (N^2+2*N) P T ≤ 5*(N:ℚ)/(g:ℚ)^2 := by
  have hr0 : 1 ≤ R := le_trans (by norm_num : 1 ≤ 128) (sparse_room hg hr).1
  have hg0 : 0 < g := by linarith
  have h1 := height_axis_width hg hr hn hl
  have hp : R ≤ P := (Nat.le_self_pow (by norm_num : 2 ≠ 0) R).trans
    ((Nat.le_mul_of_pos_right _ hg0).trans h1)
  have hb : 2 ≤ R^6 := (show 2 ≤ R by linarith [(sparse_room hg hr).1]).trans
    (Nat.le_self_pow (by norm_num) _)
  have hd := axis_quad 0 hr0
  refine (axial_contacts_uniform hd (axis_subset _ _) hd (axis_subset _ _)
    (fun _ h => Nat.dvd_factorial (Finset.mem_Icc.mp (axis_subset _ _ h)).1
      (Finset.mem_Icc.mp (axis_subset _ _ h)).2) hb hp hpt ht (Nat.le_add_right ..)
    (Nat.pow_le_pow_left hu 2) (height_axis_room hg hr hn hl)).trans ?_
  have h0 : (0:ℚ) < g := Nat.cast_pos.mpr hg0
  have h3 : (g:ℚ) ≤ totalG (axisSupport 0 R) idQ :=
    (wave_four_harmonic g).trans (by rw [←hr]; exact axis_harmonic R)
  have h4 : (R:ℚ)^2/P ≤ 1/g := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hr0.trans hp)) h0,one_mul]
    exact_mod_cast h1
  rw [Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_ofNat]
  have hs := mul_le_mul (div_le_div_of_nonneg_left
      (by positivity : (0:ℚ) ≤ 2*N) h0 h3)
      (add_le_add (one_div_le_one_div_of_le h0 h3) h4)
      (by have := totalG_pos hd; positivity) (by positivity)
  apply (add_le_add hs (sparse_carry_cost hg hr (hpt.trans hu))).trans_eq
  ring

theorem height_band_total (hg : 4 ≤ g) (hr : R=4^g) (hn : R^64 ≤ N)
    (hl : N ≤ P*(2*R)) (hv : V ≤ N) {k : ℕ} (hk : V ≤ P*2^k) :
    axialContacts R.factorial (N^2) (N^2+2*N) P V ≤ k*(5*(N:ℚ)/(g:ℚ)^2) := by
  induction k generalizing P with
  | zero =>
    rw [pow_zero,mul_one] at hk
    simp [axialContacts,Ioc_eq_empty_of_le hk]
  | succ k ih =>
    conv_rhs => rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    rcases le_total V P with h|h
    · rw [axialContacts,Ioc_eq_empty_of_le h,filter_empty,sum_empty]
      positivity
    rcases le_total V (2*P) with h'|h'
    · exact (height_band_cost hg hr hn hl h h' hv).trans
        (le_add_of_nonneg_right (by positivity))
    have he : P ≤ 2*P := by linarith
    rw [axis_timestep he h']
    rw [pow_succ',←mul_assoc,mul_comm P 2] at hk
    exact add_le_add (height_band_cost hg hr hn hl he le_rfl (h'.trans hv))
      (ih (hl.trans (Nat.mul_le_mul_right _ he)) hk)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
