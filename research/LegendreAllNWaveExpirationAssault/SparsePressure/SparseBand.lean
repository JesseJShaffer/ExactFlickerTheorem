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

theorem sparse_carry_cost (hg : 4 ≤ g) (hr : R=4^g) (hP : P ≤ N) :
    (R:ℚ)^2 * R^2 * (74*(P:ℚ)/↑(R^6:ℕ)) ≤ N/(g:ℚ)^2 := by
  obtain ⟨h1,h2⟩ := sparse_room hg hr
  have hR : 0 < R := by linarith
  have hg0 : 0 < g := by linarith
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  suffices h : R^2*R^2*(74*P)*g^2 ≤ N*R^6 by exact_mod_cast h
  calc
    _ ≤ R^2*R^2*(R*N)*R := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by linarith) hP)) h2
    _ = _ := by ring

/-- Apply the joint reciprocal sweep only on a short logarithmic range.
Both support axes grow as 4^g and both actual factors clear the same factorial. -/
theorem sparse_band_cost (hg : 4 ≤ g) (hr : R=4^g) (hn : R^64 ≤ N)
    (hl : N ≤ P*(2*g^2)) (hpt : P ≤ T) (ht : T ≤ 2*P) (hu : T ≤ N) :
    axialContacts N.sqrt.factorial (N^2) (N^2+2*N) P T ≤ 5*(N:ℚ)/(g:ℚ)^2 := by
  have hr0 : 1 ≤ R := le_trans (by norm_num : 1 ≤ 128) (sparse_room hg hr).1
  have hg0 : 0 < g := by linarith
  have h1 := sparse_axis_width hg hr hn hl
  have hp : R ≤ P := (Nat.le_self_pow (by norm_num : 2 ≠ 0) R).trans
    ((Nat.le_mul_of_pos_right _ hg0).trans h1)
  have hb : 2 ≤ R^6 := (show 2 ≤ R by linarith [(sparse_room hg hr).1]).trans
    (Nat.le_self_pow (by norm_num) _)
  have hd := axis_quad 0 hr0
  refine (axial_contacts_uniform hd (axis_subset _ _) hd (axis_subset _ _)
    (fun _ h => sparse_factorial_support hn h) hb hp hpt ht (Nat.le_add_right ..)
    (Nat.pow_le_pow_left hu 2) (sparse_axis_room hg hr hn hl)).trans ?_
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

theorem sparse_band_total (hg : 4 ≤ g) (hr : R=4^g) (hn : R^64 ≤ N)
    (hl : N ≤ P*(2*g^2)) (hv : V ≤ N) {k : ℕ} (hk : V ≤ P*2^k) :
    axialContacts N.sqrt.factorial (N^2) (N^2+2*N) P V ≤ k*(5*(N:ℚ)/(g:ℚ)^2) := by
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
    · exact (sparse_band_cost hg hr hn hl h h' hv).trans
        (le_add_of_nonneg_right (by positivity))
    have he : P ≤ 2*P := by linarith
    rw [axis_timestep he h']
    rw [pow_succ',←mul_assoc,mul_comm P 2] at hk
    exact add_le_add (sparse_band_cost hg hr hn hl he le_rfl (h'.trans hv))
      (ih (hl.trans (Nat.mul_le_mul_right _ he)) hk)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
