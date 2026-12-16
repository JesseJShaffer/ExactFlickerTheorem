import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b p x y k P L M a d j : ℕ}
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

theorem jump_one (a : ℕ) : harmonicQ (a+1) = harmonicQ a + 1/((a:ℚ)+1) := by
  have h (x : ℕ) : Icc 1 x = Ioc 0 x := rfl
  simp only [harmonicQ,h,sum_Ioc_succ_top (Nat.zero_le a),Nat.cast_add,Nat.cast_one]

theorem jump_interval (ha : a ≤ b) :
    harmonicQ b - harmonicQ a = ∑ i ∈ Ico a b, 1/((i:ℚ)+1) := by
  rw [←sum_Ico_sub harmonicQ ha]
  simp only [jump_one,add_sub_cancel_left]

theorem jump_mono : Monotone harmonicQ := by
  intro a b h
  rw [←sub_nonneg,jump_interval h]
  exact sum_nonneg fun _ _ => by positivity

theorem jump_square (h : 0 < a) (hab : a ≤ b) :
    (harmonicQ b - harmonicQ a)^2 ≤ ((b:ℚ)-a)*(1/(a:ℚ)-1/(b:ℚ)) := by
  rw [jump_interval hab]
  have hi := sum_mul_sq_le_sq_mul_sq (Ico a b) (fun _ => (1:ℚ)) (fun i => 1/((i:ℚ)+1))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,
    Nat.cast_sub hab] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (Nat.cast_le.mpr hab)))
  rw [show (1:ℚ)/a-1/b = (-1/(b:ℚ))-(-1/a) by ring,
    ←sum_Ico_sub (fun x => -1/(x:ℚ)) hab]
  refine sum_le_sum fun i hu => ?_
  have hp : (0:ℚ) < i := Nat.cast_pos.mpr (h.trans_le (mem_Ico.mp hu).1)
  push_cast
  field_simp
  linarith

theorem jump_linear (hab : a ≤ b) (r : ℚ) :
    ((b:ℚ)-a)*(2*r-r^2*((a:ℚ)+b+1)/2) ≤ harmonicQ b - harmonicQ a := by
  let f (i : ℕ) := 2*r*i - r^2*i*(i+1)/2
  rw [jump_interval hab,show ((b:ℚ)-a)*(2*r-r^2*((a:ℚ)+b+1)/2) = f b - f a by
    unfold f; ring,←sum_Ico_sub f hab]
  refine sum_le_sum fun i _ => ?_
  unfold f
  push_cast
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (1-r*(i+1:ℚ))]

theorem jump_midpoint (hab : a ≤ b) :
    2*((b:ℚ)-a)/((a:ℚ)+b+1) ≤ harmonicQ b - harmonicQ a := by
  apply le_trans _ (jump_linear hab (2/((a:ℚ)+b+1)))
  apply le_of_eq
  field_simp
  ring

theorem jump_ladder (ha : 40 ≤ a) (j : ℕ) :
    33*(j:ℚ)/50 ≤ harmonicQ (a*2^j) - harmonicQ a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hv : 40 ≤ a*2^j := ha.trans (Nat.le_mul_of_pos_right a (by positivity))
    have ht : 33/50 ≤ harmonicQ (a*2^j*2) - harmonicQ (a*2^j) := by
      apply le_trans _ (jump_midpoint (Nat.le_mul_of_pos_right _ Nat.two_pos))
      rw [le_div_iff₀ (by positivity)]
      have h : (40:ℚ) ≤ ((a*2^j:ℕ):ℚ) := by exact_mod_cast hv
      push_cast at *
      linarith only [h]
    rw [pow_succ,←mul_assoc,Nat.cast_succ]
    linarith only [ih,ht]

theorem jump_seven (hm : 0 < M) (h : 2000*a ≤ M) :
    7 ≤ harmonicQ (4*M+65536*M) - harmonicQ (4*M+65536*a) := by
  have h0 := jump_mono (show 4*M+65536*a ≤ 40*M by linarith)
  have h1 := jump_ladder (show 40 ≤ 40*M by linarith) 10
  have h2 : 2/5 ≤ harmonicQ (4*M+65536*M)-harmonicQ (40*M*2^10) := by
    apply le_trans _ (jump_midpoint (by norm_num; linarith))
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith only [show (1:ℚ) ≤ M by exact_mod_cast hm]
  norm_num at h1
  linarith only [h0,h1,h2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
