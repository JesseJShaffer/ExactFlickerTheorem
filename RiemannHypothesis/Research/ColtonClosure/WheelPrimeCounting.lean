module

public import RiemannHypothesis.Research.ColtonClosure.Wheel2310ChebyshevEnvelope
public import RiemannHypothesis.Research.ColtonClosure.PrimeAnchor65536

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

open FlickerWaveform.EuclideanAnchorBridge
open RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

def partialGap (n : ℕ) : ℝ := (n.primeCounting:ℝ)*log n - θ (n:ℝ)

theorem gap_pos (n : ℕ) : 0 ≤ partialGap n :=
  sub_nonneg.mpr ((theta_le_psi _).trans (psi_le_primeCounting_mul_log n))

theorem gap_step (n : ℕ) : partialGap (n+1) = partialGap n +
    n.primeCounting * (log ((n:ℝ)+1)-log n) := by
  have he : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
  simp only [partialGap,theta_eq_sum_primesLE_log,← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ]
  split
  · rw [card_insert_of_notMem he,sum_insert he]
    push_cast; ring
  push_cast; ring

theorem gap_low (n : ℕ) (h : 720 ≤ n) :
    0.95 * ((n:ℝ)-720) ≤ partialGap n * log n := by
  induction n,h using Nat.le_induction with
  | base => simpa using mul_nonneg (gap_pos 720) (log_nonneg (show 1 ≤ (↑(720:ℕ):ℝ) by norm_num))
  | succ n hn ih =>
    have h : (720:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    have hy := log_le_log hp (show (n:ℝ) ≤ n+1 by linarith)
    have hπ := (wheel2310_chebyshev_psi_certified n (by linarith)).1.trans (psi_le_primeCounting_mul_log n)
    have ht : (0.95:ℝ) ≤ n.primeCounting * (log ((n:ℝ)+1)-log n) * log n := by
      apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)+1 by linarith)
      have a := log_tangent (show 0 < (n:ℝ)+1 by linarith) hp
      have b := mul_le_mul_of_nonneg_left a
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n.primeCounting)
          (log_nonneg (show (1:ℝ) ≤ n by linarith)))
      linarith
    have hj := mul_le_mul_of_nonneg_left hy (gap_pos (n+1))
    rw [gap_step] at hj ⊢
    push_cast
    linarith

theorem psi_theta14 (x : ℝ) (hx : 1 ≤ x) : ψ x - θ x ≤ 3.131 * √x := by
  have ha (k : ℝ) (h : 2 ≤ k) : ψ (x^k⁻¹) ≤ 1.0435 * √x := by
    have h0 := Real.one_le_rpow hx (inv_nonneg.mpr (show 0 ≤ k by linarith))
    refine (wheel2310_chebyshev_psi_certified _ h0).2.trans ?_
    rw [Real.sqrt_eq_rpow, one_div]
    have hb : k⁻¹ ≤ (2:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h
    have hr := Real.rpow_le_rpow_of_exponent_le hx hb
    linarith
  have h := psi_sub_theta_le_psi_add_psi_add_psi x
  linarith [ha 2 (by norm_num),ha 3 (by norm_num),ha 5 (by norm_num),Real.sqrt_nonneg x]

theorem log65536 : 11 < log 65536 ∧ log 65536 < 11.091 := by
  rw [show (65536:ℝ) = 2^16 by norm_num,log_pow]
  push_cast
  constructor <;> linarith [log_two_lt_d9,log_two_gt_d9]

theorem gap_high (n : ℕ) (h : 65536 ≤ n) : partialGap n * log n ≤ 1.34*n := by
  induction n,h using Nat.le_induction with
  | base =>
    have h := psi_theta14 65536 (by norm_num)
    have e : √(65536:ℝ) = 256 := by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    rw [e] at h
    have z := anchor65536
    rw [← show ψ (↑(65536:ℕ):ℝ) = log (lcmAnchorNat 65536 : ℝ) from chebyshev_psi_eq_log_lcmAnchor _] at z
    push_cast at z
    unfold partialGap
    rw [count65536]
    push_cast
    nlinarith [log65536]
  | succ n hn ih =>
    have h : (65536:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    have hl : 11 < log n := log65536.1.trans_le (log_le_log (by norm_num) h)
    have ht := log_tangent hp (show 0 < (n:ℝ)+1 by linarith)
    have hg : partialGap n ≤ 0.123*n := by nlinarith [gap_pos n]
    have hh := (theta_le_psi _).trans (wheel2310_chebyshev_psi_certified n (by linarith)).2
    have hd : (n.primeCounting:ℝ)*log n ≤ 1.167*n := by unfold partialGap at hg; linarith
    have hm : (n.primeCounting:ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n.primeCounting]
    have hs : (n.primeCounting:ℝ) * (log ((n:ℝ)+1)-log n) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n.primeCounting)]
    have y := mul_le_mul_of_nonneg_left ht (gap_pos n)
    have b := mul_le_mul_of_nonneg_left ht
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n.primeCounting)
        (log_nonneg (show (1:ℝ) ≤ (n:ℝ)+1 by linarith)))
    rw [gap_step]
    push_cast
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_right ih hp.le]

theorem prime_upper_14 (n : ℕ) (hn : 65536 ≤ n) :
    n.primeCounting * log n * log n ≤ (1.0435*log n + 1.34)*n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (by linarith : 1 ≤ n)
  have a := (theta_le_psi _).trans (wheel2310_chebyshev_psi_certified n h).2
  have b := gap_high n hn
  unfold partialGap at b
  linarith [mul_le_mul_of_nonneg_right a (log_nonneg h)]

theorem large_root_log (x : ℝ) (hx : 65536 ≤ x) :
    256 ≤ √x ∧ 256*log x ≤ 11.1*√x := by
  have h := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 256) (by linarith : 0 ≤ x)).mpr
    (by nlinarith : (256:ℝ)^2 ≤ x)
  have e := log_tangent (show (0:ℝ) < 256 by norm_num) (show 0 < √x by linarith)
  have l : log 256 = 8 * log 2 := by
    rw [show (256:ℝ) = 2^8 by norm_num,log_pow]; norm_num
  rw [Real.log_sqrt (by linarith),l] at e
  exact ⟨h, by linarith [log_two_lt_d9]⟩

def PrimeLower (x c : ℝ) := (0.957*log x+c)*x ≤ ⌊x⌋₊.primeCounting * log x * log x

theorem prime_lower_14 (x : ℝ) (hx : 65536 ≤ x) : PrimeLower x 0.80 := by
  have hn : 65536 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hp := Nat.floor_le (show 0 ≤ x by linarith)
  have he := Nat.lt_floor_add_one x
  have ht : 1 ≤ (⌊x⌋₊:ℝ) := by linarith
  have hl := log_le_log (show (0:ℝ) < ⌊x⌋₊ by linarith) hp
  have hℓ := log_nonneg (show 1 ≤ x by linarith)
  have a := gap_low ⌊x⌋₊ (by linarith)
  have b := mul_le_mul_of_nonneg_left hl (gap_pos ⌊x⌋₊)
  unfold partialGap at a b
  rw [← theta_eq_theta_coe_floor] at a b
  have y := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) ⌊x⌋₊.primeCounting)) hℓ
  have w := mul_le_mul_of_nonneg_right (wheel2310_chebyshev_psi_certified x (by linarith)).1 hℓ
  have p := mul_le_mul_of_nonneg_right (psi_theta14 x (by linarith)) hℓ
  obtain ⟨hs,hu⟩ := large_root_log x hx
  have h1 := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right hs hℓ
  unfold PrimeLower
  linarith [Real.sq_sqrt (show 0 ≤ x by linarith)]

end
end
end ExactFlickerTheorem.Research.PegBoard
