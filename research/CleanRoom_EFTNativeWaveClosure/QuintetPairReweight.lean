module

public import VaughanFactorAxes
public import VaughanOwnerHead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Integer power brackets on the five labels share the same square endpoint. -/
theorem quintet_tick_sum {N D a b c d e i j k l m : ℕ}
    (hD : D ≠ 0) (hx : a * b * c * d * e < (N + 1) ^ 2)
    (ha : (N + 1) ^ i ≤ a ^ D) (hb : (N + 1) ^ j ≤ b ^ D)
    (hc : (N + 1) ^ k ≤ c ^ D) (hd : (N + 1) ^ l ≤ d ^ D)
    (he : (N + 1) ^ m ≤ e ^ D) :
    i + j + k + l + m < 2 * D := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd) he
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
      ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow] at h
  have hlt := h.trans_lt (Nat.pow_lt_pow_left hx hD)
  rw [← pow_mul] at hlt
  exact lt_of_not_ge fun hg => hlt.not_ge (Nat.pow_le_pow_right (Nat.succ_pos _) hg)

/-- An individual pair may be dropped if its affine charge is negative. -/
def quintetPairCharge (g : ℚ → ℚ) (a b : ℚ) : ℚ :=
  max 0 (1 - g a * (a + 4*b) - g b * (b + 4*a))

/-- The ten charges cover a quintet, with arbitrary nonnegative slopes
attached separately to the five labels, including equal rounded ticks. -/
theorem ten_pair_charge_cover (g : ℚ → ℚ) (hg : ∀ x, 0 ≤ g x)
    {a b c d e : ℚ} (hs : a + b + c + d + e ≤ 0) :
    10 ≤ quintetPairCharge g a b + quintetPairCharge g a c +
      quintetPairCharge g a d + quintetPairCharge g a e +
      quintetPairCharge g b c + quintetPairCharge g b d +
      quintetPairCharge g b e + quintetPairCharge g c d +
      quintetPairCharge g c e + quintetPairCharge g d e := by
  have h := mul_nonpos_of_nonpos_of_nonneg hs
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hg a) (hg b)) (hg c)) (hg d)) (hg e))
  have hc (x y : ℚ) : 1 - g x * (x + 4*y) - g y * (y + 4*x) ≤
      quintetPairCharge g x y := le_max_right _ _
  linarith only [h, hc a b, hc a c, hc a d, hc a e, hc b c, hc b d, hc b e, hc c d, hc c e, hc d e]

def quintetSlope (a : ℚ) : ℚ := min 23 (max 6 (23 - 12 * a)) / 100

theorem quintetSlope_nonneg (a : ℚ) : 0 ≤ quintetSlope a :=
  div_nonneg (le_min (by norm_num) (le_max_of_le_left (by norm_num))) (by norm_num)

/-- All four labels after the least prime participate in the second gate.
The six charges are left unnormalized to include the endpoint of the band. -/
theorem four_label_hinge_cover {a b c d t C : ℚ} (hs : a + b + c + d ≤ 2*t) :
    6 * (C - t) ≤ max 0 (C - a - b) + max 0 (C - a - c) + max 0 (C - a - d) +
      max 0 (C - b - c) + max 0 (C - b - d) + max 0 (C - c - d) := by
  have hc (x y : ℚ) : C - x - y ≤ max 0 (C - x - y) := le_max_right _ _
  linarith only [hs, hc a b, hc a c, hc a d, hc b c, hc b d, hc c d]

/-- The pair-product seam never goes beyond the long-axis budget. -/
theorem quintet_pair_axis_budget {a b c d e : ℚ}
    (hc : 19/50 ≤ c) (hd : 19/50 ≤ d) (he : 19/50 ≤ e)
    (hs : a+b+c+d+e ≤ 2) :
    a+b ≤ 43/50 ∧ 44/125 ≤ 997/1000 - 3*(a+b)/4 := by
  constructor <;> linarith

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
