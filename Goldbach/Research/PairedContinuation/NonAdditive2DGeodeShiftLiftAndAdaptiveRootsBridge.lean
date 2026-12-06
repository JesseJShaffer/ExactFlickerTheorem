module
public import Goldbach.Research.PairedContinuation.UniversalTriangularGeodeBridge
set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonAdditive2DGeodeShiftLiftAndAdaptiveRootsBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.UniversalTriangularGeodeBridge
@[expose] public section

/-!
# `28-M2a2` — Non-Additive 2D Bivariate Geodes, Binomial Shift-Lift & Adaptive Root-Pair Bridge
Pure standalone Lean 4.36 (`Init` core + `28-M2a1` only, `LAW-4` / `LAW-5` clean) promotion of
`CrystalCaverns.NonAdditive2DGeode` (`Run 27` / Pillar 20): all-`Nat × Nat` 2D minorants
(`P3_2D_opt_u4_c2`, `P5_2D_diag_m2`, `P7_2D_diag_m3`), Universal Binomial Shift-Lift (`W7`, `m = 2`
unit denominator), and General Adaptive Root-Pair Geodes (`3.1 / 4.1 / 5.2` family) + bundle.
-/

/-! ## Shared Integer & Combinatorial Helpers -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n => change 0 ≤ Int.ofNat ((n + 1) * (n + 1)); exact Int.natCast_nonneg _
private theorem int_sub_add_sub (x y u v : Int) : (x - u) + (y - v) = (x + y) - (u + v) := by
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm]
private theorem four_mul_le_add_sq_int (x y : Int) : 4 * x * y ≤ (x + y) * (x + y) := by
  have heq : (x - y) * (x - y) + 4 * x * y = (x + y) * (x + y) := by
    have hxy := Int.mul_comm y x
    have hm2 : (-2 : Int) * (x * y) = -(x * y) + -(x * y) := by change (-1 + -1) * (x * y) = _; rw [Int.add_mul, Int.neg_mul, Int.one_mul]
    have hp2 : (2 : Int) * (x * y) = x * y + x * y := by change (1 + 1) * (x * y) = _; rw [Int.add_mul, Int.one_mul]
    have hl : (x - y) * (x - y) = x * x + y * y + (-2) * (x * y) := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, hxy, hm2]; simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm]
    have hr : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by rw [Int.add_mul, Int.mul_add, Int.mul_add, hxy, hp2]; simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
    rw [hl, hr, Int.mul_assoc 4 x y, Int.add_assoc, ← Int.add_mul (-2) 4 (x * y)]; rfl
  have hle := Int.add_le_add_right (int_sq_nonneg (x - y)) (4 * x * y); rwa [Int.zero_add, heq] at hle
private theorem mul_le_add_sq_div_four (a b : Nat) : a * b ≤ (a + b) * (a + b) / 4 := by
  have hi : ((4 * (a * b) : Nat) : Int) ≤ (((a + b) * (a + b) : Nat) : Int) := by
    have h := four_mul_le_add_sq_int (a : Int) (b : Int); rw [Int.mul_assoc] at h
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_add]; exact h
  have h := Nat.div_le_div_right (c := 4) (Int.ofNat_le.mp hi); rwa [Nat.mul_div_cancel_left (a * b) (Nat.succ_pos 3)] at h
private theorem int_mul_le_mul {x1 y1 x2 y2 : Int} (hx1 : 0 ≤ x1) (h1 : x1 ≤ y1) (hx2 : 0 ≤ x2) (h2 : x2 ≤ y2) : x1 * x2 ≤ y1 * y2 :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left h2 hx1) (Int.mul_le_mul_of_nonneg_right h1 (Int.le_trans hx2 h2))
private theorem int_mul_nonpos_lr {x y : Int} (hx : x ≤ 0) (hy : 0 ≤ y) : x * y ≤ 0 := by
  have h := Int.mul_le_mul_of_nonneg_right hx hy; rwa [Int.zero_mul] at h
private theorem int_mul_nonpos_rl {x y : Int} (hx : 0 ≤ x) (hy : y ≤ 0) : x * y ≤ 0 := by
  have h := Int.mul_le_mul_of_nonneg_left hy hx; rwa [Int.mul_zero] at h
private theorem int_mul_nonneg_nn {x y : Int} (hx : x ≤ 0) (hy : y ≤ 0) : 0 ≤ x * y := by
  have h := Int.mul_nonneg (Int.neg_nonneg_of_nonpos hx) (Int.neg_nonneg_of_nonpos hy); rwa [Int.neg_mul_neg] at h
private theorem int_le_of_pos_mul_le {c : Nat} (hc : 0 < c) {x y : Int} (h : (c : Int) * x ≤ (c : Int) * y) : x ≤ y := by
  have h0 : 0 ≤ (c : Int) * (y - x) := by rw [Int.mul_sub]; exact Int.sub_nonneg_of_le h
  cases hd : y - x with
  | ofNat n => exact Int.le_of_sub_nonneg (hd.symm ▸ Int.natCast_nonneg n)
  | negSucc n =>
    rw [hd] at h0; have hlt := Int.mul_lt_mul_of_pos_left (Int.negSucc_lt_zero n) (Int.natCast_pos.mpr hc)
    rw [Int.mul_zero] at hlt; exact False.elim (Int.not_le.mpr hlt h0)

private theorem ite_eq_true' {p : Prop} [d : Decidable p] {α : Type} (h : p) (x y : α) : (if p then x else y) = x := by
  cases d with | isTrue _ => rfl | isFalse hn => exact False.elim (hn h)
private theorem ite_eq_false' {p : Prop} [d : Decidable p] {α : Type} (h : ¬ p) (x y : α) : (if p then x else y) = y := by
  cases d with | isTrue ht => exact False.elim (h ht) | isFalse _ => rfl
private theorem ite_add_succ_zero {α : Type} {a b r' : Nat} (h : a + b = r' + 1) (x y : α) :
    (if a = 0 ∧ b = 0 then x else y) = y :=
  ite_eq_false' (fun hab => by rw [hab.1, hab.2] at h; exact Nat.succ_ne_zero r' h.symm) x y

private theorem chooseNat_fac_step (n k f : Nat) (rhs : Int) (h : (f : Int) * (chooseNat n k : Int) = rhs) :
    (((f * (k + 1) : Nat) : Int)) * (chooseNat n (k + 1) : Int) = rhs * ((n : Int) - (k : Int)) := by
  rw [Int.natCast_mul, Int.mul_assoc, chooseNat_absorb_right_int n k, Int.mul_left_comm, h, Int.mul_comm]
private theorem chooseNat_two_int (n : Nat) : 2 * (chooseNat n 2 : Int) = (n : Int) * ((n : Int) - 1) :=
  chooseNat_fac_step n 1 1 (n : Int) (by rw [Int.natCast_one, Int.one_mul, chooseNat_one])
private theorem chooseNat_three_int (n : Nat) : 6 * (chooseNat n 3 : Int) = (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) :=
  chooseNat_fac_step n 2 2 _ (chooseNat_two_int n)
private theorem chooseNat_five_int (n : Nat) :
    120 * (chooseNat n 5 : Int) = (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) :=
  chooseNat_fac_step n 4 24 _ (chooseNat_fac_step n 3 6 _ (chooseNat_three_int n))
private theorem chooseNat_seven_int (n : Nat) :
    5040 * (chooseNat n 7 : Int) =
      (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) * ((n : Int) - 5) * ((n : Int) - 6) :=
  chooseNat_fac_step n 6 720 _ (chooseNat_fac_step n 5 120 _ (chooseNat_five_int n))

private theorem lin_mul_lin (x a b : Int) : (x + a) * (x + b) = x * x + (a + b) * x + a * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_comm x b]; simp only [Int.add_assoc, Int.add_left_comm]
private theorem quad_mul_lin (x p q c : Int) :
    (x * x + p * x + q) * (x + c) = x * x * x + (p + c) * (x * x) + (p * c + q) * x + q * c := by
  rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
      Int.mul_comm (x * x) c, Int.mul_assoc p x x, Int.mul_assoc p x c, Int.mul_comm x c, ← Int.mul_assoc p c x]
  simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
private theorem quad_mul_quad (x p1 q1 p2 q2 : Int) :
    (x * x + p1 * x + q1) * (x * x + p2 * x + q2) =
      x * x * x * x + (p1 + p2) * (x * x * x) + (p1 * p2 + q1 + q2) * (x * x) + (p1 * q2 + q1 * p2) * x + q1 * q2 := by
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.add_mul p1 p2, Int.add_mul (p1 * p2 + q1) q2, Int.add_mul (p1 * p2) q1, Int.add_mul (p1 * q2)]
  have h1 : x * x * (x * x) = x * x * x * x := (Int.mul_assoc _ _ _).symm
  have h2 : x * x * (p2 * x) = p2 * (x * x * x) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have h4 : p1 * x * (x * x) = p1 * (x * x * x) := by simp only [Int.mul_assoc]
  have h5 : p1 * x * (p2 * x) = p1 * p2 * (x * x) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have h6 : p1 * x * q2 = p1 * q2 * x := by rw [Int.mul_assoc, Int.mul_comm x q2, ← Int.mul_assoc]
  rw [h1, h2, Int.mul_comm (x * x) q2, h4, h5, h6, ← Int.mul_assoc q1 p2 x]; simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
private theorem scale_monic_cubic (s x b c d : Int) :
    s * (x * x * x + b * (x * x) + c * x + d) = s * (x * x * x) + (s * b) * (x * x) + (s * c) * x + s * d := by
  simp only [Int.mul_add, ← Int.mul_assoc]
private theorem scale_monic_quartic (s x b c d e : Int) :
    s * (x * x * x * x + b * (x * x * x) + c * (x * x) + d * x + e) =
      s * (x * x * x * x) + (s * b) * (x * x * x) + (s * c) * (x * x) + (s * d) * x + s * e := by
  simp only [Int.mul_add, ← Int.mul_assoc]
private theorem sub_add_cancel_right' (a b d : Int) : (a + d) - (b + d) = a - b := by
  rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc a d, Int.add_left_comm d (-b), Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg]
private theorem sub_add_sub_pair (a1 b1 a2 b2 : Int) : (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) := by
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm]
private theorem int_cubic_sub (x a1 b1 c1 a2 b2 c2 d : Int) :
    (a1 * (x * x * x) + b1 * (x * x) + c1 * x + d) - (a2 * (x * x * x) + b2 * (x * x) + c2 * x + d) =
    x * ((a1 - a2) * x * x + (b1 - b2) * x + (c1 - c2)) := by
  rw [sub_add_cancel_right', sub_add_sub_pair, sub_add_sub_pair, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_comm x c1, Int.mul_comm x c2]
  have h3 : a1 * (x * x * x) - a2 * (x * x * x) = x * ((a1 - a2) * x * x) := by rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]; simp only [Int.mul_assoc, Int.mul_left_comm]
  have h2 : b1 * (x * x) - b2 * (x * x) = x * ((b1 - b2) * x) := by rw [Int.sub_mul, Int.mul_sub]; simp only [Int.mul_left_comm]
  rw [h3, h2]
private theorem int_quartic_sub (x a1 b1 c1 d1 a2 b2 c2 d2 e : Int) :
    (a1 * (x * x * x * x) + b1 * (x * x * x) + c1 * (x * x) + d1 * x + e) -
    (a2 * (x * x * x * x) + b2 * (x * x * x) + c2 * (x * x) + d2 * x + e) =
    x * ((a1 - a2) * x * x * x + (b1 - b2) * x * x + (c1 - c2) * x + (d1 - d2)) := by
  rw [sub_add_cancel_right', sub_add_sub_pair, sub_add_sub_pair, sub_add_sub_pair, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_comm x d1, Int.mul_comm x d2]
  have h4 : a1 * (x * x * x * x) - a2 * (x * x * x * x) = x * ((a1 - a2) * x * x * x) := by rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_sub]; simp only [Int.mul_assoc, Int.mul_left_comm]
  have h3 : b1 * (x * x * x) - b2 * (x * x * x) = x * ((b1 - b2) * x * x) := by rw [Int.sub_mul, Int.sub_mul, Int.mul_sub]; simp only [Int.mul_assoc, Int.mul_left_comm]
  have h2 : c1 * (x * x) - c2 * (x * x) = x * ((c1 - c2) * x) := by rw [Int.sub_mul, Int.mul_sub]; simp only [Int.mul_left_comm]
  rw [h4, h3, h2]

private theorem shifted_four_mul (a b c : Nat) (ha : c ≤ a) (hb : c ≤ b) :
    0 ≤ 4 * ((a : Int) - (c : Int)) * ((b : Int) - (c : Int)) ∧
    4 * ((a : Int) - (c : Int)) * ((b : Int) - (c : Int)) ≤
      (((a + b : Nat) : Int) - ((c + c : Nat) : Int)) * (((a + b : Nat) : Int) - ((c + c : Nat) : Int)) := by
  have hnn : 0 ≤ 4 * ((a : Int) - (c : Int)) * ((b : Int) - (c : Int)) := by
    rw [← Int.natCast_sub ha, ← Int.natCast_sub hb]; exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg 4) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have hsum : ((a : Int) - (c : Int)) + ((b : Int) - (c : Int)) = ((a + b : Nat) : Int) - ((c + c : Nat) : Int) := by rw [int_sub_add_sub, ← Int.natCast_add, ← Int.natCast_add]
  exact ⟨hnn, hsum ▸ four_mul_le_add_sq_int _ _⟩

private theorem choose2_prod_bound (a b : Nat) :
    64 * ((chooseNat a 2 : Int) * (chooseNat b 2 : Int)) ≤
      ((a + b : Nat) : Int) * ((a + b : Nat) : Int) * ((((a + b : Nat) : Int) - 2) * (((a + b : Nat) : Int) - 2)) := by
  match a, b with
  | 0, _ | 1, _ | _, 0 | _, 1 => simp only [chooseNat, Nat.add_zero, Int.natCast_zero, Int.zero_mul, Int.mul_zero]; exact Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  | a' + 2, b' + 2 =>
    let A : Int := ((a' + 2 : Nat) : Int); let B : Int := ((b' + 2 : Nat) : Int); let R : Int := ((a' + 2 + (b' + 2) : Nat) : Int)
    have s0 := shifted_four_mul (a' + 2) (b' + 2) 0 (Nat.zero_le _) (Nat.zero_le _)
    have s1 := shifted_four_mul (a' + 2) (b' + 2) 1 (Nat.le_trans (Nat.le_add_right 1 1) (Nat.le_add_left 2 a')) (Nat.le_trans (Nat.le_add_right 1 1) (Nat.le_add_left 2 b'))
    simp only [Nat.add_zero, Int.natCast_zero, Int.sub_zero] at s0
    have hm : 4 * A * B * (4 * (A - 1) * (B - 1)) ≤ R * R * ((R - 2) * (R - 2)) := int_mul_le_mul s0.1 s0.2 s1.1 s1.2
    have h64 : (4 : Int) * 4 * (2 * 2) = 64 := rfl
    have hrew : 64 * ((chooseNat (a' + 2) 2 : Int) * (chooseNat (b' + 2) 2 : Int)) = 4 * A * B * (4 * (A - 1) * (B - 1)) := by
      calc _ = ((4 : Int) * 4) * ((2 * (chooseNat (a' + 2) 2 : Int)) * (2 * (chooseNat (b' + 2) 2 : Int))) := by rw [← h64]; simp only [Int.mul_assoc, Int.mul_left_comm]
        _ = _ := by rw [chooseNat_two_int, chooseNat_two_int]; simp only [Int.mul_assoc, Int.mul_left_comm]; rfl
    rwa [← hrew] at hm

private theorem choose3_prod_bound (a b : Nat) :
    2304 * ((chooseNat a 3 : Int) * (chooseNat b 3 : Int)) ≤
      ((a + b : Nat) : Int) * ((a + b : Nat) : Int) * ((((a + b : Nat) : Int) - 2) * (((a + b : Nat) : Int) - 2)) *
        ((((a + b : Nat) : Int) - 4) * (((a + b : Nat) : Int) - 4)) := by
  match a, b with
  | 0, _ | 1, _ | 2, _ | _, 0 | _, 1 | _, 2 => simp only [chooseNat, Nat.add_zero, Int.natCast_zero, Int.zero_mul, Int.mul_zero]; exact Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)) (int_sq_nonneg _)
  | a' + 3, b' + 3 =>
    let A : Int := ((a' + 3 : Nat) : Int); let B : Int := ((b' + 3 : Nat) : Int); let R : Int := ((a' + 3 + (b' + 3) : Nat) : Int)
    have s0 := shifted_four_mul (a' + 3) (b' + 3) 0 (Nat.zero_le _) (Nat.zero_le _)
    have s1 := shifted_four_mul (a' + 3) (b' + 3) 1 (Nat.le_trans (Nat.le_add_right 1 2) (Nat.le_add_left 3 a')) (Nat.le_trans (Nat.le_add_right 1 2) (Nat.le_add_left 3 b'))
    have s2 := shifted_four_mul (a' + 3) (b' + 3) 2 (Nat.le_trans (Nat.le_add_right 2 1) (Nat.le_add_left 3 a')) (Nat.le_trans (Nat.le_add_right 2 1) (Nat.le_add_left 3 b'))
    simp only [Nat.add_zero, Int.natCast_zero, Int.sub_zero] at s0
    have hm : 4 * A * B * (4 * (A - 1) * (B - 1)) * (4 * (A - 2) * (B - 2)) ≤ R * R * ((R - 2) * (R - 2)) * ((R - 4) * (R - 4)) :=
      int_mul_le_mul (Int.mul_nonneg s0.1 s1.1) (int_mul_le_mul s0.1 s0.2 s1.1 s1.2) s2.1 s2.2
    have h2304 : (4 : Int) * 4 * 4 * (6 * 6) = 2304 := rfl
    have hrew : 2304 * ((chooseNat (a' + 3) 3 : Int) * (chooseNat (b' + 3) 3 : Int)) = 4 * A * B * (4 * (A - 1) * (B - 1)) * (4 * (A - 2) * (B - 2)) := by
      calc _ = ((4 : Int) * 4 * 4) * ((6 * (chooseNat (a' + 3) 3 : Int)) * (6 * (chooseNat (b' + 3) 3 : Int))) := by rw [← h2304]; simp only [Int.mul_assoc, Int.mul_left_comm]
        _ = _ := by rw [chooseNat_three_int, chooseNat_three_int]; simp only [Int.mul_assoc, Int.mul_left_comm]; rfl
    rwa [← hrew] at hm

/-! ## Part 1 — Exact All-`Nat × Nat` Non-Additive 2D Bivariate Geode Minorants -/

/-- Exact Bonferroni alternating base `G_{d,bonf}(r) = ∑_{k=0}^d (-1)^k C(r, k)`. -/
def bonfGeodeZ (d r : Nat) : Int := sumRange (fun k => altSign k * (chooseNat r k : Int)) (d + 1)
theorem bonfGeodeZ_zero (d : Nat) : bonfGeodeZ d 0 = 1 := by
  induction d with | zero => rfl | succ d ih => unfold bonfGeodeZ at ih ⊢; rw [sumRange, ih, chooseNat]; change 1 + altSign (d + 1) * 0 = 1; rw [Int.mul_zero, Int.add_zero]
theorem bonfGeodeZ_succ (d r' : Nat) : bonfGeodeZ d (r' + 1) = altSign d * (chooseNat r' d : Int) := sumRange_altSign_choose_succ r' d

/-- Unnormalized `P3_2D_opt_u4_c2` 2D bivariate Geode (`2 * P_3^{(2D,opt)}`). -/
def p3_2d_opt_raw (a b : Nat) : Int :=
  (4 - ((a + b : Nat) : Int)) * ((1 - ((a + b : Nat) : Int)) * (5 - ((a + b : Nat) : Int)) + 2 * (a : Int) * (b : Int))

theorem p3_2d_opt_raw_le_indicator (a b : Nat) : p3_2d_opt_raw a b ≤ if a = 0 ∧ b = 0 then 20 else 0 := by
  have h2ab : 2 * (a : Int) * (b : Int) ≤ 2 * (((a + b) * (a + b) / 4 : Nat) : Int) := by
    rw [Int.mul_assoc, ← Int.natCast_mul]; exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (mul_le_add_sq_div_four a b)) (Int.natCast_nonneg 2)
  unfold p3_2d_opt_raw
  match hR : a + b with
  | 0 => have h0 := Nat.add_eq_zero_iff.mp hR; rw [h0.1, h0.2]; exact Int.le_refl 20
  | 1 => rw [ite_add_succ_zero hR]; rw [hR] at h2ab; change 3 * (0 + 2 * (a : Int) * (b : Int)) ≤ 0; rw [Int.zero_add]; exact int_mul_nonpos_rl (Int.natCast_nonneg 3) h2ab
  | 2 => rw [ite_add_succ_zero hR]; rw [hR] at h2ab; exact int_mul_nonpos_rl (Int.natCast_nonneg 2) (Int.le_trans (Int.add_le_add_left h2ab (-3)) (Int.le_of_lt (Int.negSucc_lt_zero 0)))
  | 3 =>
    rw [ite_add_succ_zero hR]; rw [hR] at h2ab
    have hs : (1 - ((3 : Nat) : Int)) * (5 - ((3 : Nat) : Int)) + 2 * (a : Int) * (b : Int) ≤ 0 := by change -4 + 2 * (a : Int) * (b : Int) ≤ -4 + 4; exact Int.add_le_add_left h2ab (-4)
    exact int_mul_nonpos_rl (Int.natCast_nonneg 1) hs
  | 4 => rw [ite_add_succ_zero hR]; change 0 * _ ≤ 0; rw [Int.zero_mul]; exact Int.le_refl 0
  | k + 5 =>
    rw [ite_add_succ_zero hR]
    have h4 : (4 : Int) - ((k + 5 : Nat) : Int) ≤ 0 := Int.sub_nonpos_of_le (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_add_right 4 1) (Nat.le_add_left 5 k)))
    have h1 : (1 : Int) - ((k + 5 : Nat) : Int) ≤ 0 := Int.sub_nonpos_of_le (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_add_right 1 4) (Nat.le_add_left 5 k)))
    have h5 : (5 : Int) - ((k + 5 : Nat) : Int) ≤ 0 := Int.sub_nonpos_of_le (Int.ofNat_le.mpr (Nat.le_add_left 5 k))
    exact int_mul_nonpos_lr h4 (Int.add_nonneg (int_mul_nonneg_nn h1 h5) (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg 2) (Int.natCast_nonneg a)) (Int.natCast_nonneg b)))

private theorem diag_le_indicator_core (d C m : Nat) (hodd : altSign d = -1) (hm0 : chooseNat 0 m = 0)
    (hmain : ∀ a b k : Nat, a + b = k + d + 1 → (chooseNat a m : Int) * (chooseNat b m : Int) * (((k + d + 1 : Nat) : Int) - (d : Int)) ≤ (C : Int) * (chooseNat (k + d) d : Int))
    (a b : Nat) : (C : Int) * bonfGeodeZ d (a + b) + (chooseNat a m : Int) * (chooseNat b m : Int) * (((a + b : Nat) : Int) - (d : Int)) ≤ if a = 0 ∧ b = 0 then (C : Int) else 0 := by
  match hR : a + b with
  | 0 =>
    have h0 := Nat.add_eq_zero_iff.mp hR; rw [h0.1, h0.2, ite_eq_true' ⟨rfl, rfl⟩, bonfGeodeZ_zero, hm0]
    simp only [Int.natCast_zero, Int.mul_one, Int.zero_mul, Int.add_zero]; exact Int.le_refl _
  | r' + 1 =>
    rw [ite_add_succ_zero hR, bonfGeodeZ_succ d r', hodd, Int.neg_mul, Int.one_mul, Int.mul_neg]
    cases Nat.lt_or_ge r' d with
    | inl hlt =>
      have ht1 := Int.neg_nonpos_of_nonneg (Int.mul_nonneg (Int.natCast_nonneg C) (Int.natCast_nonneg (chooseNat r' d)))
      exact Int.le_trans (Int.add_le_add ht1 (int_mul_nonpos_rl (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.sub_nonpos_of_le (Int.ofNat_le.mpr hlt)))) (Int.le_refl 0)
    | inr hge =>
      have hrk : r' = (r' - d) + d := (Nat.sub_add_cancel hge).symm; generalize r' - d = k at hrk; subst hrk
      rw [Int.add_comm, ← Int.sub_eq_add_neg]; exact Int.sub_nonpos_of_le (hmain a b k hR)

/-- Degree-5 non-additive 2D diagonal Geode `P5_2D_diag_m2`. -/
def p5_2d_diag_m2 (a b : Nat) : Int :=
  9 * bonfGeodeZ 5 (a + b) + (chooseNat a 2 : Int) * (chooseNat b 2 : Int) * (((a + b : Nat) : Int) - 5)
theorem p5_2d_diag_m2_zero : p5_2d_diag_m2 0 0 = 9 := rfl
theorem p5_2d_diag_m2_diag33_eq_zero : p5_2d_diag_m2 3 3 = 0 := rfl

theorem p5_2d_poly_identity (k : Nat) :
    24 * (((k + 6 : Nat) : Int) - 1) * (((k + 6 : Nat) : Int) - 3) * (((k + 6 : Nat) : Int) - 4) -
      5 * (((k + 6 : Nat) : Int) * ((k + 6 : Nat) : Int)) * (((k + 6 : Nat) : Int) - 2) =
      (k : Int) * (19 * (k : Int) * (k : Int) + 160 * (k : Int) + 324) := by
  let x : Int := (k : Int); simp only [Int.natCast_add, Int.add_sub_assoc]
  change 24 * (x + 5) * (x + 3) * (x + 2) - 5 * ((x + 6) * (x + 6)) * (x + 4) = x * (19 * x * x + 160 * x + 324)
  rw [Int.mul_assoc 24 (x + 5), Int.mul_assoc 24 ((x + 5) * (x + 3)), lin_mul_lin x 5 3, quad_mul_lin x (5 + 3) (5 * 3) 2,
      scale_monic_cubic 24 x, Int.mul_assoc 5 ((x + 6) * (x + 6)), lin_mul_lin x 6 6, quad_mul_lin x (6 + 6) (6 * 6) 4, scale_monic_cubic 5 x]
  change (24 * (x * x * x) + 240 * (x * x) + 744 * x + 720) - (5 * (x * x * x) + 80 * (x * x) + 420 * x + 720) = _; rw [int_cubic_sub]; rfl

theorem p5_2d_diag_m2_le_indicator (a b : Nat) : p5_2d_diag_m2 a b ≤ if a = 0 ∧ b = 0 then 9 else 0 := by
  refine diag_le_indicator_core 5 9 2 rfl rfl (fun a b k hR => ?_) a b
  apply int_le_of_pos_mul_le (c := 320) (Nat.succ_pos 319)
  let R : Int := ((k + 6 : Nat) : Int)
  have h64 : 64 * ((chooseNat a 2 : Int) * (chooseNat b 2 : Int)) ≤ R * R * ((R - 2) * (R - 2)) := by simpa only [hR, R] using choose2_prod_bound a b
  have hR2 : 0 ≤ R - 2 := by simp only [R, Int.natCast_add, Int.add_sub_assoc]; exact Int.add_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg 4)
  have hR5 : 0 ≤ R - 5 := by simp only [R, Int.natCast_add, Int.add_sub_assoc]; exact Int.add_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg 1)
  have hlhs : 320 * ((chooseNat a 2 : Int) * (chooseNat b 2 : Int) * (R - 5)) ≤ 5 * (R * R) * (R - 2) * ((R - 2) * (R - 5)) := by
    have hs := Int.mul_le_mul_of_nonneg_right h64 (Int.mul_nonneg (Int.natCast_nonneg 5) hR5)
    have h320 : (64 : Int) * (5 : Nat) = 320 := rfl
    have h1 : 64 * ((chooseNat a 2 : Int) * (chooseNat b 2 : Int)) * ((5 : Nat) * (R - 5)) = 320 * ((chooseNat a 2 : Int) * (chooseNat b 2 : Int) * (R - 5)) := by simp only [← h320, Int.mul_assoc, Int.mul_left_comm]
    have h2 : R * R * ((R - 2) * (R - 2)) * ((5 : Nat) * (R - 5)) = 5 * (R * R) * (R - 2) * ((R - 2) * (R - 5)) := by change R * R * ((R - 2) * (R - 2)) * (5 * (R - 5)) = _; simp only [Int.mul_assoc, Int.mul_left_comm]
    rwa [h1, h2] at hs
  have hrhs : 320 * (9 * (chooseNat (k + 5) 5 : Int)) = 24 * (R - 1) * (R - 3) * (R - 4) * ((R - 2) * (R - 5)) := by
    have h2880 : (320 : Int) * 9 = 24 * 120 := rfl; rw [← Int.mul_assoc, h2880, Int.mul_assoc, chooseNat_five_int (k + 5)]; simp only [R, Int.natCast_add, Int.add_sub_assoc]
    change 24 * (((k : Int) + 5) * ((k : Int) + 4) * ((k : Int) + 3) * ((k : Int) + 2) * ((k : Int) + 1)) = 24 * ((k : Int) + 5) * ((k : Int) + 3) * ((k : Int) + 2) * (((k : Int) + 4) * ((k : Int) + 1)); simp only [Int.mul_assoc, Int.mul_left_comm]
  have hpoly : 5 * (R * R) * (R - 2) ≤ 24 * (R - 1) * (R - 3) * (R - 4) := by
    apply Int.le_of_sub_nonneg; rw [p5_2d_poly_identity k]; have hk : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
    exact Int.mul_nonneg hk (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg 19) hk) hk) (Int.mul_nonneg (Int.natCast_nonneg 160) hk)) (Int.natCast_nonneg 324))
  exact Int.le_trans hlhs (hrhs.symm ▸ Int.mul_le_mul_of_nonneg_right hpoly (Int.mul_nonneg hR2 hR5))

/-- Degree-7 non-additive 2D diagonal Geode `P7_2D_diag_m3`. -/
def p7_2d_diag_m3 (a b : Nat) : Int :=
  16 * bonfGeodeZ 7 (a + b) + (chooseNat a 3 : Int) * (chooseNat b 3 : Int) * (((a + b : Nat) : Int) - 7)
theorem p7_2d_diag_m3_zero : p7_2d_diag_m3 0 0 = 16 := rfl
theorem p7_2d_diag_m3_diag44_eq_zero : p7_2d_diag_m3 4 4 = 0 := rfl

theorem p7_2d_poly_identity (k : Nat) :
    256 * (((k + 8 : Nat) : Int) - 1) * (((k + 8 : Nat) : Int) - 3) * (((k + 8 : Nat) : Int) - 5) * (((k + 8 : Nat) : Int) - 6) -
    35 * (((k + 8 : Nat) : Int) * ((k + 8 : Nat) : Int)) * (((k + 8 : Nat) : Int) - 2) * (((k + 8 : Nat) : Int) - 4) =
    (k : Int) * (221 * (k : Int) * (k : Int) * (k : Int) + 3442 * (k : Int) * (k : Int) + 17176 * (k : Int) + 27392) := by
  let x : Int := (k : Int); simp only [Int.natCast_add, Int.add_sub_assoc]
  change 256 * (x + 7) * (x + 5) * (x + 3) * (x + 2) - 35 * ((x + 8) * (x + 8)) * (x + 6) * (x + 4) = x * (221 * x * x * x + 3442 * x * x + 17176 * x + 27392)
  have hL : 256 * (x + 7) * (x + 5) * (x + 3) * (x + 2) = 256 * (((x + 7) * (x + 2)) * ((x + 5) * (x + 3))) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hR : 35 * ((x + 8) * (x + 8)) * (x + 6) * (x + 4) = 35 * (((x + 8) * (x + 8)) * ((x + 6) * (x + 4))) := by simp only [Int.mul_assoc]
  rw [hL, hR, lin_mul_lin x 7 2, lin_mul_lin x 5 3, quad_mul_quad x, scale_monic_quartic 256 x, lin_mul_lin x 8 8, lin_mul_lin x 6 4, quad_mul_quad x, scale_monic_quartic 35 x]
  change (256 * (x * x * x * x) + 4352 * (x * x * x) + 25856 * (x * x) + 63232 * x + 53760) - (35 * (x * x * x * x) + 910 * (x * x * x) + 8680 * (x * x) + 35840 * x + 53760) = _; rw [int_quartic_sub]; rfl

theorem p7_2d_diag_m3_le_indicator (a b : Nat) : p7_2d_diag_m3 a b ≤ if a = 0 ∧ b = 0 then 16 else 0 := by
  refine diag_le_indicator_core 7 16 3 rfl rfl (fun a b k hR => ?_) a b
  apply int_le_of_pos_mul_le (c := 80640) (Nat.succ_pos 80639)
  let R : Int := ((k + 8 : Nat) : Int)
  have h2304 : 2304 * ((chooseNat a 3 : Int) * (chooseNat b 3 : Int)) ≤ R * R * ((R - 2) * (R - 2)) * ((R - 4) * (R - 4)) := by simpa only [hR, R] using choose3_prod_bound a b
  have hR2 : 0 ≤ R - 2 := by simp only [R, Int.natCast_add, Int.add_sub_assoc]; exact Int.add_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg 6)
  have hR4 : 0 ≤ R - 4 := by simp only [R, Int.natCast_add, Int.add_sub_assoc]; exact Int.add_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg 4)
  have hR7 : 0 ≤ R - 7 := by simp only [R, Int.natCast_add, Int.add_sub_assoc]; exact Int.add_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg 1)
  have hlhs : 80640 * ((chooseNat a 3 : Int) * (chooseNat b 3 : Int) * (R - 7)) ≤ 35 * (R * R) * (R - 2) * (R - 4) * ((R - 2) * (R - 4) * (R - 7)) := by
    have hs := Int.mul_le_mul_of_nonneg_right h2304 (Int.mul_nonneg (Int.natCast_nonneg 35) hR7)
    have h80640 : (2304 : Int) * (35 : Nat) = 80640 := rfl
    have h1 : 2304 * ((chooseNat a 3 : Int) * (chooseNat b 3 : Int)) * ((35 : Nat) * (R - 7)) = 80640 * ((chooseNat a 3 : Int) * (chooseNat b 3 : Int) * (R - 7)) := by simp only [← h80640, Int.mul_assoc, Int.mul_left_comm]
    have h2 : R * R * ((R - 2) * (R - 2)) * ((R - 4) * (R - 4)) * ((35 : Nat) * (R - 7)) = 35 * (R * R) * (R - 2) * (R - 4) * ((R - 2) * (R - 4) * (R - 7)) := by change R * R * ((R - 2) * (R - 2)) * ((R - 4) * (R - 4)) * (35 * (R - 7)) = _; simp only [Int.mul_assoc, Int.mul_left_comm]
    rwa [h1, h2] at hs
  have hrhs : 80640 * (16 * (chooseNat (k + 7) 7 : Int)) = 256 * (R - 1) * (R - 3) * (R - 5) * (R - 6) * ((R - 2) * (R - 4) * (R - 7)) := by
    have h1290240 : (80640 : Int) * 16 = 256 * 5040 := rfl; rw [← Int.mul_assoc, h1290240, Int.mul_assoc, chooseNat_seven_int (k + 7)]; simp only [R, Int.natCast_add, Int.add_sub_assoc]
    change 256 * (((k : Int) + 7) * ((k : Int) + 6) * ((k : Int) + 5) * ((k : Int) + 4) * ((k : Int) + 3) * ((k : Int) + 2) * ((k : Int) + 1)) = 256 * ((k : Int) + 7) * ((k : Int) + 5) * ((k : Int) + 3) * ((k : Int) + 2) * (((k : Int) + 6) * ((k : Int) + 4) * ((k : Int) + 1)); simp only [Int.mul_assoc, Int.mul_left_comm]
  have hpoly : 35 * (R * R) * (R - 2) * (R - 4) ≤ 256 * (R - 1) * (R - 3) * (R - 5) * (R - 6) := by
    apply Int.le_of_sub_nonneg; rw [p7_2d_poly_identity k]; have hk : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
    exact Int.mul_nonneg hk (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg 221) hk) hk) hk) (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg 3442) hk) hk)) (Int.mul_nonneg (Int.natCast_nonneg 17176) hk)) (Int.natCast_nonneg 27392))
  exact Int.le_trans hlhs (hrhs.symm ▸ Int.mul_le_mul_of_nonneg_right hpoly (Int.mul_nonneg (Int.mul_nonneg hR2 hR4) hR7))

/-! ## Part 2 — Universal Binomial Shift-Lift Species Theorem (`W7`) -/

private theorem chooseNat_eq_zero_of_lt (r m : Nat) (h : r < m) : chooseNat r m = 0 := by
  induction r generalizing m with
  | zero => cases m with | zero => exact False.elim (Nat.lt_irrefl 0 h) | succ _ => rfl
  | succ r ih => cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ m' => change chooseNat r m' + chooseNat r (m' + 1) = 0; have hlt := Nat.lt_of_succ_lt_succ h; rw [ih m' hlt, ih (m' + 1) (Nat.lt_succ_of_lt hlt)]
private theorem chooseNat_self (m : Nat) : chooseNat m m = 1 := by
  induction m with | zero => rfl | succ m ih => change chooseNat m m + chooseNat m (m + 1) = 1; rw [ih, chooseNat_eq_zero_of_lt m (m + 1) (Nat.lt_succ_self m)]
private theorem chooseNat_succ_two_eq_triNum (n : Nat) : chooseNat (n + 1) 2 = triNum n := by
  induction n with | zero => rfl | succ n ih => change chooseNat (n + 1) 1 + chooseNat (n + 1) 2 = triNum (n + 1); rw [chooseNat_one, ih, Nat.add_comm, triNum_succ]

/-- Binomial Shift-Lift species polynomial `G_{m,d}(r) = C(r, m) * G_{d - m}(r - m)`. -/
def speciesShiftLiftGeodeZ (m d r : Nat) : Int := (chooseNat r m : Int) * triangularGeodeZ (d - m) (r - m)
theorem speciesShiftLiftGeodeZ_lt (m d r : Nat) (h : r < m) : speciesShiftLiftGeodeZ m d r = 0 := by
  unfold speciesShiftLiftGeodeZ; rw [chooseNat_eq_zero_of_lt r m h]; exact Int.zero_mul _
theorem speciesShiftLiftGeodeZ_eq (m d : Nat) (hd : m + 2 ≤ d) : speciesShiftLiftGeodeZ m d m = (triNum (d - m) : Int) := by
  unfold speciesShiftLiftGeodeZ; rw [chooseNat_self m, Nat.sub_self m, triangularGeodeZ_zero (d - m) (Nat.le_sub_of_add_le (Nat.add_comm m 2 ▸ hd))]; exact Int.one_mul _
theorem speciesShiftLiftGeodeZ_odd_le_indicator (m d r : Nat) (hd : m + 2 ≤ d) (hodd : (d - m) % 2 = 1) :
    speciesShiftLiftGeodeZ m d r ≤ if r = m then (triNum (d - m) : Int) else 0 := by
  have h2 : 2 ≤ d - m := Nat.le_sub_of_add_le (Nat.add_comm m 2 ▸ hd)
  cases Nat.lt_trichotomy r m with
  | inl hlt => rw [speciesShiftLiftGeodeZ_lt m d r hlt, ite_eq_false' (Nat.ne_of_lt hlt)]; exact Int.le_refl 0
  | inr hge => cases hge with
    | inl heq => subst heq; rw [speciesShiftLiftGeodeZ_eq r d hd, ite_eq_true' rfl]; exact Int.le_refl _
    | inr hgt => rw [ite_eq_false' (Nat.ne_of_gt hgt)]; have htri := triangularGeodeZ_odd_le_indicator (d - m) h2 hodd (r - m); rw [ite_eq_false' (Nat.ne_of_gt (Nat.sub_pos_of_lt hgt))] at htri; exact int_mul_nonpos_rl (Int.natCast_nonneg _) htri
theorem speciesShiftLiftGeodeZ_even_ge_indicator (m d r : Nat) (hd : m + 2 ≤ d) (heven : (d - m) % 2 = 0) :
    (if r = m then (triNum (d - m) : Int) else 0) ≤ speciesShiftLiftGeodeZ m d r := by
  have h2 : 2 ≤ d - m := Nat.le_sub_of_add_le (Nat.add_comm m 2 ▸ hd)
  cases Nat.lt_trichotomy r m with
  | inl hlt => rw [speciesShiftLiftGeodeZ_lt m d r hlt, ite_eq_false' (Nat.ne_of_lt hlt)]; exact Int.le_refl 0
  | inr hge => cases hge with
    | inl heq => subst heq; rw [speciesShiftLiftGeodeZ_eq r d hd, ite_eq_true' rfl]; exact Int.le_refl _
    | inr hgt => rw [ite_eq_false' (Nat.ne_of_gt hgt)]; have htri := triangularGeodeZ_even_ge_indicator (d - m) h2 heven (r - m); rw [ite_eq_false' (Nat.ne_of_gt (Nat.sub_pos_of_lt hgt))] at htri; exact Int.mul_nonneg (Int.natCast_nonneg _) htri
theorem m2_unit_denominator_miracle (d : Nat) (hd : 4 ≤ d) : chooseNat (d - 1) 2 = triNum (d - 2) := by
  have hsub : d - 1 = (d - 2) + 1 := by
    have heq : d = (d - 2) + 2 := (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right 2 2) hd)).symm
    conv => lhs; rw [heq]
    exact Nat.add_sub_assoc (Nat.le_add_right 1 1) (d - 2)
  rw [hsub, chooseNat_succ_two_eq_triNum]
theorem m2_unit_denominator_dvd (d : Nat) (hd : 4 ≤ d) : triNum (d - 2) ∣ chooseNat (d - 1) 2 := by
  rw [m2_unit_denominator_miracle d hd]; exact Nat.dvd_refl _

/-! ## Part 3 — General Adaptive Root-Pair Geode Theorem (`W7` Family) & `28-M2a2` Bundle -/

/-- Product of an integer list. -/
def prodListZ : List Int → Int | [] => 1 | x :: xs => x * prodListZ xs
/-- Adaptive root-pair product `∏_{a ∈ as} (r - a)(r - a - 1)`. -/
def adaptiveRootProdZ (as : List Int) (r : Int) : Int := prodListZ (as.map (fun a => (r - a) * (r - a - 1)))
/-- General odd-degree adaptive root-pair Geode `-(r - 1) ∏_{a ∈ as} (r - a)(r - a - 1)`. -/
def adaptiveGeodeZ (as : List Int) (r : Int) : Int := -(r - 1) * adaptiveRootProdZ as r

theorem consec_pair_prod_nonneg (a r : Int) : 0 ≤ (r - a) * (r - a - 1) := by
  cases h : r - a with
  | ofNat n => cases n with
    | zero => exact Int.le_refl 0
    | succ n' => have hs : Int.ofNat (n' + 1) - 1 = Int.ofNat n' := by change ((n' + 1 : Nat) : Int) - 1 = (n' : Int); rw [Int.natCast_succ, Int.add_sub_cancel]
                 rw [hs]; exact Int.mul_nonneg (Int.natCast_nonneg (n' + 1)) (Int.natCast_nonneg n')
  | negSucc n => change 0 ≤ Int.ofNat ((n + 1) * (n + 2)); exact Int.natCast_nonneg _
theorem adaptiveRootProdZ_nonneg (as : List Int) (r : Int) : 0 ≤ adaptiveRootProdZ as r := by
  induction as with
  | nil => exact Int.natCast_nonneg 1
  | cons a as ih => unfold adaptiveRootProdZ at ih ⊢; simp only [List.map_cons, prodListZ]; exact Int.mul_nonneg (consec_pair_prod_nonneg a r) ih
theorem adaptiveGeodeZ_le_zero_of_ge_one (as : List Int) (r : Int) (hr : 1 ≤ r) : adaptiveGeodeZ as r ≤ 0 :=
  int_mul_nonpos_lr (Int.neg_nonpos_of_nonneg (Int.sub_nonneg_of_le hr)) (adaptiveRootProdZ_nonneg as r)
theorem adaptiveGeodeZ_zero_eq (as : List Int) : adaptiveGeodeZ as 0 = prodListZ (as.map (fun a => a * (a + 1))) := by
  unfold adaptiveGeodeZ adaptiveRootProdZ; change 1 * prodListZ (as.map (fun a => (0 - a) * (0 - a - 1))) = _; rw [Int.one_mul]
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, prodListZ, ih]; have hf : (0 - a) * (0 - a - 1) = a * (a + 1) := by rw [Int.zero_sub, Int.sub_eq_add_neg, ← Int.neg_add, Int.neg_mul_neg]
                    rw [hf]
theorem adaptiveGeodeZ_zero_pos (as : List Int) (hge : ∀ a ∈ as, (2 : Int) ≤ a) : 0 < adaptiveGeodeZ as 0 := by
  rw [adaptiveGeodeZ_zero_eq]
  induction as with
  | nil => exact Int.natCast_pos.mpr (Nat.succ_pos 0)
  | cons a as ih =>
    simp only [List.map_cons, prodListZ]; have ha0 : (0 : Int) < a := Int.lt_of_lt_of_le (Int.natCast_pos.mpr (Nat.succ_pos 1)) (hge a List.mem_cons_self)
    exact Int.mul_pos (Int.mul_pos ha0 (Int.add_pos ha0 (Int.natCast_pos.mpr (Nat.succ_pos 0)))) (ih (fun x hx => hge x (List.mem_cons_of_mem a hx)))
theorem adaptiveGeodeZ_le_indicator (as : List Int) (r : Nat) :
    adaptiveGeodeZ as (r : Int) ≤ if r = 0 then adaptiveGeodeZ as 0 else 0 := by
  cases r with | zero => exact Int.le_refl _ | succ r' => rw [ite_eq_false' (Nat.succ_ne_zero r')]; exact adaptiveGeodeZ_le_zero_of_ge_one as ((r' + 1 : Nat) : Int) (Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le r')))

private theorem sumList_map_le' {α : Type} (f g : α → Int) (h : ∀ a, f a ≤ g a) : ∀ xs : List α, sumList (xs.map f) ≤ sumList (xs.map g)
  | [] => Int.le_refl 0 | x :: xs => Int.add_le_add (h x) (sumList_map_le' f g h xs)
private theorem sumList_indicator_eq' (c : Int) (xs : List Nat) : sumList (xs.map (fun r => if r = 0 then c else 0)) = c * (survivorCount xs : Int) := by
  induction xs with
  | nil => change (0 : Int) = c * 0; rw [Int.mul_zero]
  | cons r rs ih =>
    simp only [List.map_cons, sumList, survivorCount, ih, Int.natCast_add]
    cases r with
    | zero => change c + c * (survivorCount rs : Int) = c * (1 + (survivorCount rs : Int)); rw [Int.mul_add, Int.mul_one]
    | succ r' => rw [ite_eq_false' (Nat.succ_ne_zero r'), ite_eq_false' (Nat.succ_ne_zero r')]; change 0 + _ = c * (0 + _); rw [Int.zero_add, Int.zero_add]
theorem adaptiveGeodeZ_pop_lower (as : List Int) (xs : List Nat) :
    sumList (xs.map (fun r : Nat => adaptiveGeodeZ as (r : Int))) ≤ adaptiveGeodeZ as 0 * (survivorCount xs : Int) := by
  rw [← sumList_indicator_eq' (adaptiveGeodeZ as 0) xs]; exact sumList_map_le' _ _ (adaptiveGeodeZ_le_indicator as) xs

/-- Summary bundle for `28-M2a2`: 2D bivariate Geodes, Binomial Shift-Lift (`m = 2`), and adaptive root-pair Geodes. -/
def NonAdditive2DAndAdaptiveGeodeBundle : Prop :=
  (∀ a b : Nat, p3_2d_opt_raw a b ≤ if a = 0 ∧ b = 0 then 20 else 0) ∧
  (∀ a b : Nat, p5_2d_diag_m2 a b ≤ if a = 0 ∧ b = 0 then 9 else 0) ∧
  (∀ a b : Nat, p7_2d_diag_m3 a b ≤ if a = 0 ∧ b = 0 then 16 else 0) ∧
  (∀ m d r : Nat, m + 2 ≤ d → (d - m) % 2 = 1 → speciesShiftLiftGeodeZ m d r ≤ if r = m then (triNum (d - m) : Int) else 0) ∧
  (∀ m d r : Nat, m + 2 ≤ d → (d - m) % 2 = 0 → (if r = m then (triNum (d - m) : Int) else 0) ≤ speciesShiftLiftGeodeZ m d r) ∧
  (∀ d : Nat, 4 ≤ d → chooseNat (d - 1) 2 = triNum (d - 2)) ∧
  (∀ as : List Int, ∀ r : Nat, adaptiveGeodeZ as (r : Int) ≤ if r = 0 then adaptiveGeodeZ as 0 else 0) ∧
  (∀ as : List Int, ∀ xs : List Nat, sumList (xs.map (fun r : Nat => adaptiveGeodeZ as (r : Int))) ≤ adaptiveGeodeZ as 0 * (survivorCount xs : Int))

theorem nonAdditive2D_and_adaptive_geode_bundle : NonAdditive2DAndAdaptiveGeodeBundle :=
  ⟨p3_2d_opt_raw_le_indicator, p5_2d_diag_m2_le_indicator, p7_2d_diag_m3_le_indicator,
   speciesShiftLiftGeodeZ_odd_le_indicator, speciesShiftLiftGeodeZ_even_ge_indicator,
   m2_unit_denominator_miracle, adaptiveGeodeZ_le_indicator, adaptiveGeodeZ_pop_lower⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonAdditive2DGeodeShiftLiftAndAdaptiveRootsBridge
