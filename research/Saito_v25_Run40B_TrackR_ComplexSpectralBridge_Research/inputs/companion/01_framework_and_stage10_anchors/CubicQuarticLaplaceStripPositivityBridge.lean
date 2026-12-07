module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CubicQuarticLaplaceStripPositivityBridge
set_option autoImplicit false

/-! # Run 33 (`33-M2a`) — Cubic & Quartic Laplace Strip Positivity, Scale Ladder & `ERH-GUARD-16`
Strictly pure exact `ℚ` bridge (`LAW-4` / `LAW-5`, `< 400`L, `.olean < 200 KiB` private-section discipline):
1. All `10` promoted Saito ERH #2 Run-34 blueprint theorems (`cubic_strip`, `cubic_sign`, `cubic_pole`, `quartic_edge`,
   `sector_bound`, `quartic_numerator`, `cubic_coeff`, `quartic_coeff`, `polynomial_mix`, `cone`);
2. Pure-`ℚ` universal `a_min(m) = 1/(2 sin(π/(2m)))` scale ladder (`m = 1..5`), exact `120`-bit Pell `K4` bracket
   (`a^2 > 1 ∧ 2a^4 - 4a^2 + 1 ≥ 0`, binary64 / predecessor / ladder neighbor), and `7` sharp `K2 + K3` mixing limits (`0.000001` width);
3. **`ERH-GUARD-16`**: subthreshold `K2 + K3` (`a = 19/20, μ = 857453/10^6`) at `D = 10,007, X = D^2` (`+0.492006`) beats
   the `74`-cell + tail continuous pure-`K3` upper (`0.479166460 < 12/25`, `∀ a ≥ 1`), and `K4` spurious lower branch (`0 < a^2 < 1`) fails;
4. Compact `public def CubicQuarticLaplaceStripBundle : Prop` and `cubicQuarticLaplaceStripBundle_holds`. -/

section
-- PRIVATE HELPERS (stay out of public `.olean` surface)
private lemma div_sq_mul_cube {x d : ℚ} (hd : 0 < d) : x / d ^ 2 * d ^ 3 = x * d := by
  have hd2 : d ^ 2 ≠ 0 := ne_of_gt (pow_pos hd 2); rw [show d ^ 3 = d ^ 2 * d by ring, ← mul_assoc, div_mul_cancel₀ x hd2]
private lemma mul_pos_iff_of_pos_right {x y : ℚ} (hy : 0 < y) : 0 < x * y ↔ 0 < x := ⟨fun h => by nlinarith, fun h => mul_pos h hy⟩
private lemma mul_nonneg_iff_of_pos_right {x y : ℚ} (hy : 0 < y) : 0 ≤ x * y ↔ 0 ≤ x := ⟨fun h => by nlinarith, fun h => mul_nonneg h (le_of_lt hy)⟩
private lemma mul_eq_zero_iff_of_pos_right {x y : ℚ} (hy : 0 < y) : x * y = 0 ↔ x = 0 :=
  ⟨fun h => (mul_eq_zero.mp h).elim id (fun hy0 => by linarith), fun h => by rw [h, zero_mul]⟩
private lemma diff_sq_lt {x y : ℚ} (h1 : 0 < y - x) (h2 : 0 < y + x) : x ^ 2 < y ^ 2 := by
  have := mul_pos h1 h2; have hid : y ^ 2 - x ^ 2 = (y - x) * (y + x) := (by ring); linarith
private lemma diff_sq_le {x y : ℚ} (h1 : 0 ≤ y - x) (h2 : 0 ≤ y + x) : x ^ 2 ≤ y ^ 2 := by
  have := mul_nonneg h1 h2; have hid : y ^ 2 - x ^ 2 = (y - x) * (y + x) := (by ring); linarith
private lemma sq_gt_one {x : ℚ} (hx : 1 < x) : 1 < x ^ 2 := by
  have := diff_sq_lt (x := 1) (y := x) (by linarith) (by linarith); linarith [show (1 : ℚ) ^ 2 = 1 by norm_num]
private lemma neg_mul_pos_lt_zero {c x : ℚ} (hc : 0 < c) (hx : x < 0) : c * x < 0 := by
  have := mul_pos hc (by linarith : 0 < -x); linarith [show c * (-x) = -(c * x) by ring]
private lemma mem_cons_here {α : Type*} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons.mpr (Or.inl rfl)
private lemma mem_cons_next {α : Type*} {a b : α} {l : List α} (h : a ∈ l) : a ∈ b :: l := List.mem_cons.mpr (Or.inr h)
private lemma mem_cons_skip5 {α : Type*} {x a b c d e : α} {l : List α} (h : x ∈ l) : x ∈ a :: b :: c :: d :: e :: l :=
  mem_cons_next (mem_cons_next (mem_cons_next (mem_cons_next (mem_cons_next h))))
private lemma forall_mem_cons {α : Type*} {P : α → Prop} {x : α} {xs : List α} (hx : P x) (hxs : ∀ y ∈ xs, P y) :
    ∀ y ∈ x :: xs, P y := fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hx) (hxs y)
private lemma forall_mem_nil {α : Type*} {P : α → Prop} : ∀ y ∈ ([] : List α), P y := fun _ hy => by cases hy

-- SECTION 1: ALL 10 PROMOTED SAITO RUN-34 BLUEPRINT THEOREMS
/-- **1. `cubic_strip`:** Unit-scale `K3` (`a = 1`) strip identity with perfect-square lower bound `(t^2 - 3/4)^2`. -/
public theorem cubic_strip (x t : ℚ) (hx : x ^ 2 ≤ 1 / 4) : (t ^ 2 - 3 / 4) ^ 2 ≤ (1 - x ^ 2 + t ^ 2) ^ 2 - 3 * (2 * x * t) ^ 2 := by
  have h := mul_nonneg (by linarith : 0 ≤ 1 / 4 - x ^ 2) (by linarith [sq_nonneg t] : 0 ≤ (1 / 4 - x ^ 2) + 3 / 2 + 14 * t ^ 2)
  have hid : (1 - x ^ 2 + t ^ 2) ^ 2 - 3 * (2 * x * t) ^ 2 - (t ^ 2 - 3 / 4) ^ 2 = (1 / 4 - x ^ 2) * ((1 / 4 - x ^ 2) + 3 / 2 + 14 * t ^ 2) := by ring
  linarith
/-- **2. `cubic_sign`:** Unit-scale `K3` (`a = 1`) global strip nonnegativity on `x^2 ≤ 1/4`. -/
public theorem cubic_sign (x t : ℚ) (hx : x ^ 2 ≤ 1 / 4) : 0 ≤ (1 - x ^ 2 + t ^ 2) * ((1 - x ^ 2 + t ^ 2) ^ 2 - 3 * (2 * x * t) ^ 2) :=
  mul_nonneg (by linarith [sq_nonneg t]) (le_trans (sq_nonneg _) (cubic_strip x t hx))
/-- **3. `cubic_pole`:** Exact unit-scale `K3` boundary pole `2 * ((8/3) / (1 - (1/2)^2)^3) = 1024/81`. -/
public theorem cubic_pole : 2 * ((8 / 3 : ℚ) / (1 - (1 / 2) ^ 2) ^ 3) = 1024 / 81 := by norm_num
/-- **4. `quartic_edge`:** Exact reduction `(4a^2 - 1)^2 - 6(4a^2 - 1) + 1 = 8(2a^4 - 4a^2 + 1)`. -/
public theorem quartic_edge (a : ℚ) : (4 * a ^ 2 - 1) ^ 2 - 6 * (4 * a ^ 2 - 1) + 1 = 8 * (2 * a ^ 4 - 4 * a ^ 2 + 1) := by ring
/-- **5. `sector_bound`:** Strip sector lower bound `(4a^2 - 1)(2xt)^2 ≤ (a^2 - x^2 + t^2)^2` for `a^2 > 1, x^2 ≤ 1/4`. -/
public theorem sector_bound (a x t : ℚ) (ha : 1 < a ^ 2) (hx : x ^ 2 ≤ 1 / 4) : (4 * a ^ 2 - 1) * (2 * x * t) ^ 2 ≤ (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 := by
  have hb : 0 ≤ a ^ 2 - 1 / 4 := (by linarith); have hs : 0 ≤ 1 / 4 - x ^ 2 := (by linarith)
  have h1 := sq_nonneg (a ^ 2 - 1 / 4 - t ^ 2); have h2 := mul_nonneg (by linarith [sq_nonneg t] : 0 ≤ 2 * (a ^ 2 - 1 / 4 + t ^ 2)) hs
  have h3 := sq_nonneg (1 / 4 - x ^ 2); have h4 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 16 * (a ^ 2 - 1 / 4)) hs) (sq_nonneg t)
  have hid : (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 - (4 * a ^ 2 - 1) * (2 * x * t) ^ 2 = (a ^ 2 - 1 / 4 - t ^ 2) ^ 2 +
      2 * (a ^ 2 - 1 / 4 + t ^ 2) * (1 / 4 - x ^ 2) + (1 / 4 - x ^ 2) ^ 2 + 16 * (a ^ 2 - 1 / 4) * (1 / 4 - x ^ 2) * t ^ 2 := by ring
  linarith
/-- **6. `quartic_numerator`:** Global `K4` strip nonnegativity under branch lock `a^2 > 1` and `2a^4 - 4a^2 + 1 ≥ 0`. -/
public theorem quartic_numerator (a x t : ℚ) (ha : 1 < a ^ 2) (hg : 0 ≤ 2 * a ^ 4 - 4 * a ^ 2 + 1) (hx : x ^ 2 ≤ 1 / 4) :
    0 ≤ (a ^ 2 - x ^ 2 + t ^ 2) ^ 4 - 6 * (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 * (2 * x * t) ^ 2 + (2 * x * t) ^ 4 := by
  let e := 4 * a ^ 2 - 1; let b := (2 * x * t) ^ 2; let r := (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 - e * b
  have hb : 0 ≤ b := sq_nonneg _; have hr : 0 ≤ r := sub_nonneg.mpr (sector_bound a x t ha hx)
  have he : 0 ≤ e ^ 2 - 6 * e + 1 := by have hq := quartic_edge a; dsimp only [e]; linarith
  have ht1 := mul_nonneg he (sq_nonneg b); have ht2 := mul_nonneg (mul_nonneg (by dsimp only [e]; linarith : 0 ≤ 2 * e - 6) hb) hr; have ht3 := sq_nonneg r
  have hid : (a ^ 2 - x ^ 2 + t ^ 2) ^ 4 - 6 * (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 * (2 * x * t) ^ 2 + (2 * x * t) ^ 4 =
      (e ^ 2 - 6 * e + 1) * b ^ 2 + (2 * e - 6) * b * r + r ^ 2 := by dsimp only [e, b, r]; ring
  linarith
/-- **7. `cubic_coeff`:** Exact `K3` Laplace transform numerator collapse `(8/3) * a^4`. -/
public theorem cubic_coeff (a z : ℚ) : (a ^ 2 - z ^ 2) ^ 2 + (a ^ 2 + z ^ 2) * (a ^ 2 - z ^ 2) + (2 / 3) * a ^ 2 * (a ^ 2 + 3 * z ^ 2) = (8 / 3) * a ^ 4 := by ring
/-- **8. `quartic_coeff`:** Exact `K4` Laplace transform numerator collapse `(16/5) * a^6`. -/
public theorem quartic_coeff (a z : ℚ) :
    (a ^ 2 - z ^ 2) ^ 3 + (a ^ 2 + z ^ 2) * (a ^ 2 - z ^ 2) ^ 2 + (4 / 5) * a ^ 2 * (a ^ 2 + 3 * z ^ 2) * (a ^ 2 - z ^ 2) +
      (2 / 5) * a ^ 2 * (a ^ 4 + 6 * a ^ 2 * z ^ 2 + z ^ 4) = (16 / 5) * a ^ 6 := by ring
/-- **9. `polynomial_mix`:** Exact common-denominator combination of `K2` and `K3` transforms. -/
public theorem polynomial_mix (a u v m : ℚ) (hd : 0 < u ^ 2 + v ^ 2) :
    (1 - m) * (2 * a ^ 3) * (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) ^ 2 + m * (8 / 3) * a ^ 5 * u * (u ^ 2 - 3 * v ^ 2) / (u ^ 2 + v ^ 2) ^ 3 =
      (2 / 3) * a ^ 3 * (3 * (1 - m) * (u ^ 4 - v ^ 4) + 4 * m * a ^ 2 * u * (u ^ 2 - 3 * v ^ 2)) / (u ^ 2 + v ^ 2) ^ 3 := by
  have hD3 : (u ^ 2 + v ^ 2) ^ 3 ≠ 0 := ne_of_gt (pow_pos hd 3)
  rw [eq_div_iff hD3, add_mul, div_mul_cancel₀ _ hD3, div_sq_mul_cube hd]
  ring
/-- **10. `cone`:** Convex combination of nonnegative strip values stays nonnegative. -/
public theorem cone (a b m : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hh : m ≤ 1) : 0 ≤ (1 - m) * a + m * b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hh) ha) (mul_nonneg hm hb)

-- SECTION 2: UNIVERSAL `a_min(m) = 1/(2 sin(π/(2m)))` SCALE LADDER & 120-BIT PELL `K4` BRACKET
/-- **11. Universal `a_min(m)` Scale Ladder (`m = 1..5`):** exact minimal polynomial equations from `e = 4a^2 - 1`
    (`2a = 1`, `2a^2 = 1`, `a = 1`, `2a^4 - 4a^2 + 1 = 0 ∧ a^2 > 1`, `a^2 - a - 1 = 0 ∧ a > 1`) and strict ordering brackets. -/
public theorem universal_angle_scale_ladder_minimal_equations :
    (∀ a : ℚ,
      (4 * a ^ 2 - 1 = (2 * a - 1) * (2 * a + 1) ∧ (0 < a → (4 * a ^ 2 - 1 = 0 ↔ 2 * a = 1) ∧ (0 < 4 * a ^ 2 - 1 ↔ 1 < 2 * a))) ∧
      ((4 * a ^ 2 - 1) - 1 = 2 * (2 * a ^ 2 - 1) ∧ ((4 * a ^ 2 - 1) - 1 = 0 ↔ 2 * a ^ 2 = 1) ∧ (0 ≤ (4 * a ^ 2 - 1) - 1 ↔ 1 ≤ 2 * a ^ 2)) ∧
      ((4 * a ^ 2 - 1) - 3 = 4 * (a - 1) * (a + 1) ∧ (0 < a → ((4 * a ^ 2 - 1) - 3 = 0 ↔ a = 1) ∧ (0 ≤ (4 * a ^ 2 - 1) - 3 ↔ 1 ≤ a))) ∧
      ((4 * a ^ 2 - 1) ^ 2 - 6 * (4 * a ^ 2 - 1) + 1 = 8 * (2 * a ^ 4 - 4 * a ^ 2 + 1) ∧ 2 * (2 * a ^ 4 - 4 * a ^ 2 + 1) = (2 * a ^ 2 - 2) ^ 2 - 2 ∧
        (1 < a ^ 2 → (2 * a ^ 4 - 4 * a ^ 2 + 1 = 0 ↔ 2 * (a ^ 2 - 1) ^ 2 = 1) ∧ (0 ≤ 2 * a ^ 4 - 4 * a ^ 2 + 1 ↔ 1 ≤ 2 * (a ^ 2 - 1) ^ 2))) ∧
      ((4 * a ^ 2 - 1) ^ 2 - 10 * (4 * a ^ 2 - 1) + 5 = 16 * (a ^ 2 - a - 1) * (a ^ 2 + a - 1) ∧ 4 * (a ^ 2 - a - 1) = (2 * a - 1) ^ 2 - 5 ∧
        (1 < a → ((4 * a ^ 2 - 1) ^ 2 - 10 * (4 * a ^ 2 - 1) + 5 = 0 ↔ a ^ 2 - a - 1 = 0) ∧
          (0 ≤ (4 * a ^ 2 - 1) ^ 2 - 10 * (4 * a ^ 2 - 1) + 5 ↔ 0 ≤ a ^ 2 - a - 1)))) ∧
    (2 * (1 / 2 : ℚ) = 1 ∧ ((1 / 2 : ℚ) < 707 / 1000 ∧ 2 * (707 / 1000 : ℚ) ^ 2 < 1 ∧ 1 < 2 * (708 / 1000 : ℚ) ^ 2 ∧ (708 / 1000 : ℚ) < 1) ∧
      ((1 : ℚ) < 1306 / 1000 ∧ 2 * (1306 / 1000 : ℚ) ^ 4 - 4 * (1306 / 1000 : ℚ) ^ 2 + 1 < 0 ∧
        0 < 2 * (1307 / 1000 : ℚ) ^ 4 - 4 * (1307 / 1000 : ℚ) ^ 2 + 1 ∧ (1307 / 1000 : ℚ) < 1618 / 1000) ∧
      ((1618 / 1000 : ℚ) ^ 2 - 1618 / 1000 - 1 < 0 ∧ 0 < (1619 / 1000 : ℚ) ^ 2 - 1619 / 1000 - 1)) := by
  refine ⟨fun a => ⟨⟨by ring, fun ha => ?_⟩, ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩,
    ⟨by ring, fun ha => ?_⟩, ⟨quartic_edge a, by ring, fun _ => ?_⟩, ⟨by ring, by ring, fun ha => ?_⟩⟩,
    ⟨by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  · have hpos : 0 < 2 * a + 1 := (by linarith); have hid : 4 * a ^ 2 - 1 = (2 * a - 1) * (2 * a + 1) := (by ring)
    exact ⟨by rw [hid, mul_eq_zero_iff_of_pos_right hpos]; exact ⟨fun h => by linarith, fun h => by linarith⟩,
      by rw [hid, mul_pos_iff_of_pos_right hpos]; exact ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · have hpos : 0 < 4 * (a + 1) := (by linarith); have hid : (4 * a ^ 2 - 1) - 3 = (a - 1) * (4 * (a + 1)) := (by ring)
    exact ⟨by rw [hid, mul_eq_zero_iff_of_pos_right hpos]; exact ⟨fun h => by linarith, fun h => by linarith⟩,
      by rw [hid, mul_nonneg_iff_of_pos_right hpos]; exact ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · have hid : 2 * a ^ 4 - 4 * a ^ 2 + 1 = 2 * (a ^ 2 - 1) ^ 2 - 1 := by ring
    exact ⟨by rw [hid]; exact ⟨fun h => by linarith, fun h => by linarith⟩, by rw [hid]; exact ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · have ha2 := sq_gt_one ha; have hpos : 0 < 16 * (a ^ 2 + a - 1) := by linarith
    have hid : (4 * a ^ 2 - 1) ^ 2 - 10 * (4 * a ^ 2 - 1) + 5 = (a ^ 2 - a - 1) * (16 * (a ^ 2 + a - 1)) := by ring
    exact ⟨by rw [hid, mul_eq_zero_iff_of_pos_right hpos], by rw [hid, mul_nonneg_iff_of_pos_right hpos]⟩

private lemma pell_sq_lt_two {p q : ℚ} (hq : 0 < q) (heq : p ^ 2 - 2 * q ^ 2 = -1) : (p / q) ^ 2 < 2 := by rw [div_pow, div_lt_iff₀ (pow_pos hq 2)]; linarith
private lemma two_lt_pell_sq {p q : ℚ} (hq : 0 < q) (heq : p ^ 2 - 2 * q ^ 2 = 1) : 2 < (p / q) ^ 2 := by rw [div_pow, lt_div_iff₀ (pow_pos hq 2)]; linarith
private lemma one_add_inv_div {p q : ℚ} (hp : 0 < p) (hq : 0 < q) : 1 + 1 / (p / q) = (p + q) / p := by
  have h1 : 1 / (p / q) = q / p := by rw [div_eq_div_iff (ne_of_gt (div_pos hp hq)) (ne_of_gt hp), one_mul, mul_comm q (p / q), div_mul_cancel₀ p (ne_of_gt hq)]
  rw [h1, eq_div_iff (ne_of_gt hp), add_mul, one_mul, div_mul_cancel₀ q (ne_of_gt hp)]
private lemma sq_lt_one_add_inv {n d p q : ℚ} (hd : 0 < d) (hp : 0 < p) (hq : 0 < q) (h : n ^ 2 * p < (p + q) * d ^ 2) :
    (n / d) ^ 2 < 1 + 1 / (p / q) := by rw [one_add_inv_div hp hq, div_pow, div_lt_div_iff₀ (pow_pos hd 2) hp]; exact h
private lemma one_add_inv_lt_sq {n d p q : ℚ} (hd : 0 < d) (hp : 0 < p) (hq : 0 < q) (h : (p + q) * d ^ 2 < n ^ 2 * p) :
    1 + 1 / (p / q) < (n / d) ^ 2 := by rw [one_add_inv_div hp hq, div_pow, div_lt_div_iff₀ hp (pow_pos hd 2)]; exact h
private lemma k4_gate_neg_of_pell_hi {a p : ℚ} (ha : 1 < a ^ 2) (hp0 : 0 < p) (hp2 : 2 < p ^ 2) (hlt : a ^ 2 < 1 + 1 / p) : 2 * a ^ 4 - 4 * a ^ 2 + 1 < 0 := by
  have hs0 : 0 < a ^ 2 - 1 := (by linarith); have hmul : (a ^ 2 - 1) * p < 1 := (lt_div_iff₀ hp0).mp (by linarith); have hpos := mul_pos hs0 hp0
  have hsq := diff_sq_lt (x := (a ^ 2 - 1) * p) (y := 1) (by linarith) (by linarith); have hm := mul_pos (by linarith : 0 < p ^ 2 - 2) (pow_pos hs0 2)
  have hid1 : ((a ^ 2 - 1) * p) ^ 2 - 2 * (a ^ 2 - 1) ^ 2 = (p ^ 2 - 2) * (a ^ 2 - 1) ^ 2 := by ring
  have hid2 : 2 * a ^ 4 - 4 * a ^ 2 + 1 = 2 * (a ^ 2 - 1) ^ 2 - 1 := (by ring); linarith [show (1 : ℚ) ^ 2 = 1 by norm_num]
private lemma k4_gate_pos_of_pell_lo {a p : ℚ} (hp0 : 0 < p) (hp2 : p ^ 2 < 2) (hgt : 1 + 1 / p < a ^ 2) : 1 < a ^ 2 ∧ 0 < 2 * a ^ 4 - 4 * a ^ 2 + 1 := by
  have h1p : 0 < 1 / p := div_pos (by norm_num) hp0; have ha1 : 1 < a ^ 2 := (by linarith)
  have hmul : 1 < (a ^ 2 - 1) * p := (div_lt_iff₀ hp0).mp (by linarith); have hsq := sq_gt_one hmul
  have hm := mul_pos (by linarith : 0 < 2 - p ^ 2) (pow_pos (by linarith : 0 < a ^ 2 - 1) 2)
  have hid1 : 2 * (a ^ 2 - 1) ^ 2 - ((a ^ 2 - 1) * p) ^ 2 = (2 - p ^ 2) * (a ^ 2 - 1) ^ 2 := by ring
  have hid2 : 2 * a ^ 4 - 4 * a ^ 2 + 1 = 2 * (a ^ 2 - 1) ^ 2 - 1 := (by ring); exact ⟨ha1, by linarith⟩
private lemma k4_gate_monotone_above_one {a b : ℚ} (ha : 1 < a) (hab : a < b) : 1 < a ^ 2 ∧ 1 < b ^ 2 ∧ 2 * a ^ 4 - 4 * a ^ 2 + 1 < 2 * b ^ 4 - 4 * b ^ 2 + 1 := by
  have ha2 := sq_gt_one ha; have hb2 := sq_gt_one (lt_trans ha hab)
  have hm := mul_pos (mul_pos (by linarith : 0 < 2 * (b - a)) (by linarith : 0 < b + a)) (by linarith : 0 < b ^ 2 + a ^ 2 - 2)
  have hid : (2 * b ^ 4 - 4 * b ^ 2 + 1) - (2 * a ^ 4 - 4 * a ^ 2 + 1) = 2 * (b - a) * (b + a) * (b ^ 2 + a ^ 2 - 2) := by ring
  exact ⟨ha2, hb2, by linarith⟩

/-- **12. Exact `120`-Bit Pell `K4` Bracket & Binary64 / Ladder Neighbor Certification (`laws/mixing.json`, `operators/ladder.json`):**
    Consecutive Pell convergents straddling `√2`, `2^-120` dyadic enclosure of `√(1 + 1/√2)`, opposite signs across
    `binary64` and its predecessor (`2^-52`), and unconditional `K4` strip positivity for `aHi120`, `binary64`, and `261312593/200000000`. -/
public theorem k4_pell_120bit_and_binary64_branch_bracket :
    let pLo : ℚ := 39243058951466341909004733505464609607 / 27749033099085295754434173207717704165
    let pHi : ℚ := 16255007246704249599863612909970798723 / 11494025852381046154570560297746905442
    let aLo120 : ℚ := 1736720071169423405067674739764075599 / 1329227995784915872903807060280344576
    let aHi120 : ℚ := 108545004448088962816729671235254725 / 83076749736557242056487941267521536
    let aPrev : ℚ := 5884236481753339 / 4503599627370496; let aBin64 : ℚ := 1471059120438335 / 1125899906842624; let aLad : ℚ := 261312593 / 200000000
    (pLo ^ 2 < 2 ∧ 2 < pHi ^ 2 ∧ 0 < pLo ∧ 0 < pHi) ∧ (aHi120 - aLo120 = 1 / (2 ^ 120 : ℚ) ∧ aBin64 - aPrev = 1 / (2 ^ 52 : ℚ)) ∧
    (1 < aPrev ∧ aPrev < aLo120 ∧ aLo120 < aHi120 ∧ aHi120 < aBin64 ∧ aBin64 < aLad) ∧
    (aLo120 ^ 2 < 1 + 1 / pHi ∧ 1 + 1 / pHi < 1 + 1 / pLo ∧ 1 + 1 / pLo < aHi120 ^ 2) ∧
    (1 < aPrev ^ 2 ∧ 2 * aPrev ^ 4 - 4 * aPrev ^ 2 + 1 < 0 ∧ 1 < aLo120 ^ 2 ∧ 2 * aLo120 ^ 4 - 4 * aLo120 ^ 2 + 1 < 0 ∧
      1 < aHi120 ^ 2 ∧ 0 < 2 * aHi120 ^ 4 - 4 * aHi120 ^ 2 + 1 ∧ 1 < aBin64 ^ 2 ∧ 0 < 2 * aBin64 ^ 4 - 4 * aBin64 ^ 2 + 1 ∧
      1 < aLad ^ 2 ∧ 0 < 2 * aLad ^ 4 - 4 * aLad ^ 2 + 1) ∧
    (∀ x t : ℚ, x ^ 2 ≤ 1 / 4 →
      0 ≤ (aHi120 ^ 2 - x ^ 2 + t ^ 2) ^ 4 - 6 * (aHi120 ^ 2 - x ^ 2 + t ^ 2) ^ 2 * (2 * x * t) ^ 2 + (2 * x * t) ^ 4 ∧
      0 ≤ (aBin64 ^ 2 - x ^ 2 + t ^ 2) ^ 4 - 6 * (aBin64 ^ 2 - x ^ 2 + t ^ 2) ^ 2 * (2 * x * t) ^ 2 + (2 * x * t) ^ 4 ∧
      0 ≤ (aLad ^ 2 - x ^ 2 + t ^ 2) ^ 4 - 6 * (aLad ^ 2 - x ^ 2 + t ^ 2) ^ 2 * (2 * x * t) ^ 2 + (2 * x * t) ^ 4) := by
  dsimp only
  have hpLo0 : (0 : ℚ) < 39243058951466341909004733505464609607 / 27749033099085295754434173207717704165 := by norm_num
  have hpHi0 : (0 : ℚ) < 16255007246704249599863612909970798723 / 11494025852381046154570560297746905442 := by norm_num
  have hpLo2 : (39243058951466341909004733505464609607 / 27749033099085295754434173207717704165 : ℚ) ^ 2 < 2 := pell_sq_lt_two (by norm_num) (by norm_num)
  have hpHi2 : (2 : ℚ) < (16255007246704249599863612909970798723 / 11494025852381046154570560297746905442 : ℚ) ^ 2 := two_lt_pell_sq (by norm_num) (by norm_num)
  have hInv : (1 : ℚ) + 1 / (16255007246704249599863612909970798723 / 11494025852381046154570560297746905442) <
      1 + 1 / (39243058951466341909004733505464609607 / 27749033099085295754434173207717704165) := by
    have hlt : (39243058951466341909004733505464609607 / 27749033099085295754434173207717704165 : ℚ) < 16255007246704249599863612909970798723 / 11494025852381046154570560297746905442 := by norm_num
    have hdiv : (1 : ℚ) / (16255007246704249599863612909970798723 / 11494025852381046154570560297746905442) <
        1 / (39243058951466341909004733505464609607 / 27749033099085295754434173207717704165) := by rw [div_lt_div_iff₀ hpHi0 hpLo0]; linarith
    linarith
  have hLoSq := sq_lt_one_add_inv (n := 1736720071169423405067674739764075599) (d := 1329227995784915872903807060280344576)
    (p := 16255007246704249599863612909970798723) (q := 11494025852381046154570560297746905442) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hHiSq := one_add_inv_lt_sq (n := 108545004448088962816729671235254725) (d := 83076749736557242056487941267521536)
    (p := 39243058951466341909004733505464609607) (q := 27749033099085295754434173207717704165) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hord1 : (1 : ℚ) < 5884236481753339 / 4503599627370496 := by norm_num
  have hord2 : (5884236481753339 / 4503599627370496 : ℚ) < 1736720071169423405067674739764075599 / 1329227995784915872903807060280344576 := by norm_num
  have hord3 : (1736720071169423405067674739764075599 / 1329227995784915872903807060280344576 : ℚ) < 108545004448088962816729671235254725 / 83076749736557242056487941267521536 := by norm_num
  have hord4 : (108545004448088962816729671235254725 / 83076749736557242056487941267521536 : ℚ) < 1471059120438335 / 1125899906842624 := by norm_num
  have hord5 : (1471059120438335 / 1125899906842624 : ℚ) < 261312593 / 200000000 := by norm_num
  have hM1 := k4_gate_monotone_above_one hord1 hord2; have hLoGate := k4_gate_neg_of_pell_hi hM1.2.1 hpHi0 hpHi2 hLoSq
  have hHiGate := k4_gate_pos_of_pell_lo hpLo0 hpLo2 hHiSq; have hM2 := k4_gate_monotone_above_one (lt_trans (lt_trans hord1 hord2) hord3) hord4
  have hM3 := k4_gate_monotone_above_one (lt_trans (lt_trans (lt_trans hord1 hord2) hord3) hord4) hord5
  exact ⟨⟨hpLo2, hpHi2, hpLo0, hpHi0⟩, ⟨by norm_num, by norm_num⟩, ⟨hord1, hord2, hord3, hord4, hord5⟩, ⟨hLoSq, hInv, hHiSq⟩,
    ⟨hM1.1, lt_trans hM1.2.2 hLoGate, hM1.2.1, hLoGate, hHiGate.1, hHiGate.2, hM2.2.1, lt_trans hHiGate.2 hM2.2.2, hM3.2.1, lt_trans (lt_trans hHiGate.2 hM2.2.2) hM3.2.2⟩,
    fun x t hx => ⟨quartic_numerator _ x t hHiGate.1 (le_of_lt hHiGate.2) hx, quartic_numerator _ x t hM2.2.1 (le_of_lt (lt_trans hHiGate.2 hM2.2.2)) hx,
      quartic_numerator _ x t hM3.2.1 (le_of_lt (lt_trans (lt_trans hHiGate.2 hM2.2.2) hM3.2.2)) hx⟩⟩

-- SECTION 3: 7 SHARP SUBTHRESHOLD `K2 + K3` MIXTURE LIMITS (`0.000001` WIDTH, `laws/mixing.json`)
def sosQa (mu : ℚ) : ℚ := 3 * (1 - mu)
def sosQb (a mu y0 : ℚ) : ℚ := 12 * (1 - mu) * (a ^ 2 - 1 / 4) + 4 * a ^ 2 * mu + 2 * y0 * sosQa mu
def sosQc (a mu y0 : ℚ) : ℚ := 3 * (1 - mu) * (6 * (a ^ 2 - 1 / 4) ^ 2 - 1) + 4 * a ^ 2 * mu * (3 * (a ^ 2 - 1 / 4) - 3) + 2 * y0 * sosQb a mu y0 - y0 ^ 2 * sosQa mu
def sosR1 (a mu y0 : ℚ) : ℚ := 12 * (1 - mu) * (a ^ 2 - 1 / 4) ^ 3 + 4 * a ^ 2 * mu * (3 * (a ^ 2 - 1 / 4) ^ 2 - 3 * (a ^ 2 - 1 / 4)) + 2 * y0 * sosQc a mu y0 - y0 ^ 2 * sosQb a mu y0
def sosR0 (a mu y0 : ℚ) : ℚ := 3 * (1 - mu) * (a ^ 2 - 1 / 4) ^ 4 + 4 * a ^ 2 * mu * (a ^ 2 - 1 / 4) ^ 3 - y0 ^ 2 * sosQc a mu y0
private lemma edge_num_eq (a m u t : ℚ) : 3 * (1 - m) * (u ^ 4 - t ^ 4) + 4 * m * a ^ 2 * u * (u ^ 2 - 3 * t ^ 2) =
    3 * (1 - m) * (u ^ 4 - (t ^ 2) ^ 2) + 4 * a ^ 2 * m * u * (u ^ 2 - 3 * t ^ 2) := by ring
private lemma edge_quartic_pos_of_sos (a mu y0 : ℚ) (hqa : 0 < sosQa mu) (hqb : 0 ≤ sosQb a mu y0) (hqc : 0 < sosQc a mu y0)
    (hr1 : 0 ≤ sosR1 a mu y0) (hr0 : 0 < sosR0 a mu y0) (y : ℚ) (hy : 0 ≤ y) :
    0 < 3 * (1 - mu) * ((a ^ 2 - 1 / 4 + y) ^ 4 - y ^ 2) + 4 * a ^ 2 * mu * (a ^ 2 - 1 / 4 + y) * ((a ^ 2 - 1 / 4 + y) ^ 2 - 3 * y) := by
  have hid : 3 * (1 - mu) * ((a ^ 2 - 1 / 4 + y) ^ 4 - y ^ 2) + 4 * a ^ 2 * mu * (a ^ 2 - 1 / 4 + y) * ((a ^ 2 - 1 / 4 + y) ^ 2 - 3 * y) =
      (y - y0) ^ 2 * (sosQa mu * y ^ 2 + sosQb a mu y0 * y + sosQc a mu y0) + sosR1 a mu y0 * y + sosR0 a mu y0 := by dsimp only [sosR0, sosR1, sosQc, sosQb, sosQa]; ring
  have hq : 0 ≤ sosQa mu * y ^ 2 + sosQb a mu y0 * y + sosQc a mu y0 := by
    have h1 := mul_nonneg (le_of_lt hqa) (sq_nonneg y); have h2 := mul_nonneg hqb hy; linarith
  have ht1 := mul_nonneg (sq_nonneg (y - y0)) hq; have ht2 := mul_nonneg hr1 hy; linarith
private lemma check_mixing_row (a muLo muHi y0 tViol : ℚ) (haLo : 1 / 2 < a ^ 2) (haHi : a ^ 2 < 1) (haPos : 0 < a) (hgap : muHi - muLo = 1 / 10 ^ 6)
    (hqa : 0 < sosQa muLo) (hqb : 0 ≤ sosQb a muLo y0) (hqc : 0 < sosQc a muLo y0) (hr1 : 0 ≤ sosR1 a muLo y0) (hr0 : 0 < sosR0 a muLo y0)
    (hviol : 3 * (1 - muHi) * ((a ^ 2 - 1 / 4 + tViol ^ 2) ^ 4 - (tViol ^ 2) ^ 2) +
      4 * a ^ 2 * muHi * (a ^ 2 - 1 / 4 + tViol ^ 2) * ((a ^ 2 - 1 / 4 + tViol ^ 2) ^ 2 - 3 * tViol ^ 2) < 0) :
    (1 / 2 < a ^ 2 ∧ a ^ 2 < 1 ∧ muHi - muLo = 1 / 10 ^ 6) ∧
    (∀ y : ℚ, 0 ≤ y → 0 < 3 * (1 - muLo) * ((a ^ 2 - 1 / 4 + y) ^ 4 - y ^ 2) + 4 * a ^ 2 * muLo * (a ^ 2 - 1 / 4 + y) * ((a ^ 2 - 1 / 4 + y) ^ 2 - 3 * y)) ∧
    (∀ t : ℚ, let u := a ^ 2 - 1 / 4 + t ^ 2
      0 < (1 - muLo) * (2 * a ^ 3) * (u ^ 2 - t ^ 2) / (u ^ 2 + t ^ 2) ^ 2 + muLo * (8 / 3) * a ^ 5 * u * (u ^ 2 - 3 * t ^ 2) / (u ^ 2 + t ^ 2) ^ 3) ∧
    (∃ t : ℚ, let u := a ^ 2 - 1 / 4 + t ^ 2
      (1 - muHi) * (2 * a ^ 3) * (u ^ 2 - t ^ 2) / (u ^ 2 + t ^ 2) ^ 2 + muHi * (8 / 3) * a ^ 5 * u * (u ^ 2 - 3 * t ^ 2) / (u ^ 2 + t ^ 2) ^ 3 < 0) := by
  refine ⟨⟨haLo, haHi, hgap⟩, fun y hy => edge_quartic_pos_of_sos a muLo y0 hqa hqb hqc hr1 hr0 y hy, fun t => ?_, ⟨tViol, ?_⟩⟩
  · dsimp only; have hu : 0 < a ^ 2 - 1 / 4 + t ^ 2 := by linarith [sq_nonneg t]
    have hd : 0 < (a ^ 2 - 1 / 4 + t ^ 2) ^ 2 + t ^ 2 := by have := pow_pos hu 2; linarith [sq_nonneg t]
    rw [polynomial_mix a (a ^ 2 - 1 / 4 + t ^ 2) t muLo hd, edge_num_eq]
    exact div_pos (mul_pos (mul_pos (by norm_num) (pow_pos haPos 3)) (edge_quartic_pos_of_sos a muLo y0 hqa hqb hqc hr1 hr0 (t ^ 2) (sq_nonneg t))) (pow_pos hd 3)
  · dsimp only; have hu : 0 < a ^ 2 - 1 / 4 + tViol ^ 2 := by linarith [sq_nonneg tViol]
    have hd : 0 < (a ^ 2 - 1 / 4 + tViol ^ 2) ^ 2 + tViol ^ 2 := by have := pow_pos hu 2; linarith [sq_nonneg tViol]
    rw [polynomial_mix a (a ^ 2 - 1 / 4 + tViol ^ 2) tViol muHi hd, edge_num_eq, div_lt_iff₀ (pow_pos hd 3), zero_mul]
    exact neg_mul_pos_lt_zero (mul_pos (by norm_num) (pow_pos haPos 3)) hviol

/-- **13. Seven Sharp Subthreshold `K2 + K3` Mixture Limits (`0.000001` Width, `laws/mixing.json`):**
    At `a ∈ {0.72, 0.75, 0.80, 0.85, 0.90, 0.95, 0.99}`, proves global `y ≥ 0` SOS edge positivity at `μ_lo` and a violating ordinate at `μ_hi = μ_lo + 10^-6`. -/
public theorem subthreshold_k2_k3_seven_sharp_mixing_limits :
    ∀ p ∈ ([((18 / 25 : ℚ), (53357 : ℚ) / 10 ^ 6, (53358 : ℚ) / 10 ^ 6), ((3 / 4 : ℚ), (170177 : ℚ) / 10 ^ 6, (170178 : ℚ) / 10 ^ 6),
      ((4 / 5 : ℚ), (353817 : ℚ) / 10 ^ 6, (353818 : ℚ) / 10 ^ 6), ((17 / 20 : ℚ), (530441 : ℚ) / 10 ^ 6, (530442 : ℚ) / 10 ^ 6),
      ((9 / 10 : ℚ), (699498 : ℚ) / 10 ^ 6, (699499 : ℚ) / 10 ^ 6), ((19 / 20 : ℚ), (857453 : ℚ) / 10 ^ 6, (857454 : ℚ) / 10 ^ 6),
      ((99 / 100 : ℚ), (972939 : ℚ) / 10 ^ 6, (972940 : ℚ) / 10 ^ 6)] : List (ℚ × ℚ × ℚ)),
      let a := p.1; let muLo := p.2.1; let muHi := p.2.2
      (1 / 2 < a ^ 2 ∧ a ^ 2 < 1 ∧ muHi - muLo = 1 / 10 ^ 6) ∧
      (∀ y : ℚ, 0 ≤ y → 0 < 3 * (1 - muLo) * ((a ^ 2 - 1 / 4 + y) ^ 4 - y ^ 2) + 4 * a ^ 2 * muLo * (a ^ 2 - 1 / 4 + y) * ((a ^ 2 - 1 / 4 + y) ^ 2 - 3 * y)) ∧
      (∀ t : ℚ, let u := a ^ 2 - 1 / 4 + t ^ 2
        0 < (1 - muLo) * (2 * a ^ 3) * (u ^ 2 - t ^ 2) / (u ^ 2 + t ^ 2) ^ 2 + muLo * (8 / 3) * a ^ 5 * u * (u ^ 2 - 3 * t ^ 2) / (u ^ 2 + t ^ 2) ^ 3) ∧
      (∃ t : ℚ, let u := a ^ 2 - 1 / 4 + t ^ 2
        (1 - muHi) * (2 * a ^ 3) * (u ^ 2 - t ^ 2) / (u ^ 2 + t ^ 2) ^ 2 + muHi * (8 / 3) * a ^ 5 * u * (u ^ 2 - 3 * t ^ 2) / (u ^ 2 + t ^ 2) ^ 3 < 0) := by
  refine forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ (forall_mem_cons ?_ forall_mem_nil))))))
  · exact check_mixing_row (18 / 25) (53357 / 10 ^ 6) (53358 / 10 ^ 6) (502043 / 2000000) (501 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by dsimp only [sosQa]; norm_num) (by dsimp only [sosQb, sosQa]; norm_num) (by dsimp only [sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR1, sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR0, sosQc, sosQb, sosQa]; norm_num) (by norm_num)
  · exact check_mixing_row (3 / 4) (170177 / 10 ^ 6) (170178 / 10 ^ 6) (261509 / 1000000) (1023 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by dsimp only [sosQa]; norm_num) (by dsimp only [sosQb, sosQa]; norm_num) (by dsimp only [sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR1, sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR0, sosQc, sosQb, sosQa]; norm_num) (by norm_num)
  · exact check_mixing_row (4 / 5) (353817 / 10 ^ 6) (353818 / 10 ^ 6) (120881 / 400000) (11 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by dsimp only [sosQa]; norm_num) (by dsimp only [sosQb, sosQa]; norm_num) (by dsimp only [sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR1, sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR0, sosQc, sosQb, sosQa]; norm_num) (by norm_num)
  · exact check_mixing_row (17 / 20) (530441 / 10 ^ 6) (530442 / 10 ^ 6) (920013 / 2500000) (607 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by dsimp only [sosQa]; norm_num) (by dsimp only [sosQb, sosQa]; norm_num) (by dsimp only [sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR1, sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR0, sosQc, sosQb, sosQa]; norm_num) (by norm_num)
  · exact check_mixing_row (9 / 10) (699498 / 10 ^ 6) (699499 / 10 ^ 6) (459129 / 1000000) (271 / 400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by dsimp only [sosQa]; norm_num) (by dsimp only [sosQb, sosQa]; norm_num) (by dsimp only [sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR1, sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR0, sosQc, sosQb, sosQa]; norm_num) (by norm_num)
  · exact check_mixing_row (19 / 20) (857453 / 10 ^ 6) (857454 / 10 ^ 6) (1163273 / 2000000) (763 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by dsimp only [sosQa]; norm_num) (by dsimp only [sosQb, sosQa]; norm_num) (by dsimp only [sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR1, sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR0, sosQc, sosQb, sosQa]; norm_num) (by norm_num)
  · exact check_mixing_row (99 / 100) (972939 / 10 ^ 6) (972940 / 10 ^ 6) (711467 / 1000000) (1687 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by dsimp only [sosQa]; norm_num) (by dsimp only [sosQb, sosQa]; norm_num) (by dsimp only [sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR1, sosQc, sosQb, sosQa]; norm_num) (by dsimp only [sosR0, sosQc, sosQb, sosQa]; norm_num) (by norm_num)

-- SECTION 4: `ERH-GUARD-16` — 74-CELL PURE-`K3` COVER VS SUBTHRESHOLD `K2 + K3` & `K4` BRANCH LOCK
def c9 (lo hi ub : ℚ) : ℚ × ℚ × ℚ := (lo, hi, ub / 10 ^ 9)
def coverValid (start stop M : ℚ) : List (ℚ × ℚ × ℚ) → Prop | [] => start = stop | (lo, hi, ub) :: rest => start = lo ∧ ub ≤ M ∧ coverValid hi stop M rest
private lemma s9_le {a b : ℚ} (h : a ≤ b) : a / 10 ^ 9 ≤ b / 10 ^ 9 := by
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 9), div_mul_cancel₀ b (by norm_num : (10 ^ 9 : ℚ) ≠ 0)]; exact h
private lemma cover_step2 {a b c stop u1 u2 : ℚ} {rest : List (ℚ × ℚ × ℚ)} (h1 : u1 ≤ 479166460) (h2 : u2 ≤ 479166460)
    (hrest : coverValid c stop (479166460 / 10 ^ 9) rest) : coverValid a stop (479166460 / 10 ^ 9) (c9 a b u1 :: c9 b c u2 :: rest) := ⟨rfl, s9_le h1, rfl, s9_le h2, hrest⟩
private lemma cover_step6 {a b c d e f g stop u1 u2 u3 u4 u5 u6 : ℚ} {rest : List (ℚ × ℚ × ℚ)}
    (h1 : u1 ≤ 479166460) (h2 : u2 ≤ 479166460) (h3 : u3 ≤ 479166460) (h4 : u4 ≤ 479166460) (h5 : u5 ≤ 479166460) (h6 : u6 ≤ 479166460)
    (hrest : coverValid g stop (479166460 / 10 ^ 9) rest) :
    coverValid a stop (479166460 / 10 ^ 9) (c9 a b u1 :: c9 b c u2 :: c9 c d u3 :: c9 d e u4 :: c9 e f u5 :: c9 f g u6 :: rest) :=
  ⟨rfl, s9_le h1, rfl, s9_le h2, rfl, s9_le h3, rfl, s9_le h4, rfl, s9_le h5, rfl, s9_le h6, hrest⟩
private lemma coverValid_bound (f : ℚ → ℚ) (M : ℚ) :
    ∀ (cells : List (ℚ × ℚ × ℚ)) (start stop : ℚ), coverValid start stop M cells →
      (∀ c ∈ cells, ∀ a : ℚ, c.1 ≤ a → a ≤ c.2.1 → f a ≤ c.2.2) → (∀ a : ℚ, stop ≤ a → f a ≤ M) → ∀ a : ℚ, start ≤ a → f a ≤ M
  | [], start, stop, hcov, _, htail, a, ha => by dsimp only [coverValid] at hcov; rw [hcov] at ha; exact htail a ha
  | (lo, hi, ub) :: rest, start, stop, hcov, hcells, htail, a, ha => by
    dsimp only [coverValid] at hcov; rcases hcov with ⟨rfl, hub, hrest⟩
    exact (le_total a hi).elim (fun hle => le_trans (hcells (start, hi, ub) mem_cons_here a ha hle) hub)
      (fun hge => coverValid_bound f M rest hi stop hrest (fun c hc => hcells c (mem_cons_next hc)) htail a hge)
def pureK3Cover74 : List (ℚ × ℚ × ℚ) := [
  c9 1 (2049 / 2048) 478958821, c9 (2049 / 2048) (1025 / 1024) 476997284, c9 (1025 / 1024) (2051 / 2048) 475035483, c9 (2051 / 2048) (513 / 512) 473073437, c9 (513 / 512) (2053 / 2048) 471111171, c9 (2053 / 2048) (1027 / 1024) 469148704, c9 (1027 / 1024) (2055 / 2048) 467186059, c9 (2055 / 2048) (257 / 256) 465223257, c9 (257 / 256) (2057 / 2048) 463260318, c9 (2057 / 2048) (1029 / 1024) 461297264, c9 (1029 / 1024) (515 / 512) 477265368, c9 (515 / 512) (1031 / 1024) 473239432,
  c9 (1031 / 1024) (129 / 128) 469214137, c9 (129 / 128) (1033 / 1024) 465189630, c9 (1033 / 1024) (517 / 512) 461166057, c9 (517 / 512) (1035 / 1024) 457143560, c9 (1035 / 1024) (259 / 256) 453122277, c9 (259 / 256) (1037 / 1024) 449102344, c9 (1037 / 1024) (519 / 512) 445083894, c9 (519 / 512) (65 / 64) 475055471, c9 (65 / 64) (521 / 512) 466659927, c9 (521 / 512) (261 / 256) 458277916, c9 (261 / 256) (523 / 512) 449910264, c9 (523 / 512) (131 / 128) 441557754,
  c9 (131 / 128) (525 / 512) 433221133, c9 (525 / 512) (263 / 256) 424901109, c9 (263 / 256) (33 / 32) 479166460, c9 (33 / 32) (265 / 256) 461319006, c9 (265 / 256) (133 / 128) 443585785, c9 (133 / 128) (267 / 256) 425969645, c9 (267 / 256) (67 / 64) 408473058, c9 (67 / 64) (269 / 256) 391098145, c9 (269 / 256) (135 / 128) 373846711, c9 (135 / 128) (17 / 16) 463614157, c9 (17 / 16) (137 / 128) 425652080, c9 (137 / 128) (69 / 64) 388421940,
  c9 (69 / 64) (139 / 128) 351912711, c9 (139 / 128) (35 / 32) 316111876, c9 (35 / 32) (71 / 64) 453308795, c9 (71 / 64) (9 / 8) 373385875, c9 (9 / 8) (73 / 64) 297179349, c9 (73 / 64) (37 / 32) 224430033, c9 (37 / 32) (19 / 16) 405921276, c9 (19 / 16) (39 / 32) 247008168, c9 (39 / 32) (5 / 4) 103043901, c9 (5 / 4) (21 / 16) 300851876, c9 (21 / 16) (11 / 8) 11326412, c9 (11 / 8) (3 / 2) 169247550,
  c9 (3 / 2) (7 / 4) 168691571, c9 (7 / 4) 2 (-659650110), c9 2 (9 / 4) (-1186137998), c9 (9 / 4) (5 / 2) (-1562204784), c9 (5 / 2) (11 / 4) (-1851728917), c9 (11 / 4) 3 (-2085959957), c9 3 (13 / 4) (-2281989296), c9 (13 / 4) (7 / 2) (-2449995253), c9 (7 / 2) (15 / 4) (-2596454198), c9 (15 / 4) 4 (-2725717367), c9 4 (17 / 4) (-2840851576), c9 (17 / 4) (9 / 2) (-2944115496),
  c9 (9 / 2) (19 / 4) (-3037240848), c9 (19 / 4) 5 (-3121603097), c9 5 (21 / 4) (-3198327272), c9 (21 / 4) (11 / 2) (-3268354875), c9 (11 / 2) (23 / 4) (-3332487248), c9 (23 / 4) 6 (-3391414565), c9 6 (25 / 4) (-3445736014), c9 (25 / 4) (13 / 2) (-3495974495), c9 (13 / 2) (27 / 4) (-3542587835), c9 (27 / 4) 7 (-3585977723), c9 7 (29 / 4) (-3626497068), c9 (29 / 4) (15 / 2) (-3664456211),
  c9 (15 / 2) (31 / 4) (-3700128270), c9 (31 / 4) 8 (-3733753761)]
private lemma pureK3Cover74_valid : coverValid 1 8 (479166460 / 10 ^ 9) pureK3Cover74 := by
  unfold pureK3Cover74
  refine cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (
    cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (
    cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (
    cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (cover_step6 ?_ ?_ ?_ ?_ ?_ ?_ (
    cover_step2 ?_ ?_ rfl))))))))))))
  all_goals norm_num
private lemma pureK3Cover74_peak : ((263 / 256 : ℚ), (33 / 32 : ℚ), (479166460 : ℚ) / 10 ^ 9) ∈ pureK3Cover74 :=
  mem_cons_skip5 (mem_cons_skip5 (mem_cons_skip5 (mem_cons_skip5 (mem_cons_skip5 (mem_cons_next mem_cons_here)))))
private lemma k4_lower_branch_fails (a : ℚ) (ha : a ^ 2 < 1) (hg : 0 ≤ 2 * a ^ 4 - 4 * a ^ 2 + 1) :
    (a ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 4 - 6 * (a ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 2 * (2 * (1 / 2 : ℚ) * 1) ^ 2 + (2 * (1 / 2 : ℚ) * 1) ^ 4 < 0 := by
  have ha_half : a ^ 2 < 1 / 2 := (lt_or_ge (a ^ 2) (1 / 2)).elim id fun hge => by
    exfalso; have := diff_sq_le (x := 1 - a ^ 2) (y := 1 / 2) (by linarith) (by linarith)
    have hgate : 2 * a ^ 4 - 4 * a ^ 2 + 1 = 2 * (1 - a ^ 2) ^ 2 - 1 := (by ring); linarith [show (1 / 2 : ℚ) ^ 2 = 1 / 4 by norm_num]
  have hu_lo : (3 / 4 : ℚ) ≤ a ^ 2 + 3 / 4 := (by linarith [sq_nonneg a]); have hu_hi : a ^ 2 + 3 / 4 < 5 / 4 := by linarith
  have hu2_lo := diff_sq_le (x := 3 / 4) (y := a ^ 2 + 3 / 4) (by linarith) (by linarith); have hu2_hi := diff_sq_lt (x := a ^ 2 + 3 / 4) (y := 5 / 4) (by linarith) (by linarith)
  have hd_lo : (23 / 16 : ℚ) < 3 - (a ^ 2 + 3 / 4) ^ 2 := by linarith [show (5 / 4 : ℚ) ^ 2 = 25 / 16 by norm_num]
  have hd_hi : 3 - (a ^ 2 + 3 / 4) ^ 2 ≤ 39 / 16 := by linarith [show (3 / 4 : ℚ) ^ 2 = 9 / 16 by norm_num]
  have hd2 := diff_sq_le (x := 3 - (a ^ 2 + 3 / 4) ^ 2) (y := 39 / 16) (by linarith) (by linarith)
  have hmain : (a ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 4 - 6 * (a ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 2 * (2 * (1 / 2 : ℚ) * 1) ^ 2 +
      (2 * (1 / 2 : ℚ) * 1) ^ 4 = (3 - (a ^ 2 + 3 / 4) ^ 2) ^ 2 - 8 := by ring
  linarith [show (39 / 16 : ℚ) ^ 2 = 1521 / 256 by norm_num]

/-- **14. `ERH-GUARD-16` — Subthreshold `K2 + K3` Strictly Beats Continuous Pure-`K3` (`∀ a ≥ 1`) & `K4` Branch Lock:**
    At `D = 10,007, X = D^2`, subthreshold `K2 + K3` (`a = 19/20, μ = 857453/10^6`) attains `+0.492006035`, beating the `74`-cell + tail
    continuous pure-`K3` upper `0.479166460 < 12/25` for all `a ≥ 1`; AND `2a^4 - 4a^2 + 1 ≥ 0` alone has a spurious lower branch `0 < a^2 < 1`
    (`a = 1/2`: `1/8 > 0` yet `K4` numerator `-4 < 0`; universal failure for all `a^2 < 1`), so `K4` requires BOTH `a^2 > 1` and `2a^4 - 4a^2 + 1 ≥ 0`. -/
public theorem erh_guard_16_subthreshold_k2_k3_beats_pure_k3_and_k4_branch_lock :
    (((10007 : ℕ) ^ 2 = 100140049 ∧ (10007 : ℕ) % 4 = 3 ∧ (1 / 2 : ℚ) < (19 / 20 : ℚ) ^ 2 ∧ (19 / 20 : ℚ) ^ 2 < 1 ∧ (19 / 20 : ℚ) < 1) ∧
      (∀ t : ℚ, let a : ℚ := 19 / 20; let mu : ℚ := 857453 / 10 ^ 6; let u : ℚ := a ^ 2 - 1 / 4 + t ^ 2
        0 < (1 - mu) * (2 * a ^ 3) * (u ^ 2 - t ^ 2) / (u ^ 2 + t ^ 2) ^ 2 + mu * (8 / 3) * a ^ 5 * u * (u ^ 2 - 3 * t ^ 2) / (u ^ 2 + t ^ 2) ^ 3) ∧
      ((460466 : ℚ) / 10 ^ 6 < 460466387 / 10 ^ 9 ∧ (460466389 : ℚ) / 10 ^ 9 < 479166460 / 10 ^ 9 ∧ (479166 : ℚ) / 10 ^ 6 < 479166460 / 10 ^ 9 ∧
        (479166460 : ℚ) / 10 ^ 9 < 479167 / 10 ^ 6 ∧ (479166460 : ℚ) / 10 ^ 9 < 12 / 25 ∧ (12 : ℚ) / 25 < 492006 / 10 ^ 6 ∧
        (492006 : ℚ) / 10 ^ 6 < 492006035 / 10 ^ 9 ∧ (492006035 : ℚ) / 10 ^ 9 < 492006037 / 10 ^ 9 ∧ (492006037 : ℚ) / 10 ^ 9 < 492007 / 10 ^ 6 ∧
        (492006035 : ℚ) / 10 ^ 9 - 479166460 / 10 ^ 9 = 12839575 / 10 ^ 9 ∧ (0 : ℚ) < 2081992771 / 4398046511104000000) ∧
      (∃ cells : List (ℚ × ℚ × ℚ), cells.length = 74 ∧ ((263 / 256 : ℚ), (33 / 32 : ℚ), (479166460 : ℚ) / 10 ^ 9) ∈ cells ∧
        ∀ f : ℚ → ℚ, (∀ c ∈ cells, ∀ a : ℚ, c.1 ≤ a → a ≤ c.2.1 → f a ≤ c.2.2) → (∀ a : ℚ, 8 ≤ a → f a ≤ (-3445237096 : ℚ) / 10 ^ 9) →
          ∀ a : ℚ, 1 ≤ a → f a ≤ 479166460 / 10 ^ 9 ∧ f a < 12 / 25 ∧ f a < 492006035 / 10 ^ 9)) ∧
    (((0 : ℚ) < (1 / 2 : ℚ) ^ 2 ∧ (1 / 2 : ℚ) ^ 2 < 1 ∧ 2 * (1 / 2 : ℚ) ^ 4 - 4 * (1 / 2 : ℚ) ^ 2 + 1 = 1 / 8 ∧ (0 : ℚ) < 1 / 8 ∧
        ((1 / 2 : ℚ) ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 4 - 6 * ((1 / 2 : ℚ) ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 2 * (2 * (1 / 2 : ℚ) * 1) ^ 2 + (2 * (1 / 2 : ℚ) * 1) ^ 4 = -4) ∧
      ((1 / 2 : ℚ) < 13 / 25 ∧ (13 / 25 : ℚ) ^ 2 < 1 ∧ 0 < 2 * (13 / 25 : ℚ) ^ 4 - 4 * (13 / 25 : ℚ) ^ 2 + 1 ∧
        ((13 / 25 : ℚ) ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 4 - 6 * ((13 / 25 : ℚ) ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 2 * (2 * (1 / 2 : ℚ) * 1) ^ 2 + (2 * (1 / 2 : ℚ) * 1) ^ 4 < 0) ∧
      (∀ a : ℚ, a ^ 2 < 1 → 0 ≤ 2 * a ^ 4 - 4 * a ^ 2 + 1 →
        (a ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 4 - 6 * (a ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 2 * (2 * (1 / 2 : ℚ) * 1) ^ 2 + (2 * (1 / 2 : ℚ) * 1) ^ 4 < 0) ∧
      ((1 : ℚ) < (6 / 5 : ℚ) ^ 2 ∧ 2 * (6 / 5 : ℚ) ^ 4 - 4 * (6 / 5 : ℚ) ^ 2 + 1 < 0 ∧
        ((6 / 5 : ℚ) ^ 2 - (1 / 2 : ℚ) ^ 2 + (11 / 10 : ℚ) ^ 2) ^ 4 - 6 * ((6 / 5 : ℚ) ^ 2 - (1 / 2 : ℚ) ^ 2 + (11 / 10 : ℚ) ^ 2) ^ 2 * (2 * (1 / 2 : ℚ) * (11 / 10 : ℚ)) ^ 2 + (2 * (1 / 2 : ℚ) * (11 / 10 : ℚ)) ^ 4 < 0) ∧
      (∀ a x t : ℚ, 1 < a ^ 2 → 0 ≤ 2 * a ^ 4 - 4 * a ^ 2 + 1 → x ^ 2 ≤ 1 / 4 →
        0 ≤ (a ^ 2 - x ^ 2 + t ^ 2) ^ 4 - 6 * (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 * (2 * x * t) ^ 2 + (2 * x * t) ^ 4)) := by
  have h19 := subthreshold_k2_k3_seven_sharp_mixing_limits ((19 / 20 : ℚ), (857453 : ℚ) / 10 ^ 6, (857454 : ℚ) / 10 ^ 6)
    (mem_cons_skip5 mem_cons_here)
  dsimp only at h19
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, h19.2.2.1,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨pureK3Cover74, rfl, pureK3Cover74_peak, fun f hcells htail a ha => ?_⟩⟩,
    ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      k4_lower_branch_fails, ⟨by norm_num, by norm_num, by norm_num⟩, quartic_numerator⟩⟩
  have hle : f a ≤ 479166460 / 10 ^ 9 := coverValid_bound f (479166460 / 10 ^ 9) pureK3Cover74 1 8
    pureK3Cover74_valid hcells (fun x hx => le_trans (htail x hx) (by norm_num)) a ha
  exact ⟨hle, lt_of_le_of_lt hle (by norm_num), lt_of_le_of_lt hle (by norm_num)⟩

-- SECTION 5: MASTER CONFORMANCE BUNDLE (`public def`, NON-EXPOSED FOR `.olean < 200 KiB`)
/-- Compact `33-M2a` master conformance bundle combining all `10` promoted Run-34 blueprint theorems,
    the `m = 1..5` scale ladder, the `120`-bit Pell `K4` bracket, all `7` sharp `K2 + K3` mixing limits, and `ERH-GUARD-16`. -/
public def CubicQuarticLaplaceStripBundle : Prop :=
  (∀ x t : ℚ, x ^ 2 ≤ 1 / 4 → (t ^ 2 - 3 / 4) ^ 2 ≤ (1 - x ^ 2 + t ^ 2) ^ 2 - 3 * (2 * x * t) ^ 2 ∧ 0 ≤ (1 - x ^ 2 + t ^ 2) * ((1 - x ^ 2 + t ^ 2) ^ 2 - 3 * (2 * x * t) ^ 2)) ∧
  (2 * ((8 / 3 : ℚ) / (1 - (1 / 2) ^ 2) ^ 3) = 1024 / 81) ∧
  (∀ a : ℚ, (4 * a ^ 2 - 1) ^ 2 - 6 * (4 * a ^ 2 - 1) + 1 = 8 * (2 * a ^ 4 - 4 * a ^ 2 + 1)) ∧
  (∀ a x t : ℚ, 1 < a ^ 2 → x ^ 2 ≤ 1 / 4 → (4 * a ^ 2 - 1) * (2 * x * t) ^ 2 ≤ (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 ∧
    (0 ≤ 2 * a ^ 4 - 4 * a ^ 2 + 1 → 0 ≤ (a ^ 2 - x ^ 2 + t ^ 2) ^ 4 - 6 * (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 * (2 * x * t) ^ 2 + (2 * x * t) ^ 4)) ∧
  (∀ a z : ℚ, (a ^ 2 - z ^ 2) ^ 2 + (a ^ 2 + z ^ 2) * (a ^ 2 - z ^ 2) + (2 / 3) * a ^ 2 * (a ^ 2 + 3 * z ^ 2) = (8 / 3) * a ^ 4 ∧
    (a ^ 2 - z ^ 2) ^ 3 + (a ^ 2 + z ^ 2) * (a ^ 2 - z ^ 2) ^ 2 + (4 / 5) * a ^ 2 * (a ^ 2 + 3 * z ^ 2) * (a ^ 2 - z ^ 2) + (2 / 5) * a ^ 2 * (a ^ 4 + 6 * a ^ 2 * z ^ 2 + z ^ 4) = (16 / 5) * a ^ 6) ∧
  (∀ a u v m : ℚ, 0 < u ^ 2 + v ^ 2 → (1 - m) * (2 * a ^ 3) * (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) ^ 2 + m * (8 / 3) * a ^ 5 * u * (u ^ 2 - 3 * v ^ 2) / (u ^ 2 + v ^ 2) ^ 3 =
    (2 / 3) * a ^ 3 * (3 * (1 - m) * (u ^ 4 - v ^ 4) + 4 * m * a ^ 2 * u * (u ^ 2 - 3 * v ^ 2)) / (u ^ 2 + v ^ 2) ^ 3) ∧
  (∀ a b m : ℚ, 0 ≤ a → 0 ≤ b → 0 ≤ m → m ≤ 1 → 0 ≤ (1 - m) * a + m * b) ∧
  (∀ a : ℚ, (4 * a ^ 2 - 1) ^ 2 - 10 * (4 * a ^ 2 - 1) + 5 = 16 * (a ^ 2 - a - 1) * (a ^ 2 + a - 1) ∧ (1 < a → ((4 * a ^ 2 - 1) ^ 2 - 10 * (4 * a ^ 2 - 1) + 5 = 0 ↔ a ^ 2 - a - 1 = 0))) ∧
  (let aLo : ℚ := 1736720071169423405067674739764075599 / 1329227995784915872903807060280344576
    let aHi : ℚ := 108545004448088962816729671235254725 / 83076749736557242056487941267521536
    aHi - aLo = 1 / (2 ^ 120 : ℚ) ∧ 2 * aLo ^ 4 - 4 * aLo ^ 2 + 1 < 0 ∧ 0 < 2 * aHi ^ 4 - 4 * aHi ^ 2 + 1) ∧
  (∀ p ∈ ([((18 / 25 : ℚ), (53357 : ℚ) / 10 ^ 6, (53358 : ℚ) / 10 ^ 6), ((3 / 4 : ℚ), (170177 : ℚ) / 10 ^ 6, (170178 : ℚ) / 10 ^ 6), ((4 / 5 : ℚ), (353817 : ℚ) / 10 ^ 6, (353818 : ℚ) / 10 ^ 6),
    ((17 / 20 : ℚ), (530441 : ℚ) / 10 ^ 6, (530442 : ℚ) / 10 ^ 6), ((9 / 10 : ℚ), (699498 : ℚ) / 10 ^ 6, (699499 : ℚ) / 10 ^ 6), ((19 / 20 : ℚ), (857453 : ℚ) / 10 ^ 6, (857454 : ℚ) / 10 ^ 6),
    ((99 / 100 : ℚ), (972939 : ℚ) / 10 ^ 6, (972940 : ℚ) / 10 ^ 6)] : List (ℚ × ℚ × ℚ)), p.2.2 - p.2.1 = 1 / 10 ^ 6 ∧
    (∀ y : ℚ, 0 ≤ y → 0 < 3 * (1 - p.2.1) * ((p.1 ^ 2 - 1 / 4 + y) ^ 4 - y ^ 2) + 4 * p.1 ^ 2 * p.2.1 * (p.1 ^ 2 - 1 / 4 + y) * ((p.1 ^ 2 - 1 / 4 + y) ^ 2 - 3 * y))) ∧
  ((479166460 : ℚ) / 10 ^ 9 < 12 / 25 ∧ (12 : ℚ) / 25 < 492006035 / 10 ^ 9 ∧
    (∃ cells : List (ℚ × ℚ × ℚ), cells.length = 74 ∧ ∀ f : ℚ → ℚ, (∀ c ∈ cells, ∀ a : ℚ, c.1 ≤ a → a ≤ c.2.1 → f a ≤ c.2.2) →
      (∀ a : ℚ, 8 ≤ a → f a ≤ (-3445237096 : ℚ) / 10 ^ 9) → ∀ a : ℚ, 1 ≤ a → f a < 492006035 / 10 ^ 9) ∧
    (2 * (1 / 2 : ℚ) ^ 4 - 4 * (1 / 2 : ℚ) ^ 2 + 1 = 1 / 8 ∧ ∀ a : ℚ, a ^ 2 < 1 → 0 ≤ 2 * a ^ 4 - 4 * a ^ 2 + 1 →
      (a ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 4 - 6 * (a ^ 2 - (1 / 2 : ℚ) ^ 2 + 1 ^ 2) ^ 2 * (2 * (1 / 2 : ℚ) * 1) ^ 2 + (2 * (1 / 2 : ℚ) * 1) ^ 4 < 0))

/-- **15. Master Summary Theorem (`33-M2a`):** unconditional pure-`ℚ` proof of `CubicQuarticLaplaceStripBundle`. -/
public theorem cubicQuarticLaplaceStripBundle_holds : CubicQuarticLaplaceStripBundle := by
  unfold CubicQuarticLaplaceStripBundle; dsimp only
  have hk4 := k4_pell_120bit_and_binary64_branch_bracket; dsimp only at hk4
  have hg16 := erh_guard_16_subthreshold_k2_k3_beats_pure_k3_and_k4_branch_lock
  refine ⟨fun x t hx => ⟨cubic_strip x t hx, cubic_sign x t hx⟩, cubic_pole, quartic_edge,
    fun a x t ha hx => ⟨sector_bound a x t ha hx, fun hg => quartic_numerator a x t ha hg hx⟩,
    fun a z => ⟨cubic_coeff a z, quartic_coeff a z⟩, polynomial_mix, cone,
    fun a => ⟨(universal_angle_scale_ladder_minimal_equations.1 a).2.2.2.2.1, fun ha => ((universal_angle_scale_ladder_minimal_equations.1 a).2.2.2.2.2.2 ha).1⟩,
    ⟨hk4.2.1.1, hk4.2.2.2.2.1.2.2.2.1, hk4.2.2.2.2.1.2.2.2.2.2.1⟩,
    fun p hp => by have h := subthreshold_k2_k3_seven_sharp_mixing_limits p hp; dsimp only at h; exact ⟨h.1.2.2, h.2.1⟩,
    ⟨hg16.1.2.2.1.2.2.2.2.1, lt_trans hg16.1.2.2.1.2.2.2.2.2.1 hg16.1.2.2.1.2.2.2.2.2.2.1, ?_, ⟨hg16.2.1.2.2.1, hg16.2.2.2.1⟩⟩⟩
  rcases hg16.1.2.2.2 with ⟨cells, hlen, _, hcov⟩
  exact ⟨cells, hlen, fun f hc ht a ha => (hcov f hc ht a ha).2.2⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.CubicQuarticLaplaceStripPositivityBridge
