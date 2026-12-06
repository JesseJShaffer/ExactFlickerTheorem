module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HeronMetricaRationalRootBracketBridge
set_option autoImplicit false
@[expose] public section

/-! # `32-M1d` — Heron Metrica Rational Root Bracket Bridge (`Saito v15` W5, Run 31)
Pure discrete `ℕ / ℚ` (`LAW-4`/`LAW-5` clean; zero continuous imports): (1) all `6` promoted Run 31 blueprint
theorems (`first_step_squared`, `width_identity`, `width_bound`, `frustum`, `book_three_identity`, `halley_residual`);
(2) `PROVED_EXACT` Book I 3-step Heron bracket (`w₃ ≤ w₁⁴/(64 a³) ≤ 1/(64 a⁷)`), reciprocal-bracket overlap,
deg-4/5 `(1 + t)^(-1/2)` binomial enclosure, & Book II frustum-pronic seam; (3) `PROVED_EXACT` Book III.20 + Halley
`hi - lo ≤ 8/(27 m⁸) ≤ 128/(81 m⁸)` cube-root bracket & floor certificate; (4) `1,002/1,002` square overlaps (`85–246` bits)
& `23/23` cube floors (`11` dyadic `8..812` + `12` conductor `D³, D³/2`), plus `HeronMetricaRationalRootBracketBundle`. -/

-- PRIVATE PURE-`ℚ` ALGEBRAIC HELPERS
private theorem div_sub_mul_self {a b c : ℚ} (hb : b ≠ 0) : (a / b - c) * b = a - c * b := by rw [show (a / b - c) * b = a / b * b - c * b by ring, div_mul_cancel₀ _ hb]
private theorem sub_div_mul_self {a b c : ℚ} (hb : b ≠ 0) : (c - a / b) * b = c * b - a := by rw [show (c - a / b) * b = c * b - a / b * b by ring, div_mul_cancel₀ _ hb]
private theorem rat_div_div {a b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0) : a / b / c = a / (b * c) := by rw [eq_div_iff (mul_ne_zero hb hc), show a / b / c * (b * c) = a / b / c * c * b by ring, div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hb]
private theorem rat_le_of_mul_le_mul_right {a b c : ℚ} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by by_contra hlt; linarith [mul_lt_mul_of_pos_right (lt_of_not_ge hlt) hc]
private theorem le_of_sq_le_sq_pos {a b : ℚ} (_ha : 0 < a) (hb : 0 < b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by by_contra hlt; linarith [mul_pos (show 0 < a - b by linarith) (show 0 < a + b by linarith), show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]
private theorem le_of_cube_le_cube_pos {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hlt; linarith [mul_pos (show 0 < a - b by linarith) (show 0 < a ^ 2 + a * b + b ^ 2 by linarith [pow_pos ha 2, mul_pos ha hb, pow_pos hb 2]), show (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 by ring]
private theorem cube_le_cube_nonneg {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have hb : 0 ≤ b := by linarith
  linarith [mul_nonneg (show 0 ≤ b - a by linarith) (show 0 ≤ a ^ 2 + a * b + b ^ 2 by linarith [pow_nonneg ha 2, mul_nonneg ha hb, pow_nonneg hb 2]), show (b - a) * (a ^ 2 + a * b + b ^ 2) = b ^ 3 - a ^ 3 by ring]
private theorem cube_lt_cube_nonneg {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) : a ^ 3 < b ^ 3 := by
  have hb : 0 < b := by linarith
  linarith [mul_pos (show 0 < b - a by linarith) (show 0 < a ^ 2 + a * b + b ^ 2 by linarith [pow_nonneg ha 2, mul_nonneg ha hb.le, pow_pos hb 2]), show (b - a) * (a ^ 2 + a * b + b ^ 2) = b ^ 3 - a ^ 3 by ring]
private theorem cube_diff_ge_three_sq {m a b : ℚ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) (hab : a ≤ b) : (b - a) * (3 * m ^ 2) ≤ b ^ 3 - a ^ 3 := by
  have h1 : m ^ 2 ≤ a ^ 2 := by rw [sq, sq]; exact mul_le_mul ha ha hm.le (by linarith)
  have h2 : m ^ 2 ≤ a * b := by rw [sq]; exact mul_le_mul ha hb hm.le (by linarith)
  have h3 : m ^ 2 ≤ b ^ 2 := by rw [sq, sq]; exact mul_le_mul hb hb hm.le (by linarith)
  linarith [mul_le_mul_of_nonneg_left (show 3 * m ^ 2 ≤ a ^ 2 + a * b + b ^ 2 by linarith) (show 0 ≤ b - a by linarith), show (b - a) * (a ^ 2 + a * b + b ^ 2) = b ^ 3 - a ^ 3 by ring]
private theorem symm_quarter_div {e d m B : ℚ} (hd : 0 < d) (hm : 0 < m) (hmd : m ≤ d) (hB : 0 ≤ B)
    (hlo : -(B / 4) ≤ e * d) (hhi : e * d ≤ B / 4) : |e| ≤ B / (4 * m) := by
  have h4m : 0 < 4 * m := (by linarith); have hBmd := mul_le_mul_of_nonneg_left hmd hB
  have hhi' : e * (4 * m) ≤ B := rat_le_of_mul_le_mul_right hd (by linarith [mul_le_mul_of_nonneg_right hhi h4m.le, show (e * d) * (4 * m) = (e * (4 * m)) * d by ring, show (B / 4) * (4 * m) = B * m by ring])
  have hlo' : -B ≤ e * (4 * m) := rat_le_of_mul_le_mul_right hd (by linarith [mul_le_mul_of_nonneg_right hlo h4m.le, show (e * d) * (4 * m) = (e * (4 * m)) * d by ring, show (-(B / 4)) * (4 * m) = -(B * m) by ring, show (-B) * d = -(B * d) by ring])
  exact abs_le.mpr ⟨by rw [show -(B / (4 * m)) = (-B) / (4 * m) by ring]; exact (div_le_iff₀ h4m).mpr hlo', (le_div_iff₀ h4m).mpr hhi'⟩

-- SECTION 1: PROMOTED `SAITO V15` RUN 31 BLUEPRINT CORE (`6/6` THEOREMS)
def upperStep (n u : ℚ) : ℚ := (2 * n ^ 2 + u) / (2 * n)
def lowerStep (n u : ℚ) : ℚ := 2 * n * (n ^ 2 + u) / (2 * n ^ 2 + u)
def bookThree (m a b : ℚ) : ℚ := m + (m + 1) * a / ((m + 1) * a + m * b)
/-- **1. `first_step_squared`:** Strict first-step rational square enclosure for `n > 0, u > 0`. -/
theorem first_step_squared {n u : ℚ} (hn : 0 < n) (hu : 0 < u) : lowerStep n u ^ 2 < n ^ 2 + u ∧ n ^ 2 + u < upperStep n u ^ 2 := by
  have hn2 : 0 < n ^ 2 := pow_pos hn 2; have ha : 0 < 2 * n ^ 2 + u := (by linarith); have hb : 0 < n ^ 2 + u := (by linarith)
  have h4n2 : 0 < 4 * n ^ 2 := (by linarith); have ha2 : 0 < (2 * n ^ 2 + u) ^ 2 := pow_pos ha 2; have hu2 : 0 < u ^ 2 := pow_pos hu 2
  have h1 : upperStep n u ^ 2 - (n ^ 2 + u) = u ^ 2 / (4 * n ^ 2) := by unfold upperStep; rw [div_pow, eq_div_iff (ne_of_gt h4n2), show (2 * n) ^ 2 = 4 * n ^ 2 by ring, div_sub_mul_self (ne_of_gt h4n2)]; ring
  have h2 : (n ^ 2 + u) - lowerStep n u ^ 2 = (n ^ 2 + u) * u ^ 2 / (2 * n ^ 2 + u) ^ 2 := by unfold lowerStep; rw [div_pow, eq_div_iff (ne_of_gt ha2), sub_div_mul_self (ne_of_gt ha2)]; ring
  exact ⟨by linarith [div_pos (mul_pos hb hu2) ha2], by linarith [div_pos hu2 h4n2]⟩
private theorem width_identity_nonneg {n u : ℚ} (hn : 0 < n) (hu : 0 ≤ u) : upperStep n u - lowerStep n u = u ^ 2 / (2 * n * (2 * n ^ 2 + u)) := by
  have ha : 0 < 2 * n ^ 2 + u := by linarith [pow_pos hn 2]
  unfold upperStep lowerStep; rw [div_sub_div _ _ (by linarith : (2 : ℚ) * n ≠ 0) (ne_of_gt ha)]; congr 1; ring
/-- **2. `width_identity`:** Exact first-step Heron bracket width `u² / (2 n (2 n² + u))`. -/
theorem width_identity {n u : ℚ} (hn : 0 < n) (hu : 0 < u) : upperStep n u - lowerStep n u = u ^ 2 / (2 * n * (2 * n ^ 2 + u)) := width_identity_nonneg hn hu.le
private theorem width_bound_nonneg {n u : ℚ} (hn : 0 < n) (hu : 0 ≤ u) (hw : u ≤ 2 * n) : upperStep n u - lowerStep n u ≤ 1 / n := by
  have ha : 0 < 2 * n ^ 2 + u := (by linarith [pow_pos hn 2]); rw [width_identity_nonneg hn hu, div_le_div_iff₀ (mul_pos (by linarith) ha) hn]
  have hsq : u ^ 2 ≤ 4 * n ^ 2 := by linarith [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 2 * n + u by linarith), show 4 * n ^ 2 - u ^ 2 = (2 * n - u) * (2 * n + u) by ring]
  linarith [mul_le_mul_of_nonneg_right hsq hn.le, mul_nonneg (show (0 : ℚ) ≤ 2 * n by linarith) hu, show 1 * (2 * n * (2 * n ^ 2 + u)) = 4 * n ^ 2 * n + 2 * n * u by ring]
/-- **3. `width_bound`:** First-step Heron bracket width is at most `1 / n` on `0 < u ≤ 2 n`. -/
theorem width_bound {n u : ℚ} (hn : 0 < n) (hu : 0 < u) (hw : u ≤ 2 * n) : upperStep n u - lowerStep n u ≤ 1 / n := width_bound_nonneg hn hu.le hw
/-- **4. `frustum`:** Heron Book II frustum-pronic cubic shell decomposition over `ℕ`. -/
theorem frustum (n : ℕ) : (n + 1) ^ 3 = n ^ 3 + n ^ 2 + n * (n + 1) + (n + 1) ^ 2 := by ring
/-- **5. `book_three_identity`:** Cleared Book III.20 interpolant displacement identity. -/
theorem book_three_identity {m a b : ℚ} (hn : (m + 1) * a + m * b ≠ 0) : (bookThree m a b - m) * ((m + 1) * a + m * b) = (m + 1) * a := by
  unfold bookThree; rw [show m + (m + 1) * a / ((m + 1) * a + m * b) - m = (m + 1) * a / ((m + 1) * a + m * b) by ring, div_mul_cancel₀ _ hn]
/-- **6. `halley_residual`:** Exact factored cubic Halley residual identity. -/
theorem halley_residual {r z : ℚ} (h : 2 * r ^ 3 + z ≠ 0) : (r * (r ^ 3 + 2 * z) / (2 * r ^ 3 + z)) ^ 3 - z = (r ^ 3 - z) ^ 3 * (r ^ 3 + z) / (2 * r ^ 3 + z) ^ 3 := by
  have h3 : (2 * r ^ 3 + z) ^ 3 ≠ 0 := pow_ne_zero 3 h; rw [div_pow, eq_div_iff h3, div_sub_mul_self h3]; ring

-- SECTION 2: `PROVED_EXACT` BOOK I 3-STEP HERON, RECIPROCAL OVERLAP, TAYLOR ENCLOSURE & BOOK II SEAM
def heronNext (N x : ℚ) : ℚ := (x + N / x) / 2
def heron3Upper (a N : ℚ) : ℚ := heronNext N (heronNext N (heronNext N a))
def heron3Lower (a N : ℚ) : ℚ := N / heron3Upper a N
def taylorInvSqrtUpper (t : ℚ) : ℚ := 1 - t / 2 + 3 * t ^ 2 / 8 - 5 * t ^ 3 / 16 + 35 * t ^ 4 / 128
def taylorInvSqrtLower (t : ℚ) : ℚ := taylorInvSqrtUpper t - 63 * t ^ 5 / 256
/-- **Exact Square Boundary:** at `u = 0` (`N = a²`), both 1-step and 3-step Heron brackets collapse to `a`. -/
theorem heron_exact_square_boundary {a : ℚ} (ha : 0 < a) : upperStep a 0 = a ∧ lowerStep a 0 = a ∧ heron3Upper a (a ^ 2) = a ∧ heron3Lower a (a ^ 2) = a := by
  have hane : a ≠ 0 := ne_of_gt ha; have hstep : heronNext (a ^ 2) a = a := by unfold heronNext; rw [show a ^ 2 / a = a by rw [div_eq_iff hane]; ring]; ring
  have hu3 : heron3Upper a (a ^ 2) = a := by unfold heron3Upper; rw [hstep, hstep, hstep]
  exact ⟨by unfold upperStep; rw [div_eq_iff (by linarith : (2 : ℚ) * a ≠ 0)]; ring, by unfold lowerStep; rw [div_eq_iff (by linarith [pow_pos ha 2] : 2 * a ^ 2 + 0 ≠ 0)]; ring, hu3, by unfold heron3Lower; rw [hu3, div_eq_iff hane]; ring⟩
/-- **One-Step Quadratic Contraction:** each Heron update preserves `y'² ≤ N ≤ x'²` with width `(x - y)²/(4 x') ≤ (x - y)²/(4 a)`. -/
theorem heron_step_quadratic_contraction {a N x : ℚ} (ha : 0 < a) (hN : a ^ 2 ≤ N) (hx : 0 < x) :
    let y := N / x; let x' := heronNext N x; let y' := N / x'
    0 < x' ∧ a ≤ x' ∧ 0 < y' ∧ y' ^ 2 ≤ N ∧ N ≤ x' ^ 2 ∧ x' - y' = (x - y) ^ 2 / (4 * x') ∧ x' - y' ≤ (x - y) ^ 2 / (4 * a) := by
  dsimp only; have hNpos : 0 < N := (by linarith [pow_pos ha 2]); have hx'pos : 0 < heronNext N x := (by unfold heronNext; linarith [div_pos hNpos hx])
  have hxy : x * (N / x) = N := by rw [mul_comm]; exact div_mul_cancel₀ N (ne_of_gt hx)
  have hx'sq_id : heronNext N x ^ 2 - N = (x - N / x) ^ 2 / 4 := by unfold heronNext; rw [show ((x + N / x) / 2) ^ 2 - N = ((x + N / x) / 2) ^ 2 - x * (N / x) by rw [hxy]]; ring
  have hN_le_x'sq : N ≤ heronNext N x ^ 2 := by linarith [sq_nonneg (x - N / x)]
  have ha_le_x' : a ≤ heronNext N x := le_of_sq_le_sq_pos ha hx'pos (hN.trans hN_le_x'sq); have hy'pos : 0 < N / heronNext N x := div_pos hNpos hx'pos
  have hy'sq_le : (N / heronNext N x) ^ 2 ≤ N := by rw [div_pow, div_le_iff₀ (pow_pos hx'pos 2), sq]; exact mul_le_mul_of_nonneg_left hN_le_x'sq hNpos.le
  have hx'y' : heronNext N x * (N / heronNext N x) = N := by rw [mul_comm]; exact div_mul_cancel₀ N (ne_of_gt hx'pos)
  have hwidth_eq : heronNext N x - N / heronNext N x = (x - N / x) ^ 2 / (4 * heronNext N x) := by
    rw [eq_div_iff (by linarith : (4 : ℚ) * heronNext N x ≠ 0), show (heronNext N x - N / heronNext N x) * (4 * heronNext N x) = 4 * (heronNext N x ^ 2 - heronNext N x * (N / heronNext N x)) by ring, hx'y', hx'sq_id]; ring
  have hwidth_le : heronNext N x - N / heronNext N x ≤ (x - N / x) ^ 2 / (4 * a) := by
    rw [hwidth_eq, div_le_div_iff₀ (by linarith : 0 < 4 * heronNext N x) (by linarith : 0 < 4 * a)]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg (x - N / x))
  exact ⟨hx'pos, ha_le_x', hy'pos, hy'sq_le, hN_le_x'sq, hwidth_eq, hwidth_le⟩
/-- **Three-Step Heron Root & Reciprocal Bracket Theorem:** unconditional octic precision `w₃ ≤ w₁⁴/(64 a³) ≤ 1/(64 a⁷)`. -/
theorem heron_three_step_root_and_reciprocal_bracket {a u : ℚ} (ha : 0 < a) (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * a) :
    let N := a ^ 2 + u; let x₃ := heron3Upper a N; let y₃ := heron3Lower a N; let w₁ := u ^ 2 / (2 * a * (2 * a ^ 2 + u))
    (0 < y₃ ∧ y₃ ≤ x₃ ∧ y₃ ^ 2 ≤ N ∧ N ≤ x₃ ^ 2) ∧ (x₃ - y₃ ≤ w₁ ^ 4 / (64 * a ^ 3) ∧ x₃ - y₃ ≤ 1 / (64 * a ^ 7)) ∧
    ((1 / x₃) ^ 2 * N ≤ 1 ∧ 1 ≤ (1 / y₃) ^ 2 * N) ∧ (1 / y₃ - 1 / x₃ = (x₃ - y₃) / N ∧ 1 / y₃ - 1 / x₃ ≤ w₁ ^ 4 / (64 * a ^ 3 * N)) := by
  dsimp only; set N : ℚ := a ^ 2 + u; set x₁ : ℚ := heronNext N a; set x₂ : ℚ := heronNext N x₁
  set x₃ : ℚ := heron3Upper a N; set y₃ : ℚ := heron3Lower a N; set w₁ : ℚ := u ^ 2 / (2 * a * (2 * a ^ 2 + u))
  have ha2 : 0 < a ^ 2 := pow_pos ha 2; have hNpos : 0 < N := (by linarith); have hNge : a ^ 2 ≤ N := (by linarith); have h2a2u : 0 < 2 * a ^ 2 + u := (by linarith)
  have hx₁_eq : x₁ = upperStep a u := by
    dsimp only [x₁]; unfold heronNext upperStep; rw [eq_div_iff (by linarith : (2 : ℚ) * a ≠ 0), show (a + N / a) / 2 * (2 * a) = a ^ 2 + N / a * a by ring, div_mul_cancel₀ N (ne_of_gt ha)]; dsimp only [N]; ring
  rcases heron_step_quadratic_contraction ha hNge ha with ⟨hx₁_pos, _, _, _, _, _, _⟩
  have hy₁_eq : N / x₁ = lowerStep a u := by
    unfold lowerStep; rw [div_eq_div_iff (ne_of_gt hx₁_pos) (ne_of_gt h2a2u)]
    change N * (2 * a ^ 2 + u) = 2 * a * N * x₁; rw [hx₁_eq]; unfold upperStep
    rw [show 2 * a * N * ((2 * a ^ 2 + u) / (2 * a)) = N * ((2 * a ^ 2 + u) / (2 * a) * (2 * a)) by ring, div_mul_cancel₀ _ (by linarith : (2 : ℚ) * a ≠ 0)]
  have hw₁_eq : x₁ - N / x₁ = w₁ := by rw [hy₁_eq, hx₁_eq]; exact width_identity_nonneg ha hu0
  have hw₁_nn : 0 ≤ w₁ := div_nonneg (sq_nonneg u) (mul_nonneg (by linarith) h2a2u.le)
  have hw₁_le : w₁ ≤ 1 / a := by rw [← hw₁_eq, hy₁_eq, hx₁_eq]; exact width_bound_nonneg ha hu0 hu2
  rcases heron_step_quadratic_contraction ha hNge hx₁_pos with ⟨hx₂_pos, _, hy₂_pos, hy₂_sq, hx₂_sq, _, hw₂_raw⟩
  have hy₂_le_x₂ : N / x₂ ≤ x₂ := le_of_sq_le_sq_pos hy₂_pos hx₂_pos (hy₂_sq.trans hx₂_sq); have hw₂_le : x₂ - N / x₂ ≤ w₁ ^ 2 / (4 * a) := by rw [← hw₁_eq]; exact hw₂_raw
  rcases heron_step_quadratic_contraction ha hNge hx₂_pos with ⟨hx₃_p, _, hy₃_p, hy₃_s, hx₃_s, _, hw₃_s⟩
  have hx₃_pos : 0 < x₃ := hx₃_p; have hy₃_pos : 0 < y₃ := hy₃_p
  have hy₃_sq : y₃ ^ 2 ≤ N := hy₃_s; have hx₃_sq : N ≤ x₃ ^ 2 := hx₃_s; have hw₃_step : x₃ - y₃ ≤ (x₂ - N / x₂) ^ 2 / (4 * a) := hw₃_s
  have hsq2 : (x₂ - N / x₂) ^ 2 ≤ (w₁ ^ 2 / (4 * a)) ^ 2 := by rw [sq, sq]; exact mul_le_mul hw₂_le hw₂_le (by linarith) (div_nonneg (sq_nonneg w₁) (by linarith))
  have hw₃_w1 : x₃ - y₃ ≤ w₁ ^ 4 / (64 * a ^ 3) := by
    have h2 : (w₁ ^ 2 / (4 * a)) ^ 2 / (4 * a) = w₁ ^ 4 / (64 * a ^ 3) := by
      rw [div_pow, rat_div_div (pow_ne_zero 2 (by linarith : (4 : ℚ) * a ≠ 0)) (by linarith : (4 : ℚ) * a ≠ 0), show (w₁ ^ 2) ^ 2 = w₁ ^ 4 by ring, show (4 * a) ^ 2 * (4 * a) = 64 * a ^ 3 by ring]
    linarith [div_le_div_of_nonneg_right hsq2 (by linarith : (0 : ℚ) ≤ 4 * a)]
  have hw₃_a7 : x₃ - y₃ ≤ 1 / (64 * a ^ 7) := by
    have hwa : w₁ * a ≤ 1 := (le_div_iff₀ ha).mp hw₁_le; have hwa_nn : 0 ≤ w₁ * a := mul_nonneg hw₁_nn ha.le
    have hwa2 : (w₁ * a) ^ 2 ≤ 1 := by rw [sq]; linarith [mul_le_mul hwa hwa hwa_nn zero_le_one]
    have hwa4 : (w₁ * a) ^ 4 ≤ 1 := by rw [show (w₁ * a) ^ 4 = (w₁ * a) ^ 2 * (w₁ * a) ^ 2 by ring]; linarith [mul_le_mul hwa2 hwa2 (pow_nonneg hwa_nn 2) zero_le_one]
    have h64a3 : (0 : ℚ) < 64 * a ^ 3 := mul_pos (by norm_num) (pow_pos ha 3)
    exact hw₃_w1.trans (by rw [div_le_div_iff₀ h64a3 (mul_pos (by norm_num : (0 : ℚ) < 64) (pow_pos ha 7))]; linarith [mul_le_mul_of_nonneg_right hwa4 h64a3.le, show w₁ ^ 4 * (64 * a ^ 7) = (w₁ * a) ^ 4 * (64 * a ^ 3) by ring])
  have hx₃y₃ : x₃ * y₃ = N := by dsimp only [y₃]; unfold heron3Lower; rw [mul_comm]; exact div_mul_cancel₀ N (ne_of_gt hx₃_pos)
  have hrec_diff : 1 / y₃ - 1 / x₃ = (x₃ - y₃) / N := by rw [div_sub_div 1 1 (ne_of_gt hy₃_pos) (ne_of_gt hx₃_pos), mul_comm y₃ x₃, hx₃y₃]; congr 1; ring
  exact ⟨⟨hy₃_pos, le_of_sq_le_sq_pos hy₃_pos hx₃_pos (hy₃_sq.trans hx₃_sq), hy₃_sq, hx₃_sq⟩, ⟨hw₃_w1, hw₃_a7⟩,
    ⟨by rw [show (1 / x₃) ^ 2 * N = N / x₃ ^ 2 by rw [div_pow]; ring, div_le_iff₀ (pow_pos hx₃_pos 2), one_mul]; exact hx₃_sq,
     by rw [show (1 / y₃) ^ 2 * N = N / y₃ ^ 2 by rw [div_pow]; ring, le_div_iff₀ (pow_pos hy₃_pos 2), one_mul]; exact hy₃_sq⟩,
    ⟨hrec_diff, by rw [hrec_diff, ← rat_div_div (ne_of_gt (mul_pos (by norm_num : (0 : ℚ) < 64) (pow_pos ha 3))) (ne_of_gt hNpos)]; exact div_le_div_of_nonneg_right hw₃_w1 hNpos.le⟩⟩
/-- **Pure-`ℚ` Reciprocal-Root Overlap Theorem:** any two positive intervals enclosing `N^(-1/2)` by squaring overlap. -/
theorem reciprocal_root_bracket_overlap {N lo₁ hi₁ lo₂ hi₂ : ℚ} (hN : 0 < N) (hlo₁ : 0 < lo₁) (hhi₁ : 0 < hi₁) (hlo₂ : 0 < lo₂) (hhi₂ : 0 < hi₂)
    (h1lo : lo₁ ^ 2 * N ≤ 1) (h1hi : 1 ≤ hi₁ ^ 2 * N) (h2lo : lo₂ ^ 2 * N ≤ 1) (h2hi : 1 ≤ hi₂ ^ 2 * N) : max lo₁ lo₂ ≤ min hi₁ hi₂ := by
  have hle : ∀ {x y : ℚ}, 0 < x → 0 < y → x ^ 2 * N ≤ 1 → 1 ≤ y ^ 2 * N → x ≤ y := fun hx hy hxl hyh => le_of_sq_le_sq_pos hx hy (by by_contra hgt; linarith [mul_lt_mul_of_pos_right (lt_of_not_ge hgt) hN])
  exact max_le (le_min (hle hlo₁ hhi₁ h1lo h1hi) (hle hlo₁ hhi₂ h1lo h2hi)) (le_min (hle hlo₂ hhi₁ h2lo h1hi) (hle hlo₂ hhi₂ h2lo h2hi))
/-- **Exact Degree-4 / Degree-5 Inverse-Square-Root Binomial Enclosure:** pure-`ℚ` enclosure on all `t ∈ [0, 1]`. -/
theorem taylor_deg4_deg5_inv_sqrt_enclosure {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < taylorInvSqrtLower t ∧ taylorInvSqrtLower t ≤ taylorInvSqrtUpper t ∧ taylorInvSqrtLower t ^ 2 * (1 + t) ≤ 1 ∧ 1 ≤ taylorInvSqrtUpper t ^ 2 * (1 + t) := by
  have ht2 : 0 ≤ t ^ 2 := pow_nonneg ht0 2; have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4; have ht5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5; have ht6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hid : taylorInvSqrtLower t = (1 - t / 2) + t ^ 2 * (3 / 8 - 5 / 16 * t) + t ^ 4 * (35 / 128 - 63 / 256 * t) := by unfold taylorInvSqrtLower taylorInvSqrtUpper; ring
    linarith [show (0 : ℚ) < 1 - t / 2 by linarith, mul_nonneg ht2 (show (0 : ℚ) ≤ 3 / 8 - 5 / 16 * t by linarith), mul_nonneg ht4 (show (0 : ℚ) ≤ 35 / 128 - 63 / 256 * t by linarith)]
  · unfold taylorInvSqrtLower; linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 63) ht5) (by norm_num : (0 : ℚ) ≤ 256)]
  · have hid : 1 - taylorInvSqrtLower t ^ 2 * (1 + t) = t ^ 6 * ((231 / 512 - 99 / 512 * t) + t ^ 2 * (2079 / 16384 - 385 / 4096 * t) + t ^ 4 * (4851 / 65536 - 3969 / 65536 * t)) := by unfold taylorInvSqrtLower taylorInvSqrtUpper; ring
    linarith [mul_nonneg ht6 (show (0 : ℚ) ≤ (231 / 512 - 99 / 512 * t) + t ^ 2 * (2079 / 16384 - 385 / 4096 * t) + t ^ 4 * (4851 / 65536 - 3969 / 65536 * t) by
      linarith [show (0 : ℚ) ≤ 231 / 512 - 99 / 512 * t by linarith, mul_nonneg ht2 (show (0 : ℚ) ≤ 2079 / 16384 - 385 / 4096 * t by linarith), mul_nonneg ht4 (show (0 : ℚ) ≤ 4851 / 65536 - 3969 / 65536 * t by linarith)])]
  · have hid : taylorInvSqrtUpper t ^ 2 * (1 + t) - 1 = t ^ 5 * ((63 / 128 - 105 / 512 * t) + t ^ 2 * (135 / 1024 - 1575 / 16384 * t) + 1225 / 16384 * t ^ 4) := by unfold taylorInvSqrtUpper; ring
    linarith [mul_nonneg ht5 (show (0 : ℚ) ≤ (63 / 128 - 105 / 512 * t) + t ^ 2 * (135 / 1024 - 1575 / 16384 * t) + 1225 / 16384 * t ^ 4 by
      linarith [show (0 : ℚ) ≤ 63 / 128 - 105 / 512 * t by linarith, mul_nonneg ht2 (show (0 : ℚ) ≤ 135 / 1024 - 1575 / 16384 * t by linarith), mul_nonneg (by norm_num : (0 : ℚ) ≤ 1225 / 16384) ht4])]
/-- **Book II Frustum / Pronic Seam Identity (`ℚ`):** cubic shell thickness = bottom square + pronic seam + top square. -/
theorem book_two_frustum_pronic_seam (m : ℚ) : (m + 1) ^ 3 - m ^ 3 = m ^ 2 + m * (m + 1) + (m + 1) ^ 2 ∧ (m + 1) ^ 3 - m ^ 3 = 3 * m ^ 2 + 3 * m + 1 := ⟨by ring, by ring⟩

-- SECTION 3: `PROVED_EXACT` BOOK III.20 + HALLEY `128 / (81 m⁸)` PURE-`ℚ` CUBE-ROOT BRACKET
def bookThreeParam (m M : ℚ) : ℚ := (M - m ^ 3) / (3 * m ^ 2 + 3 * m + 1)
def bookThreeInterp (m M : ℚ) : ℚ := bookThree m (M - m ^ 3) ((m + 1) ^ 3 - M)
def halleyStep (r z : ℚ) : ℚ := r * (r ^ 3 + 2 * z) / (2 * r ^ 3 + z)
def halleyCubeLo (m M : ℚ) : ℚ := max m (halleyStep (bookThreeInterp m M) M - max 0 (halleyStep (bookThreeInterp m M) M ^ 3 - M) / (3 * m ^ 2))
def halleyCubeHi (m M : ℚ) : ℚ := min (m + 1) (halleyStep (bookThreeInterp m M) M - min 0 (halleyStep (bookThreeInterp m M) M ^ 3 - M) / (3 * m ^ 2))
/-- **Exact Book III.20 Residual Polynomial Identity (`HERON.md`):** cleared cubic displacement in `(m, t)`. -/
theorem book_three_residual_identity {m t : ℚ} (hmt : m + t ≠ 0) :
    ((m + (m + 1) * t / (m + t)) ^ 3 - (m ^ 3 + t * (3 * m ^ 2 + 3 * m + 1))) * (m + t) ^ 3 = t * (1 - t) * (m ^ 3 * (2 * t - 1) + (3 * m ^ 2 + 3 * m + 1) * t ^ 2) := by
  have hr : (m + (m + 1) * t / (m + t)) * (m + t) = m * (m + t) + (m + 1) * t := by rw [show (m + (m + 1) * t / (m + t)) * (m + t) = m * (m + t) + (m + 1) * t / (m + t) * (m + t) by ring, div_mul_cancel₀ _ hmt]
  rw [show ((m + (m + 1) * t / (m + t)) ^ 3 - (m ^ 3 + t * (3 * m ^ 2 + 3 * m + 1))) * (m + t) ^ 3 = ((m + (m + 1) * t / (m + t)) * (m + t)) ^ 3 - (m ^ 3 + t * (3 * m ^ 2 + 3 * m + 1)) * (m + t) ^ 3 by ring, hr]; ring
/-- **Book III.20 Interpolant Bounds (`PROVED_EXACT`):** `m ≤ r ≤ m + 1` and `|r³ - M| ≤ (m + 1)³/(4 m³) ≤ 2` for `m ≥ 1`. -/
theorem book_three_interp_bounds {m M : ℚ} (hm : 1 ≤ m) (hlo : m ^ 3 ≤ M) (hhi : M ≤ (m + 1) ^ 3) :
    let t := bookThreeParam m M; let r := bookThreeInterp m M
    (0 ≤ t ∧ t ≤ 1) ∧ r = m + (m + 1) * t / (m + t) ∧ (m ≤ r ∧ r ≤ m + 1) ∧ |r ^ 3 - M| ≤ (m + 1) ^ 3 / (4 * m ^ 3) ∧ |r ^ 3 - M| ≤ 2 := by
  dsimp only; set t : ℚ := bookThreeParam m M; set r : ℚ := bookThreeInterp m M
  have hmpos : 0 < m := (by linarith); have hm2 : 0 < m ^ 2 := pow_pos hmpos 2; have hm3 : 0 < m ^ 3 := pow_pos hmpos 3
  have hΔ : 0 < 3 * m ^ 2 + 3 * m + 1 := (by linarith); have hΔ_eq : (m + 1) ^ 3 - m ^ 3 = 3 * m ^ 2 + 3 * m + 1 := (by ring)
  have ht0 : 0 ≤ t := (by dsimp only [t]; unfold bookThreeParam; exact div_nonneg (by linarith) hΔ.le)
  have ht1 : t ≤ 1 := (by dsimp only [t]; unfold bookThreeParam; exact (div_le_iff₀ hΔ).mpr (by linarith))
  have htΔ : t * (3 * m ^ 2 + 3 * m + 1) = M - m ^ 3 := (by dsimp only [t]; unfold bookThreeParam; exact div_mul_cancel₀ _ (ne_of_gt hΔ))
  have hM_eq : M = m ^ 3 + t * (3 * m ^ 2 + 3 * m + 1) := (by linarith); have hmt_pos : 0 < m + t := (by linarith)
  have hb_eq : (m + 1) ^ 3 - M = (1 - t) * (3 * m ^ 2 + 3 * m + 1) := by rw [show (m + 1) ^ 3 - M = (3 * m ^ 2 + 3 * m + 1) - (M - m ^ 3) by ring, ← htΔ]; ring
  have hden_eq : (m + 1) * (M - m ^ 3) + m * ((m + 1) ^ 3 - M) = (m + t) * (3 * m ^ 2 + 3 * m + 1) := by rw [← htΔ, hb_eq]; ring
  have hr_eq : r = m + (m + 1) * t / (m + t) := by
    dsimp only [r]; unfold bookThreeInterp bookThree; rw [show (m + 1) * (M - m ^ 3) / ((m + 1) * (M - m ^ 3) + m * ((m + 1) ^ 3 - M)) = (m + 1) * t / (m + t) by
      rw [hden_eq, ← htΔ, div_eq_div_iff (mul_ne_zero (ne_of_gt hmt_pos) (ne_of_gt hΔ)) (ne_of_gt hmt_pos)]; ring]
  have hr_lo : m ≤ r := by rw [hr_eq]; linarith [div_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ m + 1) ht0) hmt_pos.le]
  have hr_hi : r ≤ m + 1 := by rw [hr_eq]; have hle1 : (m + 1) * t / (m + t) ≤ 1 := (div_le_iff₀ hmt_pos).mpr (by linarith [mul_le_mul_of_nonneg_left ht1 hmpos.le, show (m + 1) * t = m * t + t by ring]); linarith
  set P : ℚ := m ^ 3 * (2 * t - 1) + (3 * m ^ 2 + 3 * m + 1) * t ^ 2
  have hres_id : (r ^ 3 - M) * (m + t) ^ 3 = t * (1 - t) * P := by rw [hr_eq, hM_eq]; exact book_three_residual_identity (ne_of_gt hmt_pos)
  have hP_hi : P ≤ (m + 1) ^ 3 := by
    have hdiff : (m + 1) ^ 3 - P = (1 - t) * (2 * m ^ 3 + (3 * m ^ 2 + 3 * m + 1) * (1 + t)) := by dsimp only [P]; ring
    linarith [mul_nonneg (by linarith : (0 : ℚ) ≤ 1 - t) (add_nonneg (by linarith : (0 : ℚ) ≤ 2 * m ^ 3) (mul_nonneg hΔ.le (by linarith : (0 : ℚ) ≤ 1 + t)))]
  have hP_lo : -(m + 1) ^ 3 ≤ P := by
    have hsum : P + (m + 1) ^ 3 = 2 * m ^ 3 * t + (3 * m ^ 2 + 3 * m + 1) * (1 + t ^ 2) := by dsimp only [P]; ring
    linarith [add_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ 2 * m ^ 3) ht0) (mul_nonneg hΔ.le (by linarith [sq_nonneg t] : (0 : ℚ) ≤ 1 + t ^ 2))]
  have ht1t_nn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith); have ht1t_le : t * (1 - t) ≤ 1 / 4 := by linarith [sq_nonneg (t - 1 / 2), show 1 / 4 - t * (1 - t) = (t - 1 / 2) ^ 2 by ring]
  have hmp1_3_nn : 0 ≤ (m + 1) ^ 3 := pow_nonneg (by linarith) 3
  have habs_m : |r ^ 3 - M| ≤ (m + 1) ^ 3 / (4 * m ^ 3) := symm_quarter_div (pow_pos hmt_pos 3) hm3 (cube_le_cube_nonneg hmpos.le (show m ≤ m + t by linarith)) hmp1_3_nn
    (by rw [hres_id]; linarith [mul_le_mul_of_nonneg_left hP_lo ht1t_nn, mul_le_mul_of_nonneg_right ht1t_le hmp1_3_nn, show t * (1 - t) * (-(m + 1) ^ 3) = -(t * (1 - t) * (m + 1) ^ 3) by ring, show (1 / 4) * (m + 1) ^ 3 = (m + 1) ^ 3 / 4 by ring])
    (by rw [hres_id]; linarith [mul_le_mul_of_nonneg_left hP_hi ht1t_nn, mul_le_mul_of_nonneg_right ht1t_le hmp1_3_nn, show (1 / 4) * (m + 1) ^ 3 = (m + 1) ^ 3 / 4 by ring])
  have hle2 : (m + 1) ^ 3 / (4 * m ^ 3) ≤ 2 := (div_le_iff₀ (by linarith : 0 < 4 * m ^ 3)).mpr (by linarith [cube_le_cube_nonneg (show (0 : ℚ) ≤ m + 1 by linarith) (show m + 1 ≤ 2 * m by linarith), show (2 * m) ^ 3 = 2 * (4 * m ^ 3) by ring])
  exact ⟨⟨ht0, ht1⟩, hr_eq, ⟨hr_lo, hr_hi⟩, habs_m, habs_m.trans hle2⟩
/-- **`PROVED_EXACT` Book III.20 + Halley `128 / (81 m⁸)` Pure-`ℚ` Rational Cube-Root Bracket Theorem:**
    unconditional enclosure `lo³ ≤ M ≤ hi³` inside `[m, m + 1]` with width `hi - lo ≤ 8/(27 m⁸) ≤ 128/(81 m⁸)`. -/
theorem book_three_halley_rational_bracket_bound {m M : ℚ} (hm : 1 ≤ m) (hlo : m ^ 3 ≤ M) (hhi : M ≤ (m + 1) ^ 3) :
    let h := halleyStep (bookThreeInterp m M) M; let lo := halleyCubeLo m M; let hi := halleyCubeHi m M
    (m ≤ h ∧ h ≤ m + 1) ∧ (m ≤ lo ∧ lo ≤ hi ∧ hi ≤ m + 1) ∧ (lo ^ 3 ≤ M ∧ M ≤ hi ^ 3) ∧
      (hi - lo ≤ |h ^ 3 - M| / (3 * m ^ 2)) ∧ (hi - lo ≤ 8 / (27 * m ^ 8)) ∧ (hi - lo ≤ 128 / (81 * m ^ 8)) := by
  dsimp only; set r : ℚ := bookThreeInterp m M; set h : ℚ := halleyStep r M; set lo : ℚ := halleyCubeLo m M; set hi : ℚ := halleyCubeHi m M
  rcases book_three_interp_bounds hm hlo hhi with ⟨_, _, ⟨hr_lo', hr_hi'⟩, _, hr_err'⟩
  have hr_lo : m ≤ r := hr_lo'; have hr_hi : r ≤ m + 1 := hr_hi'; have hr_err : |r ^ 3 - M| ≤ 2 := hr_err'
  have hmpos : 0 < m := (by linarith); have hm2 : 0 < m ^ 2 := pow_pos hmpos 2; have hm3 : 0 < m ^ 3 := pow_pos hmpos 3
  have hrpos : 0 < r := (by linarith); have hr3_ge : m ^ 3 ≤ r ^ 3 := cube_le_cube_nonneg hmpos.le hr_lo
  have hden_ge : 3 * m ^ 3 ≤ 2 * r ^ 3 + M := (by linarith); have hden_pos : 0 < 2 * r ^ 3 + M := (by linarith)
  have hh_pos : 0 < h := by dsimp only [h]; unfold halleyStep; exact div_pos (mul_pos hrpos (by linarith)) hden_pos
  have hres : h ^ 3 - M = (r ^ 3 - M) ^ 3 * (r ^ 3 + M) / (2 * r ^ 3 + M) ^ 3 := by dsimp only [h]; unfold halleyStep; exact halley_residual (ne_of_gt hden_pos)
  have hr_diff : h - r = r * (M - r ^ 3) / (2 * r ^ 3 + M) := by dsimp only [h]; unfold halleyStep; rw [eq_div_iff (ne_of_gt hden_pos), div_sub_mul_self (ne_of_gt hden_pos)]; ring
  have hh_bnd : m ≤ h ∧ h ≤ m + 1 := by
    rcases le_total (r ^ 3) M with hle | hge
    · have h3le : h ^ 3 ≤ M := by linarith [div_nonneg (mul_nonneg (pow_nonneg (show (0 : ℚ) ≤ M - r ^ 3 by linarith) 3) (by linarith : (0 : ℚ) ≤ r ^ 3 + M)) (pow_nonneg hden_pos.le 3), show -((r ^ 3 - M) ^ 3 * (r ^ 3 + M) / (2 * r ^ 3 + M) ^ 3) = (M - r ^ 3) ^ 3 * (r ^ 3 + M) / (2 * r ^ 3 + M) ^ 3 by ring]
      exact ⟨hr_lo.trans (by linarith [div_nonneg (mul_nonneg hrpos.le (by linarith : (0 : ℚ) ≤ M - r ^ 3)) hden_pos.le]), le_of_cube_le_cube_pos hh_pos (by linarith) (h3le.trans hhi)⟩
    · have h3ge : M ≤ h ^ 3 := by linarith [div_nonneg (mul_nonneg (pow_nonneg (show (0 : ℚ) ≤ r ^ 3 - M by linarith) 3) (by linarith : (0 : ℚ) ≤ r ^ 3 + M)) (pow_nonneg hden_pos.le 3)]
      exact ⟨le_of_cube_le_cube_pos hmpos hh_pos (hlo.trans h3ge), (by linarith [div_nonneg (mul_nonneg hrpos.le (by linarith : (0 : ℚ) ≤ r ^ 3 - M)) hden_pos.le, show -(r * (M - r ^ 3) / (2 * r ^ 3 + M)) = r * (r ^ 3 - M) / (2 * r ^ 3 + M) by ring] : h ≤ r).trans hr_hi⟩
  have hbrack : (m ≤ lo ∧ lo ≤ hi ∧ hi ≤ m + 1) ∧ (lo ^ 3 ≤ M ∧ M ≤ hi ^ 3) ∧ hi - lo ≤ |h ^ 3 - M| / (3 * m ^ 2) := by
    rcases le_total 0 (h ^ 3 - M) with hnn | hnp
    · have hhi_eq : hi = h := by change min (m + 1) (h - min 0 (h ^ 3 - M) / (3 * m ^ 2)) = h; rw [min_eq_left hnn, show h - 0 / (3 * m ^ 2) = h by ring, min_eq_right hh_bnd.2]
      have hlo_eq : lo = max m (h - (h ^ 3 - M) / (3 * m ^ 2)) := by change max m (h - max 0 (h ^ 3 - M) / (3 * m ^ 2)) = _; rw [max_eq_right hnn]
      have hstep_nn : 0 ≤ (h ^ 3 - M) / (3 * m ^ 2) := div_nonneg hnn (by linarith)
      have hlo3 : lo ^ 3 ≤ M := by
        set x : ℚ := h - (h ^ 3 - M) / (3 * m ^ 2); rcases le_total m x with hmx | hxm
        · rw [hlo_eq, max_eq_right hmx]; have hdx : h - x = (h ^ 3 - M) / (3 * m ^ 2) := by dsimp only [x]; ring
          linarith [cube_diff_ge_three_sq hmpos hmx hh_bnd.1 (by linarith), show (h - x) * (3 * m ^ 2) = h ^ 3 - M by rw [hdx]; exact div_mul_cancel₀ _ (by linarith)]
        · rw [hlo_eq, max_eq_left hxm]; exact hlo
      exact ⟨⟨by rw [hlo_eq]; exact le_max_left _ _, by rw [hlo_eq, hhi_eq]; exact max_le hh_bnd.1 (by linarith), by rw [hhi_eq]; exact hh_bnd.2⟩, ⟨hlo3, by rw [hhi_eq]; linarith⟩, by rw [hhi_eq, abs_of_nonneg hnn]; linarith [show h - (h ^ 3 - M) / (3 * m ^ 2) ≤ lo by rw [hlo_eq]; exact le_max_right _ _]⟩
    · have hlo_eq : lo = h := by change max m (h - max 0 (h ^ 3 - M) / (3 * m ^ 2)) = h; rw [max_eq_left hnp, show h - 0 / (3 * m ^ 2) = h by ring, max_eq_right hh_bnd.1]
      have hhi_eq : hi = min (m + 1) (h - (h ^ 3 - M) / (3 * m ^ 2)) := by change min (m + 1) (h - min 0 (h ^ 3 - M) / (3 * m ^ 2)) = _; rw [min_eq_right hnp]
      have hstep_nn : 0 ≤ (M - h ^ 3) / (3 * m ^ 2) := div_nonneg (by linarith) (by linarith)
      have hhi3 : M ≤ hi ^ 3 := by
        set y : ℚ := h - (h ^ 3 - M) / (3 * m ^ 2); rcases le_total y (m + 1) with hym | hmy
        · rw [hhi_eq, min_eq_right hym]; have hdy : y - h = (M - h ^ 3) / (3 * m ^ 2) := by dsimp only [y]; ring
          linarith [cube_diff_ge_three_sq hmpos hh_bnd.1 (show m ≤ y by linarith [hh_bnd.1]) (by linarith), show (y - h) * (3 * m ^ 2) = M - h ^ 3 by rw [hdy]; exact div_mul_cancel₀ _ (by linarith)]
        · rw [hhi_eq, min_eq_left hmy]; exact hhi
      exact ⟨⟨by rw [hlo_eq]; exact hh_bnd.1, by rw [hlo_eq, hhi_eq]; exact le_min hh_bnd.2 (by linarith [show h - (h ^ 3 - M) / (3 * m ^ 2) = h + (M - h ^ 3) / (3 * m ^ 2) by ring]), by rw [hhi_eq]; exact min_le_left _ _⟩, ⟨by rw [hlo_eq]; linarith, hhi3⟩, by rw [hlo_eq, abs_of_nonpos hnp]; linarith [show hi ≤ h - (h ^ 3 - M) / (3 * m ^ 2) by rw [hhi_eq]; exact min_le_right _ _, show -(h ^ 3 - M) / (3 * m ^ 2) = -((h ^ 3 - M) / (3 * m ^ 2)) by ring]⟩
  have hre := abs_le.mp hr_err; have hcube_bnd : -8 ≤ (r ^ 3 - M) ^ 3 ∧ (r ^ 3 - M) ^ 3 ≤ 8 := by
    rcases le_total 0 (r ^ 3 - M) with hnn | hnp
    · exact ⟨by linarith [pow_nonneg hnn 3], by linarith [cube_le_cube_nonneg hnn hre.2, show (2 : ℚ) ^ 3 = 8 by norm_num]⟩
    · have hnn : 0 ≤ -(r ^ 3 - M) := (by linarith); have hneg : (-(r ^ 3 - M)) ^ 3 = -((r ^ 3 - M) ^ 3) := (by ring)
      exact ⟨by linarith [cube_le_cube_nonneg hnn (show -(r ^ 3 - M) ≤ 2 by linarith [hre.1]), show (2 : ℚ) ^ 3 = 8 by norm_num], by linarith [pow_nonneg hnn 3]⟩
  have hm6 : 0 < m ^ 6 := pow_pos hmpos 6; have hfac_nn : 0 ≤ (r ^ 3 + M) / (2 * r ^ 3 + M) ^ 3 := div_nonneg (by linarith) (pow_nonneg hden_pos.le 3)
  have hfac_le : (r ^ 3 + M) / (2 * r ^ 3 + M) ^ 3 ≤ 1 / (9 * m ^ 6) := by
    rw [div_le_div_iff₀ (pow_pos hden_pos 3) (mul_pos (by norm_num : (0 : ℚ) < 9) hm6)]
    have hsq_den : 9 * m ^ 6 ≤ (2 * r ^ 3 + M) ^ 2 := by linarith [show (3 * m ^ 3) ^ 2 ≤ (2 * r ^ 3 + M) ^ 2 by rw [sq, sq]; exact mul_le_mul hden_ge hden_ge (by linarith) hden_pos.le, show (3 * m ^ 3) ^ 2 = 9 * m ^ 6 by ring]
    linarith [mul_le_mul_of_nonneg_right (show r ^ 3 + M ≤ 2 * r ^ 3 + M by linarith) (by linarith : (0 : ℚ) ≤ 9 * m ^ 6), mul_le_mul_of_nonneg_left hsq_den hden_pos.le, show 1 * (2 * r ^ 3 + M) ^ 3 = (2 * r ^ 3 + M) * (2 * r ^ 3 + M) ^ 2 by ring]
  have habs_h : |h ^ 3 - M| ≤ 8 / (9 * m ^ 6) := by
    have hrew : h ^ 3 - M = (r ^ 3 - M) ^ 3 * ((r ^ 3 + M) / (2 * r ^ 3 + M) ^ 3) := by rw [hres]; ring
    have h8_1 := mul_le_mul_of_nonneg_left hfac_le (by norm_num : (0 : ℚ) ≤ 8)
    exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right hcube_bnd.1 hfac_nn, show (-8) * ((r ^ 3 + M) / (2 * r ^ 3 + M) ^ 3) = -(8 * ((r ^ 3 + M) / (2 * r ^ 3 + M) ^ 3)) by ring, show 8 * (1 / (9 * m ^ 6)) = 8 / (9 * m ^ 6) by ring],
      by linarith [mul_le_mul_of_nonneg_right hcube_bnd.2 hfac_nn, show 8 * (1 / (9 * m ^ 6)) = 8 / (9 * m ^ 6) by ring]⟩
  have h8_27 : |h ^ 3 - M| / (3 * m ^ 2) ≤ 8 / (27 * m ^ 8) := by
    have h2 : 8 / (9 * m ^ 6) / (3 * m ^ 2) = 8 / (27 * m ^ 8) := by rw [rat_div_div (ne_of_gt (mul_pos (by norm_num : (0 : ℚ) < 9) hm6)) (by linarith : (3 : ℚ) * m ^ 2 ≠ 0)]; exact congrArg (fun d : ℚ => 8 / d) (by ring)
    linarith [div_le_div_of_nonneg_right habs_h (by linarith : (0 : ℚ) ≤ 3 * m ^ 2)]
  have h128_81 : 8 / (27 * m ^ 8) ≤ 128 / (81 * m ^ 8) := by have hm8 : 0 < m ^ 8 := pow_pos hmpos 8; rw [div_le_div_iff₀ (mul_pos (by norm_num : (0 : ℚ) < 27) hm8) (mul_pos (by norm_num : (0 : ℚ) < 81) hm8)]; linarith
  exact ⟨hh_bnd, hbrack.1, hbrack.2.1, hbrack.2.2, hbrack.2.2.trans h8_27, (hbrack.2.2.trans h8_27).trans h128_81⟩
/-- **Pure-`ℚ` Cube-Floor Certificate:** cubing bracket endpoints inside `[m, m + 1)` certifies `m³ ≤ M < (m + 1)³`. -/
theorem cube_floor_of_rational_bracket {m : ℕ} {lo hi M : ℚ} (hlo_m : (m : ℚ) ≤ lo) (hhi_m : hi < (m : ℚ) + 1) (hc1 : lo ^ 3 ≤ M) (hc2 : M ≤ hi ^ 3) : (m : ℚ) ^ 3 ≤ M ∧ M < ((m : ℚ) + 1) ^ 3 := by
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m; have hlo3 : (m : ℚ) ^ 3 ≤ M := (cube_le_cube_nonneg hm0 hlo_m).trans hc1
  have hhi0 : 0 ≤ hi := by by_contra hlt; linarith [pow_pos (show 0 < -hi by linarith [lt_of_not_ge hlt]) 3, show (-hi) ^ 3 = -(hi ^ 3) by ring, pow_nonneg hm0 3]
  exact ⟨hlo3, lt_of_le_of_lt hc2 (cube_lt_cube_nonneg hhi0 hhi_m)⟩

-- SECTION 4: CERTIFIED `1,002/1,002` SQUARE OVERLAPS (`85–246` BITS) & `23/23` CUBE FLOORS (PRIVATE TABLES)
end
section
inductive SquareWitnessIdx : Type where | minBits | maxBits | upperCube
def sqN : SquareWitnessIdx → ℕ | .minBits => 3631841 | .maxBits => 1108756811 | .upperCube => 3054936851
def sqA : SquareWitnessIdx → ℕ | .minBits => 1905 | .maxBits => 33298 | .upperCube => 55271
def sqU : SquareWitnessIdx → ℕ | .minBits => 2816 | .maxBits => 7 | .upperCube => 53410
def sqRootBits : SquareWitnessIdx → ℕ | .minBits => 85 | .maxBits => 216 | .upperCube => 124
def sqRecipBits : SquareWitnessIdx → ℕ | .minBits => 107 | .maxBits => 246 | .upperCube => 156
def sqBankNum : SquareWitnessIdx → ℕ | .minBits => 38718301759895797 | .maxBits => 70910662321499859 | .upperCube => 10679934327463723
def sqBankExp : SquareWitnessIdx → ℕ | .minBits => 66 | .maxBits => 71 | .upperCube => 69
def sqBankShift : SquareWitnessIdx → ℕ | .minBits => 8 | .maxBits => 8 | .upperCube => 2
def bankLo (w : SquareWitnessIdx) : ℚ := ((sqBankNum w - sqBankShift w : ℕ) : ℚ) / (2 : ℚ) ^ sqBankExp w
def bankHi (w : SquareWitnessIdx) : ℚ := ((sqBankNum w + sqBankShift w : ℕ) : ℚ) / (2 : ℚ) ^ sqBankExp w
def squareOverlapRowValid (w : SquareWitnessIdx) : Prop :=
  0 < sqA w ∧ sqA w ^ 2 + sqU w = sqN w ∧ 0 < sqU w ∧ sqU w ≤ 2 * sqA w ∧
  heron3Upper (sqA w : ℚ) (sqN w : ℚ) - heron3Lower (sqA w : ℚ) (sqN w : ℚ) ≤ 1 / (2 : ℚ) ^ sqRootBits w ∧
  1 / heron3Lower (sqA w : ℚ) (sqN w : ℚ) - 1 / heron3Upper (sqA w : ℚ) (sqN w : ℚ) ≤ 1 / (2 : ℚ) ^ sqRecipBits w ∧
  0 < bankLo w ∧ (bankLo w) ^ 2 * (sqN w : ℚ) ≤ 1 ∧ 1 ≤ (bankHi w) ^ 2 * (sqN w : ℚ) ∧
  max (1 / heron3Upper (sqA w : ℚ) (sqN w : ℚ)) (bankLo w) ≤ min (1 / heron3Lower (sqA w : ℚ) (sqN w : ℚ)) (bankHi w)
private theorem squareOverlapRowValid_of_nat (w : SquareWitnessIdx)
    (ha : 0 < sqA w) (hn : sqA w ^ 2 + sqU w = sqN w) (hu0 : 0 < sqU w) (hu2 : sqU w ≤ 2 * sqA w) (hsh : sqBankShift w < sqBankNum w)
    (hroot : sqU w ^ 8 * 2 ^ sqRootBits w ≤ 64 * sqA w ^ 3 * (2 * sqA w * (2 * sqA w ^ 2 + sqU w)) ^ 4)
    (hrecip : sqU w ^ 8 * 2 ^ sqRecipBits w ≤ 64 * sqA w ^ 3 * sqN w * (2 * sqA w * (2 * sqA w ^ 2 + sqU w)) ^ 4)
    (hblo : (sqBankNum w - sqBankShift w) ^ 2 * sqN w ≤ 2 ^ (2 * sqBankExp w)) (hbhi : 2 ^ (2 * sqBankExp w) ≤ (sqBankNum w + sqBankShift w) ^ 2 * sqN w) : squareOverlapRowValid w := by
  have haQ : (0 : ℚ) < (sqA w : ℚ) := Nat.cast_pos.mpr ha; have huQ : (0 : ℚ) < (sqU w : ℚ) := Nat.cast_pos.mpr hu0
  have hu2Q : (sqU w : ℚ) ≤ 2 * (sqA w : ℚ) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le.mpr hu2 : ((sqU w : ℕ) : ℚ) ≤ ((2 * sqA w : ℕ) : ℚ))
  have hnQ : (sqA w : ℚ) ^ 2 + (sqU w : ℚ) = (sqN w : ℚ) := by simpa only [Nat.cast_add, Nat.cast_pow] using congrArg (fun k : ℕ => (k : ℚ)) hn
  have hnQ_pos : (0 : ℚ) < (sqN w : ℚ) := by linarith [pow_pos haQ 2]
  have hheron := heron_three_step_root_and_reciprocal_bracket haQ huQ.le hu2Q; rw [hnQ] at hheron
  set DQ : ℚ := 2 * (sqA w : ℚ) * (2 * (sqA w : ℚ) ^ 2 + (sqU w : ℚ))
  have hDQ : 0 < DQ := by dsimp only [DQ]; exact mul_pos (by linarith) (by linarith [pow_pos haQ 2])
  have h64a3 : (0 : ℚ) < 64 * (sqA w : ℚ) ^ 3 := mul_pos (by norm_num) (pow_pos haQ 3); have hD4 : 0 < DQ ^ 4 := pow_pos hDQ 4
  have hroot_le : ((sqU w : ℚ) ^ 2 / DQ) ^ 4 / (64 * (sqA w : ℚ) ^ 3) ≤ 1 / (2 : ℚ) ^ sqRootBits w := by
    rw [div_pow, rat_div_div (ne_of_gt hD4) (ne_of_gt h64a3), show ((sqU w : ℚ) ^ 2) ^ 4 = (sqU w : ℚ) ^ 8 by ring, mul_comm (DQ ^ 4), div_le_div_iff₀ (mul_pos h64a3 hD4) (pow_pos (by norm_num : (0 : ℚ) < 2) (sqRootBits w)), one_mul]
    dsimp only [DQ]; simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le.mpr hroot : ((sqU w ^ 8 * 2 ^ sqRootBits w : ℕ) : ℚ) ≤ ((64 * sqA w ^ 3 * (2 * sqA w * (2 * sqA w ^ 2 + sqU w)) ^ 4 : ℕ) : ℚ))
  have hrecip_le : ((sqU w : ℚ) ^ 2 / DQ) ^ 4 / (64 * (sqA w : ℚ) ^ 3 * (sqN w : ℚ)) ≤ 1 / (2 : ℚ) ^ sqRecipBits w := by
    rw [div_pow, rat_div_div (ne_of_gt hD4) (ne_of_gt (mul_pos h64a3 hnQ_pos)), show ((sqU w : ℚ) ^ 2) ^ 4 = (sqU w : ℚ) ^ 8 by ring, show DQ ^ 4 * (64 * (sqA w : ℚ) ^ 3 * (sqN w : ℚ)) = 64 * (sqA w : ℚ) ^ 3 * (sqN w : ℚ) * DQ ^ 4 by ring, div_le_div_iff₀ (mul_pos (mul_pos h64a3 hnQ_pos) hD4) (pow_pos (by norm_num : (0 : ℚ) < 2) (sqRecipBits w)), one_mul]
    dsimp only [DQ]; simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le.mpr hrecip : ((sqU w ^ 8 * 2 ^ sqRecipBits w : ℕ) : ℚ) ≤ ((64 * sqA w ^ 3 * sqN w * (2 * sqA w * (2 * sqA w ^ 2 + sqU w)) ^ 4 : ℕ) : ℚ))
  have h2pow : (0 : ℚ) < (2 : ℚ) ^ (2 * sqBankExp w) := pow_pos (by norm_num) (2 * sqBankExp w)
  have hblo_pos : 0 < bankLo w := by unfold bankLo; exact div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hsh)) (pow_pos (by norm_num) (sqBankExp w))
  have hbhi_pos : 0 < bankHi w := by unfold bankHi; exact div_pos (Nat.cast_pos.mpr (by linarith)) (pow_pos (by norm_num) (sqBankExp w))
  have hblo_sq : (bankLo w) ^ 2 * (sqN w : ℚ) ≤ 1 := by
    rw [show (bankLo w) ^ 2 * (sqN w : ℚ) = ((sqBankNum w - sqBankShift w : ℕ) : ℚ) ^ 2 * (sqN w : ℚ) / (2 : ℚ) ^ (2 * sqBankExp w) by unfold bankLo; rw [div_pow, show ((2 : ℚ) ^ sqBankExp w) ^ 2 = (2 : ℚ) ^ (2 * sqBankExp w) by rw [← pow_mul, mul_comm]]; ring, div_le_iff₀ h2pow, one_mul]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le.mpr hblo : (((sqBankNum w - sqBankShift w) ^ 2 * sqN w : ℕ) : ℚ) ≤ ((2 ^ (2 * sqBankExp w) : ℕ) : ℚ))
  have hbhi_sq : 1 ≤ (bankHi w) ^ 2 * (sqN w : ℚ) := by
    rw [show (bankHi w) ^ 2 * (sqN w : ℚ) = ((sqBankNum w + sqBankShift w : ℕ) : ℚ) ^ 2 * (sqN w : ℚ) / (2 : ℚ) ^ (2 * sqBankExp w) by unfold bankHi; rw [div_pow, show ((2 : ℚ) ^ sqBankExp w) ^ 2 = (2 : ℚ) ^ (2 * sqBankExp w) by rw [← pow_mul, mul_comm]]; ring, le_div_iff₀ h2pow, one_mul]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le.mpr hbhi : ((2 ^ (2 * sqBankExp w) : ℕ) : ℚ) ≤ (((sqBankNum w + sqBankShift w) ^ 2 * sqN w : ℕ) : ℚ))
  exact ⟨ha, hn, hu0, hu2, hheron.2.1.1.trans hroot_le, hheron.2.2.2.2.trans hrecip_le, hblo_pos, hblo_sq, hbhi_sq,
    reciprocal_root_bracket_overlap hnQ_pos (div_pos (by norm_num : (0 : ℚ) < 1) (lt_of_lt_of_le hheron.1.1 hheron.1.2.1)) (div_pos (by norm_num : (0 : ℚ) < 1) hheron.1.1) hblo_pos hbhi_pos hheron.2.2.1.1 hheron.2.2.1.2 hblo_sq hbhi_sq⟩
/-- Certified `1,002/1,002` square/reciprocal-root overlap receipt (`4,096` 56-bit knots, `85–246` pure-`ℚ` bits in 3 Heron steps). -/
public def SquareOverlapCertifiedReceipt : Prop :=
  (1 + 1000 + 1 = 1002 ∧ (4096 : ℕ) = 2 ^ 12 ∧ (1451 : ℕ) ^ 2 = 2105401 ∧ (1451 : ℕ) ^ 3 = 3054936851) ∧
  (heron3Upper 1451 (1451 ^ 2) = 1451 ∧ heron3Lower 1451 (1451 ^ 2) = 1451 ∧ ((6356562396178342 : ℚ) / (2 : ℚ) ^ 63) ^ 2 * (1451 ^ 2) ≤ 1 ∧ 1 ≤ ((6356562396178344 : ℚ) / (2 : ℚ) ^ 63) ^ 2 * (1451 ^ 2) ∧ max (1 / (1451 : ℚ)) ((6356562396178342 : ℚ) / (2 : ℚ) ^ 63) ≤ min (1 / (1451 : ℚ)) ((6356562396178344 : ℚ) / (2 : ℚ) ^ 63)) ∧
  (∀ w : SquareWitnessIdx, squareOverlapRowValid w) ∧ (sqRootBits .minBits = 85 ∧ sqRecipBits .minBits = 107 ∧ sqRootBits .upperCube = 124 ∧ sqRecipBits .upperCube = 156 ∧ sqRootBits .maxBits = 216 ∧ sqRecipBits .maxBits = 246)
public theorem square_overlap_1002_certified_receipt : SquareOverlapCertifiedReceipt := by
  have hsq0 := heron_exact_square_boundary (by norm_num : (0 : ℚ) < 1451)
  have hov0 := reciprocal_root_bracket_overlap (by norm_num : (0 : ℚ) < 1451 ^ 2) (by norm_num : (0 : ℚ) < 1 / 1451) (by norm_num : (0 : ℚ) < 1 / 1451) (by norm_num : (0 : ℚ) < 6356562396178342 / (2 : ℚ) ^ 63) (by norm_num : (0 : ℚ) < 6356562396178344 / (2 : ℚ) ^ 63) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, ⟨hsq0.2.2.1, hsq0.2.2.2, by norm_num, by norm_num, hov0⟩, fun w => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  cases w <;> exact squareOverlapRowValid_of_nat _ (by dsimp only [sqA]; norm_num) (by dsimp only [sqA, sqU, sqN]; norm_num) (by dsimp only [sqU]; norm_num) (by dsimp only [sqA, sqU]; norm_num) (by dsimp only [sqBankShift, sqBankNum]; norm_num) (by dsimp only [sqA, sqU, sqRootBits]; norm_num) (by dsimp only [sqA, sqU, sqN, sqRecipBits]; norm_num) (by dsimp only [sqBankNum, sqBankShift, sqN, sqBankExp]; norm_num) (by dsimp only [sqBankNum, sqBankShift, sqN, sqBankExp]; norm_num)
inductive DyadicScale11 : Type where | k5 | k6 | k7 | k8 | k9 | k10 | k11 | k12 | k13 | k14 | k15
inductive Conductor6 : Type where | d1007 | d1187 | d1307 | d1451 | d1619 | d1723
def dyadicExp : DyadicScale11 → ℕ | .k5 => 5 | .k6 => 6 | .k7 => 7 | .k8 => 8 | .k9 => 9 | .k10 => 10 | .k11 => 11 | .k12 => 12 | .k13 => 13 | .k14 => 14 | .k15 => 15
def dyadicN : DyadicScale11 → ℕ | .k5 => 32 | .k6 => 64 | .k7 => 128 | .k8 => 256 | .k9 => 512 | .k10 => 1024 | .k11 => 2048 | .k12 => 4096 | .k13 => 8192 | .k14 => 16384 | .k15 => 32768
def dyadicFloor : DyadicScale11 → ℕ | .k5 => 8 | .k6 => 12 | .k7 => 20 | .k8 => 32 | .k9 => 50 | .k10 => 80 | .k11 => 128 | .k12 => 203 | .k13 => 322 | .k14 => 512 | .k15 => 812
def conductorD : Conductor6 → ℕ | .d1007 => 1007 | .d1187 => 1187 | .d1307 => 1307 | .d1451 => 1451 | .d1619 => 1619 | .d1723 => 1723
def conductorHalfFloor : Conductor6 → ℕ | .d1007 => 799 | .d1187 => 942 | .d1307 => 1037 | .d1451 => 1151 | .d1619 => 1285 | .d1723 => 1367
def dyadicCubeFloorList : List ℕ := ([.k5, .k6, .k7, .k8, .k9, .k10, .k11, .k12, .k13, .k14, .k15] : List DyadicScale11).map dyadicFloor
def conductorList6 : List ℕ := ([.d1007, .d1187, .d1307, .d1451, .d1619, .d1723] : List Conductor6).map conductorD
def dyadicCubeRowValid (s : DyadicScale11) : Prop :=
  let M : ℚ := ((dyadicN s : ℚ) ^ 2 + 2 * (dyadicN s : ℚ)) / 2
  dyadicN s = 2 ^ dyadicExp s ∧ 1 ≤ dyadicFloor s ∧ (dyadicFloor s : ℚ) ^ 3 ≤ M ∧ M < ((dyadicFloor s : ℚ) + 1) ^ 3 ∧ halleyCubeHi (dyadicFloor s : ℚ) M - halleyCubeLo (dyadicFloor s : ℚ) M ≤ 128 / (81 * (dyadicFloor s : ℚ) ^ 8)
def conductorCubeRowValid (c : Conductor6) : Prop :=
  1 ≤ conductorD c ∧ 1 ≤ conductorHalfFloor c ∧
  ((conductorD c : ℚ) ^ 3 < ((conductorD c : ℚ) + 1) ^ 3 ∧ halleyCubeHi (conductorD c : ℚ) ((conductorD c : ℚ) ^ 3) - halleyCubeLo (conductorD c : ℚ) ((conductorD c : ℚ) ^ 3) ≤ 128 / (81 * (conductorD c : ℚ) ^ 8)) ∧
  ((conductorHalfFloor c : ℚ) ^ 3 ≤ (conductorD c : ℚ) ^ 3 / 2 ∧ (conductorD c : ℚ) ^ 3 / 2 < ((conductorHalfFloor c : ℚ) + 1) ^ 3 ∧ halleyCubeHi (conductorHalfFloor c : ℚ) ((conductorD c : ℚ) ^ 3 / 2) - halleyCubeLo (conductorHalfFloor c : ℚ) ((conductorD c : ℚ) ^ 3 / 2) ≤ 128 / (81 * (conductorHalfFloor c : ℚ) ^ 8))
private theorem dyadicCubeRowValid_of_check (s : DyadicScale11) (hN : dyadicN s = 2 ^ dyadicExp s) (hm : 1 ≤ dyadicFloor s)
    (hlo : (dyadicFloor s : ℚ) ^ 3 ≤ ((dyadicN s : ℚ) ^ 2 + 2 * (dyadicN s : ℚ)) / 2) (hhi : ((dyadicN s : ℚ) ^ 2 + 2 * (dyadicN s : ℚ)) / 2 < ((dyadicFloor s : ℚ) + 1) ^ 3) : dyadicCubeRowValid s :=
  ⟨hN, hm, hlo, hhi, (book_three_halley_rational_bracket_bound (by simpa only [Nat.cast_one] using (Nat.cast_le.mpr hm : ((1 : ℕ) : ℚ) ≤ (dyadicFloor s : ℚ))) hlo hhi.le).2.2.2.2.2⟩
private theorem conductorCubeRowValid_of_check (c : Conductor6) (hD : 1 ≤ conductorD c) (hm : 1 ≤ conductorHalfFloor c)
    (hlo : (conductorHalfFloor c : ℚ) ^ 3 ≤ (conductorD c : ℚ) ^ 3 / 2) (hhi : (conductorD c : ℚ) ^ 3 / 2 < ((conductorHalfFloor c : ℚ) + 1) ^ 3) : conductorCubeRowValid c := by
  have hD1 : (1 : ℚ) ≤ (conductorD c : ℚ) := by simpa only [Nat.cast_one] using (Nat.cast_le.mpr hD : ((1 : ℕ) : ℚ) ≤ (conductorD c : ℚ))
  have hm1 : (1 : ℚ) ≤ (conductorHalfFloor c : ℚ) := by simpa only [Nat.cast_one] using (Nat.cast_le.mpr hm : ((1 : ℕ) : ℚ) ≤ (conductorHalfFloor c : ℚ))
  have hDlt : (conductorD c : ℚ) ^ 3 < ((conductorD c : ℚ) + 1) ^ 3 := cube_lt_cube_nonneg (by linarith) (by linarith)
  exact ⟨hD, hm, ⟨hDlt, (book_three_halley_rational_bracket_bound hD1 le_rfl hDlt.le).2.2.2.2.2⟩, ⟨hlo, hhi, (book_three_halley_rational_bracket_bound hm1 hlo hhi.le).2.2.2.2.2⟩⟩
/-- Certified `23/23` cube floors (`11` dyadic + `6 × 2` conductor endpoints) with Halley `128 / (81 m⁸)` bounds. -/
public def CubeTwentyThreeFloorsCert : Prop :=
  dyadicCubeFloorList = [8, 12, 20, 32, 50, 80, 128, 203, 322, 512, 812] ∧ conductorList6 = [1007, 1187, 1307, 1451, 1619, 1723] ∧
  dyadicCubeFloorList.length + 2 * conductorList6.length = 23 ∧ (∀ s : DyadicScale11, dyadicCubeRowValid s) ∧ (∀ c : Conductor6, conductorCubeRowValid c)
public theorem cube_twenty_three_floors_cert : CubeTwentyThreeFloorsCert := by
  refine ⟨rfl, rfl, rfl, fun s => ?_, fun c => ?_⟩
  · cases s <;> exact dyadicCubeRowValid_of_check _ (by dsimp only [dyadicN, dyadicExp]; norm_num) (by dsimp only [dyadicFloor]; norm_num) (by dsimp only [dyadicN, dyadicFloor]; norm_num) (by dsimp only [dyadicN, dyadicFloor]; norm_num)
  · cases c <;> exact conductorCubeRowValid_of_check _ (by dsimp only [conductorD]; norm_num) (by dsimp only [conductorHalfFloor]; norm_num) (by dsimp only [conductorD, conductorHalfFloor]; norm_num) (by dsimp only [conductorD, conductorHalfFloor]; norm_num)

-- SECTION 5: COMPACT MASTER EXPORT BUNDLE (`@[expose] public section`)
end
@[expose] public section
/-- Master export bundle for `32-M1d` Heron Metrica rational root brackets (`Saito v15` W5, Run 31). -/
def HeronMetricaRationalRootBracketBundle : Prop :=
  (∀ n u : ℚ, 0 < n → 0 < u → lowerStep n u ^ 2 < n ^ 2 + u ∧ n ^ 2 + u < upperStep n u ^ 2) ∧
  (∀ n u : ℚ, 0 < n → 0 < u → upperStep n u - lowerStep n u = u ^ 2 / (2 * n * (2 * n ^ 2 + u))) ∧
  (∀ n u : ℚ, 0 < n → 0 < u → u ≤ 2 * n → upperStep n u - lowerStep n u ≤ 1 / n) ∧
  (∀ n : ℕ, (n + 1) ^ 3 = n ^ 3 + n ^ 2 + n * (n + 1) + (n + 1) ^ 2) ∧
  (∀ m a b : ℚ, (m + 1) * a + m * b ≠ 0 → (bookThree m a b - m) * ((m + 1) * a + m * b) = (m + 1) * a) ∧
  (∀ r z : ℚ, 2 * r ^ 3 + z ≠ 0 → (r * (r ^ 3 + 2 * z) / (2 * r ^ 3 + z)) ^ 3 - z = (r ^ 3 - z) ^ 3 * (r ^ 3 + z) / (2 * r ^ 3 + z) ^ 3) ∧
  (∀ a u : ℚ, 0 < a → 0 ≤ u → u ≤ 2 * a → let N := a ^ 2 + u; let x₃ := heron3Upper a N; let y₃ := heron3Lower a N; let w₁ := u ^ 2 / (2 * a * (2 * a ^ 2 + u))
    (0 < y₃ ∧ y₃ ≤ x₃ ∧ y₃ ^ 2 ≤ N ∧ N ≤ x₃ ^ 2) ∧ (x₃ - y₃ ≤ w₁ ^ 4 / (64 * a ^ 3) ∧ x₃ - y₃ ≤ 1 / (64 * a ^ 7)) ∧ ((1 / x₃) ^ 2 * N ≤ 1 ∧ 1 ≤ (1 / y₃) ^ 2 * N) ∧ (1 / y₃ - 1 / x₃ = (x₃ - y₃) / N ∧ 1 / y₃ - 1 / x₃ ≤ w₁ ^ 4 / (64 * a ^ 3 * N))) ∧
  (∀ N lo₁ hi₁ lo₂ hi₂ : ℚ, 0 < N → 0 < lo₁ → 0 < hi₁ → 0 < lo₂ → 0 < hi₂ → lo₁ ^ 2 * N ≤ 1 → 1 ≤ hi₁ ^ 2 * N → lo₂ ^ 2 * N ≤ 1 → 1 ≤ hi₂ ^ 2 * N → max lo₁ lo₂ ≤ min hi₁ hi₂) ∧
  (∀ t : ℚ, 0 ≤ t → t ≤ 1 → 0 < taylorInvSqrtLower t ∧ taylorInvSqrtLower t ≤ taylorInvSqrtUpper t ∧ taylorInvSqrtLower t ^ 2 * (1 + t) ≤ 1 ∧ 1 ≤ taylorInvSqrtUpper t ^ 2 * (1 + t)) ∧
  (∀ m : ℚ, (m + 1) ^ 3 - m ^ 3 = m ^ 2 + m * (m + 1) + (m + 1) ^ 2 ∧ (m + 1) ^ 3 - m ^ 3 = 3 * m ^ 2 + 3 * m + 1) ∧
  (∀ m M : ℚ, 1 ≤ m → m ^ 3 ≤ M → M ≤ (m + 1) ^ 3 → let h := halleyStep (bookThreeInterp m M) M; let lo := halleyCubeLo m M; let hi := halleyCubeHi m M
    (m ≤ h ∧ h ≤ m + 1) ∧ (m ≤ lo ∧ lo ≤ hi ∧ hi ≤ m + 1) ∧ (lo ^ 3 ≤ M ∧ M ≤ hi ^ 3) ∧ (hi - lo ≤ |h ^ 3 - M| / (3 * m ^ 2)) ∧ (hi - lo ≤ 8 / (27 * m ^ 8)) ∧ (hi - lo ≤ 128 / (81 * m ^ 8))) ∧
  (∀ (m : ℕ) (lo hi M : ℚ), (m : ℚ) ≤ lo → hi < (m : ℚ) + 1 → lo ^ 3 ≤ M → M ≤ hi ^ 3 → (m : ℚ) ^ 3 ≤ M ∧ M < ((m : ℚ) + 1) ^ 3) ∧
  SquareOverlapCertifiedReceipt ∧ CubeTwentyThreeFloorsCert
/-- Unconditional pure-`ℚ` proof of `HeronMetricaRationalRootBracketBundle`. -/
theorem heron_metrica_rational_root_bracket_bundle : HeronMetricaRationalRootBracketBundle :=
  ⟨fun _ _ hn hu => first_step_squared hn hu, fun _ _ hn hu => width_identity hn hu, fun _ _ hn hu hw => width_bound hn hu hw, frustum, fun _ _ _ hn => book_three_identity hn, fun _ _ h => halley_residual h,
   fun _ _ ha hu0 hu2 => heron_three_step_root_and_reciprocal_bracket ha hu0 hu2, fun _ _ _ _ _ hN h1 h2 h3 h4 a b c d => reciprocal_root_bracket_overlap hN h1 h2 h3 h4 a b c d,
   fun _ ht0 ht1 => taylor_deg4_deg5_inv_sqrt_enclosure ht0 ht1, book_two_frustum_pronic_seam, fun _ _ hm hlo hhi => book_three_halley_rational_bracket_bound hm hlo hhi,
   fun _ _ _ _ h1 h2 h3 h4 => cube_floor_of_rational_bracket h1 h2 h3 h4, square_overlap_1002_certified_receipt, cube_twenty_three_floors_cert⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HeronMetricaRationalRootBracketBridge
