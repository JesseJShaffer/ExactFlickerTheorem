module

public import Goldbach.Research.SemiprimeDifference
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# `39-M1b` — Pillar 31 (`v3.14.0`) Species-Resolved Fuss-Geode & Cototient Boundary Bridge

Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous imports, zero RH-track imports) formalization of `FG1`–`FG5`:
1. **`FG1`**: Multi-index marked Fuss-Catalan factorial recurrence, `PrimeEX` cleared collapse, Horner step;
2. **`FG2`**: Pure-`ℚ`/`ℤ` cleared Fuss pincer sign equivalence & critical endpoint vanishing (`k / (k - 1)`);
3. **`FG3`**: Species-marked degree-4/2 receivers (`A`, `Q`, `void`), rank-4 negative control & partial bound;
4. **`FG4`**: Universal odd bilateral Geode `P_{2m+1}(a, b)` for all `m : ℕ` & sparse `B_{2,2}` receipts;
5. **`FG5`**: All-order cototient prime-power boundary equivalence `n^(m - 1) = (n - φ(n))^m ↔ ∃ p, p.Prime ∧ n = p^m`,
   cubic predecessor identities, all-odd negative control `2275 = 5 * 5 * 91`, and master bundle.
-/

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge

set_option autoImplicit false
open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.SemiprimeDifference (cofactor_le_cototient prime_cube_cototient_boundary)

@[expose] public section

/-! ## Section 1: `FG1` Marked Fuss-Catalan Factorial Recurrence & `PrimeEX` Distinction -/

/-- Rising factorial block `∏_{i=0}^{len-1} (a + i + 1)`. -/
def risingProd (a len : ℕ) : ℕ := (Finset.range len).prod (fun i => a + i + 1)
/-- Exact factorial absorption identity `a! * risingProd a len = (a + len)!`. -/
theorem factorial_mul_risingProd (a len : ℕ) : a.factorial * risingProd a len = (a + len).factorial := by
  induction len with
  | zero => unfold risingProd; rw [Finset.prod_range_zero, mul_one, add_zero]
  | succ n ih =>
    unfold risingProd; rw [Finset.prod_range_succ, ← mul_assoc]
    change a.factorial * risingProd a n * (a + n + 1) = (a + (n + 1)).factorial
    rw [ih, show a + (n + 1) = (a + n) + 1 by ring, Nat.factorial_succ]; ring
/-- Integer multi-index Fuss denominator `L! * ∏ m_j!`. -/
def markedFussDen (L prodFact : ℕ) : ℕ := L.factorial * prodFact
/-- **FG1 Cleared Multi-Index Marked Fuss Recurrence** in pure `ℕ`. -/
theorem marked_fuss_increment_mul (k A L m_k prodRest F_m F_next : ℕ) (_hk : 1 ≤ k)
    (hFm : F_m * markedFussDen L (m_k.factorial * prodRest) = A.factorial)
    (hFnext : F_next * markedFussDen (L + (k - 1)) ((m_k + 1).factorial * prodRest) = (A + k).factorial) :
    (m_k + 1) * risingProd L (k - 1) * F_next = F_m * risingProd A k := by
  unfold markedFussDen at hFm hFnext
  have hden_pos : 0 < L.factorial * (m_k.factorial * prodRest) :=
    (Nat.eq_zero_or_pos _).elim (fun h0 => by exfalso; rw [h0, mul_zero] at hFm; exact Nat.ne_of_lt (Nat.factorial_pos A) hFm) id
  apply Nat.eq_of_mul_eq_mul_right hden_pos
  calc (m_k + 1) * risingProd L (k - 1) * F_next * (L.factorial * (m_k.factorial * prodRest))
      = F_next * ((L.factorial * risingProd L (k - 1)) * (((m_k + 1) * m_k.factorial) * prodRest)) := by ring
    _ = (A + k).factorial := by rw [factorial_mul_risingProd L (k - 1), ← Nat.factorial_succ m_k]; exact hFnext
    _ = A.factorial * risingProd A k := (factorial_mul_risingProd A k).symm
    _ = F_m * risingProd A k * (L.factorial * (m_k.factorial * prodRest)) := by rw [← hFm]; ring
/-- Activation switch `X^e = 1 + e * (X - 1)` for `e ∈ {0, 1}`. -/
theorem multiplicative_switch (X : ℤ) (e : ℕ) (he : e = 0 ∨ e = 1) :
    X ^ e = 1 + (e : ℤ) * (X - 1) := by rcases he with rfl | rfl <;> simp
/-- `PrimeEX` collapse carries two ternary channels `s, c`, not a mixed binary/ternary pair. -/
theorem primeex_cleared (a s c : ℚ) : a * (1 - s * a ^ 2) = 1 + c * a ^ 3 ↔ a = 1 + (s + c) * a ^ 3 := by
  have hdiff : a * (1 - s * a ^ 2) - (1 + c * a ^ 3) = a - (1 + (s + c) * a ^ 3) := by ring
  constructor <;> intro h <;> linarith
/-- One step of Horner reduction modulo a monic characteristic cubic. -/
theorem cubic_horner_step (s1 s2 s3 x a b c v : ℤ) (root : x ^ 3 - s1 * x ^ 2 + s2 * x - s3 = 0) :
    x * (a + b * x + c * x ^ 2) + v = (v + c * s3) + (a - c * s2) * x + (b + c * s1) * x ^ 2 := by
  calc x * (a + b * x + c * x ^ 2) + v
      = (v + c * s3) + (a - c * s2) * x + (b + c * s1) * x ^ 2 + c * (x ^ 3 - s1 * x ^ 2 + s2 * x - s3) := by ring
    _ = _ := by rw [root, mul_zero, add_zero]

/-! ## Section 2: `FG2` Pure-`ℚ`/`ℤ` Rational Fuss Pincer & Critical Endpoint Vanishing -/

/-- Cleared Fuss fixed-point form `w - 1 - z * w^k = 0 ↔ w = 1 + z * w^k`. -/
theorem fuss_pincer_clear (w z : ℚ) (k : ℕ) : w - 1 - z * w ^ k = 0 ↔ w = 1 + z * w ^ k := by
  constructor <;> intro h <;> linarith
/-- Cleared-denominator rational identity for the order-`k` Fuss pincer at `w = m / D`, `z = u / v`. -/
theorem fuss_pincer_cleared_int_eq (m D u v : ℤ) (k : ℕ) (hk : 1 ≤ k)
    (hD : (0 : ℚ) < (D : ℚ)) (hv : (0 : ℚ) < (v : ℚ)) :
    (m : ℚ) / (D : ℚ) - 1 - ((u : ℚ) / (v : ℚ)) * ((m : ℚ) / (D : ℚ)) ^ k =
      ((v * (m - D) * D ^ (k - 1) - u * m ^ k : ℤ) : ℚ) / ((v : ℚ) * (D : ℚ) ^ k) := by
  have hDne := ne_of_gt hD; have hvne := ne_of_gt hv; have hDk_ne := ne_of_gt (pow_pos hD k)
  have hDk_split : (D : ℚ) ^ k = (D : ℚ) ^ (k - 1) * (D : ℚ) := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [eq_div_iff (mul_ne_zero hvne hDk_ne)]
  have h1 : ((m : ℚ) / (D : ℚ)) * ((v : ℚ) * (D : ℚ) ^ k) = (v : ℚ) * (m : ℚ) * (D : ℚ) ^ (k - 1) := by
    rw [hDk_split, show ((m : ℚ) / (D : ℚ)) * ((v : ℚ) * ((D : ℚ) ^ (k - 1) * (D : ℚ))) =
      ((m : ℚ) / (D : ℚ) * (D : ℚ)) * ((v : ℚ) * (D : ℚ) ^ (k - 1)) by ring, div_mul_cancel₀ _ hDne]; ring
  have h2 : (((u : ℚ) / (v : ℚ)) * ((m : ℚ) / (D : ℚ)) ^ k) * ((v : ℚ) * (D : ℚ) ^ k) = (u : ℚ) * (m : ℚ) ^ k := by
    rw [div_pow, show ((u : ℚ) / (v : ℚ)) * ((m : ℚ) ^ k / (D : ℚ) ^ k) * ((v : ℚ) * (D : ℚ) ^ k) =
      (((u : ℚ) / (v : ℚ)) * (v : ℚ)) * (((m : ℚ) ^ k / (D : ℚ) ^ k) * (D : ℚ) ^ k) by ring,
      div_mul_cancel₀ _ hvne, div_mul_cancel₀ _ hDk_ne]
  calc ((m : ℚ) / (D : ℚ) - 1 - ((u : ℚ) / (v : ℚ)) * ((m : ℚ) / (D : ℚ)) ^ k) * ((v : ℚ) * (D : ℚ) ^ k)
      = ((m : ℚ) / (D : ℚ)) * ((v : ℚ) * (D : ℚ) ^ k) - ((v : ℚ) * (D : ℚ) ^ k) -
          (((u : ℚ) / (v : ℚ)) * ((m : ℚ) / (D : ℚ)) ^ k) * ((v : ℚ) * (D : ℚ) ^ k) := by ring
    _ = (v : ℚ) * ((m : ℚ) - (D : ℚ)) * (D : ℚ) ^ (k - 1) - (u : ℚ) * (m : ℚ) ^ k := by rw [h1, h2, hDk_split]; ring
    _ = ((v * (m - D) * D ^ (k - 1) - u * m ^ k : ℤ) : ℚ) := by simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow]
/-- Exact integer sign equivalence (`≤ 0`, `≥ 0`, `= 0`) for the cleared Fuss pincer numerator. -/
theorem fuss_pincer_cleared_int_sign (m D u v : ℤ) (k : ℕ) (hk : 1 ≤ k)
    (hD : (0 : ℚ) < (D : ℚ)) (hv : (0 : ℚ) < (v : ℚ)) :
    ((m : ℚ) / (D : ℚ) - 1 - ((u : ℚ) / (v : ℚ)) * ((m : ℚ) / (D : ℚ)) ^ k ≤ 0 ↔ v * (m - D) * D ^ (k - 1) - u * m ^ k ≤ 0) ∧
    (0 ≤ (m : ℚ) / (D : ℚ) - 1 - ((u : ℚ) / (v : ℚ)) * ((m : ℚ) / (D : ℚ)) ^ k ↔ 0 ≤ v * (m - D) * D ^ (k - 1) - u * m ^ k) ∧
    ((m : ℚ) / (D : ℚ) - 1 - ((u : ℚ) / (v : ℚ)) * ((m : ℚ) / (D : ℚ)) ^ k = 0 ↔ v * (m - D) * D ^ (k - 1) - u * m ^ k = 0) := by
  have hden_pos : (0 : ℚ) < (v : ℚ) * (D : ℚ) ^ k := mul_pos hv (pow_pos hD k)
  rw [fuss_pincer_cleared_int_eq m D u v k hk hD hv]
  refine ⟨by rw [div_le_iff₀ hden_pos, zero_mul, Int.cast_nonpos],
    by rw [le_div_iff₀ hden_pos, zero_mul, Int.cast_nonneg_iff], ?_⟩
  rw [div_eq_zero_iff, Int.cast_eq_zero]; exact ⟨fun h => h.resolve_right (ne_of_gt hden_pos), Or.inl⟩
/-- **FG2 Universal Critical Endpoint Vanishing** for all `k ≥ 2` at `w = k / (k - 1)`, `z = (k - 1)^(k - 1) / k^k`. -/
theorem fuss_pincer_critical_endpoint_zero (k : ℕ) (hk : 2 ≤ k) :
    ((k : ℚ) / ((k : ℚ) - 1)) - 1 -
      ((((k : ℚ) - 1) ^ (k - 1)) / ((k : ℚ) ^ k)) * ((k : ℚ) / ((k : ℚ) - 1)) ^ k = 0 := by
  have hk2Q : (2 : ℚ) ≤ (k : ℚ) := (by exact_mod_cast hk)
  have hkm1 : (k : ℚ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hkk : (k : ℚ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt (by linarith)); have hkm1k : ((k : ℚ) - 1) ^ k ≠ 0 := pow_ne_zero k hkm1
  have hsplit : ((k : ℚ) - 1) ^ k = ((k : ℚ) - 1) ^ (k - 1) * ((k : ℚ) - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by linarith : 1 ≤ k)]
  have h1 : (((k : ℚ) / ((k : ℚ) - 1)) - 1) * ((k : ℚ) - 1) = 1 := by rw [sub_mul, div_mul_cancel₀ _ hkm1]; ring
  have h2 : (((k : ℚ) / ((k : ℚ) - 1)) - 1) * ((k : ℚ) ^ k * ((k : ℚ) - 1) ^ k) = (k : ℚ) ^ k * ((k : ℚ) - 1) ^ (k - 1) := by
    rw [hsplit, show (((k : ℚ) / ((k : ℚ) - 1)) - 1) * ((k : ℚ) ^ k * (((k : ℚ) - 1) ^ (k - 1) * ((k : ℚ) - 1))) =
      ((((k : ℚ) / ((k : ℚ) - 1)) - 1) * ((k : ℚ) - 1)) * ((k : ℚ) ^ k * ((k : ℚ) - 1) ^ (k - 1)) by ring, h1, one_mul]
  have h3 : (((((k : ℚ) - 1) ^ (k - 1)) / ((k : ℚ) ^ k)) * ((k : ℚ) / ((k : ℚ) - 1)) ^ k) *
      ((k : ℚ) ^ k * ((k : ℚ) - 1) ^ k) = ((k : ℚ) - 1) ^ (k - 1) * (k : ℚ) ^ k := by
    rw [div_pow, show (((((k : ℚ) - 1) ^ (k - 1)) / ((k : ℚ) ^ k)) * ((k : ℚ) ^ k / ((k : ℚ) - 1) ^ k)) *
      ((k : ℚ) ^ k * ((k : ℚ) - 1) ^ k) = (((((k : ℚ) - 1) ^ (k - 1)) / ((k : ℚ) ^ k)) * (k : ℚ) ^ k) *
      (((k : ℚ) ^ k / ((k : ℚ) - 1) ^ k) * ((k : ℚ) - 1) ^ k) by ring, div_mul_cancel₀ _ hkk, div_mul_cancel₀ _ hkm1k]
  have hzero : (((k : ℚ) / ((k : ℚ) - 1)) - 1 - ((((k : ℚ) - 1) ^ (k - 1)) / ((k : ℚ) ^ k)) *
      ((k : ℚ) / ((k : ℚ) - 1)) ^ k) * ((k : ℚ) ^ k * ((k : ℚ) - 1) ^ k) = 0 := by rw [sub_mul, h2, h3]; ring
  exact mul_right_cancel₀ (mul_ne_zero hkk hkm1k) (hzero.trans (zero_mul _).symm)
/-- Exact cubic critical endpoint specialization (`k = 3`, `w = 3/2`, `z = 4/27`). -/
theorem fuss_pincer_cubic_critical_3_2 : (3 / 2 : ℚ) - 1 - (4 / 27 : ℚ) * (3 / 2 : ℚ) ^ 3 = 0 := by norm_num

/-! ## Section 3: `FG3` Species-Marked Degree-4 & Degree-2 Bilateral Receivers -/

/-- Signed quadratic Geode face `A(r) = r^2 - 4 r + 3 = 3 - 3 r + 2 * C(r, 2)`. -/
def A (r : ℕ) : ℤ := (r : ℤ) ^ 2 - 4 * (r : ℤ) + 3
/-- Rank-2 repeated-triprime species indicator `Q(r) = [r = 2]`. -/
def Q (r : ℕ) : ℤ := if r = 2 then 1 else 0
/-- Void indicator `void(r) = [r = 0]`. -/
def void (r : ℕ) : ℤ := if r = 0 then 1 else 0
private theorem two_mul_choose_two_int (r : ℕ) : 2 * (Nat.choose r 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
  induction r with
  | zero => norm_num
  | succ n ih =>
    have hstep : (n + 1).choose 2 = n + n.choose 2 := by have h := Nat.choose_succ_succ' n 1; rw [Nat.choose_one_right] at h; exact h
    rw [hstep]; simp only [Nat.cast_add, Nat.cast_one]
    calc 2 * ((n : ℤ) + (n.choose 2 : ℤ)) = 2 * (n : ℤ) + 2 * (n.choose 2 : ℤ) := by ring
      _ = ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) := by rw [ih]; ring
/-- Exact binomial-moment form `A(r) = 3 - 3 r + 2 * C(r, 2)`. -/
theorem A_eq_choose_form (r : ℕ) : A r = 3 - 3 * (r : ℤ) + 2 * (Nat.choose r 2 : ℤ) := by
  unfold A; rw [two_mul_choose_two_int r]; ring
/-- Single-arm fourth-root species-marked identity on proved rank domain `r ≤ 3`. -/
theorem rank_le_three_typed : ∀ r : ℕ, r ≤ 3 → A r + Q r = 3 * void r
  | 0, _ => by norm_num [A, Q, void]
  | 1, _ => by norm_num [A, Q, void]
  | 2, _ => by norm_num [A, Q, void]
  | 3, _ => by norm_num [A, Q, void]
  | _ + 4, h => by exfalso; linarith
/-- Bilateral species-marked degree-4 identity on proved fourth-root support `a, b ≤ 3`. -/
theorem bilateral_typed (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    (A a + Q a) * (A b + Q b) = 9 * (void a * void b) := by
  rw [rank_le_three_typed a ha, rank_le_three_typed b hb]; ring
private theorem one_sub_eq_void : ∀ r : ℕ, r ≤ 1 → 1 - (r : ℤ) = void r
  | 0, _ => by norm_num [void]
  | 1, _ => by norm_num [void]
  | _ + 2, h => by exfalso; linarith
/-- Bilateral cubic-rough degree-2 identity on rank `a, b ≤ 1`. -/
theorem bilateral_cubic (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    (1 - (a : ℤ)) * (1 - (b : ℤ)) = void a * void b := by rw [one_sub_eq_void a ha, one_sub_eq_void b hb]
/-- Negative control at `r = 4` enforcing the proved fourth-power support domain `r ≤ 3`. -/
theorem rank_four_negative_control : A 4 = 3 ∧ A 4 + Q 4 = 3 ∧ void 4 = 0 := by norm_num [A, Q, void]
private theorem Q_nonneg (r : ℕ) : 0 ≤ Q r := by unfold Q; split_ifs <;> norm_num
private theorem void_nonneg (r : ℕ) : 0 ≤ void r := by unfold void; split_ifs <;> norm_num
/-- Exact bilateral partial-receiver deficit identity on `a, b ≤ 3`. -/
theorem bilateral_partial_exact_deficit (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    A a * A b - Q a * Q b + 3 * (Q a * void b + Q b * void a) = 9 * (void a * void b) := by
  have h1 := rank_le_three_typed a ha; have h2 := rank_le_three_typed b hb
  calc A a * A b - Q a * Q b + 3 * (Q a * void b + Q b * void a)
      = A a * A b - Q a * Q b + Q a * (3 * void b) + Q b * (3 * void a) := by ring
    _ = (A a + Q a) * (A b + Q b) := by rw [← h1, ← h2]; ring
    _ = 9 * (void a * void b) := bilateral_typed a b ha hb
/-- **FG3 Partial Lower Bound:** for all `a, b ≤ 3`, `A(a) * A(b) - Q(a) * Q(b) ≤ 9 * void(a) * void(b)`. -/
theorem bilateral_partial_lower_bound (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    A a * A b - Q a * Q b ≤ 9 * (void a * void b) := by
  linarith [bilateral_partial_exact_deficit a b ha hb,
    mul_nonneg (Q_nonneg a) (void_nonneg b), mul_nonneg (Q_nonneg b) (void_nonneg a)]

/-! ## Section 4: `FG4` Universal Odd Bilateral Geode Family `P_{2m+1}(a, b)` & Sparse `B_{2,2}` -/

/-- Exact signed Bonferroni base `G_{2m+1,bonf}(r)`: `1` at `r = 0` and `-C(r - 1, 2m + 1)` for `r ≥ 1`. -/
def oddBonfGeode (m r : ℕ) : ℤ := if r = 0 then 1 else -(Nat.choose (r - 1) (2 * m + 1) : ℤ)
/-- Universal odd bilateral Geode family `P_{2m+1}(a, b)`. -/
def oddBilateralGeode (m a b : ℕ) : ℤ :=
  ((m + 1 : ℕ) : ℤ) ^ 2 * oddBonfGeode m (a + b) +
    (Nat.choose a m : ℤ) * (Nat.choose b m : ℤ) * ((a + b : ℤ) - (2 * m + 1 : ℤ))
/-- Void normalization `P_{2m+1}(0, 0) = (m + 1)^2` for all `m ≥ 1`. -/
theorem oddBilateralGeode_zero_zero (m : ℕ) (hm : 1 ≤ m) :
    oddBilateralGeode m 0 0 = ((m + 1 : ℕ) : ℤ) ^ 2 := by
  unfold oddBilateralGeode oddBonfGeode; rw [Nat.choose_eq_zero_of_lt (by linarith : 0 < m)]; simp
/-- Small-rank nonpositivity `P_{2m+1}(a, b) ≤ 0` on `1 ≤ a + b ≤ 2m + 1` for all `m : ℕ`. -/
theorem oddBilateralGeode_nonpos_small (m a b : ℕ) (h1 : 1 ≤ a + b) (hle : a + b ≤ 2 * m + 1) :
    oddBilateralGeode m a b ≤ 0 := by
  unfold oddBilateralGeode oddBonfGeode
  have hlt : a + b - 1 < 2 * m + 1 := Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one, Nat.sub_add_cancel h1]; exact hle)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_gt h1)), Nat.choose_eq_zero_of_lt hlt]; simp only [Nat.cast_zero, neg_zero, mul_zero, zero_add]
  have hleZ : (a : ℤ) + (b : ℤ) ≤ 2 * (m : ℤ) + 1 := (by exact_mod_cast hle)
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
/-- Sharp diagonal cancellation `P_{2m+1}(m + 1, m + 1) = 0` for all `m : ℕ`. -/
theorem oddBilateralGeode_sharp_at_diag (m : ℕ) : oddBilateralGeode m (m + 1) (m + 1) = 0 := by
  unfold oddBilateralGeode oddBonfGeode
  rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_gt (by linarith : 0 < (m + 1) + (m + 1)))),
    Nat.sub_eq_of_eq_add (by ring : (m + 1) + (m + 1) = (2 * m + 1) + 1),
    Nat.choose_self, Nat.choose_succ_self_right]; simp only [Nat.cast_add, Nat.cast_one]; ring
/-- One-unit arm-balancing integer cross-product step `(a + 1 - m) * b ≤ (a + 1) * (b - m)` for `a + 1 ≤ b`. -/
theorem oddBilateralGeode_balance_step_int (m a b : ℕ) (hab : a + 1 ≤ b) :
    ((a : ℤ) + 1 - (m : ℤ)) * (b : ℤ) ≤ ((a : ℤ) + 1) * ((b : ℤ) - (m : ℤ)) := by
  have habZ : (a : ℤ) + 1 ≤ (b : ℤ) := (by exact_mod_cast hab)
  linarith [mul_nonneg (Nat.cast_nonneg m) (show (0 : ℤ) ≤ (b : ℤ) - ((a : ℤ) + 1) by linarith),
    show ((a : ℤ) + 1) * ((b : ℤ) - (m : ℤ)) - ((a : ℤ) + 1 - (m : ℤ)) * (b : ℤ) =
      (m : ℤ) * ((b : ℤ) - ((a : ℤ) + 1)) by ring]
private theorem nat_sub_cast_int {x y : ℕ} (h : y ≤ x) : ((x - y : ℕ) : ℤ) = (x : ℤ) - (y : ℤ) := by
  have hZ : ((x - y : ℕ) : ℤ) + (y : ℤ) = (x : ℤ) := (by exact_mod_cast Nat.sub_add_cancel h); linarith
private theorem choose_mul_choose_le_balanced_step (m a b : ℕ) (hab : a + 1 ≤ b) :
    Nat.choose a m * Nat.choose b m ≤ Nat.choose (a + 1) m * Nat.choose (b - 1) m := by
  rcases lt_or_ge a m with ham | hma
  · rw [Nat.choose_eq_zero_of_lt ham, zero_mul]; exact Nat.zero_le _
  · have h2 : (b - 1).choose m * b = b.choose m * (b - m) := by
      have h := Nat.choose_mul_succ_eq (b - 1) m; rwa [Nat.sub_add_cancel (by linarith : 1 ≤ b)] at h
    have hstepZ : (((a + 1 - m) * b : ℕ) : ℤ) ≤ (((a + 1) * (b - m) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, nat_sub_cast_int (by linarith : m ≤ a + 1),
        nat_sub_cast_int (by linarith : m ≤ b), Nat.cast_add, Nat.cast_one]
      exact oddBilateralGeode_balance_step_int m a b hab
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos a) (Nat.sub_pos_of_lt (by linarith : m < b)))
    calc a.choose m * b.choose m * ((a + 1) * (b - m)) = (a.choose m * (a + 1)) * (b.choose m * (b - m)) := by ring
      _ = (a + 1).choose m * (b - 1).choose m * ((a + 1 - m) * b) := by rw [Nat.choose_mul_succ_eq a m, ← h2]; ring
      _ ≤ (a + 1).choose m * (b - 1).choose m * ((a + 1) * (b - m)) := Nat.mul_le_mul_left _ (Int.ofNat_le.mp hstepZ)
private theorem choose_mul_choose_le_shift (m p : ℕ) :
    ∀ k a : ℕ, a.choose m * (a + 2 * k + p).choose m ≤ (a + k).choose m * (a + k + p).choose m
  | 0, _ => by simp
  | k + 1, a => by
    have h1 := choose_mul_choose_le_balanced_step m a (a + 2 * (k + 1) + p) (by linarith)
    rw [show a + 2 * (k + 1) + p - 1 = (a + 1) + 2 * k + p from Nat.sub_eq_of_eq_add (by ring)] at h1
    have h2 := choose_mul_choose_le_shift m p k (a + 1); rw [show a + 1 + k = a + (k + 1) by ring] at h2
    exact h1.trans h2
private theorem choose_mul_choose_le_half (m a b : ℕ) :
    a.choose m * b.choose m ≤ ((a + b) / 2).choose m * ((a + b) - (a + b) / 2).choose m := by
  have half_le (x y : ℕ) (hle : x ≤ y) :
      x.choose m * y.choose m ≤ ((x + y) / 2).choose m * ((x + y) - (x + y) / 2).choose m := by
    let d := y - x; let k := d / 2; let p := d % 2
    have hxy : x + (2 * k + p) = y := (by dsimp [d, k, p]; linarith [Nat.div_add_mod (y - x) 2, Nat.sub_add_cancel hle])
    have hp_lt : p < 2 := Nat.mod_lt d (by norm_num : 0 < 2)
    have hdiv : (x + y) / 2 = x + k := by
      rw [show x + y = 2 * (x + k) + p by linarith, Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt hp_lt, add_zero]
    rw [hdiv, Nat.sub_eq_of_eq_add (by linarith : x + y = (x + k + p) + (x + k)), show y = x + 2 * k + p by linarith]
    exact choose_mul_choose_le_shift m p k x
  rcases le_total a b with hle | hle
  · exact half_le a b hle
  · rw [mul_comm (a.choose m), add_comm a b]; exact half_le b a hle
private theorem balanced_choose_le_bonf_core (m s : ℕ) :
    (2 * m + 1) * (((2 * m + 2 + s) / 2).choose m * ((2 * m + 2 + s) - (2 * m + 2 + s) / 2).choose m) ≤
      (m + 1) ^ 2 * (2 * m + 1 + s).choose (2 * m) := by
  induction s with
  | zero =>
    have hdiv : (2 * m + 2 + 0) / 2 = m + 1 := by
      rw [show 2 * m + 2 + 0 = 2 * (m + 1) by ring, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [hdiv, Nat.sub_eq_of_eq_add (by ring : 2 * m + 2 + 0 = (m + 1) + (m + 1)), add_zero,
      Nat.choose_succ_self_right m, Nat.choose_succ_self_right (2 * m)]; exact le_of_eq (by ring)
  | succ s ih =>
    let r := 2 * m + 2 + s; let t := r / 2; let u := r - t
    have hdm : 2 * t + r % 2 = r := Nat.div_add_mod r 2
    have hmod_lt : r % 2 < 2 := Nat.mod_lt r (by norm_num : 0 < 2)
    have hstep_prod : ((r + 1) / 2).choose m * ((r + 1) - (r + 1) / 2).choose m = (t + 1).choose m * u.choose m := by
      rcases Nat.eq_zero_or_pos (r % 2) with h0 | h1
      · have hr_eq : r = 2 * t := (by linarith); have hu : u = t := Nat.sub_eq_of_eq_add (by linarith)
        have hd : (r + 1) / 2 = t := by
          rw [hr_eq, Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt (by norm_num : 1 < 2), add_zero]
        rw [hd, Nat.sub_eq_of_eq_add (by linarith : r + 1 = (t + 1) + t), hu, mul_comm]
      · have hmod1 : r % 2 = 1 := le_antisymm (Nat.le_of_lt_succ hmod_lt) h1
        have hu : u = t + 1 := Nat.sub_eq_of_eq_add (by linarith)
        have hd : (r + 1) / 2 = t + 1 := by
          rw [show r + 1 = 2 * (t + 1) by linarith, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        rw [hd, Nat.sub_eq_of_eq_add (by linarith : r + 1 = (t + 1) + (t + 1)), hu]
    have h2 := Nat.div_le_div_right (c := 2) (show 2 * (m + 1) ≤ r by dsimp [r]; linarith)
    have ht_lb : m + 1 ≤ t := by rwa [Nat.mul_div_cancel_left (m + 1) (by norm_num : 0 < 2)] at h2
    have hr_lb : 2 * m + 2 ≤ r := (by dsimp [r]; linarith); have hr_le : r ≤ 2 * t + 1 := (by linarith [Nat.le_of_lt_succ hmod_lt])
    have hcrossZ : (((t + 1) * (r - 2 * m) : ℕ) : ℤ) ≤ ((r * (t + 1 - m) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, nat_sub_cast_int (by linarith : 2 * m ≤ r),
        nat_sub_cast_int (by linarith : m ≤ t + 1), Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by rfl, Nat.cast_add, Nat.cast_one]
      have hleZ : (r : ℤ) ≤ 2 * (t : ℤ) + 1 := (by exact_mod_cast hr_le)
      linarith [mul_nonneg (Nat.cast_nonneg m) (show (0 : ℤ) ≤ 2 * ((t : ℤ) + 1) - (r : ℤ) by linarith),
        show (r : ℤ) * ((t : ℤ) + 1 - (m : ℤ)) - ((t : ℤ) + 1) * ((r : ℤ) - 2 * (m : ℤ)) =
          (m : ℤ) * (2 * ((t : ℤ) + 1) - (r : ℤ)) by ring]
    have hr_ch : (2 * m + 1 + s).choose (2 * m) * r = r.choose (2 * m) * (r - 2 * m) := by
      have h := Nat.choose_mul_succ_eq (2 * m + 1 + s) (2 * m); rwa [show 2 * m + 1 + s + 1 = r by dsimp [r]; ring] at h
    rw [show 2 * m + 2 + (s + 1) = r + 1 by dsimp [r]; ring, show 2 * m + 1 + (s + 1) = r by dsimp [r]; ring, hstep_prod]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.sub_pos_of_lt (by linarith : m < t + 1)) (Nat.sub_pos_of_lt (by linarith : 2 * m < r)))
    calc (2 * m + 1) * ((t + 1).choose m * u.choose m) * ((t + 1 - m) * (r - 2 * m))
        = (2 * m + 1) * ((t + 1).choose m * (t + 1 - m)) * u.choose m * (r - 2 * m) := by ring
      _ = (2 * m + 1) * (t.choose m * u.choose m) * ((t + 1) * (r - 2 * m)) := by rw [← Nat.choose_mul_succ_eq t m]; ring
      _ ≤ (2 * m + 1) * (t.choose m * u.choose m) * (r * (t + 1 - m)) := Nat.mul_le_mul_left _ (Int.ofNat_le.mp hcrossZ)
      _ ≤ (m + 1) ^ 2 * (2 * m + 1 + s).choose (2 * m) * (r * (t + 1 - m)) := Nat.mul_le_mul_right _ ih
      _ = (m + 1) ^ 2 * ((2 * m + 1 + s).choose (2 * m) * r) * (t + 1 - m) := by ring
      _ = (m + 1) ^ 2 * r.choose (2 * m) * ((t + 1 - m) * (r - 2 * m)) := by rw [hr_ch]; ring
/-- **FG4 Universal All-`m` Nonpositivity:** for EVERY `m : ℕ` and `(a, b) ≠ (0, 0)`, `P_{2m+1}(a, b) ≤ 0`. -/
theorem oddBilateralGeode_nonpos_all (m a b : ℕ) (hne : (a, b) ≠ (0, 0)) : oddBilateralGeode m a b ≤ 0 := by
  have h1 : 1 ≤ a + b := (Nat.eq_zero_or_pos a).elim
    (fun ha0 => (Nat.eq_zero_or_pos b).elim (fun hb0 => absurd (Prod.ext ha0 hb0) hne) (fun _ => by linarith)) (fun _ => by linarith)
  rcases le_or_gt (a + b) (2 * m + 1) with hle | hgt
  · exact oddBilateralGeode_nonpos_small m a b h1 hle
  · let r := a + b; let s := r - (2 * m + 2)
    have hr_ab : a + b = 2 * m + 2 + s := (by dsimp [s, r]; linarith [Nat.sub_add_cancel (Nat.succ_le_of_lt hgt)])
    have hr1_eq : r - 1 = 2 * m + 1 + s := Nat.sub_eq_of_eq_add (by dsimp [r]; linarith)
    have hcomb : (2 * m + 1) * (a.choose m * b.choose m) ≤ (m + 1) ^ 2 * (r - 1).choose (2 * m) :=
      (Nat.mul_le_mul_left _ (choose_mul_choose_le_half m a b)).trans (by rw [hr1_eq, hr_ab]; exact balanced_choose_le_bonf_core m s)
    have habs : (r - 1).choose (2 * m + 1) * (2 * m + 1) = (r - 1).choose (2 * m) * (s + 1) := by
      rw [Nat.choose_succ_right_eq (r - 1) (2 * m), Nat.sub_eq_of_eq_add (by linarith : r - 1 = (s + 1) + 2 * m)]
    have hnat : a.choose m * b.choose m * (s + 1) ≤ (m + 1) ^ 2 * (r - 1).choose (2 * m + 1) :=
      Nat.le_of_mul_le_mul_right (calc a.choose m * b.choose m * (s + 1) * (2 * m + 1)
          = (2 * m + 1) * (a.choose m * b.choose m) * (s + 1) := by ring
        _ ≤ (m + 1) ^ 2 * (r - 1).choose (2 * m) * (s + 1) := Nat.mul_le_mul_right _ hcomb
        _ = (m + 1) ^ 2 * ((r - 1).choose (2 * m) * (s + 1)) := by ring
        _ = (m + 1) ^ 2 * (r - 1).choose (2 * m + 1) * (2 * m + 1) := by rw [← habs]; ring) (Nat.succ_pos (2 * m))
    have hnatZ : ((a.choose m * b.choose m * (s + 1) : ℕ) : ℤ) ≤ (((m + 1) ^ 2 * (r - 1).choose (2 * m + 1) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hnat
    have hgapZ : (a + b : ℤ) - (2 * m + 1 : ℤ) = ((s + 1 : ℕ) : ℤ) := by
      have hrZ : (a : ℤ) + (b : ℤ) = 2 * (m : ℤ) + 2 + (s : ℤ) := (by exact_mod_cast hr_ab)
      simp only [Nat.cast_add, Nat.cast_one]; linarith
    unfold oddBilateralGeode oddBonfGeode
    rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_gt h1)), hgapZ, mul_neg]
    simp only [Nat.cast_mul, Nat.cast_pow] at hnatZ
    change -(((m + 1 : ℕ) : ℤ) ^ 2 * ((r - 1).choose (2 * m + 1) : ℤ)) + (a.choose m : ℤ) * (b.choose m : ℤ) * ((s + 1 : ℕ) : ℤ) ≤ 0
    linarith
/-- Exact sparse `B_{2,2}` primorial floor receipts (`18 @ 23#`, `63 @ 29#`, `228 @ 31#`). -/
theorem sparse_b22_primorial_floor_receipts :
    2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 = (223092870 : ℕ) ∧ 223092870 * 29 = (6469693230 : ℕ) ∧
    6469693230 * 31 = (200560490130 : ℕ) ∧ (18 : ℕ) / 9 = 2 ∧ (63 : ℕ) / 9 = 7 ∧ (228 : ℕ) / 9 = 25 := by norm_num

/-! ## Section 5: `FG5` All-Order Cototient Prime-Power Boundary Gates & Master Bundle -/

/-- Polynomial rank exclusion receiver: `p^(m + 1) ≤ p * k`, `k ≤ delta` implies `(p * k)^m ≤ delta^(m + 1)`. -/
theorem high_cototient_excludes_rank_m (p k m delta : ℕ) (hp : 0 < p)
    (hpower : p ^ (m + 1) ≤ p * k) (hcof : k ≤ delta) : (p * k) ^ m ≤ delta ^ (m + 1) := by
  have hpk : p ^ m ≤ k := Nat.le_of_mul_le_mul_left (by rw [← pow_succ']; exact hpower) hp
  calc (p * k) ^ m = p ^ m * k ^ m := mul_pow p k m
    _ ≤ k * k ^ m := Nat.mul_le_mul_right _ hpk
    _ = k ^ (m + 1) := (pow_succ' k m).symm
    _ ≤ delta ^ (m + 1) := Nat.pow_le_pow_left hcof _
/-- Strict-reverse cototient rank gate wired to `cofactor_le_cototient`. -/
theorem strict_cototient_excludes_minFac_power (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hstrict : (n - Nat.totient n) ^ m < n ^ (m - 1)) : n < n.minFac ^ m := by
  have hp := Nat.minFac_prime (by linarith : n ≠ 1)
  have hprod : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hcof : n / n.minFac ≤ n - Nat.totient n := by have h := cofactor_le_cototient (k := n / n.minFac) hp; rwa [hprod] at h
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (by linarith : 1 ≤ m)
  rcases lt_or_ge n (n.minFac ^ m) with hlt | hge
  · exact hlt
  · have hle := high_cototient_excludes_rank_m n.minFac (n / n.minFac) (m - 1) (n - Nat.totient n) hp.pos
      (by rw [hm1, hprod]; exact hge) hcof
    rw [hprod, hm1] at hle; exact absurd hstrict (not_lt_of_ge hle)
/-- **FG5 All-Order Cototient Prime-Power Boundary Equivalence:** for `n ≥ 2`, `m ≥ 2`,
    `n^(m - 1) = (n - φ(n))^m ↔ ∃ p, p.Prime ∧ n = p^m`. -/
theorem cototient_power_boundary_iff_prime_power (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    n ^ (m - 1) = (n - Nat.totient n) ^ m ↔ ∃ p : ℕ, p.Prime ∧ n = p ^ m := by
  constructor
  · intro heq
    let δ := n - Nat.totient n
    have hn0 : n ≠ 0 := Nat.ne_of_gt (by linarith); have hm0 : m ≠ 0 := Nat.ne_of_gt (by linarith)
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (by linarith : 1 ≤ m)
    have hp := Nat.minFac_prime (by linarith : n ≠ 1)
    have hprod : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hcof : n / n.minFac ≤ δ := by have h := cofactor_le_cototient (k := n / n.minFac) hp; rwa [hprod] at h
    have hcop : Nat.Coprime m (m - 1) := by
      rw [← hm1]; exact (Nat.coprime_self_add_left (m := m - 1) (n := 1)).mpr (Nat.coprime_one_left (m - 1))
    have hdvd_fac : ∀ q : ℕ, m ∣ n.factorization q := fun q => hcop.dvd_of_dvd_mul_left ⟨δ.factorization q, by
      simpa only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using congrArg (fun x => x.factorization q) heq⟩
    let t := ∏ q ∈ n.primeFactors, q ^ (n.factorization q / m)
    have htm : t ^ m = n := calc
      t ^ m = ∏ q ∈ n.primeFactors, (q ^ (n.factorization q / m)) ^ m := (Finset.prod_pow _ _ _).symm
      _ = ∏ q ∈ n.primeFactors, q ^ (n.factorization q) :=
          Finset.prod_congr rfl fun q _ => by rw [← pow_mul, Nat.div_mul_cancel (hdvd_fac q)]
      _ = n.factorization.prod (· ^ ·) := (Nat.prod_factorization_eq_prod_primeFactors (n := n) (· ^ ·)).symm
      _ = n := Nat.prod_factorization_pow_eq_self hn0
    have hδm : (t ^ (m - 1)) ^ m = δ ^ m := calc
      (t ^ (m - 1)) ^ m = t ^ ((m - 1) * m) := (pow_mul t (m - 1) m).symm
      _ = (t ^ m) ^ (m - 1) := by rw [mul_comm, pow_mul]
      _ = δ ^ m := by rw [htm, heq]
    have hδ : δ = t ^ (m - 1) := by
      rcases lt_trichotomy δ (t ^ (m - 1)) with hlt | hEq | hgt
      · exact absurd hδm.symm (ne_of_lt (Nat.pow_lt_pow_left hlt hm0))
      · exact hEq
      · exact absurd hδm.symm (ne_of_gt (Nat.pow_lt_pow_left hgt hm0))
    have ht_pos : 0 < t := (Nat.eq_zero_or_pos t).elim (fun ht0 => by exfalso; rw [ht0, zero_pow hm0] at htm; linarith) id
    have hmin_dvd_tm : n.minFac ∣ t ^ m := by rw [htm]; exact Nat.minFac_dvd n
    have hmin_le_t : n.minFac ≤ t := Nat.le_of_dvd ht_pos (hp.dvd_of_dvd_pow hmin_dvd_tm)
    have ht_le_min : t ≤ n.minFac := Nat.le_of_mul_le_mul_right (calc
      t * t ^ (m - 1) = n := by rw [← pow_succ', hm1, htm]
      _ = n.minFac * (n / n.minFac) := hprod.symm
      _ ≤ n.minFac * δ := Nat.mul_le_mul_left _ hcof
      _ = n.minFac * t ^ (m - 1) := by rw [hδ]) (pow_pos ht_pos (m - 1))
    exact ⟨t, (le_antisymm ht_le_min hmin_le_t) ▸ hp, htm.symm⟩
  · rintro ⟨p, hp, rfl⟩
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (by linarith : 1 ≤ m)
    have hadd : p ^ m = p ^ (m - 1) * (p - 1) + p ^ (m - 1) := calc
      p ^ m = p ^ (m - 1) * p := by rw [← pow_succ, hm1]
      _ = p ^ (m - 1) * ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_le]
      _ = p ^ (m - 1) * (p - 1) + p ^ (m - 1) := by ring
    have hcot : p ^ m - Nat.totient (p ^ m) = p ^ (m - 1) := by
      rw [Nat.totient_prime_pow hp (by linarith : 0 < m), hadd, Nat.add_sub_cancel_left]
    rw [hcot, ← pow_mul, ← pow_mul, mul_comm]
/-- Shifted product signatures `V_+`, `V_-` recover `s1 = a + b + c` and `s2 = ab + ac + bc`. -/
theorem triple_predecessor_successor (a b c : ℤ) :
    (a + 1) * (b + 1) * (c + 1) + (a - 1) * (b - 1) * (c - 1) - 2 * a * b * c = 2 * (a + b + c) ∧
    (a + 1) * (b + 1) * (c + 1) - (a - 1) * (b - 1) * (c - 1) - 2 = 2 * (a * b + a * c + b * c) := ⟨by ring, by ring⟩
/-- All-odd negative control `(5, 5, 91)` (`n = 2275`): `φ(2275) = 1440 = (5 - 1)^2 * (91 - 1)`. -/
theorem cototient_all_odd_negative_control_2275 :
    5 * 5 * 91 = 2275 ∧ Nat.totient 2275 = 1440 ∧ (5 - 1) * (5 - 1) * (91 - 1) = 1440 := by
  have hp5 : Nat.Prime 5 := (by norm_num); have hp7 : Nat.Prime 7 := (by norm_num); have hp13 : Nat.Prime 13 := (by norm_num)
  have cop_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have htot : Nat.totient 2275 = 1440 := by
    rw [show (2275 : ℕ) = 5 ^ 2 * (7 * 13) by norm_num,
      Nat.totient_mul (((cop_of_ne hp5 hp7 (by norm_num)).mul_right (cop_of_ne hp5 hp13 (by norm_num))).pow_left 2),
      Nat.totient_mul (cop_of_ne hp7 hp13 (by norm_num)),
      Nat.totient_prime_pow hp5 (by norm_num : 0 < 2), Nat.totient_prime hp7, Nat.totient_prime hp13]; norm_num
  exact ⟨by norm_num, htot, by norm_num⟩

/-- Master `39-M1b` pure-discrete `FG1`–`FG5` Species-Resolved Fuss-Geode & Cototient Bundle. -/
def SpeciesResolvedFussGeodeBundle : Prop :=
  (∀ a len : ℕ, a.factorial * risingProd a len = (a + len).factorial) ∧
  (∀ k A L m_k prodRest F_m F_next : ℕ, 1 ≤ k → F_m * markedFussDen L (m_k.factorial * prodRest) = A.factorial →
    F_next * markedFussDen (L + (k - 1)) ((m_k + 1).factorial * prodRest) = (A + k).factorial →
    (m_k + 1) * risingProd L (k - 1) * F_next = F_m * risingProd A k) ∧
  (∀ a s c : ℚ, a * (1 - s * a ^ 2) = 1 + c * a ^ 3 ↔ a = 1 + (s + c) * a ^ 3) ∧
  (∀ k : ℕ, 2 ≤ k → ((k : ℚ) / ((k : ℚ) - 1)) - 1 - ((((k : ℚ) - 1) ^ (k - 1)) / ((k : ℚ) ^ k)) * ((k : ℚ) / ((k : ℚ) - 1)) ^ k = 0) ∧
  ((3 / 2 : ℚ) - 1 - (4 / 27 : ℚ) * (3 / 2 : ℚ) ^ 3 = 0) ∧
  (∀ a b : ℕ, a ≤ 3 → b ≤ 3 → (A a + Q a) * (A b + Q b) = 9 * (void a * void b) ∧ A a * A b - Q a * Q b ≤ 9 * (void a * void b)) ∧
  (A 4 = 3 ∧ A 4 + Q 4 = 3 ∧ void 4 = 0) ∧
  (∀ m : ℕ, 1 ≤ m → oddBilateralGeode m 0 0 = ((m + 1 : ℕ) : ℤ) ^ 2) ∧
  (∀ m : ℕ, oddBilateralGeode m (m + 1) (m + 1) = 0) ∧
  (∀ m a b : ℕ, (a, b) ≠ (0, 0) → oddBilateralGeode m a b ≤ 0) ∧
  (∀ n m : ℕ, 2 ≤ n → 2 ≤ m → (n ^ (m - 1) = (n - Nat.totient n) ^ m ↔ ∃ p : ℕ, p.Prime ∧ n = p ^ m)) ∧
  (∀ p : ℕ, Nat.Prime p → p ^ 3 + 1 = (p ^ 3).totient + (p ^ 2 + 1) ∧ (p ^ 3) ^ 2 = (p ^ 2) ^ 3) ∧
  (5 * 5 * 91 = 2275 ∧ Nat.totient 2275 = 1440 ∧ (5 - 1) * (5 - 1) * (91 - 1) = 1440)
/-- Unconditional pure-discrete proof of `SpeciesResolvedFussGeodeBundle`. -/
theorem speciesResolvedFussGeodeBundle_holds : SpeciesResolvedFussGeodeBundle :=
  ⟨factorial_mul_risingProd, marked_fuss_increment_mul, primeex_cleared,
   fuss_pincer_critical_endpoint_zero, fuss_pincer_cubic_critical_3_2,
   fun a b ha hb => ⟨bilateral_typed a b ha hb, bilateral_partial_lower_bound a b ha hb⟩,
   rank_four_negative_control, oddBilateralGeode_zero_zero, oddBilateralGeode_sharp_at_diag,
   oddBilateralGeode_nonpos_all, cototient_power_boundary_iff_prime_power,
   fun _ hp => prime_cube_cototient_boundary hp, cototient_all_odd_negative_control_2275⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge
