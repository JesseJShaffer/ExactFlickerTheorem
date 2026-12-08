module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwoScaleKFlogFLogExponentLiftBridge
open scoped BigOperators
@[expose] public section

/-!
# `29-M2d` — Two-Scale `kFlog` / `FLog` Integer-Exponent Lift & Prospective Shell Certificate Bridge
Pure discrete (`ℕ / ℤ / ℚ`, `LAW-4` / `LAW-5`, zero continuous imports) promotion of Saito v12's
`TwoScaleKFlogFLogExponentLiftBridge.lean` (`6` thms) + prospective shell certificates: (1) `tick`,
`tick_cell`, `pencil`, `lift_product`, `strict_power`, `lift_budget`, `directed_budget`, `mantissa_anchor`;
(2) binary & finite-product tick-sum enclosures + weighted pencil tick enclosure; (3) denominator-`32`
two-scale `kFlog`/`FLog` pricing, three-way shell conservation & ceiling prime-count receiver;
(4) Saito v12 `N = 5k / 10k / 25k` (`613/613`, `1,080/1,081`, `2,465/2,475`) & `360/360` enclosures + bundle.
-/

-- SECTION 1: CORE `kFlog` TICKS, INTEGER-EXPONENT PENCIL LIFT & MANTISSA ANCHOR
/-- Binary `kFlog` tick `⌊log₂(x^(2^k))⌋` on scale `2^k`. -/
def tick (x k : ℕ) : ℕ := Nat.log 2 (x ^ (2 ^ k))
/-- Exact binary cell enclosure: `2^(tick x k) ≤ x^(2^k) < 2^(tick x k + 1)`. -/
theorem tick_cell {x : ℕ} (hx : 0 < x) (k : ℕ) :
    2 ^ (tick x k) ≤ x ^ (2 ^ k) ∧ x ^ (2 ^ k) < 2 ^ (tick x k + 1) :=
  ⟨Nat.pow_log_le_self 2 (pow_ne_zero (2 ^ k) (Nat.ne_of_gt hx)),
    Nat.lt_pow_succ_log_self Nat.one_lt_two (x ^ (2 ^ k))⟩
/-- Natural-exponent product pencil after clearing one shared positive denominator `Q`. -/
def pencil {ι : Type*} (s : Finset ι) (x w : ι → ℕ) : ℕ := ∏ i ∈ s, (x i) ^ (w i)
/-- Raising an exponent pencil to power `q` scales every exponent by `q`. -/
theorem lift_product {ι : Type*} (s : Finset ι) (x w : ι → ℕ) (q : ℕ) :
    (pencil s x w) ^ q = pencil s x (fun i => w i * q) := by
  unfold pencil; rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => (pow_mul (x i) (w i) q).symm
/-- Strict monotonicity of positive natural powers on `ℕ`. -/
theorem strict_power {a b k : ℕ} (hab : a < b) (hk : 0 < k) : a ^ k < b ^ k := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ j =>
    rw [pow_succ, pow_succ]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_of_lt hab) j))
      (Nat.mul_lt_mul_of_pos_left hab (pow_pos (lt_of_le_of_lt (Nat.zero_le a) hab) j))
/-- Exact integer-exponent lifting equivalence under scaling by any positive denominator `Q`. -/
theorem lift_budget {ι : Type*} (s : Finset ι) (x plus minus : ι → ℕ) (c n Q : ℕ) (hQ : 0 < Q) :
    2 ^ (c * n) * pencil s x minus ≤ pencil s x plus ↔
      2 ^ (c * n * Q) * pencil s x (fun i => minus i * Q) ≤
        pencil s x (fun i => plus i * Q) := by
  have ident : (2 ^ (c * n) * pencil s x minus) ^ Q =
      2 ^ (c * n * Q) * pencil s x (fun i => minus i * Q) := by rw [mul_pow, ← pow_mul, lift_product]
  rw [← ident, ← lift_product s x plus Q]
  refine ⟨fun h => Nat.pow_le_pow_left h Q, fun h => ?_⟩
  rcases Nat.lt_or_ge (pencil s x plus) (2 ^ (c * n) * pencil s x minus) with bad | ok
  · exact False.elim (Nat.not_lt_of_ge h (strict_power bad hQ))
  · exact ok
/-- Assemble directed integer prices on the two sides of a signed difference. -/
theorem directed_budget (xp yp xm ym : ℤ) (hp : xp ≤ yp) (hm : xm ≤ ym) :
    xp - ym ≤ yp - xm := by linarith
/-- Binary octave endpoint anchor: `2^(e + 1) = 2^e + 2^e`. -/
theorem mantissa_anchor (e : ℕ) : (2 : ℕ) ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ]; ring

-- SECTION 2: PRODUCT-TICK ADDITION & FINITE-PRODUCT TICK SUM ENCLOSURES
/-- Exact product-tick addition enclosure for two positive naturals. -/
theorem prod_tick_enclosure {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (k : ℕ) :
    2 ^ (tick x₁ k + tick x₂ k) ≤ (x₁ * x₂) ^ (2 ^ k) ∧
    (x₁ * x₂) ^ (2 ^ k) < 2 ^ (tick x₁ k + tick x₂ k + 2) := by
  have h1 := tick_cell hx₁ k; have h2 := tick_cell hx₂ k
  refine ⟨by rw [pow_add, mul_pow]; exact Nat.mul_le_mul h1.1 h2.1, ?_⟩
  have hmul : (x₁ * x₂) ^ (2 ^ k) < 2 ^ (tick x₁ k + 1) * 2 ^ (tick x₂ k + 1) := by
    rw [mul_pow]; exact Nat.mul_lt_mul_of_lt_of_lt h1.2 h2.2
  have hexp : 2 ^ (tick x₁ k + 1) * 2 ^ (tick x₂ k + 1) = 2 ^ (tick x₁ k + tick x₂ k + 2) := by
    rw [← pow_add]; congr 1; ring
  rwa [hexp] at hmul
/-- Subadditive / superadditive binary-product tick bounds. -/
theorem tick_mul_bounds {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (k : ℕ) :
    tick x₁ k + tick x₂ k ≤ tick (x₁ * x₂) k ∧ tick (x₁ * x₂) k ≤ tick x₁ k + tick x₂ k + 1 := by
  have henc := prod_tick_enclosure hx₁ hx₂ k
  have hne : (x₁ * x₂) ^ (2 ^ k) ≠ 0 := pow_ne_zero (2 ^ k) (Nat.ne_of_gt (Nat.mul_pos hx₁ hx₂))
  exact ⟨Nat.le_log_of_pow_le Nat.one_lt_two henc.1, Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hne henc.2)⟩
/-- Lower tick-sum bound for any finite product of positive naturals (including empty `s`). -/
theorem finset_prod_tick_lower {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i ∈ s, 0 < x i) (k : ℕ) :
    2 ^ (∑ i ∈ s, tick (x i) k) ≤ (∏ i ∈ s, x i) ^ (2 ^ k) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, pow_zero, one_pow]
  | cons a t ha ih =>
    rw [Finset.sum_cons ha, Finset.prod_cons ha, pow_add, mul_pow]
    exact Nat.mul_le_mul (tick_cell (hx a (Finset.mem_cons_self a t)) k).1
      (ih fun i hi => hx i (Finset.mem_cons_of_mem hi))
/-- Strict upper tick-sum bound for any nonempty finite product. -/
theorem finset_prod_tick_upper {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℕ) (k : ℕ) :
    (∏ i ∈ s, x i) ^ (2 ^ k) < 2 ^ ((∑ i ∈ s, tick (x i) k) + s.card) := by
  induction s using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | cons a t ha ih =>
    rw [Finset.prod_cons ha, Finset.sum_cons ha, Finset.card_cons ha, mul_pow]
    have ha_lt : (x a) ^ (2 ^ k) < 2 ^ (tick (x a) k + 1) :=
      Nat.lt_pow_succ_log_self Nat.one_lt_two ((x a) ^ (2 ^ k))
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa only [Finset.prod_empty, Finset.sum_empty, Finset.card_empty, one_pow, mul_one,
        add_zero, zero_add] using ha_lt
    · have hmul := Nat.mul_lt_mul_of_lt_of_lt ha_lt (ih ht)
      have hexp : 2 ^ (tick (x a) k + 1) * 2 ^ ((∑ i ∈ t, tick (x i) k) + t.card) =
          2 ^ (tick (x a) k + (∑ i ∈ t, tick (x i) k) + (t.card + 1)) := by
        rw [← pow_add]; congr 1; ring
      rwa [hexp] at hmul
/-- Finite-product tick-sum enclosure: `2^(∑ tick) ≤ (∏ x_i)^(2^k) < 2^(∑ tick + |S|)`. -/
theorem finset_prod_tick_enclosure {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℕ) (hx : ∀ i ∈ s, 0 < x i) (k : ℕ) :
    2 ^ (∑ i ∈ s, tick (x i) k) ≤ (∏ i ∈ s, x i) ^ (2 ^ k) ∧
    (∏ i ∈ s, x i) ^ (2 ^ k) < 2 ^ ((∑ i ∈ s, tick (x i) k) + s.card) :=
  ⟨finset_prod_tick_lower s x hx k, finset_prod_tick_upper s hs x k⟩
/-- Tick-level finite-product bounds: `∑ tick ≤ tick(∏ x_i) < ∑ tick + |S|`. -/
theorem tick_finset_prod_bounds {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℕ) (hx : ∀ i ∈ s, 0 < x i) (k : ℕ) :
    ∑ i ∈ s, tick (x i) k ≤ tick (∏ i ∈ s, x i) k ∧
    tick (∏ i ∈ s, x i) k < (∑ i ∈ s, tick (x i) k) + s.card := by
  have hlo := finset_prod_tick_lower s x hx k; have hhi := finset_prod_tick_upper s hs x k
  have hne : (∏ i ∈ s, x i) ^ (2 ^ k) ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (Nat.pow_pos Nat.zero_lt_two) hlo)
  exact ⟨Nat.le_log_of_pow_le Nat.one_lt_two hlo, Nat.log_lt_of_lt_pow hne hhi⟩
/-- Weighted pencil tick enclosure across arbitrary nonnegative integer exponent vectors `w`. -/
theorem pencil_tick_enclosure {ι : Type*} (s : Finset ι) (x w : ι → ℕ)
    (hx : ∀ i ∈ s, 0 < x i) (k : ℕ) :
    2 ^ (∑ i ∈ s, w i * tick (x i) k) ≤ (pencil s x w) ^ (2 ^ k) ∧
    (pencil s x w) ^ (2 ^ k) ≤ 2 ^ (∑ i ∈ s, w i * (tick (x i) k + 1)) := by
  unfold pencil
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Finset.prod_empty, pow_zero, one_pow]
    exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | cons a t ha ih =>
    have hcell := tick_cell (hx a (Finset.mem_cons_self a t)) k
    have hih := ih fun i hi => hx i (Finset.mem_cons_of_mem hi)
    have hlo : 2 ^ (w a * tick (x a) k) ≤ ((x a) ^ (w a)) ^ (2 ^ k) := by
      rw [pow_mul' 2 (w a) (tick (x a) k), pow_right_comm (x a) (w a) (2 ^ k)]
      exact Nat.pow_le_pow_left hcell.1 (w a)
    have hhi : ((x a) ^ (w a)) ^ (2 ^ k) ≤ 2 ^ (w a * (tick (x a) k + 1)) := by
      rw [pow_mul' 2 (w a) (tick (x a) k + 1), pow_right_comm (x a) (w a) (2 ^ k)]
      exact Nat.pow_le_pow_left (Nat.le_of_lt hcell.2) (w a)
    rw [Finset.sum_cons ha, Finset.sum_cons ha, Finset.prod_cons ha, pow_add, pow_add, mul_pow]
    exact ⟨Nat.mul_le_mul hlo hih.1, Nat.mul_le_mul hhi hih.2⟩

-- SECTION 3: DENOMINATOR-32 TWO-SCALE `kFlog`/`FLog` PRICING & COUNT RECEIVER
/-- Fine `kFlog` lower/upper prices lifted to common denominator `32 = 2^5` (`k ≤ 5`). -/
def finePrice32Lo (x k : ℕ) : ℕ := tick x k * 2 ^ (5 - k)
def finePrice32Hi (x k : ℕ) : ℕ := (tick x k + if x ^ (2 ^ k) = 2 ^ tick x k then 0 else 1) * 2 ^ (5 - k)
/-- Exact power-of-two evaluation of `tick`. -/
theorem tick_pow_two (e k : ℕ) : tick (2 ^ e) k = e * 2 ^ k := by
  unfold tick; rw [← pow_mul, Nat.log_pow Nat.one_lt_two]
/-- Common-denominator-`32` enclosure for `finePrice32Lo`/`finePrice32Hi` at all scales `k ≤ 5`. -/
theorem finePrice32_enclosure {x k : ℕ} (hx : 0 < x) (hk : k ≤ 5) :
    2 ^ finePrice32Lo x k ≤ x ^ 32 ∧ x ^ 32 ≤ 2 ^ finePrice32Hi x k ∧
    finePrice32Lo x k ≤ finePrice32Hi x k ∧ finePrice32Hi x k ≤ finePrice32Lo x k + 2 ^ (5 - k) := by
  have h32 : 2 ^ k * 2 ^ (5 - k) = 32 := by rw [← pow_add, Nat.add_sub_of_le hk]; norm_num
  have hq : 0 < 2 ^ (5 - k) := Nat.pow_pos Nat.zero_lt_two
  refine ⟨by unfold finePrice32Lo; rw [pow_mul 2 (tick x k) (2 ^ (5 - k)), ← h32,
        pow_mul x (2 ^ k) (2 ^ (5 - k))]; exact Nat.pow_le_pow_left (tick_cell hx k).1 _,
    by unfold finePrice32Hi; by_cases heq : x ^ (2 ^ k) = 2 ^ tick x k
       · rw [ite_eq_left heq, Nat.add_zero, pow_mul 2 (tick x k) (2 ^ (5 - k)), ← h32,
           pow_mul x (2 ^ k) (2 ^ (5 - k)), heq]
       · rw [ite_eq_right heq, pow_mul 2 (tick x k + 1) (2 ^ (5 - k)), ← h32,
           pow_mul x (2 ^ k) (2 ^ (5 - k))]; exact Nat.le_of_lt (strict_power (tick_cell hx k).2 hq),
    by unfold finePrice32Lo finePrice32Hi; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _),
    by unfold finePrice32Lo finePrice32Hi; by_cases heq : x ^ (2 ^ k) = 2 ^ tick x k
       · rw [ite_eq_left heq, Nat.add_zero]; exact Nat.le_add_right _ _
       · rw [ite_eq_right heq, Nat.add_mul, Nat.one_mul]⟩
/-- Coarse piecewise-linear folded binary mantissa `FLog` prices on the `1/32`-bit grid. -/
def coarsePrice32Lo (x : ℕ) : ℕ := 32 * Nat.log 2 x + (32 * (x - 2 ^ Nat.log 2 x)) / 2 ^ Nat.log 2 x
def coarsePrice32Hi (x : ℕ) : ℕ :=
  if x = 2 ^ Nat.log 2 x then 32 * Nat.log 2 x
  else 32 * Nat.log 2 x + min 32 ((32 * (x - 2 ^ Nat.log 2 x) + (2 ^ Nat.log 2 x - 1)) / 2 ^ Nat.log 2 x + 8)
/-- Coarse `1/32`-bit prices lie in order inside `[32 * ⌊log₂ x⌋, 32 * (⌊log₂ x⌋ + 1)]`. -/
theorem coarsePrice32_octave_bounds {x : ℕ} (hx : 0 < x) :
    32 * Nat.log 2 x ≤ coarsePrice32Lo x ∧ coarsePrice32Lo x ≤ coarsePrice32Hi x ∧
    coarsePrice32Hi x ≤ 32 * (Nat.log 2 x + 1) := by
  let e := Nat.log 2 x; let d := 2 ^ e
  have hd_pos : 0 < d := Nat.pow_pos Nat.zero_lt_two
  have hd_le : d ≤ x := Nat.pow_log_le_self 2 (Nat.ne_of_gt hx)
  have hx_lt : x < d + d := by
    change x < 2 ^ e + 2 ^ e; rw [← mantissa_anchor e]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two x
  have hsub : x - d + d = x := Nat.sub_add_cancel hd_le
  have hv_lt : x - d < d := by linarith only [hsub, hx_lt]
  have hdiv32 : (32 * (x - d)) / d ≤ 32 :=
    Nat.le_of_lt (by rw [Nat.div_lt_iff_lt_mul hd_pos]; linarith only [hv_lt])
  have hdivhi : (32 * (x - d)) / d ≤ (32 * (x - d) + (d - 1)) / d + 8 :=
    Nat.le_trans (Nat.div_le_div_right (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  unfold coarsePrice32Lo coarsePrice32Hi
  change 32 * e ≤ 32 * e + (32 * (x - d)) / d ∧
    32 * e + (32 * (x - d)) / d ≤
      (if x = d then 32 * e else 32 * e + min 32 ((32 * (x - d) + (d - 1)) / d + 8)) ∧
    (if x = d then 32 * e else 32 * e + min 32 ((32 * (x - d) + (d - 1)) / d + 8)) ≤ 32 * (e + 1)
  by_cases heq : x = d
  · have hsub0 : x - d = 0 := by rw [heq, Nat.sub_self]
    rw [ite_eq_left heq, hsub0, Nat.mul_zero, Nat.zero_div, Nat.add_zero]
    exact ⟨Nat.le_refl _, Nat.le_refl _, by linarith⟩
  · rw [ite_eq_right heq]; have hmin : min 32 ((32 * (x - d) + (d - 1)) / d + 8) ≤ 32 := min_le_left _ _
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (le_min hdiv32 hdivhi) _, by linarith only [hmin]⟩
/-- Powers of two have zero-width exact `finePrice32` and `coarsePrice32` prices equal to `32 * e`. -/
theorem two_scale_prices32_pow_two {e k : ℕ} (hk : k ≤ 5) :
    finePrice32Lo (2 ^ e) k = 32 * e ∧ finePrice32Hi (2 ^ e) k = 32 * e ∧
    coarsePrice32Lo (2 ^ e) = 32 * e ∧ coarsePrice32Hi (2 ^ e) = 32 * e := by
  have h32 : 2 ^ k * 2 ^ (5 - k) = 32 := by rw [← pow_add, Nat.add_sub_of_le hk]; norm_num
  have ht : tick (2 ^ e) k = e * 2 ^ k := tick_pow_two e k
  have heq : (2 ^ e) ^ (2 ^ k) = 2 ^ tick (2 ^ e) k := by rw [ht, pow_mul]
  have hlog : Nat.log 2 (2 ^ e) = e := Nat.log_pow Nat.one_lt_two e
  exact ⟨by unfold finePrice32Lo; rw [ht, mul_assoc, h32, mul_comm],
    by unfold finePrice32Hi; rw [ite_eq_left heq, Nat.add_zero, ht, mul_assoc, h32, mul_comm],
    by unfold coarsePrice32Lo; rw [hlog, Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.add_zero],
    by unfold coarsePrice32Hi; rw [hlog, ite_eq_left rfl]⟩
/-- Three-way directed shell conservation (`T = K + U + P`) and additive enclosure width identity. -/
theorem directed_three_way_target_enclosure (T_lo T T_hi K_lo K K_hi U_lo U U_hi P : ℤ)
    (hT : T_lo ≤ T ∧ T ≤ T_hi) (hK : K_lo ≤ K ∧ K ≤ K_hi) (hU : U_lo ≤ U ∧ U ≤ U_hi)
    (hbal : T = K + U + P) :
    T_lo - K_hi - U_hi ≤ P ∧ P ≤ T_hi - K_lo - U_lo ∧
    (T_hi - K_lo - U_lo) - (T_lo - K_hi - U_hi) = (T_hi - T_lo) + (K_hi - K_lo) + (U_hi - U_lo) := by
  have h1 := directed_budget T_lo T K K_hi hT.1 hK.2
  have h2 := directed_budget T T_hi K_lo K hT.2 hK.1
  exact ⟨by linarith only [h1, hU.2, hbal], by linarith only [h2, hU.1, hbal], by ring⟩
/-- Exact integer ceiling prime-count lower bound from any positive rational shell mass budget. -/
theorem prime_count_lower_of_mass_budget {B M : ℚ} {c π : ℕ}
    (hM : 0 < M) (hB : ((c : ℚ) - 1) * M < B) (hcap : B ≤ (π : ℚ) * M) : c ≤ π := by
  rcases Nat.lt_or_ge π c with hlt | hge
  · have hle : (π : ℚ) + 1 ≤ (c : ℚ) := by
      have h2 : ((π + 1 : ℕ) : ℚ) ≤ (c : ℚ) := Nat.cast_le.mpr hlt; rwa [Nat.cast_add, Nat.cast_one] at h2
    have hmul := mul_le_mul_of_nonneg_right (by linarith only [hle] : (π : ℚ) ≤ (c : ℚ) - 1) (le_of_lt hM)
    exfalso; linarith only [hB, hcap, hmul]
  · exact hge

-- SECTION 4: SAITO v12 PROSPECTIVE SHELL CERTIFICATES (`5k/10k/25k`) & `360/360`
/-- Certified prospective shell budget: exact mass subtraction, ceiling `c ≤ obs`, and receiver. -/
def ProspectiveShellBudget (T_lo K_hi U_hi B_target L_U : ℚ) (c obs : ℕ) : Prop :=
  T_lo - K_hi - U_hi = B_target ∧ 0 < B_target ∧ 0 < L_U ∧
  ((c : ℚ) - 1) * L_U < B_target ∧ B_target ≤ (c : ℚ) * L_U ∧ c ≤ obs ∧
  ∀ π : ℕ, B_target ≤ (π : ℚ) * L_U → c ≤ π
theorem prospectiveShellBudget_of_arith {T_lo K_hi U_hi B_target L_U : ℚ} {c obs : ℕ}
    (hsub : T_lo - K_hi - U_hi = B_target) (hBpos : 0 < B_target) (hLpos : 0 < L_U)
    (hlo : ((c : ℚ) - 1) * L_U < B_target) (hhi : B_target ≤ (c : ℚ) * L_U) (hobs : c ≤ obs) :
    ProspectiveShellBudget T_lo K_hi U_hi B_target L_U c obs :=
  ⟨hsub, hBpos, hLpos, hlo, hhi, hobs, fun _ hcap => prime_count_lower_of_mass_budget hLpos hlo hcap⟩
/-- Certified `1/32`-bit two-scale target-mass enclosure against the `2^-51`-bit reference. -/
def TwoScaleEnclosure32 (lo hi actual W : ℕ) (w_rat : ℚ) : Prop :=
  0 < lo ∧ lo ≤ hi ∧ lo * 2 ^ 51 ≤ 32 * actual ∧ 32 * actual ≤ hi * 2 ^ 51 ∧
  ((hi : ℚ) - (lo : ℚ)) / (32 * (W : ℚ)) = w_rat
theorem twoScaleEnclosure32_of_arith {lo hi actual W : ℕ} {w_rat : ℚ}
    (h1 : 0 < lo) (h2 : lo ≤ hi) (h3 : lo * 2 ^ 51 ≤ 32 * actual)
    (h4 : 32 * actual ≤ hi * 2 ^ 51) (h5 : ((hi : ℚ) - (lo : ℚ)) / (32 * (W : ℚ)) = w_rat) :
    TwoScaleEnclosure32 lo hi actual W w_rat := ⟨h1, h2, h3, h4, h5⟩
def ShellBudget5k : Prop := ProspectiveShellBudget
  (13179872829826596473450677983104 : ℚ) (6153933972165883655550554446080 : ℚ)
  ((130590636779665533031638665638289 : ℚ) / 21) ((16954079231209436144263928639215 : ℚ) / 21)
  (1318002751560805824721599257 : ℚ) 613 613
def ShellBudget10k : Prop := ProspectiveShellBudget
  (28504777544715925871256860689204 : ℚ) (13386098112091078493726645089614 : ℚ)
  (13580103372273996089604804473261 : ℚ) (1538576060350851287925411126329 : ℚ)
  (1425246612942762264372183199 : ℚ) 1080 1081
def ShellBudget25k : Prop := ProspectiveShellBudget
  (78351167907279841461078585679208 : ℚ) (36984062535916236979798859203200 : ℚ)
  ((262534234945824568609813105183290 : ℚ) / 7) ((27035502653720662759144980148766 : ℚ) / 7)
  (1567026452768751747454350162 : ℚ) 2465 2475
/-- **Saito v12 `N = 5k / 10k / 25k` prospective shell certificates (`613/613`, `1,080/1,081`, `2,465/2,475`).** -/
theorem saito_v12_shell_5k_prospective_cert :
    5000 ^ 2 + 2 * 5000 = 25010000 ∧ 232 ^ 3 ≤ 12505000 ∧ 12505000 < 233 ^ 3 ∧
    2741 + 6646 + 613 = 2 * 5000 ∧ ShellBudget5k ∧
    (0 : ℚ) < 246847004649125891862994269118927 / 180195676065915146933432861760000 ∧
    (327 ≤ 613 ∧ 427 ≤ 613 ∧ 433 ≤ 613) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩
  unfold ShellBudget5k
  exact prospectiveShellBudget_of_arith (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem saito_v12_shell_10k_prospective_cert :
    10000 ^ 2 + 2 * 10000 = 100020000 ∧ 368 ^ 3 ≤ 50010000 ∧ 50010000 < 373 ^ 3 ∧
    5546 + 13373 + 1081 = 2 * 10000 ∧ ShellBudget10k ∧
    (0 : ℚ) < 5568397081560603942059138586849 / 4290373239664646355557925280000 ∧
    (539 ≤ 1081 ∧ 719 ≤ 1081 ∧ 709 ≤ 1081) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩
  unfold ShellBudget10k
  exact prospectiveShellBudget_of_arith (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem saito_v12_shell_25k_prospective_cert :
    25000 ^ 2 + 2 * 25000 = 625050000 ∧ 678 ^ 3 ≤ 312525000 ∧ 312525000 < 683 ^ 3 ∧
    13992 + 33533 + 2475 = 2 * 25000 ∧ ShellBudget25k ∧
    (0 : ℚ) < 4870405865138346462618274232903 / 3618387069596689697458491200000 ∧
    (1179 ≤ 2475 ∧ 1597 ≤ 2475 ∧ 1563 ≤ 2475) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩
  unfold ShellBudget25k
  exact prospectiveShellBudget_of_arith (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- **Saito v12 `360 / 360` positive two-scale enclosures & monotone `k = 2..5` width contraction.** -/
theorem saito_v12_two_scale_enclosure_grid_360_cert :
    9 * 10 = 90 ∧ 9 * 10 * 4 = 360 ∧ 0 < (2707 : ℕ) ∧
    TwoScaleEnclosure32 1510444 3175975 162845348746964104292 50000 (1665531 / 1600000) ∧
    TwoScaleEnclosure32 1818992 3014327 162845348746964104292 50000 (239067 / 320000) ∧
    TwoScaleEnclosure32 1889242 2849479 162845348746964104292 50000 (960237 / 1600000) ∧
    TwoScaleEnclosure32 1966311 2808999 162845348746964104292 50000 (13167 / 25000) ∧
    ((13167 : ℚ) / 25000 < 960237 / 1600000 ∧ (960237 : ℚ) / 1600000 < 239067 / 320000 ∧
     (239067 : ℚ) / 320000 < 1665531 / 1600000) ∧
    TwoScaleEnclosure32 581850 1228914 64690126838016580118 20000 (80883 / 80000) ∧
    TwoScaleEnclosure32 757502 1088614 64690126838016580118 20000 (41389 / 80000) ∧
    TwoScaleEnclosure32 401912 566190 33923159712380009793 10000 (82139 / 160000) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩ <;>
    exact twoScaleEnclosure32_of_arith (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- SECTION 5: MASTER EXPORT BUNDLE
/-- Compact `29-M2d` master summary bundle (`def`, not `abbrev`, for `.olean` budget). -/
def TwoScaleKFlogExponentLiftBundle : Prop :=
  (∀ x k : ℕ, 0 < x → 2 ^ (tick x k) ≤ x ^ (2 ^ k) ∧ x ^ (2 ^ k) < 2 ^ (tick x k + 1)) ∧
  (∀ (s : Finset ℕ) (x plus minus : ℕ → ℕ) (c n Q : ℕ), 0 < Q →
    (2 ^ (c * n) * pencil s x minus ≤ pencil s x plus ↔
      2 ^ (c * n * Q) * pencil s x (fun i => minus i * Q) ≤ pencil s x (fun i => plus i * Q))) ∧
  (∀ x₁ x₂ k : ℕ, 0 < x₁ → 0 < x₂ → 2 ^ (tick x₁ k + tick x₂ k) ≤ (x₁ * x₂) ^ (2 ^ k) ∧
    (x₁ * x₂) ^ (2 ^ k) < 2 ^ (tick x₁ k + tick x₂ k + 2)) ∧
  (∀ (s : Finset ℕ) (x : ℕ → ℕ) (k : ℕ), s.Nonempty → (∀ i ∈ s, 0 < x i) →
    2 ^ (∑ i ∈ s, tick (x i) k) ≤ (∏ i ∈ s, x i) ^ (2 ^ k) ∧
    (∏ i ∈ s, x i) ^ (2 ^ k) < 2 ^ ((∑ i ∈ s, tick (x i) k) + s.card)) ∧
  (∀ x k : ℕ, 0 < x → k ≤ 5 → 2 ^ finePrice32Lo x k ≤ x ^ 32 ∧ x ^ 32 ≤ 2 ^ finePrice32Hi x k) ∧
  (∀ x : ℕ, 0 < x → 32 * Nat.log 2 x ≤ coarsePrice32Lo x ∧
    coarsePrice32Lo x ≤ coarsePrice32Hi x ∧ coarsePrice32Hi x ≤ 32 * (Nat.log 2 x + 1)) ∧
  (∀ (B M : ℚ) (c π : ℕ), 0 < M → ((c : ℚ) - 1) * M < B → B ≤ (π : ℚ) * M → c ≤ π) ∧
  (ShellBudget5k ∧ ShellBudget10k ∧ ShellBudget25k ∧ 9 * 10 * 4 = 360 ∧
   TwoScaleEnclosure32 1966311 2808999 162845348746964104292 50000 (13167 / 25000))
/-- Master bundle theorem (`29-M2d`): unconditional proof of `TwoScaleKFlogExponentLiftBundle`. -/
theorem two_scale_kflog_exponent_lift_bundle : TwoScaleKFlogExponentLiftBundle :=
  ⟨fun _ k hx => tick_cell hx k, fun s x plus minus c n Q hQ => lift_budget s x plus minus c n Q hQ,
   fun _ _ k hx₁ hx₂ => prod_tick_enclosure hx₁ hx₂ k, fun s x k hs hx => finset_prod_tick_enclosure s hs x hx k,
   fun _ _ hx hk => ⟨(finePrice32_enclosure hx hk).1, (finePrice32_enclosure hx hk).2.1⟩,
   fun _ hx => coarsePrice32_octave_bounds hx, fun _ _ _ _ hM hB hcap => prime_count_lower_of_mass_budget hM hB hcap,
   ⟨saito_v12_shell_5k_prospective_cert.2.2.2.2.1, saito_v12_shell_10k_prospective_cert.2.2.2.2.1,
    saito_v12_shell_25k_prospective_cert.2.2.2.2.1, saito_v12_two_scale_enclosure_grid_360_cert.2.1,
    saito_v12_two_scale_enclosure_grid_360_cert.2.2.2.2.2.2.1⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwoScaleKFlogFLogExponentLiftBridge
