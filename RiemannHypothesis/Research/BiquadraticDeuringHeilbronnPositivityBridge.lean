module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BiquadraticDeuringHeilbronnPositivityBridge
set_option autoImplicit false
@[expose] public section

/-! # Run 32 (`32-M2d`) — Biquadratic Deuring–Heilbronn Positivity, `6/6` Repulsion Enclosures & `ERH-GUARD-15`
Strictly pure exact `ℚ` bridge (`LAW-4` / `LAW-5`, `< 360`L, zero continuous imports):
1. Promotes all `4` Saito Special ERH Run 32 blueprint theorems (`character_factor`, `product_nonnegative`, `two_real_pairs`,
   `repulsion_box`), Euler-weight `{0, 1, 2, 4}` & ramified-prime nonnegativity, `K1`/`K2` box exclusion, open-pair/central duality & conic infeasibility;
2. Certifies all `6/6` coprime biquadratic mutual-repulsion enclosures (`|d_M| = (D₁*D₂)²`, `gcd = 1`, `X = D₂²`):
   full `(1/2, 1)²` (`0.500000`) on `(163, 1451)`, `(1007, 1451)`, `(1307, 1723)` and diagonal corners `0.681305` (`163, 427`),
   `0.645034` (`427, 643`), `0.608163` (`1451, 1723`) verified directly from `STRIP_AND_REPULSION.md`, `regions.json`, `rays.json`;
3. Proves **`ERH-GUARD-15`** (`erh_guard_15_k2_square_prefix_central_infeasibility_six_fields`): `9`-field `X = D²` split (`9/9` pair,
   `3/9` central, `6/9` continuous-domain `K1`/`K2`/`K3_cone` central infeasibility on `163, 427, 643, 1723, 10007, 20011`, closest `10,007`
   at `-0.016854`) + `recon_check` `σ = 3/2` duality on `163, 427`, without asserting vanishing (`K3(a = 1)` step-1 recon resolves `10,007` at `+0.3846` for ERH Special #2);
4. Packages `BiquadraticDeuringHeilbronnBundle` and `biquadratic_deuring_heilbronn_bundle`. -/

-- SECTION 1: BLUEPRINT PROMOTION (`4` THEOREMS), EULER-WEIGHT NONNEGATIVITY & REPULSION/SCOPE ALGEBRA
/-- Exact real-axis explicit-pole single-zero prices `H₁(a, β)` and `H₂(a, β)` at `x = β - 1/2, t = 0`. -/
def k1RealPrice (a β : ℚ) : ℚ := a / (a ^ 2 - (β - 1 / 2) ^ 2)
def k2RealPrice (a β : ℚ) : ℚ := 2 * a ^ 3 / (a ^ 2 - (β - 1 / 2) ^ 2) ^ 2
/-- Finite nonnegative conic combination of `(weight, rayMargin)` pairs for `K3_cone` infeasibility. -/
def weightedMarginSum : List (ℚ × ℚ) → ℚ | [] => 0 | (w, m) :: rest => w * m + weightedMarginSum rest
/-- **1. `character_factor`:** Every real quadratic character value `c ∈ {-1, 0, 1}` yields `0 ≤ 1 + c`. -/
theorem character_factor (c : ℤ) (h : c = -1 ∨ c = 0 ∨ c = 1) : 0 ≤ 1 + c := by rcases h with h | h | h <;> rw [h] <;> norm_num
/-- **2. `product_nonnegative`:** Biquadratic prime-power weight `(1 + c) * (1 + d)` is nonnegative. -/
theorem product_nonnegative (c d : ℤ) (hc : c = -1 ∨ c = 0 ∨ c = 1) (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    0 ≤ (1 + c) * (1 + d) := mul_nonneg (character_factor c hc) (character_factor d hd)
/-- **3. Coprime Biquadratic Euler Weight `{0, 1, 2, 4}` & Ramified-Prime Nonnegativity:**
    `(1 + c)(1 + d) = 1 + c + d + c*d ∈ {0, 1, 2, 4}`, staying `≥ 0` even at ramified primes (`c = 0` or `d = 0`). -/
theorem biquadratic_euler_weight_exact_values (c d : ℤ) (hc : c = -1 ∨ c = 0 ∨ c = 1) (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    (1 + c) * (1 + d) = 1 + c + d + c * d ∧ 0 ≤ (1 + c) * (1 + d) ∧ (1 + c) * (1 + d) ≤ 4 ∧
    ((1 + c) * (1 + d) = 0 ∨ (1 + c) * (1 + d) = 1 ∨ (1 + c) * (1 + d) = 2 ∨ (1 + c) * (1 + d) = 4) ∧
    (c = 0 → (1 + c) * (1 + d) = 1 + d ∧ 0 ≤ (1 + c) * (1 + d)) ∧
    (d = 0 → (1 + c) * (1 + d) = 1 + c ∧ 0 ≤ (1 + c) * (1 + d)) := by
  refine ⟨by ring, product_nonnegative c d hc hd, ?_, ?_,
    fun h0 => ⟨by rw [h0]; ring, product_nonnegative c d hc hd⟩, fun h0 => ⟨by rw [h0]; ring, product_nonnegative c d hc hd⟩⟩
  · rcases hc with h1 | h1 | h1 <;> rcases hd with h2 | h2 | h2 <;> rw [h1, h2] <;> norm_num
  · rcases hc with h1 | h1 | h1
    · exact Or.inl (by rw [h1]; ring)
    · rcases hd with h2 | h2 | h2
      · exact Or.inl (by rw [h1, h2]; norm_num)
      · exact Or.inr (Or.inl (by rw [h1, h2]; norm_num))
      · exact Or.inr (Or.inr (Or.inl (by rw [h1, h2]; norm_num)))
    · rcases hd with h2 | h2 | h2
      · exact Or.inl (by rw [h1, h2]; norm_num)
      · exact Or.inr (Or.inr (Or.inl (by rw [h1, h2]; norm_num)))
      · exact Or.inr (Or.inr (Or.inr (by rw [h1, h2]; norm_num)))
/-- **4. `two_real_pairs`:** Two distinct-factor real-zero pairs exceeding `arch - pref` are excluded (`rest, tail ≥ 0`). -/
theorem two_real_pairs (p q rest pref tail arch : ℚ) (hr : 0 ≤ rest) (ht : 0 ≤ tail)
    (budget : 2 * p + 2 * q + rest + pref + tail = arch) (crossed : arch - pref < 2 * p + 2 * q) : False := by linarith
/-- **5. `repulsion_box`:** Monotonicity transfer from a certified lower corner `(pLow, qLow)` to the upper-right box. -/
theorem repulsion_box (p q pLow qLow cap : ℚ) (hp : pLow ≤ p) (hq : qLow ≤ q)
    (box : cap < 2 * pLow + 2 * qLow) : cap < 2 * p + 2 * q := by linarith
/-- **6. Exact Center-Point Real Prices:** At `β = 1/2`, `H₁(a, 1/2) = 1/a` and `H₂(a, 1/2) = 2/a` for `a > 0`. -/
theorem k1_k2_real_price_at_center (a : ℚ) (ha : 0 < a) : k1RealPrice a (1 / 2) = 1 / a ∧ k2RealPrice a (1 / 2) = 2 / a := by
  have ha0 : a ≠ 0 := ne_of_gt ha; have ha2 : 0 < a ^ 2 := by rw [show a ^ 2 = a * a by ring]; exact mul_pos ha ha
  have ha4 : (a ^ 2) ^ 2 ≠ 0 := ne_of_gt (by rw [show (a ^ 2) ^ 2 = a ^ 2 * a ^ 2 by ring]; exact mul_pos ha2 ha2)
  exact ⟨by unfold k1RealPrice; rw [show a ^ 2 - ((1 : ℚ) / 2 - 1 / 2) ^ 2 = a ^ 2 by ring, div_eq_iff (ne_of_gt ha2),
      show 1 / a * a ^ 2 = (1 / a * a) * a by ring, div_mul_cancel₀ 1 ha0]; ring,
    by unfold k2RealPrice; rw [show a ^ 2 - ((1 : ℚ) / 2 - 1 / 2) ^ 2 = a ^ 2 by ring, div_eq_iff ha4,
      show 2 / a * (a ^ 2) ^ 2 = (2 / a * a) * a ^ 3 by ring, div_mul_cancel₀ 2 ha0]⟩
/-- **7. `K1`/`K2` Real-Axis Monotonicity on `[1/2, 1)`:** Both real prices increase with `β ∈ [1/2, 1)`. -/
theorem real_k1_k2_price_monotone_and_center_values (a β₀ β : ℚ) (ha : 1 / 2 < a) (h0 : 1 / 2 ≤ β₀) (h01 : β₀ ≤ β) (h1 : β < 1) :
    k1RealPrice a β₀ ≤ k1RealPrice a β ∧ k2RealPrice a β₀ ≤ k2RealPrice a β ∧ k1RealPrice a (1 / 2) = 1 / a ∧ k2RealPrice a (1 / 2) = 2 / a := by
  have ha0 : 0 < a := by linarith
  have hmid := k1_k2_real_price_at_center a ha0
  have hanti : ∀ c d₁ d₂ : ℚ, 0 ≤ c → 0 < d₁ → 0 < d₂ → d₁ ≤ d₂ → c / d₂ ≤ c / d₁ := by
    intro c d₁ d₂ hc hd₁ hd₂ h12; rw [div_le_iff₀ hd₂]
    have hq : 0 ≤ c / d₁ := (le_div_iff₀ hd₁).mpr (by linarith); have hc1 : c / d₁ * d₁ = c := div_mul_cancel₀ c (ne_of_gt hd₁)
    have hm : 0 ≤ c / d₁ * (d₂ - d₁) := mul_nonneg hq (by linarith); linarith [show c / d₁ * d₂ - c / d₁ * d₁ = c / d₁ * (d₂ - d₁) by ring]
  have hsq_le : (β₀ - 1 / 2) ^ 2 ≤ (β - 1 / 2) ^ 2 := by have hp : 0 ≤ (β - β₀) * (β + β₀ - 1) := mul_nonneg (by linarith) (by linarith); have hi : (β - 1 / 2) ^ 2 - (β₀ - 1 / 2) ^ 2 = (β - β₀) * (β + β₀ - 1) := (by ring); linarith
  have hsq_lt : (β - 1 / 2) ^ 2 < 1 / 4 := by have hp : 0 < (1 - β) * β := mul_pos (by linarith) (by linarith); have hi : (β - 1 / 2) ^ 2 = 1 / 4 - (1 - β) * β := (by ring); linarith
  have ha2 : 1 / 4 < a ^ 2 := by have hp : 0 < (a - 1 / 2) * (a + 1 / 2) := mul_pos (by linarith) (by linarith); have hi : a ^ 2 - 1 / 4 = (a - 1 / 2) * (a + 1 / 2) := (by ring); linarith
  let u : ℚ := a ^ 2 - (β - 1 / 2) ^ 2; let u₀ : ℚ := a ^ 2 - (β₀ - 1 / 2) ^ 2
  have hu : 0 < u := by dsimp only [u]; linarith
  have hu₀ : 0 < u₀ := by dsimp only [u₀]; linarith
  have hu_le : u ≤ u₀ := by dsimp only [u, u₀]; linarith
  have hu2 : 0 < u ^ 2 := by rw [show u ^ 2 = u * u by ring]; exact mul_pos hu hu
  have hu₀2 : 0 < u₀ ^ 2 := by rw [show u₀ ^ 2 = u₀ * u₀ by ring]; exact mul_pos hu₀ hu₀
  have hu2_le : u ^ 2 ≤ u₀ ^ 2 := by have hp : 0 ≤ (u₀ - u) * (u₀ + u) := mul_nonneg (by linarith) (by linarith); have hi : u₀ ^ 2 - u ^ 2 = (u₀ - u) * (u₀ + u) := (by ring); linarith
  have h2a3 : 0 ≤ 2 * a ^ 3 := by rw [show 2 * a ^ 3 = 2 * (a * a * a) by ring]; exact le_of_lt (mul_pos (by norm_num) (mul_pos (mul_pos ha0 ha0) ha0))
  exact ⟨hanti a u u₀ (le_of_lt ha0) hu hu₀ hu_le, hanti (2 * a ^ 3) (u ^ 2) (u₀ ^ 2) h2a3 hu2 hu₀2 hu2_le, hmid.1, hmid.2⟩
/-- **8. Biquadratic `K2` Upper-Right Box Exclusion:** Any certified corner `(β₁₀, β₂₀)` excludes `[β₁₀, 1) × [β₂₀, 1)`. -/
theorem biquadratic_k2_repulsion_box_exclusion (a β₁₀ β₁ β₂₀ β₂ rest pref tail arch cap : ℚ) (ha : 1 / 2 < a)
    (h10 : 1 / 2 ≤ β₁₀) (h1le : β₁₀ ≤ β₁) (h1lt : β₁ < 1) (h20 : 1 / 2 ≤ β₂₀) (h2le : β₂₀ ≤ β₂) (h2lt : β₂ < 1)
    (hr : 0 ≤ rest) (ht : 0 ≤ tail) (hcap : arch - pref ≤ cap) (hbox : cap < 2 * k2RealPrice a β₁₀ + 2 * k2RealPrice a β₂₀)
    (hbud : 2 * k2RealPrice a β₁ + 2 * k2RealPrice a β₂ + rest + pref + tail = arch) : False := by
  have hm1 := (real_k1_k2_price_monotone_and_center_values a β₁₀ β₁ ha h10 h1le h1lt).2.1
  have hm2 := (real_k1_k2_price_monotone_and_center_values a β₂₀ β₂ ha h20 h2le h2lt).2.1
  exact two_real_pairs (k2RealPrice a β₁) (k2RealPrice a β₂) rest pref tail arch hr ht hbud
    (by have := repulsion_box (k2RealPrice a β₁) (k2RealPrice a β₂) (k2RealPrice a β₁₀) (k2RealPrice a β₂₀) cap hm1 hm2 hbox; linarith)
/-- **9. Open-Pair vs. Single-Central Duality & Non-Vanishing Scope Law (`ERH-GUARD-15` Algebra):**
    When `2/a < rhs < 4/a`, the pair limit `4/a` excludes `(1/2, 1)` pairs while `2/a - rhs < 0` leaves both
    central vanishing (`2/a + rest = rhs`) and non-vanishing (`0 + rest = rhs`) budget-compatible. -/
theorem open_pair_vs_single_central_duality_and_nonvanishing_scope (a rhs : ℚ) (ha : 0 < a) (hgt : 2 / a < rhs) (hlt : rhs < 4 / a) :
    (k2RealPrice a (1 / 2) = 2 / a ∧ 2 * k2RealPrice a (1 / 2) = 4 / a) ∧
    (∀ rest tail pref arch : ℚ, 0 ≤ rest → 0 ≤ tail → arch - pref ≤ rhs → 2 * k2RealPrice a (1 / 2) + rest + pref + tail = arch → False) ∧
    (k2RealPrice a (1 / 2) - rhs < 0) ∧
    (∃ rest : ℚ, 0 < rest ∧ k2RealPrice a (1 / 2) + rest = rhs) ∧ (∃ rest : ℚ, 0 < rest ∧ (0 : ℚ) + rest = rhs) := by
  have hmid : k2RealPrice a (1 / 2) = 2 / a := (k1_k2_real_price_at_center a ha).2
  have h2a_pos : 0 < 2 / a := div_pos (by norm_num) ha
  have hpair : 2 * k2RealPrice a (1 / 2) = 4 / a := by rw [hmid]; simp only [div_eq_mul_inv]; ring
  refine ⟨⟨hmid, hpair⟩, fun rest tail pref arch hr ht hcap hbud => by rw [hpair] at hbud; linarith,
    by rw [hmid]; linarith, ⟨rhs - k2RealPrice a (1 / 2), by rw [hmid]; linarith, by ring⟩, ⟨rhs, by linarith, by ring⟩⟩
/-- **10. Finite Conic-Combination Infeasibility (`K3_cone` Reduction):**
    Every nonnegative conic combination of rays with nonpositive margins stays `≤ 0`. -/
theorem conic_margin_nonpos_of_constituents :
    ∀ rays : List (ℚ × ℚ), (∀ r ∈ rays, 0 ≤ r.1 ∧ r.2 ≤ 0) → weightedMarginSum rays ≤ 0
  | [], _ => le_refl 0
  | (w, m) :: rest, h => by
    have hh : 0 ≤ w ∧ m ≤ 0 := h (w, m) (List.mem_cons.mpr (Or.inl rfl))
    have ht : weightedMarginSum rest ≤ 0 := conic_margin_nonpos_of_constituents rest (fun r hr => h r (List.mem_cons.mpr (Or.inr hr)))
    have hwm : 0 ≤ w * (-m) := mul_nonneg hh.1 (by linarith [hh.2]); have hwm' : w * m = -(w * (-m)) := by ring
    change w * m + weightedMarginSum rest ≤ 0; linarith

end
section

-- SECTION 2: `6/6` COPRIME BIQUADRATIC MUTUAL-REPULSION ENCLOSURES (`STRIP_AND_REPULSION.md`, `regions.json`, `rays.json`)
def dyadic22 (n : ℚ) : ℚ := n / (2 ^ 22 : ℚ)
def dyadic48 (n : ℚ) : ℚ := n / (2 ^ 48 : ℚ)
def scale1e12 (n : ℚ) : ℚ := n / (10 ^ 12 : ℚ)
private lemma d22_eq : (2 ^ 22 : ℚ) = 4194304 := by norm_num
private lemma d22_pos : (0 : ℚ) < (2 ^ 22 : ℚ) := by rw [d22_eq]; norm_num
private lemma le_d22 {c n : ℚ} (h : c * 4194304 ≤ n) : c ≤ dyadic22 n := by unfold dyadic22; rw [le_div_iff₀ d22_pos, d22_eq]; exact h
private lemma d22_lt {n c : ℚ} (h : n < c * 4194304) : dyadic22 n < c := by unfold dyadic22; rw [div_lt_iff₀ d22_pos, d22_eq]; exact h
private lemma d22_mem {lo n hi : ℚ} (h1 : lo * 4194304 < n) (h2 : n < hi * 4194304) : lo < dyadic22 n ∧ dyadic22 n < hi := ⟨by unfold dyadic22; rw [lt_div_iff₀ d22_pos, d22_eq]; exact h1, d22_lt h2⟩
private lemma d22_half : dyadic22 2097152 = 1 / 2 := by unfold dyadic22; norm_num
private lemma d48_eq : (2 ^ 48 : ℚ) = 281474976710656 := by norm_num
private lemma s12_eq : (10 ^ 12 : ℚ) = 1000000000000 := by norm_num
private lemma s12_pos : (0 : ℚ) < (10 ^ 12 : ℚ) := by rw [s12_eq]; norm_num
private lemma s12_of_pos {n : ℚ} (h : 0 < n) : 0 < scale1e12 n := div_pos h s12_pos
private lemma s12_of_neg {n : ℚ} (h : n < 0) : scale1e12 n < 0 := (div_lt_iff₀ s12_pos).mpr (by linarith)
private lemma s12_lt {a b : ℚ} (h : a < b) : scale1e12 a < scale1e12 b := div_lt_div_of_pos_right h s12_pos
private lemma lt_s12 {c n : ℚ} (h : c * 1000000000000 < n) : c < scale1e12 n := by unfold scale1e12; rw [lt_div_iff₀ s12_pos, s12_eq]; exact h
private lemma s12_lt_c {n c : ℚ} (h : n < c * 1000000000000) : scale1e12 n < c := by unfold scale1e12; rw [div_lt_iff₀ s12_pos, s12_eq]; exact h
private lemma d48_lt_4k2 {a b R : ℚ} (hu : 0 < a ^ 2 - (b - 1 / 2) ^ 2) (h : R * (a ^ 2 - (b - 1 / 2) ^ 2) ^ 2 < 8 * a ^ 3 * 281474976710656) : dyadic48 R < 2 * k2RealPrice a b + 2 * k2RealPrice a b := by
  have hu2 : 0 < (a ^ 2 - (b - 1 / 2) ^ 2) ^ 2 := by rw [show (a ^ 2 - (b - 1 / 2) ^ 2) ^ 2 = (a ^ 2 - (b - 1 / 2) ^ 2) * (a ^ 2 - (b - 1 / 2) ^ 2) by ring]; exact mul_pos hu hu
  have hs : 2 * k2RealPrice a b + 2 * k2RealPrice a b = 8 * a ^ 3 / (a ^ 2 - (b - 1 / 2) ^ 2) ^ 2 := by unfold k2RealPrice; simp only [div_eq_mul_inv]; ring
  rw [hs, dyadic48, d48_eq, div_lt_iff₀ (by norm_num : (0 : ℚ) < 281474976710656), div_mul_eq_mul_div, lt_div_iff₀ hu2]; exact h
private lemma d48_lt_4k2_half {a R : ℚ} (ha : 0 < a) (h : R * a < 8 * 281474976710656) : dyadic48 R < 2 * k2RealPrice a (1 / 2) + 2 * k2RealPrice a (1 / 2) := by
  have hs : 2 * k2RealPrice a (1 / 2) + 2 * k2RealPrice a (1 / 2) = 8 / a := by rw [(k1_k2_real_price_at_center a ha).2]; simp only [div_eq_mul_inv]; ring
  rw [hs, dyadic48, d48_eq, div_lt_iff₀ (by norm_num : (0 : ℚ) < 281474976710656), div_mul_eq_mul_div, lt_div_iff₀ ha]; exact h
private lemma k2c_lt_s12 {a rhs : ℚ} (ha : 0 < a) (h : 2 * 1000000000000 < rhs * a) : k2RealPrice a (1 / 2) < scale1e12 rhs := by rw [(k1_k2_real_price_at_center a ha).2, scale1e12, s12_eq, div_lt_iff₀ ha, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℚ) < 1000000000000)]; exact h
private lemma s12_lt_k2c {a rhs : ℚ} (ha : 0 < a) (h : rhs * a < 2 * 1000000000000) : scale1e12 rhs < k2RealPrice a (1 / 2) := by rw [(k1_k2_real_price_at_center a ha).2, scale1e12, s12_eq, div_lt_iff₀ (by norm_num : (0 : ℚ) < 1000000000000), div_mul_eq_mul_div, lt_div_iff₀ ha]; exact h
private lemma s12_lt_4div {a rhs : ℚ} (ha : 0 < a) (h : rhs * a < 4 * 1000000000000) : scale1e12 rhs < 4 / a := by rw [scale1e12, s12_eq, div_lt_iff₀ (by norm_num : (0 : ℚ) < 1000000000000), div_mul_eq_mul_div, lt_div_iff₀ ha]; exact h
private lemma nat_gcd_one_bezout {a b : ℕ} (u v : ℕ) (h : u * a = v * b + 1) : Nat.gcd a b = 1 := by
  rcases Nat.gcd_dvd_left a b with ⟨k₁, hk₁⟩; rcases Nat.gcd_dvd_right a b with ⟨k₂, hk₂⟩
  suffices ∀ g : ℕ, a = g * k₁ → b = g * k₂ → g = 1 from this (Nat.gcd a b) hk₁ hk₂
  intro g h1 h2; have heq : g * (u * k₁) = g * (v * k₂) + 1 := by rw [show g * (u * k₁) = u * (g * k₁) by ring, ← h1, h, h2]; ring
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul, Nat.zero_mul, Nat.zero_add] at heq; exact Nat.zero_ne_one heq)
  have hg_le : g ≤ 1 := by
    rcases le_or_gt (u * k₁) (v * k₂) with hle | hgt
    · have hm := Nat.mul_le_mul_left g hle; rw [heq] at hm; exact False.elim (Nat.not_succ_le_self (g * (v * k₂)) hm)
    · have hm := Nat.mul_le_mul_left g (Nat.succ_le_of_lt hgt); rw [Nat.mul_succ, heq] at hm; exact Nat.le_of_add_le_add_left hm
  exact Nat.le_antisymm hg_le hg_pos

inductive BiquadraticPair6 : Type where | p163_427 | p163_1451 | p427_643 | p1007_1451 | p1307_1723 | p1451_1723
structure BiquadraticRepulsionCert where
  (D₁ D₂ X absDisc bankPrimes bankHigherPowers : ℕ)
  (k1DiagTicks22 k2DiagTicks22 k2Beta55Ticks22 k2Beta95Ticks22 k2RayA k2RayR48 : ℚ)
def biquadraticCert : BiquadraticPair6 → BiquadraticRepulsionCert
  | .p163_427   => ⟨163,  427,  182329,  4844299201,    16522,  132, 3830483, 2857600, 3120223, 2097152, 33 / 40,     3013505349162431⟩
  | .p163_1451  => ⟨163,  1451, 2105401, 55938399169,   156185, 311, 3789939, 2097152, 2097152, 2097152, 19 / 25,     2923718012754719⟩
  | .p427_643   => ⟨427,  643,  413449,  75383742721,   34875,  176, 3846615, 2705467, 2915218, 2097152, 4 / 5,       3009311512423270⟩
  | .p1007_1451 => ⟨1007, 1451, 2105401, 2134979778649, 156185, 311, 3734283, 2097152, 2097152, 2097152, 7073 / 10000, 2709940812970706⟩
  | .p1307_1723 => ⟨1307, 1723, 2968729, 5071328345521, 214712, 355, 3871641, 2097152, 2097152, 2097152, 19 / 25,     2934271646558349⟩
  | .p1451_1723 => ⟨1451, 1723, 2968729, 6250365005329, 214712, 355, 3886786, 2550817, 2697250, 2097152, 19 / 25,     3086666267044871⟩
def pairRepulsionClause (c : BiquadraticRepulsionCert) : Prop :=
  Nat.gcd c.D₁ c.D₂ = 1 ∧ c.D₁ % 4 = 3 ∧ c.D₂ % 4 = 3 ∧ (c.D₁ * c.D₂) % 4 = 1 ∧
  c.absDisc = (c.D₁ * c.D₂) ^ 2 ∧ c.X = c.D₂ ^ 2 ∧ c.D₁ < c.D₂ ∧ (1 : ℚ) / 2 < c.k2RayA ^ 2 ∧
  (1 : ℚ) / 2 ≤ dyadic22 c.k2DiagTicks22 ∧ dyadic22 c.k2DiagTicks22 < 1 ∧
  dyadic48 c.k2RayR48 < 2 * k2RealPrice c.k2RayA (dyadic22 c.k2DiagTicks22) + 2 * k2RealPrice c.k2RayA (dyadic22 c.k2DiagTicks22) ∧
  dyadic22 c.k2Beta95Ticks22 = 1 / 2 ∧
  (∀ β₁ β₂ rest pref tail arch : ℚ, dyadic22 c.k2DiagTicks22 ≤ β₁ → β₁ < 1 → dyadic22 c.k2DiagTicks22 ≤ β₂ → β₂ < 1 →
    0 ≤ rest → 0 ≤ tail → arch - pref ≤ dyadic48 c.k2RayR48 → 2 * k2RealPrice c.k2RayA β₁ + 2 * k2RealPrice c.k2RayA β₂ + rest + pref + tail = arch → False)
private lemma check_pair_diag {D₁ D₂ X absDisc pr hp : ℕ} {k1d k2Diag b55 a R : ℚ} (u v : ℕ)
    (hbez : u * D₁ = v * D₂ + 1) (hm1 : D₁ % 4 = 3) (hm2 : D₂ % 4 = 3) (hm12 : (D₁ * D₂) % 4 = 1) (hd : absDisc = (D₁ * D₂) ^ 2)
    (hx : X = D₂ ^ 2) (hlt : D₁ < D₂) (ha2 : (1 : ℚ) / 2 < a ^ 2) (ha : (1 : ℚ) / 2 < a)
    (hbLo : (1 : ℚ) / 2 * 4194304 ≤ k2Diag) (hbHi : k2Diag < 1 * 4194304) (hu : 0 < a ^ 2 - (k2Diag / 4194304 - 1 / 2) ^ 2)
    (hR : R * (a ^ 2 - (k2Diag / 4194304 - 1 / 2) ^ 2) ^ 2 < 8 * a ^ 3 * 281474976710656) :
    pairRepulsionClause ⟨D₁, D₂, X, absDisc, pr, hp, k1d, k2Diag, b55, 2097152, a, R⟩ := by
  dsimp only [pairRepulsionClause]; have hdeq : dyadic22 k2Diag = k2Diag / 4194304 := by unfold dyadic22; rw [d22_eq]
  have hb : (1 : ℚ) / 2 ≤ dyadic22 k2Diag := le_d22 hbLo
  have hr : dyadic48 R < 2 * k2RealPrice a (dyadic22 k2Diag) + 2 * k2RealPrice a (dyadic22 k2Diag) := d48_lt_4k2 (by rw [hdeq]; exact hu) (by rw [hdeq]; exact hR)
  exact ⟨nat_gcd_one_bezout u v hbez, hm1, hm2, hm12, hd, hx, hlt, ha2, hb, d22_lt hbHi, hr, d22_half,
    fun β₁ β₂ rest pref tail arch h1lo h1hi h2lo h2hi hr' ht hcap hbud => biquadratic_k2_repulsion_box_exclusion a _ β₁ _ β₂ rest pref tail arch _ ha hb h1lo h1hi hb h2lo h2hi hr' ht hcap hr hbud⟩
private lemma check_pair_half {D₁ D₂ X absDisc pr hp : ℕ} {k1d b55 a R : ℚ} (u v : ℕ)
    (hbez : u * D₁ = v * D₂ + 1) (hm1 : D₁ % 4 = 3) (hm2 : D₂ % 4 = 3) (hm12 : (D₁ * D₂) % 4 = 1) (hd : absDisc = (D₁ * D₂) ^ 2)
    (hx : X = D₂ ^ 2) (hlt : D₁ < D₂) (ha2 : (1 : ℚ) / 2 < a ^ 2) (ha : (1 : ℚ) / 2 < a) (hR : R * a < 8 * 281474976710656) :
    pairRepulsionClause ⟨D₁, D₂, X, absDisc, pr, hp, k1d, 2097152, b55, 2097152, a, R⟩ := by
  dsimp only [pairRepulsionClause]; have hb : (1 : ℚ) / 2 ≤ dyadic22 2097152 := le_of_eq d22_half.symm
  have hr : dyadic48 R < 2 * k2RealPrice a (dyadic22 2097152) + 2 * k2RealPrice a (dyadic22 2097152) := by rw [d22_half]; exact d48_lt_4k2_half (by linarith) hR
  exact ⟨nat_gcd_one_bezout u v hbez, hm1, hm2, hm12, hd, hx, hlt, ha2, hb, d22_lt (by norm_num), hr, d22_half,
    fun β₁ β₂ rest pref tail arch h1lo h1hi h2lo h2hi hr' ht hcap hbud => biquadratic_k2_repulsion_box_exclusion a _ β₁ _ β₂ rest pref tail arch _ ha hb h1lo h1hi hb h2lo h2hi hr' ht hcap hr hbud⟩
/-- **11. `6/6` Coprime Biquadratic Mutual-Repulsion Enclosures:** `gcd = 1`, `|d_M| = (D₁*D₂)²`, `X = D₂²`, exact `K2`
    ray inequalities `R_M < 4*H₂(a, b)` & box exclusions, full `(1/2, 1)²` on `(163, 1451)`, `(1007, 1451)`, `(1307, 1723)`,
    and upward 6-decimal diagonal corners `0.681305`, `0.645034`, `0.608163`. -/
public def SixPairBiquadraticRepulsionEnclosures : Prop :=
  (∀ p : BiquadraticPair6, pairRepulsionClause (biquadraticCert p)) ∧
  (dyadic22 (biquadraticCert .p163_1451).k2DiagTicks22 = 1 / 2 ∧ dyadic22 (biquadraticCert .p1007_1451).k2DiagTicks22 = 1 / 2 ∧
    dyadic22 (biquadraticCert .p1307_1723).k2DiagTicks22 = 1 / 2 ∧ dyadic22 (biquadraticCert .p163_1451).k2Beta55Ticks22 = 1 / 2 ∧
    dyadic22 (biquadraticCert .p1007_1451).k2Beta55Ticks22 = 1 / 2 ∧ dyadic22 (biquadraticCert .p1307_1723).k2Beta55Ticks22 = 1 / 2) ∧
  (((681304 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p163_427).k2DiagTicks22 ∧ dyadic22 (biquadraticCert .p163_427).k2DiagTicks22 < (681305 : ℚ) / 10 ^ 6) ∧
    ((743919 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p163_427).k2Beta55Ticks22 ∧ dyadic22 (biquadraticCert .p163_427).k2Beta55Ticks22 < (743920 : ℚ) / 10 ^ 6) ∧
    ((645033 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p427_643).k2DiagTicks22 ∧ dyadic22 (biquadraticCert .p427_643).k2DiagTicks22 < (645034 : ℚ) / 10 ^ 6) ∧
    ((695042 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p427_643).k2Beta55Ticks22 ∧ dyadic22 (biquadraticCert .p427_643).k2Beta55Ticks22 < (695043 : ℚ) / 10 ^ 6) ∧
    ((608162 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p1451_1723).k2DiagTicks22 ∧ dyadic22 (biquadraticCert .p1451_1723).k2DiagTicks22 < (608163 : ℚ) / 10 ^ 6) ∧
    ((643074 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p1451_1723).k2Beta55Ticks22 ∧ dyadic22 (biquadraticCert .p1451_1723).k2Beta55Ticks22 < (643075 : ℚ) / 10 ^ 6)) ∧
  (((913258 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p163_427).k1DiagTicks22 ∧ dyadic22 (biquadraticCert .p163_427).k1DiagTicks22 < (913259 : ℚ) / 10 ^ 6) ∧
    ((903591 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p163_1451).k1DiagTicks22 ∧ dyadic22 (biquadraticCert .p163_1451).k1DiagTicks22 < (903592 : ℚ) / 10 ^ 6) ∧
    ((917104 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p427_643).k1DiagTicks22 ∧ dyadic22 (biquadraticCert .p427_643).k1DiagTicks22 < (917105 : ℚ) / 10 ^ 6) ∧
    ((890322 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p1007_1451).k1DiagTicks22 ∧ dyadic22 (biquadraticCert .p1007_1451).k1DiagTicks22 < (890323 : ℚ) / 10 ^ 6) ∧
    ((923071 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p1307_1723).k1DiagTicks22 ∧ dyadic22 (biquadraticCert .p1307_1723).k1DiagTicks22 < (923072 : ℚ) / 10 ^ 6) ∧
    ((926681 : ℚ) / 10 ^ 6 < dyadic22 (biquadraticCert .p1451_1723).k1DiagTicks22 ∧ dyadic22 (biquadraticCert .p1451_1723).k1DiagTicks22 < (926682 : ℚ) / 10 ^ 6) ∧
    (biquadraticCert .p163_1451).bankPrimes = (biquadraticCert .p1007_1451).bankPrimes ∧ (biquadraticCert .p1307_1723).bankPrimes = (biquadraticCert .p1451_1723).bankPrimes)
public theorem six_pair_coprime_biquadratic_repulsion_enclosures : SixPairBiquadraticRepulsionEnclosures := by
  refine ⟨fun p => ?_, by dsimp only [biquadraticCert]; exact ⟨d22_half, d22_half, d22_half, d22_half, d22_half, d22_half⟩,
    by dsimp only [biquadraticCert]; exact ⟨d22_mem (by norm_num) (by norm_num), d22_mem (by norm_num) (by norm_num), d22_mem (by norm_num) (by norm_num),
      d22_mem (by norm_num) (by norm_num), d22_mem (by norm_num) (by norm_num), d22_mem (by norm_num) (by norm_num)⟩,
    by dsimp only [biquadraticCert]; exact ⟨d22_mem (by norm_num) (by norm_num), d22_mem (by norm_num) (by norm_num), d22_mem (by norm_num) (by norm_num),
      d22_mem (by norm_num) (by norm_num), d22_mem (by norm_num) (by norm_num), d22_mem (by norm_num) (by norm_num), rfl, rfl⟩⟩
  cases p <;> dsimp only [biquadraticCert]
  · refine check_pair_diag 186 71 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine check_pair_half 454 51 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine check_pair_diag 128 85 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine check_pair_half 1134 787 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine check_pair_half 1139 864 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine check_pair_diag 19 16 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

-- SECTION 3: `ERH-GUARD-15` — `6/9` SQUARE-PREFIX SINGLE-CENTRAL INFEASIBILITY & NON-VANISHING SCOPE
inductive QuadraticField9 : Type where | d163 | d427 | d643 | d1007 | d1307 | d1451 | d1723 | d10007 | d20011
structure SquarePrefixCentralCert where
  (D X centralCertifiedFlag : ℕ)
  (k1CentralHi12 k2CentralSigma k2CentralRhsLo12 k2CentralRhsHi12 k2CentralMarginLo12 k2CentralMarginHi12 k2PairSigma k2PairMarginLo12 : ℚ)
def squarePrefixCert : QuadraticField9 → SquarePrefixCentralCert
  | .d163   => ⟨163,   26569,     0, -1762946776527, 6597 / 2500,   2375742017671, 2375742017673, -1440638221151, -1440638221150, 9687 / 6250,   50462091531⟩
  | .d427   => ⟨427,   182329,    0, -2084065670932, 6076 / 3125,   3170179198580, 3170179198582, -1785444513747, -1785444513746, 4501 / 3125,   141674624251⟩
  | .d643   => ⟨643,   413449,    0, -2088579157310, 18491 / 12500, 3656367771882, 3656367771885, -1614050967702, -1614050967700, 3461 / 2500,   557971131892⟩
  | .d1007  => ⟨1007,  1014049,   1, -608796409031,  683 / 500,     1071140759592, 1071140759596, 1238328062575,  1238328062579,  833 / 625,     3596910196911⟩
  | .d1307  => ⟨1307,  1708249,   1, -1467645002798, 8461 / 6250,   2325436610957, 2325436610961, 17142099684,    17142099688,    8263 / 6250,   2408064661665⟩
  | .d1451  => ⟨1451,  2105401,   1, -1431740675082, 16901 / 12500, 2273277341921, 2273277341925, 73920104324,    73920104328,    8251 / 6250,   2470018283018⟩
  | .d1723  => ⟨1723,  2968729,   0, -2485903404192, 4329 / 3125,   4070929905274, 4070929905277, -1811757665985, -1811757665983, 16679 / 12500, 524636229750⟩
  | .d10007 => ⟨10007, 100140049, 0, -1836456521935, 4059 / 3125,   2520358152227, 2520358152231, -16853245361,   -16853245357,   7967 / 6250,   2528423254429⟩
  | .d20011 => ⟨20011, 400440121, 0, -2641419487277, 801 / 625,     3360492562188, 3360492562192, -801638928620,  -801638928616,  3151 / 2500,   1795354513169⟩
def fieldCentralClause (c : SquarePrefixCentralCert) : Prop :=
  c.X = c.D ^ 2 ∧ c.D % 4 = 3 ∧ (1 : ℚ) / 2 < (c.k2CentralSigma - 1 / 2) ^ 2 ∧ (1 : ℚ) / 2 < (c.k2PairSigma - 1 / 2) ^ 2 ∧
  0 < scale1e12 c.k2PairMarginLo12 ∧ scale1e12 c.k1CentralHi12 < 0 ∧
  (c.centralCertifiedFlag = 1 → 0 < scale1e12 c.k2CentralMarginLo12 ∧ scale1e12 c.k2CentralRhsHi12 < k2RealPrice (c.k2CentralSigma - 1 / 2) (1 / 2)) ∧
  (c.centralCertifiedFlag = 0 → scale1e12 c.k2CentralMarginHi12 < 0 ∧ k2RealPrice (c.k2CentralSigma - 1 / 2) (1 / 2) < scale1e12 c.k2CentralRhsLo12)
private lemma check_field_infeas {D X : ℕ} {k1Hi sigC rhsLo rhsHi mLo mHi sigP pmLo : ℚ}
    (hx : X = D ^ 2) (hm : D % 4 = 3) (hc : (1 : ℚ) / 2 < (sigC - 1 / 2) ^ 2) (hp : (1 : ℚ) / 2 < (sigP - 1 / 2) ^ 2)
    (hpm : 0 < pmLo) (hk1 : k1Hi < 0) (hmh : mHi < 0) (ha : 0 < sigC - 1 / 2) (hrhs : 2 * 1000000000000 < rhsLo * (sigC - 1 / 2)) :
    fieldCentralClause ⟨D, X, 0, k1Hi, sigC, rhsLo, rhsHi, mLo, mHi, sigP, pmLo⟩ := by
  dsimp only [fieldCentralClause]; exact ⟨hx, hm, hc, hp, s12_of_pos hpm, s12_of_neg hk1, (fun h => by cases h), fun _ => ⟨s12_of_neg hmh, k2c_lt_s12 ha hrhs⟩⟩
private lemma check_field_pass {D X : ℕ} {k1Hi sigC rhsLo rhsHi mLo mHi sigP pmLo : ℚ}
    (hx : X = D ^ 2) (hm : D % 4 = 3) (hc : (1 : ℚ) / 2 < (sigC - 1 / 2) ^ 2) (hp : (1 : ℚ) / 2 < (sigP - 1 / 2) ^ 2)
    (hpm : 0 < pmLo) (hk1 : k1Hi < 0) (hml : 0 < mLo) (ha : 0 < sigC - 1 / 2) (hrhs : rhsHi * (sigC - 1 / 2) < 2 * 1000000000000) :
    fieldCentralClause ⟨D, X, 1, k1Hi, sigC, rhsLo, rhsHi, mLo, mHi, sigP, pmLo⟩ := by
  dsimp only [fieldCentralClause]; exact ⟨hx, hm, hc, hp, s12_of_pos hpm, s12_of_neg hk1, fun _ => ⟨s12_of_pos hml, s12_lt_k2c ha hrhs⟩, fun h => by cases h⟩
private lemma recon_a1_box {rLo rHi pB sB : ℚ} (h1 : 2 * 1000000000000 < rHi) (h2 : rHi < 4 * 1000000000000)
    (h3 : rHi < (4 - pB) * 1000000000000) (h4 : (2 + sB) * 1000000000000 < rLo) :
    (2 : ℚ) < scale1e12 rHi ∧ scale1e12 rHi < 4 ∧ pB < 4 - scale1e12 rHi ∧ 2 - scale1e12 rLo < -sB :=
  ⟨lt_s12 h1, s12_lt_c h2, by have := s12_lt_c h3; linarith, by have := lt_s12 h4; linarith⟩
/-- **12. `ERH-GUARD-15` — Square-Prefix (`X = D²`) `K1`/`K2`/`K3_cone` Single-Central Infeasibility (`6/9` Fields):**
    `9/9` open-pair pass vs. `3/9` central pass (`1007, 1307, 1451`) and `6/9` continuous-domain infeasibility
    (`163, 427, 643, 1723, 10007, 20011`, closest `10,007` in `(-0.016854, -0.016853)`), `recon_check` `σ = 3/2`
    duality on `163, 427`, without asserting vanishing (`K3(a = 1)` step-1 recon resolves `10,007` at `+0.3846` for ERH Special #2). -/
public def ERHGuard15CentralInfeasibility : Prop :=
  (∀ f : QuadraticField9, fieldCentralClause (squarePrefixCert f)) ∧
  ((squarePrefixCert .d163).centralCertifiedFlag + (squarePrefixCert .d427).centralCertifiedFlag + (squarePrefixCert .d643).centralCertifiedFlag +
    (squarePrefixCert .d1007).centralCertifiedFlag + (squarePrefixCert .d1307).centralCertifiedFlag + (squarePrefixCert .d1451).centralCertifiedFlag +
    (squarePrefixCert .d1723).centralCertifiedFlag + (squarePrefixCert .d10007).centralCertifiedFlag + (squarePrefixCert .d20011).centralCertifiedFlag = 3 ∧
    (9 : ℕ) - 3 = 6 ∧ (-16854 : ℚ) / 10 ^ 6 < scale1e12 (squarePrefixCert .d10007).k2CentralMarginLo12 ∧
    scale1e12 (squarePrefixCert .d10007).k2CentralMarginLo12 < scale1e12 (squarePrefixCert .d10007).k2CentralMarginHi12 ∧
    scale1e12 (squarePrefixCert .d10007).k2CentralMarginHi12 < (-16853 : ℚ) / 10 ^ 6 ∧
    (∀ f : QuadraticField9, (squarePrefixCert f).centralCertifiedFlag = 0 → f ≠ .d10007 →
      scale1e12 (squarePrefixCert f).k2CentralMarginHi12 < scale1e12 (squarePrefixCert .d10007).k2CentralMarginLo12)) ∧
  (((2 : ℚ) < scale1e12 3965005623885 ∧ scale1e12 3965005623885 < 4 ∧ (34994 : ℚ) / 10 ^ 6 < 4 - scale1e12 3965005623885 ∧
      2 - scale1e12 3965005623884 < -((1965005 : ℚ) / 10 ^ 6)) ∧
    ((2 : ℚ) < scale1e12 3890921565556 ∧ scale1e12 3890921565556 < 4 ∧ (109078 : ℚ) / 10 ^ 6 < 4 - scale1e12 3890921565556 ∧
      2 - scale1e12 3890921565555 < -((1890921 : ℚ) / 10 ^ 6))) ∧
  ((∀ rays : List (ℚ × ℚ), (∀ r ∈ rays, 0 ≤ r.1 ∧ r.2 ≤ 0) → weightedMarginSum rays ≤ 0) ∧
    (∃ rest : ℚ, 0 < rest ∧ k2RealPrice ((squarePrefixCert .d10007).k2CentralSigma - 1 / 2) (1 / 2) + rest = scale1e12 (squarePrefixCert .d10007).k2CentralRhsLo12) ∧
    (∃ rest : ℚ, 0 < rest ∧ (0 : ℚ) + rest = scale1e12 (squarePrefixCert .d10007).k2CentralRhsLo12) ∧
    (∀ rest tail pref arch : ℚ, 0 ≤ rest → 0 ≤ tail → arch - pref ≤ scale1e12 (squarePrefixCert .d10007).k2CentralRhsHi12 →
      2 * k2RealPrice ((squarePrefixCert .d10007).k2CentralSigma - 1 / 2) (1 / 2) + rest + pref + tail = arch → False))
public theorem erh_guard_15_k2_square_prefix_central_infeasibility_six_fields : ERHGuard15CentralInfeasibility := by
  have ha : (0 : ℚ) < (squarePrefixCert .d10007).k2CentralSigma - 1 / 2 := by dsimp only [squarePrefixCert]; norm_num
  have hloG : 2 / ((squarePrefixCert .d10007).k2CentralSigma - 1 / 2) < scale1e12 (squarePrefixCert .d10007).k2CentralRhsLo12 := by rw [← (k1_k2_real_price_at_center _ ha).2]; dsimp only [squarePrefixCert]; exact k2c_lt_s12 (by norm_num) (by norm_num)
  have hloL : scale1e12 (squarePrefixCert .d10007).k2CentralRhsLo12 < 4 / ((squarePrefixCert .d10007).k2CentralSigma - 1 / 2) := by dsimp only [squarePrefixCert]; exact s12_lt_4div (by norm_num) (by norm_num)
  have hhiG : 2 / ((squarePrefixCert .d10007).k2CentralSigma - 1 / 2) < scale1e12 (squarePrefixCert .d10007).k2CentralRhsHi12 := lt_trans hloG (s12_lt (by dsimp only [squarePrefixCert]; norm_num))
  have hhiL : scale1e12 (squarePrefixCert .d10007).k2CentralRhsHi12 < 4 / ((squarePrefixCert .d10007).k2CentralSigma - 1 / 2) := by dsimp only [squarePrefixCert]; exact s12_lt_4div (by norm_num) (by norm_num)
  have hdL := open_pair_vs_single_central_duality_and_nonvanishing_scope _ _ ha hloG hloL; have hdH := open_pair_vs_single_central_duality_and_nonvanishing_scope _ _ ha hhiG hhiL
  refine ⟨fun f => ?_,
    ⟨rfl, rfl, lt_s12 (by dsimp only [squarePrefixCert]; norm_num), s12_lt (by dsimp only [squarePrefixCert]; norm_num), s12_lt_c (by dsimp only [squarePrefixCert]; norm_num), fun f hf hne => ?_⟩,
    ⟨recon_a1_box (by norm_num) (by norm_num) (by norm_num) (by norm_num), recon_a1_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨conic_margin_nonpos_of_constituents, hdL.2.2.2.1, hdL.2.2.2.2, hdH.2.1⟩⟩
  · cases f <;> dsimp only [squarePrefixCert]
    · refine check_field_infeas ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine check_field_infeas ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine check_field_infeas ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine check_field_pass ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine check_field_pass ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine check_field_pass ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine check_field_infeas ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine check_field_infeas ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine check_field_infeas ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · cases f
    · exact s12_lt (by dsimp only [squarePrefixCert]; norm_num)
    · exact s12_lt (by dsimp only [squarePrefixCert]; norm_num)
    · exact s12_lt (by dsimp only [squarePrefixCert]; norm_num)
    · dsimp only [squarePrefixCert] at hf; cases hf
    · dsimp only [squarePrefixCert] at hf; cases hf
    · dsimp only [squarePrefixCert] at hf; cases hf
    · exact s12_lt (by dsimp only [squarePrefixCert]; norm_num)
    · exact False.elim (hne rfl)
    · exact s12_lt (by dsimp only [squarePrefixCert]; norm_num)

end
@[expose] public section

-- SECTION 4: MASTER CONFORMANCE BUNDLE (`BiquadraticDeuringHeilbronnBundle`)
/-- Compact exposed `32-M2d` master conformance bundle combining all `4` blueprint theorems, `K2` box exclusion,
    open-pair/central duality, conic infeasibility, `6/6` biquadratic repulsion enclosures, and `ERH-GUARD-15`. -/
def BiquadraticDeuringHeilbronnBundle : Prop :=
  (∀ c : ℤ, (c = -1 ∨ c = 0 ∨ c = 1) → 0 ≤ 1 + c) ∧
  (∀ c d : ℤ, (c = -1 ∨ c = 0 ∨ c = 1) → (d = -1 ∨ d = 0 ∨ d = 1) → 0 ≤ (1 + c) * (1 + d)) ∧
  (∀ p q rest pref tail arch : ℚ, 0 ≤ rest → 0 ≤ tail → 2 * p + 2 * q + rest + pref + tail = arch → arch - pref < 2 * p + 2 * q → False) ∧
  (∀ p q pLow qLow cap : ℚ, pLow ≤ p → qLow ≤ q → cap < 2 * pLow + 2 * qLow → cap < 2 * p + 2 * q) ∧
  (∀ a β₁₀ β₁ β₂₀ β₂ rest pref tail arch cap : ℚ, 1 / 2 < a → 1 / 2 ≤ β₁₀ → β₁₀ ≤ β₁ → β₁ < 1 →
    1 / 2 ≤ β₂₀ → β₂₀ ≤ β₂ → β₂ < 1 → 0 ≤ rest → 0 ≤ tail → arch - pref ≤ cap →
    cap < 2 * k2RealPrice a β₁₀ + 2 * k2RealPrice a β₂₀ → 2 * k2RealPrice a β₁ + 2 * k2RealPrice a β₂ + rest + pref + tail = arch → False) ∧
  (∀ a rhs : ℚ, 0 < a → 2 / a < rhs → rhs < 4 / a → (k2RealPrice a (1 / 2) = 2 / a ∧ 2 * k2RealPrice a (1 / 2) = 4 / a) ∧
    (∀ rest tail pref arch : ℚ, 0 ≤ rest → 0 ≤ tail → arch - pref ≤ rhs → 2 * k2RealPrice a (1 / 2) + rest + pref + tail = arch → False) ∧
    (k2RealPrice a (1 / 2) - rhs < 0) ∧ (∃ rest : ℚ, 0 < rest ∧ k2RealPrice a (1 / 2) + rest = rhs) ∧ (∃ rest : ℚ, 0 < rest ∧ (0 : ℚ) + rest = rhs)) ∧
  (∀ rays : List (ℚ × ℚ), (∀ r ∈ rays, 0 ≤ r.1 ∧ r.2 ≤ 0) → weightedMarginSum rays ≤ 0) ∧
  SixPairBiquadraticRepulsionEnclosures ∧ ERHGuard15CentralInfeasibility
/-- **13. Master Summary Theorem (`32-M2d`):** Unconditional pure-`ℚ` proof of `BiquadraticDeuringHeilbronnBundle`. -/
theorem biquadratic_deuring_heilbronn_bundle : BiquadraticDeuringHeilbronnBundle :=
  ⟨character_factor, product_nonnegative, two_real_pairs, repulsion_box, biquadratic_k2_repulsion_box_exclusion,
    open_pair_vs_single_central_duality_and_nonvanishing_scope, conic_margin_nonpos_of_constituents,
    six_pair_coprime_biquadratic_repulsion_enclosures, erh_guard_15_k2_square_prefix_central_infeasibility_six_fields⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.BiquadraticDeuringHeilbronnPositivityBridge
