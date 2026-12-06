module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CubicShellReaimedKernelAndBlockWeilBridge
set_option autoImplicit false
@[expose] public section

/-! # Run 29 (`30-M3a`, Pillar 22) — Cubic-Shell Re-Aimed Kernel, 2-Channel Block Weil & `ERH-GUARD-10` Bridge
Pure exact `ℚ` bridge (`LAW-4` / `LAW-5`, `≤ 350`L, `0` continuous imports):
1. Exact promotion of Saito v13 `CubicShellReaimedKernelAndBlockWeilBridge` (`schur_identity`, `positive_pivot`,
   `character_deck_identity`, `restrict_common`, `centered_support`) plus 2-sheet Schur-determinant congruence;
2. Exact `(D^2, D^3]` cubic-shell packet `aimedPacket K h t = 2*K(t) + K(t - 90*h) + K(t + 90*h)`, evenness,
   irremovable `t = 0` self-weight `2*K(0)`, `[0, 18*h] ∪ [72*h, 108*h]` 15-shift lag support, and metric sum;
3. Formal `#414` **`ERH-GUARD-10`** (`erh_guard_10_two_channel_domain_monotonicity_and_equal_metric_mismatch`):
   direct-sum domain monotonicity on both lower and upper complementary sides, strict convex-hull Rayleigh law,
   and equal-metric `D_0 / 2` conductor-scaling mismatch failing on `L(s, χ_{-D})` at `D = 1,007` (`[-0.1645848, -0.1645845]`);
4. Pure-`ℚ` dyadic-`2^24` certified constants for `D ∈ {163, 427, 643, 1007}` (primary scalar & 2-channel margins,
   strict block loss `4/4`, `12/12` `W - P_pair > 0.1150827` / `≈ 0.1151` Dedekind & `> 0.1489747` quadratic margins) & bundle. -/

-- SECTION 1: SAITO V13 BLUEPRINT PROMOTION & TWO-SHEET BLOCK DECK CONGRUENCE
/-- **1. `schur_identity`:** Completing the square in a symmetric rational block after the first pivot. -/
theorem schur_identity (a b c x y : ℚ) (h : a ≠ 0) :
    a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = a * (x + b / a * y) ^ 2 + (c - b ^ 2 / a) * y ^ 2 := by
  field_simp [h]; ring
/-- **2. `positive_pivot`:** Strict positivity of a `2 × 2` symmetric rational form from positive pivot and Schur complement. -/
theorem positive_pivot (a b c : ℚ) (ha : 0 < a) (hs : 0 < c - b ^ 2 / a) (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  rw [schur_identity a b c x y (ne_of_gt ha)]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := h.resolve_right (fun hn => hn hy)
    have hEq : a * (x + b / a * y) ^ 2 + (c - b ^ 2 / a) * y ^ 2 = a * x ^ 2 := by rw [hy]; ring
    rw [hEq]; exact mul_pos ha (sq_pos_of_ne_zero hx)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt ha) (sq_nonneg _)) (mul_pos hs (sq_pos_of_ne_zero hy))
/-- **3. `character_deck_identity`:** Exact two-sheet character-deck quadratic-form identity. -/
theorem character_deck_identity (z l x y : ℚ) :
    (z + l) * (x ^ 2 + y ^ 2) + 2 * (z - l) * x * y = z * (x + y) ^ 2 + l * (x - y) ^ 2 := by ring
/-- **4. Two-Sheet Block Deck Normalization, Schur Determinant Congruence & Positive-Definiteness:**
    Under `(x, y) ↦ ((x + y) / √2, (x - y) / √2)`, the coupled `2 × 2` block has diagonal `(z + l) / 2`, off-diagonal
    `(z - l) / 2`, Schur determinant `z * l`, Schur complement `2*z*l / (z + l)`, and strict positivity for `z, l > 0`. -/
theorem two_sheet_block_deck_and_schur_det (z l x y : ℚ) :
    let a := (z + l) / 2; let b := (z - l) / 2
    (a * x ^ 2 + 2 * b * x * y + a * y ^ 2 = z * ((x + y) ^ 2 / 2) + l * ((x - y) ^ 2 / 2)) ∧
    (a * a - b ^ 2 = z * l) ∧ (z + l ≠ 0 → a - b ^ 2 / a = 2 * z * l / (z + l)) ∧
    (0 < z → 0 < l → (x ≠ 0 ∨ y ≠ 0) → 0 < a * x ^ 2 + 2 * b * x * y + a * y ^ 2) := by
  dsimp only
  have hsc_eq : z + l ≠ 0 → (z + l) / 2 - ((z - l) / 2) ^ 2 / ((z + l) / 2) = 2 * z * l / (z + l) := by
    intro hzl; have ha : (z + l) / 2 ≠ 0 := div_ne_zero hzl (by norm_num)
    apply mul_left_cancel₀ ha; rw [mul_sub, mul_div_cancel₀ _ ha]
    have hR : (z + l) / 2 * (2 * z * l / (z + l)) = z * l := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hzl)]; ring
    rw [hR]; ring
  refine ⟨by ring, by ring, hsc_eq, fun hz hl hxy => ?_⟩
  have hzl_pos : (0 : ℚ) < z + l := by linarith
  have ha_pos : (0 : ℚ) < (z + l) / 2 := by linarith
  have hsc_pos : (0 : ℚ) < (z + l) / 2 - ((z - l) / 2) ^ 2 / ((z + l) / 2) := by
    rw [hsc_eq (ne_of_gt hzl_pos)]
    exact div_pos (mul_pos (mul_pos (by norm_num : (0 : ℚ) < 2) hz) hl) hzl_pos
  exact positive_pivot ((z + l) / 2) ((z - l) / 2) ((z + l) / 2) ha_pos hsc_pos x y hxy
/-- **5. `restrict_common`:** A bound over both independently variable characters restricts to the common vector. -/
theorem restrict_common {V : Type*} (W G : V → V → ℚ) (a : ℚ) (h : ∀ x y, a * G x y ≤ W x y) (v : V) :
    a * G v v ≤ W v v := h v v
/-- **6. `centered_support`:** Exact `15`-shift centered remote-lobe endpoints `(90 ± (14 + 4)) * r = {72, 108} * r`. -/
theorem centered_support (r : ℚ) :
    ((90 : ℚ) - 14 - 4) * r = 72 * r ∧ ((90 : ℚ) + 14 + 4) * r = 108 * r := by
  constructor <;> ring

-- SECTION 2: AIMED CUBIC-SHELL PACKET `K_new`, `(D^2, D^3]` SUPPORT `[72*h, 108*h]` & 2-CHANNEL METRIC SUM
/-- Aimed two-copy cubic-shell autocorrelation packet `K_new(t) = 2*K(t) + K(t - 90*h) + K(t + 90*h)`. -/
def aimedPacket (K : ℚ → ℚ) (h t : ℚ) : ℚ := 2 * K t + K (t - 90 * h) + K (t + 90 * h)
/-- **7. Aimed Packet Autocorrelation Expansion, Evenness & Irremovable Self-Term at `t = 0`:** -/
theorem aimedPacket_autocorr_expansion_even_and_origin (K : ℚ → ℚ) (h t : ℚ) :
    (K (t + 45 * h - 45 * h) + K (t - 45 * h + 45 * h) +
        K (t - 45 * h - 45 * h) + K (t + 45 * h + 45 * h) = aimedPacket K h t) ∧
    ((∀ u, K (-u) = K u) → aimedPacket K h (-t) = aimedPacket K h t) ∧
    (0 < h → (∀ u, u < -(4 * h) ∨ 4 * h < u → K u = 0) →
      aimedPacket K h 0 = 2 * K 0 ∧ (0 < K 0 → 0 < aimedPacket K h 0)) := by
  refine ⟨?_, fun heven => ?_, fun hh hsupp => ?_⟩
  · unfold aimedPacket
    rw [show t + 45 * h - 45 * h = t by ring, show t - 45 * h + 45 * h = t by ring,
      show t - 45 * h - 45 * h = t - 90 * h by ring, show t + 45 * h + 45 * h = t + 90 * h by ring]; ring
  · unfold aimedPacket
    rw [heven t, show -t - 90 * h = -(t + 90 * h) by ring, heven (t + 90 * h),
      show -t + 90 * h = -(t - 90 * h) by ring, heven (t - 90 * h)]; ring
  · have hneg : K (0 - 90 * h) = 0 := hsupp (0 - 90 * h) (Or.inl (by linarith))
    have hpos : K (0 + 90 * h) = 0 := hsupp (0 + 90 * h) (Or.inr (by linarith))
    have h0 : aimedPacket K h 0 = 2 * K 0 := by unfold aimedPacket; rw [hneg, hpos]; ring
    exact ⟨h0, fun hK0 => by rw [h0]; linarith⟩
/-- **8. Exact `(D^2, D^3]` Cubic-Shell Support `[72*h, 108*h]` for the `15`-Shift Toeplitz Matrix:**
    With `h = L / 36`, `18*h = L / 2` (`√D`), `[72*h, 108*h] = [2*L, 3*L]` (`[D^2, D^3]`), width `36*h = L`;
    for all lags `d ∈ [-14*h, 14*h]` and `x ≥ 0`, `K_new(x ± d)` vanishes outside `[0, 18*h] ∪ [72*h, 108*h]`. -/
theorem aimedPacket_cubic_shell_support (K : ℚ → ℚ) (L : ℚ) (hL : 0 < L)
    (hsupp : ∀ u, u < -(4 * (L / 36)) ∨ 4 * (L / 36) < u → K u = 0) :
    let h := L / 36
    (18 * h = L / 2 ∧ 72 * h = 2 * L ∧ 108 * h = 3 * L ∧ 108 * h - 72 * h = L) ∧
    (∀ d x : ℚ, -(14 * h) ≤ d → d ≤ 14 * h → 0 ≤ x → ((18 * h < x ∧ x < 72 * h) ∨ 108 * h < x) →
      aimedPacket K h (x - d) = 0 ∧ aimedPacket K h (x + d) = 0) ∧
    (∀ d x : ℚ, -(14 * h) ≤ d → d ≤ 14 * h → 0 ≤ x →
      (aimedPacket K h (x - d) ≠ 0 ∨ aimedPacket K h (x + d) ≠ 0) →
      x ≤ 18 * h ∨ (72 * h ≤ x ∧ x ≤ 108 * h)) := by
  dsimp only; set h : ℚ := L / 36
  have hh : 0 < h := by dsimp only [h]; linarith
  have hsupp' : ∀ u, u < -(4 * h) ∨ 4 * h < u → K u = 0 := hsupp
  have hvan : ∀ d x : ℚ, -(14 * h) ≤ d → d ≤ 14 * h → 0 ≤ x → ((18 * h < x ∧ x < 72 * h) ∨ 108 * h < x) →
      aimedPacket K h (x - d) = 0 ∧ aimedPacket K h (x + d) = 0 := by
    intro d x hd1 hd2 hx hreg
    have hKpm : K ((x - d) + 90 * h) = 0 := hsupp' _ (Or.inr (by linarith))
    have hKpp : K ((x + d) + 90 * h) = 0 := hsupp' _ (Or.inr (by linarith))
    rcases hreg with ⟨hx18, hx72⟩ | hx108
    · have h1 : K (x - d) = 0 := hsupp' _ (Or.inr (by linarith))
      have h2 : K (x + d) = 0 := hsupp' _ (Or.inr (by linarith))
      have h3 : K ((x - d) - 90 * h) = 0 := hsupp' _ (Or.inl (by linarith))
      have h4 : K ((x + d) - 90 * h) = 0 := hsupp' _ (Or.inl (by linarith))
      exact ⟨by unfold aimedPacket; rw [h1, h3, hKpm]; ring, by unfold aimedPacket; rw [h2, h4, hKpp]; ring⟩
    · have h1 : K (x - d) = 0 := hsupp' _ (Or.inr (by linarith))
      have h2 : K (x + d) = 0 := hsupp' _ (Or.inr (by linarith))
      have h3 : K ((x - d) - 90 * h) = 0 := hsupp' _ (Or.inr (by linarith))
      have h4 : K ((x + d) - 90 * h) = 0 := hsupp' _ (Or.inr (by linarith))
      exact ⟨by unfold aimedPacket; rw [h1, h3, hKpm]; ring, by unfold aimedPacket; rw [h2, h4, hKpp]; ring⟩
  refine ⟨⟨by dsimp only [h]; ring, by dsimp only [h]; ring, by dsimp only [h]; ring, by dsimp only [h]; ring⟩,
    hvan, fun d x hd1 hd2 hx hne => ?_⟩
  rcases le_or_gt x (18 * h) with hle18 | hgt18
  · exact Or.inl hle18
  · rcases le_or_gt (72 * h) x with hge72 | hlt72
    · rcases le_or_gt x (108 * h) with hle108 | hgt108
      · exact Or.inr ⟨hge72, hle108⟩
      · have hz := hvan d x hd1 hd2 hx (Or.inr hgt108); exact False.elim (hne.elim (fun h1 => h1 hz.1) (fun h2 => h2 hz.2))
    · have hz := hvan d x hd1 hd2 hx (Or.inl ⟨hgt18, hlt72⟩); exact False.elim (hne.elim (fun h1 => h1 hz.1) (fun h2 => h2 hz.2))
/-- **9. Primary Two-Channel Metric Allocation & Complement Conservation (`WEIL.md` §1–§2):** -/
theorem primary_metric_sum_and_complement_conservation (cζ cχ lift G Aζ Aχ Rζ Rχ : ℚ) :
    let Dplusζ := cζ * G + Aζ; let Dplusχ := cχ * G + Aχ
    let D0ζ := (cζ + lift / 2) * G + Aζ; let D0χ := (cχ + lift / 2) * G + Aχ
    let Wζ := Dplusζ + Rζ; let Wχ := Dplusχ + Rχ
    D0ζ + D0χ = (cζ + cχ + lift) * G + Aζ + Aχ ∧ Wζ + Wχ = (Dplusζ + Dplusχ) + (Rζ + Rχ) ∧
    (2 * D0ζ - Wζ) + (2 * D0χ - Wχ) = 2 * (D0ζ + D0χ) - (Wζ + Wχ) ∧
    (Wζ + (2 * D0ζ - Wζ) = 2 * D0ζ ∧ Wχ + (2 * D0χ - Wχ) = 2 * D0χ) := by
  dsimp only; exact ⟨by ring, by ring, by ring, ⟨by ring, by ring⟩⟩

-- SECTION 3: PURE-`ℚ` CERTIFIED CONSTANTS (`D ∈ {163, 427, 643, 1007}` & `12/12` `W - P_pair`) & `#414` `ERH-GUARD-10`
/-- Exact dyadic-`2^24` rational scaling `n / 2^24` matching the archived Saito v13 Weil receipt. -/
def dyadic24 (n : ℚ) : ℚ := n / (2 ^ 24 : ℚ)
/-- The four certified imaginary quadratic conductors `D ∈ {163, 427, 643, 1007}`. -/
inductive ConductorIdx : Type where | d163 | d427 | d643 | d1007
/-- The three certified zero-pair scales `c ∈ {1/4, 1/2, 1}` in `β = 1 - c / log D`. -/
inductive PairScaleIdx : Type where | cQuarter | cHalf | cOne
/-- Pure exact-`ℚ`/`ℕ` dyadic-`2^24` enclosure record for one aimed `15`-shift cubic-shell conductor chart. -/
structure ConductorWeilCert where
  D : ℕ
  shellPrimes : ℕ
  higherPowers : ℕ
  singleCopyLo24 : ℚ
  scalarLo24 : ℚ
  scalarHi24 : ℚ
  blockLo24 : ℚ
  blockHi24 : ℚ
  equalMetricLo24 : ℚ
  equalMetricHi24 : ℚ
/-- Exact certified `2^24`-scaled enclosure table for `D ∈ {163, 427, 643, 1007}` (`WEIL.md` & `receipt.json`). -/
def conductorCert : ConductorIdx → ConductorWeilCert
  | .d163  => ⟨163,  301925,   334,  6170199, 1984131, 1984134, 2725, 2740, 1323, 1332⟩
  | .d427  => ⟨427,  4534994,  1133, 6671916, 3123045, 3123049, 743,  817,  311,  343⟩
  | .d643  => ⟨643,  14462862, 1932, 6139196, 3062571, 3062573, 764,  904,  304,  361⟩
  | .d1007 => ⟨1007, 51788185, 3479, 6351017, 2176325, 2176327, 502,  663,  -2761274, -2761271⟩
/-- Exact `2^24`-scaled lower endpoints for the `12/12` aimed common-vector Dedekind `W - P_pair` margins. -/
def dedekindWMinusPairLo24 : ConductorIdx → PairScaleIdx → ℚ
  | .d163,  s => match s with | .cQuarter => 1956671 | .cHalf => 1930769 | .cOne => 1935298
  | .d427,  s => match s with | .cQuarter => 3059431 | .cHalf => 2972823 | .cOne => 2986321
  | .d643,  s => match s with | .cQuarter => 3045746 | .cHalf => 3010815 | .cOne => 3017430
  | .d1007, s => match s with | .cQuarter => 2170404 | .cHalf => 2154371 | .cOne => 2157623
/-- Exact `2^24`-scaled lower endpoints for the `12/12` aimed quadratic-channel `W - P_pair` margins. -/
def quadWMinusPairLo24 : ConductorIdx → PairScaleIdx → ℚ
  | .d163,  s => match s with | .cQuarter => 2537106 | .cHalf => 2499382 | .cOne => 2505968
  | .d427,  s => match s with | .cQuarter => 3027310 | .cHalf => 3027377 | .cOne => 3027307
  | .d643,  s => match s with | .cQuarter => 2886199 | .cHalf => 2849022 | .cOne => 2855328
  | .d1007, s => match s with | .cQuarter => 2793084 | .cHalf => 2762273 | .cOne => 2768518
/-- **10. Weighted Rayleigh Convex-Hull Enclosure:** pooled quotient lies inside `[min, max]`, strictly if quotients differ. -/
theorem weighted_rayleigh_convex_hull (w₁ w₂ d₁ d₂ : ℚ) (hd1 : 0 < d₁) (hd2 : 0 < d₂) :
    (min (w₁ / d₁) (w₂ / d₂) ≤ (w₁ + w₂) / (d₁ + d₂) ∧ (w₁ + w₂) / (d₁ + d₂) ≤ max (w₁ / d₁) (w₂ / d₂)) ∧
    (w₁ / d₁ ≠ w₂ / d₂ →
      min (w₁ / d₁) (w₂ / d₂) < (w₁ + w₂) / (d₁ + d₂) ∧ (w₁ + w₂) / (d₁ + d₂) < max (w₁ / d₁) (w₂ / d₂)) := by
  have hd12 : 0 < d₁ + d₂ := by linarith
  have hw1 : (w₁ / d₁) * d₁ = w₁ := div_mul_cancel₀ w₁ (ne_of_gt hd1)
  have hw2 : (w₂ / d₂) * d₂ = w₂ := div_mul_cancel₀ w₂ (ne_of_gt hd2)
  refine ⟨⟨(le_div_iff₀ hd12).mpr ?_, (div_le_iff₀ hd12).mpr ?_⟩, fun hne => ?_⟩
  · rw [mul_add]; linarith [hw1, hw2, mul_le_mul_of_nonneg_right (min_le_left (w₁ / d₁) (w₂ / d₂)) (le_of_lt hd1),
      mul_le_mul_of_nonneg_right (min_le_right (w₁ / d₁) (w₂ / d₂)) (le_of_lt hd2)]
  · rw [mul_add]; linarith [hw1, hw2, mul_le_mul_of_nonneg_right (le_max_left (w₁ / d₁) (w₂ / d₂)) (le_of_lt hd1),
      mul_le_mul_of_nonneg_right (le_max_right (w₁ / d₁) (w₂ / d₂)) (le_of_lt hd2)]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      refine ⟨(lt_div_iff₀ hd12).mpr (by rw [mul_add]; linarith [hw1, hw2, mul_lt_mul_of_pos_right hlt hd2]),
        (div_lt_iff₀ hd12).mpr (by rw [mul_add]; linarith [hw1, hw2, mul_lt_mul_of_pos_right hlt hd1])⟩
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      refine ⟨(lt_div_iff₀ hd12).mpr (by rw [mul_add]; linarith [hw1, hw2, mul_lt_mul_of_pos_right hgt hd1]),
        (div_lt_iff₀ hd12).mpr (by rw [mul_add]; linarith [hw1, hw2, mul_lt_mul_of_pos_right hgt hd2])⟩

/-- **11. `#414` `ERH-GUARD-10` — Two-Channel Domain Monotonicity & Equal-Metric Scaling Mismatch:**
    Extending `(v, v)` to independent `(v_ζ, v_χ)` strictly cannot raise the worst lower or upper Rayleigh quotient;
    equal-metric `D_0 / 2` satisfies `2*D_eq - W_χ = (2*D_χ - W_χ) - (D_χ - D_ζ)`, turning negative when `D_ζ + D_χ < W_χ`
    and failing at `D = 1,007` in `[-2761274/2^24, -2761271/2^24] ⊂ (-0.1645848, -0.1645845)` (`≈ -0.1646`). -/
theorem erh_guard_10_two_channel_domain_monotonicity_and_equal_metric_mismatch :
    (∀ {V : Type} (Wζ Wχ Dζ Dχ : V → ℚ) (α : ℚ),
      ((∀ vζ vχ, α * (Dζ vζ + Dχ vχ) ≤ Wζ vζ + Wχ vχ) → ∀ v, α * (Dζ v + Dχ v) ≤ Wζ v + Wχ v) ∧
      ((∀ vζ vχ, α * (Dζ vζ + Dχ vχ) ≤ (2 * Dζ vζ - Wζ vζ) + (2 * Dχ vχ - Wχ vχ)) →
        ∀ v, α * (Dζ v + Dχ v) ≤ 2 * (Dζ v + Dχ v) - (Wζ v + Wχ v))) ∧
    (∀ {V : Type} (z0 : V) (Wζ Wχ Dζ Dχ : V → ℚ) (α : ℚ),
      Wζ z0 = 0 → Wχ z0 = 0 → Dζ z0 = 0 → Dχ z0 = 0 →
      ((∀ vζ vχ, α * (Dζ vζ + Dχ vχ) ≤ Wζ vζ + Wχ vχ) ↔ ((∀ vζ, α * Dζ vζ ≤ Wζ vζ) ∧ (∀ vχ, α * Dχ vχ ≤ Wχ vχ))) ∧
      ((∀ vζ vχ, α * (Dζ vζ + Dχ vχ) ≤ (2 * Dζ vζ - Wζ vζ) + (2 * Dχ vχ - Wχ vχ)) ↔
        ((∀ vζ, α * Dζ vζ ≤ 2 * Dζ vζ - Wζ vζ) ∧ (∀ vχ, α * Dχ vχ ≤ 2 * Dχ vχ - Wχ vχ)))) ∧
    (∀ (wζ wχ dζ dχ : ℚ), 0 < dζ → 0 < dχ →
      min (wζ / dζ) (wχ / dχ) ≤ (wζ + wχ) / (dζ + dχ) ∧
      min ((2 * dζ - wζ) / dζ) ((2 * dχ - wχ) / dχ) ≤ (2 * (dζ + dχ) - (wζ + wχ)) / (dζ + dχ)) ∧
    (∀ (Dζ Dχ Wχ : ℚ), let Deq := (Dζ + Dχ) / 2
      (2 * Deq - Wχ = (2 * Dχ - Wχ) - (Dχ - Dζ)) ∧
      (0 < Dζ → Dζ < Dχ → Wχ < 2 * Dχ → Dζ + Dχ < Wχ →
        0 < (2 * Dχ - Wχ) / Dχ ∧ (2 * Deq - Wχ) / Deq < 0 ∧
        (2 * Deq - Wχ) / Deq = 2 * ((1 + Dζ / Dχ) - Wχ / Dχ) / (1 + Dζ / Dχ))) ∧
    (((-1645848 : ℚ) / 10 ^ 7 < dyadic24 (-2761274) ∧ dyadic24 (-2761274) < dyadic24 (-2761271) ∧
      dyadic24 (-2761271) < (-1645845 : ℚ) / 10 ^ 7 ∧ dyadic24 (-2761271) < 0 ∧
      (57713 : ℚ) / 10 ^ 5 < dyadic24 9682761) ∧
     (let Dζ : ℚ := 3147; let Dχ : ℚ := 10000; let Wχ : ℚ := 14229; let Deq := (Dζ + Dχ) / 2
      0 < Dζ ∧ Dζ < Dχ ∧ 0 < Wχ ∧ Wχ < 2 * Dχ ∧
      (577 : ℚ) / 1000 < (2 * Dχ - Wχ) / Dχ ∧ (2 * Deq - Wχ) / Deq < (-1646 : ℚ) / 10000)) := by
  refine ⟨fun Wζ Wχ Dζ Dχ α => ?_, fun z0 Wζ Wχ Dζ Dχ α hWz hWc hDz hDc => ?_,
    fun wζ wχ dζ dχ hdζ hdχ => ?_, fun Dζ Dχ Wχ => ?_, ?_⟩
  · refine ⟨fun h v => restrict_common (fun x y => Wζ x + Wχ y) (fun x y => Dζ x + Dχ y) α h v,
      fun h v => by have hv := h v v; linarith⟩
  · refine ⟨⟨fun h => ⟨fun vζ => by have h1 := h vζ z0; rw [hWc, hDc, add_zero, add_zero] at h1; exact h1,
        fun vχ => by have h2 := h z0 vχ; rw [hWz, hDz, zero_add, zero_add] at h2; exact h2⟩,
      fun ⟨h1, h2⟩ vζ vχ => by rw [mul_add]; linarith [h1 vζ, h2 vχ]⟩,
      ⟨fun h => ⟨fun vζ => by have h1 := h vζ z0; rw [hWc, hDc, add_zero] at h1; linarith,
        fun vχ => by have h2 := h z0 vχ; rw [hWz, hDz, zero_add] at h2; linarith⟩,
      fun ⟨h1, h2⟩ vζ vχ => by rw [mul_add]; linarith [h1 vζ, h2 vχ]⟩⟩
  · have hlo := (weighted_rayleigh_convex_hull wζ wχ dζ dχ hdζ hdχ).1.1
    have hup := (weighted_rayleigh_convex_hull (2 * dζ - wζ) (2 * dχ - wχ) dζ dχ hdζ hdχ).1.1
    rw [show (2 * dζ - wζ) + (2 * dχ - wχ) = 2 * (dζ + dχ) - (wζ + wχ) by ring] at hup; exact ⟨hlo, hup⟩
  · dsimp only; refine ⟨by ring, fun hDζ hlt hWup hWlo => ?_⟩
    have hDχ : 0 < Dχ := lt_trans hDζ hlt; have hDeq : 0 < (Dζ + Dχ) / 2 := by linarith
    have h1p : 0 < 1 + Dζ / Dχ := by have := div_pos hDζ hDχ; linarith
    refine ⟨div_pos (by linarith) hDχ, (div_lt_iff₀ hDeq).mpr (by rw [zero_mul]; linarith), ?_⟩
    rw [div_eq_div_iff (ne_of_gt hDeq) (ne_of_gt h1p)]; field_simp [ne_of_gt hDχ]; ring
  · refine ⟨by dsimp only [dyadic24]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      by dsimp only; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- **12. Certified `4/4` Primary Scalar & Two-Channel Margins + Strict Block Loss (`D ∈ {163, 427, 643, 1007}`):** -/
theorem certified_four_conductor_primary_margins_and_strict_block_loss :
    (∀ d : ConductorIdx,
      (3659 : ℚ) / 10 ^ 4 < dyadic24 (conductorCert d).singleCopyLo24 ∧
      0 < dyadic24 (conductorCert d).blockLo24 ∧ dyadic24 (conductorCert d).blockLo24 < dyadic24 (conductorCert d).blockHi24 ∧
      dyadic24 (conductorCert d).blockHi24 < dyadic24 (conductorCert d).scalarLo24 ∧
      dyadic24 (conductorCert d).scalarLo24 < dyadic24 (conductorCert d).scalarHi24) ∧
    ((1182634 : ℚ) / 10 ^ 7 < dyadic24 (conductorCert .d163).scalarLo24 ∧ dyadic24 (conductorCert .d163).scalarHi24 < (1182637 : ℚ) / 10 ^ 7 ∧
      (1624 : ℚ) / 10 ^ 7 < dyadic24 (conductorCert .d163).blockLo24 ∧ dyadic24 (conductorCert .d163).blockHi24 < (1634 : ℚ) / 10 ^ 7) ∧
    ((1861479 : ℚ) / 10 ^ 7 < dyadic24 (conductorCert .d427).scalarLo24 ∧ dyadic24 (conductorCert .d427).scalarHi24 < (1861483 : ℚ) / 10 ^ 7 ∧
      (442 : ℚ) / 10 ^ 7 < dyadic24 (conductorCert .d427).blockLo24 ∧ dyadic24 (conductorCert .d427).blockHi24 < (487 : ℚ) / 10 ^ 7) ∧
    ((1825434 : ℚ) / 10 ^ 7 < dyadic24 (conductorCert .d643).scalarLo24 ∧ dyadic24 (conductorCert .d643).scalarHi24 < (1825436 : ℚ) / 10 ^ 7 ∧
      (455 : ℚ) / 10 ^ 7 < dyadic24 (conductorCert .d643).blockLo24 ∧ dyadic24 (conductorCert .d643).blockHi24 < (539 : ℚ) / 10 ^ 7) ∧
    ((1297190 : ℚ) / 10 ^ 7 < dyadic24 (conductorCert .d1007).scalarLo24 ∧ dyadic24 (conductorCert .d1007).scalarHi24 < (1297193 : ℚ) / 10 ^ 7 ∧
      (299 : ℚ) / 10 ^ 7 < dyadic24 (conductorCert .d1007).blockLo24 ∧ dyadic24 (conductorCert .d1007).blockHi24 < (396 : ℚ) / 10 ^ 7) := by
  refine ⟨fun d => ?_, ?_, ?_, ?_, ?_⟩
  · cases d <;> dsimp only [conductorCert, dyadic24] <;> exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  all_goals (dsimp only [conductorCert, dyadic24]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)

/-- **13. Certified `12/12` Aimed `W - P_pair` Positivity (`WEIL.md` §3):**
    All `12/12` Dedekind margins exceed `1150827 / 10^7` (min `1930769 / 2^24 ≈ 0.1150828`, rounding to `0.1151`;
    all `11` remaining pairs `> 1151 / 10^4`) and all `12/12` quadratic margins exceed `1489747 / 10^7`. -/
theorem certified_twelve_pair_w_minus_pair_positivity :
    (∀ (d : ConductorIdx) (s : PairScaleIdx),
      (1150827 : ℚ) / 10 ^ 7 < dyadic24 (dedekindWMinusPairLo24 d s) ∧
      (1489747 : ℚ) / 10 ^ 7 < dyadic24 (quadWMinusPairLo24 d s)) ∧
    ((1150827 : ℚ) / 10 ^ 7 < dyadic24 (dedekindWMinusPairLo24 .d163 .cHalf) ∧
      dyadic24 (dedekindWMinusPairLo24 .d163 .cHalf) < (1150829 : ℚ) / 10 ^ 7) ∧
    (∀ (d : ConductorIdx) (s : PairScaleIdx), (d = .d163 → s ≠ .cHalf) →
      (1151 : ℚ) / 10 ^ 4 < dyadic24 (dedekindWMinusPairLo24 d s)) := by
  refine ⟨fun d s => ?_, by dsimp only [dedekindWMinusPairLo24, dyadic24]; exact ⟨by norm_num, by norm_num⟩, fun d s hne => ?_⟩
  · cases d <;> cases s <;> dsimp only [dedekindWMinusPairLo24, quadWMinusPairLo24, dyadic24] <;> exact ⟨by norm_num, by norm_num⟩
  · cases d
    · cases s
      · dsimp only [dedekindWMinusPairLo24, dyadic24]; norm_num
      · exact False.elim (hne rfl rfl)
      · dsimp only [dedekindWMinusPairLo24, dyadic24]; norm_num
    all_goals (cases s <;> dsimp only [dedekindWMinusPairLo24, dyadic24] <;> norm_num)

-- SECTION 4: COMPACT MASTER CONFORMANCE BUNDLE (`def`, NOT `abbrev`)
/-- Compact `30-M3a` master conformance bundle (`def`, not `abbrev`, for `.olean` budget). -/
def CubicShellReaimedWeilBundle : Prop :=
  (∀ a b c : ℚ, 0 < a → 0 < c - b ^ 2 / a → ∀ x y : ℚ, x ≠ 0 ∨ y ≠ 0 → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ∧
  (∀ z l x y : ℚ, (z + l) * (x ^ 2 + y ^ 2) + 2 * (z - l) * x * y = z * (x + y) ^ 2 + l * (x - y) ^ 2 ∧
    ((z + l) / 2) * ((z + l) / 2) - ((z - l) / 2) ^ 2 = z * l) ∧
  (∀ r : ℚ, ((90 : ℚ) - 14 - 4) * r = 72 * r ∧ ((90 : ℚ) + 14 + 4) * r = 108 * r) ∧
  (∀ (K : ℚ → ℚ) (L : ℚ), 0 < L → (∀ u, u < -(4 * (L / 36)) ∨ 4 * (L / 36) < u → K u = 0) →
    aimedPacket K (L / 36) 0 = 2 * K 0 ∧
    (∀ d x : ℚ, -(14 * (L / 36)) ≤ d → d ≤ 14 * (L / 36) → 0 ≤ x →
      (aimedPacket K (L / 36) (x - d) ≠ 0 ∨ aimedPacket K (L / 36) (x + d) ≠ 0) →
      x ≤ 18 * (L / 36) ∨ (72 * (L / 36) ≤ x ∧ x ≤ 108 * (L / 36)))) ∧
  (∀ {V : Type} (Wζ Wχ Dζ Dχ : V → ℚ) (α : ℚ),
    ((∀ vζ vχ, α * (Dζ vζ + Dχ vχ) ≤ Wζ vζ + Wχ vχ) → ∀ v, α * (Dζ v + Dχ v) ≤ Wζ v + Wχ v) ∧
    ((∀ vζ vχ, α * (Dζ vζ + Dχ vχ) ≤ (2 * Dζ vζ - Wζ vζ) + (2 * Dχ vχ - Wχ vχ)) →
      ∀ v, α * (Dζ v + Dχ v) ≤ 2 * (Dζ v + Dχ v) - (Wζ v + Wχ v))) ∧
  ((-1645848 : ℚ) / 10 ^ 7 < dyadic24 (-2761274) ∧ dyadic24 (-2761271) < (-1645845 : ℚ) / 10 ^ 7 ∧
    dyadic24 (-2761271) < 0) ∧
  (∀ d : ConductorIdx, 0 < dyadic24 (conductorCert d).blockLo24 ∧
    dyadic24 (conductorCert d).blockHi24 < dyadic24 (conductorCert d).scalarLo24) ∧
  (∀ (d : ConductorIdx) (s : PairScaleIdx),
    (1150827 : ℚ) / 10 ^ 7 < dyadic24 (dedekindWMinusPairLo24 d s) ∧
    (1489747 : ℚ) / 10 ^ 7 < dyadic24 (quadWMinusPairLo24 d s))

/-- **14. Master Summary Theorem (`30-M3a`):** unconditional pure-`ℚ` proof of `CubicShellReaimedWeilBundle`. -/
theorem cubic_shell_reaimed_weil_bundle : CubicShellReaimedWeilBundle :=
  ⟨positive_pivot,
   fun z l x y => ⟨character_deck_identity z l x y, (two_sheet_block_deck_and_schur_det z l x y).2.1⟩,
   centered_support,
   fun K L hL hsupp =>
     ⟨((aimedPacket_autocorr_expansion_even_and_origin K (L / 36) 0).2.2 (by linarith) hsupp).1,
      (aimedPacket_cubic_shell_support K L hL hsupp).2.2⟩,
   erh_guard_10_two_channel_domain_monotonicity_and_equal_metric_mismatch.1,
   (let h := erh_guard_10_two_channel_domain_monotonicity_and_equal_metric_mismatch.2.2.2.2.1; ⟨h.1, h.2.2.1, h.2.2.2.1⟩),
   fun d => (let h := certified_four_conductor_primary_margins_and_strict_block_loss.1 d; ⟨h.2.1, h.2.2.2.1⟩),
   certified_twelve_pair_w_minus_pair_positivity.1⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.CubicShellReaimedKernelAndBlockWeilBridge
