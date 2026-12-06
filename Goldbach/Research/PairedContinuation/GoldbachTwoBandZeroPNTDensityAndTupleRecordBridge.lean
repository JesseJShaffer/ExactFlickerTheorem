module

public import Goldbach.Research.PairedContinuation.SaitoV5ExactQTransportDensityAndGuardrailsBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachTwoBandZeroPNTDensityAndTupleRecordBridge

open scoped BigOperators
open SaitoV5ExactQTransportDensityAndGuardrailsBridge
  (saitoDensityE saitoDensityH saitoDensityW saitoDensityMu saitoDensityC)

@[expose] public section

/-!
# `28-M3b` — Goldbach Two-Band Zero-PNT Density & Tuple-Record Bridge (`0` Continuous Imports)
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`, log-free, zero PNT): (1) arbitrary `r ≥ 2` pure-`ℚ`
Holder core & Run 38 `V3.3-GB-02` short-block records (`h = 1/150, r = 13 → > 189/5000`; bare `h = 1/140,
r = 11 → > 3/50`; `19#` `> 16189/10^6`; all-`h` bisection `e_crit ∈ (58/1000, 59/1000)`);
(2) Saito `v9/v10` Jordan `e_b ≤ 82302627/400000000000`, forward `(7X/6, 2X]` orientation (`d = 5/6 = 1 - h`),
exact IBP cancellation (`m`), Brun-Titchmarsh (`s`), Selberg `16 Z` dual & Euler-tail kink premium (`> 83171/10^6`,
lifted `> 83176073/10^9` at `z_0 = 52700/40000`, grid `80,000`; `r = 12` `> 119447/10^6` rep / `> 63970/10^6` rich);
(3) honest guardrails `GB-GUARD-PIN-01` & `GB-GUARD-PIN-02` plus `GoldbachTwoBandZeroPNTDensityBundle`.
-/

-- SECTION 1: ARBITRARY `r ≥ 2` PURE-`ℚ` HOLDER CORE & RUN 38 `V3.3-GB-02` OPTIMIZATION

/-- Short-block IBP mean envelope, richness floor, and Run 38 `W2` audited Euler upper bounds (`H = 20,001 / 5,001`). -/
def shortBlockIbpMean (e h : ℚ) : ℚ := ((1 + e) * (1 - 2 * h) * (2 * h - e) - 8 * e * h * (1 - e)) / h
def shortBlockRichTau (h : ℚ) : ℚ := (7 / 10 : ℚ) * (1 + h)
def r38EulerCap20001 : ℚ := 1650412153108728246673 / 156250000000000000000
def r38EulerJ13_20001 : ℚ := 1188839548659373320660155062431 / 9994000000000000000000000
def r38EulerJ11_20001 : ℚ := 1242967214864490848524754952723 / 99950000000000000000000000
def r38EulerJ17_5001 : ℚ := 674773317738946721128725776044953 / 49840000000000000000000000
def r38EulerJ26_5001 : ℚ := 58227073932881255166132896699709868437 / 49750000000000000000000000

private theorem pow_tangent_le : ∀ (n : ℕ) (x m : ℚ), 0 ≤ x → 0 ≤ m → m ^ (n + 1) + ((n + 1 : ℕ) : ℚ) * m ^ n * (x - m) ≤ x ^ (n + 1)
  | 0, _, _, _, _ => by simp
  | n + 1, x, m, hx, hm => by
      have hmul := mul_le_mul_of_nonneg_left (pow_tangent_le n x m hx hm) hx
      have hsq : 0 ≤ ((n + 1 : ℕ) : ℚ) * m ^ n * (x - m) ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hm n)) (sq_nonneg _)
      have hdiff : x * (m ^ (n + 1) + ((n + 1 : ℕ) : ℚ) * m ^ n * (x - m)) - (m ^ (n + 2) + ((n + 2 : ℕ) : ℚ) * m ^ (n + 1) * (x - m)) = ((n + 1 : ℕ) : ℚ) * m ^ n * (x - m) ^ 2 := by push_cast; ring
      have hpow : x * x ^ (n + 1) = x ^ (n + 2) := by ring
      linarith

private theorem pow_convex_le (n : ℕ) {a b t : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * a + (1 - t) * b) ^ (n + 1) ≤ t * a ^ (n + 1) + (1 - t) * b ^ (n + 1) := by
  set m := t * a + (1 - t) * b; have hm : 0 ≤ m := add_nonneg (mul_nonneg ht0 ha) (mul_nonneg (sub_nonneg.mpr ht1) hb)
  have h1 := mul_le_mul_of_nonneg_left (pow_tangent_le n a m ha hm) ht0; have h2 := mul_le_mul_of_nonneg_left (pow_tangent_le n b m hb hm) (sub_nonneg.mpr ht1)
  have hsum : t * (m ^ (n + 1) + ((n + 1 : ℕ) : ℚ) * m ^ n * (a - m)) + (1 - t) * (m ^ (n + 1) + ((n + 1 : ℕ) : ℚ) * m ^ n * (b - m)) = m ^ (n + 1) := by dsimp only [m]; ring
  linarith

/-- **1. General Pure-`ℚ` Arbitrary `r`-th Power (`r ≥ 2`) Holder Density Lower Bound (`0` Roots):** -/
theorem pureRat_rth_power_holder_density_lower (r : ℕ) (hr : 2 ≤ r) {μ τ C Jr F δ : ℚ}
    (hτ : 0 ≤ τ) (hC : 0 < C) (hJ : 0 < Jr) (hF0 : 0 ≤ F) (hpos : τ * (1 - F) < μ)
    (hmono : ((r : ℚ) * τ) ^ r * F ≤ (((r - 1 : ℕ) : ℚ) * C) ^ r * Jr)
    (hcert : C ^ r * Jr * F ^ (r - 1) < (μ - τ * (1 - F)) ^ r)
    (hδ0 : 0 ≤ δ) (hholder : (μ - τ * (1 - δ)) ^ r ≤ C ^ r * Jr * δ ^ (r - 1)) : F < δ := by
  rcases r with _ | n; · linarith
  have hn : 1 ≤ n := by linarith
  change (((n + 1 : ℕ) : ℚ) * τ) ^ (n + 1) * F ≤ ((n : ℚ) * C) ^ (n + 1) * Jr at hmono
  change C ^ (n + 1) * Jr * F ^ n < (μ - τ * (1 - F)) ^ (n + 1) at hcert
  change (μ - τ * (1 - δ)) ^ (n + 1) ≤ C ^ (n + 1) * Jr * δ ^ n at hholder
  set N : ℚ := (n : ℚ); set M : ℚ := ((n + 1 : ℕ) : ℚ); set K : ℚ := C ^ (n + 1) * Jr
  have hNpos : 0 < N := Nat.cast_pos.mpr hn; have hMpos : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hMN : M = N + 1 := by dsimp only [M, N]; push_cast; ring
  have hK : 0 < K := mul_pos (pow_pos hC (n + 1)) hJ
  have hτμ : τ < μ := by
    rcases eq_or_lt_of_le hF0 with rfl | hFp; · linarith
    have hlt : (M * τ * F) ^ (n + 1) < (N * (μ - τ * (1 - F))) ^ (n + 1) := calc
      (M * τ * F) ^ (n + 1) = ((M * τ) ^ (n + 1) * F) * F ^ n := by rw [mul_pow, pow_succ' F n, mul_assoc]
      _ ≤ ((N * C) ^ (n + 1) * Jr) * F ^ n := mul_le_mul_of_nonneg_right hmono (pow_nonneg hF0 n)
      _ = N ^ (n + 1) * (K * F ^ n) := by dsimp only [K]; rw [mul_pow, mul_assoc, mul_assoc, ← mul_assoc (C ^ (n + 1))]
      _ < N ^ (n + 1) * (μ - τ * (1 - F)) ^ (n + 1) := mul_lt_mul_of_pos_left hcert (pow_pos hNpos (n + 1))
      _ = (N * (μ - τ * (1 - F))) ^ (n + 1) := (mul_pow _ _ _).symm
    have hlin : M * τ * F < N * (μ - τ * (1 - F)) := by
      by_contra hge; exact not_le_of_gt hlt (pow_le_pow_left₀ (mul_nonneg hNpos.le (by linarith)) (le_of_not_gt hge) (n + 1))
    exact lt_of_mul_lt_mul_left (by nlinarith [mul_nonneg hτ hF0, hMN] : N * τ < N * μ) hNpos.le
  by_contra hle; have hδF : δ ≤ F := le_of_not_gt hle
  set A : ℚ := μ - τ * (1 - δ); have hA : 0 < A := by nlinarith
  have hδp : 0 < δ := lt_of_le_of_ne hδ0 fun h0 => by
    subst h0; rw [zero_pow (Nat.ne_of_gt hn), mul_zero] at hholder; linarith [pow_pos hA (n + 1)]
  rcases eq_or_lt_of_le hδF with rfl | hδltF; · linarith
  have hFp : 0 < F := lt_trans hδp hδltF; set s : ℚ := (F - δ) / F
  have hs0 : 0 < s := div_pos (sub_pos.mpr hδltF) hFp; have hs1 : s < 1 := (div_lt_one hFp).mpr (by linarith)
  set t : ℚ := 1 - (N / M) * s; have hNMlt : N / M < 1 := (div_lt_one hMpos).mpr (by linarith [hMN])
  have ht0 : 0 < t := by dsimp only [t]; nlinarith [div_pos hNpos hMpos]
  have ht1 : t < 1 := by dsimp only [t]; nlinarith [div_pos hNpos hMpos]
  have h1t : 1 - t = (N / M) * s := by dsimp only [t]; ring
  have hFδ : F - δ = s * F := by dsimp only [s]; exact (div_mul_cancel₀ _ (ne_of_gt hFp)).symm
  have hδeq : δ = (1 - s) * F := by linarith [hFδ]
  have hconv : (μ - τ * (1 - F)) ^ (n + 1) ≤ t * (A / t) ^ (n + 1) + (1 - t) * (τ * (F - δ) / (1 - t)) ^ (n + 1) := by
    have hcv := pow_convex_le n (a := A / t) (b := τ * (F - δ) / (1 - t)) (div_nonneg hA.le ht0.le)
      (div_nonneg (mul_nonneg hτ (sub_nonneg.mpr hδF)) (sub_nonneg.mpr ht1.le)) ht0.le ht1.le
    have hmix : t * (A / t) + (1 - t) * (τ * (F - δ) / (1 - t)) = μ - τ * (1 - F) := by
      rw [mul_div_cancel₀ _ (ne_of_gt ht0), mul_div_cancel₀ _ (ne_of_gt (sub_pos.mpr ht1))]; dsimp only [A]; ring
    simpa only [hmix] using hcv
  have hterm1_eq : t * (A / t) ^ (n + 1) = A ^ (n + 1) / t ^ n := by rw [div_pow, pow_succ' t n, ← mul_div_assoc, mul_div_mul_left _ _ (ne_of_gt ht0)]
  have hterm2_eq : (1 - t) * (τ * (F - δ) / (1 - t)) ^ (n + 1) = ((M * τ) ^ (n + 1) * F) * (F ^ n * s / (M * N ^ n)) := by
    rw [div_pow, pow_succ' (1 - t) n, ← mul_div_assoc, mul_div_mul_left _ _ (ne_of_gt (sub_pos.mpr ht1)),
      hFδ, h1t, mul_pow, mul_pow, mul_pow, mul_pow, pow_succ' s n, pow_succ' F n, pow_succ' M n, div_pow N M n]
    field_simp [pow_ne_zero n (ne_of_gt hNpos), pow_ne_zero n (ne_of_gt hMpos), pow_ne_zero n (ne_of_gt hs0), ne_of_gt hMpos]
  have hbern : (1 - s) ^ n ≤ t ^ (n + 1) := by
    have htan := pow_tangent_le n t (1 - s) ht0.le (by linarith)
    have htu : M * (t - (1 - s)) = s := by dsimp only [t]; field_simp [ne_of_gt hMpos]; rw [hMN]; ring
    have hid : (1 - s) ^ (n + 1) + M * (1 - s) ^ n * (t - (1 - s)) = (1 - s) ^ n := by
      rw [pow_succ' (1 - s) n, show M * (1 - s) ^ n * (t - (1 - s)) = (1 - s) ^ n * (M * (t - (1 - s))) by ring, htu]; ring
    linarith only [htan, hid]
  have hδn : δ ^ n ≤ t ^ (n + 1) * F ^ n := by rw [hδeq, mul_pow]; exact mul_le_mul_of_nonneg_right hbern (pow_nonneg hF0 n)
  have hbd1 : A ^ (n + 1) / t ^ n ≤ K * F ^ n * t := by
    have h1 := div_le_div_of_nonneg_right hholder (pow_nonneg ht0.le n)
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδn hK.le) (pow_nonneg ht0.le n)
    have h3 : K * (t ^ (n + 1) * F ^ n) / t ^ n = K * F ^ n * t := by rw [pow_succ' t n]; field_simp [pow_ne_zero n (ne_of_gt ht0)]
    linarith only [h1, h2, h3]
  have hbd2 : ((M * τ) ^ (n + 1) * F) * (F ^ n * s / (M * N ^ n)) ≤ K * F ^ n * (1 - t) := by
    have h1 := mul_le_mul_of_nonneg_right hmono (div_nonneg (mul_nonneg (pow_nonneg hF0 n) hs0.le) (mul_nonneg hMpos.le (pow_nonneg hNpos.le n)))
    have h2 : ((N * C) ^ (n + 1) * Jr) * (F ^ n * s / (M * N ^ n)) = K * F ^ n * (1 - t) := by
      rw [mul_pow, pow_succ' N n, h1t]; dsimp only [K]; field_simp [pow_ne_zero n (ne_of_gt hNpos), ne_of_gt hMpos]
    linarith only [h1, h2]
  have hsum : K * F ^ n * t + K * F ^ n * (1 - t) = K * F ^ n := by ring
  linarith only [hconv, hterm1_eq, hterm2_eq, hbd1, hbd2, hsum, hcert]

private theorem holder_record_from_proxy (r : ℕ) (hr : 2 ≤ r) {μ τ C J F D' C' J' δ : ℚ}
    (hδ0 : 0 ≤ δ) (hhol : (μ - τ * (1 - δ)) ^ r ≤ C ^ r * J * δ ^ (r - 1))
    (hτ : 0 ≤ τ) (hC : 0 < C) (hCC : C ≤ C') (hJ1 : 1 ≤ J) (hJJ : J ≤ J')
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hD0 : 0 < D') (hDle : D' ≤ μ - τ * (1 - F))
    (hlin : (r : ℚ) * τ ≤ ((r - 1 : ℕ) : ℚ) * C) (hout : C' ^ r * J' * F ^ (r - 1) < D' ^ r) : F < δ := by
  have h0 : (0 : ℚ) ≤ (r : ℚ) * τ := mul_nonneg (Nat.cast_nonneg r) hτ
  have hmono : ((r : ℚ) * τ) ^ r * F ≤ (((r - 1 : ℕ) : ℚ) * C) ^ r * J := by
    linarith only [pow_le_pow_left₀ h0 hlin r, mul_le_mul_of_nonneg_left hF1 (pow_nonneg h0 r),
      mul_le_mul_of_nonneg_left hJ1 (pow_nonneg (le_trans h0 hlin) r)]
  have hcert : C ^ r * J * F ^ (r - 1) < (μ - τ * (1 - F)) ^ r :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hC.le hCC r) hJJ (by linarith)
      (pow_nonneg (le_trans hC.le hCC) r)) (pow_nonneg hF0 (r - 1))) (lt_of_lt_of_le hout (pow_le_pow_left₀ hD0.le hDle r))
  exact pureRat_rth_power_holder_density_lower r hr hτ hC (by linarith) hF0 (by linarith) hmono hcert hδ0 hhol

/-- **2. Run 38 `V3.3-GB-02` Short-Block Records (`h = 1/150, r = 13 → > 189/5000`; bare `h = 1/140, r = 11 → > 3/50`):** -/
theorem r38_shortBlock_rich_h150_r13_and_bare_h140_r11_records :
    shortBlockIbpMean saitoDensityE saitoDensityH = saitoDensityMu ∧
    ((189 : ℚ) / 5000 < 37825 / 1000000 ∧ (4511 : ℚ) / 10000 < (37825 - 26066) / 26066 ∧ (3 : ℚ) / 50 < 60428 / 1000000) ∧
    (∀ δ : ℚ, 0 ≤ δ → (shortBlockIbpMean saitoDensityE (1 / 150) - shortBlockRichTau (1 / 150) * (1 - δ)) ^ 13 ≤
      r38EulerCap20001 ^ 13 * r38EulerJ13_20001 * δ ^ 12 → (37825 : ℚ) / 1000000 < δ ∧ (189 : ℚ) / 5000 < δ) ∧
    (∀ δ : ℚ, 0 ≤ δ → (shortBlockIbpMean saitoDensityE (1 / 140)) ^ 11 ≤
      r38EulerCap20001 ^ 11 * r38EulerJ11_20001 * δ ^ 10 → (60428 : ℚ) / 1000000 < δ ∧ (3 : ℚ) / 50 < δ) := by
  have hC0 : (0 : ℚ) < r38EulerCap20001 := by norm_num [r38EulerCap20001]
  have hC_le : r38EulerCap20001 ≤ 105627 / 10000 := by norm_num [r38EulerCap20001]
  refine ⟨by norm_num [shortBlockIbpMean, saitoDensityMu, saitoDensityW, saitoDensityH, saitoDensityE], by norm_num, fun δ hδ0 hhol => ?_, fun δ hδ0 hhol => ?_⟩
  · have hgt : (37825 : ℚ) / 1000000 < δ := holder_record_from_proxy 13 (by norm_num) (D' := 126291 / 100000) (C' := 105627 / 10000) (J' := 118956) hδ0 hhol
      (by norm_num [shortBlockRichTau]) hC0 hC_le (by norm_num [r38EulerJ13_20001]) (by norm_num [r38EulerJ13_20001]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [shortBlockIbpMean, shortBlockRichTau, saitoDensityE]) (by norm_num [shortBlockRichTau, r38EulerCap20001]) (by norm_num)
    exact ⟨hgt, by linarith⟩
  · have hgt : (60428 : ℚ) / 1000000 < δ := holder_record_from_proxy 11 (by norm_num) (μ := shortBlockIbpMean saitoDensityE (1 / 140)) (τ := 0) (D' := 1941125 / 1000000)
      (C' := 105627 / 10000) (J' := 12436) hδ0 (by simpa only [zero_mul, sub_zero] using hhol) (le_refl 0) hC0 hC_le (by norm_num [r38EulerJ11_20001])
      (by norm_num [r38EulerJ11_20001]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [shortBlockIbpMean, saitoDensityE]) (by norm_num [r38EulerCap20001]) (by norm_num)
    exact ⟨hgt, by linarith⟩

/-- **3. Standalone `19#` Chebyshev Norm (`> 16189/10^6 > 16/1000`) & Exact All-`h` Bisection `e_crit ∈ (58/1000, 59/1000)`:** -/
theorem r38_primorial19_chebyshev_and_ecrit_bisection :
    (∀ δ : ℚ, 0 ≤ δ → (shortBlockIbpMean (22 / 1000) (7 / 100) - shortBlockRichTau (7 / 100) * (1 - δ)) ^ 17 ≤ saitoDensityC ^ 17 * r38EulerJ17_5001 * δ ^ 16 → (16189 : ℚ) / 1000000 < δ ∧ (16 : ℚ) / 1000 < δ) ∧
    (shortBlockRichTau (112 / 1000) < shortBlockIbpMean (58 / 1000) (112 / 1000) ∧
      ∀ δ : ℚ, 0 ≤ δ → (shortBlockIbpMean (58 / 1000) (112 / 1000) - shortBlockRichTau (112 / 1000) * (1 - δ)) ^ 26 ≤ saitoDensityC ^ 26 * r38EulerJ26_5001 * δ ^ 25 → (30 : ℚ) / 1000000 < δ ∧ (0 : ℚ) < δ) ∧
    (∀ h : ℚ, 0 < h → shortBlockIbpMean (59 / 1000) h < shortBlockRichTau h ∧ shortBlockIbpMean (59 / 1000) h - shortBlockRichTau h * (1 - 0) < 0) := by
  have hC0 : (0 : ℚ) < saitoDensityC := by norm_num [saitoDensityC]
  refine ⟨fun δ hδ0 hhol => ?_, ⟨by norm_num [shortBlockIbpMean, shortBlockRichTau], fun δ hδ0 hhol => ?_⟩, fun h hh => ?_⟩
  · have hgt : (16189 : ℚ) / 1000000 < δ := holder_record_from_proxy 17 (by norm_num) (D' := 5726 / 10000) (C' := 105629 / 10000) (J' := 13538791) hδ0 hhol
      (by norm_num [shortBlockRichTau]) hC0 (by norm_num [saitoDensityC]) (by norm_num [r38EulerJ17_5001]) (by norm_num [r38EulerJ17_5001])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [shortBlockIbpMean, shortBlockRichTau]) (by norm_num [shortBlockRichTau, saitoDensityC]) (by norm_num)
    exact ⟨hgt, by linarith⟩
  · have hgt : (30 : ℚ) / 1000000 < δ := holder_record_from_proxy 26 (by norm_num) (D' := 1386 / 1000000) (C' := 1057 / 100) (J' := 1180000000000) hδ0 hhol
      (by norm_num [shortBlockRichTau]) hC0 (by norm_num [saitoDensityC]) (by norm_num [r38EulerJ26_5001]) (by norm_num [r38EulerJ26_5001])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [shortBlockIbpMean, shortBlockRichTau]) (by norm_num [shortBlockRichTau, saitoDensityC]) (by norm_num)
    exact ⟨hgt, by linarith⟩
  · have hsq : (2468 : ℚ) / 125 * (h * (shortBlockRichTau h - shortBlockIbpMean (59 / 1000) h)) = ((1234 : ℚ) / 125 * h - 109881 / 100000) ^ 2 + 262414479 / 10000000000 := by
      unfold shortBlockRichTau shortBlockIbpMean; field_simp [ne_of_gt hh]; ring
    have hmul_pos : (0 : ℚ) < h * (shortBlockRichTau h - shortBlockIbpMean (59 / 1000) h) := by linarith [sq_nonneg ((1234 : ℚ) / 125 * h - 109881 / 100000), hsq]
    have hlt : shortBlockIbpMean (59 / 1000) h < shortBlockRichTau h := by nlinarith
    exact ⟨hlt, by linarith⟩

-- SECTION 2: SAITO `v9/v10` JORDAN `e_b`, FORWARD `(7X/6, 2X]` IBP CANCELLATION, `16 Z` DUAL & `r = 12` TUPLES

/-- Saito `v9/v10` Jordan-factor bank error, forward two-band `(7X/6, 2X]` mean/supply, and `B = 199` directed dual inputs. -/
def saitoV9ErrorE : ℚ := 82302627 / 400000000000
def saitoV9FrontUpper : ℚ := 29288840833 / 200000000000000
def saitoV9TailUpper : ℚ := 2429434401932752501428328929028884949343 / 40960000000000000000000000000000000000000000
def twoBandG (h e v : ℚ) : ℚ := 2 * h * (1 - e) - 2 * e * (2 - v)
def twoBandIbpMass (l u h e : ℚ) : ℚ := ((1 + e) * (u - l) * (twoBandG h e l + twoBandG h e u) / 2 - 2 * e * u * twoBandG h e u) / h
def twoBandNormMean (l u h e : ℚ) : ℚ := twoBandIbpMass l u h e / (u - l)
def twoBandSupplyCap (d e : ℚ) : ℚ := 4 * (d + e * (4 - d)) / d
def saitoV10MeanM : ℚ := twoBandNormMean (7 / 6) 2 (1 / 6) saitoV9ErrorE
def saitoV10SupplyS : ℚ := twoBandSupplyCap (5 / 6) saitoV9ErrorE
def saitoV10Period199 : ℚ := 3899961020841730776624599553164906938343998394951775472546516237434255768082350405
def saitoV10MeanTicks : ℚ := 1996996064 / 1000000000
def saitoV10SupplyTicks : ℚ := 4003127500 / 1000000000
def saitoV10CallUpper40k : ℚ := 938883403615134540552876762145729586578765506108641282945011650922685881982623495542982382 / (saitoV10Period199 * 1000000000)
def saitoV10CallUpper80k : ℚ := 950203795163353922765026684927297364190133312755373961855896596504122799202069278201453925 / (saitoV10Period199 * 1000000000)

/-- **4. Jordan-Factor `e_b`, Forward Two-Band `(7X/6, 2X]` Orientation (`d = 1 - h`), & Exact IBP Cancellation (`m, s`):** -/
theorem saitoV9_jordan_bank_error_and_twoBand_orientation_ibp_cancellation :
    (0 < saitoV9ErrorE ∧ saitoV9FrontUpper + saitoV9TailUpper ≤ saitoV9ErrorE ∧ saitoV9ErrorE < saitoDensityE) ∧
    (∀ X h M g : ℚ, 0 < X → 0 < h → h < 1 → X < M → M ≤ (1 + h) * X → (1 + h) * X < g → g ≤ 2 * X →
      let a := 2 * M - g; 0 < a ∧ a < M ∧ M < g ∧ a < (1 + h) * X ∧ a + g = 2 * M) ∧
    (∀ X g : ℚ, ((7 / 6 : ℚ) * X < g ∧ g ≤ 2 * X) ↔ (((7 / 6 : ℚ) * X < g ∧ g ≤ (4 / 3 : ℚ) * X) ∨ ((4 / 3 : ℚ) * X < g ∧ g ≤ 2 * X))) ∧
    (∀ X g : ℚ, ¬ (((7 / 6 : ℚ) * X < g ∧ g ≤ (4 / 3 : ℚ) * X) ∧ ((4 / 3 : ℚ) * X < g ∧ g ≤ 2 * X))) ∧
    (∀ l c u h e : ℚ, h ≠ 0 → twoBandIbpMass l u h e - (twoBandIbpMass l c h e + twoBandIbpMass c u h e) = 2 * e * c * twoBandG h e c / h) ∧
    (∀ d h e : ℚ, h ≠ 0 → d ≠ 0 → twoBandNormMean (2 - d) 2 h e = ((1 + e) * d * (2 * h * (1 - e) - e * d) - 8 * e * h * (1 - e)) / (h * d)) ∧
    (∀ h e : ℚ, h ≠ 0 → twoBandIbpMass (1 + 2 * h) 2 h e = shortBlockIbpMean e h) ∧
    (saitoV10MeanM = 1597596851349991344314677 / 800000000000000000000000 ∧ saitoV10SupplyS = 2001563749913 / 500000000000 ∧
      saitoV10MeanTicks ≤ saitoV10MeanM ∧ saitoV10SupplyS ≤ saitoV10SupplyTicks ∧
      twoBandIbpMass (7 / 6) 2 (1 / 6) saitoV9ErrorE - (twoBandIbpMass (7 / 6) (4 / 3) (1 / 6) saitoV9ErrorE + twoBandIbpMass (4 / 3) 2 (1 / 6) saitoV9ErrorE) =
        2192478812529632957 / 2000000000000000000000) := by
  refine ⟨by norm_num [saitoV9ErrorE, saitoV9FrontUpper, saitoV9TailUpper, saitoDensityE],
    fun _ _ _ _ _ _ _ hXM hMh hg1 hg2 => by dsimp only; exact ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩,
    fun X g => ⟨fun ⟨h1, h2⟩ => (lt_or_ge ((4 / 3 : ℚ) * X) g).elim (fun h => Or.inr ⟨h, h2⟩) (fun h => Or.inl ⟨h1, h⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩) (fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩)⟩,
    fun _ _ ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ => by linarith,
    fun l c u h e hh => by unfold twoBandIbpMass twoBandG; field_simp [hh]; ring,
    fun d h e hh hd => by unfold twoBandNormMean twoBandIbpMass twoBandG; rw [show (2 : ℚ) - (2 - d) = d by ring]; field_simp [hh, hd]; ring,
    fun h e hh => by unfold twoBandIbpMass twoBandG shortBlockIbpMean; field_simp [hh]; ring,
    by norm_num [saitoV10MeanM, saitoV10SupplyS, saitoV10MeanTicks, saitoV10SupplyTicks, twoBandNormMean, twoBandIbpMass, twoBandG, twoBandSupplyCap, saitoV9ErrorE]⟩

/-- **5. Exact Selberg `16 Z` Dual Inequality & Pure-`ℚ` Euler-Tail Kink-Premium Bound (`0` Roots):** -/
theorem selberg16Z_dual_and_pureRat_eulerTail_kink_premium :
    (∀ u y Z z0 s : ℚ, 0 ≤ u → 0 ≤ z0 → y ≤ 16 * Z * u → y ≤ s * Z → y ≤ 16 * z0 * u + s * max (Z - z0) 0) ∧
    (∀ {ι : Type*} (I : Finset ι) (w u y Z : ι → ℚ) (z0 s m C_call : ℚ), 0 < z0 →
      (∀ i ∈ I, 0 ≤ w i ∧ 0 ≤ u i ∧ y i ≤ 16 * Z i * u i ∧ y i ≤ s * Z i) →
      m ≤ ∑ i ∈ I, w i * y i → ∑ i ∈ I, w i * (s * max (Z i - z0) 0) ≤ C_call → (m - C_call) / (16 * z0) ≤ ∑ i ∈ I, w i * u i) ∧
    (∀ {ι : Type*} (Ω : Finset ι) (μ T : ι → ℚ) (z z0 v R : ℚ), 0 < R → (z - z0) ^ 2 + v * z ^ 2 ≤ R ^ 2 →
      (∀ ω ∈ Ω, 0 ≤ μ ω) → ∑ ω ∈ Ω, μ ω = 1 → ∑ ω ∈ Ω, μ ω * T ω = 1 → ∑ ω ∈ Ω, μ ω * (T ω - 1) ^ 2 ≤ v →
      ∑ ω ∈ Ω, μ ω * max (z * T ω - z0) 0 ≤ max (z - z0) 0 + (R - |z - z0|) / 2) := by
  have hpt : ∀ u y Z z0 s : ℚ, 0 ≤ u → 0 ≤ z0 → y ≤ 16 * Z * u → y ≤ s * Z → y ≤ 16 * z0 * u + s * max (Z - z0) 0 :=
    fun u y Z z0 s hu hz0 hy1 hy2 => by
      rcases le_total Z z0 with hZz | hzZ
      · rw [max_eq_right (by linarith), mul_zero, add_zero]; nlinarith
      · rw [max_eq_left (by linarith)]; rcases le_total (16 * u) s with hus | hsu <;> nlinarith
  refine ⟨hpt, fun I w u y Z z0 s m C_call hz0 hI hm hC => ?_, fun Ω μ T z z0 v R hR hv hμ0 hμ1 hT1 hTv => ?_⟩
  · have h1 : ∑ i ∈ I, w i * y i ≤ ∑ i ∈ I, (16 * z0 * (w i * u i) + w i * (s * max (Z i - z0) 0)) :=
      Finset.sum_le_sum fun i hi => by
        obtain ⟨hwi, hui, hy1, hy2⟩ := hI i hi
        linarith only [mul_le_mul_of_nonneg_left (hpt (u i) (y i) (Z i) z0 s hui hz0.le hy1 hy2) hwi,
          (by ring : w i * (16 * z0 * u i + s * max (Z i - z0) 0) = 16 * z0 * (w i * u i) + w i * (s * max (Z i - z0) 0))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    exact (div_le_iff₀ (by linarith : (0 : ℚ) < 16 * z0)).mpr (by rw [mul_comm]; linarith)
  · have hkink : ∀ x : ℚ, max x 0 ≤ (2 * x + R + x ^ 2 / R) / 4 := fun x =>
      max_le (by linarith [div_nonneg (sq_nonneg (x - R)) (by linarith : (0 : ℚ) ≤ 4 * R), (by field_simp [ne_of_gt hR]; ring : (2 * x + R + x ^ 2 / R) / 4 - x = (x - R) ^ 2 / (4 * R))])
        (by linarith [div_nonneg (sq_nonneg (x + R)) (by linarith : (0 : ℚ) ≤ 4 * R), (by field_simp [ne_of_gt hR]; ring : (2 * x + R + x ^ 2 / R) / 4 = (x + R) ^ 2 / (4 * R))])
    have hsum_le : ∑ ω ∈ Ω, μ ω * max (z * T ω - z0) 0 ≤ ∑ ω ∈ Ω, μ ω * ((2 * (z * T ω - z0) + R + (z * T ω - z0) ^ 2 / R) / 4) :=
      Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hkink _) (hμ0 ω hω)
    have hT0 : ∑ ω ∈ Ω, μ ω * (T ω - 1) = 0 := by rw [Finset.sum_congr rfl (fun ω _ => (by ring : μ ω * (T ω - 1) = μ ω * T ω - μ ω)), Finset.sum_sub_distrib, hT1, hμ1, sub_self]
    rw [Finset.sum_congr rfl (fun ω _ => (by field_simp [ne_of_gt hR]; ring : μ ω * ((2 * (z * T ω - z0) + R + (z * T ω - z0) ^ 2 / R) / 4) =
      ((2 * (z - z0) + R + (z - z0) ^ 2 / R) / 4) * μ ω + (z * (1 + (z - z0) / R) / 2) * (μ ω * (T ω - 1)) + (z ^ 2 / (4 * R)) * (μ ω * (T ω - 1) ^ 2))),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hμ1, hT0, mul_one, mul_zero, add_zero] at hsum_le
    have hmax_abs : max (z - z0) 0 + (R - |z - z0|) / 2 = (z - z0 + R) / 2 :=
      (le_total 0 (z - z0)).elim (fun h => by rw [max_eq_left h, abs_of_nonneg h]; ring) (fun h => by rw [max_eq_right h, abs_of_nonpos h]; ring)
    linarith only [hsum_le, mul_le_mul_of_nonneg_left hTv (div_nonneg (sq_nonneg z) (by linarith : (0 : ℚ) ≤ 4 * R)),
      (by field_simp [ne_of_gt hR]; ring : (2 * (z - z0) + R + (z - z0) ^ 2 / R) / 4 + z ^ 2 / (4 * R) * v = (2 * (z - z0) + R + ((z - z0) ^ 2 + v * z ^ 2) / R) / 4),
      div_le_div_of_nonneg_right hv hR.le, (by field_simp [ne_of_gt hR]; ring : (2 * (z - z0) + R + R ^ 2 / R) / 4 = (z - z0 + R) / 2), hmax_abs]

/-- **6. Saito `v10` Single-Target Record (`> 83171/10^6`) & Lifted Self-Audit Record (`> 83176073/10^9`, `z_0 = 52700/40000`, grid `80,000`):** -/
theorem saitoV10_singleTarget_83171_and_lifted_83176073_records :
    ((83168 : ℚ) / 1000000 < 83171 / 1000000 ∧ (83171 : ℚ) / 1000000 < 83171733453 / 1000000000000 ∧
      (83171733453 : ℚ) / 1000000000000 < (saitoV10MeanTicks - saitoV10CallUpper40k) / (16 * (52790 / 40000)) ∧
      (saitoV10MeanTicks - saitoV10CallUpper40k) / (16 * (52790 / 40000)) < 83171733454 / 1000000000000) ∧
    ((83171733454 : ℚ) / 1000000000000 < 83176073 / 1000000000 ∧
      (83176073 : ℚ) / 1000000000 < (saitoV10MeanTicks - saitoV10CallUpper80k) / (16 * (52700 / 40000)) ∧
      (saitoV10MeanTicks - saitoV10CallUpper80k) / (16 * (52700 / 40000)) < 83176074 / 1000000000) ∧
    (∀ Eu Ey Ecall : ℚ, saitoV10MeanM ≤ Ey → Ey ≤ 16 * (52790 / 40000) * Eu + Ecall → Ecall ≤ saitoV10CallUpper40k → (83171 : ℚ) / 1000000 < Eu ∧ (83171733453 : ℚ) / 1000000000000 < Eu) ∧
    (∀ Eu Ey Ecall : ℚ, saitoV10MeanM ≤ Ey → Ey ≤ 16 * (52700 / 40000) * Eu + Ecall → Ecall ≤ saitoV10CallUpper80k → (83176073 : ℚ) / 1000000000 < Eu) := by
  have hmt := saitoV9_jordan_bank_error_and_twoBand_orientation_ibp_cancellation.2.2.2.2.2.2.2.2.2.1
  have h40 : (83168 : ℚ) / 1000000 < 83171 / 1000000 ∧ (83171 : ℚ) / 1000000 < 83171733453 / 1000000000000 ∧
      (83171733453 : ℚ) / 1000000000000 < (saitoV10MeanTicks - saitoV10CallUpper40k) / (16 * (52790 / 40000)) ∧
      (saitoV10MeanTicks - saitoV10CallUpper40k) / (16 * (52790 / 40000)) < 83171733454 / 1000000000000 := by norm_num [saitoV10MeanTicks, saitoV10CallUpper40k, saitoV10Period199]
  have h80 : (83171733454 : ℚ) / 1000000000000 < 83176073 / 1000000000 ∧ (83176073 : ℚ) / 1000000000 < (saitoV10MeanTicks - saitoV10CallUpper80k) / (16 * (52700 / 40000)) ∧
      (saitoV10MeanTicks - saitoV10CallUpper80k) / (16 * (52700 / 40000)) < 83176074 / 1000000000 := by norm_num [saitoV10MeanTicks, saitoV10CallUpper80k, saitoV10Period199]
  refine ⟨h40, h80, fun Eu _ _ hEy hdual hEc => ?_, fun Eu _ _ hEy hdual hEc => ?_⟩
  · have hlo : (saitoV10MeanTicks - saitoV10CallUpper40k) / (16 * (52790 / 40000)) ≤ Eu :=
      (div_le_iff₀ (by norm_num : (0 : ℚ) < 16 * (52790 / 40000))).mpr (by rw [mul_comm]; linarith only [hmt, hEy, hdual, hEc])
    exact ⟨lt_trans h40.2.1 (lt_of_lt_of_le h40.2.2.1 hlo), lt_of_lt_of_le h40.2.2.1 hlo⟩
  · have hlo : (saitoV10MeanTicks - saitoV10CallUpper80k) / (16 * (52700 / 40000)) ≤ Eu :=
      (div_le_iff₀ (by norm_num : (0 : ℚ) < 16 * (52700 / 40000))).mpr (by rw [mul_comm]; linarith only [hmt, hEy, hdual, hEc])
    exact lt_of_lt_of_le h80.2.1 hlo

/-- Exact `r = 12` wide-block (`h = 1/6, d = 5/6`) consecutive-tuple parameters (`GOLDBACH_V10.md` §4). -/
def saitoV10R12Per : ℚ := 111546435
def saitoV10R12Spill : ℚ := 2461575812629119 / 40000000000000000
def saitoV10R12WantRep : ℚ := 12 * (saitoV10MeanM - saitoV10SupplyS * (1 / 384)) - saitoV10R12Spill
def saitoV10R12WantRich : ℚ := 12 * (saitoV10MeanM - saitoV10SupplyS * (1 / 384)) - (49 / 50 : ℚ) * 12 * (1 - 1 / 840) - saitoV10R12Spill

/-- **7. Local Prime Lag Covariance, Cutoff Capacity Dual, & `r = 12` Tuple Records (`> 119447/10^6` rep, `> 63970/10^6` rich):** -/
theorem saitoV10_r12_tuple_localCov_and_119447_63970_records :
    (∀ p : ℚ, p ≠ 0 → p ≠ 1 → let zh := p / (p - 1); let zn := p * (p - 2) / (p - 1) ^ 2
      (zh + (p - 1) * zn) / p = 1 ∧ (zh ^ 2 + (p - 1) * zn ^ 2) / p - 1 = 1 / (p - 1) ^ 3 ∧ (2 * zh * zn + (p - 2) * zn ^ 2) / p - 1 = -(1 / (p - 1) ^ 4)) ∧
    (∀ {ι : Type*} (I : Finset ι) (w u g : ι → ℚ) (gstar want Etop : ℚ), 0 < gstar → (∀ i ∈ I, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
      want ≤ ∑ i ∈ I, w i * (g i * u i) → ∑ i ∈ I, w i * max (g i - gstar) 0 ≤ Etop → (want - Etop) / gstar ≤ ∑ i ∈ I, w i * u i) ∧
    (saitoV10R12Per = 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 ∧ (7 / 10 : ℚ) * (1 + 1 / 6) / (5 / 6) = 49 / 50 ∧ 16 * 12 * (1 - 1 / 384 : ℚ) = 383 / 2 ∧
      (saitoV10R12WantRep - 18424394226 / (1000 * saitoV10R12Per)) / (197678 / 1000) = 5016857903521371907927027500757 / 42000526053200000000000000000000 ∧
      (119447 : ℚ) / 1000000 < (saitoV10R12WantRep - 18424394226 / (1000 * saitoV10R12Per)) / (197678 / 1000) ∧
      (saitoV10R12WantRich - 7960382498 / (1000 * saitoV10R12Per)) / (186959 / 1000) = 3139035260156988827439269265641 / 49069670449800000000000000000000 ∧
      (63970 : ℚ) / 1000000 < (saitoV10R12WantRich - 7960382498 / (1000 * saitoV10R12Per)) / (186959 / 1000)) ∧
    (∀ Eu Etop : ℚ, saitoV10R12WantRep ≤ (197678 / 1000 : ℚ) * Eu + Etop → Etop ≤ 18424394226 / (1000 * saitoV10R12Per) → (119447 : ℚ) / 1000000 < Eu) ∧
    (∀ Eu Etop : ℚ, saitoV10R12WantRich ≤ (186959 / 1000 : ℚ) * Eu + Etop → Etop ≤ 7960382498 / (1000 * saitoV10R12Per) → (63970 : ℚ) / 1000000 < Eu) := by
  have hm := saitoV9_jordan_bank_error_and_twoBand_orientation_ibp_cancellation.2.2.2.2.2.2.2.1
  have hs := saitoV9_jordan_bank_error_and_twoBand_orientation_ibp_cancellation.2.2.2.2.2.2.2.2.1
  have hrep_eq : (saitoV10R12WantRep - 18424394226 / (1000 * saitoV10R12Per)) / (197678 / 1000) = 5016857903521371907927027500757 / 42000526053200000000000000000000 := by
    rw [saitoV10R12WantRep, hm, hs]; norm_num [saitoV10R12Spill, saitoV10R12Per]
  have hrich_eq : (saitoV10R12WantRich - 7960382498 / (1000 * saitoV10R12Per)) / (186959 / 1000) = 3139035260156988827439269265641 / 49069670449800000000000000000000 := by
    rw [saitoV10R12WantRich, hm, hs]; norm_num [saitoV10R12Spill, saitoV10R12Per]
  have hrep_gt : (119447 : ℚ) / 1000000 < (saitoV10R12WantRep - 18424394226 / (1000 * saitoV10R12Per)) / (197678 / 1000) := by rw [hrep_eq]; norm_num
  have hrich_gt : (63970 : ℚ) / 1000000 < (saitoV10R12WantRich - 7960382498 / (1000 * saitoV10R12Per)) / (186959 / 1000) := by rw [hrich_eq]; norm_num
  refine ⟨fun p hp0 hp1 => let hp1' : p - 1 ≠ 0 := fun h => hp1 (by linarith); ⟨by field_simp [hp0, hp1']; ring, by field_simp [hp0, hp1']; ring, by field_simp [hp0, hp1']; ring⟩,
    fun I w u g gstar want Etop hg hI hw hE => ?_, ⟨by norm_num [saitoV10R12Per], by norm_num, by norm_num, hrep_eq, hrep_gt, hrich_eq, hrich_gt⟩,
    fun Eu _ h1 h2 => lt_of_lt_of_le hrep_gt ((div_le_iff₀ (by norm_num : (0 : ℚ) < 197678 / 1000)).mpr (by rw [mul_comm Eu]; linarith only [h1, h2])),
    fun Eu _ h1 h2 => lt_of_lt_of_le hrich_gt ((div_le_iff₀ (by norm_num : (0 : ℚ) < 186959 / 1000)).mpr (by rw [mul_comm Eu]; linarith only [h1, h2]))⟩
  have h1 : ∑ i ∈ I, w i * (g i * u i) ≤ ∑ i ∈ I, (gstar * (w i * u i) + w i * max (g i - gstar) 0) :=
    Finset.sum_le_sum fun i hi => by
      obtain ⟨hwi, hui0, hui1⟩ := hI i hi
      have hp : g i * u i ≤ gstar * u i + max (g i - gstar) 0 :=
        (le_total (g i) gstar).elim (fun hle => by rw [max_eq_right (by linarith), add_zero]; nlinarith) (fun hge => by rw [max_eq_left (by linarith)]; nlinarith)
      linarith only [mul_le_mul_of_nonneg_left hp hwi, (by ring : w i * (gstar * u i + max (g i - gstar) 0) = gstar * (w i * u i) + w i * max (g i - gstar) 0)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact (div_le_iff₀ hg).mpr (by rw [mul_comm]; linarith)

-- SECTION 3: HONEST GUARDRAILS `GB-GUARD-PIN-01` & `GB-GUARD-PIN-02` + MASTER BUNDLE

/-- Explicit 4-cell mod-`255255` feasible primal construction certifying `GB-GUARD-PIN-02` (`2477473/29729700`). -/
def pin02W (i : Fin 4) : ℚ := if i.val = 0 then 2 / 255255 else if i.val = 1 then 3072 / 17017 else if i.val = 2 then 7801 / 51051 else 170168 / 255255
def pin02Z (i : Fin 4) : ℚ := if i.val = 0 then 17017 / 12288 else if i.val = 1 then 2807805 / 2097152 else if i.val = 2 then 27005979 / 15976448 else 784126343 / 1045512192
def pin02U (i : Fin 4) : ℚ := if i.val = 0 then 1 / 4 else if i.val = 1 then 11137 / 44550 else if i.val = 2 then 1 / 4 else 0
def pin02Y (i : Fin 4) : ℚ := if i.val = 0 then 17017 / 3072 else if i.val = 1 then 189518329 / 35389440 else if i.val = 2 then 27005979 / 3994112 else 0

/-- **8. Formal Guardrails `GB-GUARD-PIN-01` & `GB-GUARD-PIN-02` — Sub-Unity Ceilings, Primal Witness & Eventual Scope:** -/
theorem gb_guard_pin_01_and_02_ceiling_and_eventual_scope :
    ((78977 : ℚ) / 1000000 < 83168 / 1000000 ∧ (83168 : ℚ) / 1000000 < 83171 / 1000000 ∧
      (83171 : ℚ) / 1000000 < 83176073 / 1000000000 ∧ (83176073 : ℚ) / 1000000000 < 2477473 / 29729700 ∧
      (2477473 : ℚ) / 29729700 < 1 / 12 ∧ (1 : ℚ) / 12 < 17 / 200 ∧ (17 : ℚ) / 200 < 1 ∧ saitoV10MeanM < 2 ∧ 4 < saitoV10SupplyS) ∧
    (∀ (r : ℕ) (μ τ C J F : ℚ), 2 ≤ r → μ ≤ 2 → 0 ≤ τ → 10 ≤ C → 1 ≤ J → 0 ≤ F → F ≤ 1 →
      0 ≤ μ - τ * (1 - F) → C ^ r * J * F ^ (r - 1) < (μ - τ * (1 - F)) ^ r → F < 1 / 5 ∧ F < 1) ∧
    (∃ w Z u y : Fin 4 → ℚ, (∑ i : Fin 4, w i = 1) ∧ (∑ i : Fin 4, w i * Z i = 1) ∧ (∑ i : Fin 4, w i * y i = 2) ∧
      (∑ i : Fin 4, w i * u i = 2477473 / 29729700) ∧ (Z 0 / Z 1 = 512 / 495) ∧
      (∀ i : Fin 4, 0 < w i ∧ 0 < Z i ∧ 0 ≤ u i ∧ u i ≤ 1 ∧ y i ≤ 16 * Z i * u i ∧ y i ≤ 4 * Z i) ∧
      (∀ m s : ℚ, m ≤ 2 → 4 ≤ s → m ≤ ∑ i : Fin 4, w i * y i ∧ ∀ i : Fin 4, y i ≤ s * Z i)) ∧
    (∀ B : ℕ, ∃ Q : ℕ → Prop, (∃ X₀ : ℕ, ∀ M : ℕ, X₀ ≤ M → Q M) ∧ (∀ M : ℕ, M ≤ B → ¬ Q M)) ∧
    (∀ (c : ℚ) (L : ℕ) (S : Finset ℕ), c < 1 → 1 ≤ L → ((S.card : ℚ) / (L : ℚ)) ≤ c → S.card < L ∧ ∃ m : ℕ, m < L ∧ m ∉ S) := by
  have hm := saitoV9_jordan_bank_error_and_twoBand_orientation_ibp_cancellation.2.2.2.2.2.2.2.1
  have hs := saitoV9_jordan_bank_error_and_twoBand_orientation_ibp_cancellation.2.2.2.2.2.2.2.2.1
  have hcell : ∀ i : Fin 4, 0 < pin02W i ∧ 0 < pin02Z i ∧ 0 ≤ pin02U i ∧ pin02U i ≤ 1 ∧ pin02Y i ≤ 16 * pin02Z i * pin02U i ∧ pin02Y i ≤ 4 * pin02Z i := by
    rintro ⟨i, hi⟩; rcases i with _ | _ | _ | _ | k <;> first | linarith | norm_num [pin02W, pin02Z, pin02U, pin02Y]
  have hEy : ∑ i : Fin 4, pin02W i * pin02Y i = 2 := by rw [Fin.sum_univ_four]; norm_num [pin02W, pin02Y]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [hm]; norm_num, by rw [hs]; norm_num⟩, ?_,
    ⟨pin02W, pin02Z, pin02U, pin02Y, by rw [Fin.sum_univ_four]; norm_num [pin02W], by rw [Fin.sum_univ_four]; norm_num [pin02W, pin02Z],
      hEy, by rw [Fin.sum_univ_four]; norm_num [pin02W, pin02U], by norm_num [pin02Z], hcell,
      fun _ _ hm2 hs4 => ⟨by linarith [hEy, hm2], fun i => by have hci := hcell i; nlinarith [hs4, hci.2.1, hci.2.2.2.2.2]⟩⟩,
    fun B => ⟨fun M => B < M, ⟨B + 1, fun _ hM => by linarith⟩, fun _ hM hlt => by linarith⟩, fun c L S hc1 hL1 hdens => ?_⟩
  · intro r μ τ C J F hr hμ hτ hC hJ _ hF1 hD0 hcert
    rcases r with _ | n; · linarith
    change C ^ (n + 1) * J * F ^ n < (μ - τ * (1 - F)) ^ (n + 1) at hcert
    have hFlt : F < 1 / 5 := by
      by_contra hge; have hFge : (1 / 5 : ℚ) ≤ F := le_of_not_gt hge
      have h1 : (10 : ℚ) ^ (n + 1) ≤ C ^ (n + 1) * J := by
        have := mul_le_mul (pow_le_pow_left₀ (by norm_num) hC (n + 1)) hJ (by norm_num) (pow_nonneg (by linarith) (n + 1)); linarith only [this]
      have h2 := mul_le_mul h1 (pow_le_pow_left₀ (by norm_num) hFge n) (pow_nonneg (by norm_num) n) (mul_nonneg (pow_nonneg (by linarith) (n + 1)) (by linarith))
      have h10 : (10 : ℚ) * (1 / 5) = 2 := by norm_num
      have hid : (10 : ℚ) ^ (n + 1) * (1 / 5 : ℚ) ^ n = 5 * (2 : ℚ) ^ (n + 1) := by rw [pow_succ' (10 : ℚ) n, pow_succ' (2 : ℚ) n, mul_assoc, ← mul_pow, h10]; ring
      linarith only [hcert, pow_le_pow_left₀ hD0 (by nlinarith : μ - τ * (1 - F) ≤ 2) (n + 1), h2, hid, pow_pos (by norm_num : (0 : ℚ) < 2) (n + 1)]
    exact ⟨hFlt, by linarith⟩
  · have hLpos : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr (by linarith)
    have hSc : (S.card : ℚ) ≤ c * (L : ℚ) := (div_le_iff₀ hLpos).mp hdens
    have hSlt : S.card < L := by exact_mod_cast (by nlinarith : (S.card : ℚ) < (L : ℚ))
    refine ⟨hSlt, ?_⟩
    by_contra hnone
    have hcard := Finset.card_le_card (show Finset.range L ⊆ S from fun m hm => by by_contra hmS; exact hnone ⟨m, Finset.mem_range.mp hm, hmS⟩)
    rw [Finset.card_range] at hcard; linarith

/-- Compact `28-M3b` master summary bundle (`def`, not `abbrev`, for `.olean` budget). -/
def GoldbachTwoBandZeroPNTDensityBundle : Prop :=
  (∀ (r : ℕ) {μ τ C Jr F δ : ℚ}, 2 ≤ r → 0 ≤ τ → 0 < C → 0 < Jr → 0 ≤ F → τ * (1 - F) < μ →
    ((r : ℚ) * τ) ^ r * F ≤ (((r - 1 : ℕ) : ℚ) * C) ^ r * Jr → C ^ r * Jr * F ^ (r - 1) < (μ - τ * (1 - F)) ^ r →
    0 ≤ δ → (μ - τ * (1 - δ)) ^ r ≤ C ^ r * Jr * δ ^ (r - 1) → F < δ) ∧
  ((∀ δ : ℚ, 0 ≤ δ → (shortBlockIbpMean saitoDensityE (1 / 150) - shortBlockRichTau (1 / 150) * (1 - δ)) ^ 13 ≤ r38EulerCap20001 ^ 13 * r38EulerJ13_20001 * δ ^ 12 → (189 : ℚ) / 5000 < δ) ∧
    (∀ δ : ℚ, 0 ≤ δ → (shortBlockIbpMean saitoDensityE (1 / 140)) ^ 11 ≤ r38EulerCap20001 ^ 11 * r38EulerJ11_20001 * δ ^ 10 → (3 : ℚ) / 50 < δ) ∧
    (∀ δ : ℚ, 0 ≤ δ → (shortBlockIbpMean (22 / 1000) (7 / 100) - shortBlockRichTau (7 / 100) * (1 - δ)) ^ 17 ≤ saitoDensityC ^ 17 * r38EulerJ17_5001 * δ ^ 16 → (16189 : ℚ) / 1000000 < δ) ∧
    (∀ h : ℚ, 0 < h → shortBlockIbpMean (59 / 1000) h < shortBlockRichTau h)) ∧
  (saitoV9FrontUpper + saitoV9TailUpper ≤ saitoV9ErrorE ∧ saitoV9ErrorE < saitoDensityE ∧
    saitoV10MeanM = 1597596851349991344314677 / 800000000000000000000000 ∧ saitoV10SupplyS = 2001563749913 / 500000000000) ∧
  ((∀ Eu Ey Ecall : ℚ, saitoV10MeanM ≤ Ey → Ey ≤ 16 * (52790 / 40000) * Eu + Ecall → Ecall ≤ saitoV10CallUpper40k → (83171 : ℚ) / 1000000 < Eu) ∧
    (∀ Eu Ey Ecall : ℚ, saitoV10MeanM ≤ Ey → Ey ≤ 16 * (52700 / 40000) * Eu + Ecall → Ecall ≤ saitoV10CallUpper80k → (83176073 : ℚ) / 1000000000 < Eu)) ∧
  ((∀ Eu Etop : ℚ, saitoV10R12WantRep ≤ (197678 / 1000 : ℚ) * Eu + Etop → Etop ≤ 18424394226 / (1000 * saitoV10R12Per) → (119447 : ℚ) / 1000000 < Eu) ∧
    (∀ Eu Etop : ℚ, saitoV10R12WantRich ≤ (186959 / 1000 : ℚ) * Eu + Etop → Etop ≤ 7960382498 / (1000 * saitoV10R12Per) → (63970 : ℚ) / 1000000 < Eu)) ∧
  ((∃ w Z u y : Fin 4 → ℚ, (∑ i : Fin 4, w i = 1) ∧ (∑ i : Fin 4, w i * Z i = 1) ∧ (∑ i : Fin 4, w i * y i = 2) ∧ (∑ i : Fin 4, w i * u i = 2477473 / 29729700) ∧
      (∀ i : Fin 4, 0 < w i ∧ 0 < Z i ∧ 0 ≤ u i ∧ u i ≤ 1 ∧ y i ≤ 16 * Z i * u i ∧ y i ≤ 4 * Z i)) ∧
    (∀ (c : ℚ) (L : ℕ) (S : Finset ℕ), c < 1 → 1 ≤ L → ((S.card : ℚ) / (L : ℚ)) ≤ c → ∃ m : ℕ, m < L ∧ m ∉ S))

/-- **9. Master Summary Theorem (`28-M3b`):** unconditional pure-discrete proof of `GoldbachTwoBandZeroPNTDensityBundle`. -/
theorem goldbach_twoBand_zeroPNT_density_master_bundle : GoldbachTwoBandZeroPNTDensityBundle := by
  obtain ⟨w, Z, u, y, hw1, hZ1, hy2, hu_val, _, hcell, _⟩ := gb_guard_pin_01_and_02_ceiling_and_eventual_scope.2.2.1
  exact ⟨fun r {_ _ _ _ _ _} hr => pureRat_rth_power_holder_density_lower r hr,
    ⟨fun δ hδ0 hhol => (r38_shortBlock_rich_h150_r13_and_bare_h140_r11_records.2.2.1 δ hδ0 hhol).2,
     fun δ hδ0 hhol => (r38_shortBlock_rich_h150_r13_and_bare_h140_r11_records.2.2.2 δ hδ0 hhol).2,
     fun δ hδ0 hhol => (r38_primorial19_chebyshev_and_ecrit_bisection.1 δ hδ0 hhol).1,
     fun h hh => (r38_primorial19_chebyshev_and_ecrit_bisection.2.2 h hh).1⟩,
    ⟨saitoV9_jordan_bank_error_and_twoBand_orientation_ibp_cancellation.1.2.1, saitoV9_jordan_bank_error_and_twoBand_orientation_ibp_cancellation.1.2.2,
     saitoV9_jordan_bank_error_and_twoBand_orientation_ibp_cancellation.2.2.2.2.2.2.2.1, saitoV9_jordan_bank_error_and_twoBand_orientation_ibp_cancellation.2.2.2.2.2.2.2.2.1⟩,
    ⟨fun Eu Ey Ecall h1 h2 h3 => (saitoV10_singleTarget_83171_and_lifted_83176073_records.2.2.1 Eu Ey Ecall h1 h2 h3).1, saitoV10_singleTarget_83171_and_lifted_83176073_records.2.2.2⟩,
    ⟨saitoV10_r12_tuple_localCov_and_119447_63970_records.{0}.2.2.2.1, saitoV10_r12_tuple_localCov_and_119447_63970_records.{0}.2.2.2.2⟩,
    ⟨⟨w, Z, u, y, hw1, hZ1, hy2, hu_val, hcell⟩, fun c L S hc1 hL1 hdens => (gb_guard_pin_01_and_02_ceiling_and_eventual_scope.2.2.2.2 c L S hc1 hL1 hdens).2⟩⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachTwoBandZeroPNTDensityAndTupleRecordBridge
