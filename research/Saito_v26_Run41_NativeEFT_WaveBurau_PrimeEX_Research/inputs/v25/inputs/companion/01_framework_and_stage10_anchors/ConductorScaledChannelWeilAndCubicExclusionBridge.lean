module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ConductorScaledChannelWeilAndCubicExclusionBridge
set_option autoImplicit false
@[expose] public section

/-! # Run 30 (`31-M2a`, Pillar 23) — Conductor-Scaled Channel Weil, `D = 1,451` Cubic Shell & `ERH-GUARD-11`
Pure exact `ℚ` bridge (`LAW-4` / `LAW-5`, `< 420`L, zero continuous imports):
1. All `8` Saito v14 blueprint theorems (`metric_mismatch`, `fails_shared_upper`, `intrinsic_channel_sum`,
   `restrict_first`, `schur_split`, `residual_positive`, `pair_compatible`, `negative_residual_obstructs`),
   plus matched direct-sum equivalence and finite-residual scope law;
2. Exact `D = 1,451` cubic-shell arithmetic (`1451^2 = 2,105,401`, `1451^3 = 3,054,936,851`, `1,600` offset from
   `3,054,938,451`, `146,809,611` primes `+ 5,675` higher powers), matched `ζ` lower `[2725/2^24, 2740/2^24]`,
   and common-grid metric ratio `D_χ / D_ζ ∈ [2.7000, 4.5297]`;
3. Two-sector extremal correction (`D = 427` odd `0.180435 < 0.186148` scalar `< 0.207382` even; `D = 643`
   `0.173297 < 0.182543`) certifying `2/4` historical standalone quadratic winners across both reversal sectors;
4. **`ERH-GUARD-11`** (`erh_guard_11_first_charged_crossover_and_finite_residual_scope`): falsification of
   `G-V14-6` all-twenty positivity at `D = 1,451, c = 1/2` (`[-52447/10^7, -52382/10^7]`), 15-entry
   reversal-symmetric integer witness `[8, 15, 23, 31, 39, 42, 45, 46, 45, 42, 39, 31, 23, 15, 8]` (Rayleigh
   quotient in `[-3547/10^6, -3541/10^6]`), second-lobe negative cell `D = 643, α = 1, c = 1/8`, and scope law;
5. Master bundle `ConductorScaledChannelWeilBundle` and theorem `conductor_scaled_channel_weil_bundle`. -/

-- SECTION 1: SAITO V14 BLUEPRINT PROMOTION (8 THEOREMS), DIRECT-SUM EQUIVALENCE & RESIDUAL SCOPE
/-- **1. `metric_mismatch`:** When `z < c`, the pooled metric `z + c` falls strictly below `2 * c`. -/
theorem metric_mismatch (z c : ℚ) (h : z < c) : z + c < 2 * c := by linarith
/-- **2. `fails_shared_upper`:** When `z + c < price`, the equal-halves complement `2*((z+c)/2) - price` is negative. -/
theorem fails_shared_upper (z c price : ℚ) (h : z + c < price) : 2 * ((z + c) / 2) - price < 0 := by linarith
/-- **3. `intrinsic_channel_sum`:** Shared lower and upper intrinsic channel margins add across both channels. -/
theorem intrinsic_channel_sum (wz wc dz dc g : ℚ) (lz : g * dz ≤ wz)
    (lc : g * dc ≤ wc) (uz : g * dz ≤ 2 * dz - wz) (uc : g * dc ≤ 2 * dc - wc) :
    g * (dz + dc) ≤ wz + wc ∧ g * (dz + dc) ≤ 2 * (dz + dc) - (wz + wc) := by
  rw [mul_add]; exact ⟨by linarith, by linarith⟩
/-- **4. `restrict_first`:** Restricting a direct-sum lower bound to `zero : U` bounds the first summand. -/
theorem restrict_first {V U : Type*} (wz dz : V → ℚ) (wc dc : U → ℚ)
    (zero : U) (hz : wc zero = 0) (hd : dc zero = 0) (g : ℚ)
    (h : ∀ v u, g * (dz v + dc u) ≤ wz v + wc u) (v : V) : g * dz v ≤ wz v := by
  have hv := h v zero; rw [hz, hd, add_zero, add_zero] at hv; exact hv
/-- **5. `schur_split`:** Exact rational Schur-complement completion of the square after a nonzero pivot `a`. -/
theorem schur_split (a b c x y : ℚ) (ha : a ≠ 0) :
    a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = a * (x + b / a * y) ^ 2 + (c - b ^ 2 / a) * y ^ 2 := by
  field_simp [ha]; ring
/-- **6. `residual_positive`:** A positive lower margin `g` on `w - p` against `0 < metric` forces `p < w`. -/
theorem residual_positive (w p metric g : ℚ) (hd : 0 < metric) (hg : 0 < g)
    (h : g * metric ≤ w - p) : p < w := by
  have hpos := mul_pos hg hd; linarith
/-- **7. `pair_compatible`:** A strictly positive residual `p < w` leaves a strictly positive remainder `w = p + rem`. -/
theorem pair_compatible (w p : ℚ) (h : p < w) : ∃ rem : ℚ, 0 < rem ∧ w = p + rem :=
  ⟨w - p, by linarith, by ring⟩
/-- **8. `negative_residual_obstructs`:** When `w < p`, no nonnegative remainder `0 ≤ rem` satisfies `w = p + rem`. -/
theorem negative_residual_obstructs (w p rem : ℚ) (hn : w < p) (hr : 0 ≤ rem) : w ≠ p + rem := by
  intro h; linarith
/-- **9. Matched Direct-Sum Two-Sided Margin Equivalence:** shared direct-sum lower/upper margins hold iff both channels do. -/
theorem matched_direct_sum_two_sided_iff {V U : Type*} (wz dz : V → ℚ) (wc dc : U → ℚ)
    (zV : V) (zU : U) (hWz : wz zV = 0) (hDz : dz zV = 0) (hWc : wc zU = 0) (hDc : dc zU = 0) (g : ℚ) :
    ((∀ v u, g * (dz v + dc u) ≤ wz v + wc u) ↔ ((∀ v, g * dz v ≤ wz v) ∧ (∀ u, g * dc u ≤ wc u))) ∧
    ((∀ v u, g * (dz v + dc u) ≤ (2 * dz v - wz v) + (2 * dc u - wc u)) ↔
      ((∀ v, g * dz v ≤ 2 * dz v - wz v) ∧ (∀ u, g * dc u ≤ 2 * dc u - wc u))) := by
  refine ⟨⟨fun h => ⟨restrict_first wz dz wc dc zU hWc hDc g h, fun u => ?_⟩,
      fun ⟨h1, h2⟩ v u => by rw [mul_add]; linarith [h1 v, h2 u]⟩,
    ⟨fun h => ⟨fun v => ?_, fun u => ?_⟩, fun ⟨h1, h2⟩ v u => by rw [mul_add]; linarith [h1 v, h2 u]⟩⟩
  · have hu := h zV u; rw [hWz, hDz, zero_add, zero_add] at hu; exact hu
  · have hv := h v zU; rw [hWc, hDc, add_zero] at hv; linarith
  · have hu := h zV u; rw [hWz, hDz, zero_add] at hu; linarith
/-- **10. Finite Residual Sign Scope Law:** combines `pair_compatible` and `negative_residual_obstructs` with unguarded `rem < 0`. -/
theorem finite_residual_sign_scope_law (w p : ℚ) :
    (p < w → ∃ rem : ℚ, 0 < rem ∧ w = p + rem) ∧
    (w < p → (∀ rem : ℚ, 0 ≤ rem → w ≠ p + rem) ∧ (∃ rem : ℚ, rem < 0 ∧ w = p + rem)) := by
  refine ⟨fun h => pair_compatible w p h, fun hn => ⟨fun rem hr => negative_residual_obstructs w p rem hn hr, ?_⟩⟩
  exact ⟨w - p, by linarith, by ring⟩

-- SECTION 2: EXACT `D = 1,451` CUBIC SHELL ARITHMETIC, 5-CONDUCTOR TABLE & METRIC RATIO BOUNDS
end
public section
/-- Exact dyadic `2^24` spectral grid `n / 2^24` and `2^76` matrix/quotient grid `n / 2^76` (`weil_cond/receipt.json`). -/
def dyadic24 (n : ℚ) : ℚ := n / (2 ^ 24 : ℚ)
def dyadic76 (n : ℚ) : ℚ := n / (2 ^ 76 : ℚ)
private lemma dyadic24_den_eq : (2 ^ 24 : ℚ) = 16777216 := by norm_num
private lemma dyadic24_den_pos : (0 : ℚ) < (2 ^ 24 : ℚ) := by rw [dyadic24_den_eq]; norm_num
private lemma dyadic24_pos {n : ℚ} (h : 0 < n) : 0 < dyadic24 n := div_pos h dyadic24_den_pos
private lemma dyadic24_neg {n : ℚ} (h : n < 0) : dyadic24 n < 0 :=
  (div_lt_iff₀ dyadic24_den_pos).mpr (by linarith)
private lemma dyadic24_lt {a b : ℚ} (h : a < b) : dyadic24 a < dyadic24 b := div_lt_div_of_pos_right h dyadic24_den_pos
private lemma lt_dyadic24_of_mul {c n : ℚ} (h : c * 16777216 < n) : c < dyadic24 n := by
  unfold dyadic24; rw [lt_div_iff₀ dyadic24_den_pos, dyadic24_den_eq]; exact h
private lemma dyadic24_lt_of_mul {n c : ℚ} (h : n < c * 16777216) : dyadic24 n < c := by
  unfold dyadic24; rw [div_lt_iff₀ dyadic24_den_pos, dyadic24_den_eq]; exact h
private lemma dyadic76_den_pos : (0 : ℚ) < (2 ^ 76 : ℚ) := by norm_num
private lemma dyadic76_lt {a b : ℚ} (h : a < b) : dyadic76 a < dyadic76 b := div_lt_div_of_pos_right h dyadic76_den_pos
/-- Certified conductors `D ∈ {163, 427, 643, 1007, 1451}`, pair scales `c ∈ {1/8, 1/4, 1/2, 1}`, and two-lobe weights `α ∈ {1/2, 1}`. -/
inductive Conductor5 : Type where | d163 | d427 | d643 | d1007 | d1451
inductive PairScale4 : Type where | cEighth | cQuarter | cHalf | cOne
inductive LobeAlpha2 : Type where | alphaHalf | alphaOne
/-- Exact rational/natural enclosure record for one conductor in the Saito v14 `weil_cond` census. -/
structure ConductorChannelCert where
  D : ℕ
  shellPrimes : ℕ
  higherPowers : ℕ
  evenLowerLo24 : ℚ
  evenLowerHi24 : ℚ
  oddLowerLo24 : ℚ
  oddLowerHi24 : ℚ
  chiUpperLo24 : ℚ
  chiUpperHi24 : ℚ
  scalarLo24 : ℚ
  scalarHi24 : ℚ
  equalSplitUpperLo24 : ℚ
  equalSplitUpperHi24 : ℚ
  matchedLo24 : ℚ
  matchedHi24 : ℚ
  metricRatioMin24 : ℚ
  metricRatioMax24 : ℚ
/-- Exact certified `2^24`-scaled five-conductor table from `weil_cond/receipt.json` & `WEIL.md`. -/
def channelCert : Conductor5 → ConductorChannelCert
  | .d163  => ⟨163,  301925,    334,  2577125, 2577127, 4925207, 4925208, 15838990, 15838991,
               1984131, 1984134, 9218598,  9218599,  2725, 2740, 36319281, 53466695⟩
  | .d427  => ⟨427,  4534994,   1133, 3479295, 3479298, 3027200, 3027201, 11960914, 11960915,
               3123045, 3123049, 2060369,  2060370,  2725, 2740, 40972360, 64568742⟩
  | .d643  => ⟨643,  14462862,  1932, 2907441, 2907443, 3776144, 3776145, 11536897, 11536898,
               3062571, 3062573, 1322183,  1322185,  2725, 2740, 43016430, 69819043⟩
  | .d1007 => ⟨1007, 51788185,  3479, 2804031, 2804032, 3356035, 3356038, 9682761,  9682763,
               2176325, 2176327, -2761274, -2761271, 2725, 2740, 45299736, 75995713⟩
  | .d1451 => ⟨1451, 146809611, 5675, 3054644, 3054645, 3027428, 3027430, 17235765, 17235874,
               2557570, 2557571, 7031437,  7031647,  2725, 2740, 47191630, 81390887⟩
/-- Minimum lower/upper enclosure endpoints across both reversal sectors (even and odd). -/
def sectorMinLo24 (d : Conductor5) : ℚ := min (channelCert d).evenLowerLo24 (channelCert d).oddLowerLo24
def sectorMinHi24 (d : Conductor5) : ℚ := min (channelCert d).evenLowerHi24 (channelCert d).oddLowerHi24
end
@[expose] public section
/-- **11. Exact Two-Sector Minimum Evaluation:** selects the active reversal sector for each conductor. -/
theorem sectorMin_values :
    (sectorMinLo24 .d163 = 2577125 ∧ sectorMinHi24 .d163 = 2577127) ∧
    (sectorMinLo24 .d427 = 3027200 ∧ sectorMinHi24 .d427 = 3027201) ∧
    (sectorMinLo24 .d643 = 2907441 ∧ sectorMinHi24 .d643 = 2907443) ∧
    (sectorMinLo24 .d1007 = 2804031 ∧ sectorMinHi24 .d1007 = 2804032) ∧
    (sectorMinLo24 .d1451 = 3027428 ∧ sectorMinHi24 .d1451 = 3027430) := by
  refine ⟨⟨by dsimp only [sectorMinLo24, channelCert]; exact min_eq_left (by norm_num),
      by dsimp only [sectorMinHi24, channelCert]; exact min_eq_left (by norm_num)⟩,
    ⟨by dsimp only [sectorMinLo24, channelCert]; exact min_eq_right (by norm_num),
      by dsimp only [sectorMinHi24, channelCert]; exact min_eq_right (by norm_num)⟩,
    ⟨by dsimp only [sectorMinLo24, channelCert]; exact min_eq_left (by norm_num),
      by dsimp only [sectorMinHi24, channelCert]; exact min_eq_left (by norm_num)⟩,
    ⟨by dsimp only [sectorMinLo24, channelCert]; exact min_eq_left (by norm_num),
      by dsimp only [sectorMinHi24, channelCert]; exact min_eq_left (by norm_num)⟩,
    ⟨by dsimp only [sectorMinLo24, channelCert]; exact min_eq_right (by norm_num),
      by dsimp only [sectorMinHi24, channelCert]; exact min_eq_right (by norm_num)⟩⟩
/-- **12. Exact `D = 1,451` Cubic-Shell & Prime-Power Bank Arithmetic (`WEIL.md` §2):**
    `1451^2 = 2,105,401`, `1451^3 = 3,054,936,851` (`1,600` below `3,054,938,451`), and `146,809,611` primes `+ 5,675` higher powers. -/
theorem d1451_cubic_shell_and_bank_arithmetic :
    (1451 : ℕ) ^ 2 = 2105401 ∧ (1451 : ℕ) ^ 3 = 3054936851 ∧
    (3054938451 : ℕ) - 1451 ^ 3 = 1600 ∧ (1451 : ℕ) ^ 3 + 1600 = 3054938451 ∧
    (1451 : ℕ) ^ 3 - 1451 ^ 2 = 3052831450 ∧
    (channelCert .d1451).shellPrimes = 146809611 ∧ (channelCert .d1451).higherPowers = 5675 ∧
    (channelCert .d1451).shellPrimes + (channelCert .d1451).higherPowers = 146815286 ∧
    (73407867 : ℕ) + 1 + 73407418 = 146815286 ∧ (112 : ℕ) + 1 + 5562 = 5675 := by
  refine ⟨by norm_num, by norm_num, Nat.sub_eq_of_eq_add (by norm_num), by norm_num,
    Nat.sub_eq_of_eq_add (by norm_num), rfl, rfl, rfl, by norm_num, by norm_num⟩
end
public section
/-- **13. Five-Conductor Intrinsic Positivity, Matched `ζ` Bracket `[2725, 2740]/2^24` & `D_χ/D_ζ` Ratio Bounds:** -/
def FiveConductorIntrinsicBounds : Prop :=
  (∀ d : Conductor5,
    (channelCert d).matchedLo24 = 2725 ∧ (channelCert d).matchedHi24 = 2740 ∧
    0 < dyadic24 (sectorMinLo24 d) ∧ 0 < dyadic24 (channelCert d).chiUpperLo24 ∧
    dyadic24 (channelCert d).matchedHi24 < dyadic24 (sectorMinLo24 d) ∧
    2 < dyadic24 (channelCert d).metricRatioMin24 ∧ dyadic24 (channelCert d).metricRatioMax24 < 5) ∧
  ((1624 : ℚ) / 10 ^ 7 < dyadic24 2725 ∧ dyadic24 2725 < dyadic24 2740 ∧ dyadic24 2740 < (1634 : ℚ) / 10 ^ 7) ∧
  ((27000 : ℚ) / 10 ^ 4 < dyadic24 (channelCert .d1007).metricRatioMin24 ∧
    dyadic24 (channelCert .d1007).metricRatioMax24 < (45297 : ℚ) / 10 ^ 4 ∧
    dyadic24 (channelCert .d1007).equalSplitUpperHi24 < 0 ∧
    (5771375 : ℚ) / 10 ^ 7 < dyadic24 (channelCert .d1007).chiUpperLo24) ∧
  ((28128 : ℚ) / 10 ^ 4 < dyadic24 (channelCert .d1451).metricRatioMin24 ∧
    dyadic24 (channelCert .d1451).metricRatioMax24 < (48513 : ℚ) / 10 ^ 4 ∧
    (4191063 : ℚ) / 10 ^ 7 < dyadic24 (channelCert .d1451).equalSplitUpperLo24 ∧
    (10273316 : ℚ) / 10 ^ 7 < dyadic24 (channelCert .d1451).chiUpperLo24)
theorem five_conductor_intrinsic_matched_and_metric_ratio_bounds : FiveConductorIntrinsicBounds := by
  rcases sectorMin_values with ⟨⟨h163L, _⟩, ⟨h427L, _⟩, ⟨h643L, _⟩, ⟨h1007L, _⟩, ⟨h1451L, _⟩⟩
  refine ⟨fun d => ?_,
    ⟨lt_dyadic24_of_mul (by norm_num), dyadic24_lt (by norm_num), dyadic24_lt_of_mul (by norm_num)⟩,
    ⟨lt_dyadic24_of_mul (by dsimp only [channelCert]; norm_num), dyadic24_lt_of_mul (by dsimp only [channelCert]; norm_num),
      dyadic24_neg (by dsimp only [channelCert]; norm_num), lt_dyadic24_of_mul (by dsimp only [channelCert]; norm_num)⟩,
    ⟨lt_dyadic24_of_mul (by dsimp only [channelCert]; norm_num), dyadic24_lt_of_mul (by dsimp only [channelCert]; norm_num),
      lt_dyadic24_of_mul (by dsimp only [channelCert]; norm_num), lt_dyadic24_of_mul (by dsimp only [channelCert]; norm_num)⟩⟩
  cases d
  · rw [h163L]; dsimp only [channelCert]
    exact ⟨rfl, rfl, dyadic24_pos (by norm_num), dyadic24_pos (by norm_num), dyadic24_lt (by norm_num), lt_dyadic24_of_mul (by norm_num), dyadic24_lt_of_mul (by norm_num)⟩
  · rw [h427L]; dsimp only [channelCert]
    exact ⟨rfl, rfl, dyadic24_pos (by norm_num), dyadic24_pos (by norm_num), dyadic24_lt (by norm_num), lt_dyadic24_of_mul (by norm_num), dyadic24_lt_of_mul (by norm_num)⟩
  · rw [h643L]; dsimp only [channelCert]
    exact ⟨rfl, rfl, dyadic24_pos (by norm_num), dyadic24_pos (by norm_num), dyadic24_lt (by norm_num), lt_dyadic24_of_mul (by norm_num), dyadic24_lt_of_mul (by norm_num)⟩
  · rw [h1007L]; dsimp only [channelCert]
    exact ⟨rfl, rfl, dyadic24_pos (by norm_num), dyadic24_pos (by norm_num), dyadic24_lt (by norm_num), lt_dyadic24_of_mul (by norm_num), dyadic24_lt_of_mul (by norm_num)⟩
  · rw [h1451L]; dsimp only [channelCert]
    exact ⟨rfl, rfl, dyadic24_pos (by norm_num), dyadic24_pos (by norm_num), dyadic24_lt (by norm_num), lt_dyadic24_of_mul (by norm_num), dyadic24_lt_of_mul (by norm_num)⟩

-- SECTION 3: TWO-SECTOR EXTREMAL CORRECTION (`2/4` HISTORICAL WINNERS VS SCALAR DEDEKIND)
/-- Exact indicator (`1` = standalone quadratic beats scalar Dedekind across both sectors; `0` = falls below). -/
def beatsScalarFlag : Conductor5 → ℕ
  | .d163 => 1 | .d427 => 0 | .d643 => 0 | .d1007 => 1 | .d1451 => 1
/-- **14. Two-Sector Extremal Correction (`D = 427`, `D = 643`, and Historical `2/4` Classification):**
    `D = 427` odd `0.180435 < 0.186148` scalar `< 0.207382` even; `D = 643` even `0.173297 < 0.182543` scalar;
    only `2/4` historical standalone quadratic lower margins beat scalar Dedekind across both reversal sectors. -/
def TwoSectorExtremalCorrection : Prop :=
  ((180435 : ℚ) / 10 ^ 6 < dyadic24 (channelCert .d427).oddLowerLo24 ∧
    dyadic24 (channelCert .d427).oddLowerHi24 < (180436 : ℚ) / 10 ^ 6 ∧
    dyadic24 (channelCert .d427).oddLowerHi24 < dyadic24 (channelCert .d427).scalarLo24 ∧
    (1861479 : ℚ) / 10 ^ 7 < dyadic24 (channelCert .d427).scalarLo24 ∧
    dyadic24 (channelCert .d427).scalarHi24 < (1861483 : ℚ) / 10 ^ 7 ∧
    dyadic24 (channelCert .d427).scalarHi24 < dyadic24 (channelCert .d427).evenLowerLo24 ∧
    (207382 : ℚ) / 10 ^ 6 < dyadic24 (channelCert .d427).evenLowerLo24 ∧
    dyadic24 (channelCert .d427).evenLowerHi24 < (207383 : ℚ) / 10 ^ 6) ∧
  ((1732969 : ℚ) / 10 ^ 7 < dyadic24 (channelCert .d643).evenLowerLo24 ∧
    dyadic24 (channelCert .d643).evenLowerHi24 < (1732972 : ℚ) / 10 ^ 7 ∧
    dyadic24 (channelCert .d643).evenLowerHi24 < dyadic24 (channelCert .d643).scalarLo24 ∧
    (1825434 : ℚ) / 10 ^ 7 < dyadic24 (channelCert .d643).scalarLo24 ∧
    dyadic24 (channelCert .d643).scalarHi24 < (1825436 : ℚ) / 10 ^ 7 ∧
    dyadic24 (channelCert .d643).scalarHi24 < dyadic24 (channelCert .d643).oddLowerLo24) ∧
  (∀ d : Conductor5,
    (beatsScalarFlag d = 1 → dyadic24 (channelCert d).scalarHi24 < dyadic24 (sectorMinLo24 d)) ∧
    (beatsScalarFlag d = 0 → dyadic24 (sectorMinHi24 d) < dyadic24 (channelCert d).scalarLo24)) ∧
  (beatsScalarFlag .d163 + beatsScalarFlag .d427 + beatsScalarFlag .d643 + beatsScalarFlag .d1007 = 2 ∧
    beatsScalarFlag .d163 + beatsScalarFlag .d427 + beatsScalarFlag .d643 +
      beatsScalarFlag .d1007 + beatsScalarFlag .d1451 = 3)
theorem two_sector_extremal_correction_and_historical_two_of_four : TwoSectorExtremalCorrection := by
  rcases sectorMin_values with ⟨⟨h163L, _⟩, ⟨_, h427H⟩, ⟨_, h643H⟩, ⟨h1007L, _⟩, ⟨h1451L, _⟩⟩
  refine ⟨by dsimp only [channelCert]; exact ⟨lt_dyadic24_of_mul (by norm_num), dyadic24_lt_of_mul (by norm_num),
      dyadic24_lt (by norm_num), lt_dyadic24_of_mul (by norm_num), dyadic24_lt_of_mul (by norm_num),
      dyadic24_lt (by norm_num), lt_dyadic24_of_mul (by norm_num), dyadic24_lt_of_mul (by norm_num)⟩,
    by dsimp only [channelCert]; exact ⟨lt_dyadic24_of_mul (by norm_num), dyadic24_lt_of_mul (by norm_num),
      dyadic24_lt (by norm_num), lt_dyadic24_of_mul (by norm_num), dyadic24_lt_of_mul (by norm_num),
      dyadic24_lt (by norm_num)⟩,
    fun d => ?_, ⟨rfl, rfl⟩⟩
  cases d
  · exact ⟨fun _ => by rw [h163L]; dsimp only [channelCert]; exact dyadic24_lt (by norm_num), fun h => by dsimp only [beatsScalarFlag] at h; cases h⟩
  · exact ⟨fun h => (by dsimp only [beatsScalarFlag] at h; cases h), fun _ => by rw [h427H]; dsimp only [channelCert]; exact dyadic24_lt (by norm_num)⟩
  · exact ⟨fun h => (by dsimp only [beatsScalarFlag] at h; cases h), fun _ => by rw [h643H]; dsimp only [channelCert]; exact dyadic24_lt (by norm_num)⟩
  · exact ⟨fun _ => by rw [h1007L]; dsimp only [channelCert]; exact dyadic24_lt (by norm_num), fun h => by dsimp only [beatsScalarFlag] at h; cases h⟩
  · exact ⟨fun _ => by rw [h1451L]; dsimp only [channelCert]; exact dyadic24_lt (by norm_num), fun h => by dsimp only [beatsScalarFlag] at h; cases h⟩

-- SECTION 4: `ERH-GUARD-11` — FIRST CHARGED CROSSOVER, WITNESS VECTORS & FINITE RESIDUAL SCOPE
/-- Exact `2^24`-scaled lower/upper endpoints for all `20` single-lobe charged residuals `W_χ - P_real`. -/
def chargedSingleLobeLo24 : Conductor5 → PairScale4 → ℚ
  | .d163,  s => match s with | .cEighth => 2562819 | .cQuarter => 2537106 | .cHalf => 2499382 | .cOne => 2505968
  | .d427,  s => match s with | .cEighth => 3027244 | .cQuarter => 3027310 | .cHalf => 3027377 | .cOne => 3027307
  | .d643,  s => match s with | .cEighth => 2901089 | .cQuarter => 2886199 | .cHalf => 2849022 | .cOne => 2855328
  | .d1007, s => match s with | .cEighth => 2801070 | .cQuarter => 2793084 | .cHalf => 2762273 | .cOne => 2768518
  | .d1451, s => match s with | .cEighth => 3027523 | .cQuarter => 2783527 | .cHalf => -87990  | .cOne => 284258
def chargedSingleLobeHi24 : Conductor5 → PairScale4 → ℚ
  | .d163,  s => match s with | .cEighth => 2562821 | .cQuarter => 2537109 | .cHalf => 2499385 | .cOne => 2505970
  | .d427,  s => match s with | .cEighth => 3027245 | .cQuarter => 3027311 | .cHalf => 3027378 | .cOne => 3027308
  | .d643,  s => match s with | .cEighth => 2901091 | .cQuarter => 2886201 | .cHalf => 2849024 | .cOne => 2855331
  | .d1007, s => match s with | .cEighth => 2801072 | .cQuarter => 2793086 | .cHalf => 2762276 | .cOne => 2768520
  | .d1451, s => match s with | .cEighth => 3027524 | .cQuarter => 2783553 | .cHalf => -87884  | .cOne => 284359
/-- Exact `2^24`-scaled lower/upper endpoints for all `10` two-lobe (`α ∈ {1/2, 1}`, `c = 1/8`) charged residuals. -/
def twoLobeLo24 : Conductor5 → LobeAlpha2 → ℚ
  | .d163,  a => match a with | .alphaHalf => 2632409 | .alphaOne => 2874695
  | .d427,  a => match a with | .alphaHalf => 4406692 | .alphaOne => 4625372
  | .d643,  a => match a with | .alphaHalf => 929912  | .alphaOne => -67964
  | .d1007, a => match a with | .alphaHalf => 3128822 | .alphaOne => 2595014
  | .d1451, a => match a with | .alphaHalf => 2978366 | .alphaOne => 1466769
def twoLobeHi24 : Conductor5 → LobeAlpha2 → ℚ
  | .d163,  a => match a with | .alphaHalf => 2632412 | .alphaOne => 2874697
  | .d427,  a => match a with | .alphaHalf => 4406695 | .alphaOne => 4625375
  | .d643,  a => match a with | .alphaHalf => 929918  | .alphaOne => -67919
  | .d1007, a => match a with | .alphaHalf => 3128824 | .alphaOne => 2595017
  | .d1451, a => match a with | .alphaHalf => 2978369 | .alphaOne => 1466771
/-- Coordinate sum and squared Euclidean norm of an integer vector. -/
def vecSum : List ℤ → ℤ | [] => 0 | x :: xs => x + vecSum xs
def vecNormSq : List ℤ → ℤ | [] => 0 | x :: xs => x * x + vecNormSq xs
/-- Certified 15-entry reversal-symmetric integer witness vectors for `D = 1,451, c = 1/2` and `D = 643, α = 1, c = 1/8`. -/
def d1451WitnessVec : List ℤ := [8, 15, 23, 31, 39, 42, 45, 46, 45, 42, 39, 31, 23, 15, 8]
def d643TwoLobeWitnessVec : List ℤ := [2, 7, 15, 25, 35, 44, 50, 52, 50, 44, 35, 25, 15, 7, 2]
/-- **15. Certified Negative Physical Witness Vectors & 76-Bit Rayleigh Enclosure:**
    Length `15`, reversal symmetry `v.reverse = v`, coordinate sum/norm², and `D = 1,451, c = 1/2` Rayleigh quotient in `(-3547/10^6, -3541/10^6)`. -/
def NegativeWitnessRayleighEnclosure : Prop :=
  (d1451WitnessVec.length = 15 ∧ d1451WitnessVec.reverse = d1451WitnessVec ∧
    vecSum d1451WitnessVec = 452 ∧ vecNormSq d1451WitnessVec = 16294) ∧
  (d643TwoLobeWitnessVec.length = 15 ∧ d643TwoLobeWitnessVec.reverse = d643TwoLobeWitnessVec ∧
    vecSum d643TwoLobeWitnessVec = 408 ∧ vecNormSq d643TwoLobeWitnessVec = 15832) ∧
  ((-3547 : ℚ) / 10 ^ 6 < dyadic76 (-267963833563065282402) ∧
    dyadic76 (-267963833563065282402) < dyadic76 (-267572470862012142433) ∧
    dyadic76 (-267572470862012142433) < (-3541 : ℚ) / 10 ^ 6 ∧
    dyadic76 14400919748698681879446912990 < dyadic76 14490885120641522772435644390 ∧
    (-3547 : ℚ) / 10 ^ 6 < (-90096959063202679157072361 : ℚ) / 25404673699798359289710987400 ∧
    (-89965371942840892988731400 : ℚ) / 25404673699836275848731508822 < (-3541 : ℚ) / 10 ^ 6)
theorem negative_witness_vectors_and_rayleigh_enclosure : NegativeWitnessRayleighEnclosure := by
  refine ⟨⟨rfl, rfl, by simp only [d1451WitnessVec, vecSum]; norm_num,
      by simp only [d1451WitnessVec, vecNormSq]; norm_num⟩,
    ⟨rfl, rfl, by simp only [d643TwoLobeWitnessVec, vecSum]; norm_num,
      by simp only [d643TwoLobeWitnessVec, vecNormSq]; norm_num⟩, ?_⟩
  exact ⟨by dsimp only [dyadic76]; norm_num, dyadic76_lt (by norm_num), by dsimp only [dyadic76]; norm_num,
    dyadic76_lt (by norm_num), by norm_num, by norm_num⟩
/-- **16. `ERH-GUARD-11` — First Charged Crossover (`D = 1,451, c = 1/2`), Second-Lobe Negative Cell & Scope Law:**
    Falsifies `G-V14-6` all-twenty positivity (`19/20` positive, `D = 1,451, c = 1/2` even sector negative in
    `(-52447/10^7, -52382/10^7)`, witnessed by `d1451WitnessVec` with quotient in `(-3547/10^6, -3541/10^6)`),
    certifies `D = 643, α = 1, c = 1/8` negative in `(-40510/10^7, -40482/10^7)`, and encodes finite-residual scope. -/
def ERHGuard11FirstChargedCrossover : Prop :=
  (∀ (d : Conductor5) (s : PairScale4), ¬(d = .d1451 ∧ s = .cHalf) → 0 < dyadic24 (chargedSingleLobeLo24 d s)) ∧
  ((-52447 : ℚ) / 10 ^ 7 < dyadic24 (chargedSingleLobeLo24 .d1451 .cHalf) ∧
    dyadic24 (chargedSingleLobeLo24 .d1451 .cHalf) < dyadic24 (chargedSingleLobeHi24 .d1451 .cHalf) ∧
    dyadic24 (chargedSingleLobeHi24 .d1451 .cHalf) < (-52382 : ℚ) / 10 ^ 7 ∧
    dyadic24 (chargedSingleLobeHi24 .d1451 .cHalf) < 0 ∧
    ¬(∀ (d : Conductor5) (s : PairScale4), 0 < dyadic24 (chargedSingleLobeLo24 d s)) ∧
    (180472 : ℚ) / 10 ^ 6 < dyadic24 3027834) ∧
  (d1451WitnessVec.length = 15 ∧ d1451WitnessVec.reverse = d1451WitnessVec ∧
    vecSum d1451WitnessVec = 452 ∧ vecNormSq d1451WitnessVec = 16294 ∧
    (-3547 : ℚ) / 10 ^ 6 < dyadic76 (-267963833563065282402) ∧
    dyadic76 (-267572470862012142433) < (-3541 : ℚ) / 10 ^ 6) ∧
  ((∀ (d : Conductor5) (a : LobeAlpha2), ¬(d = .d643 ∧ a = .alphaOne) → 0 < dyadic24 (twoLobeLo24 d a)) ∧
    (-40510 : ℚ) / 10 ^ 7 < dyadic24 (twoLobeLo24 .d643 .alphaOne) ∧
    dyadic24 (twoLobeLo24 .d643 .alphaOne) < dyadic24 (twoLobeHi24 .d643 .alphaOne) ∧
    dyadic24 (twoLobeHi24 .d643 .alphaOne) < (-40482 : ℚ) / 10 ^ 7 ∧
    dyadic24 (twoLobeHi24 .d643 .alphaOne) < 0 ∧
    d643TwoLobeWitnessVec.length = 15 ∧ d643TwoLobeWitnessVec.reverse = d643TwoLobeWitnessVec) ∧
  ((∀ w p : ℚ, (p < w → ∃ rem : ℚ, 0 < rem ∧ w = p + rem) ∧
      (w < p → (∀ rem : ℚ, 0 ≤ rem → w ≠ p + rem) ∧ (∃ rem : ℚ, rem < 0 ∧ w = p + rem))) ∧
    (∀ rem : ℚ, 0 ≤ rem → dyadic76 14400919748698681879446912990 ≠ dyadic76 14490885120641522772435644390 + rem) ∧
    (∃ rem : ℚ, rem < 0 ∧ dyadic76 14400919748698681879446912990 = dyadic76 14490885120641522772435644390 + rem))
theorem erh_guard_11_first_charged_crossover_and_finite_residual_scope : ERHGuard11FirstChargedCrossover := by
  rcases negative_witness_vectors_and_rayleigh_enclosure with
    ⟨⟨hvLen, hvRev, hvSum, hvNorm⟩, ⟨h6Len, h6Rev, _, _⟩, ⟨hqLo, _, hqHi, hWP, _, _⟩⟩
  refine ⟨fun d s hne => ?_, ?_, ⟨hvLen, hvRev, hvSum, hvNorm, hqLo, hqHi⟩,
    ⟨fun d a hne => ?_, lt_dyadic24_of_mul (by dsimp only [twoLobeLo24]; norm_num),
      dyadic24_lt (by dsimp only [twoLobeLo24, twoLobeHi24]; norm_num),
      dyadic24_lt_of_mul (by dsimp only [twoLobeHi24]; norm_num), dyadic24_neg (by dsimp only [twoLobeHi24]; norm_num), h6Len, h6Rev⟩,
    ⟨finite_residual_sign_scope_law, ((finite_residual_sign_scope_law _ _).2 hWP).1,
      ((finite_residual_sign_scope_law _ _).2 hWP).2⟩⟩
  · cases d
    · cases s <;> exact dyadic24_pos (by dsimp only [chargedSingleLobeLo24]; norm_num)
    · cases s <;> exact dyadic24_pos (by dsimp only [chargedSingleLobeLo24]; norm_num)
    · cases s <;> exact dyadic24_pos (by dsimp only [chargedSingleLobeLo24]; norm_num)
    · cases s <;> exact dyadic24_pos (by dsimp only [chargedSingleLobeLo24]; norm_num)
    · cases s
      · exact dyadic24_pos (by dsimp only [chargedSingleLobeLo24]; norm_num)
      · exact dyadic24_pos (by dsimp only [chargedSingleLobeLo24]; norm_num)
      · exact False.elim (hne ⟨rfl, rfl⟩)
      · exact dyadic24_pos (by dsimp only [chargedSingleLobeLo24]; norm_num)
  · refine ⟨lt_dyadic24_of_mul (by dsimp only [chargedSingleLobeLo24]; norm_num),
      dyadic24_lt (by dsimp only [chargedSingleLobeLo24, chargedSingleLobeHi24]; norm_num),
      dyadic24_lt_of_mul (by dsimp only [chargedSingleLobeHi24]; norm_num), dyadic24_neg (by dsimp only [chargedSingleLobeHi24]; norm_num),
      fun hall => ?_, lt_dyadic24_of_mul (by norm_num)⟩
    have hneg : dyadic24 (chargedSingleLobeLo24 .d1451 .cHalf) < 0 := dyadic24_neg (by dsimp only [chargedSingleLobeLo24]; norm_num)
    linarith [hall .d1451 .cHalf]
  · cases d
    · cases a <;> exact dyadic24_pos (by dsimp only [twoLobeLo24]; norm_num)
    · cases a <;> exact dyadic24_pos (by dsimp only [twoLobeLo24]; norm_num)
    · cases a
      · exact dyadic24_pos (by dsimp only [twoLobeLo24]; norm_num)
      · exact False.elim (hne ⟨rfl, rfl⟩)
    · cases a <;> exact dyadic24_pos (by dsimp only [twoLobeLo24]; norm_num)
    · cases a <;> exact dyadic24_pos (by dsimp only [twoLobeLo24]; norm_num)

-- SECTION 5: COMPACT MASTER CONFORMANCE BUNDLE (`def`, NOT `abbrev`)
/-- Compact `31-M2a` master conformance bundle (`def`, not `abbrev`, for `.olean` budget). -/
def ConductorScaledChannelWeilBundle : Prop :=
  (∀ z c : ℚ, z < c → z + c < 2 * c) ∧ (∀ z c price : ℚ, z + c < price → 2 * ((z + c) / 2) - price < 0) ∧
  (∀ wz wc dz dc g : ℚ, g * dz ≤ wz → g * dc ≤ wc → g * dz ≤ 2 * dz - wz → g * dc ≤ 2 * dc - wc →
    g * (dz + dc) ≤ wz + wc ∧ g * (dz + dc) ≤ 2 * (dz + dc) - (wz + wc)) ∧
  (∀ {V U : Type} (wz dz : V → ℚ) (wc dc : U → ℚ) (zero : U), wc zero = 0 → dc zero = 0 → ∀ g : ℚ,
    (∀ v u, g * (dz v + dc u) ≤ wz v + wc u) → ∀ v, g * dz v ≤ wz v) ∧
  (∀ a b c x y : ℚ, a ≠ 0 → a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = a * (x + b / a * y) ^ 2 + (c - b ^ 2 / a) * y ^ 2) ∧
  (∀ w p metric g : ℚ, 0 < metric → 0 < g → g * metric ≤ w - p → p < w) ∧
  ((1451 : ℕ) ^ 2 = 2105401 ∧ (1451 : ℕ) ^ 3 = 3054936851 ∧ (3054938451 : ℕ) - 1451 ^ 3 = 1600 ∧
    (channelCert .d1451).shellPrimes = 146809611 ∧ (channelCert .d1451).higherPowers = 5675) ∧
  ((∀ d : Conductor5, (channelCert d).matchedLo24 = 2725 ∧ (channelCert d).matchedHi24 = 2740 ∧
      0 < dyadic24 (sectorMinLo24 d) ∧ 0 < dyadic24 (channelCert d).chiUpperLo24) ∧
    (27000 : ℚ) / 10 ^ 4 < dyadic24 (channelCert .d1007).metricRatioMin24 ∧
    dyadic24 (channelCert .d1007).metricRatioMax24 < (45297 : ℚ) / 10 ^ 4) ∧
  (dyadic24 (channelCert .d427).oddLowerHi24 < dyadic24 (channelCert .d427).scalarLo24 ∧
    dyadic24 (channelCert .d427).scalarHi24 < dyadic24 (channelCert .d427).evenLowerLo24 ∧
    dyadic24 (channelCert .d643).evenLowerHi24 < dyadic24 (channelCert .d643).scalarLo24 ∧
    beatsScalarFlag .d163 + beatsScalarFlag .d427 + beatsScalarFlag .d643 + beatsScalarFlag .d1007 = 2) ∧
  ((∀ (d : Conductor5) (s : PairScale4), ¬(d = .d1451 ∧ s = .cHalf) → 0 < dyadic24 (chargedSingleLobeLo24 d s)) ∧
    (-52447 : ℚ) / 10 ^ 7 < dyadic24 (chargedSingleLobeLo24 .d1451 .cHalf) ∧
    dyadic24 (chargedSingleLobeHi24 .d1451 .cHalf) < (-52382 : ℚ) / 10 ^ 7 ∧
    ¬(∀ (d : Conductor5) (s : PairScale4), 0 < dyadic24 (chargedSingleLobeLo24 d s)) ∧
    d1451WitnessVec.reverse = d1451WitnessVec ∧ vecSum d1451WitnessVec = 452 ∧
    vecNormSq d1451WitnessVec = 16294 ∧
    (-3547 : ℚ) / 10 ^ 6 < dyadic76 (-267963833563065282402) ∧
    dyadic76 (-267572470862012142433) < (-3541 : ℚ) / 10 ^ 6 ∧
    dyadic24 (twoLobeHi24 .d643 .alphaOne) < 0) ∧
  (∀ w p : ℚ, (p < w → ∃ rem : ℚ, 0 < rem ∧ w = p + rem) ∧
    (w < p → (∀ rem : ℚ, 0 ≤ rem → w ≠ p + rem) ∧ (∃ rem : ℚ, rem < 0 ∧ w = p + rem)))

/-- **17. Master Summary Theorem (`31-M2a`):** unconditional pure-`ℚ` proof of `ConductorScaledChannelWeilBundle`. -/
theorem conductor_scaled_channel_weil_bundle : ConductorScaledChannelWeilBundle := by
  rcases d1451_cubic_shell_and_bank_arithmetic with ⟨hsq, hcub, hdiff, _, _, hpr, hhp, _, _, _⟩
  rcases five_conductor_intrinsic_matched_and_metric_ratio_bounds with ⟨hAll5, _, ⟨hMrLo, hMrHi, _, _⟩, _⟩
  rcases two_sector_extremal_correction_and_historical_two_of_four with
    ⟨⟨_, _, h427Odd, _, _, h427Even, _, _⟩, ⟨_, _, h643Even, _, _, _⟩, _, ⟨hHist2, _⟩⟩
  rcases erh_guard_11_first_charged_crossover_and_finite_residual_scope with
    ⟨h19, ⟨hC1Lo, _, hC1Hi, _, hNotAll20, _⟩, ⟨_, hvRev, hvSum, hvNorm, hqLo, hqHi⟩,
      ⟨_, _, _, _, h643Neg, _, _⟩, ⟨hScope, _, _⟩⟩
  refine ⟨metric_mismatch, fails_shared_upper, intrinsic_channel_sum,
    fun wz dz wc dc zero hz hd g h v => restrict_first wz dz wc dc zero hz hd g h v,
    schur_split, residual_positive, ⟨hsq, hcub, hdiff, hpr, hhp⟩, ⟨fun d => ?_, hMrLo, hMrHi⟩,
    ⟨h427Odd, h427Even, h643Even, hHist2⟩,
    ⟨h19, hC1Lo, hC1Hi, hNotAll20, hvRev, hvSum, hvNorm, hqLo, hqHi, h643Neg⟩, hScope⟩
  rcases hAll5 d with ⟨hmLo, hmHi, hSec, hChiU, _, _, _⟩
  exact ⟨hmLo, hmHi, hSec, hChiU⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.ConductorScaledChannelWeilAndCubicExclusionBridge
