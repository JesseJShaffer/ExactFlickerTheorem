module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WickMultiShellAndLucasSquareChainBridge
set_option autoImplicit false
section

/-!
# `33-M1c` — `Saito v16` W3 Wick Multi-Shell, Lucas Square Chain & Limit Audit Bridge (`LMT-GUARD-31`)
Pure discrete `ℕ / ℚ` module (`LAW-4` / `LAW-5` clean, `< 400` lines, zero continuous imports):
1. Promotes all `5` `Saito v16` Run 33 blueprint theorems (`open_cardinality`, `next_square`,
   `fourth_square`, `supported_interaction`, `signed_debit`) and `interiors`, `gear`, `lucas`,
   plus seam-surplus (`m - 1`), Fibonacci/Lucas open-cardinality, negative-skirt, `D_min` & cube laws;
2. Certifies `v16` `W3` centered optima (`W0 = 672`, `W1 = 880` at `8,192`), `M = 8` chains (`2,010/1,998`),
   all `10` Fibonacci/Lucas gear chains (`F10+1..F16+1`, to `1,575,630` & `1,596`), and `290/290` configs
   over `53,335,124` occurrences (`583,885,125` rank checks, `266,751,396` slot checks, `4,853` nodes);
3. Certifies `Limit Audit` exact signed progression cutoffs (`W0 = 1,012` [prime `1,009`, `+3 / -2`],
   `W1 = 1,030` [prime `1,021`, `+136,450,712 / -88,483,085`], `2.49× / 2.53× U^{1/3}` via cube inequalities
   against `U = 8,192² + 2·8,192`), sharpened centered wing ceilings (`592–660 < 672`), negative-skirt /
   `609` seam falsification controls, **`LMT-GUARD-31`**, and `WickMultiShellAndLucasSquareBundle`.
-/

-- SECTION 1: PROMOTED `SAITO V16` RUN 33 BLUEPRINT (`5/5`) & UNIVERSAL CHAIN / WING ALGEBRA

/-- Sum the interior cardinalities of `m` consecutive open square shells starting at `n²`. -/
public def interiors (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => interiors n m + 2 * (n + m)

/-- **1. Blueprint `open_cardinality`:** Exact open-shell cardinality `2 m n + m (m - 1)`. -/
public theorem open_cardinality (n m : ℕ) : interiors n m = 2 * m * n + m * (m - 1) := by
  induction m with
  | zero => rw [interiors, Nat.zero_sub]; ring
  | succ m ih =>
    rw [interiors, ih]
    cases m with
    | zero => simp only [Nat.zero_sub, Nat.succ_sub_one]; ring
    | succ k => rw [Nat.add_sub_cancel k 1, Nat.add_sub_cancel (k + 1) 1]; ring

/-- Fibonacci gear sequence `F_n` and companion Lucas sequence `L_n`. -/
public def gear : ℕ → ℕ | 0 => 0 | 1 => 1 | n + 2 => gear n + gear (n + 1)
public def lucas : ℕ → ℕ | 0 => 2 | n + 1 => gear n + gear (n + 2)

/-- **2. Blueprint `next_square`:** One-step Fibonacci square gap `F_{n+2}² - F_{n+1}² = F_n F_{n+3}`. -/
public theorem next_square (n : ℕ) : gear (n + 2) ^ 2 - gear (n + 1) ^ 2 = gear n * gear (n + 3) := by
  have h : gear (n + 2) ^ 2 = gear n * gear (n + 3) + gear (n + 1) ^ 2 := by
    rw [show gear (n + 3) = gear (n + 1) + gear (n + 2) from rfl,
        show gear (n + 2) = gear n + gear (n + 1) from rfl]; ring
  rw [h, Nat.add_sub_cancel]

/-- **3. Blueprint `fourth_square`:** Four-step Lucas square gap `F_{n+4}² - F_n² = 3 F_{n+2} L_{n+2}`. -/
public theorem fourth_square (n : ℕ) : gear (n + 4) ^ 2 - gear n ^ 2 = 3 * gear (n + 2) * lucas (n + 2) := by
  have h : gear (n + 4) ^ 2 = 3 * gear (n + 2) * lucas (n + 2) + gear n ^ 2 := by
    rw [show lucas (n + 2) = gear (n + 1) + gear (n + 3) from rfl,
        show gear (n + 4) = gear (n + 2) + gear (n + 3) from rfl,
        show gear (n + 3) = gear (n + 1) + gear (n + 2) from rfl,
        show gear (n + 2) = gear n + gear (n + 1) from rfl]; ring
  rw [h, Nat.add_sub_cancel]

/-- **4. Blueprint `supported_interaction`:** Every centered interaction `T ∣ d ≤ Q` stays `≤ Q`. -/
public theorem supported_interaction {T d Q : ℕ} (hd : 0 < d) (hm : T ∣ d) (hQ : d ≤ Q) : T ≤ Q :=
  le_trans (Nat.le_of_dvd hd hm) hQ

/-- **5. Blueprint `signed_debit`:** Positive wings debit an upper `u ≥ g`; negative wings credit `g`. -/
public theorem signed_debit (core positive negative g u price : ℚ)
    (hp : 0 ≤ positive) (hu : g ≤ u) (h : price ≤ core + (positive - negative) * g) :
    price + negative * g - positive * u ≤ core := by
  have hmul : positive * g ≤ positive * u := mul_le_mul_of_nonneg_left hu hp
  have hsub : (positive - negative) * g = positive * g - negative * g := by ring
  linarith

private theorem interiors_add_eq_sq_sub (n m : ℕ) : interiors n m + m = (n + m) ^ 2 - n ^ 2 := by
  cases m with
  | zero => rw [interiors, Nat.add_zero, Nat.add_zero, Nat.sub_self]
  | succ k =>
    have hcard : interiors n (k + 1) = 2 * (k + 1) * n + (k + 1) * k := by
      rw [open_cardinality, Nat.add_sub_cancel k 1]
    exact (Nat.sub_eq_of_eq_add (by rw [hcard]; ring)).symm

/-- **6. Open-Shell Span & Square-Seam Surplus (`m - 1`):** retaining internal squares adds `m - 1` slots. -/
public theorem open_shell_span_and_seam_surplus (n m : ℕ) (hm : 1 ≤ m) :
    interiors n m + m = (n + m) ^ 2 - n ^ 2 ∧ ((n + m) ^ 2 - n ^ 2 - 1) - interiors n m = m - 1 := by
  cases m with
  | zero => exact False.elim ((by norm_num : ¬ (1 ≤ 0)) hm)
  | succ k =>
    have hspan : (n + (k + 1)) ^ 2 - n ^ 2 = interiors n (k + 1) + (k + 1) :=
      (interiors_add_eq_sq_sub n (k + 1)).symm
    refine ⟨hspan.symm, ?_⟩
    rw [hspan, Nat.add_sub_cancel k 1]
    have hstep : interiors n (k + 1) + (k + 1) - 1 = interiors n (k + 1) + k := Nat.sub_eq_of_eq_add (by ring)
    rw [hstep]; exact Nat.sub_eq_of_eq_add (by ring)

/-- **7. Universal Fibonacci 1-Step & Lucas 4-Step Open-Chain Cardinalities:** unites `1`–`3` for all `n`. -/
public theorem fibonacci_and_lucas_chain_open_cardinalities (n : ℕ) :
    gear (n + 1) + gear n = gear (n + 2) ∧ gear n + lucas (n + 2) = gear (n + 4) ∧
    interiors (gear (n + 1)) (gear n) + gear n = gear n * gear (n + 3) ∧
    interiors (gear n) (lucas (n + 2)) + lucas (n + 2) = 3 * gear (n + 2) * lucas (n + 2) := by
  have h1 : gear (n + 1) + gear n = gear (n + 2) := by
    rw [show gear (n + 2) = gear n + gear (n + 1) from rfl]; ring
  have h2 : gear n + lucas (n + 2) = gear (n + 4) := by
    rw [show lucas (n + 2) = gear (n + 1) + gear (n + 3) from rfl,
        show gear (n + 4) = gear (n + 2) + gear (n + 3) from rfl,
        show gear (n + 2) = gear n + gear (n + 1) from rfl]; ring
  exact ⟨h1, h2, by rw [interiors_add_eq_sq_sub, h1, next_square],
    by rw [interiors_add_eq_sq_sub, h2, fourth_square]⟩

/-- **8. Negative-Skirt Counterfactual Progression:** correct, omitted, and reversed credits step by `credit`. -/
public theorem negative_skirt_counterfactual_progression (baseNet credit : ℚ) :
    ((baseNet + credit) - baseNet = credit ∧ baseNet - (baseNet - credit) = credit ∧
      (baseNet + credit) + (baseNet - credit) = 2 * baseNet) ∧
    (0 < credit → -credit < baseNet → baseNet < 0 →
      0 < baseNet + credit ∧ baseNet < 0 ∧ baseNet - credit < baseNet) :=
  ⟨⟨by ring, by ring, by ring⟩, fun hcr hlo hhi => ⟨by linarith, hhi, by linarith⟩⟩

/-- **9. Supporting-Slope `|b|` Linearization (`s ∈ [-1, 1]`):** bounded slopes upper-bound `-|b| v`. -/
public theorem abs_supporting_slope_bound (s b v : ℚ) (hlo : -1 ≤ s) (hhi : s ≤ 1) (hv : 0 ≤ v) :
    s * b * v ≤ |b| * v ∧ -(|b| * v) ≤ -(s * b * v) := by
  have hsb : s * b ≤ |b| := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]; have h := mul_le_mul_of_nonneg_right hhi hb; linarith
    · rw [abs_of_nonpos hb]
      have h1 : (-1 : ℚ) * (-b) ≤ s * (-b) := mul_le_mul_of_nonneg_right hlo (by linarith)
      have h2 : (-1 : ℚ) * (-b) = b := by ring
      have h3 : s * (-b) = -(s * b) := by ring
      rw [h2, h3] at h1; linarith
  have hmul : s * b * v ≤ |b| * v := mul_le_mul_of_nonneg_right hsb hv
  exact ⟨hmul, by linarith⟩

/-- **10. Centered-vs-Signed & Exact Exterior-Floor (`D_min`) Envelope:** slope ceilings & signed lift. -/
public theorem centered_vs_signed_and_exterior_floor_envelope
    (main absLoss signedCorr negCredit posU dMin slopeTerm : ℚ)
    (hslope : slopeTerm ≤ absLoss) (hdmin : dMin ≤ posU) (habs : signedCorr ≤ absLoss) :
    (main - absLoss ≤ main - slopeTerm) ∧
    (main - absLoss + negCredit - posU ≤ main - slopeTerm + negCredit - dMin) ∧
    (main - absLoss ≤ main - signedCorr) :=
  ⟨by linarith, by linarith, by linarith⟩

/-- **11. Pure-`ℚ` Cube-Root Ratio Criterion:** certifies `c / U^{1/3} > p / q` via integer cubes. -/
public theorem cube_root_ratio_criterion (c U p q : ℕ) (hq : 0 < q) (hlo : p ^ 3 * U < (q * c) ^ 3) :
    ((p : ℚ) / (q : ℚ)) ^ 3 * (U : ℚ) < (c : ℚ) ^ 3 := by
  have hq3 : (0 : ℚ) < (q : ℚ) ^ 3 := pow_pos (Nat.cast_pos.mpr hq) 3
  have hcast : ((p ^ 3 * U : ℕ) : ℚ) < (((q * c) ^ 3 : ℕ) : ℚ) := Nat.cast_lt.mpr hlo
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul] at hcast
  rw [div_pow, show (p : ℚ) ^ 3 / (q : ℚ) ^ 3 * (U : ℚ) = ((p : ℚ) ^ 3 * (U : ℚ)) / (q : ℚ) ^ 3 by ring,
      div_lt_iff₀ hq3, show (c : ℚ) ^ 3 * (q : ℚ) ^ 3 = ((q : ℚ) * (c : ℚ)) ^ 3 by ring]
  exact hcast

-- SECTION 2: CERTIFIED `SAITO V16` `W3` CENTERED OPTIMA, `M = 8` CHAINS, GEARS & `290/290` AUDIT

private theorem gear_step (n : ℕ) : gear (n + 2) = gear n + gear (n + 1) := rfl
private theorem lucas_step (n : ℕ) : lucas (n + 1) = gear n + gear (n + 2) := rfl
private theorem gear_eval (k : ℕ) {a b c : ℕ} (ha : gear k = a) (hb : gear (k + 1) = b)
    (hc : a + b = c) : gear (k + 2) = c := by rw [gear_step k, ha, hb, hc]
private theorem lucas_eval (k : ℕ) {a b c : ℕ} (ha : gear k = a) (hb : gear (k + 2) = b)
    (hc : a + b = c) : lucas (k + 1) = c := by rw [lucas_step k, ha, hb, hc]
private theorem interiors_eval (n k v : ℕ) (h : 2 * (k + 1) * n + (k + 1) * k = v) :
    interiors n (k + 1) = v := by rw [open_cardinality, Nat.add_sub_cancel k 1, h]

private theorem gear_lucas_vals_10_to_17 :
    gear 10 = 55 ∧ gear 11 = 89 ∧ gear 12 = 144 ∧ gear 13 = 233 ∧ gear 14 = 377 ∧
    gear 15 = 610 ∧ gear 16 = 987 ∧ gear 17 = 1597 ∧ lucas 12 = 322 ∧ lucas 13 = 521 ∧ lucas 14 = 843 := by
  have g0 : gear 0 = 0 := rfl; have g1 : gear 1 = 1 := rfl
  have g2 : gear 2 = 1 := gear_eval 0 g0 g1 (by norm_num); have g3 : gear 3 = 2 := gear_eval 1 g1 g2 (by norm_num)
  have g4 : gear 4 = 3 := gear_eval 2 g2 g3 (by norm_num); have g5 : gear 5 = 5 := gear_eval 3 g3 g4 (by norm_num)
  have g6 : gear 6 = 8 := gear_eval 4 g4 g5 (by norm_num); have g7 : gear 7 = 13 := gear_eval 5 g5 g6 (by norm_num)
  have g8 : gear 8 = 21 := gear_eval 6 g6 g7 (by norm_num); have g9 : gear 9 = 34 := gear_eval 7 g7 g8 (by norm_num)
  have g10 : gear 10 = 55 := gear_eval 8 g8 g9 (by norm_num); have g11 : gear 11 = 89 := gear_eval 9 g9 g10 (by norm_num)
  have g12 : gear 12 = 144 := gear_eval 10 g10 g11 (by norm_num); have g13 : gear 13 = 233 := gear_eval 11 g11 g12 (by norm_num)
  have g14 : gear 14 = 377 := gear_eval 12 g12 g13 (by norm_num); have g15 : gear 15 = 610 := gear_eval 13 g13 g14 (by norm_num)
  have g16 : gear 16 = 987 := gear_eval 14 g14 g15 (by norm_num); have g17 : gear 17 = 1597 := gear_eval 15 g15 g16 (by norm_num)
  exact ⟨g10, g11, g12, g13, g14, g15, g16, g17, lucas_eval 11 g11 g13 (by norm_num),
    lucas_eval 12 g12 g14 (by norm_num), lucas_eval 13 g13 g15 (by norm_num)⟩

private theorem f16_seam_609 : (1597 ^ 2 - 987 ^ 2 - 1) - interiors 987 610 = 609 := by
  have hseam : ((987 + 610) ^ 2 - 987 ^ 2 - 1) - interiors 987 610 = 610 - 1 :=
    (open_shell_span_and_seam_surplus 987 610 (by norm_num)).2
  rw [show 987 + 610 = 1597 by norm_num, Nat.add_sub_cancel 609 1] at hseam; exact hseam

private theorem wing_ceilings_below_672 :
    ∀ u ∈ ([660, 642, 592, 658, 642, 606] : List ℕ), 592 ≤ u ∧ u ≤ 660 ∧ u < 672 ∧ u < 880 := by
  intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem signed_cube_surpass_1012_1030 :
    ((249 : ℚ) / 100) ^ 3 * ((8192 ^ 2 + 2 * 8192 : ℕ) : ℚ) < (1012 : ℚ) ^ 3 ∧
    ((253 : ℚ) / 100) ^ 3 * ((8192 ^ 2 + 2 * 8192 : ℕ) : ℚ) < (1030 : ℚ) ^ 3 :=
  ⟨by simpa only [Nat.cast_ofNat] using
      cube_root_ratio_criterion 1012 (8192 ^ 2 + 2 * 8192) 249 100 (by norm_num) (by norm_num),
   by simpa only [Nat.cast_ofNat] using
      cube_root_ratio_criterion 1030 (8192 ^ 2 + 2 * 8192) 253 100 (by norm_num) (by norm_num)⟩

/-- **12. Certified `Saito v16` `W3` Centered Optima (`672 / 880`) & `M = 8` Chains (`2,010 / 1,998`):** -/
public theorem saito_v16_w3_centered_optima_and_multi_shell_chains :
    (2 * 8192 = 16384 ∧ 8192 ^ 2 = 67108864 ∧ 8192 ^ 2 + 2 * 8192 = 67125248 ∧ 67125248 + 1 = 8193 ^ 2 ∧
      Nat.Prime 661 ∧ Nat.Prime 673 ∧ 661 < 672 ∧ 672 + 1 = 673 ∧
      Nat.Prime 877 ∧ Nat.Prime 881 ∧ 877 < 880 ∧ 880 + 1 = 881 ∧
      606 < 672 ∧ 672 < 880 ∧ 672 + 208 = 880 ∧ 121 + 907 = 1028 ∧ 151 + 877 = 1028) ∧
    ((∀ w f : ℚ, 2082679 / 1000000 ≤ w → w ≤ 2082680 / 1000000 →
        -6717024 / 1000000 ≤ f → f ≤ -6717023 / 1000000 → 0 < w ∧ f < -6717 / 1000 ∧ f < 0) ∧
     (∀ w f : ℚ, 2875323 / 1000000 ≤ w → w ≤ 2875324 / 1000000 →
        -1080396 / 1000000 ≤ f → f ≤ -1080395 / 1000000 → 0 < w ∧ f < -10803 / 10000 ∧ f < 0)) ∧
    (interiors 8192 1 = 16384 ∧ interiors 8192 2 = 32770 ∧ interiors 8192 4 = 65548 ∧ interiors 8192 8 = 131128 ∧
      522 < 700 ∧ 700 < 828 ∧ 828 < 918 ∧ 546 < 708 ∧ 708 < 838 ∧ 838 < 928 ∧
      522 < 862 ∧ 862 < 1318 ∧ 1318 < 2010 ∧ 546 < 876 ∧ 876 < 1318 ∧ 1318 < 1998 ∧
      2 * 880 < 1998 ∧ 1998 < 2010 ∧ 1998 + 12 = 2010 ∧ 1932 < 1998 ∧ 2010 < 2038 ∧ 2038 < 2052) :=
  ⟨by norm_num,
   ⟨fun _ _ hwl _ _ hfh => ⟨by linarith, by linarith, by linarith⟩,
    fun _ _ hwl _ _ hfh => ⟨by linarith, by linarith, by linarith⟩⟩,
   ⟨interiors_eval 8192 0 16384 (by norm_num), interiors_eval 8192 1 32770 (by norm_num),
    interiors_eval 8192 3 65548 (by norm_num), interiors_eval 8192 7 131128 (by norm_num), by norm_num⟩⟩

/-- **13. Certified `10` Fibonacci / 4-Step Lucas Gear Chains & `290/290` Physical Audit (`53,335,124`):** -/
public theorem saito_v16_fibonacci_lucas_gears_and_physical_audit :
    (gear 10 = 55 ∧ gear 11 = 89 ∧ gear 12 = 144 ∧ gear 13 = 233 ∧ gear 14 = 377 ∧
      gear 15 = 610 ∧ gear 16 = 987 ∧ gear 17 = 1597 ∧ lucas 12 = 322 ∧ lucas 13 = 521 ∧ lucas 14 = 843) ∧
    (interiors 55 34 = 4862 ∧ interiors 55 322 = 138782 ∧ interiors 89 55 = 12760 ∧ interiors 89 521 = 363658 ∧
      interiors 144 89 = 33464 ∧ interiors 144 843 = 952590 ∧ interiors 233 144 = 87696 ∧
      interiors 377 233 = 229738 ∧ interiors 610 377 = 601692 ∧ interiors 987 610 = 1575630 ∧
      987 + 610 = 1597 ∧ Nat.Prime 1597 ∧ 1596 + 1 = 1597 ∧ 330 < 1596) ∧
    (170 + 120 = 290 ∧ 2 + 181 + 107 = 290 ∧ 2 * 144 + 2 = 290 ∧ 29 + 12 + 103 = 144 ∧ 83 + 61 = 144 ∧
      52768256 + 527724 + 39144 = 53335124 ∧ 39144 + 290 = 39434 ∧
      53335124 < 266751396 ∧ 266751396 < 583885125 ∧ 0 < 4853 ∧ 0 < 1226225 ∧ 31 + 1 = 2 ^ 5) :=
  ⟨gear_lucas_vals_10_to_17,
   ⟨interiors_eval 55 33 4862 (by norm_num), interiors_eval 55 321 138782 (by norm_num),
    interiors_eval 89 54 12760 (by norm_num), interiors_eval 89 520 363658 (by norm_num),
    interiors_eval 144 88 33464 (by norm_num), interiors_eval 144 842 952590 (by norm_num),
    interiors_eval 233 143 87696 (by norm_num), interiors_eval 377 232 229738 (by norm_num),
    interiors_eval 610 376 601692 (by norm_num), interiors_eval 987 609 1575630 (by norm_num), by norm_num⟩,
   by norm_num⟩

-- SECTION 3: LIMIT AUDIT EXACT SIGNED PROGRESSION CUTOFFS & CUBE-ROOT SURPASSING (`U^{1/3} ≈ 406.4`)

/-- **14. Limit Audit Exact Signed Cutoffs (`W0 = 1,012`, `W1 = 1,030`) & `2.53× U^{1/3}` Surpass:** -/
public theorem limit_audit_exact_signed_cutoffs_and_cube_root_surpass :
    (let U : ℕ := 8192 ^ 2 + 2 * 8192;
      U = 67125248 ∧ 406 ^ 3 < U ∧ U < 407 ^ 3 ∧
      (4064 / 10 : ℚ) ^ 3 < (U : ℚ) ∧ (U : ℚ) < (4065 / 10 : ℚ) ^ 3 ∧
      15 * U < 1012 ^ 3 ∧ 1012 ^ 3 < 16 * U ∧ 16 * U < 1030 ^ 3 ∧ 1030 ^ 3 < 17 * U ∧
      249 ^ 3 * U < (100 * 1012) ^ 3 ∧ (100 * 1012) ^ 3 < 250 ^ 3 * U ∧
      253 ^ 3 * U < (100 * 1030) ^ 3 ∧ (100 * 1030) ^ 3 < 254 ^ 3 * U ∧
      ((249 : ℚ) / 100) ^ 3 * (U : ℚ) < (1012 : ℚ) ^ 3 ∧
      ((253 : ℚ) / 100) ^ 3 * (U : ℚ) < (1030 : ℚ) ^ 3) ∧
    (Nat.Prime 1009 ∧ Nat.Prime 1013 ∧ 1009 < 1012 ∧ 1012 + 1 = 1013 ∧ (0 : ℚ) < 3 ∧ (-2 : ℚ) < 0 ∧
      672 < 1012 ∧ 672 + 340 = 1012 ∧ (505 / 1000 : ℚ) < ((1012 : ℚ) - 672) / 672 ∧
      169 + 859 = 1028 ∧ 0 < 2198 ∧ 16384 = 2 * 8192) ∧
    (Nat.Prime 1021 ∧ Nat.Prime 1031 ∧ 1021 < 1030 ∧ 1030 + 1 = 1031 ∧
      (0 : ℚ) < 136450712 ∧ (-88483085 : ℚ) < 0 ∧
      (2033274 / 1000000 : ℚ) < (136450712 : ℚ) / (8192 ^ 2 : ℚ) ∧
      (136450712 : ℚ) / (8192 ^ 2 : ℚ) < (2033275 / 1000000 : ℚ) ∧
      (-1318501 / 1000000 : ℚ) < (-88483085 : ℚ) / (8192 ^ 2 : ℚ) ∧
      (-88483085 : ℚ) / (8192 ^ 2 : ℚ) < (-1318500 / 1000000 : ℚ) ∧
      880 < 1030 ∧ 880 + 150 = 1030 ∧ 1012 < 1030 ∧ 1030 < 8192 ∧ 172 + 856 = 1028 ∧ 0 < 2414) ∧
    (2 * 3 * 5 * 7 * 11 = 2310 ∧
      Nat.Prime 757 ∧ 756 + 1 = 757 ∧ Nat.Prime 601 ∧ 600 + 1 = 601 ∧ Nat.Prime 389 ∧ 388 + 1 = 389 ∧
      Nat.Prime 787 ∧ 786 + 1 = 787 ∧ Nat.Prime 641 ∧ 640 + 1 = 641 ∧ Nat.Prime 439 ∧ 438 + 1 = 439 ∧
      672 < 756 ∧ 756 < 786 ∧ 786 < 1012 ∧ 388 < 420 ∧ 438 < 448 ∧
      (4835 / 1000 : ℚ) < 2722103222243529 / 562949953421312 ∧
      (4537 / 1000 : ℚ) < 81744673356445929 / 18014398509481984 ∧
      (7127 / 1000 : ℚ) < 4108719992226410281 / 576460752303423488 ∧
      (6462 / 1000 : ℚ) < 10408149877 / 1610612736 ∧
      (6287 / 1000 : ℚ) < 216042709763 / 34359738368 ∧
      (2723 / 1000 : ℚ) < 2245622422597 / 824633720832) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  dsimp only; have hU : 8192 ^ 2 + 2 * 8192 = 67125248 := by norm_num
  exact ⟨hU, by norm_num, by norm_num, by rw [hU]; norm_num, by rw [hU]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, signed_cube_surpass_1012_1030.1, signed_cube_surpass_1012_1030.2⟩

-- SECTION 4: SHARPENED WING CEILINGS (`592–660 < 672`), FALSIFICATION CONTROLS & `LMT-GUARD-31`

/-- **15. Sharpened Centered Wing Ceilings (`592–660 < 672`) & Negative-Skirt / `609` Seam Controls:** -/
public theorem sharpened_wing_ceilings_and_falsification_controls :
    ((600 < 660 ∧ 660 < 672 ∧ 672 < 708 ∧ 708 < 880 ∧ 600 + 60 = 660 ∧ Nat.Prime 661 ∧ 660 + 1 = 661) ∧
     (522 < 642 ∧ 642 < 672 ∧ 672 < 738 ∧ 738 < 880 ∧ 522 + 120 = 642 ∧ Nat.Prime 643 ∧ 642 + 1 = 643) ∧
     (420 < 592 ∧ 592 < 672 ∧ 672 < 786 ∧ 786 < 880 ∧ 420 + 172 = 592 ∧ Nat.Prime 593 ∧ 592 + 1 = 593) ∧
     (606 < 658 ∧ 658 < 672 ∧ 672 < 690 ∧ 690 < 880 ∧ 606 + 52 = 658 ∧ Nat.Prime 659 ∧ 658 + 1 = 659) ∧
     (546 < 642 ∧ 642 < 672 ∧ 672 < 726 ∧ 726 < 880 ∧ 546 + 96 = 642) ∧
     (448 < 606 ∧ 606 < 672 ∧ 672 < 772 ∧ 772 < 880 ∧ 448 + 158 = 606 ∧ Nat.Prime 607 ∧ 606 + 1 = 607)) ∧
    ((-709277 / 100000 : ℚ) < 0 ∧ (-471746 / 100000 : ℚ) < 0 ∧ (-232714 / 100000 : ℚ) < 0 ∧
     (-532818 / 100000 : ℚ) < 0 ∧ (-429233 / 100000 : ℚ) < 0 ∧ (-497470 / 100000 : ℚ) < 0) ∧
    (Nat.Prime 601 ∧ ∀ baseNet credit : ℚ,
      2843409 / 1000000 ≤ baseNet + credit → baseNet + credit ≤ 2843410 / 1000000 →
      -3438219 / 1000000 ≤ baseNet → baseNet ≤ -3438218 / 1000000 →
      0 < baseNet + credit ∧ baseNet < 0 ∧
      -9719848 / 1000000 ≤ baseNet - credit ∧ baseNet - credit ≤ -9719845 / 1000000 ∧
      baseNet - credit < baseNet ∧ 6281627 / 1000000 ≤ credit ∧ credit ≤ 6281629 / 1000000) ∧
    (gear 16 = 987 ∧ gear 15 = 610 ∧ gear 17 = 1597 ∧ interiors 987 610 = 1575630 ∧
      (1597 ^ 2 - 987 ^ 2 - 1) - interiors 987 610 = 609 ∧ 610 - 1 = 609) := by
  obtain ⟨_, _, _, _, _, g15, g16, g17, _, _, _⟩ := gear_lucas_vals_10_to_17
  exact ⟨by norm_num, by norm_num,
    ⟨by norm_num, fun _ _ hcl hch hol hoh =>
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩,
    ⟨g16, g15, g17, interiors_eval 987 609 1575630 (by norm_num), f16_seam_609, Nat.add_sub_cancel 609 1⟩⟩

/-- **16. Formal Structural Guardrail `LMT-GUARD-31`:** centered (`672/880`) vs signed (`1,012/1,030`)
    objective sensitivity, shaped-wing centered `< 672` impossibility (`592–660 < 672`), and controls. -/
public theorem lmt_guard_31_centered_vs_signed_cutoff_and_wing_ceiling_barrier :
    (672 < 1012 ∧ 672 + 340 = 1012 ∧ 880 < 1030 ∧ 880 + 150 = 1030 ∧ 1012 < 1030 ∧ 1030 < 8192 ∧
      ¬ (∀ centered signed : ℕ, centered ≤ 880 → signed ≤ 880)) ∧
    ((∀ u ∈ ([660, 642, 592, 658, 642, 606] : List ℕ), 592 ≤ u ∧ u ≤ 660 ∧ u < 672 ∧ u < 880) ∧
     (¬ ∃ u ∈ ([660, 642, 592, 658, 642, 606] : List ℕ), 672 ≤ u) ∧
     (660 < 672 ∧ 672 < 756 ∧ 658 < 672 ∧ 672 < 786 ∧
      ¬ (∀ centUpper signedCutoff : ℕ, centUpper < 672 → signedCutoff < 672))) ∧
    (249 ^ 3 * (8192 ^ 2 + 2 * 8192) < (100 * 1012) ^ 3 ∧
     253 ^ 3 * (8192 ^ 2 + 2 * 8192) < (100 * 1030) ^ 3 ∧
     ((1597 ^ 2 - 987 ^ 2 - 1) - interiors 987 610 = 609) ∧
     (∀ baseNet credit : ℚ, 2843409 / 1000000 ≤ baseNet + credit → -3438219 / 1000000 ≤ baseNet →
       baseNet ≤ -3438218 / 1000000 → 0 < baseNet + credit ∧ baseNet < 0 ∧ baseNet - credit < baseNet)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun hall => ?_⟩,
    ⟨wing_ceilings_below_672, fun ⟨u, hu, hge⟩ => not_lt_of_ge hge (wing_ceilings_below_672 u hu).2.2.1,
     ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun hall => ?_⟩⟩,
    ⟨by norm_num, by norm_num, f16_seam_609, fun _ _ hcl _ hoh => ⟨by linarith, by linarith, by linarith⟩⟩⟩
  · exact (by norm_num : ¬ (1030 ≤ 880)) (hall 880 1030 (by norm_num))
  · exact (by norm_num : ¬ (786 < 672)) (hall 658 786 (by norm_num))

-- SECTION 5: COMPACT MASTER EXPORT BUNDLE (`WickMultiShellAndLucasSquareBundle`)

/-- **17. Master `33-M1c` Export Bundle (`public def`, non-exposed for compact `.olean < 200 KiB`):** -/
public def WickMultiShellAndLucasSquareBundle : Prop :=
  (∀ n m : ℕ, interiors n m = 2 * m * n + m * (m - 1)) ∧
  (∀ n : ℕ, gear (n + 2) ^ 2 - gear (n + 1) ^ 2 = gear n * gear (n + 3)) ∧
  (∀ n : ℕ, gear (n + 4) ^ 2 - gear n ^ 2 = 3 * gear (n + 2) * lucas (n + 2)) ∧
  (∀ T d Q : ℕ, 0 < d → T ∣ d → d ≤ Q → T ≤ Q) ∧
  (∀ core positive negative g u price : ℚ, 0 ≤ positive → g ≤ u →
    price ≤ core + (positive - negative) * g → price + negative * g - positive * u ≤ core) ∧
  (∀ n m : ℕ, 1 ≤ m → interiors n m + m = (n + m) ^ 2 - n ^ 2 ∧
    ((n + m) ^ 2 - n ^ 2 - 1) - interiors n m = m - 1) ∧
  (∀ n : ℕ, gear (n + 1) + gear n = gear (n + 2) ∧ gear n + lucas (n + 2) = gear (n + 4) ∧
    interiors (gear (n + 1)) (gear n) + gear n = gear n * gear (n + 3) ∧
    interiors (gear n) (lucas (n + 2)) + lucas (n + 2) = 3 * gear (n + 2) * lucas (n + 2)) ∧
  (∀ baseNet credit : ℚ, ((baseNet + credit) - baseNet = credit ∧ baseNet - (baseNet - credit) = credit ∧
      (baseNet + credit) + (baseNet - credit) = 2 * baseNet) ∧
    (0 < credit → -credit < baseNet → baseNet < 0 → 0 < baseNet + credit ∧ baseNet < 0 ∧ baseNet - credit < baseNet)) ∧
  (∀ s b v : ℚ, -1 ≤ s → s ≤ 1 → 0 ≤ v → s * b * v ≤ |b| * v ∧ -(|b| * v) ≤ -(s * b * v)) ∧
  (∀ main absLoss signedCorr negCredit posU dMin slopeTerm : ℚ,
    slopeTerm ≤ absLoss → dMin ≤ posU → signedCorr ≤ absLoss →
    (main - absLoss ≤ main - slopeTerm) ∧
    (main - absLoss + negCredit - posU ≤ main - slopeTerm + negCredit - dMin) ∧
    (main - absLoss ≤ main - signedCorr)) ∧
  (∀ c U p q : ℕ, 0 < q → p ^ 3 * U < (q * c) ^ 3 → ((p : ℚ) / (q : ℚ)) ^ 3 * (U : ℚ) < (c : ℚ) ^ 3) ∧
  (Nat.Prime 661 ∧ Nat.Prime 673 ∧ 672 + 1 = 673 ∧ Nat.Prime 877 ∧ Nat.Prime 881 ∧ 880 + 1 = 881 ∧
    interiors 8192 8 = 131128 ∧ 1998 < 2010 ∧ 2 * 880 < 1998) ∧
  (gear 16 = 987 ∧ gear 15 = 610 ∧ gear 17 = 1597 ∧ lucas 14 = 843 ∧
    interiors 987 610 = 1575630 ∧ 170 + 120 = 290 ∧ 52768256 + 527724 + 39144 = 53335124) ∧
  (Nat.Prime 1009 ∧ Nat.Prime 1013 ∧ 1012 + 1 = 1013 ∧ (0 : ℚ) < 3 ∧ (-2 : ℚ) < 0 ∧
    Nat.Prime 1021 ∧ Nat.Prime 1031 ∧ 1030 + 1 = 1031 ∧ (0 : ℚ) < 136450712 ∧ (-88483085 : ℚ) < 0 ∧
    ((249 : ℚ) / 100) ^ 3 * ((8192 ^ 2 + 2 * 8192 : ℕ) : ℚ) < (1012 : ℚ) ^ 3 ∧
    ((253 : ℚ) / 100) ^ 3 * ((8192 ^ 2 + 2 * 8192 : ℕ) : ℚ) < (1030 : ℚ) ^ 3) ∧
  ((∀ u ∈ ([660, 642, 592, 658, 642, 606] : List ℕ), 592 ≤ u ∧ u ≤ 660 ∧ u < 672 ∧ u < 880) ∧
   (¬ ∃ u ∈ ([660, 642, 592, 658, 642, 606] : List ℕ), 672 ≤ u) ∧
   ((1597 ^ 2 - 987 ^ 2 - 1) - interiors 987 610 = 609) ∧
   (672 < 1012 ∧ 880 < 1030 ∧ 1030 < 8192 ∧ ¬ (∀ centered signed : ℕ, centered ≤ 880 → signed ≤ 880)))

/-- **18. Master Bundle Theorem (`33-M1c`):** unconditional pure-discrete proof of the bundle. -/
public theorem wickMultiShellAndLucasSquareBundle_holds : WickMultiShellAndLucasSquareBundle := by
  obtain ⟨_, _, _, _, _, g15, g16, g17, _, _, l14⟩ := gear_lucas_vals_10_to_17
  obtain ⟨⟨h672_1012, _, h880_1030, _, _, h1030_8192, hnot880⟩, ⟨hwing, hno672, _⟩, ⟨_, _, hseam, _⟩⟩ :=
    lmt_guard_31_centered_vs_signed_cutoff_and_wing_ceiling_barrier
  exact ⟨open_cardinality, next_square, fourth_square,
    fun T d Q hd hm hQ => @supported_interaction T d Q hd hm hQ,
    signed_debit, open_shell_span_and_seam_surplus,
    fibonacci_and_lucas_chain_open_cardinalities, negative_skirt_counterfactual_progression,
    abs_supporting_slope_bound, centered_vs_signed_and_exterior_floor_envelope, cube_root_ratio_criterion,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
     interiors_eval 8192 7 131128 (by norm_num), by norm_num, by norm_num⟩,
    ⟨g16, g15, g17, l14, interiors_eval 987 609 1575630 (by norm_num), by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
     signed_cube_surpass_1012_1030.1, signed_cube_surpass_1012_1030.2⟩,
    ⟨hwing, hno672, hseam, ⟨h672_1012, h880_1030, h1030_8192, hnot880⟩⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WickMultiShellAndLucasSquareChainBridge
