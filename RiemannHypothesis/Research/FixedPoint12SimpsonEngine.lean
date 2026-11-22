module

public import RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
public import RiemannHypothesis.Research.DirichletCharTuranEngine
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: ZERO-LOOKUP-TABLE `P = 10^{12}` FIXED-POINT ARITHMETIC & `exp(-x)`
-- ============================================================================

/-- Fixed-point scale `P12 = 10^{12}` for `GRH7d` certified composite Simpson integrals. -/
def P12 : ℕ := 1000000000000

/-- Conservative lower product `⌊a * b / 10^{12}⌋`. -/
def loMul12 (a b : ℕ) : ℕ := (a * b) / P12

/-- Conservative upper product `⌈a * b / 10^{12}⌉`. -/
def hiMul12 (a b : ℕ) : ℕ := (a * b + (P12 - 1)) / P12

/-- Conservative lower square `⌊a^2 / 10^{12}⌋` (single-occurrence `a ^ 2` prevents `whnf` blowup). -/
def loSq12 (a : ℕ) : ℕ := (a ^ 2) / P12

/-- Conservative upper square `⌈b^2 / 10^{12}⌉` (single-occurrence `b ^ 2` prevents `whnf` blowup). -/
def hiSq12 (b : ℕ) : ℕ := (b ^ 2 + (P12 - 1)) / P12

/-- Binary-exponentiation lower power at scale `10^{12}`. -/
def loPow12 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => P12
  | fuel + 1, a, k =>
    if k == 0 then P12
    else if k % 2 == 1 then loMul12 (loSq12 (loPow12 fuel a (k / 2))) a
    else loSq12 (loPow12 fuel a (k / 2))

/-- Binary-exponentiation upper power at scale `10^{12}`. -/
def hiPow12 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => P12
  | fuel + 1, b, k =>
    if k == 0 then P12
    else if k % 2 == 1 then hiMul12 (hiSq12 (hiPow12 fuel b (k / 2))) b
    else hiSq12 (hiPow12 fuel b (k / 2))

/-- Eight repeated conservative squarings (`x ↦ x^{256}`) at scale `10^{12}`. -/
def square8Lo12 (a : ℕ) : ℕ :=
  loSq12 (loSq12 (loSq12 (loSq12 (loSq12 (loSq12 (loSq12 (loSq12 a)))))))

/-- Eight repeated conservative upper squarings (`x ↦ x^{256}`) at scale `10^{12}`. -/
def square8Hi12 (b : ℕ) : ℕ :=
  hiSq12 (hiSq12 (hiSq12 (hiSq12 (hiSq12 (hiSq12 (hiSq12 (hiSq12 b)))))))

/-- Degree-8 Taylor bracket for `exp(w)` on `0 ≤ w ≤ 1/8` (`wHi ≤ 125000000000`) at scale `10^{12}`. -/
def expPos12_small (wLo wHi : ℕ) : ℕ × ℕ :=
  let w2l := loMul12 wLo wLo; let w3l := loMul12 w2l wLo; let w4l := loMul12 w3l wLo
  let w5l := loMul12 w4l wLo; let w6l := loMul12 w5l wLo; let w7l := loMul12 w6l wLo; let w8l := loMul12 w7l wLo
  let lo := P12 + wLo + w2l / 2 + w3l / 6 + w4l / 24 + w5l / 120 + w6l / 720 + w7l / 5040 + w8l / 40320
  let w2h := hiMul12 wHi wHi; let w3h := hiMul12 w2h wHi; let w4h := hiMul12 w3h wHi
  let w5h := hiMul12 w4h wHi; let w6h := hiMul12 w5h wHi; let w7h := hiMul12 w6h wHi; let w8h := hiMul12 w7h wHi
  let hi := P12 + wHi + (w2h + 1) / 2 + (w3h + 5) / 6 + (w4h + 23) / 24 +
    (w5h + 119) / 120 + (w6h + 719) / 720 + (w7h + 5039) / 5040 + (w8h + 40319) / 40320 + 1
  (lo, hi)

/-- Universal `P = 10^{12}` bracket for `exp(-x)` for any `x ≥ 0` via 8 squarings (`x/256 ≤ 1/8`). -/
def expNeg12_bracket (xLo xHi : ℕ) : ℕ × ℕ :=
  if Nat.ble (30 * P12) xLo then (0, 1)
  else
    let xHi_c := if Nat.ble xHi (32 * P12) then xHi else 32 * P12
    let wLo := xLo / 256
    let wHi := (xHi_c + 255) / 256
    let ep := expPos12_small wLo wHi
    let exLo := square8Lo12 ep.1
    let exHi := square8Hi12 ep.2
    let enLo := if Nat.ble xHi (32 * P12) then (P12 * P12) / exHi else 0
    let enHi := (P12 * P12 - 1) / exLo + 1
    (enLo, enHi)

private theorem P12_pos : 0 < P12 := by unfold P12; norm_num
private theorem P12_posR : (0 : ℝ) < (P12 : ℝ) := by unfold P12; norm_num

theorem loMul12_le (a b : ℕ) :
    ((loMul12 a b : ℕ) : ℝ) / (P12 : ℝ) ≤ ((a : ℝ) / (P12 : ℝ)) * ((b : ℝ) / (P12 : ℝ)) := by
  unfold loMul12
  have h : (((a * b) / P12 : ℕ) : ℝ) * (P12 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a * b) P12
  calc (((a * b) / P12 : ℕ) : ℝ) / (P12 : ℝ)
      = ((((a * b) / P12 : ℕ) : ℝ) * (P12 : ℝ)) / ((P12 : ℝ) * (P12 : ℝ)) :=
        (mul_div_mul_right _ _ P12_posR.ne').symm
    _ ≤ ((a : ℝ) * (b : ℝ)) / ((P12 : ℝ) * (P12 : ℝ)) :=
        div_le_div_of_nonneg_right h (mul_pos P12_posR P12_posR).le
    _ = ((a : ℝ) / (P12 : ℝ)) * ((b : ℝ) / (P12 : ℝ)) := by ring

theorem le_hiMul12 (a b : ℕ) :
    ((a : ℝ) / (P12 : ℝ)) * ((b : ℝ) / (P12 : ℝ)) ≤ ((hiMul12 a b : ℕ) : ℝ) / (P12 : ℝ) := by
  unfold hiMul12
  have hmod := Nat.div_add_mod (a * b + (P12 - 1)) P12
  have hlt : (a * b + (P12 - 1)) % P12 ≤ P12 - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ P12_pos)
  have hnat : a * b ≤ ((a * b + (P12 - 1)) / P12) * P12 := by
    linarith [mul_comm P12 ((a * b + (P12 - 1)) / P12)]
  have hR : (a : ℝ) * (b : ℝ) ≤ (((a * b + (P12 - 1)) / P12 : ℕ) : ℝ) * (P12 : ℝ) := by exact_mod_cast hnat
  calc ((a : ℝ) / (P12 : ℝ)) * ((b : ℝ) / (P12 : ℝ))
      = ((a : ℝ) * (b : ℝ)) / ((P12 : ℝ) * (P12 : ℝ)) := by ring
    _ ≤ ((((a * b + (P12 - 1)) / P12 : ℕ) : ℝ) * (P12 : ℝ)) / ((P12 : ℝ) * (P12 : ℝ)) :=
        div_le_div_of_nonneg_right hR (mul_pos P12_posR P12_posR).le
    _ = (((a * b + (P12 - 1)) / P12 : ℕ) : ℝ) / (P12 : ℝ) := mul_div_mul_right _ _ P12_posR.ne'

theorem loMul12_mono {a b : ℕ} {x y : ℝ}
    (hx : (a : ℝ) / (P12 : ℝ) ≤ x) (hy : (b : ℝ) / (P12 : ℝ) ≤ y) :
    ((loMul12 a b : ℕ) : ℝ) / (P12 : ℝ) ≤ x * y :=
  (loMul12_le a b).trans (mul_le_mul hx hy (div_nonneg (Nat.cast_nonneg _) P12_posR.le)
    ((div_nonneg (Nat.cast_nonneg _) P12_posR.le).trans hx))

theorem hiMul12_mono {a b : ℕ} {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (P12 : ℝ)) (hy : y ≤ (b : ℝ) / (P12 : ℝ)) :
    x * y ≤ ((hiMul12 a b : ℕ) : ℝ) / (P12 : ℝ) :=
  (mul_le_mul hx hy hy0 (hx0.trans hx)).trans (le_hiMul12 a b)

theorem loSq12_eq (a : ℕ) : loSq12 a = loMul12 a a := by unfold loSq12 loMul12; rw [sq]

theorem hiSq12_eq (b : ℕ) : hiSq12 b = hiMul12 b b := by unfold hiSq12 hiMul12; rw [sq]

theorem loPow12_le : ∀ (fuel a k : ℕ) {x : ℝ}, k < 2 ^ fuel → (a : ℝ) / (P12 : ℝ) ≤ x →
    ((loPow12 fuel a k : ℕ) : ℝ) / (P12 : ℝ) ≤ x ^ k
  | 0, a, k, x, hk, _ => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa using hk)
    subst hk0; simp [loPow12, div_self P12_posR.ne']
  | fuel + 1, a, k, x, hk, hax => by
    unfold loPow12
    by_cases hk0 : k = 0
    · subst hk0; simp [div_self P12_posR.ne']
    · have hk0b : (k == 0) = false := beq_false_of_ne hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : k / 2 < 2 ^ fuel := by
        have h2 := Nat.mul_div_le k 2
        have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        linarith
      have ih := loPow12_le fuel a (k / 2) hhalf hax
      have hsq : ((loSq12 (loPow12 fuel a (k / 2)) : ℕ) : ℝ) / (P12 : ℝ) ≤
          x ^ (2 * (k / 2)) := by
        rw [loSq12_eq, two_mul, pow_add]; exact loMul12_mono ih ih
      have hdm := Nat.div_add_mod k 2
      have hlt2 := Nat.mod_lt k (by norm_num : 0 < 2)
      rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hm0 | hm1
      · have h0 : k % 2 = 0 := Nat.lt_one_iff.mp hm0
        simp only [h0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rwa [show 2 * (k / 2) = k by linarith] at hsq
      · simp only [hm1, beq_self_eq_true, ↓reduceIte]
        have hpow : x ^ (2 * (k / 2)) * x = x ^ k := by rw [← pow_succ, show 2 * (k / 2) + 1 = k by linarith]
        exact hpow ▸ loMul12_mono hsq hax

theorem hiPow12_ge : ∀ (fuel b k : ℕ) {x : ℝ}, k < 2 ^ fuel → 0 ≤ x → x ≤ (b : ℝ) / (P12 : ℝ) →
    x ^ k ≤ ((hiPow12 fuel b k : ℕ) : ℝ) / (P12 : ℝ)
  | 0, b, k, x, hk, _, _ => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa using hk)
    subst hk0; simp [hiPow12, div_self P12_posR.ne']
  | fuel + 1, b, k, x, hk, hx0, hbx => by
    unfold hiPow12
    by_cases hk0 : k = 0
    · subst hk0; simp [div_self P12_posR.ne']
    · have hk0b : (k == 0) = false := beq_false_of_ne hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : k / 2 < 2 ^ fuel := by
        have h2 := Nat.mul_div_le k 2
        have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        linarith
      have ih := hiPow12_ge fuel b (k / 2) hhalf hx0 hbx
      have hsq : x ^ (2 * (k / 2)) ≤
          ((hiSq12 (hiPow12 fuel b (k / 2)) : ℕ) : ℝ) / (P12 : ℝ) := by
        rw [hiSq12_eq, two_mul, pow_add]; exact hiMul12_mono (pow_nonneg hx0 _) (pow_nonneg hx0 _) ih ih
      have hdm := Nat.div_add_mod k 2
      have hlt2 := Nat.mod_lt k (by norm_num : 0 < 2)
      rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hm0 | hm1
      · have h0 : k % 2 = 0 := Nat.lt_one_iff.mp hm0
        simp only [h0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rwa [show 2 * (k / 2) = k by linarith] at hsq
      · simp only [hm1, beq_self_eq_true, ↓reduceIte]
        have hpow : x ^ k = x ^ (2 * (k / 2)) * x := by rw [← pow_succ, show 2 * (k / 2) + 1 = k by linarith]
        exact hpow ▸ hiMul12_mono (pow_nonneg hx0 _) hx0 hsq hbx

theorem expPos12_small_sound {wLo wHi : ℕ} {w : ℝ} (hwHi : wHi ≤ 125000000000)
    (hlo : (wLo : ℝ) / (P12 : ℝ) ≤ w) (hhi : w ≤ (wHi : ℝ) / (P12 : ℝ)) :
    let p := expPos12_small wLo wHi
    P12 ≤ p.1 ∧ (p.1 : ℝ) / (P12 : ℝ) ≤ Real.exp w ∧ Real.exp w ≤ (p.2 : ℝ) / (P12 : ℝ) := by
  dsimp only [expPos12_small]
  have hw0 : 0 ≤ w := (div_nonneg (Nat.cast_nonneg _) P12_posR.le).trans hlo
  have hw_le8 : w ≤ 1 / 8 := hhi.trans (by
    have hR : (wHi : ℝ) ≤ 125000000000 := by exact_mod_cast hwHi
    unfold P12; linarith)
  have hdivL : ∀ (a d : ℕ) (y : ℝ), 0 < d → (a : ℝ) / (P12 : ℝ) ≤ y → ((a / d : ℕ) : ℝ) / (P12 : ℝ) ≤ y / (d : ℝ) := by
    intro a d y hd hay
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 : ((a / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a d
    rw [le_div_iff₀ hdR]; rw [div_le_iff₀ P12_posR] at hay; rw [div_mul_eq_mul_div, div_le_iff₀ P12_posR]; nlinarith
  have hdivH : ∀ (b d : ℕ) (y : ℝ), 0 < d → y ≤ (b : ℝ) / (P12 : ℝ) →
      y / (d : ℝ) ≤ (((b + (d - 1)) / d : ℕ) : ℝ) / (P12 : ℝ) := by
    intro b d y hd hby
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hmod := Nat.div_add_mod (b + (d - 1)) d
    have hlt : (b + (d - 1)) % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hd)
    have hnat : b ≤ ((b + (d - 1)) / d) * d := by linarith [mul_comm d ((b + (d - 1)) / d)]
    have hR : (b : ℝ) ≤ (((b + (d - 1)) / d : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ hdR]; rw [le_div_iff₀ P12_posR] at hby; rw [div_mul_eq_mul_div, le_div_iff₀ P12_posR]; nlinarith
  have hpowL : ∀ (a k : ℕ), (a : ℝ) / (P12 : ℝ) ≤ w ^ k → ((loMul12 a wLo : ℕ) : ℝ) / (P12 : ℝ) ≤ w ^ (k + 1) :=
    fun a k ha => (pow_succ w k) ▸ loMul12_mono ha hlo
  have hpowH : ∀ (b k : ℕ), w ^ k ≤ (b : ℝ) / (P12 : ℝ) → w ^ (k + 1) ≤ ((hiMul12 b wHi : ℕ) : ℝ) / (P12 : ℝ) :=
    fun b k hb => (pow_succ w k) ▸ hiMul12_mono (pow_nonneg hw0 k) hw0 hb hhi
  have hp1L : (wLo : ℝ) / (P12 : ℝ) ≤ w ^ 1 := by simpa using hlo
  have hp2L := hpowL _ 1 hp1L; have hp3L := hpowL _ 2 hp2L; have hp4L := hpowL _ 3 hp3L
  have hp5L := hpowL _ 4 hp4L; have hp6L := hpowL _ 5 hp5L; have hp7L := hpowL _ 6 hp6L; have hp8L := hpowL _ 7 hp7L
  have hp1H : w ^ 1 ≤ (wHi : ℝ) / (P12 : ℝ) := by simpa using hhi
  have hp2H := hpowH _ 1 hp1H; have hp3H := hpowH _ 2 hp2H; have hp4H := hpowH _ 3 hp3H
  have hp5H := hpowH _ 4 hp4H; have hp6H := hpowH _ 5 hp5H; have hp7H := hpowH _ 6 hp6H; have hp8H := hpowH _ 7 hp7H
  have hP12_ge : P12 ≤ P12 + wLo + loMul12 wLo wLo / 2 + loMul12 (loMul12 wLo wLo) wLo / 6 +
      loMul12 (loMul12 (loMul12 wLo wLo) wLo) wLo / 24 +
      loMul12 (loMul12 (loMul12 (loMul12 wLo wLo) wLo) wLo) wLo / 120 +
      loMul12 (loMul12 (loMul12 (loMul12 (loMul12 wLo wLo) wLo) wLo) wLo) wLo / 720 +
      loMul12 (loMul12 (loMul12 (loMul12 (loMul12 (loMul12 wLo wLo) wLo) wLo) wLo) wLo) wLo / 5040 +
      loMul12 (loMul12 (loMul12 (loMul12 (loMul12 (loMul12 (loMul12 wLo wLo) wLo) wLo) wLo) wLo) wLo) wLo / 40320 :=
    ((((((((Nat.le_add_right P12 _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  refine ⟨hP12_ge, ?_, ?_⟩
  · have hsum := Real.sum_le_exp_of_nonneg hw0 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hsum
    have d2 := hdivL _ 2 _ (by norm_num) hp2L; have d3 := hdivL _ 6 _ (by norm_num) hp3L
    have d4 := hdivL _ 24 _ (by norm_num) hp4L; have d5 := hdivL _ 120 _ (by norm_num) hp5L
    have d6 := hdivL _ 720 _ (by norm_num) hp6L; have d7 := hdivL _ 5040 _ (by norm_num) hp7L
    have d8 := hdivL _ 40320 _ (by norm_num) hp8L
    have hP1 : (P12 : ℝ) / (P12 : ℝ) = 1 := div_self P12_posR.ne'
    push_cast at d2 d3 d4 d5 d6 d7 d8 ⊢; simp only [add_div]; norm_num at hsum
    linarith [hP1, hlo, d2, d3, d4, d5, d6, d7, d8, hsum]
  · have hbd := Real.exp_bound (x := w) (by rw [abs_of_nonneg hw0]; linarith) (n := 9) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hbd
    have hrem : |w| ^ 9 * (↑(9 + 1) / ((Nat.factorial 9 : ℝ) * 9)) ≤ 1 / (P12 : ℝ) := by
      rw [abs_of_nonneg hw0]
      have hpow9 : w ^ 9 ≤ (1 / 8 : ℝ) ^ 9 := pow_le_pow_left₀ hw0 hw_le8 9
      unfold P12; push_cast; norm_num [Nat.factorial] at hpow9 ⊢; linarith
    have hup : Real.exp w ≤ 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 + w ^ 5 / 120 +
        w ^ 6 / 720 + w ^ 7 / 5040 + w ^ 8 / 40320 + 1 / (P12 : ℝ) := by
      have h1 := (abs_le.mp hbd).2; norm_num [Nat.factorial] at h1 hrem ⊢; linarith
    have d2 := hdivH _ 2 _ (by norm_num) hp2H; have d3 := hdivH _ 6 _ (by norm_num) hp3H
    have d4 := hdivH _ 24 _ (by norm_num) hp4H; have d5 := hdivH _ 120 _ (by norm_num) hp5H
    have d6 := hdivH _ 720 _ (by norm_num) hp6H; have d7 := hdivH _ 5040 _ (by norm_num) hp7H
    have d8 := hdivH _ 40320 _ (by norm_num) hp8H
    have hP1 : (P12 : ℝ) / (P12 : ℝ) = 1 := div_self P12_posR.ne'
    push_cast at d2 d3 d4 d5 d6 d7 d8 ⊢; simp only [add_div]
    linarith [hP1, hhi, d2, d3, d4, d5, d6, d7, d8, hup]

private theorem square8Lo12_sound {a : ℕ} {y : ℝ} (ha : P12 ≤ a) (h : (a : ℝ) / (P12 : ℝ) ≤ y) :
    P12 ≤ square8Lo12 a ∧ ((square8Lo12 a : ℕ) : ℝ) / (P12 : ℝ) ≤ y ^ 256 := by
  have hstep : ∀ {u : ℕ} {z : ℝ}, P12 ≤ u → (u : ℝ) / (P12 : ℝ) ≤ z →
      P12 ≤ loSq12 u ∧ ((loSq12 u : ℕ) : ℝ) / (P12 : ℝ) ≤ z ^ 2 := fun {u z} hu hz => by
    rw [loSq12_eq]
    exact ⟨(Nat.le_div_iff_mul_le P12_pos).mpr (Nat.mul_le_mul hu hu), by rw [sq]; exact loMul12_mono hz hz⟩
  unfold square8Lo12
  obtain ⟨p1, r1⟩ := hstep ha h
  obtain ⟨p2, r2⟩ := hstep p1 r1
  obtain ⟨p3, r3⟩ := hstep p2 r2
  obtain ⟨p4, r4⟩ := hstep p3 r3
  obtain ⟨p5, r5⟩ := hstep p4 r4
  obtain ⟨p6, r6⟩ := hstep p5 r5
  obtain ⟨p7, r7⟩ := hstep p6 r6
  obtain ⟨p8, r8⟩ := hstep p7 r7
  refine ⟨p8, r8.trans_eq (by ring)⟩

private theorem square8Hi12_sound {b : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (h : y ≤ (b : ℝ) / (P12 : ℝ)) :
    y ^ 256 ≤ ((square8Hi12 b : ℕ) : ℝ) / (P12 : ℝ) := by
  have hstep : ∀ {u : ℕ} {z : ℝ}, 0 ≤ z → z ≤ (u : ℝ) / (P12 : ℝ) →
      z ^ 2 ≤ ((hiSq12 u : ℕ) : ℝ) / (P12 : ℝ) := fun {u z} hz0 hz => by
    rw [hiSq12_eq, sq]; exact hiMul12_mono hz0 hz0 hz hz
  unfold square8Hi12
  have r1 := hstep hy0 h
  have r2 := hstep (sq_nonneg _) r1
  have r3 := hstep (sq_nonneg _) r2
  have r4 := hstep (sq_nonneg _) r3
  have r5 := hstep (sq_nonneg _) r4
  have r6 := hstep (sq_nonneg _) r5
  have r7 := hstep (sq_nonneg _) r6
  have r8 := hstep (sq_nonneg _) r7
  exact (show y ^ 256 = (((((((y ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 by ring) ▸ r8

/-- Soundness of `expNeg12_bracket`: for ALL `0 ≤ xLo / P12 ≤ x ≤ xHi / P12`,
    `enLo / P12 ≤ exp(-x) ≤ enHi / P12`! -/
theorem expNeg12_bracket_sound {xLo xHi : ℕ} {x : ℝ}
    (hxLo : (xLo : ℝ) / (P12 : ℝ) ≤ x) (hxHi : x ≤ (xHi : ℝ) / (P12 : ℝ)) :
    let p := expNeg12_bracket xLo xHi
    (p.1 : ℝ) / (P12 : ℝ) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ (p.2 : ℝ) / (P12 : ℝ) := by
  unfold expNeg12_bracket
  by_cases h30 : Nat.ble (30 * P12) xLo = true
  · simp only [h30, ↓reduceIte]
    have hge30 : 30 * P12 ≤ xLo := Nat.le_of_ble_eq_true h30
    have hx30 : (30 : ℝ) ≤ x := by
      have hR : (30 * P12 : ℝ) ≤ (xLo : ℝ) := by exact_mod_cast hge30
      have : (30 : ℝ) ≤ (xLo : ℝ) / (P12 : ℝ) := by rw [le_div_iff₀ P12_posR]; linarith
      linarith
    refine ⟨by simp; exact (Real.exp_pos _).le, ?_⟩
    have he30 : Real.exp (-x) ≤ Real.exp (-30) := Real.exp_le_exp.mpr (by linarith)
    have h30_pow : Real.exp (-30) = (Real.exp (-2)) ^ 15 := by
      rw [show (-30 : ℝ) = (15 : ℕ) * (-2) by norm_num, Real.exp_natCast_mul]
    have he2 : Real.exp (-2) ≤ 100 / 738 := by
      rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) exp_two_ge_738).trans (by norm_num)
    have hbd : ((100 / 738 : ℝ)) ^ 15 ≤ 1 / (P12 : ℝ) := by unfold P12; norm_num
    exact he30.trans (h30_pow ▸ (pow_le_pow_left₀ (Real.exp_pos _).le he2 15).trans (by simpa using hbd))
  · simp only [Bool.eq_false_iff.mpr h30, Bool.false_eq_true, ↓reduceIte]
    set xHi_c := if Nat.ble xHi (32 * P12) = true then xHi else 32 * P12
    have hxHi_c_le : xHi_c ≤ 32 * P12 := by
      dsimp only [xHi_c]; split_ifs with h32
      · exact Nat.le_of_ble_eq_true h32
      · exact le_rfl
    have hwHi_le : (xHi_c + 255) / 256 ≤ 125000000000 := by
      have h1 : xHi_c + 255 ≤ 32 * P12 + 255 := Nat.add_le_add_right hxHi_c_le 255
      exact (Nat.div_le_div_right h1).trans (by unfold P12; norm_num)
    set wLo := xLo / 256; set wHi := (xHi_c + 255) / 256
    have hwLo_le : (wLo : ℝ) / (P12 : ℝ) ≤ x / 256 := by
      have h1 : ((xLo / 256 : ℕ) : ℝ) * 256 ≤ (xLo : ℝ) := by exact_mod_cast Nat.div_mul_le_self xLo 256
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]; rw [div_le_iff₀ P12_posR] at hxLo
      rw [div_mul_eq_mul_div, div_le_iff₀ P12_posR]; nlinarith
    have hx_min_wHi : min x 32 / 256 ≤ (wHi : ℝ) / (P12 : ℝ) := by
      have hmin_le : min x 32 ≤ (xHi_c : ℝ) / (P12 : ℝ) := by
        dsimp only [xHi_c]; split_ifs with h32
        · exact (min_le_left x 32).trans hxHi
        · exact (min_le_right x 32).trans (by push_cast; rw [mul_div_cancel_right₀ _ P12_posR.ne'])
      have hmod := Nat.div_add_mod (xHi_c + 255) 256
      have hlt : (xHi_c + 255) % 256 ≤ 255 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by norm_num : 0 < 256))
      have hnat : xHi_c ≤ ((xHi_c + 255) / 256) * 256 := by linarith [mul_comm 256 ((xHi_c + 255) / 256)]
      have hR : (xHi_c : ℝ) ≤ (wHi : ℝ) * 256 := by exact_mod_cast hnat
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 256)]; rw [le_div_iff₀ P12_posR] at hmin_le
      rw [div_mul_eq_mul_div, le_div_iff₀ P12_posR]; nlinarith
    have hwLo_le_min : (wLo : ℝ) / (P12 : ℝ) ≤ min x 32 / 256 := by
      have hlt30 : xLo < 30 * P12 := Nat.lt_of_not_ge fun hge => h30 (Nat.ble_eq_true_of_le hge)
      have hxLo_32 : (wLo : ℝ) / (P12 : ℝ) ≤ 32 / 256 := by
        have h1 : (wLo : ℝ) * 256 ≤ (xLo : ℝ) := by exact_mod_cast Nat.div_mul_le_self xLo 256
        have h2 : (xLo : ℝ) ≤ 30 * (P12 : ℝ) := by exact_mod_cast hlt30.le
        rw [div_le_iff₀ P12_posR]; nlinarith
      rcases le_total x 32 with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    have hep := expPos12_small_sound hwHi_le hwLo_le_min hx_min_wHi
    have hsqLo := square8Lo12_sound hep.1 (hep.2.1.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_left x 32) (by norm_num))))
    have hexp_256 : ∀ t : ℝ, Real.exp t = (Real.exp (t / 256)) ^ 256 := fun t => by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hexLo_le : ((square8Lo12 (expPos12_small wLo wHi).1 : ℕ) : ℝ) / (P12 : ℝ) ≤ Real.exp x :=
      hsqLo.2.trans_eq (hexp_256 x).symm
    have hexLo_pos : 0 < square8Lo12 (expPos12_small wLo wHi).1 := lt_of_lt_of_le P12_pos hsqLo.1
    rw [Real.exp_neg]
    constructor
    · split_ifs with h32
      · have hx_le32 : x ≤ 32 := hxHi.trans (by
          have hR : (xHi : ℝ) ≤ 32 * (P12 : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h32
          rw [div_le_iff₀ P12_posR]; linarith)
        have hep' := hep; rw [min_eq_left hx_le32] at hep'
        have hsqHi := square8Hi12_sound (Real.exp_pos _).le hep'.2.2
        have hexHi_ge : Real.exp x ≤ ((square8Hi12 (expPos12_small wLo wHi).2 : ℕ) : ℝ) / (P12 : ℝ) :=
          (hexp_256 x).symm ▸ hsqHi
        set dH := square8Hi12 (expPos12_small wLo wHi).2
        have hdH_pos : (0 : ℝ) < (dH : ℝ) / (P12 : ℝ) := lt_of_lt_of_le (Real.exp_pos x) hexHi_ge
        have hR : (((P12 * P12) / dH : ℕ) : ℝ) * (dH : ℝ) ≤ (P12 : ℝ) * (P12 : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (P12 * P12) dH
        have hinv : (((P12 * P12) / dH : ℕ) : ℝ) / (P12 : ℝ) ≤ ((dH : ℝ) / (P12 : ℝ))⁻¹ := by
          rw [← one_div, le_div_iff₀ hdH_pos]; rw [div_mul_div_comm, div_le_iff₀ (mul_pos P12_posR P12_posR)]; linarith
        exact hinv.trans (inv_anti₀ (Real.exp_pos x) hexHi_ge)
      · simp; exact (Real.exp_pos _).le
    · set dL := square8Lo12 (expPos12_small wLo wHi).1
      have hdL_posR : (0 : ℝ) < (dL : ℝ) / (P12 : ℝ) := div_pos (Nat.cast_pos.mpr hexLo_pos) P12_posR
      have hmod := Nat.div_add_mod (P12 * P12 - 1) dL
      have hlt : (P12 * P12 - 1) % dL ≤ dL - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hexLo_pos)
      have hP2_pos : 1 ≤ P12 * P12 := by unfold P12; norm_num
      have hnat : P12 * P12 ≤ ((P12 * P12 - 1) / dL + 1) * dL := by
        have h1 : P12 * P12 - 1 + 1 = P12 * P12 := Nat.sub_add_cancel hP2_pos
        have h2 : dL - 1 + 1 = dL := Nat.sub_add_cancel hexLo_pos
        linarith [mul_comm dL ((P12 * P12 - 1) / dL)]
      have hR : (P12 : ℝ) * (P12 : ℝ) ≤ ((((P12 * P12 - 1) / dL + 1) : ℕ) : ℝ) * (dL : ℝ) := by exact_mod_cast hnat
      have hinv : ((dL : ℝ) / (P12 : ℝ))⁻¹ ≤ ((((P12 * P12 - 1) / dL + 1) : ℕ) : ℝ) / (P12 : ℝ) := by
        rw [← one_div, div_le_iff₀ hdL_posR]; rw [div_mul_div_comm, le_div_iff₀ (mul_pos P12_posR P12_posR)]; linarith
      exact (inv_anti₀ hdL_posR hexLo_le).trans hinv

-- ============================================================================
-- SECTION 2: COMPOSITE SIMPSON ACCUMULATOR & ROW-0 CUBIC DEFICIT-JUMP CERTIFIER
-- ============================================================================

/-- Exact Simpson weight `1, 4, 2, 4, ..., 2, 4, 1` for node `i ∈ {0, ..., 2N}`. -/
def simpWeight (N i : ℕ) : ℕ :=
  if i == 0 || i == 2 * N then 1 else if i % 2 == 1 then 4 else 2

/-- Structurally-recursive balanced binary-tree weighted sum `∑_{i=start}^{start+len-1} simpWeight N i * g i`
    (depth `≤ fuel`, 100% kernel-reducible by `rfl` well inside default `maxRecDepth = 512`). -/
def simpRangeSum (N : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, start, len => if len == 0 then 0 else simpWeight N start * g start
  | fuel + 1, start, len =>
    if len == 0 then 0
    else if len == 1 then simpWeight N start * g start
    else
      let half := len / 2
      simpRangeSum N g fuel start half + simpRangeSum N g fuel (start + half) (len - half)

private theorem simpRangeSum_eq_finset (N : ℕ) (g : ℕ → ℕ) :
    ∀ (fuel start len : ℕ), len ≤ 2 ^ fuel →
      (simpRangeSum N g fuel start len : ℝ) =
        ∑ i ∈ Finset.Ico start (start + len), (simpWeight N i : ℝ) * (g i : ℝ)
  | 0, start, len, hlen => by
    unfold simpRangeSum
    have hle1 : len ≤ 1 := by simpa using hlen
    rcases Nat.le_iff_lt_or_eq.mp hle1 with hlt | rfl
    · have h0 : len = 0 := Nat.lt_one_iff.mp hlt
      subst h0; simp
    · simp
  | fuel + 1, start, len, hlen => by
    unfold simpRangeSum
    by_cases h0 : len = 0
    · subst h0; simp
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : len = 1
      · subst h1; simp
      · have h1b : (len == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte]
        have hdm := Nat.div_add_mod len 2
        have hlt2 := Nat.mod_lt len (by norm_num : 0 < 2)
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        have hhalf_le : len / 2 ≤ 2 ^ fuel := Nat.div_le_of_le_mul (hpow ▸ hlen)
        have hhalf_le_len : len / 2 ≤ len := Nat.div_le_self len 2
        have hrem_le : len - len / 2 ≤ 2 ^ fuel := by
          have h1' : len / 2 + len % 2 ≤ 2 ^ fuel := by
            rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hm0 | hm1
            · have hm : len % 2 = 0 := Nat.lt_one_iff.mp hm0; rw [hm, add_zero]; exact hhalf_le
            · rw [hm1]
              have hlt : 2 * (len / 2) < 2 * 2 ^ fuel := by linarith
              exact Nat.lt_of_mul_lt_mul_left hlt
          have hsub : len - len / 2 = len / 2 + len % 2 := by zify [hhalf_le_len]; linarith
          rw [hsub]; exact h1'
        have ih1 := simpRangeSum_eq_finset N g fuel start (len / 2) hhalf_le
        have ih2 := simpRangeSum_eq_finset N g fuel (start + len / 2) (len - len / 2) hrem_le
        have hend : start + len / 2 + (len - len / 2) = start + len := by zify [hhalf_le_len]; ring
        rw [Nat.cast_add, ih1, ih2, hend]
        exact Finset.sum_Ico_consecutive _ (Nat.le_add_right start (len / 2)) (Nat.add_le_add_left hhalf_le_len start)

private theorem compositeSimpson_sum_eq (f : ℝ → ℝ) (h : ℝ) :
    ∀ M : ℕ, 1 ≤ M →
      (∑ j ∈ Finset.range M, (f (2 * (j : ℝ) * h) + 4 * f ((2 * (j : ℝ) + 1) * h) + f ((2 * (j : ℝ) + 2) * h))) =
      ∑ i ∈ Finset.range (2 * M + 1), (simpWeight M i : ℝ) * f ((i : ℝ) * h)
  | 0, hM => False.elim (by linarith)
  | 1, _ => by
    simp only [Nat.reduceMul, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    unfold simpWeight; norm_num
  | k + 2, _ => by
    have hprev := compositeSimpson_sum_eq f h (k + 1) (Nat.succ_pos k)
    rw [Finset.sum_range_succ, hprev]
    conv_rhs => rw [show 2 * (k + 2) + 1 = (2 * (k + 1) + 1) + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range (2 * (k + 1) + 1), (simpWeight (k + 2) i : ℝ) * f ((i : ℝ) * h) =
        (∑ i ∈ Finset.range (2 * (k + 1)), (simpWeight (k + 1) i : ℝ) * f ((i : ℝ) * h)) +
        2 * f ((2 * (k + 1) : ℕ) * h) := by
      rw [Finset.sum_range_succ]
      have hcon : ∑ i ∈ Finset.range (2 * (k + 1)), (simpWeight (k + 2) i : ℝ) * f ((i : ℝ) * h) =
          ∑ i ∈ Finset.range (2 * (k + 1)), (simpWeight (k + 1) i : ℝ) * f ((i : ℝ) * h) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hilt : i < 2 * (k + 1) := Finset.mem_range.mp hi
        have hne1 : (i == 2 * (k + 1)) = false := beq_false_of_ne (by linarith)
        have hne2 : (i == 2 * (k + 2)) = false := beq_false_of_ne (by linarith)
        unfold simpWeight; simp [hne1, hne2]
      have hmid : simpWeight (k + 2) (2 * (k + 1)) = 2 := by
        unfold simpWeight
        have hne0 : (2 * (k + 1) == 0) = false := beq_false_of_ne (by linarith)
        have hneE : (2 * (k + 1) == 2 * (k + 2)) = false := beq_false_of_ne (by linarith)
        have hmod : (2 * (k + 1)) % 2 = 0 := Nat.mul_mod_right 2 (k + 1)
        simp [hne0, hneE, hmod]
      rw [hcon, hmid]; norm_num
    have hprev_split : ∑ i ∈ Finset.range (2 * (k + 1) + 1), (simpWeight (k + 1) i : ℝ) * f ((i : ℝ) * h) =
        (∑ i ∈ Finset.range (2 * (k + 1)), (simpWeight (k + 1) i : ℝ) * f ((i : ℝ) * h)) +
        1 * f ((2 * (k + 1) : ℕ) * h) := by
      rw [Finset.sum_range_succ]
      have hend : simpWeight (k + 1) (2 * (k + 1)) = 1 := by unfold simpWeight; simp
      rw [hend]; norm_num
    have hoddW : simpWeight (k + 2) (2 * (k + 1) + 1) = 4 := by
      unfold simpWeight
      have hne0 : (2 * (k + 1) + 1 == 0) = false := beq_false_of_ne (by linarith)
      have hneE : (2 * (k + 1) + 1 == 2 * (k + 2)) = false := beq_false_of_ne (by linarith)
      have hmod : (2 * (k + 1) + 1) % 2 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right]
      simp [hne0, hneE, hmod]
    have hendW : simpWeight (k + 2) (2 * (k + 1) + 2) = 1 := by
      unfold simpWeight
      have heq : 2 * (k + 1) + 2 = 2 * (k + 2) := by ring
      rw [heq]; simp
    rw [hsplit, hprev_split, hoddW, hendW]; push_cast; ring

/-- Algebraic identity: `compositeSimpson f B N = (h/3) * ∑_{i=0}^{2N} simpWeight N i * f (i * h)`. -/
theorem compositeSimpson_eq_weighted_sum (f : ℝ → ℝ) {B : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    let h := B / (2 * (N : ℝ))
    compositeSimpson f B N = (h / 3) * ∑ i ∈ Finset.range (2 * N + 1), (simpWeight N i : ℝ) * f ((i : ℝ) * h) := by
  dsimp only; unfold compositeSimpson; dsimp only
  rw [← Finset.mul_sum, compositeSimpson_sum_eq f _ N hN]

/-- Soundness of `P = 10^{12}` integer Simpson enclosure for `compositeSimpson f B N`
    using the balanced binary-tree `simpRangeSum` (depth `≤ fuel`). -/
theorem compositeSimpson_bracket12 {f : ℝ → ℝ} {B : ℝ} {N hN fuel : ℕ}
    (hN1 : 1 ≤ N) (hfuel : 2 * N + 1 ≤ 2 ^ fuel)
    (hh : B / (2 * (N : ℝ)) = (hN : ℝ) / (P12 : ℝ))
    (gLo gHi : ℕ → ℕ)
    (hpts : ∀ i ≤ 2 * N, (gLo i : ℝ) / (P12 : ℝ) ≤ f ((i : ℝ) * ((hN : ℝ) / (P12 : ℝ))) ∧
      f ((i : ℝ) * ((hN : ℝ) / (P12 : ℝ))) ≤ (gHi i : ℝ) / (P12 : ℝ)) :
    let sLo := (simpRangeSum N gLo fuel 0 (2 * N + 1) * hN) / (3 * P12)
    let sHi := (simpRangeSum N gHi fuel 0 (2 * N + 1) * hN + (3 * P12 - 1)) / (3 * P12)
    (sLo : ℝ) / (P12 : ℝ) ≤ compositeSimpson f B N ∧
    compositeSimpson f B N ≤ (sHi : ℝ) / (P12 : ℝ) := by
  dsimp only
  rw [compositeSimpson_eq_weighted_sum f hN1, hh]
  have hsumL : (simpRangeSum N gLo fuel 0 (2 * N + 1) : ℝ) / (P12 : ℝ) ≤
      ∑ i ∈ Finset.range (2 * N + 1), (simpWeight N i : ℝ) * f ((i : ℝ) * ((hN : ℝ) / (P12 : ℝ))) := by
    rw [simpRangeSum_eq_finset N gLo fuel 0 (2 * N + 1) hfuel, zero_add, Nat.Ico_zero_eq_range, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hpts i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1 (Nat.cast_nonneg _)
  have hsumH : (∑ i ∈ Finset.range (2 * N + 1), (simpWeight N i : ℝ) * f ((i : ℝ) * ((hN : ℝ) / (P12 : ℝ)))) ≤
      (simpRangeSum N gHi fuel 0 (2 * N + 1) : ℝ) / (P12 : ℝ) := by
    rw [simpRangeSum_eq_finset N gHi fuel 0 (2 * N + 1) hfuel, zero_add, Nat.Ico_zero_eq_range, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hpts i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2 (Nat.cast_nonneg _)
  have h3P : 0 < 3 * P12 := Nat.mul_pos (by norm_num) P12_pos
  have h3P2R : (0 : ℝ) < 3 * (P12 : ℝ) * (P12 : ℝ) := mul_pos (mul_pos (by norm_num) P12_posR) P12_posR
  have hh3_nn : (0 : ℝ) ≤ (hN : ℝ) / (P12 : ℝ) / 3 := div_nonneg (div_nonneg (Nat.cast_nonneg _) P12_posR.le) (by norm_num)
  constructor
  · have h1 : (((simpRangeSum N gLo fuel 0 (2 * N + 1) * hN) / (3 * P12) : ℕ) : ℝ) * (3 * (P12 : ℝ)) ≤
        (simpRangeSum N gLo fuel 0 (2 * N + 1) : ℝ) * (hN : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (simpRangeSum N gLo fuel 0 (2 * N + 1) * hN) (3 * P12)
    have h2 : (((simpRangeSum N gLo fuel 0 (2 * N + 1) * hN) / (3 * P12) : ℕ) : ℝ) / (P12 : ℝ) ≤
        ((hN : ℝ) / (P12 : ℝ) / 3) * ((simpRangeSum N gLo fuel 0 (2 * N + 1) : ℝ) / (P12 : ℝ)) := by
      calc (((simpRangeSum N gLo fuel 0 (2 * N + 1) * hN) / (3 * P12) : ℕ) : ℝ) / (P12 : ℝ)
          = ((((simpRangeSum N gLo fuel 0 (2 * N + 1) * hN) / (3 * P12) : ℕ) : ℝ) * (3 * (P12 : ℝ))) / (3 * (P12 : ℝ) * (P12 : ℝ)) := by
            field_simp [P12_posR.ne']
        _ ≤ ((simpRangeSum N gLo fuel 0 (2 * N + 1) : ℝ) * (hN : ℝ)) / (3 * (P12 : ℝ) * (P12 : ℝ)) :=
            div_le_div_of_nonneg_right h1 h3P2R.le
        _ = ((hN : ℝ) / (P12 : ℝ) / 3) * ((simpRangeSum N gLo fuel 0 (2 * N + 1) : ℝ) / (P12 : ℝ)) := by ring
    exact h2.trans (mul_le_mul_of_nonneg_left hsumL hh3_nn)
  · have hmod := Nat.div_add_mod (simpRangeSum N gHi fuel 0 (2 * N + 1) * hN + (3 * P12 - 1)) (3 * P12)
    have hlt : (simpRangeSum N gHi fuel 0 (2 * N + 1) * hN + (3 * P12 - 1)) % (3 * P12) ≤ 3 * P12 - 1 :=
      Nat.le_sub_one_of_lt (Nat.mod_lt _ h3P)
    have hnat : simpRangeSum N gHi fuel 0 (2 * N + 1) * hN ≤
        ((simpRangeSum N gHi fuel 0 (2 * N + 1) * hN + (3 * P12 - 1)) / (3 * P12)) * (3 * P12) := by
      linarith [mul_comm (3 * P12) ((simpRangeSum N gHi fuel 0 (2 * N + 1) * hN + (3 * P12 - 1)) / (3 * P12))]
    have h1 : (simpRangeSum N gHi fuel 0 (2 * N + 1) : ℝ) * (hN : ℝ) ≤
        (((simpRangeSum N gHi fuel 0 (2 * N + 1) * hN + (3 * P12 - 1)) / (3 * P12) : ℕ) : ℝ) * (3 * (P12 : ℝ)) := by
      exact_mod_cast hnat
    have h2 : ((hN : ℝ) / (P12 : ℝ) / 3) * ((simpRangeSum N gHi fuel 0 (2 * N + 1) : ℝ) / (P12 : ℝ)) ≤
        (((simpRangeSum N gHi fuel 0 (2 * N + 1) * hN + (3 * P12 - 1)) / (3 * P12) : ℕ) : ℝ) / (P12 : ℝ) := by
      calc ((hN : ℝ) / (P12 : ℝ) / 3) * ((simpRangeSum N gHi fuel 0 (2 * N + 1) : ℝ) / (P12 : ℝ))
          = ((simpRangeSum N gHi fuel 0 (2 * N + 1) : ℝ) * (hN : ℝ)) / (3 * (P12 : ℝ) * (P12 : ℝ)) := by ring
        _ ≤ ((((simpRangeSum N gHi fuel 0 (2 * N + 1) * hN + (3 * P12 - 1)) / (3 * P12) : ℕ) : ℝ) * (3 * (P12 : ℝ))) /
            (3 * (P12 : ℝ) * (P12 : ℝ)) := div_le_div_of_nonneg_right h1 h3P2R.le
        _ = (((simpRangeSum N gHi fuel 0 (2 * N + 1) * hN + (3 * P12 - 1)) / (3 * P12) : ℕ) : ℝ) / (P12 : ℝ) := by
            field_simp [P12_posR.ne']
    exact (mul_le_mul_of_nonneg_left hsumH hh3_nn).trans h2

/-- **One-Shot Row-0 Cubic Hyperbolicity Certifier from `M_0, M_1, M_2, M_3` Brackets:**
    Given `γ k = (k! / (2k)!) * M k` and positive two-sided brackets for `M 0, M 1, M 2, M 3`,
    certifies `IsHyperbolicRealPoly (jensenPoly γ 3 0)` via `jensenPoly_deg3_hyperbolic_iff_turan_deficit_jump`! -/
theorem row0_deg3_hyperbolic_of_moment_brackets {γ M : ℕ → ℝ}
    (hγ : ∀ k : ℕ, γ k = ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * M k)
    {m0L m0H m1L m1H m2L m2H m3L m3H L0 U0 L1 U1 sL0 sU0 sL1 sU1 : ℝ}
    (hm0L : 0 < m0L) (hm1L : 0 < m1L) (hm2L : 0 < m2L) (hm3L : 0 < m3L)
    (hb0 : m0L ≤ M 0 ∧ M 0 ≤ m0H) (hb1 : m1L ≤ M 1 ∧ M 1 ≤ m1H)
    (hb2 : m2L ≤ M 2 ∧ M 2 ≤ m2H) (hb3 : m3L ≤ M 3 ∧ M 3 ≤ m3H)
    (hL0_pos : 0 < L0) (hL1_pos : 0 < L1)
    (hsL0_pos : 0 < sL0) (hsU0_pos : 0 < sU0) (hsL1_pos : 0 < sL1) (hsU1_pos : 0 < sU1)
    (hL0_le : L0 ≤ 1 - (1 / 3 : ℝ) * (m0H * m2H) / m1L ^ 2)
    (hU0_ge : 1 - (1 / 3 : ℝ) * (m0L * m2L) / m1H ^ 2 ≤ U0)
    (hL1_le : L1 ≤ 1 - (3 / 5 : ℝ) * (m1H * m3H) / m2L ^ 2)
    (hU1_ge : 1 - (3 / 5 : ℝ) * (m1L * m3L) / m2H ^ 2 ≤ U1)
    (hqL0 : sL0 ^ 2 ≤ L0) (hqU0 : U0 ≤ sU0 ^ 2) (hqL1 : sL1 ^ 2 ≤ L1) (hqU1 : U1 ≤ sU1 ^ 2)
    (hj1 : 1 / sL1 - 1 / sU0 ≤ 1) (hj2 : 1 / sL0 - 1 / sU1 ≤ 1) :
    IsHyperbolicRealPoly (jensenPoly γ 3 0) := by
  have hg0_eq : γ 0 = M 0 := by rw [hγ 0]; norm_num [Nat.factorial]
  have hg1_eq : γ 1 = (1 / 2 : ℝ) * M 1 := by rw [hγ 1]; norm_num [Nat.factorial]
  have hg2_eq : γ 2 = (1 / 12 : ℝ) * M 2 := by rw [hγ 2]; norm_num [Nat.factorial]
  have hg3_eq : γ 3 = (1 / 120 : ℝ) * M 3 := by rw [hγ 3]; norm_num [Nat.factorial]
  have hM0_pos : 0 < M 0 := lt_of_lt_of_le hm0L hb0.1
  have hM1_pos : 0 < M 1 := lt_of_lt_of_le hm1L hb1.1
  have hM2_pos : 0 < M 2 := lt_of_lt_of_le hm2L hb2.1
  have hM3_pos : 0 < M 3 := lt_of_lt_of_le hm3L hb3.1
  have hg0 : 0 < γ 0 := by rw [hg0_eq]; exact hM0_pos
  have hg1 : 0 < γ 1 := by rw [hg1_eq]; positivity
  have hg2 : 0 < γ 2 := by rw [hg2_eq]; positivity
  have hg3 : 0 < γ 3 := by rw [hg3_eq]; positivity
  have hr0_eq : turanRatio γ 0 = (1 / 3 : ℝ) * (M 0 * M 2) / M 1 ^ 2 := by
    unfold turanRatio; rw [hg0_eq, hg1_eq, hg2_eq]; ring
  have hr1_eq : turanRatio γ 1 = (3 / 5 : ℝ) * (M 1 * M 3) / M 2 ^ 2 := by
    unfold turanRatio; rw [hg1_eq, hg2_eq, hg3_eq]; ring
  have hm0H_pos : 0 < m0H := lt_of_lt_of_le hM0_pos hb0.2
  have hm1H_pos : 0 < m1H := lt_of_lt_of_le hM1_pos hb1.2
  have hm2H_pos : 0 < m2H := lt_of_lt_of_le hM2_pos hb2.2
  have hm3H_pos : 0 < m3H := lt_of_lt_of_le hM3_pos hb3.2
  have hr0_hi : turanRatio γ 0 ≤ (1 / 3 : ℝ) * (m0H * m2H) / m1L ^ 2 := by
    rw [hr0_eq]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul hb0.2 hb2.2 hM2_pos.le hm0H_pos.le) (by norm_num))
      (sq_pos_of_pos hm1L) (pow_le_pow_left₀ hm1L.le hb1.1 2)
  have hr0_lo : (1 / 3 : ℝ) * (m0L * m2L) / m1H ^ 2 ≤ turanRatio γ 0 := by
    rw [hr0_eq]
    exact div_le_div₀ (mul_nonneg (by norm_num) (mul_nonneg hM0_pos.le hM2_pos.le))
      (mul_le_mul_of_nonneg_left (mul_le_mul hb0.1 hb2.1 hm2L.le hM0_pos.le) (by norm_num))
      (sq_pos_of_pos hM1_pos) (pow_le_pow_left₀ hM1_pos.le hb1.2 2)
  have hr1_hi : turanRatio γ 1 ≤ (3 / 5 : ℝ) * (m1H * m3H) / m2L ^ 2 := by
    rw [hr1_eq]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul hb1.2 hb3.2 hM3_pos.le hm1H_pos.le) (by norm_num))
      (sq_pos_of_pos hm2L) (pow_le_pow_left₀ hm2L.le hb2.1 2)
  have hr1_lo : (3 / 5 : ℝ) * (m1L * m3L) / m2H ^ 2 ≤ turanRatio γ 1 := by
    rw [hr1_eq]
    exact div_le_div₀ (mul_nonneg (by norm_num) (mul_nonneg hM1_pos.le hM3_pos.le))
      (mul_le_mul_of_nonneg_left (mul_le_mul hb1.1 hb3.1 hm3L.le hM1_pos.le) (by norm_num))
      (sq_pos_of_pos hM2_pos) (pow_le_pow_left₀ hM2_pos.le hb2.2 2)
  have he0_lo : L0 ≤ turanDeficit γ 0 := by unfold turanDeficit; linarith
  have he0_hi : turanDeficit γ 0 ≤ U0 := by unfold turanDeficit; linarith
  have he1_lo : L1 ≤ turanDeficit γ 1 := by unfold turanDeficit; linarith
  have he1_hi : turanDeficit γ 1 ≤ U1 := by unfold turanDeficit; linarith
  have hsqL0 : sL0 ≤ Real.sqrt L0 := Real.le_sqrt_of_sq_le hqL0
  have hsqU0 : Real.sqrt U0 ≤ sU0 := (Real.sqrt_le_sqrt hqU0).trans_eq (Real.sqrt_sq hsU0_pos.le)
  have hsqL1 : sL1 ≤ Real.sqrt L1 := Real.le_sqrt_of_sq_le hqL1
  have hsqU1 : Real.sqrt U1 ≤ sU1 := (Real.sqrt_le_sqrt hqU1).trans_eq (Real.sqrt_sq hsU1_pos.le)
  have h1 : 1 / Real.sqrt L1 - 1 / Real.sqrt U0 ≤ 1 := by
    have ha := one_div_le_one_div_of_le hsL1_pos hsqL1
    have hb := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le hL0_pos (he0_lo.trans he0_hi))) hsqU0
    linarith
  have h2 : 1 / Real.sqrt L0 - 1 / Real.sqrt U1 ≤ 1 := by
    have ha := one_div_le_one_div_of_le hsL0_pos hsqL0
    have hb := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le hL1_pos (he1_lo.trans he1_hi))) hsqU1
    linarith
  exact (jensenPoly_deg3_hyperbolic_iff_turan_deficit_jump hg0 hg1 hg2 hg3
    (lt_of_lt_of_le hL0_pos he0_lo) (lt_of_lt_of_le hL1_pos he1_lo)).2.2
    L0 U0 L1 U1 hL0_pos he0_lo he0_hi hL1_pos he1_lo he1_hi h1 h2

end

#print axioms loPow12_le
#print axioms hiPow12_ge
#print axioms expPos12_small_sound
#print axioms expNeg12_bracket_sound
#print axioms compositeSimpson_bracket12
#print axioms row0_deg3_hyperbolic_of_moment_brackets

end ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
