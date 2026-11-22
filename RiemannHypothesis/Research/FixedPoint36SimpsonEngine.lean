module

public import RiemannHypothesis.Research.FixedPoint12SimpsonEngine
public import RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: ZERO-LOOKUP-TABLE `P = 10^{36}` FIXED-POINT ARITHMETIC & `exp`
-- ============================================================================

/-- Fixed-point scale `P36 = 10^{36}` for high-order certified Simpson moments (`n = 1..74`). -/
def P36 : ℕ := 1000000000000000000000000000000000000

/-- Conservative lower/upper products and single-occurrence squares at scale `10^{36}`. -/
def loMul36 (a b : ℕ) : ℕ := (a * b) / P36
def hiMul36 (a b : ℕ) : ℕ := (a * b + (P36 - 1)) / P36
def loSq36 (a : ℕ) : ℕ := (a ^ 2) / P36
def hiSq36 (b : ℕ) : ℕ := (b ^ 2 + (P36 - 1)) / P36

/-- Binary-exponentiation lower/upper powers at scale `10^{36}`. -/
def loPow36 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => P36
  | fuel + 1, a, k =>
    if k == 0 then P36
    else if k % 2 == 1 then loMul36 (loSq36 (loPow36 fuel a (k / 2))) a
    else loSq36 (loPow36 fuel a (k / 2))

def hiPow36 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => P36
  | fuel + 1, b, k =>
    if k == 0 then P36
    else if k % 2 == 1 then hiMul36 (hiSq36 (hiPow36 fuel b (k / 2))) b
    else hiSq36 (hiPow36 fuel b (k / 2))

/-- Eleven repeated conservative squarings (`x ↦ x^{2048}`) at scale `10^{36}`. -/
def square11Lo36 (a : ℕ) : ℕ :=
  loSq36 (loSq36 (loSq36 (loSq36 (loSq36 (loSq36 (loSq36 (loSq36 (loSq36 (loSq36 (loSq36 a))))))))))

def square11Hi36 (b : ℕ) : ℕ :=
  hiSq36 (hiSq36 (hiSq36 (hiSq36 (hiSq36 (hiSq36 (hiSq36 (hiSq36 (hiSq36 (hiSq36 (hiSq36 b))))))))))

/-- Structural-recursive degree-`d` Taylor partial sum `(sum, pow, fact)` for `exp(w)` at scale `10^{36}`. -/
def expTaylorLo36 (w : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (P36, P36, 1)
  | d + 1 =>
    let r := expTaylorLo36 w d
    let p' := loMul36 r.2.1 w
    let f' := r.2.2 * (d + 1)
    (r.1 + p' / f', p', f')

def expTaylorHi36 (w : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (P36, P36, 1)
  | d + 1 =>
    let r := expTaylorHi36 w d
    let p' := hiMul36 r.2.1 w
    let f' := r.2.2 * (d + 1)
    (r.1 + (p' + (f' - 1)) / f', p', f')

/-- Degree-18 Taylor bracket for `exp(w)` on `0 ≤ w ≤ 1/16` (`wHi ≤ P36 / 16`) at scale `10^{36}`. -/
def expPos36_small (wLo wHi : ℕ) : ℕ × ℕ :=
  ((expTaylorLo36 wLo 18).1, (expTaylorHi36 wHi 18).1 + 1)

/-- Universal `P = 10^{36}` bracket for `exp(x)` on `0 ≤ x ≤ 128` via `x/2048` + 11 squarings. -/
def expPos36_any (xLo xHi : ℕ) : ℕ × ℕ :=
  let ep := expPos36_small (xLo / 2048) ((xHi + 2047) / 2048)
  (square11Lo36 ep.1, square11Hi36 ep.2)

/-- Universal `P = 10^{36}` bracket for `exp(-x)` for any `x ≥ 0` (cutoff at `x ≥ 85`, `e^{-85} < 10^{-36}`). -/
def expNeg36_bracket (xLo xHi : ℕ) : ℕ × ℕ :=
  if Nat.ble (85 * P36) xLo then (0, 1)
  else
    let xHi_c := if Nat.ble xHi (128 * P36) then xHi else 128 * P36
    let ep := expPos36_small (xLo / 2048) ((xHi_c + 2047) / 2048)
    let exLo := square11Lo36 ep.1
    let exHi := square11Hi36 ep.2
    let enLo := if Nat.ble xHi (128 * P36) then (P36 * P36) / exHi else 0
    let enHi := (P36 * P36 - 1) / exLo + 1
    (enLo, enHi)

private theorem P36_pos : 0 < P36 := by unfold P36; norm_num
theorem P36_posR : (0 : ℝ) < (P36 : ℝ) := by unfold P36; norm_num

theorem loMul36_le (a b : ℕ) :
    ((loMul36 a b : ℕ) : ℝ) / (P36 : ℝ) ≤ ((a : ℝ) / (P36 : ℝ)) * ((b : ℝ) / (P36 : ℝ)) := by
  unfold loMul36
  have h : (((a * b) / P36 : ℕ) : ℝ) * (P36 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a * b) P36
  calc (((a * b) / P36 : ℕ) : ℝ) / (P36 : ℝ)
      = ((((a * b) / P36 : ℕ) : ℝ) * (P36 : ℝ)) / ((P36 : ℝ) * (P36 : ℝ)) :=
        (mul_div_mul_right _ _ P36_posR.ne').symm
    _ ≤ ((a : ℝ) * (b : ℝ)) / ((P36 : ℝ) * (P36 : ℝ)) :=
        div_le_div_of_nonneg_right h (mul_pos P36_posR P36_posR).le
    _ = ((a : ℝ) / (P36 : ℝ)) * ((b : ℝ) / (P36 : ℝ)) := by ring

theorem le_hiMul36 (a b : ℕ) :
    ((a : ℝ) / (P36 : ℝ)) * ((b : ℝ) / (P36 : ℝ)) ≤ ((hiMul36 a b : ℕ) : ℝ) / (P36 : ℝ) := by
  unfold hiMul36
  have hmod := Nat.div_add_mod (a * b + (P36 - 1)) P36
  have hlt : (a * b + (P36 - 1)) % P36 ≤ P36 - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ P36_pos)
  have hnat : a * b ≤ ((a * b + (P36 - 1)) / P36) * P36 := by
    linarith [mul_comm P36 ((a * b + (P36 - 1)) / P36)]
  have hR : (a : ℝ) * (b : ℝ) ≤ (((a * b + (P36 - 1)) / P36 : ℕ) : ℝ) * (P36 : ℝ) := by exact_mod_cast hnat
  calc ((a : ℝ) / (P36 : ℝ)) * ((b : ℝ) / (P36 : ℝ))
      = ((a : ℝ) * (b : ℝ)) / ((P36 : ℝ) * (P36 : ℝ)) := by ring
    _ ≤ ((((a * b + (P36 - 1)) / P36 : ℕ) : ℝ) * (P36 : ℝ)) / ((P36 : ℝ) * (P36 : ℝ)) :=
        div_le_div_of_nonneg_right hR (mul_pos P36_posR P36_posR).le
    _ = (((a * b + (P36 - 1)) / P36 : ℕ) : ℝ) / (P36 : ℝ) := mul_div_mul_right _ _ P36_posR.ne'

theorem loMul36_mono {a b : ℕ} {x y : ℝ}
    (hx : (a : ℝ) / (P36 : ℝ) ≤ x) (hy : (b : ℝ) / (P36 : ℝ) ≤ y) :
    ((loMul36 a b : ℕ) : ℝ) / (P36 : ℝ) ≤ x * y :=
  (loMul36_le a b).trans (mul_le_mul hx hy (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
    ((div_nonneg (Nat.cast_nonneg _) P36_posR.le).trans hx))

theorem hiMul36_mono {a b : ℕ} {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (P36 : ℝ)) (hy : y ≤ (b : ℝ) / (P36 : ℝ)) :
    x * y ≤ ((hiMul36 a b : ℕ) : ℝ) / (P36 : ℝ) :=
  (mul_le_mul hx hy hy0 (hx0.trans hx)).trans (le_hiMul36 a b)

theorem loSq36_eq (a : ℕ) : loSq36 a = loMul36 a a := by unfold loSq36 loMul36; rw [sq]
theorem hiSq36_eq (b : ℕ) : hiSq36 b = hiMul36 b b := by unfold hiSq36 hiMul36; rw [sq]

theorem loPow36_le : ∀ (fuel a k : ℕ) {x : ℝ}, k < 2 ^ fuel → (a : ℝ) / (P36 : ℝ) ≤ x →
    ((loPow36 fuel a k : ℕ) : ℝ) / (P36 : ℝ) ≤ x ^ k
  | 0, a, k, x, hk, _ => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa using hk)
    subst hk0; simp [loPow36, div_self P36_posR.ne']
  | fuel + 1, a, k, x, hk, hax => by
    unfold loPow36
    by_cases hk0 : k = 0
    · subst hk0; simp [div_self P36_posR.ne']
    · have hk0b : (k == 0) = false := beq_false_of_ne hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : k / 2 < 2 ^ fuel := by
        have h2 := Nat.mul_div_le k 2; have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        linarith
      have ih := loPow36_le fuel a (k / 2) hhalf hax
      have hsq : ((loSq36 (loPow36 fuel a (k / 2)) : ℕ) : ℝ) / (P36 : ℝ) ≤ x ^ (2 * (k / 2)) := by
        rw [loSq36_eq, two_mul, pow_add]; exact loMul36_mono ih ih
      have hdm := Nat.div_add_mod k 2
      have hlt2 := Nat.mod_lt k (by norm_num : 0 < 2)
      rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hm0 | hm1
      · have h0 : k % 2 = 0 := Nat.lt_one_iff.mp hm0
        simp only [h0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rwa [show 2 * (k / 2) = k by linarith] at hsq
      · simp only [hm1, beq_self_eq_true, ↓reduceIte]
        have hpow : x ^ (2 * (k / 2)) * x = x ^ k := by rw [← pow_succ, show 2 * (k / 2) + 1 = k by linarith]
        exact hpow ▸ loMul36_mono hsq hax

theorem hiPow36_ge : ∀ (fuel b k : ℕ) {x : ℝ}, k < 2 ^ fuel → 0 ≤ x → x ≤ (b : ℝ) / (P36 : ℝ) →
    x ^ k ≤ ((hiPow36 fuel b k : ℕ) : ℝ) / (P36 : ℝ)
  | 0, b, k, x, hk, _, _ => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa using hk)
    subst hk0; simp [hiPow36, div_self P36_posR.ne']
  | fuel + 1, b, k, x, hk, hx0, hbx => by
    unfold hiPow36
    by_cases hk0 : k = 0
    · subst hk0; simp [div_self P36_posR.ne']
    · have hk0b : (k == 0) = false := beq_false_of_ne hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : k / 2 < 2 ^ fuel := by
        have h2 := Nat.mul_div_le k 2; have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        linarith
      have ih := hiPow36_ge fuel b (k / 2) hhalf hx0 hbx
      have hsq : x ^ (2 * (k / 2)) ≤ ((hiSq36 (hiPow36 fuel b (k / 2)) : ℕ) : ℝ) / (P36 : ℝ) := by
        rw [hiSq36_eq, two_mul, pow_add]; exact hiMul36_mono (pow_nonneg hx0 _) (pow_nonneg hx0 _) ih ih
      have hdm := Nat.div_add_mod k 2
      have hlt2 := Nat.mod_lt k (by norm_num : 0 < 2)
      rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hm0 | hm1
      · have h0 : k % 2 = 0 := Nat.lt_one_iff.mp hm0
        simp only [h0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rwa [show 2 * (k / 2) = k by linarith] at hsq
      · simp only [hm1, beq_self_eq_true, ↓reduceIte]
        have hpow : x ^ k = x ^ (2 * (k / 2)) * x := by rw [← pow_succ, show 2 * (k / 2) + 1 = k by linarith]
        exact hpow ▸ hiMul36_mono (pow_nonneg hx0 _) hx0 hsq hbx

private theorem expTaylorLo36_sound {wLo : ℕ} {w : ℝ} (hlo : (wLo : ℝ) / (P36 : ℝ) ≤ w) :
    ∀ d : ℕ,
      let r := expTaylorLo36 wLo d
      P36 ≤ r.1 ∧ (r.1 : ℝ) / (P36 : ℝ) ≤ ∑ k ∈ Finset.range (d + 1), w ^ k / (Nat.factorial k : ℝ) ∧
      (r.2.1 : ℝ) / (P36 : ℝ) ≤ w ^ d ∧ r.2.2 = Nat.factorial d
  | 0 => by
    simp [expTaylorLo36, div_self P36_posR.ne']
  | d + 1 => by
    obtain ⟨hP, hs, hp, hf⟩ := expTaylorLo36_sound hlo d
    dsimp only [expTaylorLo36]
    have hp' : ((loMul36 (expTaylorLo36 wLo d).2.1 wLo : ℕ) : ℝ) / (P36 : ℝ) ≤ w ^ (d + 1) := by
      rw [pow_succ]; exact loMul36_mono hp hlo
    have hf' : (expTaylorLo36 wLo d).2.2 * (d + 1) = Nat.factorial (d + 1) := by
      rw [hf, Nat.factorial_succ, mul_comm]
    have hfac_pos : 0 < Nat.factorial (d + 1) := Nat.factorial_pos (d + 1)
    have hdiv : ((loMul36 (expTaylorLo36 wLo d).2.1 wLo / ((expTaylorLo36 wLo d).2.2 * (d + 1)) : ℕ) : ℝ) / (P36 : ℝ) ≤
        w ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) := by
      rw [hf']
      have hdR : (0 : ℝ) < (Nat.factorial (d + 1) : ℝ) := Nat.cast_pos.mpr hfac_pos
      have h1 : (((loMul36 (expTaylorLo36 wLo d).2.1 wLo) / Nat.factorial (d + 1) : ℕ) : ℝ) * (Nat.factorial (d + 1) : ℝ) ≤
          (loMul36 (expTaylorLo36 wLo d).2.1 wLo : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ _
      rw [le_div_iff₀ hdR]; rw [div_le_iff₀ P36_posR] at hp'; rw [div_mul_eq_mul_div, div_le_iff₀ P36_posR]; nlinarith
    refine ⟨hP.trans (Nat.le_add_right _ _), ?_, hp', hf'⟩
    rw [Finset.sum_range_succ, Nat.cast_add, add_div]
    linarith

private theorem expTaylorHi36_sound {wHi : ℕ} {w : ℝ} (hw0 : 0 ≤ w) (hhi : w ≤ (wHi : ℝ) / (P36 : ℝ)) :
    ∀ d : ℕ,
      let r := expTaylorHi36 wHi d
      (∑ k ∈ Finset.range (d + 1), w ^ k / (Nat.factorial k : ℝ)) ≤ (r.1 : ℝ) / (P36 : ℝ) ∧
      w ^ d ≤ (r.2.1 : ℝ) / (P36 : ℝ) ∧ r.2.2 = Nat.factorial d
  | 0 => by
    simp [expTaylorHi36, div_self P36_posR.ne']
  | d + 1 => by
    obtain ⟨hs, hp, hf⟩ := expTaylorHi36_sound hw0 hhi d
    dsimp only [expTaylorHi36]
    have hp' : w ^ (d + 1) ≤ ((hiMul36 (expTaylorHi36 wHi d).2.1 wHi : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [pow_succ]; exact hiMul36_mono (pow_nonneg hw0 d) hw0 hp hhi
    have hf' : (expTaylorHi36 wHi d).2.2 * (d + 1) = Nat.factorial (d + 1) := by
      rw [hf, Nat.factorial_succ, mul_comm]
    have hfac_pos : 0 < Nat.factorial (d + 1) := Nat.factorial_pos (d + 1)
    have hdiv : w ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) ≤
        (((hiMul36 (expTaylorHi36 wHi d).2.1 wHi + ((expTaylorHi36 wHi d).2.2 * (d + 1) - 1)) /
          ((expTaylorHi36 wHi d).2.2 * (d + 1)) : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hf']
      set b := hiMul36 (expTaylorHi36 wHi d).2.1 wHi
      set f := Nat.factorial (d + 1)
      have hdR : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hfac_pos
      have hmod := Nat.div_add_mod (b + (f - 1)) f
      have hlt : (b + (f - 1)) % f ≤ f - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hfac_pos)
      have hnat : b ≤ ((b + (f - 1)) / f) * f := by linarith [mul_comm f ((b + (f - 1)) / f)]
      have hR : (b : ℝ) ≤ (((b + (f - 1)) / f : ℕ) : ℝ) * (f : ℝ) := by exact_mod_cast hnat
      rw [div_le_iff₀ hdR]; rw [le_div_iff₀ P36_posR] at hp'; rw [div_mul_eq_mul_div, le_div_iff₀ P36_posR]; nlinarith
    refine ⟨?_, hp', hf'⟩
    rw [Finset.sum_range_succ, Nat.cast_add, add_div]
    linarith

theorem expPos36_small_sound {wLo wHi : ℕ} {w : ℝ} (hwHi : wHi ≤ P36 / 16)
    (hlo : (wLo : ℝ) / (P36 : ℝ) ≤ w) (hhi : w ≤ (wHi : ℝ) / (P36 : ℝ)) :
    let p := expPos36_small wLo wHi
    P36 ≤ p.1 ∧ (p.1 : ℝ) / (P36 : ℝ) ≤ Real.exp w ∧ Real.exp w ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  dsimp only [expPos36_small]
  have hw0 : 0 ≤ w := (div_nonneg (Nat.cast_nonneg _) P36_posR.le).trans hlo
  have hw_le16 : w ≤ 1 / 16 := hhi.trans (by
    have h1 : (wHi : ℝ) ≤ ((P36 / 16 : ℕ) : ℝ) := by exact_mod_cast hwHi
    have h2 : ((P36 / 16 : ℕ) : ℝ) * 16 ≤ (P36 : ℝ) := by exact_mod_cast Nat.div_mul_le_self P36 16
    rw [div_le_iff₀ P36_posR]; linarith)
  have hL := expTaylorLo36_sound hlo 18
  have hH := expTaylorHi36_sound hw0 hhi 18
  refine ⟨hL.1, hL.2.1.trans (Real.sum_le_exp_of_nonneg hw0 19), ?_⟩
  have hbd := Real.exp_bound (x := w) (by rw [abs_of_nonneg hw0]; linarith) (n := 19) (by norm_num)
  have hrem : |w| ^ 19 * (↑(19 + 1) / ((Nat.factorial 19 : ℝ) * 19)) ≤ 1 / (P36 : ℝ) := by
    rw [abs_of_nonneg hw0]
    have hp19 : w ^ 19 ≤ (1 / 16 : ℝ) ^ 19 := pow_le_pow_left₀ hw0 hw_le16 19
    have hfac19 : (121645100408832000 : ℝ) = (Nat.factorial 19 : ℝ) := by norm_num [Nat.factorial]
    unfold P36; rw [← hfac19]; push_cast; norm_num at hp19 ⊢; linarith
  have hup := (abs_le.mp hbd).2
  rw [Nat.cast_add, Nat.cast_one, add_div]
  linarith [hH.1, hrem, hup]

private theorem square11Lo36_sound {a : ℕ} {y : ℝ} (ha : P36 ≤ a) (h : (a : ℝ) / (P36 : ℝ) ≤ y) :
    P36 ≤ square11Lo36 a ∧ ((square11Lo36 a : ℕ) : ℝ) / (P36 : ℝ) ≤ y ^ 2048 := by
  have hstep : ∀ {u : ℕ} {z : ℝ}, P36 ≤ u → (u : ℝ) / (P36 : ℝ) ≤ z →
      P36 ≤ loSq36 u ∧ ((loSq36 u : ℕ) : ℝ) / (P36 : ℝ) ≤ z ^ 2 := fun {u z} hu hz => by
    rw [loSq36_eq]
    exact ⟨(Nat.le_div_iff_mul_le P36_pos).mpr (Nat.mul_le_mul hu hu), by rw [sq]; exact loMul36_mono hz hz⟩
  unfold square11Lo36
  obtain ⟨p1, r1⟩ := hstep ha h; obtain ⟨p2, r2⟩ := hstep p1 r1; obtain ⟨p3, r3⟩ := hstep p2 r2
  obtain ⟨p4, r4⟩ := hstep p3 r3; obtain ⟨p5, r5⟩ := hstep p4 r4; obtain ⟨p6, r6⟩ := hstep p5 r5
  obtain ⟨p7, r7⟩ := hstep p6 r6; obtain ⟨p8, r8⟩ := hstep p7 r7; obtain ⟨p9, r9⟩ := hstep p8 r8
  obtain ⟨p10, r10⟩ := hstep p9 r9; obtain ⟨p11, r11⟩ := hstep p10 r10
  exact ⟨p11, r11.trans_eq (by ring)⟩

private theorem square11Hi36_sound {b : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (h : y ≤ (b : ℝ) / (P36 : ℝ)) :
    y ^ 2048 ≤ ((square11Hi36 b : ℕ) : ℝ) / (P36 : ℝ) := by
  have hstep : ∀ {u : ℕ} {z : ℝ}, 0 ≤ z → z ≤ (u : ℝ) / (P36 : ℝ) →
      z ^ 2 ≤ ((hiSq36 u : ℕ) : ℝ) / (P36 : ℝ) := fun {u z} hz0 hz => by
    rw [hiSq36_eq, sq]; exact hiMul36_mono hz0 hz0 hz hz
  unfold square11Hi36
  have r1 := hstep hy0 h; have r2 := hstep (sq_nonneg _) r1; have r3 := hstep (sq_nonneg _) r2
  have r4 := hstep (sq_nonneg _) r3; have r5 := hstep (sq_nonneg _) r4; have r6 := hstep (sq_nonneg _) r5
  have r7 := hstep (sq_nonneg _) r6; have r8 := hstep (sq_nonneg _) r7; have r9 := hstep (sq_nonneg _) r8
  have r10 := hstep (sq_nonneg _) r9; have r11 := hstep (sq_nonneg _) r10
  exact (show y ^ 2048 = ((((((((((y ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 by ring) ▸ r11

theorem expPos36_any_sound {xLo xHi : ℕ} {x : ℝ} (hxHi_le : xHi ≤ 128 * P36)
    (hxLo : (xLo : ℝ) / (P36 : ℝ) ≤ x) (hxHi : x ≤ (xHi : ℝ) / (P36 : ℝ)) :
    let p := expPos36_any xLo xHi
    P36 ≤ p.1 ∧ (p.1 : ℝ) / (P36 : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  unfold expPos36_any; dsimp only
  have hwHi_le : (xHi + 2047) / 2048 ≤ P36 / 16 := by
    have h1 : xHi + 2047 ≤ 128 * P36 + 2047 := Nat.add_le_add_right hxHi_le 2047
    exact (Nat.div_le_div_right h1).trans (by unfold P36; norm_num)
  have hwLo_le : ((xLo / 2048 : ℕ) : ℝ) / (P36 : ℝ) ≤ x / 2048 := by
    have h1 : ((xLo / 2048 : ℕ) : ℝ) * 2048 ≤ (xLo : ℝ) := by exact_mod_cast Nat.div_mul_le_self xLo 2048
    have h2 : (xLo : ℝ) ≤ x * (P36 : ℝ) := (div_le_iff₀ P36_posR).mp hxLo
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2048), div_mul_eq_mul_div, div_le_iff₀ P36_posR]
    linarith
  have hwHi_ge : x / 2048 ≤ (((xHi + 2047) / 2048 : ℕ) : ℝ) / (P36 : ℝ) := by
    have hmod := Nat.div_add_mod (xHi + 2047) 2048
    have hlt : (xHi + 2047) % 2048 ≤ 2047 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by norm_num : 0 < 2048))
    have hnat : xHi ≤ ((xHi + 2047) / 2048) * 2048 := by linarith [mul_comm 2048 ((xHi + 2047) / 2048)]
    have hR : (xHi : ℝ) ≤ (((xHi + 2047) / 2048 : ℕ) : ℝ) * 2048 := by exact_mod_cast hnat
    have h2 : x * (P36 : ℝ) ≤ (xHi : ℝ) := (le_div_iff₀ P36_posR).mp hxHi
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2048), div_mul_eq_mul_div, le_div_iff₀ P36_posR]
    linarith
  have hep := expPos36_small_sound hwHi_le hwLo_le hwHi_ge
  have hexp_2048 : Real.exp x = (Real.exp (x / 2048)) ^ 2048 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hL := square11Lo36_sound hep.1 hep.2.1
  have hH := square11Hi36_sound (Real.exp_pos _).le hep.2.2
  exact ⟨hL.1, hexp_2048.symm ▸ hL.2, hexp_2048.symm ▸ hH⟩

theorem expNeg36_bracket_sound {xLo xHi : ℕ} {x : ℝ}
    (hxLo : (xLo : ℝ) / (P36 : ℝ) ≤ x) (hxHi : x ≤ (xHi : ℝ) / (P36 : ℝ)) :
    let p := expNeg36_bracket xLo xHi
    (p.1 : ℝ) / (P36 : ℝ) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  unfold expNeg36_bracket
  by_cases h85 : Nat.ble (85 * P36) xLo = true
  · simp only [h85, ↓reduceIte]
    have hx85 : (85 : ℝ) ≤ x := by
      have hR : (85 * P36 : ℝ) ≤ (xLo : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h85
      have : (85 : ℝ) ≤ (xLo : ℝ) / (P36 : ℝ) := by rw [le_div_iff₀ P36_posR]; linarith
      linarith
    refine ⟨by simp; exact (Real.exp_pos _).le, ?_⟩
    have he85 : Real.exp (-x) ≤ (1000 / 2718 : ℝ) ^ 85 := exp_neg_le_pow 85 hx85
    have h5 : (1000 / 2718 : ℝ) ^ 5 ≤ 7 / 1000 := by norm_num
    have h85 : (1000 / 2718 : ℝ) ^ 85 ≤ (7 / 1000 : ℝ) ^ 17 := by
      rw [show (85 : ℕ) = 5 * 17 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h5 17
    exact he85.trans (h85.trans (by unfold P36; norm_num))
  · simp only [Bool.eq_false_iff.mpr h85, Bool.false_eq_true, ↓reduceIte]
    set xHi_c := if Nat.ble xHi (128 * P36) = true then xHi else 128 * P36
    have hxHi_c_le : xHi_c ≤ 128 * P36 := by
      dsimp only [xHi_c]; split_ifs with h128
      · exact Nat.le_of_ble_eq_true h128
      · exact le_rfl
    have hwHi_le : (xHi_c + 2047) / 2048 ≤ P36 / 16 := by
      have h1 : xHi_c + 2047 ≤ 128 * P36 + 2047 := Nat.add_le_add_right hxHi_c_le 2047
      exact (Nat.div_le_div_right h1).trans (by unfold P36; norm_num)
    have hxLo_lt128 : (xLo : ℝ) / (P36 : ℝ) ≤ 128 := by
      have hlt85 : xLo < 85 * P36 := Nat.lt_of_not_ge fun hge => h85 (Nat.ble_eq_true_of_le hge)
      have hR : (xLo : ℝ) ≤ 85 * (P36 : ℝ) := by exact_mod_cast hlt85.le
      rw [div_le_iff₀ P36_posR]; linarith
    have hxLo_min : (xLo : ℝ) / (P36 : ℝ) ≤ min x 128 := le_min hxLo hxLo_lt128
    have hxHi_min : min x 128 ≤ (xHi_c : ℝ) / (P36 : ℝ) := by
      dsimp only [xHi_c]; split_ifs with h128
      · exact (min_le_left x 128).trans hxHi
      · exact (min_le_right x 128).trans (by push_cast; rw [mul_div_cancel_right₀ _ P36_posR.ne'])
    have hep_any := expPos36_any_sound hxHi_c_le hxLo_min hxHi_min
    unfold expPos36_any at hep_any; dsimp only at hep_any
    have hexLo_le : ((square11Lo36 (expPos36_small (xLo / 2048) ((xHi_c + 2047) / 2048)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp x :=
      hep_any.2.1.trans (Real.exp_le_exp.mpr (min_le_left x 128))
    have hexLo_pos : 0 < square11Lo36 (expPos36_small (xLo / 2048) ((xHi_c + 2047) / 2048)).1 :=
      lt_of_lt_of_le P36_pos hep_any.1
    rw [Real.exp_neg]
    constructor
    · split_ifs with h128
      · have hx_le128 : x ≤ 128 := hxHi.trans (by
          have hR : (xHi : ℝ) ≤ 128 * (P36 : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h128
          rw [div_le_iff₀ P36_posR]; linarith)
        have hexHi_ge : Real.exp x ≤ ((square11Hi36 (expPos36_small (xLo / 2048) ((xHi_c + 2047) / 2048)).2 : ℕ) : ℝ) / (P36 : ℝ) := by
          have := hep_any.2.2; rwa [min_eq_left hx_le128] at this
        set dH := square11Hi36 (expPos36_small (xLo / 2048) ((xHi_c + 2047) / 2048)).2
        have hdH_pos : (0 : ℝ) < (dH : ℝ) / (P36 : ℝ) := lt_of_lt_of_le (Real.exp_pos x) hexHi_ge
        have hR : (((P36 * P36) / dH : ℕ) : ℝ) * (dH : ℝ) ≤ (P36 : ℝ) * (P36 : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (P36 * P36) dH
        have hinv : (((P36 * P36) / dH : ℕ) : ℝ) / (P36 : ℝ) ≤ ((dH : ℝ) / (P36 : ℝ))⁻¹ := by
          rw [← one_div, le_div_iff₀ hdH_pos]; rw [div_mul_div_comm, div_le_iff₀ (mul_pos P36_posR P36_posR)]; linarith
        exact hinv.trans (inv_anti₀ (Real.exp_pos x) hexHi_ge)
      · simp; exact (Real.exp_pos _).le
    · set dL := square11Lo36 (expPos36_small (xLo / 2048) ((xHi_c + 2047) / 2048)).1
      have hdL_posR : (0 : ℝ) < (dL : ℝ) / (P36 : ℝ) := div_pos (Nat.cast_pos.mpr hexLo_pos) P36_posR
      have hmod := Nat.div_add_mod (P36 * P36 - 1) dL
      have hlt : (P36 * P36 - 1) % dL ≤ dL - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hexLo_pos)
      have hP2_pos : 1 ≤ P36 * P36 := by unfold P36; norm_num
      have hnat : P36 * P36 ≤ ((P36 * P36 - 1) / dL + 1) * dL := by
        have h1 : P36 * P36 - 1 + 1 = P36 * P36 := Nat.sub_add_cancel hP2_pos
        have h2 : dL - 1 + 1 = dL := Nat.sub_add_cancel hexLo_pos
        linarith [mul_comm dL ((P36 * P36 - 1) / dL)]
      have hR : (P36 : ℝ) * (P36 : ℝ) ≤ ((((P36 * P36 - 1) / dL + 1) : ℕ) : ℝ) * (dL : ℝ) := by exact_mod_cast hnat
      have hinv : ((dL : ℝ) / (P36 : ℝ))⁻¹ ≤ ((((P36 * P36 - 1) / dL + 1) : ℕ) : ℝ) / (P36 : ℝ) := by
        rw [← one_div, div_le_iff₀ hdL_posR]; rw [div_mul_div_comm, le_div_iff₀ (mul_pos P36_posR P36_posR)]; linarith
      exact (inv_anti₀ hdL_posR hexLo_le).trans hinv

-- ============================================================================
-- SECTION 2: WINDOWED COMPOSITE SIMPSON `[A, B]`, SINGLE-PASS MULTI-MOMENT
--            BINARY-TREE ACCUMULATOR & SCALE-INVARIANT ROW-`n` CERTIFIER
-- ============================================================================

/-- Windowed composite Simpson rule on `[A, B]` (`N` panels, half-step `h = (B - A) / (2N)`). -/
noncomputable def compositeSimpsonAB (f : ℝ → ℝ) (A B : ℝ) (N : ℕ) : ℝ :=
  compositeSimpson (fun t => f (A + t)) (B - A) N

/-- Windowed composite Simpson `C^4` error bound on `[A, B]`. -/
theorem composite_simpsonAB_error_bound
    {f f1 f2 f3 f4 : ℝ → ℝ} {A B M4 : ℝ} {N : ℕ} (hAB : A ≤ B) (hN : 1 ≤ N)
    (hd1 : ∀ u ∈ Set.Icc A B, HasDerivAt f (f1 u) u)
    (hd2 : ∀ u ∈ Set.Icc A B, HasDerivAt f1 (f2 u) u)
    (hd3 : ∀ u ∈ Set.Icc A B, HasDerivAt f2 (f3 u) u)
    (hd4 : ∀ u ∈ Set.Icc A B, HasDerivAt f3 (f4 u) u)
    (hbd4 : ∀ u ∈ Set.Icc A B, |f4 u| ≤ M4) :
    |(∫ u in A..B, f u) - compositeSimpsonAB f A B N| ≤
      M4 * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
  have hint_eq : (∫ u in A..B, f u) = ∫ t in (0 : ℝ)..(B - A), f (A + t) := by
    have h := intervalIntegral.integral_comp_add_left (f := f) (a := (0 : ℝ)) (b := B - A) A
    simp only [add_zero, add_sub_cancel] at h
    exact h.symm
  rw [hint_eq]; unfold compositeSimpsonAB
  have hshift : ∀ {g g' : ℝ → ℝ}, (∀ u ∈ Set.Icc A B, HasDerivAt g (g' u) u) →
      ∀ t ∈ Set.Icc (0 : ℝ) (B - A), HasDerivAt (fun s => g (A + s)) (g' (A + t)) t := fun {g g'} hg t ht => by
    have hmem : A + t ∈ Set.Icc A B := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc := (hg (A + t) hmem).comp t ((hasDerivAt_id t).const_add A)
    exact hc.congr_deriv (by ring)
  exact composite_simpson_error_bound (sub_nonneg.mpr hAB) hN
    (hshift hd1) (hshift hd2) (hshift hd3) (hshift hd4)
    fun t ht => hbd4 (A + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Componentwise addition and scalar multiplication on `List ℕ`. -/
def vecAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecScale (w : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (w * x) :: vecScale w xs

/-- Single-pass balanced binary-tree multi-moment Simpson accumulator (depth `≤ fuel`).
    Evaluates `g i` (an `m`-moment vector) ONCE per node `i`! -/
def simpRangeVecSum (N : ℕ) (g : ℕ → List ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, start, len => if len == 0 then [] else vecScale (simpWeight N start) (g start)
  | fuel + 1, start, len =>
    if len == 0 then []
    else if len == 1 then vecScale (simpWeight N start) (g start)
    else
      let half := len / 2
      vecAdd (simpRangeVecSum N g fuel start half) (simpRangeVecSum N g fuel (start + half) (len - half))

private theorem vecAdd_getD : ∀ (xs ys : List ℕ) (r : ℕ),
    (vecAdd xs ys).getD r 0 = xs.getD r 0 + ys.getD r 0
  | [], ys, r => by simp [vecAdd]
  | x :: xs, [], r => by simp [vecAdd]
  | x :: xs, y :: ys, 0 => by simp [vecAdd]
  | x :: xs, y :: ys, r + 1 => by simpa [vecAdd] using vecAdd_getD xs ys r

private theorem vecScale_getD (w : ℕ) : ∀ (xs : List ℕ) (r : ℕ),
    (vecScale w xs).getD r 0 = w * xs.getD r 0
  | [], r => by simp [vecScale]
  | x :: xs, 0 => by simp [vecScale]
  | x :: xs, r + 1 => by simpa [vecScale] using vecScale_getD w xs r

/-- Exact coordinatewise correspondence between single-pass `simpRangeVecSum` and scalar `simpRangeSum`. -/
theorem simpRangeVecSum_getD (N : ℕ) (g : ℕ → List ℕ) (r : ℕ) :
    ∀ (fuel start len : ℕ),
      (simpRangeVecSum N g fuel start len).getD r 0 = simpRangeSum N (fun i => (g i).getD r 0) fuel start len
  | 0, start, len => by
    unfold simpRangeVecSum simpRangeSum
    split_ifs
    · simp
    · exact vecScale_getD (simpWeight N start) (g start) r
  | fuel + 1, start, len => by
    unfold simpRangeVecSum simpRangeSum
    split_ifs
    · simp
    · exact vecScale_getD (simpWeight N start) (g start) r
    · rw [vecAdd_getD, simpRangeVecSum_getD N g r fuel, simpRangeVecSum_getD N g r fuel]

/-- Exact `P = 10^{36}` Simpson enclosure on `[A, B]` using single-pass `simpRangeVecSum`. -/
theorem compositeSimpsonAB_bracket36 {f : ℝ → ℝ} {A B : ℝ} {N hN fuel r : ℕ}
    (hN1 : 1 ≤ N) (hfuel : 2 * N + 1 ≤ 2 ^ fuel)
    (hh : (B - A) / (2 * (N : ℝ)) = (hN : ℝ) / (P36 : ℝ))
    (gLo gHi : ℕ → List ℕ)
    (hpts : ∀ i ≤ 2 * N,
      (((gLo i).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤ f (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) ∧
      f (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) ≤ (((gHi i).getD r 0 : ℕ) : ℝ) / (P36 : ℝ)) :
    let swL := (simpRangeVecSum N gLo fuel 0 (2 * N + 1)).getD r 0
    let swH := (simpRangeVecSum N gHi fuel 0 (2 * N + 1)).getD r 0
    let sLo := (swL * hN) / (3 * P36)
    let sHi := (swH * hN + (3 * P36 - 1)) / (3 * P36)
    (sLo : ℝ) / (P36 : ℝ) ≤ compositeSimpsonAB f A B N ∧
    compositeSimpsonAB f A B N ≤ (sHi : ℝ) / (P36 : ℝ) := by
  dsimp only
  rw [simpRangeVecSum_getD, simpRangeVecSum_getD]
  unfold compositeSimpsonAB
  rw [compositeSimpson_eq_weighted_sum (fun t => f (A + t)) hN1, hh]
  set gl : ℕ → ℕ := fun i => (gLo i).getD r 0
  set gh : ℕ → ℕ := fun i => (gHi i).getD r 0
  have hsum_eq : ∀ (g : ℕ → ℕ), (simpRangeSum N g fuel 0 (2 * N + 1) : ℝ) =
      ∑ i ∈ Finset.range (2 * N + 1), (simpWeight N i : ℝ) * (g i : ℝ) := fun g => by
    -- Reuse `simpRangeSum` structural identity cleanly by induction
    have haux : ∀ (fl st ln : ℕ), ln ≤ 2 ^ fl →
        (simpRangeSum N g fl st ln : ℝ) = ∑ i ∈ Finset.Ico st (st + ln), (simpWeight N i : ℝ) * (g i : ℝ) := by
      intro fl
      induction fl with
      | zero =>
        intro st ln hln
        unfold simpRangeSum
        have hle1 : ln ≤ 1 := by simpa using hln
        rcases Nat.le_iff_lt_or_eq.mp hle1 with hlt | rfl
        · have h0 : ln = 0 := Nat.lt_one_iff.mp hlt; subst h0; simp
        · simp
      | succ fl ih =>
        intro st ln hln
        unfold simpRangeSum
        by_cases h0 : ln = 0
        · subst h0; simp
        · have h0b : (ln == 0) = false := beq_false_of_ne h0
          simp only [h0b, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : ln = 1
          · subst h1; simp
          · have h1b : (ln == 1) = false := beq_false_of_ne h1
            simp only [h1b, Bool.false_eq_true, ↓reduceIte]
            have hdm := Nat.div_add_mod ln 2
            have hlt2 := Nat.mod_lt ln (by norm_num : 0 < 2)
            have hpow : 2 ^ (fl + 1) = 2 * 2 ^ fl := by rw [pow_succ, mul_comm]
            have hhalf_le : ln / 2 ≤ 2 ^ fl := Nat.div_le_of_le_mul (hpow ▸ hln)
            have hhalf_le_ln : ln / 2 ≤ ln := Nat.div_le_self ln 2
            have hrem_le : ln - ln / 2 ≤ 2 ^ fl := by
              have hsub : ln - ln / 2 = ln / 2 + ln % 2 := by zify [hhalf_le_ln]; linarith
              rw [hsub]
              rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hm0 | hm1
              · have hm : ln % 2 = 0 := Nat.lt_one_iff.mp hm0; rw [hm, add_zero]; exact hhalf_le
              · rw [hm1]; exact Nat.lt_of_mul_lt_mul_left (show 2 * (ln / 2) < 2 * 2 ^ fl by linarith)
            have hend : st + ln / 2 + (ln - ln / 2) = st + ln := by zify [hhalf_le_ln]; ring
            rw [Nat.cast_add, ih st (ln / 2) hhalf_le, ih (st + ln / 2) (ln - ln / 2) hrem_le, hend]
            exact Finset.sum_Ico_consecutive _ (Nat.le_add_right st (ln / 2)) (Nat.add_le_add_left hhalf_le_ln st)
    simpa [Nat.Ico_zero_eq_range] using haux fuel 0 (2 * N + 1) hfuel
  have hsumL : (simpRangeSum N gl fuel 0 (2 * N + 1) : ℝ) / (P36 : ℝ) ≤
      ∑ i ∈ Finset.range (2 * N + 1), (simpWeight N i : ℝ) * f (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) := by
    rw [hsum_eq gl, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hpts i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1 (Nat.cast_nonneg _)
  have hsumH : (∑ i ∈ Finset.range (2 * N + 1), (simpWeight N i : ℝ) * f (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ)))) ≤
      (simpRangeSum N gh fuel 0 (2 * N + 1) : ℝ) / (P36 : ℝ) := by
    rw [hsum_eq gh, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hpts i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2 (Nat.cast_nonneg _)
  have h3P : 0 < 3 * P36 := Nat.mul_pos (by norm_num) P36_pos
  have h3P2R : (0 : ℝ) < 3 * (P36 : ℝ) * (P36 : ℝ) := mul_pos (mul_pos (by norm_num) P36_posR) P36_posR
  have hh3_nn : (0 : ℝ) ≤ (hN : ℝ) / (P36 : ℝ) / 3 := div_nonneg (div_nonneg (Nat.cast_nonneg _) P36_posR.le) (by norm_num)
  constructor
  · have h1 : (((simpRangeSum N gl fuel 0 (2 * N + 1) * hN) / (3 * P36) : ℕ) : ℝ) * (3 * (P36 : ℝ)) ≤
        (simpRangeSum N gl fuel 0 (2 * N + 1) : ℝ) * (hN : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (simpRangeSum N gl fuel 0 (2 * N + 1) * hN) (3 * P36)
    have h2 : (((simpRangeSum N gl fuel 0 (2 * N + 1) * hN) / (3 * P36) : ℕ) : ℝ) / (P36 : ℝ) ≤
        ((hN : ℝ) / (P36 : ℝ) / 3) * ((simpRangeSum N gl fuel 0 (2 * N + 1) : ℝ) / (P36 : ℝ)) := by
      calc (((simpRangeSum N gl fuel 0 (2 * N + 1) * hN) / (3 * P36) : ℕ) : ℝ) / (P36 : ℝ)
          = ((((simpRangeSum N gl fuel 0 (2 * N + 1) * hN) / (3 * P36) : ℕ) : ℝ) * (3 * (P36 : ℝ))) / (3 * (P36 : ℝ) * (P36 : ℝ)) := by
            field_simp [P36_posR.ne']
        _ ≤ ((simpRangeSum N gl fuel 0 (2 * N + 1) : ℝ) * (hN : ℝ)) / (3 * (P36 : ℝ) * (P36 : ℝ)) :=
            div_le_div_of_nonneg_right h1 h3P2R.le
        _ = ((hN : ℝ) / (P36 : ℝ) / 3) * ((simpRangeSum N gl fuel 0 (2 * N + 1) : ℝ) / (P36 : ℝ)) := by ring
    exact h2.trans (mul_le_mul_of_nonneg_left hsumL hh3_nn)
  · have hmod := Nat.div_add_mod (simpRangeSum N gh fuel 0 (2 * N + 1) * hN + (3 * P36 - 1)) (3 * P36)
    have hlt : (simpRangeSum N gh fuel 0 (2 * N + 1) * hN + (3 * P36 - 1)) % (3 * P36) ≤ 3 * P36 - 1 :=
      Nat.le_sub_one_of_lt (Nat.mod_lt _ h3P)
    have hnat : simpRangeSum N gh fuel 0 (2 * N + 1) * hN ≤
        ((simpRangeSum N gh fuel 0 (2 * N + 1) * hN + (3 * P36 - 1)) / (3 * P36)) * (3 * P36) := by
      linarith [mul_comm (3 * P36) ((simpRangeSum N gh fuel 0 (2 * N + 1) * hN + (3 * P36 - 1)) / (3 * P36))]
    have h1 : (simpRangeSum N gh fuel 0 (2 * N + 1) : ℝ) * (hN : ℝ) ≤
        (((simpRangeSum N gh fuel 0 (2 * N + 1) * hN + (3 * P36 - 1)) / (3 * P36) : ℕ) : ℝ) * (3 * (P36 : ℝ)) := by
      exact_mod_cast hnat
    have h2 : ((hN : ℝ) / (P36 : ℝ) / 3) * ((simpRangeSum N gh fuel 0 (2 * N + 1) : ℝ) / (P36 : ℝ)) ≤
        (((simpRangeSum N gh fuel 0 (2 * N + 1) * hN + (3 * P36 - 1)) / (3 * P36) : ℕ) : ℝ) / (P36 : ℝ) := by
      calc ((hN : ℝ) / (P36 : ℝ) / 3) * ((simpRangeSum N gh fuel 0 (2 * N + 1) : ℝ) / (P36 : ℝ))
          = ((simpRangeSum N gh fuel 0 (2 * N + 1) : ℝ) * (hN : ℝ)) / (3 * (P36 : ℝ) * (P36 : ℝ)) := by ring
        _ ≤ ((((simpRangeSum N gh fuel 0 (2 * N + 1) * hN + (3 * P36 - 1)) / (3 * P36) : ℕ) : ℝ) * (3 * (P36 : ℝ))) /
            (3 * (P36 : ℝ) * (P36 : ℝ)) := div_le_div_of_nonneg_right h1 h3P2R.le
        _ = (((simpRangeSum N gh fuel 0 (2 * N + 1) * hN + (3 * P36 - 1)) / (3 * P36) : ℕ) : ℝ) / (P36 : ℝ) := by
            field_simp [P36_posR.ne']
    exact (mul_le_mul_of_nonneg_left hsumH hh3_nn).trans h2

/-- **One-Shot Scale-Invariant Row-`n` Cubic Hyperbolicity Certifier:**
    For ANY row `n : ℕ` and ANY scale `c > 0`, given two-sided brackets for the scaled moments
    `S k = c^{-2k} * M k` (`k = n, n+1, n+2, n+3`), certifies `IsHyperbolicRealPoly (jensenPoly γ 3 n)`! -/
theorem rowN_deg3_hyperbolic_of_scaled_moment_brackets {γ M S : ℕ → ℝ} {n : ℕ} {c : ℝ}
    (hc : 0 < c)
    (hγ : ∀ k : ℕ, γ k = ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * M k)
    (hS : ∀ k : ℕ, S k = M k / c ^ (2 * k))
    {m0L m0H m1L m1H m2L m2H m3L m3H L0 U0 L1 U1 sL0 sU0 sL1 sU1 : ℝ}
    (hm0L : 0 < m0L) (hm1L : 0 < m1L) (hm2L : 0 < m2L) (hm3L : 0 < m3L)
    (hb0 : m0L ≤ S n ∧ S n ≤ m0H) (hb1 : m1L ≤ S (n + 1) ∧ S (n + 1) ≤ m1H)
    (hb2 : m2L ≤ S (n + 2) ∧ S (n + 2) ≤ m2H) (hb3 : m3L ≤ S (n + 3) ∧ S (n + 3) ≤ m3H)
    (hL0_pos : 0 < L0) (hL1_pos : 0 < L1)
    (hsL0_pos : 0 < sL0) (hsU0_pos : 0 < sU0) (hsL1_pos : 0 < sL1) (hsU1_pos : 0 < sU1)
    (hL0_le : L0 ≤ 1 - (((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) * (m0H * m2H) / m1L ^ 2)
    (hU0_ge : 1 - (((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) * (m0L * m2L) / m1H ^ 2 ≤ U0)
    (hL1_le : L1 ≤ 1 - (((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 5 : ℕ) : ℝ)) * (m1H * m3H) / m2L ^ 2)
    (hU1_ge : 1 - (((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 5 : ℕ) : ℝ)) * (m1L * m3L) / m2H ^ 2 ≤ U1)
    (hqL0 : sL0 ^ 2 ≤ L0) (hqU0 : U0 ≤ sU0 ^ 2) (hqL1 : sL1 ^ 2 ≤ L1) (hqU1 : U1 ≤ sU1 ^ 2)
    (hj1 : 1 / sL1 - 1 / sU0 ≤ 1) (hj2 : 1 / sL0 - 1 / sU1 ≤ 1) :
    IsHyperbolicRealPoly (jensenPoly γ 3 n) := by
  have hS_pos : ∀ k, (0 < S k → 0 < M k) := fun k hk => by
    rw [hS k, div_pos_iff_of_pos_right (pow_pos hc _)] at hk; exact hk
  have hS0 : 0 < S n := lt_of_lt_of_le hm0L hb0.1
  have hS1 : 0 < S (n + 1) := lt_of_lt_of_le hm1L hb1.1
  have hS2 : 0 < S (n + 2) := lt_of_lt_of_le hm2L hb2.1
  have hS3 : 0 < S (n + 3) := lt_of_lt_of_le hm3L hb3.1
  have hM0 : 0 < M n := hS_pos n hS0
  have hM1 : 0 < M (n + 1) := hS_pos (n + 1) hS1
  have hM2 : 0 < M (n + 2) := hS_pos (n + 2) hS2
  have hM3 : 0 < M (n + 3) := hS_pos (n + 3) hS3
  have hfk_pos : ∀ k : ℕ, (0 : ℝ) < (Nat.factorial k : ℝ) := fun k => Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hg0 : 0 < γ n := by rw [hγ]; positivity
  have hg1 : 0 < γ (n + 1) := by rw [hγ]; positivity
  have hg2 : 0 < γ (n + 2) := by rw [hγ]; positivity
  have hg3 : 0 < γ (n + 3) := by rw [hγ]; positivity
  have hscale_ratio : ∀ k : ℕ, S (k + 1) ≠ 0 → M k * M (k + 2) / M (k + 1) ^ 2 = S k * S (k + 2) / S (k + 1) ^ 2 := fun k _ => by
    rw [hS k, hS (k + 1), hS (k + 2)]
    have hc2k : c ^ (2 * (k + 1)) = c ^ 2 * c ^ (2 * k) := by rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]
    have hc4k : c ^ (2 * (k + 2)) = c ^ 4 * c ^ (2 * k) := by rw [show 2 * (k + 2) = 4 + 2 * k by ring, pow_add]
    rw [hc2k, hc4k]; field_simp [hc.ne', (pow_pos hc (2 * k)).ne']
  have htr_eq : ∀ k : ℕ, S (k + 1) ≠ 0 →
      turanRatio γ k = (((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 3 : ℕ) : ℝ)) * (S k * S (k + 2)) / S (k + 1) ^ 2 := fun k hk1 => by
    unfold turanRatio; rw [hγ k, hγ (k + 1), hγ (k + 2)]
    have hf1 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]
    have hf2 : (Nat.factorial (k + 2) : ℝ) = ((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]
    have h21 : (Nat.factorial (2 * (k + 1)) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have h22 : (Nat.factorial (2 * (k + 2)) : ℝ) = ((2 * k + 4 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) * (Nat.factorial (2 * (k + 1)) : ℝ) := by
      rw [show 2 * (k + 2) = (2 * k + 3) + 1 by ring, Nat.factorial_succ, show 2 * k + 3 = (2 * (k + 1)) + 1 by ring, Nat.factorial_succ]
      push_cast; ring
    have hM1ne : M (k + 1) ≠ 0 := by intro h0; rw [hS (k + 1), h0, zero_div] at hk1; exact hk1 rfl
    have hstep : (((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ) * M k *
        ((Nat.factorial (k + 2) : ℝ) / (Nat.factorial (2 * (k + 2)) : ℝ) * M (k + 2))) /
        ((Nat.factorial (k + 1) : ℝ) / (Nat.factorial (2 * (k + 1)) : ℝ) * M (k + 1)) ^ 2) =
        (((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 3 : ℕ) : ℝ)) * (M k * M (k + 2) / M (k + 1) ^ 2) := by
      rw [hf2, hf1, h22, h21]
      field_simp [(hfk_pos k).ne', (hfk_pos (2 * k)).ne', (show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity),
        (show ((2 * k + 1 : ℕ) : ℝ) ≠ 0 by positivity), (show ((2 * k + 2 : ℕ) : ℝ) ≠ 0 by positivity),
        (show ((2 * k + 3 : ℕ) : ℝ) ≠ 0 by positivity), (show ((2 * k + 4 : ℕ) : ℝ) ≠ 0 by positivity), hM1ne]
      push_cast; ring
    rw [hstep, hscale_ratio k hk1]; ring
  have hr0_eq := htr_eq n hS1.ne'
  have hr1_eq : turanRatio γ (n + 1) =
      (((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 5 : ℕ) : ℝ)) * (S (n + 1) * S (n + 3)) / S (n + 2) ^ 2 := by
    have h := htr_eq (n + 1) hS2.ne'
    have h1 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((2 * (n + 1) + 3 : ℕ) : ℝ) = ((2 * n + 5 : ℕ) : ℝ) := by push_cast; ring
    rwa [h1, h2] at h
  have hbr_rat : ∀ {c0 aL a aH bL b bH dL d dH : ℝ}, 0 ≤ c0 → 0 < aL → aL ≤ a → a ≤ aH →
      0 < bL → bL ≤ b → b ≤ bH → 0 < dL → dL ≤ d → d ≤ dH →
      c0 * (aL * bL) / dH ^ 2 ≤ c0 * (a * b) / d ^ 2 ∧ c0 * (a * b) / d ^ 2 ≤ c0 * (aH * bH) / dL ^ 2 := by
    intro c0 aL a aH bL b bH dL d dH hc0 haL ha haH hbL hb hbH hdL hd hdH
    have hd_pos : 0 < d := lt_of_lt_of_le hdL hd
    exact ⟨div_le_div₀ (mul_nonneg hc0 (mul_nonneg (haL.le.trans ha) (hbL.le.trans hb)))
        (mul_le_mul_of_nonneg_left (mul_le_mul ha hb hbL.le (haL.trans_le ha).le) hc0)
        (sq_pos_of_pos hd_pos) (pow_le_pow_left₀ hd_pos.le hdH 2),
      div_le_div₀ (mul_nonneg hc0 (mul_nonneg (haL.le.trans (ha.trans haH)) (hbL.le.trans (hb.trans hbH))))
        (mul_le_mul_of_nonneg_left (mul_le_mul haH hbH (hbL.trans_le hb).le (haL.trans_le (ha.trans haH)).le) hc0)
        (sq_pos_of_pos hdL) (pow_le_pow_left₀ hdL.le hd 2)⟩
  have h0b := hbr_rat (c0 := ((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) (by positivity)
    hm0L hb0.1 hb0.2 hm2L hb2.1 hb2.2 hm1L hb1.1 hb1.2
  have h1b := hbr_rat (c0 := ((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 5 : ℕ) : ℝ)) (by positivity)
    hm1L hb1.1 hb1.2 hm3L hb3.1 hb3.2 hm2L hb2.1 hb2.2
  have he0_lo : L0 ≤ turanDeficit γ n := by unfold turanDeficit; rw [hr0_eq]; linarith [h0b.2]
  have he0_hi : turanDeficit γ n ≤ U0 := by unfold turanDeficit; rw [hr0_eq]; linarith [h0b.1]
  have he1_lo : L1 ≤ turanDeficit γ (n + 1) := by unfold turanDeficit; rw [hr1_eq]; linarith [h1b.2]
  have he1_hi : turanDeficit γ (n + 1) ≤ U1 := by unfold turanDeficit; rw [hr1_eq]; linarith [h1b.1]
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

#print axioms loPow36_le
#print axioms hiPow36_ge
#print axioms expPos36_small_sound
#print axioms expPos36_any_sound
#print axioms expNeg36_bracket_sound
#print axioms composite_simpsonAB_error_bound
#print axioms compositeSimpsonAB_bracket36
#print axioms rowN_deg3_hyperbolic_of_scaled_moment_brackets

end ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
