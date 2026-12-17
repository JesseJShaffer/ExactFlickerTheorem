import Goldbach.Research.LegendreFirstOwner.AnnulusBSafePrimitivityAndWall252
import Goldbach.Research.LegendreFirstOwner.AnnulusSpeciesAnnihilatorAndScreenedLagBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.LegendrePrimitiveCharacterHeightRateAndWall252Bridge
noncomputable section

open Finset
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
open ExactFlickerTheorem.RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {a b k x n d N P : ℕ}

/-!
# Unconditional Primitive-Character Factorial `heightRate` Ceilings & All-`N` `251.96 / 161.97` Walls (`v3.69`)

Analytic (`Compiled ℝ/ℂ folder`, zero `sorry`, zero forbidden tokens) closure of `G-06` and discharge
of the explicit `heightRate ≤ rho0` hypothesis in `AnnulusBSafePrimitivityAndWall252` for BOTH
Gaussian `C₅` (`gaussAccept`, via primitive `χ₄`) and Full Eisenstein `C₃` (`eisenAccept`, via
primitive `χ₃`):

1. **Unified Primitive-Character Factorial-Convolution Engine:**
   Exploits `|∑_{Ioc a b} χ_q| ≤ 1` (`3×` sharper than period-12 `chartSign`'s `≤ 3`),
   `L₄(b) ≥ 2/3`, `L₃(b) ≥ 1/2`, `|T₄(b)| ≤ 3/8`, and exact `χ₃` cancellation `-log 2/2 + log 4/4 = 0`
   (`|T₃(b)| ≤ 3/8`) to prove:
     `|S₄(x)| ≤ 57 / 16` (`3.5625` vs `14`), `|S₃(x)| ≤ 19 / 4` (`4.75` vs `14`).
2. **Sharp Half-Bank `heightRate` Ceilings (`3.06× / 2.48×` Tighter Error Constants):**
     `heightRate (quadPrimes gaussAccept a b) ≤ (1 / 2) * log (log b / log a) + (81 / 16) / log a`,
     `heightRate (quadPrimes eisenAccept a b) ≤ (1 / 2) * log (log b / log a) + (25 / 4) / log a`.
3. **Unconditional All-`N` Discharge of `AnnulusBSafePrimitivityAndWall252` Single-Chart Walls:**
   - `√N` `ρ ≤ 52/100` (`Wall 174.4`): `N ≥ 2^92` (`C₅`), `N ≥ 2^112` (`C₃`)
   - `√N` `ρ ≤ 36/100` (`Wall 251.96 / 259.63`, `5.14×` Astra's `49.024`): `N ≥ 2^1182` (`C₅`), `N ≥ 2^1440` (`C₃`)
   - `icbrtNat N` `ρ ≤ 56/100` (`Wall 161.97 / 166.91`): `N ≥ 2^2226` (`C₅`), `N ≥ 2^2712` (`C₃`)
-/

-- ============================================================================
-- Section 1: Elementary Log Bounds (`log 3`, `log j / j` Antitonicity, `floor_log_ratio_pow`)
-- ============================================================================

/-- Tight rational sandwich for `Real.log 3` from `log 3 = 2 * log 2 - log (4 / 3)`. -/
theorem log_three_sandwich :
    (1098 / 1000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (10987 / 10000 : ℝ) := by
  have h2 := log_two_atanh_threeTerm_sandwich
  have h43 := log_four_thirds_atanh_threeTerm_sandwich
  have heq : Real.log (3 : ℝ) = 2 * Real.log 2 - Real.log (4 / 3 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [heq]
  constructor <;> linarith [h2.1, h2.2, h43.1, h43.2]

/-- Antitonicity of `log j / j` for all `j ≥ 3` (zero derivatives: `j * log((j+1)/j) ≤ 1 ≤ log 3 ≤ log j`). -/
theorem log_div_antitone_ge3 {j : ℕ} (hj : 3 ≤ j) :
    Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ Real.log (j : ℝ) / (j : ℝ) := by
  have hjR : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hlog3 : (1 : ℝ) ≤ Real.log (j : ℝ) :=
    le_trans (by linarith [log_three_sandwich.1]) (Real.log_le_log (by norm_num) hjR)
  have hstep := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((j : ℝ) + 1) / (j : ℝ) by positivity)
  rw [Real.log_div (by positivity) hj_pos.ne'] at hstep
  have hmul : (j : ℝ) * (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hstep hj_pos.le
    have h2 : (j : ℝ) * (((j : ℝ) + 1) / (j : ℝ) - 1) = 1 := by field_simp [hj_pos.ne']; ring
    linarith
  push_cast
  rw [div_le_div_iff₀ (by positivity) hj_pos]
  linarith

/-- Iterated antitonicity: `3 ≤ a ≤ b → log b / b ≤ log a / a`. -/
theorem log_div_le_of_le_ge3 (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log (b : ℝ) / (b : ℝ) ≤ Real.log (a : ℝ) / (a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (log_div_antitone_ge3 (ha.trans hj)).trans ih

/-- General `k`-th root floor log-ratio bound: if `1 ≤ k`, `2 ≤ a ≤ b`, and `b < (a + 1) ^ k`, then
`Real.log (Real.log b / Real.log a) ≤ Real.log k + Real.log 2 / Real.log a`. -/
theorem floor_log_ratio_pow (hk : 1 ≤ k) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b < (a + 1) ^ k) :
    Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤
      Real.log (k : ℝ) + Real.log 2 / Real.log (a : ℝ) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast ha.trans hab
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hla : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hlb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hmul : (b : ℝ) ≤ (2 * (a : ℝ)) ^ k := by
    have hlt : (b : ℝ) < ((a : ℝ) + 1) ^ k := by exact_mod_cast hb
    exact hlt.le.trans (pow_le_pow_left₀ (by positivity) (by linarith) k)
  have hlogb := Real.log_le_log (by linarith : (0 : ℝ) < (b : ℝ)) hmul
  rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlogb
  have hstep := Real.log_le_sub_one_of_pos (div_pos (div_pos hlb hla) hkR)
  rw [Real.log_div (div_pos hlb hla).ne' hkR.ne'] at hstep
  have hrat : Real.log (b : ℝ) / Real.log (a : ℝ) / (k : ℝ) - 1 ≤ Real.log 2 / Real.log (a : ℝ) := by
    rw [div_div, sub_le_iff_le_add, div_le_iff₀ (mul_pos hla hkR)]
    have hEq : (Real.log 2 / Real.log (a : ℝ) + 1) * (Real.log (a : ℝ) * (k : ℝ)) =
        (k : ℝ) * (Real.log 2 + Real.log (a : ℝ)) := by field_simp [hla.ne']
    linarith
  linarith

-- ============================================================================
-- Section 2: Unified Abel Damping & Character-Factorial Convolution Engine
-- ============================================================================

private lemma sum_Icc_add_Ioc (f : ℕ → ℝ) (hab : a ≤ b) :
    (∑ j ∈ Icc 1 a, f j) + ∑ j ∈ Ioc a b, f j = ∑ j ∈ Icc 1 b, f j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [sum_Icc_succ_top (Nat.succ_pos j), sum_Ioc_succ_top hj, ← add_assoc, ih]

private lemma damped_cut_upper (f w : ℕ → ℝ) {C : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ n, a ≤ n → n ≤ b → ∑ j ∈ Ioc a n, f j ≤ C)
    (hp : 0 ≤ w (b + 1)) (hw : ∀ j, a < j → w (j + 1) ≤ w j) :
    ∑ j ∈ Ioc a b, f j * w j ≤ C * w (a + 1) := by
  have hstep (n : ℕ) (hn : a ≤ n) (hnb : n ≤ b) :
      ∑ j ∈ Ioc a n, f j * w j ≤ C * w (a + 1) + ((∑ j ∈ Ioc a n, f j) - C) * w (n + 1) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hkb := (Nat.le_succ k).trans hnb
      rw [sum_Ioc_succ_top hk, sum_Ioc_succ_top hk]
      have hsum := hf (k + 1) (hk.trans (Nat.le_succ k)) hnb
      rw [sum_Ioc_succ_top hk] at hsum
      have hprod : 0 ≤ (C - (∑ j ∈ Ioc a k, f j + f (k + 1))) * (w (k + 1) - w (k + 1 + 1)) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (hw (k + 1) (Nat.lt_succ_of_le hk)))
      linarith [ih hkb]
  exact (hstep b hab le_rfl).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf b hab le_rfl)) hp))

private lemma damped_char_cut (χ : ℕ → ℤ) (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hwin : ∀ n, |∑ j ∈ Ioc a n, χ j| ≤ 1)
    (hp : 0 ≤ w (b + 1)) (hw : ∀ j, a < j → w (j + 1) ≤ w j) :
    |∑ j ∈ Ioc a b, (χ j : ℝ) * w j| ≤ w (a + 1) := by
  have hu (n : ℕ) : |∑ j ∈ Ioc a n, (χ j : ℝ)| ≤ 1 := by exact_mod_cast hwin n
  apply abs_le.mpr
  constructor
  · have hlo := damped_cut_upper (fun j => -(χ j : ℝ)) w (C := 1) hab
      (fun n _ _ => by rw [sum_neg_distrib]; linarith [(abs_le.mp (hu n)).1]) hp hw
    simp only [neg_mul, sum_neg_distrib] at hlo
    linarith
  · have hhi := damped_cut_upper (fun j => (χ j : ℝ)) w (C := 1) hab
      (fun n _ _ => (abs_le.mp (hu n)).2) hp hw
    linarith

private lemma mangoldtReal_nonneg' (d : ℕ) : 0 ≤ mangoldtReal d := by
  unfold mangoldtReal
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime h.ne_one).one_le)
  · exact le_rfl

private lemma log_eq_sum_mangoldt_dvd (hn : 0 < n) (hx : n ≤ x) :
    Real.log (n : ℝ) = ∑ d ∈ Icc 1 x, if d ∣ n then mangoldtReal d else 0 := by
  have hs : (∑ d ∈ Icc 1 n, if d ∣ n then mangoldtReal d else 0) =
      ∑ d ∈ Icc 1 x, if d ∣ n then mangoldtReal d else 0 :=
    sum_subset (Icc_subset_Icc_right hx) fun d hd h => ite_eq_right fun hh =>
      h (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, Nat.le_of_dvd hn hh⟩)
  rw [← hs]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := legendre_factorial_log_valuation_eq (k + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
    (by exact_mod_cast Nat.factorial_ne_zero k), legendre_factorial_log_valuation_eq k] at h
  have hext : ∑ d ∈ Icc 1 k, ((k / d : ℕ) : ℝ) * mangoldtReal d =
      ∑ d ∈ Icc 1 (k + 1), ((k / d : ℕ) : ℝ) * mangoldtReal d := by
    rw [sum_Icc_succ_top (Nat.succ_pos k), Nat.div_eq_of_lt (Nat.lt_succ_self k)]
    simp
  rw [hext] at h
  apply add_right_cancel (b := ∑ d ∈ Icc 1 (k + 1), ((k / d : ℕ) : ℝ) * mangoldtReal d)
  rw [h, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.succ_div]
  split_ifs <;> push_cast <;> ring

private lemma sum_multiples_Icc (hd : 0 < d) (x : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 x, if d ∣ n then f n else 0) = ∑ j ∈ Icc 1 (x / d), f (j * d) := by
  rw [← sum_filter]
  refine sum_bij' (fun n _ => n / d) (fun j _ => j * d) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h, dv⟩ := mem_filter.mp hn
    have he := Nat.div_mul_cancel dv
    exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (by rw [he]; exact (mem_Icc.mp h).1),
      Nat.div_le_div_right (mem_Icc.mp h).2⟩
  · intro j hj
    obtain ⟨h, g⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h hd, (Nat.le_div_iff_mul_le hd).mp g⟩,
      dvd_mul_left ..⟩
  · exact fun n hn => Nat.div_mul_cancel (mem_filter.mp hn).2
  · exact fun j _ => Nat.mul_div_cancel _ hd
  · exact fun n hn => congrArg f (Nat.div_mul_cancel (mem_filter.mp hn).2).symm

/-- Character partial `L`-sum `L_χ(b) = ∑_{j=1}^b χ(j) / j`. -/
def charLSum (χ : ℕ → ℤ) (b : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 b, (χ j : ℝ) / (j : ℝ)

/-- Character-weighted von Mangoldt mass `S_χ(x) = ∑_{d=1}^x χ(d) * Λ(d) / d`. -/
def charSMass (χ : ℕ → ℤ) (x : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 x, (χ d : ℝ) * mangoldtReal d / (d : ℝ)

/-- Exact primitive character-factorial convolution identity:
`∑_{j=1}^x χ(j) log(j)/j = ∑_{d=1}^x (χ(d) Λ(d)/d) * L_χ(x / d)`. -/
theorem char_factorial_fold (χ : ℕ → ℤ) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (x : ℕ) :
    ∑ j ∈ Icc 1 x, (χ j : ℝ) * (Real.log (j : ℝ) / (j : ℝ)) =
      ∑ d ∈ Icc 1 x, ((χ d : ℝ) * mangoldtReal d / (d : ℝ)) * charLSum χ (x / d) := by
  have hf (n : ℕ) (hn : n ∈ Icc 1 x) :
      (χ n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) =
        ∑ d ∈ Icc 1 x, if d ∣ n then (χ n : ℝ) * (mangoldtReal d / (n : ℝ)) else 0 := by
    rw [log_eq_sum_mangoldt_dvd (mem_Icc.mp hn).1 (mem_Icc.mp hn).2, div_eq_mul_inv, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp [div_eq_mul_inv]
  rw [sum_congr rfl hf, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_multiples_Icc (mem_Icc.mp hd).1 x (fun n => (χ n : ℝ) * (mangoldtReal d / (n : ℝ))),
    charLSum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hmul, Int.cast_mul, Nat.cast_mul]
  ring

/-- Unified sharp bound on `|S_χ(x)|`: with `|∑_{Ioc} χ| ≤ 1`, `L_χ ≥ cL > 0`, `|T_χ| ≤ cT`,
gives `|S_χ(x)| ≤ (2 + cT) / cL` for EVERY `x ≥ 1`! -/
theorem char_SMass_abs_le (χ : ℕ → ℤ) {cL cT : ℝ}
    (hmul : ∀ a b, χ (a * b) = χ a * χ b)
    (habs : ∀ n, |χ n| ≤ 1)
    (hwin : ∀ a b, |∑ j ∈ Ioc a b, χ j| ≤ 1)
    (hcL : 0 < cL)
    (hLlo : ∀ b, 0 < b → cL ≤ charLSum χ b)
    (hTbd : ∀ b, 0 < b → |∑ j ∈ Icc 1 b, (χ j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))| ≤ cT)
    (hx : 0 < x) :
    |charSMass χ x| ≤ (2 + cT) / cL := by
  have htail (u v : ℕ) (huv : u ≤ v) : |charLSum χ v - charLSum χ u| ≤ 1 / ((u : ℝ) + 1) := by
    have hh := damped_char_cut χ (fun j => (j : ℝ)⁻¹) huv (hwin u) (by positivity)
      (fun j hj => inv_anti₀ (by exact_mod_cast Nat.zero_lt_of_lt hj) (by push_cast; linarith))
    unfold charLSum
    rw [← sum_Icc_add_Ioc (fun j => (χ j : ℝ) / (j : ℝ)) huv, add_sub_cancel_left]
    simpa only [div_eq_mul_inv, one_mul, Nat.cast_add, Nat.cast_one] using hh
  have hprice (d : ℕ) (hd : d ∈ Icc 1 x) :
      |((χ d : ℝ) * mangoldtReal d / (d : ℝ)) * (charLSum χ x - charLSum χ (x / d))| ≤
        mangoldtReal d / (x : ℝ) := by
    have hdp : 0 < d := (mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdp
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have h1 : |(χ d : ℝ) * mangoldtReal d / (d : ℝ)| ≤ mangoldtReal d / (d : ℝ) := by
      rw [abs_div, abs_mul, abs_of_nonneg (mangoldtReal_nonneg' d), abs_of_pos hdR]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (mangoldtReal_nonneg' d) (by exact_mod_cast habs d)) hdR.le
    have h2 : |charLSum χ x - charLSum χ (x / d)| ≤ (d : ℝ) / (x : ℝ) := by
      refine (htail (x / d) x (Nat.div_le_self x d)).trans ?_
      rw [div_le_div_iff₀ (by positivity) hxR]
      have hlt : (x : ℝ) < (d : ℝ) * (((x / d : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ x hdp
      linarith
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (mangoldtReal_nonneg' d) hdR.le)).trans_eq ?_
    field_simp [hdR.ne', hxR.ne']
  set S := charSMass χ x
  set T := ∑ d ∈ Icc 1 x, ((χ d : ℝ) * mangoldtReal d / (d : ℝ)) * charLSum χ (x / d)
  have hTb : |T| ≤ cT := by unfold T; rw [← char_factorial_fold χ hmul x]; exact hTbd x hx
  have hdiff : |S * charLSum χ x - T| ≤ 2 := by
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    unfold S T charSMass
    rw [sum_mul, ← sum_sub_distrib]
    simp only [← mul_sub]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ hd => hprice _ hd).trans ?_)
    rw [← sum_div, ← chebyshevPsi]
    exact (div_le_iff₀ hxR).mpr (chebyshev_psi_le_two_mul x)
  have hLx : cL ≤ charLSum χ x := hLlo x hx
  have hLpos : 0 < charLSum χ x := lt_of_lt_of_le hcL hLx
  have hprod : |S| * charLSum χ x ≤ 2 + cT := by
    rw [← abs_of_pos hLpos, ← abs_mul]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hdiff).1, (abs_le.mp hTb).1],
      by linarith [(abs_le.mp hdiff).2, (abs_le.mp hTb).2]⟩
  exact (le_div_iff₀ hcL).mpr
    (le_trans (mul_le_mul_of_nonneg_left hLx (abs_nonneg S)) hprod)

/-- Unified half-bank prime reciprocal sum bound from `|S_χ(x)| ≤ B`:
for `2 ≤ a ≤ b`, `∑_{d ∈ Ioc a b} (1 + χ d) * Λ(d) / (d * log d) ≤ log(log b / log a) + (3 + 2 * B) / log a`. -/
theorem damped_split_char_upper (χ : ℕ → ℤ) {B : ℝ}
    (hSbd : ∀ x, 0 < x → |charSMass χ x| ≤ B) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ d ∈ Ioc a b, ((1 + (χ d : ℝ)) * mangoldtReal d / (d : ℝ)) * (Real.log (d : ℝ))⁻¹ ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + (3 + 2 * B) / Real.log (a : ℝ) := by
  let sw : ℕ → ℝ := fun d => (1 + (χ d : ℝ)) * mangoldtReal d / (d : ℝ)
  let ls : ℕ → ℝ := fun d => Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ)
  have hband (m : ℕ) (hm : 0 < m) :
      -(1 + B) ≤ (∑ d ∈ Icc 1 m, sw d) - Real.log (m : ℝ) ∧
      (∑ d ∈ Icc 1 m, sw d) - Real.log (m : ℝ) ≤ 2 + B := by
    have hsplit : ∑ d ∈ Icc 1 m, sw d = recipPrimePowerMass m + charSMass χ m := by
      unfold sw recipPrimePowerMass charSMass
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => by ring
    rw [hsplit]
    obtain ⟨hl, hu⟩ := reciprocal_primePower_log_sandwich hm
    obtain ⟨hs1, hs2⟩ := abs_le.mp (hSbd m hm)
    constructor <;> linarith
  have hls_sum (m : ℕ) (ham : a ≤ m) : ∑ d ∈ Ioc a m, ls d = Real.log (m : ℝ) - Real.log (a : ℝ) := by
    induction m, ham using Nat.le_induction with
    | base => simp
    | succ j hj ih => rw [sum_Ioc_succ_top hj, ih]; unfold ls; rw [Nat.add_sub_cancel]; ring
  have hls_damp : ∑ d ∈ Ioc a b, ls d * (Real.log (d : ℝ))⁻¹ ≤
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [sum_Ioc_succ_top hj]
      have hj2 : 2 ≤ j := ha.trans hj
      have hjR : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj2
      have hlj := Real.log_pos hjR
      have hlj1 := Real.log_pos (show (1 : ℝ) < ((j + 1 : ℕ) : ℝ) by push_cast; linarith)
      have hstep := Real.log_le_sub_one_of_pos (div_pos hlj hlj1)
      rw [Real.log_div hlj.ne' hlj1.ne', div_eq_mul_inv] at hstep
      have hterm : ls (j + 1) * (Real.log ((j + 1 : ℕ) : ℝ))⁻¹ ≤
          Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ)) := by
        unfold ls; rw [Nat.add_sub_cancel, sub_mul, mul_inv_cancel₀ hlj1.ne']; linarith
      linarith
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast ha.trans hab
  have hf (m : ℕ) (hm : a ≤ m) (_ : m ≤ b) : ∑ j ∈ Ioc a m, (sw j - ls j) ≤ 3 + 2 * B := by
    rw [sum_sub_distrib, hls_sum m hm]
    have ha0 : 0 < a := by linarith
    have hsum := sum_Icc_add_Ioc sw hm
    linarith [(hband a ha0).1, (hband m (ha0.trans_le hm)).2]
  have hw (j : ℕ) (hj : a < j) : (Real.log ((j + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (j : ℝ))⁻¹ :=
    inv_anti₀ (Real.log_pos (by exact_mod_cast (show 1 < j by linarith)))
      (Real.log_le_log (by exact_mod_cast (show 0 < j by linarith)) (by push_cast; linarith))
  have hp : 0 ≤ (Real.log ((b + 1 : ℕ) : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by push_cast; linarith))
  have hd := damped_cut_upper (fun j => sw j - ls j) (fun d => (Real.log (d : ℝ))⁻¹) hab hf hp hw
  simp only [sub_mul, sum_sub_distrib] at hd
  have ha_inv : (Real.log ((a + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (a : ℝ))⁻¹ :=
    inv_anti₀ (Real.log_pos ha1) (Real.log_le_log (by linarith) (by push_cast; linarith))
  have hBnn : 0 ≤ 3 + 2 * B := by linarith [abs_nonneg (charSMass χ 1), hSbd 1 (by norm_num)]
  rw [Real.log_div (Real.log_pos hb1).ne' (Real.log_pos ha1).ne', div_eq_mul_inv]
  have hmul : (3 + 2 * B) * (Real.log ((a + 1 : ℕ) : ℝ))⁻¹ ≤ (3 + 2 * B) * (Real.log (a : ℝ))⁻¹ :=
    mul_le_mul_of_nonneg_left ha_inv hBnn
  linarith

-- ============================================================================
-- Section 3: Primitive `χ₄` (`C₅`) & `χ₃` (`C₃`) `L_q`, `T_q`, `S_q` & `heightRate` Ceilings
-- ============================================================================

theorem charLSum_chi4_ge (hb : 0 < b) : (2 / 3 : ℝ) ≤ charLSum chi4Nat b := by
  have hlow (m : ℕ) (h1 : 0 < m) (h3 : m ≤ 3) : (2 / 3 : ℝ) ≤ charLSum chi4Nat m := by
    interval_cases m <;> norm_num [charLSum, sum_Icc_succ_top, chi4Nat]
  rcases le_or_gt b 3 with hle | hgt
  · exact hlow b hb hle
  · have h3 : charLSum chi4Nat 3 = 2 / 3 := by
      norm_num [charLSum, sum_Icc_succ_top, chi4Nat]
    have hwin (n : ℕ) (h3n : 3 ≤ n) (_ : n ≤ b) : ∑ j ∈ Ioc 3 n, -(chi4Nat j : ℝ) ≤ 0 := by
      have hadd := sum_Icc_add_Ioc (fun j => (chi4Nat j : ℝ)) h3n
      have hs3 : ∑ j ∈ Icc 1 3, (chi4Nat j : ℝ) = 0 := by
        norm_num [sum_Icc_succ_top, chi4Nat]
      have hsn : ∑ j ∈ Icc 1 n, (chi4Nat j : ℝ) = (chi4Level n : ℝ) := by
        exact_mod_cast sum_Icc_chi4Nat n
      have hnn : (0 : ℝ) ≤ (chi4Level n : ℝ) := by unfold chi4Level; split_ifs <;> norm_num
      rw [sum_neg_distrib]; linarith
    have hd := damped_cut_upper (fun j => -(chi4Nat j : ℝ)) (fun j => (j : ℝ)⁻¹) (C := 0) hgt.le
      hwin (by positivity)
      (fun j hj => inv_anti₀ (by exact_mod_cast Nat.zero_lt_of_lt hj) (by push_cast; linarith))
    simp only [neg_mul, sum_neg_distrib, zero_mul] at hd
    have hsplit := sum_Icc_add_Ioc (fun j => (chi4Nat j : ℝ) / (j : ℝ)) hgt.le
    have heq : ∑ j ∈ Ioc 3 b, (chi4Nat j : ℝ) * (j : ℝ)⁻¹ =
        ∑ j ∈ Ioc 3 b, (chi4Nat j : ℝ) / (j : ℝ) := by
      refine sum_congr rfl fun j _ => by rw [div_eq_mul_inv]
    unfold charLSum at h3 ⊢; linarith

theorem charLSum_chi3_ge (hb : 0 < b) : (1 / 2 : ℝ) ≤ charLSum chi3Nat b := by
  have hlow (m : ℕ) (h1 : 0 < m) (h2 : m ≤ 2) : (1 / 2 : ℝ) ≤ charLSum chi3Nat m := by
    interval_cases m <;> norm_num [charLSum, sum_Icc_succ_top, chi3Nat]
  rcases le_or_gt b 2 with hle | hgt
  · exact hlow b hb hle
  · have h2 : charLSum chi3Nat 2 = 1 / 2 := by
      norm_num [charLSum, sum_Icc_succ_top, chi3Nat]
    have hwin (n : ℕ) (h2n : 2 ≤ n) (_ : n ≤ b) : ∑ j ∈ Ioc 2 n, -(chi3Nat j : ℝ) ≤ 0 := by
      have hadd := sum_Icc_add_Ioc (fun j => (chi3Nat j : ℝ)) h2n
      have hs2 : ∑ j ∈ Icc 1 2, (chi3Nat j : ℝ) = 0 := by
        norm_num [sum_Icc_succ_top, chi3Nat]
      have hsn : ∑ j ∈ Icc 1 n, (chi3Nat j : ℝ) = (chi3Level n : ℝ) := by
        exact_mod_cast sum_Icc_chi3Nat n
      have hnn : (0 : ℝ) ≤ (chi3Level n : ℝ) := by unfold chi3Level; split_ifs <;> norm_num
      rw [sum_neg_distrib]; linarith
    have hd := damped_cut_upper (fun j => -(chi3Nat j : ℝ)) (fun j => (j : ℝ)⁻¹) (C := 0) hgt.le
      hwin (by positivity)
      (fun j hj => inv_anti₀ (by exact_mod_cast Nat.zero_lt_of_lt hj) (by push_cast; linarith))
    simp only [neg_mul, sum_neg_distrib, zero_mul] at hd
    have hsplit := sum_Icc_add_Ioc (fun j => (chi3Nat j : ℝ) / (j : ℝ)) hgt.le
    have heq : ∑ j ∈ Ioc 2 b, (chi3Nat j : ℝ) * (j : ℝ)⁻¹ =
        ∑ j ∈ Ioc 2 b, (chi3Nat j : ℝ) / (j : ℝ) := by
      refine sum_congr rfl fun j _ => by rw [div_eq_mul_inv]
    unfold charLSum at h2 ⊢; linarith

theorem charTSum_chi4_abs_le (hb : 0 < b) :
    |∑ j ∈ Icc 1 b, (chi4Nat j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))| ≤ 3 / 8 := by
  rcases le_or_gt b 2 with hle | hgt
  · interval_cases b <;> norm_num [sum_Icc_succ_top, chi4Nat]
  · have h2 : ∑ j ∈ Icc 1 2, (chi4Nat j : ℝ) * (Real.log (j : ℝ) / (j : ℝ)) = 0 := by
      norm_num [sum_Icc_succ_top, chi4Nat]
    have hsplit := sum_Icc_add_Ioc (fun j => (chi4Nat j : ℝ) * (Real.log (j : ℝ) / (j : ℝ)))
      (show 2 ≤ b by linarith)
    rw [h2, zero_add] at hsplit
    rw [← hsplit]
    have hd := damped_char_cut chi4Nat (fun j => Real.log (j : ℝ) / (j : ℝ)) (show 2 ≤ b by linarith)
      (abs_sum_Ioc_chi4Nat_le_one 2)
      (div_nonneg (Real.log_nonneg (by push_cast; linarith)) (by positivity))
      (fun j hj => log_div_antitone_ge3 hj)
    norm_num at hd
    linarith [log_three_sandwich.2]

/-- Exact `χ₃` cancellation `-log 2 / 2 + log 4 / 4 = 0` locking `|T₃(b)| ≤ 3 / 8` for all `b ≥ 1`. -/
theorem charTSum_chi3_abs_le (hb : 0 < b) :
    |∑ j ∈ Icc 1 b, (chi3Nat j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))| ≤ 3 / 8 := by
  have hlog2 := log_two_atanh_threeTerm_sandwich
  have h4 : ∑ j ∈ Icc 1 4, (chi3Nat j : ℝ) * (Real.log (j : ℝ) / (j : ℝ)) = 0 := by
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    norm_num [sum_Icc_succ_top, chi3Nat]
    linarith
  rcases le_or_gt b 4 with hle | hgt
  · interval_cases b
    · norm_num [sum_Icc_succ_top, chi3Nat]
    · norm_num [sum_Icc_succ_top, chi3Nat]
      rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]
      linarith [hlog2.2]
    · norm_num [sum_Icc_succ_top, chi3Nat]
      rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]
      linarith [hlog2.2]
    · rw [h4]; norm_num
  · have hsplit := sum_Icc_add_Ioc (fun j => (chi3Nat j : ℝ) * (Real.log (j : ℝ) / (j : ℝ))) hgt.le
    rw [h4, zero_add] at hsplit
    rw [← hsplit]
    have hd := damped_char_cut chi3Nat (fun j => Real.log (j : ℝ) / (j : ℝ)) hgt.le
      (abs_sum_Ioc_chi3Nat_le_one 4)
      (div_nonneg (Real.log_nonneg (by push_cast; linarith)) (by positivity))
      (fun j hj => log_div_antitone_ge3 (by linarith))
    have h53 : Real.log (5 : ℝ) / 5 ≤ Real.log (3 : ℝ) / 3 :=
      log_div_le_of_le_ge3 (by norm_num) (by norm_num)
    norm_num at hd
    linarith [h53, log_three_sandwich.2]

/-- **Sharp `C₅` Primitive Character Mass Ceiling (`|S₄(x)| ≤ 57 / 16 = 3.5625` vs `14`!):** -/
theorem charSMass_chi4_abs_le (hx : 0 < x) : |charSMass chi4Nat x| ≤ 57 / 16 := by
  have h := char_SMass_abs_le chi4Nat chi4Nat_mul abs_chi4Nat_le_one abs_sum_Ioc_chi4Nat_le_one
    (by norm_num : (0 : ℝ) < 2 / 3) (fun _ hb => charLSum_chi4_ge hb)
    (fun _ hb => charTSum_chi4_abs_le hb) hx
  linarith

/-- **Sharp `C₃` Primitive Character Mass Ceiling (`|S₃(x)| ≤ 19 / 4 = 4.75` vs `14`!):** -/
theorem charSMass_chi3_abs_le (hx : 0 < x) : |charSMass chi3Nat x| ≤ 19 / 4 := by
  have h := char_SMass_abs_le chi3Nat chi3Nat_mul abs_chi3Nat_le_one abs_sum_Ioc_chi3Nat_le_one
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ hb => charLSum_chi3_ge hb)
    (fun _ hb => charTSum_chi3_abs_le hb) hx
  linarith

/-- **HEADLINE — Unconditional Gaussian `C₅` Half-Bank `heightRate` Ceiling (`3.06×` Sharper Than Period-12):**
for EVERY `2 ≤ a ≤ b`:
`(heightRate (quadPrimes gaussAccept a b) : ℝ) ≤ (1 / 2) * Real.log (Real.log b / Real.log a) + (81 / 16) / Real.log a`! -/
theorem heightRate_gaussAccept_le (ha : 2 ≤ a) (hab : a ≤ b) :
    (heightRate (quadPrimes gaussAccept a b) : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + (81 / 16 : ℝ) / Real.log (a : ℝ) := by
  have h2 : 2 * (heightRate (quadPrimes gaussAccept a b) : ℝ) ≤
      ∑ d ∈ Ioc a b, ((1 + (chi4Nat d : ℝ)) * mangoldtReal d / (d : ℝ)) * (Real.log (d : ℝ))⁻¹ := by
    unfold heightRate quadPrimes gapPrimes
    rw [Rat.cast_sum, mul_sum, sum_filter, sum_filter]
    refine sum_le_sum fun d hd => ?_
    have hd2 : 2 < d := lt_of_le_of_lt ha (mem_Ioc.mp hd).1
    have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by linarith)
    have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hdR
    have hs_nn : (0 : ℝ) ≤ 1 + (chi4Nat d : ℝ) := by
      have h1 : (-1 : ℝ) ≤ (chi4Nat d : ℝ) := by exact_mod_cast (abs_le.mp (abs_chi4Nat_le_one d)).1
      linarith
    by_cases hp : d.Prime
    · have hlam : mangoldtReal d = Real.log (d : ℝ) := by
        rw [mangoldtReal, ite_eq_left hp.isPrimePow, hp.minFac_eq]
      have hchi : (1 : ℝ) + (chi4Nat d : ℝ) = if gaussAccept d then 2 else 0 := by
        exact_mod_cast one_add_chi4Nat_prime hp hd2
      rw [hlam, hchi]
      by_cases hacc : gaussAccept d
      · simp only [hp, hacc, ↓reduceIte]
        push_cast
        field_simp [hlogd.ne', (show (d : ℝ) ≠ 0 by linarith)]
        exact le_rfl
      · simp only [hp, hacc, ↓reduceIte, zero_mul, zero_div, le_refl]
    · simp only [hp, ↓reduceIte]
      exact mul_nonneg (div_nonneg (mul_nonneg hs_nn (mangoldtReal_nonneg' d)) (by positivity))
        (by positivity)
  have hu := damped_split_char_upper chi4Nat (fun _ hx => charSMass_chi4_abs_le hx) ha hab
  have hfrac : (3 + 2 * (57 / 16 : ℝ)) / Real.log (a : ℝ) =
      2 * ((81 / 16 : ℝ) / Real.log (a : ℝ)) := by ring
  linarith

/-- **HEADLINE — Unconditional Eisenstein `C₃` Half-Bank `heightRate` Ceiling (`2.48×` Sharper Than Period-12):**
for EVERY `3 ≤ a ≤ b`:
`(heightRate (quadPrimes eisenAccept a b) : ℝ) ≤ (1 / 2) * Real.log (Real.log b / Real.log a) + (25 / 4) / Real.log a`! -/
theorem heightRate_eisenAccept_le (ha : 3 ≤ a) (hab : a ≤ b) :
    (heightRate (quadPrimes eisenAccept a b) : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + (25 / 4 : ℝ) / Real.log (a : ℝ) := by
  have h2 : 2 * (heightRate (quadPrimes eisenAccept a b) : ℝ) ≤
      ∑ d ∈ Ioc a b, ((1 + (chi3Nat d : ℝ)) * mangoldtReal d / (d : ℝ)) * (Real.log (d : ℝ))⁻¹ := by
    unfold heightRate quadPrimes gapPrimes
    rw [Rat.cast_sum, mul_sum, sum_filter, sum_filter]
    refine sum_le_sum fun d hd => ?_
    have hd3 : 3 < d := lt_of_le_of_lt ha (mem_Ioc.mp hd).1
    have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by linarith)
    have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hdR
    have hs_nn : (0 : ℝ) ≤ 1 + (chi3Nat d : ℝ) := by
      have h1 : (-1 : ℝ) ≤ (chi3Nat d : ℝ) := by exact_mod_cast (abs_le.mp (abs_chi3Nat_le_one d)).1
      linarith
    by_cases hp : d.Prime
    · have hlam : mangoldtReal d = Real.log (d : ℝ) := by
        rw [mangoldtReal, ite_eq_left hp.isPrimePow, hp.minFac_eq]
      have hchi : (1 : ℝ) + (chi3Nat d : ℝ) = if eisenAccept d then 2 else 0 := by
        exact_mod_cast one_add_chi3Nat_prime hp hd3
      rw [hlam, hchi]
      by_cases hacc : eisenAccept d
      · simp only [hp, hacc, ↓reduceIte]
        push_cast
        field_simp [hlogd.ne', (show (d : ℝ) ≠ 0 by linarith)]
        exact le_rfl
      · simp only [hp, hacc, ↓reduceIte, zero_mul, zero_div, le_refl]
    · simp only [hp, ↓reduceIte]
      exact mul_nonneg (div_nonneg (mul_nonneg hs_nn (mangoldtReal_nonneg' d)) (by positivity))
        (by positivity)
  have hu := damped_split_char_upper chi3Nat (fun _ hx => charSMass_chi3_abs_le hx) (by linarith) hab
  have hfrac : (3 + 2 * (19 / 4 : ℝ)) / Real.log (a : ℝ) =
      2 * ((25 / 4 : ℝ) / Real.log (a : ℝ)) := by ring
  linarith

-- ============================================================================
-- Section 4: Unconditional All-`N` Discharge of `G-06` & Concrete `251.96 / 161.97` Walls!
-- ============================================================================

private lemma log_ge_of_two_pow_le {m e : ℕ} {L : ℝ} (hm : 2 ^ e ≤ m)
    (heL : L ≤ (e : ℝ) * (842 / 1215 : ℝ)) : L ≤ Real.log (m : ℝ) := by
  have hmR : (2 : ℝ) ^ e ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ e) hmR
  rw [Real.log_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.1 (Nat.cast_nonneg e)
  linarith

private lemma three_le_two_pow {e : ℕ} (he : 2 ≤ e) : 3 ≤ 2 ^ e :=
  le_trans (by norm_num : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) he)

private lemma one_lt_two_pow {e : ℕ} (he : 1 ≤ e) : 1 < 2 ^ e :=
  lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) he)

private lemma two_pow_le_sqrt_of_pow {e k : ℕ} (hk : 2 * e = k) (hN : 2 ^ k ≤ N) : 2 ^ e ≤ N.sqrt :=
  Nat.le_sqrt.mpr ((show 2 ^ e * 2 ^ e = 2 ^ k by rw [← pow_add, ← two_mul, hk]).trans_le hN)

private lemma two_pow_le_icbrt_of_pow {e k : ℕ} (hk : 3 * e = k) (hN : 2 ^ k ≤ N) : 2 ^ e ≤ icbrtNat N := by
  apply le_icbrtNat_of_cube_le
  exact (show (2 ^ e) ^ 3 = 2 ^ k by rw [← pow_mul, mul_comm, hk]).trans_le hN

private lemma icbrtNat_le_self (N : ℕ) : icbrtNat N ≤ N := by
  by_contra hgt
  have hle : N + 1 ≤ icbrtNat N := Nat.lt_of_not_ge hgt
  have hc := (icbrtNat_spec N).1
  have hp : (N + 1) ^ 3 ≤ (icbrtNat N) ^ 3 := Nat.pow_le_pow_left hle 3
  have hlt : N < (N + 1) ^ 3 :=
    (Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by norm_num) (N + 1))
  linarith

/-- **Unconditional `C₅` `√N` Rate (`≤ 52/100`, `N ≥ 2^92`):** -/
theorem heightRate_gauss_sqrt_le_52 (hN : 2 ^ 92 ≤ N) :
    heightRate (quadPrimes gaussAccept N.sqrt N) ≤ 52 / 100 := by
  have hs : 2 ^ 46 ≤ N.sqrt := two_pow_le_sqrt_of_pow (e := 46) (by norm_num) hN
  have h3 : 3 ≤ N.sqrt := (three_le_two_pow (by norm_num)).trans hs
  have h2 : 2 ≤ N.sqrt := le_trans (by norm_num) h3
  have hlog : (318 / 10 : ℝ) ≤ Real.log (N.sqrt : ℝ) := log_ge_of_two_pow_le hs (by norm_num)
  have hr := heightRate_gaussAccept_le h2 (Nat.sqrt_le_self N)
  have hf := floor_log_ratio_pow (k := 2) (by norm_num) h2 (Nat.sqrt_le_self N)
    (by rw [sq]; exact Nat.lt_succ_sqrt N)
  have hinv : (1 : ℝ) / Real.log (N.sqrt : ℝ) ≤ 10 / 318 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hcomb : (heightRate (quadPrimes gaussAccept N.sqrt N) : ℝ) ≤ 52 / 100 := by
    have h1 : (81 / 16 : ℝ) / Real.log (N.sqrt : ℝ) = (81 / 16 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by ring
    have h2' : Real.log 2 / Real.log (N.sqrt : ℝ) ≤ (23581 / 34020 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

/-- **Unconditional `C₃` `√N` Rate (`≤ 52/100`, `N ≥ 2^112`):** -/
theorem heightRate_eisen_sqrt_le_52 (hN : 2 ^ 112 ≤ N) :
    heightRate (quadPrimes eisenAccept N.sqrt N) ≤ 52 / 100 := by
  have hs : 2 ^ 56 ≤ N.sqrt := two_pow_le_sqrt_of_pow (e := 56) (by norm_num) hN
  have h3 : 3 ≤ N.sqrt := (three_le_two_pow (by norm_num)).trans hs
  have h2 : 2 ≤ N.sqrt := le_trans (by norm_num) h3
  have hlog : (388 / 10 : ℝ) ≤ Real.log (N.sqrt : ℝ) := log_ge_of_two_pow_le hs (by norm_num)
  have hr := heightRate_eisenAccept_le h3 (Nat.sqrt_le_self N)
  have hf := floor_log_ratio_pow (k := 2) (by norm_num) h2 (Nat.sqrt_le_self N)
    (by rw [sq]; exact Nat.lt_succ_sqrt N)
  have hinv : (1 : ℝ) / Real.log (N.sqrt : ℝ) ≤ 10 / 388 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hcomb : (heightRate (quadPrimes eisenAccept N.sqrt N) : ℝ) ≤ 52 / 100 := by
    have h1 : (25 / 4 : ℝ) / Real.log (N.sqrt : ℝ) = (25 / 4 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by ring
    have h2' : Real.log 2 / Real.log (N.sqrt : ℝ) ≤ (23581 / 34020 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

/-- **Unconditional `C₅` `√N` Rate (`≤ 36/100`, `N ≥ 2^1182` — Unlocks Wall `251.96`!):** -/
theorem heightRate_gauss_sqrt_le_36 (hN : 2 ^ 1182 ≤ N) :
    heightRate (quadPrimes gaussAccept N.sqrt N) ≤ 36 / 100 := by
  have hs : 2 ^ 591 ≤ N.sqrt := two_pow_le_sqrt_of_pow (e := 591) (by norm_num) hN
  have h3 : 3 ≤ N.sqrt := (three_le_two_pow (by norm_num)).trans hs
  have h2 : 2 ≤ N.sqrt := le_trans (by norm_num) h3
  have hlog : (409 : ℝ) ≤ Real.log (N.sqrt : ℝ) := log_ge_of_two_pow_le hs (by norm_num)
  have hr := heightRate_gaussAccept_le h2 (Nat.sqrt_le_self N)
  have hf := floor_log_ratio_pow (k := 2) (by norm_num) h2 (Nat.sqrt_le_self N)
    (by rw [sq]; exact Nat.lt_succ_sqrt N)
  have hinv : (1 : ℝ) / Real.log (N.sqrt : ℝ) ≤ 1 / 409 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hcomb : (heightRate (quadPrimes gaussAccept N.sqrt N) : ℝ) ≤ 36 / 100 := by
    have h1 : (81 / 16 : ℝ) / Real.log (N.sqrt : ℝ) = (81 / 16 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by ring
    have h2' : Real.log 2 / Real.log (N.sqrt : ℝ) ≤ (23581 / 34020 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

/-- **Unconditional `C₃` `√N` Rate (`≤ 36/100`, `N ≥ 2^1440` — Unlocks Wall `251.96`!):** -/
theorem heightRate_eisen_sqrt_le_36 (hN : 2 ^ 1440 ≤ N) :
    heightRate (quadPrimes eisenAccept N.sqrt N) ≤ 36 / 100 := by
  have hs : 2 ^ 720 ≤ N.sqrt := two_pow_le_sqrt_of_pow (e := 720) (by norm_num) hN
  have h3 : 3 ≤ N.sqrt := (three_le_two_pow (by norm_num)).trans hs
  have h2 : 2 ≤ N.sqrt := le_trans (by norm_num) h3
  have hlog : (498 : ℝ) ≤ Real.log (N.sqrt : ℝ) := log_ge_of_two_pow_le hs (by norm_num)
  have hr := heightRate_eisenAccept_le h3 (Nat.sqrt_le_self N)
  have hf := floor_log_ratio_pow (k := 2) (by norm_num) h2 (Nat.sqrt_le_self N)
    (by rw [sq]; exact Nat.lt_succ_sqrt N)
  have hinv : (1 : ℝ) / Real.log (N.sqrt : ℝ) ≤ 1 / 498 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hcomb : (heightRate (quadPrimes eisenAccept N.sqrt N) : ℝ) ≤ 36 / 100 := by
    have h1 : (25 / 4 : ℝ) / Real.log (N.sqrt : ℝ) = (25 / 4 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by ring
    have h2' : Real.log 2 / Real.log (N.sqrt : ℝ) ≤ (23581 / 34020 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

/-- **Unconditional `C₅` Cube-Root Rate (`≤ 56/100`, `N ≥ 2^2226` — Closes `G-06`, Unlocks Wall `161.97`!):** -/
theorem heightRate_gauss_cbrt_le_56 (hN : 2 ^ 2226 ≤ N) :
    heightRate (quadPrimes gaussAccept (icbrtNat N) N) ≤ 56 / 100 := by
  have hs : 2 ^ 742 ≤ icbrtNat N := two_pow_le_icbrt_of_pow (e := 742) (by norm_num) hN
  have h3 : 3 ≤ icbrtNat N := (three_le_two_pow (by norm_num)).trans hs
  have h2 : 2 ≤ icbrtNat N := le_trans (by norm_num) h3
  have hlog : (514 : ℝ) ≤ Real.log (icbrtNat N : ℝ) := log_ge_of_two_pow_le hs (by norm_num)
  have hr := heightRate_gaussAccept_le h2 (icbrtNat_le_self N)
  have hf := floor_log_ratio_pow (k := 3) (by norm_num) h2 (icbrtNat_le_self N)
    (icbrtNat_spec N).2
  have hinv : (1 : ℝ) / Real.log (icbrtNat N : ℝ) ≤ 1 / 514 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hlog3 := log_three_sandwich.2
  have hcomb : (heightRate (quadPrimes gaussAccept (icbrtNat N) N) : ℝ) ≤ 56 / 100 := by
    have h1 : (81 / 16 : ℝ) / Real.log (icbrtNat N : ℝ) = (81 / 16 : ℝ) * (1 / Real.log (icbrtNat N : ℝ)) := by ring
    have h2' : Real.log 2 / Real.log (icbrtNat N : ℝ) ≤ (23581 / 34020 : ℝ) * (1 / Real.log (icbrtNat N : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    norm_num at hf
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

/-- **Unconditional `C₃` Cube-Root Rate (`≤ 56/100`, `N ≥ 2^2712` — Closes `G-06`, Unlocks Wall `161.97`!):** -/
theorem heightRate_eisen_cbrt_le_56 (hN : 2 ^ 2712 ≤ N) :
    heightRate (quadPrimes eisenAccept (icbrtNat N) N) ≤ 56 / 100 := by
  have hs : 2 ^ 904 ≤ icbrtNat N := two_pow_le_icbrt_of_pow (e := 904) (by norm_num) hN
  have h3 : 3 ≤ icbrtNat N := (three_le_two_pow (by norm_num)).trans hs
  have h2 : 2 ≤ icbrtNat N := le_trans (by norm_num) h3
  have hlog : (626 : ℝ) ≤ Real.log (icbrtNat N : ℝ) := log_ge_of_two_pow_le hs (by norm_num)
  have hr := heightRate_eisenAccept_le h3 (icbrtNat_le_self N)
  have hf := floor_log_ratio_pow (k := 3) (by norm_num) h2 (icbrtNat_le_self N)
    (icbrtNat_spec N).2
  have hinv : (1 : ℝ) / Real.log (icbrtNat N : ℝ) ≤ 1 / 626 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hlog3 := log_three_sandwich.2
  have hcomb : (heightRate (quadPrimes eisenAccept (icbrtNat N) N) : ℝ) ≤ 56 / 100 := by
    have h1 : (25 / 4 : ℝ) / Real.log (icbrtNat N : ℝ) = (25 / 4 : ℝ) * (1 / Real.log (icbrtNat N : ℝ)) := by ring
    have h2' : Real.log 2 / Real.log (icbrtNat N : ℝ) ≤ (23581 / 34020 : ℝ) * (1 / Real.log (icbrtNat N : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    norm_num at hf
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

-- ============================================================================
-- Section 5: Direct Unconditional Single-Chart Prime-Free Walls & Receivers (ZERO `hrho`!)
-- ============================================================================

/-- **HEADLINE — Unconditional All-`N ≥ 2^1182` Gaussian `C₅` `251.96` Single-Chart Wall (ZERO `hrho`!):** -/
theorem legendre_prime_of_quadEnergy_lt_251_unconditional_gauss
    (hN : 2 ^ 1182 ≤ N) (hm : 0 < quadCount gaussAccept N N.sqrt)
    (he : quadEnergy gaussAccept N N.sqrt N < 25196 / 100) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  legendre_prime_of_quadEnergy_lt_251 gaussAccept
    (lt_of_lt_of_le (one_lt_two_pow (by norm_num)) hN) hm (Nat.sqrt_le_self N)
    (heightRate_gauss_sqrt_le_36 hN) he

/-- **HEADLINE — Unconditional All-`N ≥ 2^1440` Eisenstein `C₃` `251.96` Single-Chart Wall (ZERO `hrho`!):** -/
theorem legendre_prime_of_quadEnergy_lt_251_unconditional_eisen
    (hN : 2 ^ 1440 ≤ N) (hm : 0 < quadCount eisenAccept N N.sqrt)
    (he : quadEnergy eisenAccept N N.sqrt N < 25196 / 100) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  legendre_prime_of_quadEnergy_lt_251 eisenAccept
    (lt_of_lt_of_le (one_lt_two_pow (by norm_num)) hN) hm (Nat.sqrt_le_self N)
    (heightRate_eisen_sqrt_le_36 hN) he

/-- **HEADLINE — Unconditional All-`N ≥ 2^2226` Gaussian `C₅` Cube-Root `161.97` Wall (Closes `G-06`!):** -/
theorem legendre_prime_of_cbrt_quadEnergy_lt_161_unconditional_gauss
    (hN : 2 ^ 2226 ≤ N) (hm : 0 < quadCount gaussAccept N (icbrtNat N))
    (he : quadEnergy gaussAccept N (icbrtNat N) N < 16197 / 100) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  legendre_prime_of_cbrt_quadEnergy_lt_161 gaussAccept
    (lt_of_lt_of_le (one_lt_two_pow (by norm_num)) hN) hm
    (heightRate_gauss_cbrt_le_56 hN) he

/-- **HEADLINE — Unconditional All-`N ≥ 2^2712` Eisenstein `C₃` Cube-Root `161.97` Wall (Closes `G-06`!):** -/
theorem legendre_prime_of_cbrt_quadEnergy_lt_161_unconditional_eisen
    (hN : 2 ^ 2712 ≤ N) (hm : 0 < quadCount eisenAccept N (icbrtNat N))
    (he : quadEnergy eisenAccept N (icbrtNat N) N < 16197 / 100) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  legendre_prime_of_cbrt_quadEnergy_lt_161 eisenAccept
    (lt_of_lt_of_le (one_lt_two_pow (by norm_num)) hN) hm
    (heightRate_eisen_cbrt_le_56 hN) he

end
end ExactFlickerTheorem.RiemannHypothesis.Research.LegendrePrimitiveCharacterHeightRateAndWall252Bridge
