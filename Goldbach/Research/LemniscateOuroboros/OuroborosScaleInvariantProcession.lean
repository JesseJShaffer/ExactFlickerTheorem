import Topologies.PureBaseN
import Goldbach.Research.PairedContinuation.Rewire1BankScaleAndFlickerRulerBridge
import Goldbach.Research.FLogCurves.ReciprocalRungs
import Goldbach.Research.FLogCurves.RulerCuts
import Goldbach.Research.FLogCurves.RulerSandwich

set_option autoImplicit false

/-!
# Ouroboros Scale-Invariant Procession Bridge (`#005` + `Rewire1` + `FLogCurves` + 4-Rail Exact Denominator Law)

Clean-room pure-discrete (`ℕ` / `ℤ` / `ℚ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens)
additive upgrade over canonical `#005` (`Topologies.PureBaseN.scaleInvariantProcessionChart`)
that unifies all four EFT scale layers into one dual-tracking procession:

1. **Unified `OuroborosScaleState` (`ouroborosScaleProcession`):**
   Couples `#005` dyadic shells (`scaleInvariantY`, `scaleInvariantZ`), `Rewire1` all-base
   mantissa invariance (`B^k · N ↦ N`), and `FLogCurves` 5-ruler logarithmic sandwich
   (`fLogQ`, `pLogQ`, `sqFlogQ`, `sqPlogQ`, `gLogQ`, `euler_curve_pincer`, `sqFlog (N²) = flog N`).
2. **Exact Factorial-Step & `#085` Crescent Identity:**
   Proves `(1 + gLogQ x) / (1 + gLogQ (x - 1)) = 1 / x`, showing that Astra's
   `ouroborosGammaEntry x a b = 2ab · (1 + gLogQ x)/(1 + gLogQ (x - 1)) = 2ab / x` is:
   - Strictly **value-invariant** under Newton-Shadow dilation `(x, a, b) ↦ (g²x, ga, gb)`, and
   - **Literally identical** to the vertical `#085` Crescent / Lemniscate Ouroboros unit-circle
     coordinate `(1 - t²)/(1 + t²) = 2ab / (a² + b²)` on rails `1, 5` (`t = (b - a)/(b + a)`).
3. **Exact 4-Rail Reduced-Denominator Newton-Shadow Recovery Law:**
   On ALL four mod-12 unit rails (`x.Coprime 6`: `a² + b²`, `a² + 3b²`, `3b² - a²`), proves
   with zero ambiguity:
     `(ouroborosGammaEntry x a b).den = x / (Nat.gcd a b)²`,
     `(ouroborosGammaEntry x a b).den * (Nat.gcd a b)² = x`,
     `(ouroborosGammaEntry x a b).den = x ↔ a.Coprime b ↔ x.Coprime (2 * a * b)`.
4. **Quadratic Pair-Collision Singleton Bound (`C₁ - 2 C₂ ≤ #singletons`):**
   Unconditional pure-`ℤ` identity `∑ r(x) - 2 ∑ C(r(x), 2) ≤ #{x ∈ S : r(x) = 1}`
   (exact at `r = 0, 1, 2`, negative for `r ≥ 3`), directly supporting `b`-rough cell/pair
   counting without nonlinear support indicators.
-/

namespace ExactFlickerTheorem.Research.LemniscateOuroboros

open Finset
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers
open ExactFlickerTheorem.Topologies.PureBaseN
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open Rewire1BankScaleAndFlickerRulerBridge
open ExactFlickerTheorem.Research.FLogPLogGLogCurves

noncomputable section

-- ============================================================================
-- Section 1: Unified Dual-Tracking `OuroborosScaleState` (`#005` + `Rewire1` + `FLogCurves`)
-- ============================================================================

/-- Unified scale-invariant procession state attaching `#005` dyadic shells, `Rewire1` rational
mantissa, and `FLogCurves` five-ruler (`fLog`, `pLog`, `sqFlog`, `sqPlog`, `gLog`) readings
to any natural cardinal `N`. -/
structure OuroborosScaleState where
  cardinal : ℕ
  dyadicLog : ℕ
  dyadicRem : ℕ
  dyadicMantissa : ℚ
  fRung : ℕ
  pRung : ℕ
  sqFRung : ℕ
  sqPRung : ℕ
  fLogVal : ℚ
  pLogVal : ℚ
  gLogRecip : ℚ

/-- Canonical Ouroboros Scale-Invariant Procession map `ℕ → OuroborosScaleState`. -/
def ouroborosScaleProcession (N : ℕ) : OuroborosScaleState where
  cardinal := N
  dyadicLog := scaleInvariantY N
  dyadicRem := scaleInvariantZ N
  dyadicMantissa := anchorScaleMantissaQ (radixAnchor 2 (by norm_num)) N
  fRung := flog N
  pRung := plog N
  sqFRung := sqFlog N
  sqPRung := sqPlog N
  fLogVal := fLogQ N
  pLogVal := pLogQ N
  gLogRecip := 1 + gLogQ (flog N)

/-- **Master Dual-Tracking Specification (`#005` + `Rewire1` + `FLogCurves`):**
for every `N ≥ 1`, `ouroborosScaleProcession N` simultaneously locks `#005` dyadic
reconstruction, `Rewire1` `[0, 1)` mantissa invariance under `2^k · N`, and the full
five-ruler `fLog`/`pLog`/`sqFlog`/`sqPlog`/`gLog` sandwich. -/
theorem ouroborosScaleProcession_spec {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    let S := ouroborosScaleProcession N
    let R2 := radixAnchor 2 (by norm_num)
    2 ^ S.dyadicLog + S.dyadicRem = N ∧
    S.dyadicRem < 2 ^ S.dyadicLog ∧
    anchorProcessionChart R2 N = scaleInvariantProcessionChart N ∧
    anchorScaleMantissaQ R2 (2 ^ k * N) = S.dyadicMantissa ∧
    0 ≤ S.dyadicMantissa ∧ S.dyadicMantissa < 1 ∧
    ⌊S.fLogVal⌋₊ = S.fRung ∧ ⌊S.pLogVal⌋₊ = S.pRung ∧
    S.fRung / 2 ≤ S.pRung ∧ S.pRung + 1 ≤ S.fRung ∧
    1 + gLogQ (S.fRung + 1) < 1 / (N : ℚ) ∧ 1 / (N : ℚ) ≤ S.gLogRecip := by
  dsimp only [ouroborosScaleProcession]
  have hpos : 0 < N := hN
  obtain ⟨hrec, hrem, _⟩ := scaleInvariantProcession_reconstruct hN
  obtain ⟨hchart, hdyad⟩ := dyadic_anchorProcessionChart_and_mantissa_invariance N k
  obtain ⟨_, _, hmantk, hmnn, hmlt1⟩ := hdyad hN
  obtain ⟨hf, hp, _, _, hlo, hhi, hglo, hghi⟩ := five_ruler_read hpos
  rw [hf, hp] at hlo hhi
  rw [hf] at hglo hghi
  exact ⟨hrec, hrem, hchart, hmantk, hmnn, hmlt1, hf, hp, hlo, hhi, hglo, hghi⟩

/-- **Square-Shell Handoff (`N ↦ N²`):**
moving from frame `N` to square frame `N²` (`N ≥ 1`) preserves `sqFlog (N²) = flog N` and
`sqPlog (N²) = plog N`, locks `flog (N²) / 2 ≤ flog N ≤ flog (N²)`, and pins the `#005`
dyadic exponent inside `[2 * scaleInvariantY N, 2 * scaleInvariantY N + 1]`. -/
theorem ouroborosScaleProcession_square_handoff {N : ℕ} (hN : 1 ≤ N) :
    sqFlog (N ^ 2) = flog N ∧
    sqPlog (N ^ 2) = plog N ∧
    flog (N ^ 2) / 2 ≤ flog N ∧ flog N ≤ flog (N ^ 2) ∧
    2 * scaleInvariantY N ≤ scaleInvariantY (N ^ 2) ∧
    scaleInvariantY (N ^ 2) ≤ 2 * scaleInvariantY N + 1 := by
  have hsqf := sqFlog_square N
  have hsqp := sqPlog_square N
  obtain ⟨hsand_lo, hsand_hi⟩ := square_factorial_sandwich (N ^ 2)
  rw [hsqf] at hsand_lo hsand_hi
  obtain ⟨hloN, hhiN⟩ := ilog2Exec_spec hN
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
  obtain ⟨hlo2, hhi2⟩ := ilog2Exec_spec hN2
  -- Show `2^(2 * y) ≤ N^2 < 2^(2 * y + 2)` where `y = scaleInvariantY N`
  have hy_lo : 2 ^ (2 * scaleInvariantY N) ≤ N ^ 2 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hloN 2
  have hy_hi : N ^ 2 < 2 ^ (2 * scaleInvariantY N + 2) := by
    have hpow : 2 ^ (2 * scaleInvariantY N + 2) = (2 ^ (scaleInvariantY N + 1)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow]
    exact Nat.pow_lt_pow_left hhiN (by norm_num)
  have hge : 2 * scaleInvariantY N ≤ scaleInvariantY (N ^ 2) := by
    by_contra hlt
    have hle : scaleInvariantY (N ^ 2) + 1 ≤ 2 * scaleInvariantY N :=
      Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hle
    exact (lt_of_lt_of_le hhi2 hpow).not_ge hy_lo
  have hle : scaleInvariantY (N ^ 2) ≤ 2 * scaleInvariantY N + 1 := by
    by_contra hgt
    have hge2 : 2 * scaleInvariantY N + 2 ≤ scaleInvariantY (N ^ 2) :=
      Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hge2
    exact (lt_of_lt_of_le hy_hi hpow).not_ge hlo2
  exact ⟨hsqf, hsqp, hsand_lo, hsand_hi, hge, hle⟩

/-- **Exact Factorial-Step Reciprocal Law (`gLogQ` Ratio):**
for every `x ≥ 1`, `(1 + gLogQ x) / (1 + gLogQ (x - 1)) = 1 / x`. -/
theorem gLogQ_step_ratio {x : ℕ} (hx : 1 ≤ x) :
    (1 + gLogQ x) / (1 + gLogQ (x - 1)) = 1 / (x : ℚ) := by
  have hx_eq : (x - 1) + 1 = x := Nat.sub_add_cancel hx
  have hshift := reciprocal_shift (x - 1)
  rw [hx_eq] at hshift
  have hpos : 0 < 1 + gLogQ (x - 1) := by
    rw [reciprocal_mark]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (factorialRuler.pos (x - 1)))
  have hxQ : ((x - 1 : ℕ) : ℚ) + 1 = (x : ℚ) := by
    have : ((x - 1 + 1 : ℕ) : ℚ) = (x : ℚ) := congrArg Nat.cast hx_eq
    simpa [Nat.cast_add] using this
  have hx_ne : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  rw [hxQ] at hshift
  rw [div_eq_div_iff hpos.ne' hx_ne]
  linarith

-- ============================================================================
-- Section 2: `ouroborosGammaEntry` Dilation Invariance & `#085` Crescent Identity
-- ============================================================================

/-- Factorial-step Gamma coordinate `2ab · (1 + gLogQ x) / (1 + gLogQ (x - 1))` at address `x`
and pair `(a, b)`. -/
def ouroborosGammaEntry (x a b : ℕ) : ℚ :=
  (2 * (a : ℚ) * (b : ℚ)) * ((1 + gLogQ x) / (1 + gLogQ (x - 1)))

/-- Closed rational form: for `x ≥ 1`, `ouroborosGammaEntry x a b = 2ab / x`. -/
theorem ouroborosGammaEntry_eq_div {x : ℕ} (hx : 1 ≤ x) (a b : ℕ) :
    ouroborosGammaEntry x a b = ((2 * a * b : ℕ) : ℚ) / (x : ℚ) := by
  unfold ouroborosGammaEntry
  rw [gLogQ_step_ratio hx]
  push_cast
  ring

/-- **Newton-Shadow Value Invariance:**
under simultaneous dilation `(x, a, b) ↦ (g²x, ga, gb)` (`0 < g`, `1 ≤ x`), the rational
value of `ouroborosGammaEntry` is strictly invariant (while its reduced denominator shrinks!). -/
theorem ouroborosGammaEntry_dilation_invariant {g x : ℕ} (hg : 0 < g) (hx : 1 ≤ x) (a b : ℕ) :
    ouroborosGammaEntry (g ^ 2 * x) (g * a) (g * b) = ouroborosGammaEntry x a b := by
  have hg2x : 1 ≤ g ^ 2 * x := Nat.mul_pos (pow_pos hg 2) hx
  rw [ouroborosGammaEntry_eq_div hg2x, ouroborosGammaEntry_eq_div hx]
  have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
  have hxQ : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  push_cast
  field_simp

/-- **Exact `#085` Crescent / Lemniscate Ouroboros Circle Identity:**
for any `(a, b)` with `0 < a + b` and `t = (b - a) / (b + a)`, the vertical rational
unit-circle coordinate `(1 - t²) / (1 + t²)` equals `ouroborosGammaEntry (a² + b²) a b`,
and `(2t / (1 + t²))² + (ouroborosGammaEntry (a² + b²) a b)² = 1`. -/
theorem ouroborosCircleY_eq_gammaEntry_on_sum_sq {a b : ℕ} (hab : 0 < a + b) :
    let t : ℚ := ((b : ℚ) - (a : ℚ)) / ((b : ℚ) + (a : ℚ))
    (1 - t ^ 2) / (1 + t ^ 2) = ouroborosGammaEntry (a ^ 2 + b ^ 2) a b ∧
    ((2 * t) / (1 + t ^ 2)) ^ 2 + (ouroborosGammaEntry (a ^ 2 + b ^ 2) a b) ^ 2 = 1 := by
  dsimp only
  have hsum_pos : (0 : ℚ) < (b : ℚ) + (a : ℚ) := by
    have : (0 : ℚ) < ((a + b : ℕ) : ℚ) := Nat.cast_pos.mpr hab
    simpa [Nat.cast_add, add_comm] using this
  have hsq_pos_nat : 1 ≤ a ^ 2 + b ^ 2 := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · have hb : 0 < b := by linarith
      nlinarith
    · nlinarith
  have hsq_pos : (0 : ℚ) < (a : ℚ) ^ 2 + (b : ℚ) ^ 2 := by
    have : (0 : ℚ) < ((a ^ 2 + b ^ 2 : ℕ) : ℚ) := Nat.cast_pos.mpr hsq_pos_nat
    simpa [Nat.cast_add, Nat.cast_pow] using this
  rw [ouroborosGammaEntry_eq_div hsq_pos_nat]
  have hsum_ne : (b : ℚ) + (a : ℚ) ≠ 0 := hsum_pos.ne'
  have hsq_ne : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0 := hsq_pos.ne'
  have hden_ne : 1 + (((b : ℚ) - (a : ℚ)) / ((b : ℚ) + (a : ℚ))) ^ 2 ≠ 0 := by positivity
  have hY : (1 - (((b : ℚ) - (a : ℚ)) / ((b : ℚ) + (a : ℚ))) ^ 2) /
      (1 + (((b : ℚ) - (a : ℚ)) / ((b : ℚ) + (a : ℚ))) ^ 2) =
      ((2 * a * b : ℕ) : ℚ) / ((a ^ 2 + b ^ 2 : ℕ) : ℚ) := by
    push_cast
    field_simp
    ring
  refine ⟨hY, ?_⟩
  rw [← hY]
  field_simp
  ring

-- ============================================================================
-- Section 3: Exact 4-Rail Reduced-Denominator Newton-Shadow Recovery Theorem
-- ============================================================================

/-- The three quadratic norm forms covering all four mod-12 unit rails `{1, 5, 7, 11}`:
`x = a² + b²` (rails `1, 5`), `x = a² + 3b²` (rail `7`), and `x + a² = 3b²` (rail `11`). -/
def UnitRailForm (x a b : ℕ) : Prop :=
  x = a ^ 2 + b ^ 2 ∨ x = a ^ 2 + 3 * b ^ 2 ∨ x + a ^ 2 = 3 * b ^ 2

/-- **Primitive Unit-Rail Coprimality Law:**
if `x` lies on the mod-12 unit rails (`x.Coprime 6`), `a.Coprime b`, and `UnitRailForm x a b`,
then `x.Coprime (2 * a * b)` identically across all four rails! -/
theorem unitRailForm_primitive_coprime_two_mul {x a b : ℕ}
    (h6 : x.Coprime 6) (hab : a.Coprime b) (hform : UnitRailForm x a b) :
    x.Coprime (2 * a * b) := by
  have hx2 : x.Coprime 2 := h6.coprime_dvd_right (by norm_num : 2 ∣ 6)
  have hx3 : x.Coprime 3 := h6.coprime_dvd_right (by norm_num : 3 ∣ 6)
  have hxa : x.Coprime a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hp := Nat.minFac_prime hne
    have hpd : Nat.minFac (Nat.gcd x a) ∣ Nat.gcd x a := Nat.minFac_dvd _
    have hpx : Nat.minFac (Nat.gcd x a) ∣ x := hpd.trans (Nat.gcd_dvd_left x a)
    have hpa : Nat.minFac (Nat.gcd x a) ∣ a := hpd.trans (Nat.gcd_dvd_right x a)
    have hp3 : ¬ (Nat.minFac (Nat.gcd x a) ∣ 3) := fun h3 =>
      hp.not_dvd_one (hx3.gcd_eq_one ▸ Nat.dvd_gcd hpx h3)
    have hpb : Nat.minFac (Nat.gcd x a) ∣ b := by
      rcases hform with h1 | h2 | h3
      · have hpx1 : Nat.minFac (Nat.gcd x a) ∣ a ^ 2 + b ^ 2 := by rw [← h1]; exact hpx
        have hpb2 : Nat.minFac (Nat.gcd x a) ∣ b ^ 2 :=
          (Nat.dvd_add_right (dvd_pow hpa (by norm_num : 2 ≠ 0))).mp hpx1
        exact hp.dvd_of_dvd_pow hpb2
      · have hpx2 : Nat.minFac (Nat.gcd x a) ∣ a ^ 2 + 3 * b ^ 2 := by rw [← h2]; exact hpx
        have hp3b2 : Nat.minFac (Nat.gcd x a) ∣ 3 * b ^ 2 :=
          (Nat.dvd_add_right (dvd_pow hpa (by norm_num : 2 ≠ 0))).mp hpx2
        have hpb2 : Nat.minFac (Nat.gcd x a) ∣ b ^ 2 := (hp.dvd_mul.mp hp3b2).resolve_left hp3
        exact hp.dvd_of_dvd_pow hpb2
      · have hp3b2 : Nat.minFac (Nat.gcd x a) ∣ 3 * b ^ 2 := by
          rw [← h3]
          exact dvd_add hpx (dvd_pow hpa (by norm_num : 2 ≠ 0))
        have hpb2 : Nat.minFac (Nat.gcd x a) ∣ b ^ 2 := (hp.dvd_mul.mp hp3b2).resolve_left hp3
        exact hp.dvd_of_dvd_pow hpb2
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  have hxb : x.Coprime b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hp := Nat.minFac_prime hne
    have hpd : Nat.minFac (Nat.gcd x b) ∣ Nat.gcd x b := Nat.minFac_dvd _
    have hpx : Nat.minFac (Nat.gcd x b) ∣ x := hpd.trans (Nat.gcd_dvd_left x b)
    have hpb : Nat.minFac (Nat.gcd x b) ∣ b := hpd.trans (Nat.gcd_dvd_right x b)
    have hpa : Nat.minFac (Nat.gcd x b) ∣ a := by
      rcases hform with h1 | h2 | h3
      · have hpx1 : Nat.minFac (Nat.gcd x b) ∣ a ^ 2 + b ^ 2 := by rw [← h1]; exact hpx
        have hpa2 : Nat.minFac (Nat.gcd x b) ∣ a ^ 2 :=
          (Nat.dvd_add_left (dvd_pow hpb (by norm_num : 2 ≠ 0))).mp hpx1
        exact hp.dvd_of_dvd_pow hpa2
      · have hpx2 : Nat.minFac (Nat.gcd x b) ∣ a ^ 2 + 3 * b ^ 2 := by rw [← h2]; exact hpx
        have hpa2 : Nat.minFac (Nat.gcd x b) ∣ a ^ 2 :=
          (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpb (by norm_num : 2 ≠ 0)) 3)).mp hpx2
        exact hp.dvd_of_dvd_pow hpa2
      · have hpx3 : Nat.minFac (Nat.gcd x b) ∣ x + a ^ 2 := by
          rw [h3]; exact dvd_mul_of_dvd_right (dvd_pow hpb (by norm_num : 2 ≠ 0)) 3
        have hpa2 : Nat.minFac (Nat.gcd x b) ∣ a ^ 2 := (Nat.dvd_add_right hpx).mp hpx3
        exact hp.dvd_of_dvd_pow hpa2
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  exact (hx2.mul_right hxa).mul_right hxb

/-- **Exact Square-Scale Extraction on All Four Unit Rails:**
for ANY `(x, a, b)` satisfying `UnitRailForm x a b` with `0 < x` and `g = Nat.gcd a b`,
`g²` divides `x`, `(a / g).Coprime (b / g)`, and `(x / g², a / g, b / g)` satisfies the same form. -/
theorem unitRailForm_gcd_sq_descent {x a b : ℕ} (hx : 0 < x) (hform : UnitRailForm x a b) :
    let g := Nat.gcd a b
    0 < g ∧ g ^ 2 * (x / g ^ 2) = x ∧ (a / g).Coprime (b / g) ∧
    UnitRailForm (x / g ^ 2) (a / g) (b / g) := by
  dsimp only
  set g := Nat.gcd a b
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push Not at h0
    rcases h0 with ⟨rfl, rfl⟩
    rcases hform with h1 | h2 | h3 <;> linarith
  have hg_pos : 0 < g := by
    rcases hab_ne with ha | hb
    · exact Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
    · exact Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb)
  have hg2_pos : 0 < g ^ 2 := pow_pos hg_pos 2
  set a0 := a / g
  set b0 := b / g
  have ha_eq : g * a0 = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : g * b0 = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop : a0.Coprime b0 := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd : g ^ 2 ∣ x := by
    rcases hform with h1 | h2 | h3
    · refine ⟨a0 ^ 2 + b0 ^ 2, ?_⟩
      rw [h1, ← ha_eq, ← hb_eq]; ring
    · refine ⟨a0 ^ 2 + 3 * b0 ^ 2, ?_⟩
      rw [h2, ← ha_eq, ← hb_eq]; ring
    · have ha2 : a ^ 2 = g ^ 2 * a0 ^ 2 := by rw [← ha_eq]; ring
      have hb2 : 3 * b ^ 2 = g ^ 2 * (3 * b0 ^ 2) := by rw [← hb_eq]; ring
      rw [ha2, hb2] at h3
      exact (Nat.dvd_add_left (dvd_mul_right (g ^ 2) (a0 ^ 2))).mp (h3.symm ▸ dvd_mul_right _ _)
  have hx_eq : g ^ 2 * (x / g ^ 2) = x := Nat.mul_div_cancel' hdvd
  have hform0 : UnitRailForm (x / g ^ 2) a0 b0 := by
    rcases hform with h1 | h2 | h3
    · left
      apply Nat.eq_of_mul_eq_mul_left hg2_pos
      rw [hx_eq, h1, ← ha_eq, ← hb_eq]; ring
    · right; left
      apply Nat.eq_of_mul_eq_mul_left hg2_pos
      rw [hx_eq, h2, ← ha_eq, ← hb_eq]; ring
    · right; right
      apply Nat.eq_of_mul_eq_mul_left hg2_pos
      have hmul : g ^ 2 * (x / g ^ 2 + a0 ^ 2) = x + a ^ 2 := by
        rw [mul_add, hx_eq, ← ha_eq]; ring
      rw [hmul, h3, ← hb_eq]; ring
  exact ⟨hg_pos, hx_eq, hcop, hform0⟩

/-- Elementary coprime rational reduction helper (`ℕ / ℕ → ℚ` exact `num` and `den`). -/
private theorem rat_div_nat_num_den_of_coprime {p q : ℕ} (hq : 0 < q) (hcop : p.Coprime q) :
    ((p : ℚ) / (q : ℚ)).den = q ∧ ((p : ℚ) / (q : ℚ)).num = (p : ℤ) := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hr_nn : (0 : ℚ) ≤ r := div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)
  have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nn
  have hmulQ : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
    have hnd : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := Rat.num_div_den r
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    exact (div_eq_div_iff hden_ne hq_ne).mp hnd
  have hmulZ : r.num * (q : ℤ) = (p : ℤ) * (r.den : ℤ) := by
    exact_mod_cast hmulQ
  have hmulN : r.num.natAbs * q = p * r.den := by
    have h2 : ((r.num.natAbs * q : ℕ) : ℤ) = ((p * r.den : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_nonneg hnum_nn]
      exact hmulZ
    exact_mod_cast h2
  have hden_dvd_q : r.den ∣ q :=
    r.reduced.symm.dvd_of_dvd_mul_left ⟨p, by rw [hmulN, mul_comm]⟩
  have hq_dvd_den : q ∣ r.den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨r.num.natAbs, by rw [← hmulN, mul_comm]⟩
  have hden_eq : r.den = q := Nat.dvd_antisymm hden_dvd_q hq_dvd_den
  have hnum_eq : r.num = (p : ℤ) := by
    rw [hden_eq] at hmulZ
    have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hq)
    exact mul_right_cancel₀ hqZ hmulZ
  exact ⟨hden_eq, hnum_eq⟩

/-- **Exact 4-Rail Reduced-Denominator Newton-Shadow Recovery Theorem:**
for EVERY unit-rail address `x` (`0 < x`, `x.Coprime 6`) and EVERY cell `(a, b)` on any of
the three forms (`a² + b²`, `a² + 3b²`, `3b² - a²`), with `g = Nat.gcd a b`:
  1. `(ouroborosGammaEntry x a b).den = x / g²` (EXACT reduced denominator, zero ambiguity!),
  2. `(ouroborosGammaEntry x a b).num = 2 * (a / g) * (b / g)`,
  3. `(ouroborosGammaEntry x a b).den * g² = x` (recovers exact Newton-Shadow scale `g²`),
  4. `(ouroborosGammaEntry x a b).den = x ↔ a.Coprime b ↔ x.Coprime (2 * a * b)`. -/
theorem ouroborosGammaEntry_exact_den_recovery {x a b : ℕ}
    (hx : 0 < x) (h6 : x.Coprime 6) (hform : UnitRailForm x a b) :
    let g := Nat.gcd a b
    (ouroborosGammaEntry x a b).den = x / g ^ 2 ∧
    (ouroborosGammaEntry x a b).num = ((2 * (a / g) * (b / g) : ℕ) : ℤ) ∧
    (ouroborosGammaEntry x a b).den * g ^ 2 = x ∧
    ((ouroborosGammaEntry x a b).den = x ↔ a.Coprime b) ∧
    (a.Coprime b ↔ x.Coprime (2 * a * b)) := by
  dsimp only
  set g := Nat.gcd a b
  obtain ⟨hg_pos, hx_eq, hcop_ab, hform0⟩ := unitRailForm_gcd_sq_descent hx hform
  set x0 := x / g ^ 2
  set a0 := a / g
  set b0 := b / g
  have hx0_pos : 0 < x0 := by
    by_contra h0
    have hx0_zero : x0 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hx0_zero, mul_zero] at hx_eq
    linarith
  have hx0_6 : x0.Coprime 6 := h6.coprime_dvd_left ⟨g ^ 2, by rw [mul_comm, hx_eq]⟩
  have hx0_cop : x0.Coprime (2 * a0 * b0) :=
    unitRailForm_primitive_coprime_two_mul hx0_6 hcop_ab hform0
  have ha_eq : g * a0 = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : g * b0 = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hval : ouroborosGammaEntry x a b = ((2 * a0 * b0 : ℕ) : ℚ) / (x0 : ℚ) := by
    have h1 := ouroborosGammaEntry_dilation_invariant hg_pos hx0_pos a0 b0
    rw [hx_eq, ha_eq, hb_eq] at h1
    exact h1.trans (ouroborosGammaEntry_eq_div hx0_pos a0 b0)
  obtain ⟨hden, hnum⟩ := rat_div_nat_num_den_of_coprime hx0_pos hx0_cop.symm
  rw [← hval] at hden hnum
  have hprod : (ouroborosGammaEntry x a b).den * g ^ 2 = x := by
    rw [hden, mul_comm]; exact hx_eq
  have hiff1 : (ouroborosGammaEntry x a b).den = x ↔ a.Coprime b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro hdx
      have hmul : x * g ^ 2 = x * 1 := by
        rw [hdx] at hprod
        exact hprod.trans (mul_one x).symm
      have hg2_1 : g ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left hx hmul
      have hg_le1 : g ≤ 1 := by nlinarith
      exact le_antisymm hg_le1 hg_pos
    · intro hg1
      rw [hden]
      dsimp only [x0]
      rw [show g = 1 from hg1, one_pow, Nat.div_one]
  have hiff2 : a.Coprime b ↔ x.Coprime (2 * a * b) := by
    constructor
    · intro h; exact unitRailForm_primitive_coprime_two_mul h6 h hform
    · intro hxc
      rw [Nat.coprime_iff_gcd_eq_one]
      have hgx : g ∣ x := ⟨g * x0, by rw [← hx_eq]; ring⟩
      have hga : g ∣ 2 * a * b := by
        refine ⟨2 * a0 * b, ?_⟩
        rw [← ha_eq]; ring
      exact Nat.eq_one_of_dvd_one (hxc.gcd_eq_one ▸ Nat.dvd_gcd hgx hga)
  exact ⟨hden, hnum, hprod, hiff1, hiff2⟩

/-- **Same-Denominator Same-Scale Corollary:**
if two cells `(a₁, b₁)` and `(a₂, b₂)` of the same unit-rail address `x` share the same
reduced denominator (`den₁ = den₂`), then they share the exact same Newton-Shadow scale
`Nat.gcd a₁ b₁ = Nat.gcd a₂ b₂` (e.g. `4,000,000,941,131 = 115,663² · 299`). -/
theorem ouroborosGammaEntry_same_den_same_scale {x a₁ b₁ a₂ b₂ : ℕ}
    (hx : 0 < x) (h6 : x.Coprime 6)
    (hf₁ : UnitRailForm x a₁ b₁) (hf₂ : UnitRailForm x a₂ b₂)
    (hden_eq : (ouroborosGammaEntry x a₁ b₁).den = (ouroborosGammaEntry x a₂ b₂).den) :
    Nat.gcd a₁ b₁ = Nat.gcd a₂ b₂ := by
  have hp₁ := (ouroborosGammaEntry_exact_den_recovery hx h6 hf₁).2.2.1
  have hp₂ := (ouroborosGammaEntry_exact_den_recovery hx h6 hf₂).2.2.1
  rw [hden_eq] at hp₁
  have hden_pos : 0 < (ouroborosGammaEntry x a₂ b₂).den := (ouroborosGammaEntry x a₂ b₂).pos
  have hsq_eq : Nat.gcd a₁ b₁ ^ 2 = Nat.gcd a₂ b₂ ^ 2 :=
    Nat.eq_of_mul_eq_mul_left hden_pos (hp₁.trans hp₂.symm)
  nlinarith

-- ============================================================================
-- Section 4: Quadratic Cell/Pair Collision Bound (`C₁ - 2 C₂ ≤ #singletons`)
-- ============================================================================

/-- Pointwise quadratic cell/pair identity: `r - 2 * C(r, 2) ≤ 1_{r = 1}` for every `r : ℕ`,
with EXACT equality at `r = 0, 1, 2` (killing split semiprimes identically with zero indicator!). -/
theorem nat_cell_sub_two_pairs_le_singleton (r : ℕ) :
    (r : ℤ) - 2 * ((r * (r - 1) / 2 : ℕ) : ℤ) ≤ (if r = 1 then (1 : ℤ) else 0) := by
  have heven : 2 ∣ r * (r - 1) := by
    cases r with
    | zero => exact dvd_zero 2
    | succ k =>
      simpa [Nat.mul_comm] using Nat.even_mul_succ_self k |>.two_dvd
  have h2div : 2 * (r * (r - 1) / 2) = r * (r - 1) := Nat.mul_div_cancel' heven
  have h2divZ : 2 * ((r * (r - 1) / 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by
    exact_mod_cast h2div
  rw [h2divZ]
  rcases r with _ | _ | k
  · simp
  · simp
  · have hne : ¬ (k + 2 = 1) := by linarith
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    push_cast
    nlinarith

/-- **Quadratic Cell/Pair Collision Lower Bound on Singletons (`C₁ - 2 C₂ ≤ #singletons`):**
for any finite set `S : Finset ℕ` and multiplicity function `r : ℕ → ℕ`, the first-moment
cell count minus twice the unordered colliding-pair count is unconditionally bounded above
by the exact number of singleton (`r x = 1`) addresses in `S`! -/
theorem cell_sub_two_pair_collisions_le_singletons (S : Finset ℕ) (r : ℕ → ℕ) :
    (∑ x ∈ S, (r x : ℤ)) - 2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) ≤
      ((S.filter (fun x => r x = 1)).card : ℤ) := by
  have hrew : (∑ x ∈ S, (r x : ℤ)) - 2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) =
      ∑ x ∈ S, ((r x : ℤ) - 2 * ((r x * (r x - 1) / 2 : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcard : ((S.filter (fun x => r x = 1)).card : ℤ) =
      ∑ x ∈ S, (if r x = 1 then (1 : ℤ) else 0) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rw [hrew, hcard]
  exact Finset.sum_le_sum (fun x _ => nat_cell_sub_two_pairs_le_singleton (r x))

end
end ExactFlickerTheorem.Research.LemniscateOuroboros
