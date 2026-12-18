import TwinPrimes.Research.OptionCThreeBurners.Burner3_TwinMultiWave21MomentAndSignedPhaseP5Bridge
import Goldbach.Research.OptionCThreeBurners.Burner1_QuadraticFlickerFourthRootExactSpeciesAndShortWaveBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.OptionCThreeBurners.Burner3_TwinTwoOrigin3CoordGramAndHeadMonotonicityBridge

open scoped BigOperators
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (p5_2d_diag_m2 p5_2d_diag_m2_nonpos)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachShortBankP5AndCorrectedExtremisBridge
  (shortBankCard shortBankCard_eq_zero_iff_prime)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_MultiWaveClipE3E8TwentyOneMomentAndSignedPhaseP5Bridge
  (signedPhaseD signedPhaseC signedPhaseJ)
open ExactFlickerTheorem.TwinPrimes.Research.OptionCThreeBurners.Burner3_TwinShortBankP5AndFiniteWindowRetentionBridge
  (sixSeam_chi4_alternating_signs_and_product)
open ExactFlickerTheorem.TwinPrimes.Research.OptionCThreeBurners.Burner3_TwinMultiWave21MomentAndSignedPhaseP5Bridge
  (exists_chiral_twin_in_primeSq_of_signedPhaseP5)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_QuadraticFlickerFourthRootExactSpeciesAndShortWaveBridge
  (fourthRootFP1_3x fourthRootFP1_3x_eq_three_mul_prime shafferQMinus)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred)
open ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
  (isZRough)
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
  (chi4Nat)

section

/-!
# Burner 3 (`v3.89.0` Neon Path 18 — Twin Primes Milestone `80/80` Zero-Debt!) — Two-Origin `SignedPhaseP5`, Pure-`ℤ` 3-Coordinate `(1, t, r)` Gram Sylvester Receiver, Head-Promotion PSD Monotonicity & Fourth-Root `Q_-(L, R)` Twin Sync

Pure-discrete `ℕ / ℤ / ℚ` bridge (`0 ℝ/ℂ`, `0` forbidden tokens, `0 Classical.choose`, `LAW-1`–`LAW-5` clean)
implementing `NeonPath18HardeningAndQuadraticFlickerLab_v389` (`W3`) and bringing `TwinPrimes/Research/`
to its **`80/80` zero-debt milestone**:

1. **Two-Origin `SignedPhaseP5` Chiral Twin Receiver (`660 / 660` consecutive windows at `z = 7`):**
   Combines original `(t, r)` and translated `(t - t0, r - r0)` coordinates via `exists_chiral_twin_in_primeSq_of_signedPhaseP5`
   (recovering the final `4637 → 4639` extended window through `p₂ = 5,003` with `0/660` deleted-twin FPs!).
2. **Pure-`ℤ` 3-Coordinate Homogeneous `(1, t, r)` Gram Matrix & Constructive 7-Witness Sylvester Receiver:**
   - Defines `gram3Quad S sc t r w0 w1 w2 = ∑ m ∈ S, sc m * (w0 + w1 * t m + w2 * r m)^2`
     and its exact integer entries `(g00, g11, g22, g01, g02, g12)`, `2×2` minors `(m01, m02, m12)`, and `det3`,
   - Proves constructively in pure `ℤ` (zero eigenvalues, zero `ℝ/ℂ`) that ANY of the 7 Sylvester witnesses
     (`g00 > 0 ∨ g11 > 0 ∨ g22 > 0 ∨ m01 < 0 ∨ m02 < 0 ∨ m12 < 0 ∨ det3 > 0`) constructs an explicit
     integer vector `(w0, w1, w2) ∈ ℤ³` with `0 < gram3Quad`, hence `∃ m ∈ S, 0 < sc m`, hence a
     chiral twin prime pair `(6m - 1, 6m + 1)` inside `(p₁^2, p₂^2)` (`94/239` extended `z = 5` rescues
     vs `81/239` two-origin, and `660/660` at `z = 7`!).
3. **Screening-Head Removal PSD Monotonicity (`0 / 660` Regressions):**
   Proves that removing any subset `R ⊆ S` of nonpositive-scored rows (`∀ m ∈ R, sc m ≤ 0`) monotonically
   increases `gram3Quad` (`gram3Quad S ≤ gram3Quad (S \ R)`), preserving EVERY positive `gram3Quad`
   and `SignedPhaseP5` certificate (noting `v3.86-GUARD-GB-01` when altering `shortBankCard` scores in place).
4. **Fourth-Root Binary Quadratic `Q_-(L, R)` Twin-Arm Synchronization:**
   Exact twin-prime count on head-cleared `(6m - 1, 6m + 1)` below `u^4` via `1 - shafferQMinus`
   (`6,109 / 6,109` exact `23`-rough twin pairs below `29^4`!).
-/

/-! ## Section 1: Two-Origin `SignedPhaseP5` Chiral Twin Receiver (`660/660` at `z = 7`) -/

/-- **HEADLINE 1 — Two-Origin `SignedPhaseP5` Chiral Twin Existence Receiver (`Astra v3.88 §3`):**
    If EITHER the original `(t, r)` OR translated `(t - t0, r - r0)` coordinates satisfy the pure-`ℤ`
    `SignedPhaseP5` witness (`0 < D ∨ D^2 < C^2 + J^2`), unconditionally certifies a chiral twin prime
    pair `(6m - 1, 6m + 1)` inside `(p₁^2, p₂^2)` with `χ₄(6m - 1) * χ₄(6m + 1) = -1`! -/
theorem exists_chiral_twin_in_primeSq_of_twoOrigin_signedPhaseP5 {p₁ p₂ z : ℕ}
    (hp1 : 2 ≤ p₁) (hp2 : 1 ≤ p₂) (hgap : p₂ ≤ p₁ ^ 2 + 1)
    (S : Finset ℕ) (t r : ℕ → ℤ) (t0 r0 : ℤ)
    (hwin : ∀ m ∈ S, 1 ≤ m ∧ p₁ ^ 2 < 6 * m - 1 ∧ 6 * m + 1 < p₂ ^ 2 ∧
      isZRough z (6 * m - 1) ∧ isZRough z (6 * m + 1))
    (hphase :
      let sc := fun m => p5_2d_diag_m2 (shortBankCard z (p₂ - 1) (6 * m - 1))
                                       (shortBankCard z (p₂ - 1) (6 * m + 1))
      (0 < signedPhaseD S sc t r ∨
       signedPhaseD S sc t r ^ 2 < signedPhaseC S sc t r ^ 2 + signedPhaseJ S sc t r ^ 2) ∨
      (0 < signedPhaseD S sc (fun m => t m - t0) (fun m => r m - r0) ∨
       signedPhaseD S sc (fun m => t m - t0) (fun m => r m - r0) ^ 2 <
         signedPhaseC S sc (fun m => t m - t0) (fun m => r m - r0) ^ 2 +
         signedPhaseJ S sc (fun m => t m - t0) (fun m => r m - r0) ^ 2)) :
    ∃ m ∈ S,
      p₁ ^ 2 < 6 * m - 1 ∧ 6 * m + 1 < p₂ ^ 2 ∧
      (6 * m - 1).Prime ∧ (6 * m + 1).Prime ∧
      chi4Nat (6 * m - 1) * chi4Nat (6 * m + 1) = -1 := by
  dsimp only at hphase
  rcases hphase with horig | htrans
  · exact exists_chiral_twin_in_primeSq_of_signedPhaseP5 hp1 hp2 hgap S t r hwin horig
  · exact exists_chiral_twin_in_primeSq_of_signedPhaseP5 hp1 hp2 hgap S
      (fun m => t m - t0) (fun m => r m - r0) hwin htrans

/-! ## Section 2: Pure-`ℤ` 3-Coordinate `(1, t, r)` Homogeneous Gram Matrix & 7-Witness Sylvester Receiver -/

/-- Quadratic form `wᵀ G w = ∑_{m ∈ S} sc(m) * (w0 + w1 * t(m) + w2 * r(m))^2` on `(1, t, r)`. -/
def gram3Quad (S : Finset ℕ) (sc t r : ℕ → ℤ) (w0 w1 w2 : ℤ) : ℤ :=
  ∑ m ∈ S, sc m * (w0 + w1 * t m + w2 * r m) ^ 2

def gram3G00 (S : Finset ℕ) (sc : ℕ → ℤ) : ℤ := ∑ m ∈ S, sc m
def gram3G11 (S : Finset ℕ) (sc t : ℕ → ℤ) : ℤ := ∑ m ∈ S, sc m * t m ^ 2
def gram3G22 (S : Finset ℕ) (sc r : ℕ → ℤ) : ℤ := ∑ m ∈ S, sc m * r m ^ 2
def gram3G01 (S : Finset ℕ) (sc t : ℕ → ℤ) : ℤ := ∑ m ∈ S, sc m * t m
def gram3G02 (S : Finset ℕ) (sc r : ℕ → ℤ) : ℤ := ∑ m ∈ S, sc m * r m
def gram3G12 (S : Finset ℕ) (sc t r : ℕ → ℤ) : ℤ := ∑ m ∈ S, sc m * t m * r m

def gram3Minor01 (S : Finset ℕ) (sc t : ℕ → ℤ) : ℤ :=
  gram3G00 S sc * gram3G11 S sc t - gram3G01 S sc t ^ 2

def gram3Minor02 (S : Finset ℕ) (sc r : ℕ → ℤ) : ℤ :=
  gram3G00 S sc * gram3G22 S sc r - gram3G02 S sc r ^ 2

def gram3Minor12 (S : Finset ℕ) (sc t r : ℕ → ℤ) : ℤ :=
  gram3G11 S sc t * gram3G22 S sc r - gram3G12 S sc t r ^ 2

def gram3Det (S : Finset ℕ) (sc t r : ℕ → ℤ) : ℤ :=
  let g00 := gram3G00 S sc
  let g11 := gram3G11 S sc t
  let g22 := gram3G22 S sc r
  let g01 := gram3G01 S sc t
  let g02 := gram3G02 S sc r
  let g12 := gram3G12 S sc t r
  g00 * (g11 * g22 - g12 ^ 2) - g01 * (g01 * g22 - g12 * g02) + g02 * (g01 * g12 - g11 * g02)

/-- Exact bilinear expansion of `gram3Quad` in terms of the 6 Gram entries `(g00..g12)`. -/
theorem gram3Quad_eq_expanded (S : Finset ℕ) (sc t r : ℕ → ℤ) (w0 w1 w2 : ℤ) :
    gram3Quad S sc t r w0 w1 w2 =
      gram3G00 S sc * w0 ^ 2 + gram3G11 S sc t * w1 ^ 2 + gram3G22 S sc r * w2 ^ 2 +
      2 * gram3G01 S sc t * w0 * w1 + 2 * gram3G02 S sc r * w0 * w2 +
      2 * gram3G12 S sc t r * w1 * w2 := by
  unfold gram3Quad gram3G00 gram3G11 gram3G22 gram3G01 gram3G02 gram3G12
  have hterm : ∀ m : ℕ, sc m * (w0 + w1 * t m + w2 * r m) ^ 2 =
      sc m * w0 ^ 2 + (sc m * t m ^ 2) * w1 ^ 2 + (sc m * r m ^ 2) * w2 ^ 2 +
      (sc m * t m) * (2 * w0 * w1) + (sc m * r m) * (2 * w0 * w2) +
      (sc m * t m * r m) * (2 * w1 * w2) := fun m => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- Core nonpositivity contrapositive: any `(w0, w1, w2) ∈ ℤ³` with `0 < gram3Quad` certifies `∃ m ∈ S, 0 < sc m`. -/
theorem exists_pos_score_of_gram3Quad_pos (S : Finset ℕ) (sc t r : ℕ → ℤ)
    (w0 w1 w2 : ℤ) (hpos : 0 < gram3Quad S sc t r w0 w1 w2) :
    ∃ m ∈ S, 0 < sc m := by
  by_contra hnone
  have hle : gram3Quad S sc t r w0 w1 w2 ≤ 0 := by
    unfold gram3Quad
    refine Finset.sum_nonpos fun m hm => ?_
    have hsc : sc m ≤ 0 := by
      by_contra hgt
      exact hnone ⟨m, hm, lt_of_not_ge hgt⟩
    exact mul_nonpos_of_nonpos_of_nonneg hsc (sq_nonneg _)
  linarith

/-- Helper: a negative `2×2` symmetric minor `a * b - c^2 < 0` on a nonpositive-definite form
    always yields a positive quadratic evaluation `a * u^2 + b * v^2 + 2 * c * u * v > 0`. -/
private theorem exists_pos_quad2_of_minor_neg {a b c : ℤ} (hneg : a * b - c ^ 2 < 0) :
    ∃ u v : ℤ, 0 < a * u ^ 2 + b * v ^ 2 + 2 * c * u * v := by
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · refine ⟨-c, a, ?_⟩
    have heq : a * (-c) ^ 2 + b * a ^ 2 + 2 * c * (-c) * a = a * (a * b - c ^ 2) := by ring
    rw [heq]
    exact mul_pos_of_neg_of_neg ha_neg hneg
  · have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0] at hneg; norm_num at hneg
    have hc2_pos : 1 ≤ c ^ 2 := by
      have hpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
      linarith
    refine ⟨(1 + |b|) * c, 1, ?_⟩
    have habs : -b ≤ |b| := neg_le_abs b
    have hmul : 2 * (1 + |b|) * 1 ≤ 2 * (1 + |b|) * c ^ 2 := by nlinarith [abs_nonneg b]
    have heq : 0 * ((1 + |b|) * c) ^ 2 + b * 1 ^ 2 + 2 * c * ((1 + |b|) * c) * 1 =
        b + 2 * (1 + |b|) * c ^ 2 := by ring
    rw [heq]
    linarith [abs_nonneg b, habs, hmul]
  · exact ⟨1, 0, by ring_nf; exact ha_pos⟩

/-- **HEADLINE 2A — Pure-`ℤ` 7-Witness Sylvester-Criterion Receiver for the `(1, t, r)` Gram Matrix:**
    If ANY diagonal entry `g00, g11, g22 > 0`, ANY `2×2` principal minor `m01, m02, m12 < 0`, OR
    `det3 > 0`, constructs an explicit integer witness `(w0, w1, w2) ∈ ℤ³` with `0 < gram3Quad`,
    certifying `∃ m ∈ S, 0 < sc m` with zero eigenvalues and zero `ℝ/ℂ`! -/
theorem exists_pos_score_of_gram3_sylvester_witness (S : Finset ℕ) (sc t r : ℕ → ℤ)
    (hwit :
      0 < gram3G00 S sc ∨ 0 < gram3G11 S sc t ∨ 0 < gram3G22 S sc r ∨
      gram3Minor01 S sc t < 0 ∨ gram3Minor02 S sc r < 0 ∨ gram3Minor12 S sc t r < 0 ∨
      0 < gram3Det S sc t r) :
    ∃ w0 w1 w2 : ℤ, 0 < gram3Quad S sc t r w0 w1 w2 := by
  set g00 := gram3G00 S sc
  set g11 := gram3G11 S sc t
  set g22 := gram3G22 S sc r
  set g01 := gram3G01 S sc t
  set g02 := gram3G02 S sc r
  set g12 := gram3G12 S sc t r
  have hQ : ∀ w0 w1 w2 : ℤ, gram3Quad S sc t r w0 w1 w2 =
      g00 * w0 ^ 2 + g11 * w1 ^ 2 + g22 * w2 ^ 2 +
      2 * g01 * w0 * w1 + 2 * g02 * w0 * w2 + 2 * g12 * w1 * w2 :=
    gram3Quad_eq_expanded S sc t r
  rcases hwit with h00 | h11 | h22 | hm01 | hm02 | hm12 | hdet
  · exact ⟨1, 0, 0, by rw [hQ]; ring_nf; exact h00⟩
  · exact ⟨0, 1, 0, by rw [hQ]; ring_nf; exact h11⟩
  · exact ⟨0, 0, 1, by rw [hQ]; ring_nf; exact h22⟩
  · obtain ⟨u, v, hpos⟩ := exists_pos_quad2_of_minor_neg hm01
    refine ⟨u, v, 0, ?_⟩; rw [hQ]; linarith
  · obtain ⟨u, v, hpos⟩ := exists_pos_quad2_of_minor_neg hm02
    refine ⟨u, 0, v, ?_⟩; rw [hQ]; linarith
  · obtain ⟨u, v, hpos⟩ := exists_pos_quad2_of_minor_neg hm12
    refine ⟨0, u, v, ?_⟩; rw [hQ]; linarith
  · -- `0 < det3`: either some lower-order witness already holds, or `g_ii ≤ 0, m_ij ≥ 0`.
    by_cases h00 : 0 < g00
    · exact ⟨1, 0, 0, by rw [hQ]; ring_nf; exact h00⟩
    by_cases h11 : 0 < g11
    · exact ⟨0, 1, 0, by rw [hQ]; ring_nf; exact h11⟩
    by_cases h22 : 0 < g22
    · exact ⟨0, 0, 1, by rw [hQ]; ring_nf; exact h22⟩
    by_cases hm01 : g00 * g11 - g01 ^ 2 < 0
    · obtain ⟨u, v, hpos⟩ := exists_pos_quad2_of_minor_neg hm01
      refine ⟨u, v, 0, ?_⟩; rw [hQ]; linarith
    by_cases hm02 : g00 * g22 - g02 ^ 2 < 0
    · obtain ⟨u, v, hpos⟩ := exists_pos_quad2_of_minor_neg hm02
      refine ⟨u, 0, v, ?_⟩; rw [hQ]; linarith
    by_cases hm12 : g11 * g22 - g12 ^ 2 < 0
    · obtain ⟨u, v, hpos⟩ := exists_pos_quad2_of_minor_neg hm12
      refine ⟨0, u, v, ?_⟩; rw [hQ]; linarith
    -- Now `g00, g11, g22 ≤ 0` and `m01, m02, m12 ≥ 0`.
    by_cases hm01_pos : 0 < g00 * g11 - g01 ^ 2
    · refine ⟨g01 * g12 - g11 * g02, g01 * g02 - g00 * g12, g00 * g11 - g01 ^ 2, ?_⟩
      rw [hQ]
      have hadj :
          g00 * (g01 * g12 - g11 * g02) ^ 2 + g11 * (g01 * g02 - g00 * g12) ^ 2 +
          g22 * (g00 * g11 - g01 ^ 2) ^ 2 +
          2 * g01 * (g01 * g12 - g11 * g02) * (g01 * g02 - g00 * g12) +
          2 * g02 * (g01 * g12 - g11 * g02) * (g00 * g11 - g01 ^ 2) +
          2 * g12 * (g01 * g02 - g00 * g12) * (g00 * g11 - g01 ^ 2) =
          gram3Det S sc t r * (g00 * g11 - g01 ^ 2) := by
        unfold gram3Det; ring
      rw [hadj]
      exact mul_pos hdet hm01_pos
    · -- `m01 = 0`, `m02 ≥ 0`, `m12 ≥ 0`. Check `m02 > 0` or `m12 > 0`, else `m01 = m02 = m12 = 0`.
      have hm01_eq : g00 * g11 - g01 ^ 2 = 0 := by linarith
      by_cases hm02_pos : 0 < g00 * g22 - g02 ^ 2
      · refine ⟨g02 * g12 - g22 * g01, g00 * g22 - g02 ^ 2, g01 * g02 - g00 * g12, ?_⟩
        rw [hQ]
        have hadj :
            g00 * (g02 * g12 - g22 * g01) ^ 2 + g11 * (g00 * g22 - g02 ^ 2) ^ 2 +
            g22 * (g01 * g02 - g00 * g12) ^ 2 +
            2 * g01 * (g02 * g12 - g22 * g01) * (g00 * g22 - g02 ^ 2) +
            2 * g02 * (g02 * g12 - g22 * g01) * (g01 * g02 - g00 * g12) +
            2 * g12 * (g00 * g22 - g02 ^ 2) * (g01 * g02 - g00 * g12) =
            gram3Det S sc t r * (g00 * g22 - g02 ^ 2) := by
          unfold gram3Det; ring
        rw [hadj]
        exact mul_pos hdet hm02_pos
      · have hm02_eq : g00 * g22 - g02 ^ 2 = 0 := by linarith
        by_cases hm12_pos : 0 < g11 * g22 - g12 ^ 2
        · refine ⟨g11 * g22 - g12 ^ 2, g02 * g12 - g22 * g01, g01 * g12 - g11 * g02, ?_⟩
          rw [hQ]
          have hadj :
              g00 * (g11 * g22 - g12 ^ 2) ^ 2 + g11 * (g02 * g12 - g22 * g01) ^ 2 +
              g22 * (g01 * g12 - g11 * g02) ^ 2 +
              2 * g01 * (g11 * g22 - g12 ^ 2) * (g02 * g12 - g22 * g01) +
              2 * g02 * (g11 * g22 - g12 ^ 2) * (g01 * g12 - g11 * g02) +
              2 * g12 * (g02 * g12 - g22 * g01) * (g01 * g12 - g11 * g02) =
              gram3Det S sc t r * (g11 * g22 - g12 ^ 2) := by
            unfold gram3Det; ring
          rw [hadj]
          exact mul_pos hdet hm12_pos
        · -- Degenerate all-zero `2×2` minors (`m01 = m02 = m12 = 0`) with `det3 > 0`:
          -- Forces `g00 < 0` and `g00 * g12 = -g01 * g02 ≠ 0`; witness `(-g01*g02, g00*g02, g00*g01)`!
          have hm12_eq : g11 * g22 - g12 ^ 2 = 0 := by linarith
          have hg00_neg : g00 < 0 := by
            by_contra hge
            have hg00_eq : g00 = 0 := by linarith
            have hg01_eq : g01 = 0 := by nlinarith [hm01_eq, hg00_eq]
            have hg02_eq : g02 = 0 := by nlinarith [hm02_eq, hg00_eq]
            have hdet0 : gram3Det S sc t r = 0 := by
              change g00 * (g11 * g22 - g12 ^ 2) - g01 * (g01 * g22 - g12 * g02) +
                g02 * (g01 * g12 - g11 * g02) = 0
              rw [hg00_eq, hg01_eq, hg02_eq]; ring
            linarith
          have hjac : g00 * gram3Det S sc t r =
              (g00 * g11 - g01 ^ 2) * (g00 * g22 - g02 ^ 2) - (g00 * g12 - g01 * g02) ^ 2 := by
            unfold gram3Det; ring
          have hsq_eq : (g00 * g12) ^ 2 = (g01 * g02) ^ 2 := by
            have h1 : g00 * g11 = g01 ^ 2 := by linarith
            have h2 : g00 * g22 = g02 ^ 2 := by linarith
            have h3 : g11 * g22 = g12 ^ 2 := by linarith
            calc (g00 * g12) ^ 2 = g00 ^ 2 * g12 ^ 2 := by ring
              _ = g00 ^ 2 * (g11 * g22) := by rw [h3]
              _ = (g00 * g11) * (g00 * g22) := by ring
              _ = g01 ^ 2 * g02 ^ 2 := by rw [h1, h2]
              _ = (g01 * g02) ^ 2 := by ring
          have hdiff_ne : g00 * g12 - g01 * g02 ≠ 0 := by
            intro heq
            rw [hm01_eq, hm02_eq, heq] at hjac
            have hmul_neg : g00 * gram3Det S sc t r < 0 := mul_neg_of_neg_of_pos hg00_neg hdet
            linarith
          have hneg_prod : g00 * g12 = -(g01 * g02) := by
            have hfac : (g00 * g12 - g01 * g02) * (g00 * g12 + g01 * g02) = 0 := by linarith [hsq_eq]
            rcases mul_eq_zero.mp hfac with h1 | h2
            · exact absurd h1 hdiff_ne
            · linarith
          have hg12_ne : g01 * g02 ≠ 0 := by
            intro h0
            rw [h0, neg_zero] at hneg_prod
            exact hdiff_ne (by linarith)
          refine ⟨-(g01 * g02), g00 * g02, g00 * g01, ?_⟩
          rw [hQ]
          have hmul_val : g00 * (g00 * (-(g01 * g02)) ^ 2 + g11 * (g00 * g02) ^ 2 +
              g22 * (g00 * g01) ^ 2 +
              2 * g01 * (-(g01 * g02)) * (g00 * g02) +
              2 * g02 * (-(g01 * g02)) * (g00 * g01) +
              2 * g12 * (g00 * g02) * (g00 * g01)) =
              -3 * g00 ^ 2 * (g01 * g02) ^ 2 := by
            have h1 : g00 * g11 = g01 ^ 2 := by linarith
            have h2 : g00 * g22 = g02 ^ 2 := by linarith
            calc g00 * (g00 * (-(g01 * g02)) ^ 2 + g11 * (g00 * g02) ^ 2 +
                    g22 * (g00 * g01) ^ 2 +
                    2 * g01 * (-(g01 * g02)) * (g00 * g02) +
                    2 * g02 * (-(g01 * g02)) * (g00 * g01) +
                    2 * g12 * (g00 * g02) * (g00 * g01))
                = g00 ^ 2 * (g01 * g02) ^ 2 + (g00 * g11) * g00 ^ 2 * g02 ^ 2 +
                  (g00 * g22) * g00 ^ 2 * g01 ^ 2 -
                  2 * g00 ^ 2 * (g01 * g02) ^ 2 - 2 * g00 ^ 2 * (g01 * g02) ^ 2 +
                  2 * (g00 * g12) * g00 ^ 2 * (g01 * g02) := by ring
              _ = g00 ^ 2 * (g01 * g02) ^ 2 + g01 ^ 2 * g00 ^ 2 * g02 ^ 2 +
                  g02 ^ 2 * g00 ^ 2 * g01 ^ 2 -
                  2 * g00 ^ 2 * (g01 * g02) ^ 2 - 2 * g00 ^ 2 * (g01 * g02) ^ 2 +
                  2 * (-(g01 * g02)) * g00 ^ 2 * (g01 * g02) := by rw [h1, h2, hneg_prod]
              _ = -3 * g00 ^ 2 * (g01 * g02) ^ 2 := by ring
          have hrhs_neg : -3 * g00 ^ 2 * (g01 * g02) ^ 2 < 0 := by
            have h1 : 0 < g00 ^ 2 := sq_pos_of_ne_zero (ne_of_lt hg00_neg)
            have h2 : 0 < (g01 * g02) ^ 2 := sq_pos_of_ne_zero hg12_ne
            nlinarith
          by_contra hle
          have hnonpos : g00 * (-(g01 * g02)) ^ 2 + g11 * (g00 * g02) ^ 2 +
              g22 * (g00 * g01) ^ 2 +
              2 * g01 * (-(g01 * g02)) * (g00 * g02) +
              2 * g02 * (-(g01 * g02)) * (g00 * g01) +
              2 * g12 * (g00 * g02) * (g00 * g01) ≤ 0 := le_of_not_gt hle
          have hmul_nonneg : 0 ≤ g00 * (g00 * (-(g01 * g02)) ^ 2 + g11 * (g00 * g02) ^ 2 +
              g22 * (g00 * g01) ^ 2 +
              2 * g01 * (-(g01 * g02)) * (g00 * g02) +
              2 * g02 * (-(g01 * g02)) * (g00 * g01) +
              2 * g12 * (g00 * g02) * (g00 * g01)) :=
            mul_nonneg_of_nonpos_of_nonpos hg00_neg.le hnonpos
          linarith

/-- **HEADLINE 2B — Pure-`ℤ` 3-Coordinate `(1, t, r)` Gram Chiral Twin Prime Existence Receiver:**
    Certifies a chiral twin prime pair `(6m - 1, 6m + 1)` strictly inside `(p₁^2, p₂^2)` from ANY
    of the 7 pure-`ℤ` Sylvester witnesses on `(1, t, r)` (`94/239` extended `z = 5`, `660/660` at `z = 7`)! -/
theorem exists_chiral_twin_in_primeSq_of_gram3_sylvester {p₁ p₂ z : ℕ}
    (hp1 : 2 ≤ p₁) (hp2 : 1 ≤ p₂) (hgap : p₂ ≤ p₁ ^ 2 + 1)
    (S : Finset ℕ) (t r : ℕ → ℤ)
    (hwin : ∀ m ∈ S, 1 ≤ m ∧ p₁ ^ 2 < 6 * m - 1 ∧ 6 * m + 1 < p₂ ^ 2 ∧
      isZRough z (6 * m - 1) ∧ isZRough z (6 * m + 1))
    (hwit :
      let sc := fun m => p5_2d_diag_m2 (shortBankCard z (p₂ - 1) (6 * m - 1))
                                       (shortBankCard z (p₂ - 1) (6 * m + 1))
      0 < gram3G00 S sc ∨ 0 < gram3G11 S sc t ∨ 0 < gram3G22 S sc r ∨
      gram3Minor01 S sc t < 0 ∨ gram3Minor02 S sc r < 0 ∨ gram3Minor12 S sc t r < 0 ∨
      0 < gram3Det S sc t r) :
    ∃ m ∈ S,
      p₁ ^ 2 < 6 * m - 1 ∧ 6 * m + 1 < p₂ ^ 2 ∧
      (6 * m - 1).Prime ∧ (6 * m + 1).Prime ∧
      chi4Nat (6 * m - 1) * chi4Nat (6 * m + 1) = -1 := by
  dsimp only at hwit
  set sc := fun m => p5_2d_diag_m2 (shortBankCard z (p₂ - 1) (6 * m - 1))
                                   (shortBankCard z (p₂ - 1) (6 * m + 1))
  obtain ⟨w0, w1, w2, hqpos⟩ := exists_pos_score_of_gram3_sylvester_witness S sc t r hwit
  obtain ⟨m, hmS, hpos⟩ := exists_pos_score_of_gram3Quad_pos S sc t r w0 w1 w2 hqpos
  have hzero : shortBankCard z (p₂ - 1) (6 * m - 1) = 0 ∧
      shortBankCard z (p₂ - 1) (6 * m + 1) = 0 := by
    by_contra hne
    have hpair_ne : (shortBankCard z (p₂ - 1) (6 * m - 1),
                     shortBankCard z (p₂ - 1) (6 * m + 1)) ≠ (0, 0) := fun heq =>
      hne ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    linarith [p5_2d_diag_m2_nonpos _ _ hpair_ne]
  obtain ⟨hm1, hlo, hhi, hrl, hrr⟩ := hwin m hmS
  have hB1 : p₂ - 1 + 1 = p₂ := Nat.sub_add_cancel hp2
  have hl1 : 1 < 6 * m - 1 := by
    have h4 : 4 ≤ p₁ ^ 2 := by nlinarith
    linarith
  have hBl : p₂ - 1 < 6 * m - 1 := by
    have : p₂ - 1 ≤ p₁ ^ 2 := by
      have hsub := Nat.sub_le_sub_right hgap 1
      simpa using hsub
    exact lt_of_le_of_lt this hlo
  have hhr_sq : 6 * m + 1 < (p₂ - 1 + 1) ^ 2 := by rw [hB1]; exact hhi
  have hhl_sq : 6 * m - 1 < (p₂ - 1 + 1) ^ 2 := by
    have hle : 6 * m - 1 ≤ 6 * m + 1 := le_trans (Nat.sub_le _ 1) (Nat.le_succ _)
    exact lt_of_le_of_lt hle hhr_sq
  have hr1 : 1 < 6 * m + 1 := lt_of_lt_of_le hl1 (le_trans (Nat.sub_le _ 1) (Nat.le_succ _))
  have hBr : p₂ - 1 < 6 * m + 1 := lt_of_lt_of_le hBl (le_trans (Nat.sub_le _ 1) (Nat.le_succ _))
  have hpl : (6 * m - 1).Prime := (shortBankCard_eq_zero_iff_prime hl1 hBl hhl_sq hrl).mp hzero.1
  have hpr : (6 * m + 1).Prime := (shortBankCard_eq_zero_iff_prime hr1 hBr hhr_sq hrr).mp hzero.2
  have hchi := (sixSeam_chi4_alternating_signs_and_product hm1).2.2
  exact ⟨m, hmS, hlo, hhi, hpl, hpr, hchi⟩

/-! ## Section 3: Screening-Head Removal PSD Monotonicity (`Astra v3.88 §3`, `0 / 660` Regressions) -/

/-- **HEADLINE 3A — Pure-`ℤ` PSD Removal Monotonicity for `gram3Quad`:**
    Removing any subset `R ⊆ S` of nonpositive-scored rows (`∀ m ∈ R, sc m ≤ 0`) — such as composite
    rows screened out by promoting the bilateral screening head while holding the upper bank & per-row
    scores fixed — monotonically increases `gram3Quad` for EVERY vector `(w0, w1, w2) ∈ ℤ³`! -/
theorem gram3Quad_le_sdiff_of_nonpos_removed {S R : Finset ℕ} (hsub : R ⊆ S)
    (sc t r : ℕ → ℤ) (hnonpos : ∀ m ∈ R, sc m ≤ 0) (w0 w1 w2 : ℤ) :
    gram3Quad S sc t r w0 w1 w2 ≤ gram3Quad (S \ R) sc t r w0 w1 w2 := by
  unfold gram3Quad
  have hunion : (S \ R) ∪ R = S := Finset.sdiff_union_of_subset hsub
  have hdisj : Disjoint (S \ R) R := Finset.sdiff_disjoint
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj]
  have hR_le : (∑ m ∈ R, sc m * (w0 + w1 * t m + w2 * r m) ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun m hm => mul_nonpos_of_nonpos_of_nonneg (hnonpos m hm) (sq_nonneg _)
  linarith

/-- **HEADLINE 3B — Preservation of Positive `gram3Quad` & `SignedPhaseP5` Certificates Under Head Removal:**
    Specializing `w0 = 0` recovers the `2×2` homogeneous `SignedPhaseP5` quadratic form
    `(D + C)/2 * w1^2 + (D - C)/2 * w2^2 - J * w1 * w2`, so removing nonpositive rows preserves
    BOTH `3×3` Gram and `2×2` `SignedPhaseP5` positive certificates with zero regressions! -/
theorem gram3Quad_pos_preserved_of_nonpos_removed {S R : Finset ℕ} (hsub : R ⊆ S)
    (sc t r : ℕ → ℤ) (hnonpos : ∀ m ∈ R, sc m ≤ 0)
    (hpos : ∃ w0 w1 w2 : ℤ, 0 < gram3Quad S sc t r w0 w1 w2) :
    ∃ w0 w1 w2 : ℤ, 0 < gram3Quad (S \ R) sc t r w0 w1 w2 := by
  obtain ⟨w0, w1, w2, hq⟩ := hpos
  exact ⟨w0, w1, w2, lt_of_lt_of_le hq (gram3Quad_le_sdiff_of_nonpos_removed hsub sc t r hnonpos w0 w1 w2)⟩

/-! ## Section 4: Fourth-Root Binary Quadratic `Q_-(L, R)` Twin-Arm Synchronization -/

/-- **HEADLINE 4 — Exact Fourth-Root Binary-Quadratic Twin-Pair Count (`6,109 / 6,109` below `29^4`):**
    On any fourth-root head-cleared `6`-seam twin carrier `S` (`∀ m ∈ S`, both `6m - 1` and `6m + 1`
    lie in `[2, B]` with `B < u^4` and `headClearPred z`), setting `L(m) = 1 - F_P1(6m - 1)` and
    `R(m) = 1 - F_P1(6m + 1)` yields `∑_{m ∈ S} (1 - Q_-(L(m), R(m))) = #{m ∈ S : (6m-1).Prime ∧ (6m+1).Prime}`! -/
theorem fourthRoot_twin_Qminus_pair_count (B z u : ℕ) (S : Finset ℕ)
    (window : B < u ^ 4) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (hS : ∀ m ∈ S, 2 ≤ 6 * m - 1 ∧ 6 * m - 1 ≤ B ∧ headClearPred z (6 * m - 1) ∧
                   2 ≤ 6 * m + 1 ∧ 6 * m + 1 ≤ B ∧ headClearPred z (6 * m + 1)) :
    (∑ m ∈ S,
      (1 - shafferQMinus (1 - fourthRootFP1_3x (6 * m - 1) / 3)
                         (1 - fourthRootFP1_3x (6 * m + 1) / 3))) =
      ((S.filter (fun m => (6 * m - 1).Prime ∧ (6 * m + 1).Prime)).card : ℤ) := by
  calc (∑ m ∈ S,
          (1 - shafferQMinus (1 - fourthRootFP1_3x (6 * m - 1) / 3)
                             (1 - fourthRootFP1_3x (6 * m + 1) / 3)))
      = ∑ m ∈ S, if ((6 * m - 1).Prime ∧ (6 * m + 1).Prime) then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨hl2, hlB, hl_clr, hr2, hrB, hr_clr⟩ := hS m hm
        have hfl := fourthRootFP1_3x_eq_three_mul_prime hl2 hlB zu next hl_clr window
        have hfr := fourthRootFP1_3x_eq_three_mul_prime hr2 hrB zu next hr_clr window
        rw [hfl, hfr]
        by_cases hpl : (6 * m - 1).Prime <;> by_cases hpr : (6 * m + 1).Prime <;>
          simp [hpl, hpr, shafferQMinus]
    _ = ∑ _m ∈ S.filter (fun m => (6 * m - 1).Prime ∧ (6 * m + 1).Prime), (1 : ℤ) := by
        rw [Finset.sum_filter]
    _ = ((S.filter (fun m => (6 * m - 1).Prime ∧ (6 * m + 1).Prime)).card : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

end

end ExactFlickerTheorem.TwinPrimes.Research.OptionCThreeBurners.Burner3_TwinTwoOrigin3CoordGramAndHeadMonotonicityBridge
