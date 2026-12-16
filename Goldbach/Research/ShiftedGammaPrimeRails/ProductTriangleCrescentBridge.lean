import Goldbach.Research.PairedContinuation.CrescentOpenShellTimedInv3DAndWPromotionBridge
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Product-Triangle Dual-Rectangle Law, Open-Shell Crescent Bridge & `P-4` Star-vs-Triangle Lock

Pure discrete (`ℕ` / `ℚ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) formalization of:

1. **Jesse's Product-Triangle Dual-Rectangle & Parallel-Shear-Slope Laws (`productTriangle_dual_rectangle_laws`,
   `productTriangle_parallel_shear_slopes`):**
   For any factor pair `a ≤ b` with `x = a * b`:
   - `2A = a * (b - a) = x - a^2` (distance past square onset `a^2`),
   - `2B = b * (b - a) = b^2 - x` (distance below cofactor square `b^2`),
   - `2A + 2B = b^2 - a^2 = (b - a) * (a + b)` (recovering the complement label `E_x = a + b`),
   - `2B - 2A = (b - a)^2` (exact square on the shared base),
   - `(2 * x)^2 + (2A + 2B)^2 = (a^2 + b^2)^2` (Pythagorean / pure-`ℕ` Hilbert-90 triple),
   - Constant parallel ray slopes `(a : ℚ) / (x - a) = 1 / (b - 1)` and `(b : ℚ) / (x - b) = 1 / (a - 1)`.
2. **Direct Pure-`ℚ` Open-Shell Crescent Bridge (`productTriangle_ratio_mem_crescentBand`,
   `productTriangle_crescent_zeroGcd_recovery`):**
   Connects the triangle-area ratio `(2A : ℚ) / (2B : ℚ) = a / b = a^2 / x` straight into
   `CrescentOpenShellTimedInv3DAndWPromotionBridge` (`crescentBandLoQ`, `crescentBandHiQ`,
   `openShell_crescent_bands_pairwise_disjoint`, and zero-`gcd` `crescentZeroGcdDecode`).
3. **`P-4` Exact Reciprocal Pairing, Star-vs-Triangle `SQ` Discriminator & Crescent Ratio Product
   (`p4_star_vs_triangle_sq_and_crescent_discriminator`):**
   For any `b_cut < a < b < c < d` with `x = a * b * c * d ∈ (N^2, (N + 1)^2)` and `N < (b_cut + 1)^3`:
   - `a * b * c > N`, forcing `d ≤ N` unconditionally;
   - Exactly one member of each reciprocal pair `(ab, cd)`, `(ac, bd)`, `(ad, bc)` is `≤ N`;
   - **Star (`ad ≤ N < bc`):** `(ab)(ac)(ad) = a^2 * x` and Crescent ratio product `= a^4 / x`;
   - **Triangle (`bc ≤ N < ad`):** `(ab)(ac)(bc) = (abc)^2` (exact perfect square!) and Crescent
     ratio product `= x / d^4`.
4. **Universal Single-Prime Lower-Bank Lock (`cube_shell_lt_sixth_pow_of_lt_cube`):**
   For any `N < (b + 1)^3`, `N^2 + 2 * N < (b + 1)^6`, proving no product of two `b`-rough integers
   can lie `≤ z = ⌊(N^2 + 2 * N)^{1/3}⌋`.
-/

namespace ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CrescentOpenShellTimedInv3DAndWPromotionBridge

/-- Doubled area (rectangle) of the lower-apex product triangle `(a, 0), (b, 0), (ab, a)`. -/
def productTriangleLowerRect (a b : ℕ) : ℕ := a * (b - a)

/-- Doubled area (rectangle) of the upper-apex product triangle `(a, 0), (b, 0), (ab, b)`. -/
def productTriangleUpperRect (a b : ℕ) : ℕ := b * (b - a)

/-- **Dual Product-Triangle Rectangle & Pythagorean/Hilbert-90 Laws (`a ≤ b`, `x = a * b`):** -/
theorem productTriangle_dual_rectangle_laws {a b : ℕ} (hab : a ≤ b) :
    let x := a * b
    let twoA := productTriangleLowerRect a b
    let twoB := productTriangleUpperRect a b
    twoA = x - a ^ 2 ∧
    twoB = b ^ 2 - x ∧
    twoA + twoB = b ^ 2 - a ^ 2 ∧
    twoA + twoB = (b - a) * (a + b) ∧
    twoB - twoA = (b - a) ^ 2 ∧
    twoA * twoB = x * (b - a) ^ 2 ∧
    (2 * x) ^ 2 + (twoA + twoB) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  dsimp only [productTriangleLowerRect, productTriangleUpperRect]
  rw [Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.sub_eq_of_eq_add (by ring : a * (a + d) = a * d + a ^ 2)).symm
  · exact (Nat.sub_eq_of_eq_add (by ring : (a + d) ^ 2 = (a + d) * d + a * (a + d))).symm
  · exact (Nat.sub_eq_of_eq_add (by ring : (a + d) ^ 2 = (a * d + (a + d) * d) + a ^ 2)).symm
  · ring
  · exact Nat.sub_eq_of_eq_add (by ring : (a + d) * d = d ^ 2 + a * d)
  · ring
  · ring

/-- **Constant Parallel Shear Slopes on the Modular Coordinate Grid:**
Every multiple `x = a * b` has slope `1 / (b - 1)` from `(a, 0)` to `(x, a)` and slope `1 / (a - 1)`
from `(b, 0)` to `(x, b)`. -/
theorem productTriangle_parallel_shear_slopes {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    let x := a * b
    (a : ℚ) / ((x : ℚ) - (a : ℚ)) = 1 / ((b : ℚ) - 1) ∧
    (b : ℚ) / ((x : ℚ) - (b : ℚ)) = 1 / ((a : ℚ) - 1) := by
  dsimp only
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have ha1 : (a : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (a : ℚ) := by exact_mod_cast ha
    linarith
  have hb1 : (b : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (b : ℚ) := by exact_mod_cast hb
    linarith
  have hxa : (a * b : ℚ) - (a : ℚ) = (a : ℚ) * ((b : ℚ) - 1) := by ring
  have hxb : (a * b : ℚ) - (b : ℚ) = (b : ℚ) * ((a : ℚ) - 1) := by ring
  constructor
  · rw [Nat.cast_mul, hxa, div_eq_div_iff (mul_ne_zero ha0 hb1) hb1]; ring
  · rw [Nat.cast_mul, hxb, div_eq_div_iff (mul_ne_zero hb0 ha1) ha1]; ring

/-- **Direct Open-Shell Crescent Bridge (`2A / 2B = a / b = a^2 / x ∈ [crescentBandLoQ, crescentBandHiQ]`):**
For any factor pair `a < b` with `a ≤ N` and `x = a * b ∈ (N^2, N^2 + 2N]`, the ratio of Jesse's two
product-triangle areas lies inside the pairwise-disjoint open-shell Crescent band for `a`, and
`crescentZeroGcdDecode` recovers `a` from `(2A, 2B)` with zero `gcd`. -/
theorem productTriangle_crescent_band_and_zeroGcd_recovery {N a b : ℕ}
    (ha1 : 1 ≤ a) (hab : a < b) (haN : a ≤ N)
    (hlo : openShellLo N ≤ a * b) (hhi : a * b ≤ openShellHi N) :
    let twoA := productTriangleLowerRect a b
    let twoB := productTriangleUpperRect a b
    (twoA : ℚ) / (twoB : ℚ) = (a : ℚ) / (b : ℚ) ∧
    (twoA : ℚ) / (twoB : ℚ) = (a : ℚ) ^ 2 / ((a * b : ℕ) : ℚ) ∧
    crescentBandLoQ N a ≤ (twoA : ℚ) / (twoB : ℚ) ∧
    (twoA : ℚ) / (twoB : ℚ) ≤ crescentBandHiQ N a ∧
    crescentZeroGcdDecode N twoA twoB = a := by
  dsimp only [productTriangleLowerRect, productTriangleUpperRect]
  have hd_pos : 0 < b - a := Nat.sub_pos_of_lt hab
  have hd0 : ((b - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hrat1 : ((a * (b - a) : ℕ) : ℚ) / ((b * (b - a) : ℕ) : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hd0]
  have hrat2 : ((a * (b - a) : ℕ) : ℚ) / ((b * (b - a) : ℕ) : ℚ) = (a : ℚ) ^ 2 / ((a * b : ℕ) : ℚ) := by
    rw [hrat1, Nat.cast_mul, div_eq_div_iff hb0 (mul_ne_zero ha0 hb0)]; ring
  have hlo_q : (openShellLo N : ℚ) ≤ ((a * b : ℕ) : ℚ) := by exact_mod_cast hlo
  have hhi_q : ((a * b : ℕ) : ℚ) ≤ (openShellHi N : ℚ) := by exact_mod_cast hhi
  have hL_pos : (0 : ℚ) < (openShellLo N : ℚ) := by unfold openShellLo; positivity
  have hx_pos : (0 : ℚ) < ((a * b : ℕ) : ℚ) := lt_of_lt_of_le hL_pos hlo_q
  have hU_pos : (0 : ℚ) < (openShellHi N : ℚ) := lt_of_lt_of_le hx_pos hhi_q
  have hband_lo : crescentBandLoQ N a ≤ ((a * (b - a) : ℕ) : ℚ) / ((b * (b - a) : ℕ) : ℚ) := by
    rw [hrat2]; unfold crescentBandLoQ
    rw [div_le_div_iff₀ hU_pos hx_pos]
    exact mul_le_mul_of_nonneg_left hhi_q (sq_nonneg _)
  have hband_hi : ((a * (b - a) : ℕ) : ℚ) / ((b * (b - a) : ℕ) : ℚ) ≤ crescentBandHiQ N a := by
    rw [hrat2]; unfold crescentBandHiQ
    rw [div_le_div_iff₀ hx_pos hL_pos]
    exact mul_le_mul_of_nonneg_left hlo_q (sq_nonneg _)
  have hdec : crescentZeroGcdDecode N (a * (b - a)) (b * (b - a)) = a := by
    have h2B_pos : 0 < b * (b - a) := Nat.mul_pos (by linarith) hd_pos
    have hdec_lo : a ^ 2 * (b * (b - a)) ≤ openShellHi N * (a * (b - a)) := by
      have h1 : a ^ 2 * (b * (b - a)) = (a * b) * (a * (b - a)) := by ring
      rw [h1]; exact Nat.mul_le_mul_right _ hhi
    have hdec_hi : openShellLo N * (a * (b - a)) ≤ a ^ 2 * (b * (b - a)) := by
      have h1 : a ^ 2 * (b * (b - a)) = (a * b) * (a * (b - a)) := by ring
      rw [h1]; exact Nat.mul_le_mul_right _ hlo
    exact (crescent_zero_gcd_decoder_sound haN h2B_pos hdec_lo hdec_hi).1
  exact ⟨hrat1, hrat2, hband_lo, hband_hi, hdec⟩

/-- **`P-4` Exact Reciprocal Pairing, Star-vs-Triangle `SQ` Discriminator & Crescent Ratio Product:**
For any ordered 4-tuple `b_cut < a < b < c < d` with `x = a * b * c * d ∈ (N^2, (N + 1)^2)` and
`N < (b_cut + 1)^3`:
1. `a * b * c > N`, forcing `d ≤ N` unconditionally;
2. `a * b ≤ N < c * d` and `a * c ≤ N < b * d`;
3. **Dichotomy on `(ad, bc)`:** either
   - **Star (`a * d ≤ N < b * c`):** `(a*b)*(a*c)*(a*d) = a^2 * x`, and the product of the 3
     Crescent ratios `((ab)^2/x) * ((ac)^2/x) * ((ad)^2/x) = a^4 / x`; or
   - **Triangle (`b * c ≤ N < a * d`):** `(a*b)*(a*c)*(b*c) = (a*b*c)^2` (exact perfect square!),
     and the product of the 3 Crescent ratios `((ab)^2/x) * ((ac)^2/x) * ((bc)^2/x) = x / d^4`. -/
theorem p4_star_vs_triangle_sq_and_crescent_discriminator {N b_cut a b c d : ℕ}
    (hbN : N < (b_cut + 1) ^ 3)
    (ha : b_cut < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hx_lo : N ^ 2 < a * b * c * d) (hx_hi : a * b * c * d < (N + 1) ^ 2) :
    let x := a * b * c * d
    N < a * b * c ∧ d ≤ N ∧
    a * b ≤ N ∧ N < c * d ∧
    a * c ≤ N ∧ N < b * d ∧
    ((a * d ≤ N ∧ N < b * c ∧
        (a * b) * (a * c) * (a * d) = a ^ 2 * x ∧
        ((a * b : ℚ) ^ 2 / (x : ℚ)) * ((a * c : ℚ) ^ 2 / (x : ℚ)) * ((a * d : ℚ) ^ 2 / (x : ℚ)) =
          (a : ℚ) ^ 4 / (x : ℚ)) ∨
     (b * c ≤ N ∧ N < a * d ∧
        (a * b) * (a * c) * (b * c) = (a * b * c) ^ 2 ∧
        ((a * b : ℚ) ^ 2 / (x : ℚ)) * ((a * c : ℚ) ^ 2 / (x : ℚ)) * ((b * c : ℚ) ^ 2 / (x : ℚ)) =
          (x : ℚ) / (d : ℚ) ^ 4)) := by
  intro x
  have ha1 : b_cut + 1 ≤ a := ha
  have hb1 : b_cut + 1 ≤ b := le_trans ha1 (le_of_lt hab)
  have hc1 : b_cut + 1 ≤ c := le_trans hb1 (le_of_lt hbc)
  have habc_gt : N < a * b * c := by
    have hcube : (b_cut + 1) ^ 3 ≤ a * b * c := by
      have h1 : (b_cut + 1) * (b_cut + 1) ≤ a * b := Nat.mul_le_mul ha1 hb1
      have h2 : (b_cut + 1) * (b_cut + 1) * (b_cut + 1) ≤ a * b * c := Nat.mul_le_mul h1 hc1
      simpa [pow_succ, pow_two] using h2
    exact lt_of_lt_of_le hbN hcube
  have hd_le : d ≤ N := by
    by_contra hgt
    have hd1 : N + 1 ≤ d := not_le.mp hgt
    have habc1 : N + 1 ≤ a * b * c := habc_gt
    have hmul : (N + 1) * (N + 1) ≤ a * b * c * d := Nat.mul_le_mul habc1 hd1
    have : (N + 1) ^ 2 ≤ a * b * c * d := by simpa [sq] using hmul
    linarith
  have hab_lt_cd : a * b < c * d :=
    Nat.mul_lt_mul'' (lt_trans hab hbc) (lt_trans hbc hcd)
  have hac_lt_bd : a * c < b * d :=
    Nat.mul_lt_mul'' hab hcd
  have hpair_cut : ∀ u v : ℕ, u * v = x → u < v → u ≤ N ∧ N < v := by
    intro u v huv hlt
    constructor
    · by_contra hu
      have hu1 : N + 1 ≤ u := not_le.mp hu
      have hv1 : N + 1 ≤ v := le_trans hu1 (le_of_lt hlt)
      have hmul : (N + 1) ^ 2 ≤ x := by rw [← huv, sq]; exact Nat.mul_le_mul hu1 hv1
      dsimp only [x] at hmul; linarith
    · by_contra hv
      have hvle : v ≤ N := not_lt.mp hv
      have hule : u ≤ N := le_trans (le_of_lt hlt) hvle
      have hmul : x ≤ N ^ 2 := by rw [← huv, sq]; exact Nat.mul_le_mul hule hvle
      dsimp only [x] at hmul; linarith
  have h1 := hpair_cut (a * b) (c * d) (by dsimp only [x]; ring) hab_lt_cd
  have h2 := hpair_cut (a * c) (b * d) (by dsimp only [x]; ring) hac_lt_bd
  have hx_pos : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le _) hx_lo
  have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx_pos.ne'
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hxQ : (x : ℚ) = (a : ℚ) * (b : ℚ) * (c : ℚ) * (d : ℚ) := by dsimp only [x]; push_cast; ring
  refine ⟨habc_gt, hd_le, h1.1, h1.2, h2.1, h2.2, ?_⟩
  rcases le_or_gt (a * d) N with had | had
  · left
    have hbc_gt : N < b * c := by
      by_contra hle
      have hbc_le : b * c ≤ N := not_lt.mp hle
      have hmul : (a * d) * (b * c) ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul had hbc_le
      have : x ≤ N ^ 2 := by convert hmul using 1; dsimp only [x]; ring
      linarith
    refine ⟨had, hbc_gt, by dsimp only [x]; ring, ?_⟩
    field_simp [hx0]; rw [hxQ]; ring
  · right
    have hbc_le : b * c ≤ N := by
      by_contra hgt
      have hbc1 : N + 1 ≤ b * c := not_le.mp hgt
      have had1 : N + 1 ≤ a * d := had
      have hmul : (N + 1) ^ 2 ≤ (a * d) * (b * c) := by rw [sq]; exact Nat.mul_le_mul had1 hbc1
      have : (N + 1) ^ 2 ≤ x := by convert hmul using 1; dsimp only [x]; ring
      linarith
    refine ⟨hbc_le, had, by ring, ?_⟩
    field_simp [hx0, hd0]; rw [hxQ]; ring

/-- **Universal Single-Prime Lower-Bank Lock (`z < (b + 1)^2`):**
Whenever `N < (b + 1)^3`, every address `x ≤ N^2 + 2 * N` satisfies `x < (b + 1)^6`, so no product
of two `b`-rough integers (`b < p₁`, `b < p₂`) can satisfy `(p₁ * p₂)^3 ≤ N^2 + 2 * N`. -/
theorem cube_shell_lt_sixth_pow_of_lt_cube {N b p₁ p₂ : ℕ} (hb : N < (b + 1) ^ 3)
    (hp₁ : b < p₁) (hp₂ : b < p₂) :
    N ^ 2 + 2 * N < (b + 1) ^ 6 ∧ N ^ 2 + 2 * N < (p₁ * p₂) ^ 3 := by
  have hN1 : N + 1 ≤ (b + 1) ^ 3 := hb
  have hsq : (N + 1) ^ 2 ≤ (b + 1) ^ 6 := by
    have h1 : (N + 1) ^ 2 ≤ ((b + 1) ^ 3) ^ 2 := Nat.pow_le_pow_left hN1 2
    simpa [← pow_mul] using h1
  have hlt6 : N ^ 2 + 2 * N < (b + 1) ^ 6 := by
    have hid : N ^ 2 + 2 * N + 1 = (N + 1) ^ 2 := by ring
    linarith
  have hp12 : (b + 1) ^ 2 ≤ p₁ * p₂ := by
    rw [sq]; exact Nat.mul_le_mul hp₁ hp₂
  have hpow : (b + 1) ^ 6 ≤ (p₁ * p₂) ^ 3 := by
    have h1 : ((b + 1) ^ 2) ^ 3 ≤ (p₁ * p₂) ^ 3 := Nat.pow_le_pow_left hp12 3
    simpa [← pow_mul] using h1
  exact ⟨hlt6, lt_of_lt_of_le hlt6 hpow⟩

end ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge
