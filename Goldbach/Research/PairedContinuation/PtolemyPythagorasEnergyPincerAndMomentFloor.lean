import FlickerWaveform.Evolution.LucasLimiters
import Goldbach.Research.PairedContinuation.Mod12BilateralWaveAndGram
import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PtolemyPythagorasEnergyPincerAndMomentFloor

open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions
  (fibExec fibExec_coprime_succ fibExec_cassini_int)
open ExactFlickerTheorem.FlickerWaveform.Evolution.LucasLimiters
  (lucasExec lucasExec_eq_fib_add fib_four_step_sq_diff_eq_three_fib_mul_lucas)

/-!
# Two-Sided `(Q_M, C_M, F_3)` Energy Pincer, Modular Gaussian Poles,
  Cauchy–Schwarz Diminishing Capacity, Terminating Newton Evolution,
  Dual-Gear 4-Step Exclusions & Pure-`ℤ` Laguerre–Samuelson Moment Floors

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`/`ℚ`, zero forbidden tokens or overrides)
formalization of the unconditional `NSC-2`, `NSC-7b`, & `NSC-10` discoveries:

1. **Exact Insertion-Drop Positivity (`Q_M`, `C_M` in pure `ℚ`, & NEW 3D Cone Lift `F_3`):**
   - `Q_M(r, s) = (s - r)^2 (4 M^2 + (r + s)^2)`: drop `≥ 6 M^2 (y - x)(z - y) ≥ 0` on `[-M, M]`;
   - `F_3(r, s) = (s - r)^2 (4 M^2 + 2(r + s)^2)`: drop `≥ 4 M^2 (y - x)(z - y) ≥ 0` on `[-M, M]`;
   - `C_M(r, s) = 4 M^2 (s - r)^2 / ((M^2 + r^2)(M^2 + s^2))`: exact drop
     `8 M^2 (y - x)(z - y)(M^2 + x z) / ((M^2 + x^2)(M^2 + y^2)(M^2 + z^2)) ≥ 0` on `[-M, M]`.
2. **Modular Gaussian Pole Dichotomy (`NSC-10`):**
   Endpoint strikes `q ∣ (M ∓ r)` lock `z_M(r) ≡ ±i (mod q)`, while inert primes `q ≡ 3 (mod 4)`
   have ZERO denominator poles (`q ∤ M^2 + r^2` for all `r : ℤ`)!
3. **Universal Cauchy–Schwarz Diminishing-Capacity Cardinality Producer (`ℚ`) & Terminating Newton Energy Evolution:**
   One-line Euclidean Cauchy–Schwarz in `ℚ^2` and `ℚ^3` gives `E_outer - E_sub ≤ E_outer * k / (k + 1)`,
   yielding unconditional surviving-cardinality witnesses `∑ k_j ≥ 1`, paired with exact terminating
   Newton differences `Δ^3(Burau) = 0`, `Δ^3(Q_M_interior) = 0`, and `Δ^5(Q_M_anchored) = 0`.
4. **Canonical Dual-Gear 4-Step Anchor/Lucas & Tandem 4-Point Exclusion (`FibonacciGearTransitions` + `LucasLimiters`):**
   For prime `q ≥ 5, q ∤ A`, `q^e ∣ Y_n, Y_{n+4}` forces `q^e ∣ (p_0 + ε A)` OR `q^e ∣ (5 p_0 - 9 ε A)`;
   simultaneous divisibility of all four `(X_n, Y_n, X_{n+4}, Y_{n+4})` forces `q = 7, e = 1, 2 ∣ n`
   (impossible for any external owner when `7 ∣ A`!).
5. **Pure-`ℤ` Laguerre–Samuelson 2nd-Moment & 4th-Moment Positivity Floors (`NSC-2`, `NSC-7b`):**
   `(L - 1) * (L * Q - S^2) < S^2` (or `∑ (L f_i - S)^4 < S^4`) with `0 < S` unconditionally forces
   `1 ≤ f t` for EVERY `t ∈ s`!
-/

-- ============================================================================
-- Section 1: Exact Insertion-Drop Positivity (`Q_M`, `F_3`, `C_M`) & Gaussian Poles
-- ============================================================================

/-- 2D Pythagorean Semicircle chord energy `Q_M(r, s) = (s - r)^2 * (4 M^2 + (r + s)^2)`. -/
def qmGapEnergy (M r s : ℤ) : ℤ :=
  (s - r) ^ 2 * (4 * M ^ 2 + (r + s) ^ 2)

/-- 3D Euclidean-Cone Lift chord energy `F_3(r, s) = (s - r)^2 * (4 M^2 + 2 (r + s)^2)`. -/
def f3ConeGapEnergy (M r s : ℤ) : ℤ :=
  (s - r) ^ 2 * (4 * M ^ 2 + 2 * (r + s) ^ 2)

/-- 2D Ptolemaic Unit-Circle normalized chord energy `C_M(r, s) ∈ ℚ`. -/
def cmPtolemyGapEnergy (M r s : ℚ) : ℚ :=
  4 * M ^ 2 * (s - r) ^ 2 / ((M ^ 2 + r ^ 2) * (M ^ 2 + s ^ 2))

private theorem am_gm_inner_prod_bound {M x y z : ℤ}
    (hx : -M ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ M) :
    -M ^ 2 ≤ (x + y) * (y + z) := by
  -- Let u = -(x + y), v = y + z; then u + v = z - x ≤ 2M, so 4uv ≤ (u + v)^2 ≤ 4M^2 ⇒ uv ≤ M^2!
  have huv : -(x + y) + (y + z) ≤ 2 * M := by lia
  have h1 : 4 * (-(x + y) * (y + z)) ≤ (-(x + y) + (y + z)) ^ 2 := by
    have : (-(x + y) - (y + z)) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  have h2 : (-(x + y) + (y + z)) ^ 2 ≤ (2 * M) ^ 2 := by
    have hlo : -(2 * M) ≤ -(x + y) + (y + z) := by lia
    nlinarith
  nlinarith

/-- **2D Pythagorean Semicircle (`Q_M`) & 3D Euclidean-Cone (`F_3`) Exact Insertion-Drop Positivity:**
    On `[-M, M]`, `Q_M` drops by `≥ 6 M^2 (y - x)(z - y) ≥ 0` and `F_3` drops by `≥ 4 M^2 (y - x)(z - y) ≥ 0`. -/
theorem qm_and_f3_insertion_drop_ge {M x y z : ℤ}
    (hx : -M ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ M) :
    qmGapEnergy M x z - qmGapEnergy M x y - qmGapEnergy M y z =
      2 * (y - x) * (z - y) * (4 * M ^ 2 + (x + y) * (y + z)) ∧
    6 * M ^ 2 * (y - x) * (z - y) ≤
      qmGapEnergy M x z - qmGapEnergy M x y - qmGapEnergy M y z ∧
    f3ConeGapEnergy M x z - f3ConeGapEnergy M x y - f3ConeGapEnergy M y z =
      2 * (y - x) * (z - y) * (4 * M ^ 2 + 2 * (x + y) * (y + z)) ∧
    4 * M ^ 2 * (y - x) * (z - y) ≤
      f3ConeGapEnergy M x z - f3ConeGapEnergy M x y - f3ConeGapEnergy M y z := by
  have ham := am_gm_inner_prod_bound hx hxy hyz hz
  have hprod_nn : 0 ≤ (y - x) * (z - y) := mul_nonneg (by lia) (by lia)
  have hq : qmGapEnergy M x z - qmGapEnergy M x y - qmGapEnergy M y z =
      2 * (y - x) * (z - y) * (4 * M ^ 2 + (x + y) * (y + z)) := by
    unfold qmGapEnergy; ring
  have hf : f3ConeGapEnergy M x z - f3ConeGapEnergy M x y - f3ConeGapEnergy M y z =
      2 * (y - x) * (z - y) * (4 * M ^ 2 + 2 * (x + y) * (y + z)) := by
    unfold f3ConeGapEnergy; ring
  refine ⟨hq, ?_, hf, ?_⟩
  · rw [hq]; nlinarith
  · rw [hf]; nlinarith

/-- **2D Ptolemaic Unit-Circle (`C_M`) Exact Insertion-Drop Identity & Positivity in Pure `ℚ`:** -/
theorem cm_ptolemy_insertion_drop_eq_and_nonneg {M x y z : ℚ} (hM : 0 < M)
    (hx : -M ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ M) :
    cmPtolemyGapEnergy M x z - cmPtolemyGapEnergy M x y - cmPtolemyGapEnergy M y z =
      8 * M ^ 2 * (y - x) * (z - y) * (M ^ 2 + x * z) /
        ((M ^ 2 + x ^ 2) * (M ^ 2 + y ^ 2) * (M ^ 2 + z ^ 2)) ∧
    0 ≤ cmPtolemyGapEnergy M x z - cmPtolemyGapEnergy M x y - cmPtolemyGapEnergy M y z := by
  have hdx : M ^ 2 + x ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hdy : M ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hdz : M ^ 2 + z ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have heq : cmPtolemyGapEnergy M x z - cmPtolemyGapEnergy M x y - cmPtolemyGapEnergy M y z =
      8 * M ^ 2 * (y - x) * (z - y) * (M ^ 2 + x * z) /
        ((M ^ 2 + x ^ 2) * (M ^ 2 + y ^ 2) * (M ^ 2 + z ^ 2)) := by
    unfold cmPtolemyGapEnergy
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hM2xz : 0 ≤ M ^ 2 + x * z := by
    have hx_abs : x ^ 2 ≤ M ^ 2 := by nlinarith
    have hz_abs : z ^ 2 ≤ M ^ 2 := by nlinarith
    have : (x + z) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  have hnum : 0 ≤ 8 * M ^ 2 * (y - x) * (z - y) * (M ^ 2 + x * z) := by
    have h1 : 0 ≤ y - x := by linarith
    have h2 : 0 ≤ z - y := by linarith
    positivity
  have hden : 0 < (M ^ 2 + x ^ 2) * (M ^ 2 + y ^ 2) * (M ^ 2 + z ^ 2) := by positivity
  exact div_nonneg hnum (le_of_lt hden)

/-- **Modular Gaussian Pole Dichotomy (`NSC-10`):**
    1. On endpoint strikes `q ∣ (M - r)` (resp. `q ∣ (M + r)`), `z_M(r)` collapses to `+i` (resp. `-i`)
       modulo any odd prime `q ∤ M`: `q ∣ (M^2 - r^2)`, `q ∣ (2 M r ∓ (M^2 + r^2))`, and `q ∤ (M^2 + r^2)`.
    2. For every inert prime `q ≡ 3 (mod 4)` with `q ∤ M`, `M^2 + r^2` has ZERO roots modulo `q`! -/
theorem ptolemy_modular_gaussian_poles_and_inert_denom {q : ℕ} {M : ℤ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (hndvd : ¬ (q : ℤ) ∣ M) :
    (∀ r : ℤ, (q : ℤ) ∣ (M - r) →
      (q : ℤ) ∣ (M ^ 2 - r ^ 2) ∧ (q : ℤ) ∣ (2 * M * r - (M ^ 2 + r ^ 2)) ∧ ¬ (q : ℤ) ∣ (M ^ 2 + r ^ 2)) ∧
    (∀ r : ℤ, (q : ℤ) ∣ (M + r) →
      (q : ℤ) ∣ (M ^ 2 - r ^ 2) ∧ (q : ℤ) ∣ (2 * M * r + (M ^ 2 + r ^ 2)) ∧ ¬ (q : ℤ) ∣ (M ^ 2 + r ^ 2)) ∧
    (q % 4 = 3 → ∀ r : ℤ, ¬ (q : ℤ) ∣ (M ^ 2 + r ^ 2)) := by
  have _ : Fact q.Prime := ⟨hq⟩
  have hnd2 : ¬ (q : ℤ) ∣ 2 := by
    intro h
    have : q ∣ 2 := Int.ofNat_dvd.mp h
    exact hq_odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    refine ⟨?_, ?_, ?_⟩
    · have : M ^ 2 - r ^ 2 = (M - r) * (M + r) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hr _
    · have : 2 * M * r - (M ^ 2 + r ^ 2) = -(M - r) * (M - r) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hr _
    · intro hsum
      have h2M2 : (q : ℤ) ∣ 2 * M ^ 2 := by
        have : 2 * M ^ 2 = (M ^ 2 + r ^ 2) + (M - r) * (M + r) := by ring
        rw [this]; exact dvd_add hsum (dvd_mul_of_dvd_left hr _)
      rcases hprimeZ.dvd_or_dvd h2M2 with h2 | hM2
      · exact hnd2 h2
      · exact hndvd (hprimeZ.dvd_of_dvd_pow hM2)
  · intro r hr
    refine ⟨?_, ?_, ?_⟩
    · have : M ^ 2 - r ^ 2 = (M - r) * (M + r) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hr _
    · have : 2 * M * r + (M ^ 2 + r ^ 2) = (M + r) * (M + r) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hr _
    · intro hsum
      have h2M2 : (q : ℤ) ∣ 2 * M ^ 2 := by
        have : 2 * M ^ 2 = (M ^ 2 + r ^ 2) + (M - r) * (M + r) := by ring
        rw [this]; exact dvd_add hsum (dvd_mul_of_dvd_right hr _)
      rcases hprimeZ.dvd_or_dvd h2M2 with h2 | hM2
      · exact hnd2 h2
      · exact hndvd (hprimeZ.dvd_of_dvd_pow hM2)
  · intro hmod3 r hsum
    -- Elementary Fermat proof (zero QuadraticReciprocity import!):
    -- If q = 4k + 3 divides M^2 + r^2 with q ∤ M, then r^2 = -M^2 in ZMod q;
    -- raising to odd power 2k + 1 = (q - 1)/2 gives 1 = r^(q-1) = -M^(q-1) = -1, contradicting q ≠ 2!
    have hM0 : (M : ZMod q) ≠ 0 := fun h0 =>
      hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd M q).mp h0)
    have hsq0 : ((M ^ 2 + r ^ 2 : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hsum
    push_cast at hsq0
    have hr2 : (r : ZMod q) ^ 2 = -(M : ZMod q) ^ 2 := eq_neg_of_add_eq_zero_right hsq0
    have hr0 : (r : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hr2
      exact pow_ne_zero 2 hM0 (neg_eq_zero.mp hr2.symm)
    set k := q / 4
    have hq_eq : q - 1 = 2 * (2 * k + 1) := by
      have := Nat.div_add_mod q 4; lia
    have hpow_r : (r : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
    have hpow_M : (M : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hM0
    have hneg : (1 : ZMod q) = -1 := by
      calc (1 : ZMod q) = (r : ZMod q) ^ (2 * (2 * k + 1)) := by rw [← hq_eq, hpow_r]
      _ = ((r : ZMod q) ^ 2) ^ (2 * k + 1) := by rw [pow_mul]
      _ = (-(M : ZMod q) ^ 2) ^ (2 * k + 1) := by rw [hr2]
      _ = -(((M : ZMod q) ^ 2) ^ (2 * k + 1)) := by
            rw [neg_pow, show (-1 : ZMod q) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]; ring
      _ = -((M : ZMod q) ^ (q - 1)) := by rw [← pow_mul, ← hq_eq]
      _ = -1 := by rw [hpow_M]
    have h2z : ((2 : ℤ) : ZMod q) = 0 := by
      push_cast
      calc (2 : ZMod q) = 1 + 1 := by norm_num
      _ = 1 + (-1) := congrArg (1 + ·) hneg
      _ = 0 := by ring
    exact hnd2 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 q).mp h2z)

-- ============================================================================
-- Section 2: Cauchy–Schwarz Diminishing-Capacity Producer & Terminating Newton
-- ============================================================================

/-- 1D Cauchy–Schwarz in `ℚ`: `(∑_{i ∈ s} x_i)^2 ≤ |s| * ∑_{i ∈ s} x_i^2`. -/
theorem rat_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (x : ι → ℚ) :
    (∑ i ∈ s, x i) ^ 2 ≤ (s.card : ℚ) * ∑ i ∈ s, (x i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 =
      2 * ((s.card : ℚ) * (∑ i ∈ s, (x i) ^ 2) - (∑ i ∈ s, x i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 =
        (s.card : ℚ) * (x i) ^ 2 - 2 * x i * (∑ j ∈ s, x j) + ∑ j ∈ s, (x j) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (x i - x j) ^ 2 = (x i) ^ 2 - 2 * x i * x j + (x j) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [Finset.mul_sum]
    have hmid : ∑ i ∈ s, 2 * x i * (∑ j ∈ s, x j) = 2 * (∑ i ∈ s, x i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hmid, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **Universal Diminishing-Capacity Drop Bound in `ℚ^3` (Covers 1D Burau, 2D `Q_M`/`C_M`, & 3D `F_3`):**
    If an outer chord vector `W = ∑_{i ∈ s} w_i` in `ℚ^3` is subdivided by `k` interior points (`|s| = k + 1`),
    then `‖W‖^2 - ∑_{i ∈ s} ‖w_i‖^2 ≤ ‖W‖^2 * (k / (k + 1))`! -/
theorem diminishing_capacity_drop_le_3d {ι : Type*} (s : Finset ι) (x y z : ι → ℚ)
    (k : ℕ) (hcard : s.card = k + 1) :
    let outer : ℚ := (∑ i ∈ s, x i) ^ 2 + (∑ i ∈ s, y i) ^ 2 + (∑ i ∈ s, z i) ^ 2
    let inner : ℚ := ∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2 + (z i) ^ 2)
    outer - inner ≤ outer * ((k : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
  intro outer inner
  have hx := rat_sq_sum_le_card_mul_sum_sq s x
  have hy := rat_sq_sum_le_card_mul_sum_sq s y
  have hz := rat_sq_sum_le_card_mul_sum_sq s z
  have hsum : outer ≤ ((k + 1 : ℕ) : ℚ) * inner := by
    have hinner : inner = (∑ i ∈ s, (x i) ^ 2) + (∑ i ∈ s, (y i) ^ 2) + (∑ i ∈ s, (z i) ^ 2) := by
      dsimp [inner]; simp [Finset.sum_add_distrib]
    rw [hcard] at hx hy hz
    dsimp [outer]; rw [hinner]; linarith
  have hk1 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  have hdiv : outer / ((k + 1 : ℕ) : ℚ) ≤ inner := (div_le_iff₀ hk1).mpr (by linarith)
  have hident : outer - outer / ((k + 1 : ℕ) : ℚ) = outer * ((k : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hk1
    push_cast
    field_simp
    ring
  linarith

/-- **Diminishing-Capacity Surviving-Cardinality Witness Producer:**
    Summing across coarse gaps `j ∈ J` with energies `e j ≥ 0` and interior survivor counts `k j : ℕ`:
    if `0 < δ ≤ ∑ j ∈ J, e j * (k j / (k j + 1))`, then `1 ≤ ∑ j ∈ J, k j` (and if `e j ≤ e_max`,
    then `δ ≤ e_max * ∑ j ∈ J, k j`)! -/
theorem diminishing_capacity_cardinality_witness {ι : Type*} (J : Finset ι)
    (e : ι → ℚ) (k : ι → ℕ) (δ e_max : ℚ)
    (he_nn : ∀ j ∈ J, 0 ≤ e j)
    (he_le : ∀ j ∈ J, e j ≤ e_max)
    (hdrop : δ ≤ ∑ j ∈ J, e j * ((k j : ℚ) / ((k j + 1 : ℕ) : ℚ))) :
    (0 < δ → 1 ≤ ∑ j ∈ J, k j) ∧
    (0 ≤ e_max → δ ≤ e_max * ((∑ j ∈ J, k j : ℕ) : ℚ)) := by
  have hbound : ∑ j ∈ J, e j * ((k j : ℚ) / ((k j + 1 : ℕ) : ℚ)) ≤
      e_max * ((∑ j ∈ J, k j : ℕ) : ℚ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hk_le : (k j : ℚ) / ((k j + 1 : ℕ) : ℚ) ≤ (k j : ℚ) := by
      have hk1 : (1 : ℚ) ≤ ((k j + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos (k j)
      exact div_le_self (Nat.cast_nonneg _) hk1
    have h1 : e j * ((k j : ℚ) / ((k j + 1 : ℕ) : ℚ)) ≤ e j * (k j : ℚ) :=
      mul_le_mul_of_nonneg_left hk_le (he_nn j hj)
    have h2 : e j * (k j : ℚ) ≤ e_max * (k j : ℚ) :=
      mul_le_mul_of_nonneg_right (he_le j hj) (Nat.cast_nonneg _)
    exact le_trans h1 h2
  refine ⟨?_, fun _ => le_trans hdrop hbound⟩
  intro hpos
  by_contra hlt
  have hzero : ∑ j ∈ J, k j = 0 := by lia
  have hall0 : ∀ j ∈ J, k j = 0 := Finset.sum_eq_zero_iff.mp hzero
  have hsum0 : ∑ j ∈ J, e j * ((k j : ℚ) / ((k j + 1 : ℕ) : ℚ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [hall0 j hj]
  linarith

/-- Forward finite difference operator `(Δ f)(M) = f (M + 1) - f M` on `ℤ → ℤ`. -/
def fwdDiffInt (f : ℤ → ℤ) (M : ℤ) : ℤ :=
  f (M + 1) - f M

/-- **Terminating Newton Energy Evolution Between Membership Changes (`NSC-10`):**
    For fixed lower endpoints `a, b : ℤ` and moving midpoint `M`:
    1. Anchored boundary Burau gap `(M - a)^2` vanishes under `Δ³`;
    2. Interior Pythagorean semicircle chord `Q_M(M - b, M - a)` vanishes under `Δ³`;
    3. Anchored boundary Pythagorean chord `Q_M(0, M - a)` and `Q_M(M - a, M)` vanish under `Δ⁵`! -/
theorem terminating_newton_energy_evolution (a b M : ℤ) :
    fwdDiffInt^[3] (fun m => (m - a) ^ 2) M = 0 ∧
    fwdDiffInt^[3] (fun m => qmGapEnergy m (m - b) (m - a)) M = 0 ∧
    fwdDiffInt^[5] (fun m => qmGapEnergy m 0 (m - a)) M = 0 ∧
    fwdDiffInt^[5] (fun m => qmGapEnergy m (m - a) m) M = 0 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fwdDiffInt, qmGapEnergy]
  refine ⟨by ring, by ring, by ring, by ring⟩

-- ============================================================================
-- Section 3: Canonical Dual-Gear 4-Step Anchor/Lucas & Tandem 4-Point Exclusion
-- ============================================================================

/-- Linear Fibonacci gear sequence `X_n = p_0 + A * F_n ∈ ℤ`. -/
def linearFibGearInt (p0 A : ℤ) (n : ℕ) : ℤ :=
  p0 + A * (fibExec n : ℤ)

/-- Square Fibonacci gear sequence `Y_n = p_0 + A * F_n^2 ∈ ℤ`. -/
def squareFibGearInt (p0 A : ℤ) (n : ℕ) : ℤ :=
  p0 + A * (fibExec n : ℤ) ^ 2

/-- **Unconditional Dual-Gear 4-Step Anchor/Lucas Restriction (`MK2` + Canonical `#045`/`#051`):**
    If prime `q ≥ 5`, `q ∤ A`, `e ≥ 1`, and `q^e ∣ Y_n` and `q^e ∣ Y_{n+4}`, then
    `q^e ∣ (p_0 + (-1)^n * A)` (anchor test) OR `q^e ∣ (5 * p_0 - 9 * (-1)^n * A)` (Lucas test)! -/
theorem dual_gear_four_step_anchor_or_lucas {q e n : ℕ} {p0 A : ℤ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hndA : ¬ (q : ℤ) ∣ A)
    (hYn : ((q ^ e : ℕ) : ℤ) ∣ squareFibGearInt p0 A n)
    (hYn4 : ((q ^ e : ℕ) : ℤ) ∣ squareFibGearInt p0 A (n + 4)) :
    ((q ^ e : ℕ) : ℤ) ∣ (p0 + (-1 : ℤ) ^ n * A) ∨
    ((q ^ e : ℕ) : ℤ) ∣ (5 * p0 - 9 * (-1 : ℤ) ^ n * A) := by
  set a : ℤ := (fibExec n : ℤ)
  set b : ℤ := (fibExec (n + 1) : ℤ)
  set eps : ℤ := (-1 : ℤ) ^ n
  have hcass : b ^ 2 - a * b - a ^ 2 = eps := by
    have hc := fibExec_cassini_int n
    have hf2 : (fibExec (n + 2) : ℤ) = a + b := by
      have : fibExec (n + 2) = fibExec n + fibExec (n + 1) := rfl
      dsimp [a, b]; exact_mod_cast this
    rw [hf2] at hc
    have : (-1 : ℤ) ^ (n + 1) = -eps := by dsimp [eps]; rw [pow_succ]; ring
    linarith
  have hdiff4 : squareFibGearInt p0 A (n + 4) - squareFibGearInt p0 A n =
      A * (3 * (a + b) * (a + 3 * b)) := by
    unfold squareFibGearInt
    have hf2 : fibExec (n + 2) = fibExec n + fibExec (n + 1) := rfl
    have hf3 : fibExec (n + 3) = fibExec (n + 1) + fibExec (n + 2) := rfl
    have hf4 : fibExec (n + 4) = fibExec (n + 2) + fibExec (n + 3) := rfl
    have h4Z : (fibExec (n + 4) : ℤ) = 2 * a + 3 * b := by
      rw [hf4, hf3, hf2]; push_cast; ring
    rw [h4Z]; ring
  have hdvd_diff : ((q ^ e : ℕ) : ℤ) ∣ A * (3 * (a + b) * (a + 3 * b)) := by
    rw [← hdiff4]; exact dvd_sub hYn4 hYn
  have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hcopA : IsCoprime ((q ^ e : ℕ) : ℤ) A := by
    have h1 : IsCoprime (q : ℤ) A :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).coprime_iff_not_dvd.mpr hndA
    simpa [Nat.cast_pow] using IsCoprime.pow_left h1
  have hdvd3 : ((q ^ e : ℕ) : ℤ) ∣ 3 * ((a + b) * (a + 3 * b)) := by
    have := hcopA.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hdvd_diff)
    simpa [mul_assoc] using this
  have hnd3 : ¬ (q : ℤ) ∣ 3 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (Int.ofNat_dvd.mp h); lia
  have hcop3 : IsCoprime ((q ^ e : ℕ) : ℤ) 3 := by
    have h1 : IsCoprime (q : ℤ) 3 :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).coprime_iff_not_dvd.mpr hnd3
    simpa [Nat.cast_pow] using IsCoprime.pow_left h1
  have hdvd_prod : ((q ^ e : ℕ) : ℤ) ∣ (a + b) * (a + 3 * b) := hcop3.dvd_of_dvd_mul_left hdvd3
  -- q cannot divide BOTH (a + b) and (a + 3*b), because gcd(a, b) = 1 and q ≥ 5!
  have hnot_both : ¬ ((q : ℤ) ∣ (a + b) ∧ (q : ℤ) ∣ (a + 3 * b)) := by
    rintro ⟨h1, h2⟩
    have h2b : (q : ℤ) ∣ 2 * b := by
      have : 2 * b = (a + 3 * b) - (a + b) := by ring
      rw [this]; exact dvd_sub h2 h1
    have h2a : (q : ℤ) ∣ 2 * a := by
      have : 2 * a = 3 * (a + b) - (a + 3 * b) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 3) h2
    have hnd2 : ¬ (q : ℤ) ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by norm_num) (Int.ofNat_dvd.mp h); lia
    have hqa : (q : ℤ) ∣ a := (hprimeZ.dvd_or_dvd h2a).resolve_left hnd2
    have hqb : (q : ℤ) ∣ b := (hprimeZ.dvd_or_dvd h2b).resolve_left hnd2
    have hqaN : q ∣ fibExec n := Int.ofNat_dvd.mp hqa
    have hqbN : q ∣ fibExec (n + 1) := Int.ofNat_dvd.mp hqb
    have h1_dvd : q ∣ Nat.gcd (fibExec n) (fibExec (n + 1)) := Nat.dvd_gcd hqaN hqbN
    rw [(fibExec_coprime_succ n).gcd_eq_one] at h1_dvd
    have := Nat.le_of_dvd Nat.zero_lt_one h1_dvd; lia
  -- Split: full prime power q^e divides either (a + b) or (a + 3*b)
  have hsplit : ((q ^ e : ℕ) : ℤ) ∣ (a + b) ∨ ((q ^ e : ℕ) : ℤ) ∣ (a + 3 * b) := by
    by_cases h1 : (q : ℤ) ∣ (a + b)
    · left
      have hnd2 : ¬ (q : ℤ) ∣ (a + 3 * b) := fun h2 => hnot_both ⟨h1, h2⟩
      have hcop : IsCoprime ((q ^ e : ℕ) : ℤ) (a + 3 * b) := by
        have hc : IsCoprime (q : ℤ) (a + 3 * b) :=
          (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).coprime_iff_not_dvd.mpr hnd2
        simpa [Nat.cast_pow] using IsCoprime.pow_left hc
      exact hcop.dvd_of_dvd_mul_right hdvd_prod
    · right
      have hcop : IsCoprime ((q ^ e : ℕ) : ℤ) (a + b) := by
        have hc : IsCoprime (q : ℤ) (a + b) :=
          (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).coprime_iff_not_dvd.mpr h1
        simpa [Nat.cast_pow] using IsCoprime.pow_left hc
      exact hcop.dvd_of_dvd_mul_left hdvd_prod
  rcases hsplit with hab | ha3b
  · left
    have hfac : a ^ 2 - eps = (a + b) * (2 * a - b) := by rw [← hcass]; ring
    have hid : p0 + eps * A = squareFibGearInt p0 A n - A * ((a + b) * (2 * a - b)) := by
      unfold squareFibGearInt; rw [← hfac]; ring
    rw [hid]
    exact dvd_sub hYn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hab _) A)
  · right
    have hfac : 5 * a ^ 2 + 9 * eps = (3 * b - 4 * a) * (a + 3 * b) := by rw [← hcass]; ring
    have hid : 5 * p0 - 9 * eps * A = 5 * squareFibGearInt p0 A n - A * ((3 * b - 4 * a) * (a + 3 * b)) := by
      unfold squareFibGearInt; rw [← hfac]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hYn 5) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ha3b _) A)

/-- **Unconditional Tandem 4-Point Exclusion (`MK2`):**
    If prime `q ≥ 5`, `q ∤ A`, `e ≥ 1`, and `q^e` divides ALL FOUR positions `(X_n, Y_n, X_{n+4}, Y_{n+4})`,
    then NECESSARILY `q = 7`, `e = 1`, and `Even n`! (Hence ZERO external primes when `7 ∣ A`.) -/
theorem dual_gear_tandem_four_point_exclusion {q e n : ℕ} {p0 A : ℤ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (he : 1 ≤ e) (hndA : ¬ (q : ℤ) ∣ A)
    (hXn : ((q ^ e : ℕ) : ℤ) ∣ linearFibGearInt p0 A n)
    (hXn4 : ((q ^ e : ℕ) : ℤ) ∣ linearFibGearInt p0 A (n + 4))
    (hYn : ((q ^ e : ℕ) : ℤ) ∣ squareFibGearInt p0 A n) :
    q = 7 ∧ e = 1 ∧ Even n := by
  set a : ℤ := (fibExec n : ℤ)
  set b : ℤ := (fibExec (n + 1) : ℤ)
  set eps : ℤ := (-1 : ℤ) ^ n
  have hcass : b ^ 2 - a * b - a ^ 2 = eps := by
    have hc := fibExec_cassini_int n
    have hf2 : (fibExec (n + 2) : ℤ) = a + b := by
      have : fibExec (n + 2) = fibExec n + fibExec (n + 1) := rfl
      dsimp [a, b]; exact_mod_cast this
    rw [hf2] at hc
    have : (-1 : ℤ) ^ (n + 1) = -eps := by dsimp [eps]; rw [pow_succ]; ring
    linarith
  have hcopA : IsCoprime ((q ^ e : ℕ) : ℤ) A := by
    have h1 : IsCoprime (q : ℤ) A :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).coprime_iff_not_dvd.mpr hndA
    simpa [Nat.cast_pow] using IsCoprime.pow_left h1
  have ha3b : ((q ^ e : ℕ) : ℤ) ∣ (a + 3 * b) := by
    have hdx : linearFibGearInt p0 A (n + 4) - linearFibGearInt p0 A n = A * (a + 3 * b) := by
      unfold linearFibGearInt
      have hf2 : fibExec (n + 2) = fibExec n + fibExec (n + 1) := rfl
      have hf3 : fibExec (n + 3) = fibExec (n + 1) + fibExec (n + 2) := rfl
      have hf4 : fibExec (n + 4) = fibExec (n + 2) + fibExec (n + 3) := rfl
      have h4Z : (fibExec (n + 4) : ℤ) = 2 * a + 3 * b := by rw [hf4, hf3, hf2]; push_cast; ring
      rw [h4Z]; ring
    exact hcopA.dvd_of_dvd_mul_left (hdx ▸ dvd_sub hXn4 hXn)
  have ha_sq_sub : ((q ^ e : ℕ) : ℤ) ∣ a * (a - 1) := by
    have hdy : squareFibGearInt p0 A n - linearFibGearInt p0 A n = A * (a * (a - 1)) := by
      unfold squareFibGearInt linearFibGearInt; ring
    exact hcopA.dvd_of_dvd_mul_left (hdy ▸ dvd_sub hYn hXn)
  -- q cannot divide a (else q | 3b ⇒ q | b, contradicting gcd(a, b) = 1!)
  have hnda : ¬ (q : ℤ) ∣ a := by
    intro hqa
    have hq_qe : (q : ℤ) ∣ ((q ^ e : ℕ) : ℤ) := by
      rw [Nat.cast_pow]; exact dvd_pow_self _ (by lia)
    have hq3b : (q : ℤ) ∣ 3 * b := by
      have : 3 * b = (a + 3 * b) - a := by ring
      rw [this]; exact dvd_sub (dvd_trans hq_qe ha3b) hqa
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hnd3 : ¬ (q : ℤ) ∣ 3 := fun h => by
      have := Nat.le_of_dvd (by norm_num) (Int.ofNat_dvd.mp h); lia
    have hqb : (q : ℤ) ∣ b := (hprimeZ.dvd_or_dvd hq3b).resolve_left hnd3
    have hd1 : q ∣ Nat.gcd (fibExec n) (fibExec (n + 1)) :=
      Nat.dvd_gcd (Int.ofNat_dvd.mp hqa) (Int.ofNat_dvd.mp hqb)
    rw [(fibExec_coprime_succ n).gcd_eq_one] at hd1
    have := Nat.le_of_dvd Nat.zero_lt_one hd1; lia
  have ha1 : ((q ^ e : ℕ) : ℤ) ∣ (a - 1) := by
    have hcop : IsCoprime ((q ^ e : ℕ) : ℤ) a := by
      have hc : IsCoprime (q : ℤ) a :=
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).coprime_iff_not_dvd.mpr hnda
      simpa [Nat.cast_pow] using IsCoprime.pow_left hc
    exact hcop.dvd_of_dvd_mul_left ha_sq_sub
  -- Combine q^e ∣ (5*a^2 + 9*eps) and q^e ∣ (a - 1) ⇒ q^e ∣ (5 + 9*eps)!
  have h59 : ((q ^ e : ℕ) : ℤ) ∣ (5 + 9 * eps) := by
    have h1 : ((q ^ e : ℕ) : ℤ) ∣ (5 * a ^ 2 + 9 * eps) := by
      have : 5 * a ^ 2 + 9 * eps = (3 * b - 4 * a) * (a + 3 * b) := by rw [← hcass]; ring
      rw [this]; exact dvd_mul_of_dvd_right ha3b _
    have h2 : ((q ^ e : ℕ) : ℤ) ∣ (5 * (a - 1) * (a + 1)) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha1 5) _
    have : 5 + 9 * eps = (5 * a ^ 2 + 9 * eps) - 5 * (a - 1) * (a + 1) := by ring
    rw [this]; exact dvd_sub h1 h2
  rcases Nat.even_or_odd n with heven | ⟨m, rfl⟩
  · have heps1 : eps = 1 := by
      rcases heven with ⟨k, rfl⟩
      dsimp [eps]; rw [show k + k = 2 * k by ring, pow_mul]; norm_num
    rw [heps1] at h59
    have hd14 : q ^ e ∣ 14 := Int.ofNat_dvd.mp (by simpa using h59)
    have hle14 : q ^ e ≤ 14 := Nat.le_of_dvd (by norm_num) hd14
    have hq_dvd14 : q ∣ 14 := dvd_trans (dvd_pow_self q (by lia)) hd14
    have hq_le14 : q ≤ 14 := Nat.le_of_dvd (by norm_num) hq_dvd14
    have hq7 : q = 7 := by
      rcases hq.dvd_mul.mp (show q ∣ 2 * 7 from hq_dvd14) with h2 | ⟨k, hk⟩
      · have := Nat.le_of_dvd (by norm_num) h2; lia
      · rcases k with _ | _ | k' <;> nlinarith
    subst hq7
    have he1 : e = 1 := by
      by_contra hne
      have hge2 : 2 ≤ e := by lia
      have : 49 ≤ 7 ^ e := by
        calc 49 = 7 ^ 2 := by norm_num
        _ ≤ 7 ^ e := Nat.pow_le_pow_right (by norm_num) hge2
      lia
    exact ⟨rfl, he1, heven⟩
  · have hepsm1 : eps = -1 := by dsimp [eps]; rw [pow_succ, pow_mul]; norm_num
    rw [hepsm1] at h59
    have hd4 : ((q ^ e : ℕ) : ℤ) ∣ 4 := by
      have : (4 : ℤ) = -(5 + 9 * (-1)) := by norm_num
      rw [this]; exact dvd_neg.mpr h59
    have hle4 : q ^ e ≤ 4 := Nat.le_of_dvd (by norm_num) (Int.ofNat_dvd.mp hd4)
    have hq_le : q ≤ q ^ e := Nat.le_self_pow (by lia) q
    lia

-- ============================================================================
-- Section 4: Pure-`ℤ` Laguerre–Samuelson 2nd- & 4th-Moment Positivity Floors
-- ============================================================================

/-- **Pure-`ℤ` Laguerre–Samuelson 2nd-Moment Inequality (`NSC-2`, `NSC-7b`):**
    For any `s : Finset ι` (`L = s.card`), `f : ι → ℤ`, `S = ∑ i ∈ s, f i`, `Q = ∑ i ∈ s, (f i)^2`,
    EVERY element `t ∈ s` obeys `(L * f t - S)^2 ≤ (L - 1) * (L * Q - S^2)`! -/
theorem laguerre_samuelson_second_moment_int {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℤ) {t : ι} (ht : t ∈ s) :
    let L : ℤ := (s.card : ℤ)
    let S : ℤ := ∑ i ∈ s, f i
    let Q : ℤ := ∑ i ∈ s, (f i) ^ 2
    (L * f t - S) ^ 2 ≤ (L - 1) * (L * Q - S ^ 2) := by
  intro L S Q
  set u : ι → ℤ := fun i => L * f i - S
  set s' := s.erase t
  have hsum_u : ∑ i ∈ s, u i = 0 := by
    dsimp [u]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    dsimp [L, S]; ring
  have hsum_erase : ∑ i ∈ s', u i = -u t := by
    have hadd := Finset.add_sum_erase s u ht
    linarith
  have hsq_sum_erase : (∑ i ∈ s', u i) ^ 2 ≤ (s'.card : ℤ) * ∑ i ∈ s', (u i) ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ s', ∑ j ∈ s', (u i - u j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ i ∈ s', ∑ j ∈ s', (u i - u j) ^ 2 =
        2 * ((s'.card : ℤ) * (∑ i ∈ s', (u i) ^ 2) - (∑ i ∈ s', u i) ^ 2) := by
      have h1 : ∀ i ∈ s', ∑ j ∈ s', (u i - u j) ^ 2 =
          (s'.card : ℤ) * (u i) ^ 2 - 2 * u i * (∑ j ∈ s', u j) + ∑ j ∈ s', (u j) ^ 2 := by
        intro i _
        have hs : ∀ j ∈ s', (u i - u j) ^ 2 = (u i) ^ 2 - 2 * u i * u j + (u j) ^ 2 := fun j _ => by ring
        rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp [Finset.mul_sum]
      have hmid : ∑ i ∈ s', 2 * u i * (∑ j ∈ s', u j) = 2 * (∑ i ∈ s', u i) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hmid, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hcard_erase : (s'.card : ℤ) = L - 1 := by
    have h1 : s'.card + 1 = s.card := Finset.card_erase_add_one ht
    dsimp [L]; exact_mod_cast (by lia : (s'.card : ℤ) = (s.card : ℤ) - 1)
  have hsum_u2 : ∑ i ∈ s, (u i) ^ 2 = L * (L * Q - S ^ 2) := by
    have h1 : ∀ i ∈ s, (u i) ^ 2 = L ^ 2 * (f i) ^ 2 - 2 * L * S * f i + S ^ 2 := fun i _ => by
      dsimp [u]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    dsimp [L, S, Q]; ring
  have hsq_erase : ∑ i ∈ s', (u i) ^ 2 = ∑ i ∈ s, (u i) ^ 2 - (u t) ^ 2 := by
    have := Finset.add_sum_erase s (fun i => (u i) ^ 2) ht
    linarith
  rw [hsum_erase, hcard_erase, hsq_erase, hsum_u2] at hsq_sum_erase
  have hL_pos : (0 : ℤ) < L := by
    dsimp [L]; exact_mod_cast Finset.card_pos.mpr ⟨t, ht⟩
  have hmul : L * (u t) ^ 2 ≤ L * ((L - 1) * (L * Q - S ^ 2)) := by nlinarith
  exact le_of_mul_le_mul_left hmul hL_pos

/-- **Pure-`ℤ` Laguerre–Samuelson 2nd-Moment Positivity Floor (`ls2 > 0 ⇒ ∀ t ∈ s, 1 ≤ f t`):** -/
theorem laguerre_samuelson_all_pos_of_second_moment {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℤ)
    (hS_pos : 0 < ∑ i ∈ s, f i)
    (hvar : ((s.card : ℤ) - 1) * ((s.card : ℤ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) <
      (∑ i ∈ s, f i) ^ 2) :
    ∀ t ∈ s, 1 ≤ f t := by
  intro t ht
  have hls := laguerre_samuelson_second_moment_int s f ht
  have hlt : ((s.card : ℤ) * f t - ∑ i ∈ s, f i) ^ 2 < (∑ i ∈ s, f i) ^ 2 := lt_of_le_of_lt hls hvar
  have hL_pos : (0 : ℤ) < (s.card : ℤ) := by exact_mod_cast Finset.card_pos.mpr ⟨t, ht⟩
  have hLf_pos : 0 < (s.card : ℤ) * f t := by nlinarith
  have hf_pos : 0 < f t := pos_of_mul_pos_right hLf_pos (le_of_lt hL_pos)
  lia

/-- **Pure-`ℤ` 4th-Moment Positivity Floor (`m4 > 0 ⇒ ∀ t ∈ s, 1 ≤ f t`, `NSC-2`, `NSC-7b`):**
    If `0 < S` and `∑_{i ∈ s} (L * f i - S)^4 < S^4`, then `1 ≤ f t` for EVERY `t ∈ s`! -/
theorem all_pos_of_fourth_moment_lt_sum_pow4 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℤ)
    (hS_pos : 0 < ∑ i ∈ s, f i)
    (hm4 : ∑ i ∈ s, ((s.card : ℤ) * f i - ∑ j ∈ s, f j) ^ 4 < (∑ i ∈ s, f i) ^ 4) :
    ∀ t ∈ s, 1 ≤ f t := by
  intro t ht
  set L : ℤ := (s.card : ℤ)
  set S : ℤ := ∑ i ∈ s, f i
  have hsingle : (L * f t - S) ^ 4 ≤ ∑ i ∈ s, (L * f i - S) ^ 4 :=
    Finset.single_le_sum (f := fun i => (L * f i - S) ^ 4) (fun i _ => by positivity) ht
  have hlt : (L * f t - S) ^ 4 < S ^ 4 := lt_of_le_of_lt hsingle hm4
  have hsq_lt : (L * f t - S) ^ 2 < S ^ 2 := by
    by_contra hge
    have h1 : S ^ 2 ≤ (L * f t - S) ^ 2 := le_of_not_gt hge
    have h2 : (S ^ 2) ^ 2 ≤ ((L * f t - S) ^ 2) ^ 2 := by nlinarith [sq_nonneg S]
    have : S ^ 4 ≤ (L * f t - S) ^ 4 := by linarith [show (S ^ 2) ^ 2 = S ^ 4 by ring,
      show ((L * f t - S) ^ 2) ^ 2 = (L * f t - S) ^ 4 by ring]
    lia
  have hL_pos : (0 : ℤ) < L := by dsimp [L]; exact_mod_cast Finset.card_pos.mpr ⟨t, ht⟩
  have hLf_pos : 0 < L * f t := by nlinarith
  have hf_pos : 0 < f t := pos_of_mul_pos_right hLf_pos (le_of_lt hL_pos)
  lia

#print axioms qm_and_f3_insertion_drop_ge
#print axioms cm_ptolemy_insertion_drop_eq_and_nonneg
#print axioms ptolemy_modular_gaussian_poles_and_inert_denom
#print axioms rat_sq_sum_le_card_mul_sum_sq
#print axioms diminishing_capacity_drop_le_3d
#print axioms diminishing_capacity_cardinality_witness
#print axioms terminating_newton_energy_evolution
#print axioms dual_gear_four_step_anchor_or_lucas
#print axioms dual_gear_tandem_four_point_exclusion
#print axioms laguerre_samuelson_second_moment_int
#print axioms laguerre_samuelson_all_pos_of_second_moment
#print axioms all_pos_of_fourth_moment_lt_sum_pow4

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PtolemyPythagorasEnergyPincerAndMomentFloor
