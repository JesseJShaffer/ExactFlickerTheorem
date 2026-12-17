import Goldbach.Research.LegendreFirstOwner.OuroborosReciprocalCollisionIdentity
import Goldbach.Research.LegendreFirstOwner.ReciprocalDyadicYTrimOpen

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b b₁ b₂ P P₁ P₂ x g D a b_y m : ℕ}

/-!
# Generalized `bSafeGen` Zero-`gcd` Lattice-Annulus Primitivity & Upgraded Single-Chart Walls (`v3.67`)

Pure-discrete (`ℕ` / `ℤ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens)
formalization of the two structural discoveries from `NeonRoadABProbeLab_v367`:

1. **Generalized `bSafeGen` & Zero-`gcd` Lattice-Annulus Primitivity (Astra's Point 5):**
   Defining `bSafeGen N b = Nat.sqrt ((N * N + 2 * N) / (b + 1))` (with `bSafeGen N (Nat.sqrt N) = bSafe N`),
   every `b`-rough shell address `x ∈ shellSet N` contains zero perfect squares (`#143`), so any prime `g`
   with `g ^ 2 ∣ x` satisfies `b < g ∧ g ≤ bSafeGen N b`. Consequently:
   - `#024` `1 < x2AbsorberAmp x ↔ ∃ g, g.Prime ∧ b < g ∧ g ≤ bSafeGen N b ∧ g ^ 2 ∣ x` (zero factorization
     above `bSafeGen N b`!).
   - For any lattice point `x = a^2 + D * b_y^2 ∈ shellSet N` with `isZRough b x`:
     `Nat.Coprime a b_y ↔ ∀ g, g.Prime → b < g → g ≤ bSafeGen N b → ¬ (g ∣ a ∧ g ∣ b_y)` —
     certifying primitive chart multiplicity `r(x)` with **zero `gcd`** and **zero prime queries above `bSafeGen N b`**!
2. **Upgraded Single-Chart Prime-Free Walls (`251.96 / 259.63` at `ρ₀ = 36/100` & `161.97 / 166.91` at `ρ₀ = 56/100`):**
   Specializes `ReciprocalDyadicYTrimOpen`'s parametric single-chart walls to:
   - `ρ₀ = 36 / 100` (`√N` cutoff, empirically `≤ 0.355` across `[30, 2M]`): raises the single-chart prime-free
     wall from `174.4` to **`251.96`** (`259.63` for `M ≥ 100`, **`5.14×`** the original `49.024` wall).
   - `ρ₀ = 56 / 100` (`icbrtNat N` cutoff, empirically `≤ 0.5445` across `[30, 2M]`): locks concrete
     cube-root walls **`161.97`** (`all M ≥ 1`) and **`166.91`** (`M ≥ 100`).
   Also proves `heightRate` monotonicity across cutoffs and `2 * yTrimOpenPairs2x 4 m < flatOpenPairs2x 4 m` (`m ≥ 6`).
-/

-- ============================================================================
-- Section 1: Generalized `bSafeGen` & Open-Shell Square-Divisor Ceiling
-- ============================================================================

/-- Generalized pure-`ℕ` safe upper bound on square prime divisors `g^2 ∣ x` inside `(N^2, N^2 + 2N]`
for any `b`-rough shell address `x`. Coincides definitionally with Astra's `bSafe N` at `b = Nat.sqrt N`. -/
def bSafeGen (N b : ℕ) : ℕ :=
  Nat.sqrt ((N * N + 2 * N) / (b + 1))

/-- At `b = Nat.sqrt N`, `bSafeGen N (Nat.sqrt N)` is definitionally equal to `bSafe N`. -/
theorem bSafeGen_sqrt_eq_bSafe (N : ℕ) : bSafeGen N (Nat.sqrt N) = bSafe N := rfl

/-- Monotonicity: raising the rough screen depth `b₁ ≤ b₂` shrinks `bSafeGen N b₂ ≤ bSafeGen N b₁`. -/
theorem bSafeGen_anti (N : ℕ) (h : b₁ ≤ b₂) : bSafeGen N b₂ ≤ bSafeGen N b₁ :=
  Nat.sqrt_le_sqrt (Nat.div_le_div_left (Nat.add_le_add_right h 1) (Nat.succ_pos b₁))

/-- **Universal Pure-`ℕ` `bSafeGen` Exclusion Inequality:**
for EVERY `N b : ℕ`, `N^2 + 2N < (b + 1) * (bSafeGen N b + 1)^2`. -/
theorem bSafeGen_product_gt_shell_upper (N b : ℕ) :
    N * N + 2 * N < (b + 1) * (bSafeGen N b + 1) ^ 2 := by
  let q := (N * N + 2 * N) / (b + 1)
  have hlt_sq : q < (bSafeGen N b + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt q
  have hq_le : q + 1 ≤ (bSafeGen N b + 1) ^ 2 := hlt_sq
  have hdiv : N * N + 2 * N < (b + 1) * (q + 1) := by
    have hrem : (N * N + 2 * N) % (b + 1) < b + 1 := Nat.mod_lt _ (Nat.succ_pos b)
    have hdm : (b + 1) * q + (N * N + 2 * N) % (b + 1) = N * N + 2 * N :=
      Nat.div_add_mod (N * N + 2 * N) (b + 1)
    nlinarith
  exact hdiv.trans_le (Nat.mul_le_mul_left (b + 1) hq_le)

/-- **Open Legendre Shell Contains Zero Perfect Squares (`#143`):**
no `x ∈ shellSet N = (N^2, N^2 + 2N]` can equal `g^2` for any `g : ℕ`. -/
theorem shellSet_no_perfect_square (hx : x ∈ shellSet N) (g : ℕ) : x ≠ g ^ 2 := by
  intro heq
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx
  rw [heq, sq] at hlo hhi
  have hgt : N < g := by
    by_contra hle
    have hgN : g ≤ N := Nat.le_of_not_gt hle
    have hmul : g * g ≤ N * N := Nat.mul_le_mul hgN hgN
    linarith
  have hN1 : N + 1 ≤ g := hgt
  have hsq : (N + 1) * (N + 1) ≤ g * g := Nat.mul_le_mul hN1 hN1
  linarith

/-- **Core Open-Shell Square-Divisor Bound:**
if `x ∈ shellSet N` is `b`-rough and `g` is a prime with `g^2 ∣ x`, then `b < g` AND `g ≤ bSafeGen N b`! -/
theorem rough_shell_square_divisor_bounds (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hg : g.Prime) (hdvd : g ^ 2 ∣ x) :
    b < g ∧ g ≤ bSafeGen N b := by
  have hg_dvd_x : g ∣ x := dvd_trans (dvd_pow_self g (by norm_num)) hdvd
  have hbg : b < g := above_bank_iff.mp hr g hg hg_dvd_x
  obtain ⟨v, hv⟩ := hdvd
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx
  have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hlo
  have hv_pos : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ hx_pos)
  have hv_ne_one : v ≠ 1 := by
    intro hv1
    rw [hv1, mul_one] at hv
    exact shellSet_no_perfect_square hx g hv
  have hv_gt_one : 1 < v := lt_of_le_of_ne hv_pos (Ne.symm hv_ne_one)
  have hm_prime : v.minFac.Prime := Nat.minFac_prime hv_gt_one.ne'
  have hm_dvd_x : v.minFac ∣ x := by
    rw [hv]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd v) (g ^ 2)
  have hbm : b < v.minFac := above_bank_iff.mp hr v.minFac hm_prime hm_dvd_x
  have hmv : v.minFac ≤ v := Nat.minFac_le hv_pos
  have hbv : b + 1 ≤ v := hbm.trans_le hmv
  have hprod_le : (b + 1) * g ^ 2 ≤ N * N + 2 * N := by
    have h1 : (b + 1) * g ^ 2 ≤ v * g ^ 2 := Nat.mul_le_mul_right (g ^ 2) hbv
    rw [Nat.mul_comm v (g ^ 2), ← hv] at h1
    exact h1.trans hhi
  have hstrict : (b + 1) * g ^ 2 < (b + 1) * (bSafeGen N b + 1) ^ 2 :=
    lt_of_le_of_lt hprod_le (bSafeGen_product_gt_shell_upper N b)
  have hsq_lt : g ^ 2 < (bSafeGen N b + 1) ^ 2 :=
    Nat.lt_of_mul_lt_mul_left hstrict
  have hg_lt : g < bSafeGen N b + 1 := by
    by_contra hge
    have hle : bSafeGen N b + 1 ≤ g := Nat.le_of_not_gt hge
    have hpow := Nat.pow_le_pow_left hle 2
    linarith
  exact ⟨hbg, Nat.le_of_lt_succ hg_lt⟩

-- ============================================================================
-- Section 2: Zero-Factorization `#024` Square-Absorber & Lattice-Annulus Primitivity
-- ============================================================================

/-- **Bounded Squarefree Equivalence on Open Shells:**
a `b`-rough shell address `x ∈ shellSet N` is squarefree iff NO prime `g ∈ (b, bSafeGen N b]`
satisfies `g^2 ∣ x` (zero prime checks above `bSafeGen N b`!). -/
theorem rough_shell_squarefree_iff_bSafeGen (hx : x ∈ shellSet N) (hr : isZRough b x) :
    Squarefree x ↔ ∀ g : ℕ, g.Prime → b < g → g ≤ bSafeGen N b → ¬ (g ^ 2 ∣ x) := by
  constructor
  · intro hsqf g hg _ _ hdvd
    have hu : IsUnit g := hsqf g (by rwa [← sq])
    exact hg.ne_one (Nat.isUnit_iff.mp hu)
  · intro hno d hd
    by_contra hnu
    have hd_ne_zero : d ≠ 0 := by
      intro hd0
      rw [hd0, zero_mul] at hd
      obtain ⟨hlo, _⟩ := mem_Ioc.mp hx
      have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hx0 : x = 0 := zero_dvd_iff.mp hd
      linarith
    have hd_ne_one : d ≠ 1 := fun hd1 => hnu (hd1 ▸ isUnit_one)
    have hp_prime : d.minFac.Prime := Nat.minFac_prime hd_ne_one
    have hp_sq_dvd : d.minFac ^ 2 ∣ x := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul (Nat.minFac_dvd d) (Nat.minFac_dvd d)) hd
    obtain ⟨hbg, hgb⟩ := rough_shell_square_divisor_bounds hx hr hp_prime hp_sq_dvd
    exact hno d.minFac hp_prime hbg hgb hp_sq_dvd

/-- **Zero-Factorization `#024` `x2AbsorberAmp` Equivalence:**
on any `b`-rough shell address `x ∈ shellSet N`, `1 < x2AbsorberAmp x` holds iff SOME prime
`g ∈ (b, bSafeGen N b]` satisfies `g^2 ∣ x`! -/
theorem rough_shell_x2AbsorberAmp_gt_one_iff_bSafeGen (hx : x ∈ shellSet N) (hr : isZRough b x) :
    1 < x2AbsorberAmp x ↔ ∃ g : ℕ, g.Prime ∧ b < g ∧ g ≤ bSafeGen N b ∧ g ^ 2 ∣ x := by
  obtain ⟨hlo, _⟩ := mem_Ioc.mp hx
  have hx1 : 1 ≤ x := Nat.one_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlo)
  have hrec := x2Absorber_reconstruct_and_squarefree_iff hx1
  have hamp_pos : 0 < x2AbsorberAmp x := by
    by_contra h0
    have ha0 : x2AbsorberAmp x = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
    have hmul := hrec.1
    rw [ha0, mul_zero, mul_zero] at hmul
    linarith
  have hlt_iff_nsqf : 1 < x2AbsorberAmp x ↔ ¬ Squarefree x := by
    rw [← hrec.2.2]
    constructor
    · intro hgt heq; linarith
    · intro hne; exact lt_of_le_of_ne hamp_pos (Ne.symm hne)
  rw [hlt_iff_nsqf, rough_shell_squarefree_iff_bSafeGen hx hr]
  push Not
  rfl

/-- **HEADLINE — Zero-`gcd` Thin-Annulus Primitivity Theorem (Discharges Astra's Point 5):**
for EVERY form parameter `D : ℕ` and lattice point `(a, b_y)` in the `b`-rough thin annulus
`a^2 + D * b_y^2 ∈ shellSet N`, `Nat.Coprime a b_y` holds iff NO prime `g ∈ (b, bSafeGen N b]`
divides both `a` and `b_y`! -/
theorem annulus_coprime_iff_bSafeGen_pulses
    (hx : a ^ 2 + D * b_y ^ 2 ∈ shellSet N) (hr : isZRough b (a ^ 2 + D * b_y ^ 2)) :
    Nat.Coprime a b_y ↔ ∀ g : ℕ, g.Prime → b < g → g ≤ bSafeGen N b → ¬ (g ∣ a ∧ g ∣ b_y) := by
  constructor
  · intro hcop g hg _ _ ⟨hga, hgb⟩
    have hgd : g ∣ Nat.gcd a b_y := Nat.dvd_gcd hga hgb
    rw [hcop.gcd_eq_one] at hgd
    exact hg.not_dvd_one hgd
  · intro hno
    by_contra hncop
    have hg_ne_one : Nat.gcd a b_y ≠ 1 := hncop
    have hp : (Nat.gcd a b_y).minFac.Prime := Nat.minFac_prime hg_ne_one
    have hpa : (Nat.gcd a b_y).minFac ∣ a :=
      dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a b_y)
    have hpb : (Nat.gcd a b_y).minFac ∣ b_y :=
      dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a b_y)
    have hp2_a : (Nat.gcd a b_y).minFac ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd hpa 2
    have hp2_b : (Nat.gcd a b_y).minFac ^ 2 ∣ D * b_y ^ 2 :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpb 2) D
    have hp2_x : (Nat.gcd a b_y).minFac ^ 2 ∣ a ^ 2 + D * b_y ^ 2 :=
      dvd_add hp2_a hp2_b
    obtain ⟨hbg, hgb⟩ := rough_shell_square_divisor_bounds hx hr hp hp2_x
    exact hno (Nat.gcd a b_y).minFac hp hbg hgb ⟨hpa, hpb⟩

/-- Pure-`ℕ` Gaussian `C₅` parity congruence: `a` odd and `b_y` even forces `(a^2 + b_y^2) % 4 = 1`. -/
theorem annulus_C5_parity_mod4 (ha : a % 2 = 1) (hb : b_y % 2 = 0) :
    (a ^ 2 + b_y ^ 2) % 4 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by have := Nat.div_add_mod a 2; linarith⟩
  obtain ⟨m, hm⟩ : ∃ m, b_y = 2 * m := ⟨b_y / 2, by have := Nat.div_add_mod b_y 2; linarith⟩
  rw [hk, hm]
  have hform : (2 * k + 1) ^ 2 + (2 * m) ^ 2 = 1 + 4 * (k * k + k + m * m) := by ring
  rw [hform, Nat.add_mul_mod_self_left]

/-- Pure-`ℕ` Eisenstein `C₃` congruence: `3 ∤ a` and opposite parity `(a + b_y) % 2 = 1`
forces `(a^2 + 3 * b_y^2) % 6 = 1`. -/
theorem annulus_C3_parity_mod6 (ha3 : a % 3 ≠ 0) (hpar : (a + b_y) % 2 = 1) :
    (a ^ 2 + 3 * b_y ^ 2) % 6 = 1 := by
  have hmod2 : (a ^ 2 + 3 * b_y ^ 2) % 2 = 1 := by
    rw [Nat.add_mod, sq, sq, Nat.mul_mod, Nat.mul_mod 3, Nat.mul_mod b_y]
    rw [Nat.add_mod] at hpar
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b_y with hb | hb <;>
      simp [ha, hb] at hpar ⊢
  have hmod3 : (a ^ 2 + 3 * b_y ^ 2) % 3 = 1 := by
    rw [Nat.add_mul_mod_self_left, sq, Nat.mul_mod]
    have hlt3 : a % 3 < 3 := Nat.mod_lt a (by norm_num)
    cases hm3 : a % 3 with
    | zero => exact absurd hm3 ha3
    | succ k =>
      cases k with
      | zero => norm_num
      | succ k2 =>
        cases k2 with
        | zero => norm_num
        | succ k3 => exfalso; linarith
  have hlt6 : (a ^ 2 + 3 * b_y ^ 2) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h26 : ((a ^ 2 + 3 * b_y ^ 2) % 6) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 6)]; exact hmod2
  have h36 : ((a ^ 2 + 3 * b_y ^ 2) % 6) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 6)]; exact hmod3
  cases hr : (a ^ 2 + 3 * b_y ^ 2) % 6 with
  | zero => rw [hr] at h26; norm_num at h26
  | succ r1 =>
    cases r1 with
    | zero => rfl
    | succ r2 =>
      cases r2 with
      | zero => rw [hr] at h26; norm_num at h26
      | succ r3 =>
        cases r3 with
        | zero => rw [hr] at h36; norm_num at h36
        | succ r4 =>
          cases r4 with
          | zero => rw [hr] at h26; norm_num at h26
          | succ r5 =>
            cases r5 with
            | zero => rw [hr] at h36; norm_num at h36
            | succ r6 => exfalso; linarith

/-- **Exact Lattice-Annulus `C₁ − 2 C₂` Sum Identity:**
summing `r(x) * (2 - r(x))` across any carrier `S` equals `C₁ - 2 * C₂`, where `C₁ = ∑ r(x)` is
the primitive annulus lattice count and `C₂ = ∑ C(r(x), 2)` is the `yTrim` colliding-pair count. -/
theorem sum_bare_quad_eq_C1_sub_two_C2 (S : Finset ℕ) (r : ℕ → ℕ) :
    ∑ x ∈ S, (r x : ℤ) * (2 - (r x : ℤ)) =
      (∑ x ∈ S, (r x : ℤ)) - 2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) := by
  calc
    ∑ x ∈ S, (r x : ℤ) * (2 - (r x : ℤ))
      = ∑ x ∈ S, ((r x : ℤ) - 2 * ((r x * (r x - 1) / 2 : ℕ) : ℤ)) := by
          refine sum_congr rfl fun x _ => bare_quad_eq_cell_sub_two_pairs (r x)
    _ = (∑ x ∈ S, (r x : ℤ)) - ∑ x ∈ S, 2 * ((r x * (r x - 1) / 2 : ℕ) : ℤ) := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ x ∈ S, (r x : ℤ)) - 2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) := by
          rw [mul_sum]

/-- **Regression Lock on Astra's `N = 12,766` Non-Primitive Annulus Point:**
`113 * 1201^2 = 8407^2 + 9608^2 ∈ shellSet 12766` has non-primitive coordinates `(8407, 9608)`
caught right at the exact top of `bSafeGen 12766 112 = 1201`. -/
theorem witness_12766_annulus_nonprim_caught_by_bSafeGen :
    8407 ^ 2 + 1 * 9608 ^ 2 = 113 * 1201 ^ 2 ∧
    bSafeGen 12766 112 = 1201 ∧
    1201 ∣ 8407 ∧ 1201 ∣ 9608 ∧
    ¬ Nat.Coprime 8407 9608 := by
  have hlock := witness_12766_bSafe_lock
  have hbs : bSafeGen 12766 112 = 1201 := by
    rw [← hlock.1, bSafeGen_sqrt_eq_bSafe]
    exact hlock.2.1
  have hsum : 8407 ^ 2 + 1 * 9608 ^ 2 = 113 * 1201 ^ 2 := by norm_num
  have hd1 : 1201 ∣ 8407 := ⟨7, by norm_num⟩
  have hd2 : 1201 ∣ 9608 := ⟨8, by norm_num⟩
  have hnc : ¬ Nat.Coprime 8407 9608 := by
    intro hcop
    have h1 : 1201 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2
    norm_num at h1
  exact ⟨hsum, hbs, hd1, hd2, hnc⟩

-- ============================================================================
-- Section 3: `heightRate` Monotonicity & Upgraded Single-Chart Walls (`251.96` / `161.97`)
-- ============================================================================

/-- `heightRate` on `quadPrimes P_acc` is antitone in the lower screen `b` and monotone in `P`,
so `heightRate(sqrt) ≤ heightRate(7/19) ≤ heightRate(cbrt)` holds identically! -/
theorem heightRate_quadPrimes_anti_left_mono_right (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hb : b₁ ≤ b₂) (hP : P₁ ≤ P₂) :
    heightRate (quadPrimes P_acc b₂ P₁) ≤ heightRate (quadPrimes P_acc b₁ P₂) := by
  unfold heightRate
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
  intro p hp
  obtain ⟨hgp, hacc⟩ := mem_filter.mp hp
  obtain ⟨hioc, hpr⟩ := mem_filter.mp hgp
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hioc
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt hb hlo, hhi.trans hP⟩, hpr⟩, hacc⟩

/-- **Upgraded Single-Chart `√N` Prime-Free Wall (`ρ₀ = 36/100`, All `M ≥ 1`):**
whenever `heightRate (quadPrimes P_acc b P) ≤ 36 / 100` (empirically `≤ 0.355` across `[30, 2M]`
on both `C₅` and `C₃` at `b = √N`), a prime-free chart forces **`251.96 ≤ quadEnergy`**
(`5.14×` stronger than the original `49.024` full-bank wall!). -/
theorem quad_prime_free_wall_251_allM (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N b) (hb : b ≤ P)
    (hzero : quadCount P_acc N P = 0)
    (hrho : heightRate (quadPrimes P_acc b P) ≤ 36 / 100) :
    (25196 / 100 : ℚ) ≤ quadEnergy P_acc N b P := by
  have hpar := quad_prime_free_wall_parametric_allM P_acc hm hb hzero
    (rho0 := (36 / 100 : ℚ)) (by norm_num) hrho
  exact le_trans (by norm_num) hpar

/-- **Upgraded Single-Chart `√N` Prime-Free Wall (`ρ₀ = 36/100`, `M ≥ 100`):**
forces **`259.63 ≤ quadEnergy`** whenever `100 ≤ quadCount P_acc N b`. -/
theorem quad_prime_free_wall_259_ge100 (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 100 ≤ quadCount P_acc N b) (hb : b ≤ P)
    (hzero : quadCount P_acc N P = 0)
    (hrho : heightRate (quadPrimes P_acc b P) ≤ 36 / 100) :
    (25963 / 100 : ℚ) ≤ quadEnergy P_acc N b P := by
  have hpar := quad_prime_free_wall_parametric_ge100 P_acc hm hb hzero
    (rho0 := (36 / 100 : ℚ)) (by norm_num) hrho
  exact le_trans (by norm_num) hpar

/-- **Direct Legendre Prime-Survival Receiver at `ρ₀ = 36/100` (`Wall = 251.96`):**
any single-chart energy strictly below `251.96` directly certifies a prime in `(N^2, N^2 + 2N]`. -/
theorem legendre_prime_of_quadEnergy_lt_251 (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hn : 1 < N) (hm : 0 < quadCount P_acc N b) (hb : b ≤ N)
    (hrho : heightRate (quadPrimes P_acc b N) ≤ 36 / 100)
    (he : quadEnergy P_acc N b N < 25196 / 100) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos P_acc hn
  by_contra h0
  have hzero : quadCount P_acc N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hwall := quad_prime_free_wall_251_allM P_acc hm hb hzero hrho
  linarith

/-- **Concrete Cube-Root Single-Chart Prime-Free Wall (`ρ₀ = 56/100`, All `M ≥ 1`):**
whenever `heightRate (quadPrimes P_acc (icbrtNat N) P) ≤ 56 / 100` (empirically `≤ 0.5445` across
`[30, 2M]` on both `C₅` and `C₃`), a prime-free chart forces **`161.97 ≤ quadEnergy`**. -/
theorem quad_prime_free_wall_161_cbrt_allM (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N (icbrtNat N)) (hb : icbrtNat N ≤ P)
    (hzero : quadCount P_acc N P = 0)
    (hrho : heightRate (quadPrimes P_acc (icbrtNat N) P) ≤ 56 / 100) :
    (16197 / 100 : ℚ) ≤ quadEnergy P_acc N (icbrtNat N) P := by
  have hpar := quad_prime_free_wall_parametric_allM P_acc hm hb hzero
    (rho0 := (56 / 100 : ℚ)) (by norm_num) hrho
  exact le_trans (by norm_num) hpar

/-- **Concrete Cube-Root Single-Chart Prime-Free Wall (`ρ₀ = 56/100`, `M ≥ 100`):**
forces **`166.91 ≤ quadEnergy`**. -/
theorem quad_prime_free_wall_166_cbrt_ge100 (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 100 ≤ quadCount P_acc N (icbrtNat N)) (hb : icbrtNat N ≤ P)
    (hzero : quadCount P_acc N P = 0)
    (hrho : heightRate (quadPrimes P_acc (icbrtNat N) P) ≤ 56 / 100) :
    (16691 / 100 : ℚ) ≤ quadEnergy P_acc N (icbrtNat N) P := by
  have hpar := quad_prime_free_wall_parametric_ge100 P_acc hm hb hzero
    (rho0 := (56 / 100 : ℚ)) (by norm_num) hrho
  exact le_trans (by norm_num) hpar

/-- **Direct Cube-Root Legendre Prime-Survival Receiver (`ρ₀ = 56/100`, `Wall = 161.97`):** -/
theorem legendre_prime_of_cbrt_quadEnergy_lt_161 (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hn : 1 < N) (hm : 0 < quadCount P_acc N (icbrtNat N))
    (hrho : heightRate (quadPrimes P_acc (icbrtNat N) N) ≤ 56 / 100)
    (he : quadEnergy P_acc N (icbrtNat N) N < 16197 / 100) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  have hb : icbrtNat N ≤ N := by
    by_contra hgt
    have hle : N + 1 ≤ icbrtNat N := Nat.lt_of_not_ge hgt
    have hc := (icbrtNat_spec N).1
    have hp : (N + 1) ^ 3 ≤ (icbrtNat N) ^ 3 := Nat.pow_le_pow_left hle 3
    have hlt : N < (N + 1) ^ 3 :=
      (Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by norm_num) (N + 1))
    linarith
  apply shell_prime_pos_of_quadCount_pos P_acc hn
  by_contra h0
  have hzero : quadCount P_acc N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hwall := quad_prime_free_wall_161_cbrt_allM P_acc hm hb hzero hrho
  linarith

/-- **Strict `> 2×` `yTrim` Open-Pair Savings Theorem:**
for every active open column with `m ≥ 6` slots at lag cutoff `L = 4`, the exact `yTrim`
triangular open-pair count is strictly less than half the flat `OwnerPacket` count. -/
theorem ytrim_open_pairs_strictly_lt_half_flat (hm : 6 ≤ m) :
    2 * yTrimOpenPairs2x 4 m < flatOpenPairs2x 4 m := by
  rw [yTrimOpenPairs2x_eq_closed (by linarith)]
  unfold flatOpenPairs2x
  have hsub5 : m - 5 + 5 = m := Nat.sub_add_cancel (by linarith)
  have hsub4 : m - 4 + 4 = m := Nat.sub_add_cancel (by linarith)
  have hpos : 0 < m - 5 := by linarith
  have hlt : m - 4 < m := by linarith
  have hmul : (m - 5) * (m - 4) < (m - 5) * m := Nat.mul_lt_mul_of_pos_left hlt hpos
  linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
