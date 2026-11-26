import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CompressedAnchorsAndReciprocityArchiveImport

open scoped BigOperators

/-!
# Package 5 Archive Import: Minimal `L_B = lcm(1..B)` Anchor (`F0342`/`F0351`), Three-Level `W ∣ Λ ∣ A` Digits & Cross-Modulus Rebase (`F0292`/`F0318`/`F0330`), Fixed-Slot Factorial Coprimality (`LIB-009` §§23–24) & Universal Quotient Reciprocity (`EQ-120`–`122`)

`LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`, zero forbidden tactics/overrides) formalization
imported from `PartialResearchData/{OEIS Registry check, PlainLanguage-In progress,
S1Math-Living-Ledger, MathReviewQuestions}`:

1. **`F0342` / `F0351` Minimal Prime-Power LCM Anchor `L_B = lcm(1..B)` (OEIS `A003418`, `log L_B = ψ(B)`):**
   Proves `L_B` is the minimal simultaneous anchor for `1 ≤ k ≤ B`, delivers the simultaneous
   modular signature & affine quotient ray (`N % k = R % k ∧ N / k = Q * (L_B / k) + R / k`),
   and proves the exact prime-power jump law (`L_{p^a} = p * L_{p^a - 1}`, `L_m = L_{m-1}` for
   non-prime-powers `m = u * v`).
2. **`F0292`–`F0293` Three-Level `W_N ∣ Λ_N ∣ A_N` Mixed-Radix Digits & `F0318`/`F0330` Lossless
   Non-Divisible Cross-Modulus Euclidean Rebase + Borrow Subtraction.**
3. **`LIB-009` §§23–24 Fixed-Slot Factorial-Segment Pairwise Coprimality & Deterministic Prime Floor:**
   For `X_j(u) = j * N! + u` (`gcd(u, N!) = 1`), proves `gcd(X_j(u), X_{j+h}(u)) = gcd(X_j(u), h)`,
   pairwise coprimality across any `T ≤ p_*` (`p_*` least prime `> N`) consecutive segments, and
   the deterministic prime floor `T ≤ #(primes) + #(primes in (N, √H])`.
4. **`EQ-120`–`EQ-122` Universal Quotient Reciprocity with Exact Carry (ALL `1 ≤ d ≤ N`):**
   Extends `d^2 ≤ N`-only reciprocity to ALL `1 ≤ d ≤ N`: `N / Q = d + R / Q` and `N % Q = R % Q`,
   exact fiber carry `c = N / q - d`, sufficiency of `d^2 ≤ N`, and the exact `N = 26, d = 6`
   zero-carry above-`√N` witness!
-/

-- ============================================================================
-- Section 1: `F0342` / `F0351` Minimal Prime-Power LCM Anchor `L_B = lcm(1..B)`
-- ============================================================================

/-- Minimal simultaneous anchor `L_B = lcm(1, 2, ..., B)` (OEIS `A003418`). -/
def lcmAnchor : ℕ → ℕ
  | 0 => 1
  | B + 1 => Nat.lcm (lcmAnchor B) (B + 1)

theorem lcmAnchor_succ (B : ℕ) : lcmAnchor (B + 1) = Nat.lcm (lcmAnchor B) (B + 1) := rfl

theorem lcmAnchor_pos (B : ℕ) : 0 < lcmAnchor B := by
  induction B with
  | zero => simp [lcmAnchor]
  | succ k ih =>
    unfold lcmAnchor
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt ih) (Nat.succ_ne_zero k))

theorem dvd_lcmAnchor_of_le {k B : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B) : k ∣ lcmAnchor B := by
  induction B with
  | zero => lia
  | succ m ih =>
    unfold lcmAnchor
    by_cases heq : k = m + 1
    · rw [heq]; exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (ih (by lia)) (Nat.dvd_lcm_left _ _)

/-- Minimality of `L_B`: every common multiple of `1..B` is divisible by `lcmAnchor B`. -/
theorem lcmAnchor_minimal {B M : ℕ} (hM : ∀ k ∈ Finset.Icc 1 B, k ∣ M) :
    lcmAnchor B ∣ M := by
  induction B with
  | zero => simp [lcmAnchor]
  | succ m ih =>
    unfold lcmAnchor
    refine Nat.lcm_dvd ?_ (hM (m + 1) (Finset.mem_Icc.mpr ⟨by lia, le_refl _⟩))
    exact ih fun k hk => hM k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; lia⟩)

/-- **`F0351` Simultaneous Bounded Signature & Affine Quotient Ray (`2 ≤ k ≤ B`):**
    Writing `N = Q * L_B + R` (`R = N % L_B`), simultaneously for EVERY `1 ≤ k ≤ B`:
    `N % k = R % k` AND `N / k = Q * (L_B / k) + R / k`! -/
theorem f0351_simultaneous_signature_and_quotient_ray (B N : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkB : k ≤ B) :
    let L := lcmAnchor B
    let Q := N / L
    let R := N % L
    N % k = R % k ∧ N / k = Q * (L / k) + R / k := by
  set L := lcmAnchor B
  have hkL : k ∣ L := dvd_lcmAnchor_of_le hk1 hkB
  have hL_eq : k * (L / k) = L := Nat.mul_div_cancel' hkL
  have hN_eq : N = (N / L) * L + N % L := by
    rw [mul_comm]; exact (Nat.div_add_mod N L).symm
  dsimp only
  constructor
  · exact (Nat.mod_mod_of_dvd N hkL).symm
  · have hrew : N = N % L + k * ((N / L) * (L / k)) := by
      calc N = (N / L) * (k * (L / k)) + N % L := by rw [hL_eq]; exact hN_eq
        _ = N % L + k * ((N / L) * (L / k)) := by ring
    conv_lhs => rw [hrew]
    rw [Nat.add_mul_div_left _ _ (by lia : 0 < k), add_comm]

/-- **`F0342` Prime-Power Jump Law (`log L_B = ψ(B)`):**
    1. At any non-prime-power composite `n + 1 = u * v` (`1 < u`, `1 < v`, `Nat.Coprime u v`),
       `lcmAnchor (n + 1) = lcmAnchor n` (zero jump!).
    2. At any prime power `n + 1 = p ^ a` (`p.Prime`, `1 ≤ a`), `lcmAnchor (n + 1) = p * lcmAnchor n`! -/
theorem f0342_lcmAnchor_no_jump_of_coprime_split {n u v : ℕ}
    (hu : 1 < u) (hv : 1 < v) (hcop : Nat.Coprime u v) (hprod : n + 1 = u * v) :
    lcmAnchor (n + 1) = lcmAnchor n := by
  have hu_le : u ≤ n := by nlinarith
  have hv_le : v ≤ n := by nlinarith
  have hdu : u ∣ lcmAnchor n := dvd_lcmAnchor_of_le (by lia) hu_le
  have hdv : v ∣ lcmAnchor n := dvd_lcmAnchor_of_le (by lia) hv_le
  have hduv : n + 1 ∣ lcmAnchor n := by rw [hprod]; exact hcop.mul_dvd_of_dvd_of_dvd hdu hdv
  rw [lcmAnchor_succ]
  exact Nat.lcm_eq_left hduv

theorem f0342_lcmAnchor_prime_power_jump {n p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hpow : n + 1 = p ^ a) :
    lcmAnchor (n + 1) = p * lcmAnchor n := by
  have hnot_dvd : ¬ p ^ a ∣ lcmAnchor n := by
    intro hdvd
    have haux : ∀ m ≤ n, ¬ p ^ a ∣ lcmAnchor m := by
      intro m hm
      induction m with
      | zero =>
        intro h1
        have : p ^ a ≤ 1 := Nat.le_of_dvd (by norm_num) h1
        have : 2 ≤ p ^ a := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
        lia
      | succ r ih =>
        intro hd
        have hlt : r + 1 < p ^ a := by lia
        have hnot_r1 : ¬ p ^ a ∣ r + 1 := fun h => not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos r) h) hlt
        have hnot_r : ¬ p ^ a ∣ lcmAnchor r := ih (by lia)
        rw [lcmAnchor_succ] at hd
        have hr_ne : lcmAnchor r ≠ 0 := Nat.ne_of_gt (lcmAnchor_pos r)
        have hs_ne : r + 1 ≠ 0 := Nat.succ_ne_zero r
        set k₁ := (lcmAnchor r).factorization p
        set k₂ := (r + 1).factorization p
        have hk₁_lt : k₁ < a := by
          by_contra hge
          exact hnot_r ((hp.pow_dvd_iff_le_factorization hr_ne).mpr (Nat.le_of_not_lt hge))
        have hk₂_lt : k₂ < a := by
          by_contra hge
          exact hnot_r1 ((hp.pow_dvd_iff_le_factorization hs_ne).mpr (Nat.le_of_not_lt hge))
        have hmin_gcd : p ^ min k₁ k₂ ∣ Nat.gcd (lcmAnchor r) (r + 1) :=
          Nat.dvd_gcd
            (dvd_trans (Nat.pow_dvd_pow p (min_le_left k₁ k₂)) (Nat.ordProj_dvd (lcmAnchor r) p))
            (dvd_trans (Nat.pow_dvd_pow p (min_le_right k₁ k₂)) (Nat.ordProj_dvd (r + 1) p))
        have hprod_dvd : p ^ (min k₁ k₂ + a) ∣ lcmAnchor r * (r + 1) := by
          rw [pow_add, ← Nat.gcd_mul_lcm (lcmAnchor r) (r + 1)]
          exact Nat.mul_dvd_mul hmin_gcd hd
        have hle_sum : min k₁ k₂ + a ≤ (lcmAnchor r * (r + 1)).factorization p :=
          (hp.pow_dvd_iff_le_factorization (mul_ne_zero hr_ne hs_ne)).mp hprod_dvd
        rw [Nat.factorization_mul hr_ne hs_ne, Finsupp.add_apply] at hle_sum
        have : min k₁ k₂ + max k₁ k₂ = k₁ + k₂ := min_add_max k₁ k₂
        lia
    exact haux n (le_refl n) hdvd
  have hprev_dvd : p ^ (a - 1) ∣ lcmAnchor n := by
    by_cases ha1 : a = 1
    · subst ha1; simp
    · have hlt : p ^ (a - 1) < p ^ a := Nat.pow_lt_pow_right hp.one_lt (by lia)
      exact dvd_lcmAnchor_of_le (pow_pos hp.pos _) (by lia)
  have hpa_dvd : p ^ a ∣ p * lcmAnchor n := by
    have : p ^ a = p * p ^ (a - 1) := by
      have ha_eq : a = (a - 1) + 1 := by lia
      conv_lhs => rw [ha_eq, pow_succ, mul_comm]
    rw [this]
    exact Nat.mul_dvd_mul_left p hprev_dvd
  rw [lcmAnchor_succ]
  apply Nat.dvd_antisymm
  · refine Nat.lcm_dvd (dvd_mul_left (lcmAnchor n) p) ?_
    rw [hpow]; exact hpa_dvd
  · rw [hpow]
    have hcop_gcd : Nat.gcd (lcmAnchor n) (p ^ a) = p ^ (a - 1) := by
      have hdiv_pa : Nat.gcd (lcmAnchor n) (p ^ a) ∣ p ^ a := Nat.gcd_dvd_right _ _
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdiv_pa
      rw [hk_eq]
      have hk_lt : k < a := by
        by_contra hge
        have hka : k = a := by lia
        rw [hka] at hk_eq
        exact hnot_dvd (hk_eq ▸ Nat.gcd_dvd_left _ _)
      have hge_prev : a - 1 ≤ k := by
        have hprev_gcd : p ^ (a - 1) ∣ p ^ k := by
          rw [← hk_eq]
          exact Nat.dvd_gcd hprev_dvd (Nat.pow_dvd_pow p (by lia))
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hprev_gcd
      have hkeq : k = a - 1 := by lia
      rw [hkeq]
    have hpa_split : p ^ a = p ^ (a - 1) * p := by
      have ha_eq : a = (a - 1) + 1 := by lia
      conv_lhs => rw [ha_eq, pow_succ]
    have hmul_eq : p ^ (a - 1) * Nat.lcm (lcmAnchor n) (p ^ a) = p ^ (a - 1) * (lcmAnchor n * p) := by
      calc p ^ (a - 1) * Nat.lcm (lcmAnchor n) (p ^ a)
          = Nat.gcd (lcmAnchor n) (p ^ a) * Nat.lcm (lcmAnchor n) (p ^ a) := by rw [hcop_gcd]
        _ = lcmAnchor n * p ^ a := Nat.gcd_mul_lcm _ _
        _ = lcmAnchor n * (p ^ (a - 1) * p) := by rw [hpa_split]
        _ = p ^ (a - 1) * (lcmAnchor n * p) := by ring
    have hcancel : Nat.lcm (lcmAnchor n) (p ^ a) = lcmAnchor n * p :=
      mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hmul_eq
    rw [hcancel, mul_comm]

-- ============================================================================
-- Section 2: `F0292`–`F0293` Three-Level `W ∣ Λ ∣ A` Digits & `F0318`/`F0330` Rebase/Borrow
-- ============================================================================

/-- Primorial anchor `W_N = ∏_{p ≤ N} p`. -/
def primorialAnchor (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, p

/-- **`F0292` Three-Level Divisibility & Equivalence of Coprimality (`W_N ∣ Λ_N ∣ N!`):** -/
theorem f0292_three_level_divisibility_and_coprimality (N x : ℕ) :
    primorialAnchor N ∣ lcmAnchor N ∧
    lcmAnchor N ∣ Nat.factorial N ∧
    (Nat.Coprime x (primorialAnchor N) ↔ Nat.Coprime x (lcmAnchor N)) ∧
    (Nat.Coprime x (lcmAnchor N) ↔ Nat.Coprime x (Nat.factorial N)) := by
  have hWL : primorialAnchor N ∣ lcmAnchor N := by
    unfold primorialAnchor
    have hsub : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ N) → (∏ p ∈ S, p) ∣ lcmAnchor N := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p T hpT ih =>
        have hp_pr := (hS p (Finset.mem_insert_self p T)).1
        have hp_le := (hS p (Finset.mem_insert_self p T)).2
        have hp_dvd : p ∣ lcmAnchor N := dvd_lcmAnchor_of_le hp_pr.one_le hp_le
        have hT_dvd : (∏ q ∈ T, q) ∣ lcmAnchor N := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
          refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
          exact (Nat.coprime_primes hp_pr (hS q (Finset.mem_insert_of_mem hq)).1).mpr
            (fun heq => hpT (heq ▸ hq))
        rw [Finset.prod_insert hpT]
        exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hT_dvd
    exact hsub _ fun p hp => ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
  have hLA : lcmAnchor N ∣ Nat.factorial N := by
    refine lcmAnchor_minimal fun k hk => ?_
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    exact Nat.dvd_factorial (by lia) hkN
  have hcop_AW : Nat.Coprime x (primorialAnchor N) → Nat.Coprime x (Nat.factorial N) := by
    intro hcopW
    refine Nat.coprime_of_dvd' fun p hp hpx hpFac => ?_
    have hp_le : p ≤ N := (hp.dvd_factorial).mp hpFac
    have hp_mem : p ∈ (Finset.Icc 2 N).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩
    have hpW : p ∣ primorialAnchor N := Finset.dvd_prod_of_mem _ hp_mem
    have h1 : p ∣ Nat.gcd x (primorialAnchor N) := Nat.dvd_gcd hpx hpW
    rwa [hcopW.gcd_eq_one] at h1
  refine ⟨hWL, hLA, ?_, ?_⟩
  · constructor
    · intro hW; exact Nat.Coprime.coprime_dvd_right hLA (hcop_AW hW)
    · intro hL; exact Nat.Coprime.coprime_dvd_right hWL hL
  · constructor
    · intro hL; exact hcop_AW (Nat.Coprime.coprime_dvd_right hWL hL)
    · intro hA; exact Nat.Coprime.coprime_dvd_right hLA hA

/-- **`F0292` Exact Three-Level Mixed-Radix Digit Reconstruction (`W ∣ Λ ∣ A`):** -/
theorem f0292_mixed_radix_digits {W L A : ℕ} (hW : 0 < W) (hL : 0 < L) (hA : 0 < A)
    (hWL : W ∣ L) (hLA : L ∣ A) (x : ℕ) :
    let a := x % W
    let b := (x % L) / W
    let c := (x % A) / L
    let j := x / A
    a < W ∧ b < L / W ∧ c < A / L ∧ x = j * A + c * L + b * W + a := by
  dsimp only
  have h1 : x % W = (x % L) % W := (Nat.mod_mod_of_dvd x hWL).symm
  have h2 : x % L = (x % A) % L := (Nat.mod_mod_of_dvd x hLA).symm
  have ha : x % W < W := Nat.mod_lt x hW
  have hb : (x % L) / W < L / W := by
    have hlt : x % L < (L / W) * W := by rw [Nat.div_mul_cancel hWL]; exact Nat.mod_lt x hL
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hc : (x % A) / L < A / L := by
    have hlt : x % A < (A / L) * L := by rw [Nat.div_mul_cancel hLA]; exact Nat.mod_lt x hA
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hrec1 : (x % L) = ((x % L) / W) * W + x % W := by
    rw [h1, mul_comm]; exact (Nat.div_add_mod (x % L) W).symm
  have hrec2 : (x % A) = ((x % A) / L) * L + x % L := by
    rw [h2, mul_comm]; exact (Nat.div_add_mod (x % A) L).symm
  have hrec3 : x = (x / A) * A + x % A := by
    rw [mul_comm]; exact (Nat.div_add_mod x A).symm
  refine ⟨ha, hb, hc, ?_⟩
  linarith

/-- **`F0318` & `F0330` General Non-Divisible Cross-Modulus Euclidean Rebase & Canonical Borrow:**
    1. Rebasing `n = d * Q + r` (`r < d`) to ANY modulus `e > 0` (`d = a * e + b`):
       `n / e = a * Q + (b * Q + r) / e` AND `n % e = (b * Q + r) % e`.
    2. Canonical borrow subtraction: for `x₁ = d * q₁ + r₁ ≥ x₂ = d * q₂ + r₂` (`r₁, r₂ < d`),
       with borrow `β = if r₁ < r₂ then 1 else 0`, `x₁ - x₂ = d * (q₁ - q₂ - β) + (r₁ + β * d - r₂)`
       with exact remainder `< d`! -/
theorem f0318_f0330_cross_modulus_rebase_and_borrow {d Q r e : ℕ} (he : 0 < e) :
    let a := d / e
    let b := d % e
    let n := d * Q + r
    n / e = a * Q + (b * Q + r) / e ∧ n % e = (b * Q + r) % e := by
  dsimp only
  have hd : d = e * (d / e) + d % e := (Nat.div_add_mod d e).symm
  have hrew : d * Q + r = (d % e * Q + r) + e * ((d / e) * Q) := by
    conv_lhs => rw [hd]
    ring
  constructor
  · rw [hrew, Nat.add_mul_div_left _ _ he, add_comm]
  · rw [hrew, Nat.add_mul_mod_self_left]

theorem f0330_canonical_borrow_subtraction {d q₁ r₁ q₂ r₂ : ℕ}
    (hr₁ : r₁ < d) (hr₂ : r₂ < d) (hle : d * q₂ + r₂ ≤ d * q₁ + r₁) :
    let beta := if r₁ < r₂ then 1 else 0
    r₁ + beta * d - r₂ < d ∧
    (d * q₁ + r₁) - (d * q₂ + r₂) = d * (q₁ - q₂ - beta) + (r₁ + beta * d - r₂) := by
  dsimp only
  by_cases hlt : r₁ < r₂
  · simp only [hlt, ite_true, one_mul]
    have hq_lt : q₂ < q₁ := by nlinarith
    refine ⟨by lia, ?_⟩
    have h1 : d * q₁ = d * (q₁ - q₂ - 1) + d * q₂ + d := by
      have hq_eq : q₁ = (q₁ - q₂ - 1) + q₂ + 1 := by lia
      calc d * q₁ = d * ((q₁ - q₂ - 1) + q₂ + 1) := congrArg (d * ·) hq_eq
        _ = d * (q₁ - q₂ - 1) + d * q₂ + d := by ring
    lia
  · simp only [hlt, ite_false, zero_mul, add_zero, Nat.sub_zero]
    have hq_le : q₂ ≤ q₁ := by nlinarith
    refine ⟨by lia, ?_⟩
    have h1 : d * q₁ = d * (q₁ - q₂) + d * q₂ := by
      have hq_eq : q₁ = (q₁ - q₂) + q₂ := by lia
      calc d * q₁ = d * ((q₁ - q₂) + q₂) := congrArg (d * ·) hq_eq
        _ = d * (q₁ - q₂) + d * q₂ := by ring
    lia

-- ============================================================================
-- Section 3: `LIB-009` §§23–24 Fixed-Slot Factorial-Segment Pairwise Coprimality
-- ============================================================================

/-- Fixed-slot factorial progression `X_j(u) = j * N! + u`. -/
def fixedSlotValue (N u j : ℕ) : ℕ :=
  j * Nat.factorial N + u

/-- **`LIB-009` §23 Exact Fixed-Slot GCD Step Law:**
    Whenever `gcd(u, N!) = 1`, `gcd(X_j(u), X_{j+h}(u)) = gcd(X_j(u), h)` for ALL `j, h`! -/
theorem lib009_fixed_slot_gcd_eq_gcd_step {N u : ℕ}
    (hcop : Nat.Coprime u (Nat.factorial N)) (j h : ℕ) :
    Nat.gcd (fixedSlotValue N u j) (fixedSlotValue N u (j + h)) =
      Nat.gcd (fixedSlotValue N u j) h := by
  have hX_cop : Nat.Coprime (fixedSlotValue N u j) (Nat.factorial N) := by
    unfold fixedSlotValue
    simpa [Nat.coprime_mul_left_add_right] using hcop
  have hdiff : fixedSlotValue N u (j + h) = fixedSlotValue N u j + h * Nat.factorial N := by
    unfold fixedSlotValue; ring
  rw [hdiff, add_comm, Nat.gcd_add_self_right]
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hX_cop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)

/-- **`LIB-009` §23 Pairwise Coprimality Across `T ≤ p_*` Consecutive Factorial Segments:**
    If `p_*` lower-bounds every prime `> N` and `gcd(u, N!) = 1`, then ANY two distinct segments
    `j₁ < j₂` with `j₂ - j₁ < p_*` produce **coprime** values `X_{j₁}(u)` and `X_{j₂}(u)`! -/
theorem lib009_fixed_slot_pairwise_coprime {N u pStar j₁ j₂ : ℕ}
    (hcop : Nat.Coprime u (Nat.factorial N))
    (hpStar : ∀ p : ℕ, p.Prime → N < p → pStar ≤ p)
    (hstep : j₁ < j₂) (hbound : j₂ - j₁ < pStar) :
    Nat.Coprime (fixedSlotValue N u j₁) (fixedSlotValue N u j₂) := by
  have hadd : j₂ = j₁ + (j₂ - j₁) := by lia
  rw [Nat.coprime_iff_gcd_eq_one, hadd, lib009_fixed_slot_gcd_eq_gcd_step hcop j₁ (j₂ - j₁)]
  by_contra hne1
  set q := (Nat.gcd (fixedSlotValue N u j₁) (j₂ - j₁)).minFac
  have hq_pr : q.Prime := Nat.minFac_prime hne1
  have hq_dvd_g : q ∣ Nat.gcd (fixedSlotValue N u j₁) (j₂ - j₁) := Nat.minFac_dvd _
  have hq_dvd_X : q ∣ fixedSlotValue N u j₁ := dvd_trans hq_dvd_g (Nat.gcd_dvd_left _ _)
  have hq_dvd_h : q ∣ j₂ - j₁ := dvd_trans hq_dvd_g (Nat.gcd_dvd_right _ _)
  have hq_lt_pStar : q < pStar := lt_of_le_of_lt (Nat.le_of_dvd (by lia) hq_dvd_h) hbound
  have hq_le_N : q ≤ N := by
    by_contra hgt
    exact not_lt_of_ge (hpStar q hq_pr (Nat.lt_of_not_ge hgt)) hq_lt_pStar
  have hq_dvd_fac : q ∣ Nat.factorial N := Nat.dvd_factorial hq_pr.pos hq_le_N
  have hX_cop : Nat.Coprime (fixedSlotValue N u j₁) (Nat.factorial N) := by
    unfold fixedSlotValue; simpa [Nat.coprime_mul_left_add_right] using hcop
  have h1 : q ∣ 1 := by
    have : q ∣ Nat.gcd (fixedSlotValue N u j₁) (Nat.factorial N) := Nat.dvd_gcd hq_dvd_X hq_dvd_fac
    rwa [hX_cop.gcd_eq_one] at this
  exact hq_pr.not_dvd_one h1

/-- **`LIB-009` §24 Deterministic Fixed-Slot Prime Floor:**
    Across `T ≤ p_*` consecutive factorial segments `[j₀, j₀ + T)` (`X_{j₀}(u) ≥ 2`), `minFac`
    injects composites into primes in `(N, √H]` (`H = X_{j₀ + T - 1}(u)`), proving
    `T ≤ #(primes in window) + #(primes in (N, √H])`! -/
theorem lib009_fixed_slot_deterministic_prime_floor {N u pStar j₀ T : ℕ}
    (hcop : Nat.Coprime u (Nat.factorial N))
    (hpStar : ∀ p : ℕ, p.Prime → N < p → pStar ≤ p)
    (hT_le : T ≤ pStar) (hX2 : 2 ≤ fixedSlotValue N u j₀) :
    let segs := Finset.Ico j₀ (j₀ + T)
    let H := fixedSlotValue N u (j₀ + T)
    T ≤ (segs.filter fun j => (fixedSlotValue N u j).Prime).card +
        ((Finset.Ioc N (Nat.sqrt H)).filter Nat.Prime).card := by
  dsimp only
  set segs := Finset.Ico j₀ (j₀ + T)
  set H := fixedSlotValue N u (j₀ + T)
  have hcomp_le : (segs.filter fun j => ¬ (fixedSlotValue N u j).Prime).card ≤
      ((Finset.Ioc N (Nat.sqrt H)).filter Nat.Prime).card := by
    refine Finset.card_le_card_of_injOn (fun j => (fixedSlotValue N u j).minFac) ?_ ?_
    · intro j hj
      obtain ⟨hjSeg, hnp⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Ico.mp hjSeg
      have hX_ge2 : 2 ≤ fixedSlotValue N u j := by
        unfold fixedSlotValue at hX2 ⊢
        have : j₀ * Nat.factorial N ≤ j * Nat.factorial N := Nat.mul_le_mul_right _ hj_lo
        lia
      have hX_le_H : fixedSlotValue N u j ≤ H := by
        unfold H fixedSlotValue
        have : j * Nat.factorial N ≤ (j₀ + T) * Nat.factorial N := Nat.mul_le_mul_right _ hj_hi.le
        lia
      set q := (fixedSlotValue N u j).minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by lia)
      have hq_dvd : q ∣ fixedSlotValue N u j := Nat.minFac_dvd _
      have hq_sq : q ^ 2 ≤ fixedSlotValue N u j := Nat.minFac_sq_le_self (by lia) hnp
      have hq_gt_N : N < q := by
        by_contra hle
        have hq_fac : q ∣ Nat.factorial N := Nat.dvd_factorial hq_pr.pos (Nat.le_of_not_lt hle)
        have hX_cop : Nat.Coprime (fixedSlotValue N u j) (Nat.factorial N) := by
          unfold fixedSlotValue; simpa [Nat.coprime_mul_left_add_right] using hcop
        have h1 : q ∣ 1 := by
          have : q ∣ Nat.gcd (fixedSlotValue N u j) (Nat.factorial N) := Nat.dvd_gcd hq_dvd hq_fac
          rwa [hX_cop.gcd_eq_one] at this
        exact hq_pr.not_dvd_one h1
      have hq_le_sqrt : q ≤ Nat.sqrt H :=
        Nat.le_sqrt.mpr (by rw [← sq]; exact le_trans hq_sq hX_le_H)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt_N, hq_le_sqrt⟩, hq_pr⟩
    · intro j₁ hj₁ j₂ hj₂ hmin_eq
      by_contra hne
      obtain ⟨hj₁S, _⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨hj₂S, _⟩ := Finset.mem_filter.mp hj₂
      obtain ⟨h1lo, h1hi⟩ := Finset.mem_Ico.mp hj₁S
      obtain ⟨h2lo, h2hi⟩ := Finset.mem_Ico.mp hj₂S
      have hX1_ge2 : 2 ≤ fixedSlotValue N u j₁ := by
        unfold fixedSlotValue at hX2 ⊢
        have : j₀ * Nat.factorial N ≤ j₁ * Nat.factorial N := Nat.mul_le_mul_right _ h1lo
        lia
      set q := (fixedSlotValue N u j₁).minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by lia)
      have hq1 : q ∣ fixedSlotValue N u j₁ := Nat.minFac_dvd _
      dsimp only at hmin_eq
      have hq2 : q ∣ fixedSlotValue N u j₂ := by
        show (fixedSlotValue N u j₁).minFac ∣ fixedSlotValue N u j₂
        rw [hmin_eq]; exact Nat.minFac_dvd _
      have hcop12 : Nat.Coprime (fixedSlotValue N u j₁) (fixedSlotValue N u j₂) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact lib009_fixed_slot_pairwise_coprime hcop hpStar hlt (by lia)
        · exact (lib009_fixed_slot_pairwise_coprime hcop hpStar hgt (by lia)).symm
      have h1 : q ∣ 1 := by
        have : q ∣ Nat.gcd (fixedSlotValue N u j₁) (fixedSlotValue N u j₂) := Nat.dvd_gcd hq1 hq2
        rwa [hcop12.gcd_eq_one] at this
      exact hq_pr.not_dvd_one h1
  have hpart : (segs.filter fun j => (fixedSlotValue N u j).Prime).card +
      (segs.filter fun j => ¬ (fixedSlotValue N u j).Prime).card = segs.card := by
    have hdisj : Disjoint (segs.filter fun j => (fixedSlotValue N u j).Prime)
        (segs.filter fun j => ¬ (fixedSlotValue N u j).Prime) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hun : (segs.filter fun j => (fixedSlotValue N u j).Prime) ∪
        (segs.filter fun j => ¬ (fixedSlotValue N u j).Prime) = segs := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : (fixedSlotValue N u j).Prime <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hsegs_card : segs.card = T := by
    unfold segs; rw [Nat.card_Ico]; lia
  lia

-- ============================================================================
-- Section 4: `EQ-120`–`EQ-122` Universal Quotient Reciprocity with Exact Carry
-- ============================================================================

/-- **`EQ-120` Universal Quotient Reciprocity with Exact Carry (ALL `1 ≤ d ≤ N`):**
    Strictly generalizes `d^2 ≤ N`-only reciprocity (`Operations/ReciprocityRules`) to ALL `1 ≤ d ≤ N`:
    with `Q = N / d`, `R = N % d`, `c = R / Q`:
    `N / Q = d + c` AND `N % Q = R % Q`! -/
theorem eq120_universal_quotient_reciprocity {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    let Q := N / d
    let R := N % d
    N / Q = d + R / Q ∧ N % Q = R % Q := by
  dsimp only
  set Q := N / d
  have hQ_pos : 0 < Q := Nat.div_pos hdN (by lia)
  have hN_eq : N = N % d + Q * d := by
    have hdiv := Nat.div_add_mod N d
    change d * Q + N % d = N at hdiv
    linarith
  constructor
  · conv_lhs => arg 1; rw [hN_eq]
    rw [Nat.add_mul_div_left _ _ hQ_pos, add_comm]
  · conv_lhs => arg 1; rw [hN_eq]
    rw [Nat.add_mul_mod_self_left]

/-- **`EQ-121` & `EQ-122` Quotient-Fiber Exact Carry (`c = N / q - d`), `d^2 ≤ N` Sufficiency &
    `N = 26, d = 6` Zero-Carry Above-`√N` Witness:** -/
theorem eq121_eq122_fiber_carry_and_sqrt_sufficiency {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    let Q := N / d
    let R := N % d
    (R / Q = N / Q - d) ∧
    (R / Q = 0 ↔ d = N / Q) ∧
    (d ^ 2 ≤ N → R / Q = 0) := by
  obtain ⟨hdiv, _⟩ := eq120_universal_quotient_reciprocity hd1 hdN
  dsimp only
  refine ⟨by lia, ?_, ?_⟩
  · constructor
    · intro h0; lia
    · intro heq; lia
  · intro hsq
    have hR_lt : N % d < d := Nat.mod_lt N (by lia)
    have hd_le_Q : d ≤ N / d := (Nat.le_div_iff_mul_le (by lia)).mpr (by simpa [sq] using hsq)
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hR_lt hd_le_Q)

/-- Exact zero-carry counterexample above `√N` (`F0203`): `N = 26, d = 6` has `c = 0` yet `d^2 = 36 > 26`. -/
theorem f0203_zero_carry_above_sqrt_witness :
    (26 % 6) / (26 / 6) = 0 ∧ 26 < 6 ^ 2 := by
  norm_num

#print axioms lcmAnchor_minimal
#print axioms f0351_simultaneous_signature_and_quotient_ray
#print axioms f0342_lcmAnchor_no_jump_of_coprime_split
#print axioms f0342_lcmAnchor_prime_power_jump
#print axioms f0292_three_level_divisibility_and_coprimality
#print axioms f0292_mixed_radix_digits
#print axioms f0318_f0330_cross_modulus_rebase_and_borrow
#print axioms f0330_canonical_borrow_subtraction
#print axioms lib009_fixed_slot_gcd_eq_gcd_step
#print axioms lib009_fixed_slot_pairwise_coprime
#print axioms lib009_fixed_slot_deterministic_prime_floor
#print axioms eq120_universal_quotient_reciprocity
#print axioms eq121_eq122_fiber_carry_and_sqrt_sufficiency
#print axioms f0203_zero_carry_above_sqrt_witness

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CompressedAnchorsAndReciprocityArchiveImport
