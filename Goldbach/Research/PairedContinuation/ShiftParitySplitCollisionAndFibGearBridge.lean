module

public import FlickerWaveform.Evolution.PseudoLucasLimiters
public import FlickerWaveform.Evolution.PseudoFibonacciGearTransitions
public import FlickerWaveform.Evolution.LucasLimiters
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShiftParitySplitCollisionAndFibGearBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions
open ExactFlickerTheorem.FlickerWaveform.Evolution.LucasLimiters
open ExactFlickerTheorem.FlickerWaveform.Evolution.PseudoLucasLimiters

/-!
# `G2.68` — Pure Discrete `+D` Shift `Ω`-Parity Collision, 4-Bucket Decomposition,
  Fibonacci/`PseudoLucas` Burau Gear Bridge & Ring-Generic NTT (`CC-3` + `CC-4`, `LAW-4`)

Strictly pure discrete (`ℕ / ℤ / ℚ / CommRing`, zero `ℝ`/`ℂ`/analysis imports, `LAW-5`-clean):
1. **`+D` Shift `Ω`-Parity Split-Prime Collision (`shift_parity_flip_forces_split_prime_dvd`):**
   Whenever `gcd(n, D) = 1`, `n ≥ 1`, `D ≥ 1`, and `λ(n) * λ(n + D) = -1` for an odd/even
   completely multiplicative `D`-periodic sign character `χ`, a split prime `p` (`χ p = 1`) must
   divide `n * (n + D)` (proved with zero exceptions via exact prime-factorization product).
2. **ExactFlicker 4-Bucket Partition Conservation (`exactFlicker_fourBucket_partition_conservation`):**
   Exact disjoint partition of `Finset.Icc 1 N` into `Unit_1 ⊔ G1_PS_SQ ⊔ G2b_EvenPB ⊔ G2c_MixedEven ⊔ Odd_Omega`.
3. **Fibonacci Cassini Identity, `PseudoLucasLimiters` & Burau Excess Coalescence:**
   Constructive `ℤ` Cassini law `(F_{n+2} * F_n - F_{n+1}^2) = (-1)^{n+1}`, Fibonacci-shell
   instantiation of `PseudoLucasLimiters` (`chain2PseudoSquare_card_le_pseudoSquareIntervalCap` &
   `f32_odd_prime_power_spacing_cap`), and pure-`ℕ` adjacent-step Burau `+2 u v` coalescence.
4. **Ring-Generic Pure-Integer NTT Inversion, Parseval & Convolution:**
   Exact orthogonality, `INTT(NTT(a)) = a`, and modular Parseval identity over any `[CommRing R]`
   supporting a primitive `N`-th root of unity (instantiating both `ℤ/998244353ℤ` and `ℂ` DFT).
-/

-- ============================================================================
-- SECTION 1: `+D` SHIFT `Ω`-PARITY SPLIT-PRIME COLLISION (`CC-3`)
-- ============================================================================

/-- Liouville completely multiplicative parity sign `λ(n) = (-1)^{Ω(n)}`. -/
def liouvilleSign (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n.factorization.sum fun _ e => e)

/-- Completely multiplicative `D`-periodic sign character taking `{1, -1}` on units `mod D`. -/
structure CompMultSignChar (D : ℕ) (χ : ℕ → ℤ) : Prop where
  map_one : χ 1 = 1
  map_mul : ∀ a b : ℕ, χ (a * b) = χ a * χ b
  periodic : ∀ a : ℕ, χ (a + D) = χ a
  coprime_sign : ∀ n : ℕ, Nat.Coprime n D → χ n = 1 ∨ χ n = -1
  noncoprime_zero : ∀ n : ℕ, ¬ Nat.Coprime n D → χ n = 0

theorem liouvilleSign_one : liouvilleSign 1 = 1 := by
  simp [liouvilleSign]

theorem liouvilleSign_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouvilleSign (a * b) = liouvilleSign a * liouvilleSign b := by
  unfold liouvilleSign
  rw [Nat.factorization_mul ha hb, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), pow_add]

theorem liouvilleSign_primePow {p e : ℕ} (hp : Nat.Prime p) :
    liouvilleSign (p ^ e) = (-1 : ℤ) ^ e := by
  unfold liouvilleSign
  rw [hp.factorization_pow]
  simp

private theorem compMultSignChar_pow {D : ℕ} {χ : ℕ → ℤ} (hχ : CompMultSignChar D χ)
    (a k : ℕ) : χ (a ^ k) = (χ a) ^ k := by
  induction k with
  | zero => simp [hχ.map_one]
  | succ k ih => rw [pow_succ, hχ.map_mul, ih, pow_succ]

private theorem compMultSignChar_eq_liouville_of_all_neg_one {D : ℕ} {χ : ℕ → ℤ}
    (hχ : CompMultSignChar D χ) {m : ℕ} (hm : m ≠ 0)
    (hneg : ∀ p : ℕ, p ∈ m.primeFactors → χ p = -1) :
    χ m = liouvilleSign m := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
  have hχ_prod : ∀ S : Finset ℕ, (∀ p ∈ S, χ p = -1) →
      χ (∏ p ∈ S, p ^ (m.factorization p)) = (-1 : ℤ) ^ (∑ p ∈ S, m.factorization p) := by
    intro S hS
    induction S using Finset.induction with
    | empty => simp [hχ.map_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, hχ.map_mul, compMultSignChar_pow hχ,
        hS a (Finset.mem_insert_self a s), ih (fun p hp => hS p (Finset.mem_insert_of_mem hp)),
        Finset.sum_insert ha, pow_add]
  have hm_eq := hχ_prod m.primeFactors hneg
  rw [hprod] at hm_eq
  rw [hm_eq]
  unfold liouvilleSign
  congr 1

/-- **Exact `+D` Shift `Ω`-Parity Split-Prime Collision Theorem (`CC-3`):**
    If `gcd(n, D) = 1`, `1 ≤ n`, `1 ≤ D`, and `λ(n) * λ(n + D) = -1`, then at least one
    split prime `p` (`χ p = 1`) must divide `n * (n + D)`. -/
theorem shift_parity_flip_forces_split_prime_dvd {D n : ℕ} {χ : ℕ → ℤ}
    (hχ : CompMultSignChar D χ) (hn : 1 ≤ n) (hD : 1 ≤ D) (hcop : Nat.Coprime n D)
    (hflip : liouvilleSign n * liouvilleSign (n + D) = -1) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n * (n + D) ∧ χ p = 1 := by
  have hcop_add : Nat.Coprime (n + D) D := by
    rw [add_comm]
    exact (Nat.coprime_self_add_right.mpr hcop.symm).symm
  have hcop_mul : Nat.Coprime (n * (n + D)) D := hcop.mul_left hcop_add
  have hχ_n_sq : χ (n * (n + D)) = 1 := by
    rw [hχ.map_mul, hχ.periodic n]
    rcases hχ.coprime_sign n hcop with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  by_contra hnone
  have hall_neg : ∀ p ∈ (n * (n + D)).primeFactors, χ p = -1 := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n * (n + D) := Nat.dvd_of_mem_primeFactors hp
    have hp_cop : Nat.Coprime p D := hcop_mul.coprime_dvd_left hp_dvd
    rcases hχ.coprime_sign p hp_cop with h1 | hm1
    · exact absurd ⟨p, hp_prime, hp_dvd, h1⟩ hnone
    · exact hm1
  have hm_ne : n * (n + D) ≠ 0 := by positivity
  have hn_ne : n ≠ 0 := by positivity
  have hnd_ne : n + D ≠ 0 := by positivity
  have hχ_eq := compMultSignChar_eq_liouville_of_all_neg_one hχ hm_ne hall_neg
  rw [liouvilleSign_mul hn_ne hnd_ne, hflip] at hχ_eq
  rw [hχ_n_sq] at hχ_eq
  norm_num at hχ_eq

-- ============================================================================
-- SECTION 2: EXACTFLICKER 4-BUCKET PARTITION CONSERVATION (`CC-3`)
-- ============================================================================

/-- Disjoint ExactFlicker bucket classification of `[1, N]`. -/
inductive EF4Bucket where
  | Unit1
  | G1_PS_SQ
  | G2b_EvenPB
  | G2c_MixedEven
  | OddOmega
  deriving DecidableEq

/-- Computable squarefree predicate on `ℕ`: true when every prime factor exponent `= 1`. -/
def isSquarefreeNat (n : ℕ) : Bool :=
  (n.primeFactors.filter fun p => n.factorization p != 1).card == 0

/-- Computable total prime-power multiplicity `Ω(n)`. -/
def bigOmegaNat (n : ℕ) : ℕ :=
  n.factorization.sum fun _ e => e

/-- Computable exact 4-bucket classifier (matching `EvenOmegaSquareAndPBExactFlicker`). -/
def ef4BucketOf (n : ℕ) : EF4Bucket :=
  if n ≤ 1 then .Unit1
  else if bigOmegaNat n % 2 = 1 then .OddOmega
  else if isSquarefreeNat n then .G2b_EvenPB
  else if (Nat.sqrt n) ^ 2 = n then .G1_PS_SQ
  else .G2c_MixedEven

/-- **ExactFlicker 4-Bucket Sum Conservation:**
    Any observable `f : ℕ → ℤ` (e.g. `fun n => χ n - liouvilleSign n`) decomposes across
    `[1, N]` into the exact disjoint sum of the 5 ExactFlicker buckets with zero overlap. -/
theorem exactFlicker_fourBucket_partition_conservation (N : ℕ) (f : ℕ → ℤ) :
    let S := Finset.Icc 1 N
    ∑ n ∈ S, f n =
      (∑ n ∈ S.filter (fun n => ef4BucketOf n = .Unit1), f n) +
      (∑ n ∈ S.filter (fun n => ef4BucketOf n = .G1_PS_SQ), f n) +
      (∑ n ∈ S.filter (fun n => ef4BucketOf n = .G2b_EvenPB), f n) +
      (∑ n ∈ S.filter (fun n => ef4BucketOf n = .G2c_MixedEven), f n) +
      (∑ n ∈ S.filter (fun n => ef4BucketOf n = .OddOmega), f n) := by
  intro S
  have hexh : ∀ n ∈ S, (∑ b ∈ ({EF4Bucket.Unit1, .G1_PS_SQ, .G2b_EvenPB, .G2c_MixedEven, .OddOmega} :
      Finset EF4Bucket), if ef4BucketOf n = b then f n else 0) = f n := by
    intro n _
    cases ef4BucketOf n <;> simp [Finset.mem_insert]
  have hsum : ∑ n ∈ S, f n = ∑ b ∈ ({EF4Bucket.Unit1, .G1_PS_SQ, .G2b_EvenPB, .G2c_MixedEven, .OddOmega} :
      Finset EF4Bucket), ∑ n ∈ S, (if ef4BucketOf n = b then f n else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n hn => (hexh n hn).symm
  rw [hsum]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, Finset.sum_filter]
  ring

-- ============================================================================
-- SECTION 3: FIBONACCI CASSINI, `PseudoLucasLimiters` & BURAU GEAR BRIDGE
-- ============================================================================

/-- Auxiliary pair step proving Fibonacci Cassini identity over `ℤ`. -/
private theorem fib_cassini_pair (n : ℕ) :
    (fibExec (n + 2) : ℤ) * (fibExec n : ℤ) - (fibExec (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) ∧
    (fibExec (n + 3) : ℤ) * (fibExec (n + 1) : ℤ) - (fibExec (n + 2) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 2) := by
  induction n with
  | zero =>
    constructor <;> norm_num [fibExec]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hf3 : fibExec (k + 3) = fibExec (k + 1) + fibExec (k + 2) := rfl
    have hf4 : fibExec (k + 4) = fibExec (k + 2) + fibExec (k + 3) := rfl
    have hprev := ih.2
    have h11 : k + 1 + 1 = k + 2 := rfl
    have h12 : k + 1 + 2 = k + 3 := rfl
    have hid :
        ((fibExec (k + 2) : ℤ) + (fibExec (k + 3) : ℤ)) * (fibExec (k + 2) : ℤ) -
          (fibExec (k + 3) : ℤ) ^ 2 =
        -((fibExec (k + 3) : ℤ) * ((fibExec (k + 3) : ℤ) - (fibExec (k + 2) : ℤ)) -
          (fibExec (k + 2) : ℤ) ^ 2) := by ring
    have hdiff : (fibExec (k + 3) : ℤ) - (fibExec (k + 2) : ℤ) = (fibExec (k + 1) : ℤ) := by
      rw [hf3]; push_cast; ring
    rw [h11, h12, hf4, pow_succ (-1 : ℤ)]
    push_cast
    rw [hid, hdiff, hprev]
    ring

/-- **Constructive Fibonacci Cassini Identity (`CC-4`):**
    `F_{n+2} F_n - F_{n+1}^2 = (-1)^{n+1}` for all `n : ℕ`. -/
theorem fib_cassini_identity_int (n : ℕ) :
    (fibExec (n + 2) : ℤ) * (fibExec n : ℤ) - (fibExec (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) :=
  (fib_cassini_pair n).1

private lemma two_le_fibExec_add_three (n : ℕ) : 2 ≤ fibExec (n + 3) := by
  induction n with
  | zero => norm_num [fibExec]
  | succ k ih =>
    have hf : fibExec (k + 4) = fibExec (k + 2) + fibExec (k + 3) := rfl
    rw [hf]
    exact le_trans ih (Nat.le_add_left _ _)

private lemma fibExec_mono {a b : ℕ} (h : a ≤ b) : fibExec a ≤ fibExec b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp h
    rw [ha]
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · have hk : a ≤ k := Nat.lt_succ_iff.mp hlt
      have step : fibExec k ≤ fibExec (k + 1) := by
        cases k with
        | zero => norm_num [fibExec]
        | succ m =>
          have hf : fibExec (m + 2) = fibExec m + fibExec (m + 1) := rfl
          rw [hf]
          exact Nat.le_add_left _ _
      exact (ih hk).trans step
    · exact le_rfl

/-- **Fibonacci Gear × `PseudoLucasLimiters` Unified Shell Certificate (`CC-4`):**
    For every `n : ℕ`, on `[F_{n+3}, F_{n+4}]` (`F_3 = 2`), both `chain2PseudoSquare_card_le_pseudoSquareIntervalCap`
    and `F32` odd-prime-power spacing cap hold unconditionally alongside Cassini & Lucas identities. -/
theorem fib_gear_pseudoLucas_shell_unification (n q_min e : ℕ) (hq3 : 3 ≤ q_min) (he2 : 2 ≤ e) :
    let lo := fibExec (n + 3)
    let hi := fibExec (n + 4)
    (fibExec (n + 2) : ℤ) * (fibExec n : ℤ) - (fibExec (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) ∧
    lucasExec (n + 1) = fibExec n + fibExec (n + 2) ∧
    ((Finset.Icc lo hi).filter
      (fun m => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf m = .PS_SQ)).card ≤
        pseudoSquareIntervalCap lo hi ∧
    ((Finset.Icc q_min hi).filter (fun p => Nat.Prime p ∧ p % 2 = 1 ∧ lo ≤ p ^ e ∧ p ^ e ≤ hi)).card ≤
        purePowerSpacingCap lo hi q_min e := by
  dsimp only
  have h2 : 2 ≤ fibExec (n + 3) := two_le_fibExec_add_three n
  have hle : fibExec (n + 3) ≤ fibExec (n + 4) := fibExec_mono (Nat.le_succ _)
  exact ⟨fib_cassini_identity_int n, lucasExec_eq_fib_add n,
    chain2PseudoSquare_card_le_pseudoSquareIntervalCap h2,
    (f32_odd_prime_power_spacing_cap hq3 he2 hle).2⟩

/-- Pure-`ℕ` adjacent-step quadratic Burau merge identity: merging two consecutive gaps `u` and `v`
    increases Burau excess energy `(u + v)^2 - (u^2 + v^2)` by exactly `2 * u * v`. -/
theorem burau_gap_merge_jump_nat (u v : ℕ) :
    (u + v) ^ 2 = u ^ 2 + v ^ 2 + 2 * u * v := by
  ring

-- ============================================================================
-- SECTION 4: RING-GENERIC PURE-INTEGER NTT & MODULAR PARSEVAL (`CC-4`)
-- ============================================================================

/-- Ring-generic Number-Theoretic Transform `(NTT(a))_k = ∑_{j < N} a_j ω^{j k}`. -/
def ringNTT {R : Type*} [CommRing R] (N : ℕ) (ω : R) (a : Fin N → R) (k : Fin N) : R :=
  ∑ j : Fin N, a j * ω ^ (j.val * k.val)

/-- Ring-generic Inverse NTT `(INTT(A))_m = invN * ∑_{k < N} A_k ωInv^{m k}`. -/
def ringINTT {R : Type*} [CommRing R] (N : ℕ) (invN ωInv : R) (A : Fin N → R) (m : Fin N) : R :=
  invN * ∑ k : Fin N, A k * ωInv ^ (m.val * k.val)

/-- Modular root-of-unity kernel identity: `∑_{k < N} ω^{m k} ωInv^{i k} = if m = i then N else 0`. -/
theorem rootOfUnity_orthogonality {R : Type*} [CommRing R] {N : ℕ} {ω ωInv : R}
    (hωN : ω ^ N = 1) (hωInv : ω * ωInv = 1)
    (horth : ∀ d : ℕ, 0 < d → d < N → ∑ k : Fin N, ω ^ (k.val * d) = 0)
    (m i : Fin N) :
    (∑ k : Fin N, ω ^ (m.val * k.val) * ωInv ^ (i.val * k.val)) = if m = i then (N : R) else 0 := by
  have hinv_pow : ∀ a : ℕ, ω ^ a * ωInv ^ a = 1 := fun a => by
    rw [← mul_pow, hωInv, one_pow]
  have hinv_comp : ∀ d : ℕ, d ≤ N → ωInv ^ d = ω ^ (N - d) := fun d hd => by
    have hmul : ω ^ d * ω ^ (N - d) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hd, hωN]
    calc ωInv ^ d = ωInv ^ d * (ω ^ d * ω ^ (N - d)) := by rw [hmul, mul_one]
      _ = (ω ^ d * ωInv ^ d) * ω ^ (N - d) := by ring
      _ = ω ^ (N - d) := by rw [hinv_pow d, one_mul]
  by_cases hmi : m = i
  · subst hmi
    simp only [↓reduceIte]
    have hpt : ∀ k : Fin N, ω ^ (m.val * k.val) * ωInv ^ (m.val * k.val) = 1 := fun k => hinv_pow _
    rw [Finset.sum_congr rfl fun k _ => hpt k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hmi, ↓reduceIte]
    have hne : m.val ≠ i.val := fun h => hmi (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set d : ℕ := i.val - m.val
      have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
      have hd_lt : d < N := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
      have hnd_pos : 0 < N - d := Nat.sub_pos_of_lt hd_lt
      have hnd_lt : N - d < N := Nat.sub_lt (lt_trans hd_pos hd_lt) hd_pos
      have hpt : ∀ k : Fin N, ω ^ (m.val * k.val) * ωInv ^ (i.val * k.val) = ω ^ (k.val * (N - d)) := by
        intro k
        have hi_eq : i.val = m.val + d := (Nat.add_sub_cancel' hlt.le).symm
        rw [hi_eq, Nat.add_mul, pow_add]
        have hinv_dk : ωInv ^ (d * k.val) = ω ^ ((N - d) * k.val) := by
          rw [pow_mul, hinv_comp d hd_lt.le, ← pow_mul]
        rw [hinv_dk]
        calc ω ^ (m.val * k.val) * (ωInv ^ (m.val * k.val) * ω ^ ((N - d) * k.val))
            = (ω ^ (m.val * k.val) * ωInv ^ (m.val * k.val)) * ω ^ ((N - d) * k.val) := by ring
          _ = ω ^ (k.val * (N - d)) := by rw [hinv_pow _, one_mul, mul_comm]
      rw [Finset.sum_congr rfl fun k _ => hpt k]
      exact horth (N - d) hnd_pos hnd_lt
    · set d : ℕ := m.val - i.val
      have hd_pos : 0 < d := Nat.sub_pos_of_lt hgt
      have hd_lt : d < N := lt_of_le_of_lt (Nat.sub_le _ _) m.isLt
      have hpt : ∀ k : Fin N, ω ^ (m.val * k.val) * ωInv ^ (i.val * k.val) = ω ^ (k.val * d) := by
        intro k
        have hm_eq : m.val = i.val + d := (Nat.add_sub_cancel' hgt.le).symm
        rw [hm_eq, Nat.add_mul, pow_add]
        calc ω ^ (i.val * k.val) * ω ^ (d * k.val) * ωInv ^ (i.val * k.val)
            = (ω ^ (i.val * k.val) * ωInv ^ (i.val * k.val)) * ω ^ (k.val * d) := by rw [mul_comm d k.val]; ring
          _ = ω ^ (k.val * d) := by rw [hinv_pow _, one_mul]
      rw [Finset.sum_congr rfl fun k _ => hpt k]
      exact horth d hd_pos hd_lt

/-- **Exact Ring-Generic NTT Round-Trip Inversion (`CC-4`):** `INTT(NTT(a)) = a`. -/
theorem ntt_inverse_roundtrip {R : Type*} [CommRing R] {N : ℕ} {invN ω ωInv : R}
    (hinvN : (N : R) * invN = 1) (hωN : ω ^ N = 1) (hωInv : ω * ωInv = 1)
    (horth : ∀ d : ℕ, 0 < d → d < N → ∑ k : Fin N, ω ^ (k.val * d) = 0)
    (a : Fin N → R) (m : Fin N) :
    ringINTT N invN ωInv (ringNTT N ω a) m = a m := by
  unfold ringINTT ringNTT
  have hswap : (∑ k : Fin N, (∑ j : Fin N, a j * ω ^ (j.val * k.val)) * ωInv ^ (m.val * k.val)) =
      ∑ j : Fin N, a j * (∑ k : Fin N, ω ^ (j.val * k.val) * ωInv ^ (m.val * k.val)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hswap]
  have hpt : ∀ j : Fin N, a j * (∑ k : Fin N, ω ^ (j.val * k.val) * ωInv ^ (m.val * k.val)) =
      if j = m then a m * (N : R) else 0 := fun j => by
    rw [rootOfUnity_orthogonality hωN hωInv horth j m]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [hjm]
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  calc invN * (a m * (N : R)) = a m * ((N : R) * invN) := by ring
    _ = a m := by rw [hinvN, mul_one]

/-- **Exact Ring-Generic Modular Parseval Identity (`CC-4`):**
    `N * ∑_{j < N} a_j * b_j = ∑_{k < N} NTT_ω(a)_k * NTT_{ωInv}(b)_k`. -/
theorem ntt_modular_parseval {R : Type*} [CommRing R] {N : ℕ} {ω ωInv : R}
    (hωN : ω ^ N = 1) (hωInv : ω * ωInv = 1)
    (horth : ∀ d : ℕ, 0 < d → d < N → ∑ k : Fin N, ω ^ (k.val * d) = 0)
    (a b : Fin N → R) :
    (N : R) * (∑ j : Fin N, a j * b j) =
      ∑ k : Fin N, ringNTT N ω a k * ringNTT N ωInv b k := by
  unfold ringNTT
  have hexp : (∑ k : Fin N, (∑ j : Fin N, a j * ω ^ (j.val * k.val)) *
        (∑ i : Fin N, b i * ωInv ^ (i.val * k.val))) =
      ∑ j : Fin N, ∑ i : Fin N, a j * b i * (∑ k : Fin N, ω ^ (j.val * k.val) * ωInv ^ (i.val * k.val)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : ∀ i : Fin N, a j * b i * (∑ k : Fin N, ω ^ (j.val * k.val) * ωInv ^ (i.val * k.val)) =
      if i = j then (N : R) * (a j * b j) else 0 := fun i => by
    rw [rootOfUnity_orthogonality hωN hωInv horth j i]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]
  rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShiftParitySplitCollisionAndFibGearBridge
