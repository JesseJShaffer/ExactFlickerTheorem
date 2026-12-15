import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Peg Board Points #40–#41 — OEIS A228304 Hankel Determinants Modulo Odd Primes

Unconditional pure-discrete Lean 4.36 proof matching upstream:
- `FormalConjectures/OEIS/228304.lean`
  - `OeisA228304.a`
  - `OeisA228304.c`
  - `OeisA228304.conjecture_1` (Point #40)
  - `OeisA228304.conjecture_2` (Point #41)

Proof overview:
1. Map the `p × p` Hankel matrices into `ZMod p` via `Int.castRingHom (ZMod p)`.
2. For any odd prime `p` and `r < p`, Lucas's theorem (`Choose.choose_modEq_choose_mod_mul_choose_div_nat`)
   vanishes all binomial terms with `r < k < p` and pairs `k ∈ [0, r]` against `p + k ∈ [p, p + r]`
   with opposite sign `(-1)^(p + k) = -(-1)^k`, giving `a (p + r) = 0` and `c (p + r) = 0` in `ZMod p`.
3. On the anti-diagonal `i + j = p - 1`, `((p - 1).choose k : ZMod p) = (-1)^k` gives
   `a (p - 1) = 1` and `c (p - 1) = (-1)^((p - 1) / 2)` in `ZMod p`.
4. Induction via Laplace column expansion along the last column evaluates any anti-triangular matrix
   with constant anti-diagonal `d` as `(-1)^(n * (n - 1) / 2) * d ^ n`, closing both congruences.
-/

namespace OeisA228304

open Matrix

/-- Alternating sum of fourth powers of binomial coefficients:
$$a(n) = \sum_{k=0}^n \binom{n}{k}^4 (-1)^k.$$ -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 4

/-- Companion sequence:
$$c(n) = \sum_{k=0}^n (-1)^k \binom{n}{k}^2 \binom{2k}{k} \binom{2(n-k)}{n-k}.$$ -/
def c (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((2 * k).choose k : ℤ) *
      ((2 * (n - k)).choose (n - k) : ℤ)

private lemma nat_tri_step (n : ℕ) :
    n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  have h1 : n + n * (n - 1) / 2 = (2 * n + n * (n - 1)) / 2 := by
    rw [Nat.mul_add_div (by norm_num : 0 < 2)]
  rw [h1]
  congr 1
  cases n with
  | zero => rfl
  | succ m =>
    change 2 * (m + 1) + (m + 1) * m = (m + 2) * (m + 1)
    ring

private lemma det_antiTriangular {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) R) (d : R),
      (∀ i j : Fin n, n ≤ i.val + j.val → M i j = 0) →
      (∀ i j : Fin n, i.val + j.val + 1 = n → M i j = d) →
      M.det = (-1 : R) ^ (n * (n - 1) / 2) * d ^ n
  | 0, M, d, _, _ => by
    simp [Matrix.det_fin_zero]
  | n + 1, M, d, hzero, hdiag => by
    rw [Matrix.det_succ_column M (Fin.last n)]
    have hsingle :
        (∑ i : Fin (n + 1),
          (-1 : R) ^ ((i : ℕ) + (Fin.last n : ℕ)) * M i (Fin.last n) *
            (M.submatrix i.succAbove (Fin.last n).succAbove).det) =
        (-1 : R) ^ ((0 : Fin (n + 1)).val + (Fin.last n).val) * M 0 (Fin.last n) *
          (M.submatrix (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove).det := by
      refine Finset.sum_eq_single (0 : Fin (n + 1)) ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro i _ hi
      have hpos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
      have hge : n + 1 ≤ i.val + (Fin.last n).val := by
        simpa [Fin.val_last, Nat.add_comm] using Nat.add_le_add_left hpos n
      rw [hzero i (Fin.last n) hge, mul_zero, zero_mul]
    rw [hsingle]
    have hval0 : (0 : Fin (n + 1)).val + (Fin.last n).val = n := by
      simp [Fin.val_last]
    have hd0 : M 0 (Fin.last n) = d := by
      apply hdiag
      simp [Fin.val_last]
    have hsub_zero :
        ∀ i j : Fin n, n ≤ i.val + j.val →
          (M.submatrix (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove) i j = 0 := by
      intro i j hij
      apply hzero
      simp only [Fin.succAbove_zero, Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]
      linarith
    have hsub_diag :
        ∀ i j : Fin n, i.val + j.val + 1 = n →
          (M.submatrix (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove) i j = d := by
      intro i j hij
      apply hdiag
      simp only [Fin.succAbove_zero, Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]
      linarith
    have ih := det_antiTriangular n
      (M.submatrix (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove) d hsub_zero hsub_diag
    rw [hval0, hd0, ih]
    have htri : n + n * (n - 1) / 2 = (n + 1) * n / 2 := nat_tri_step n
    calc
      (-1 : R) ^ n * d * ((-1 : R) ^ (n * (n - 1) / 2) * d ^ n)
          = ((-1 : R) ^ n * (-1 : R) ^ (n * (n - 1) / 2)) * (d * d ^ n) := by ring
      _ = (-1 : R) ^ (n + n * (n - 1) / 2) * d ^ (n + 1) := by rw [← pow_add, ← pow_succ']
      _ = (-1 : R) ^ ((n + 1) * n / 2) * d ^ (n + 1) := by rw [htri]

private lemma neg_one_pow_even {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ (2 * k) = 1 := by
  rw [pow_mul]
  norm_num

private lemma neg_one_pow_odd {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, neg_one_pow_even, one_mul]

private lemma sum_neg_one_pow_odd {R : Type*} [CommRing R] :
    ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m + 1), (-1 : R) ^ k = 1
  | 0 => by simp
  | m + 1 => by
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, sum_neg_one_pow_odd m]
    have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [h1, neg_one_pow_odd, neg_one_pow_even]
    ring

private lemma odd_prime_eq {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    p = 2 * ((p - 1) / 2) + 1 := by
  rcases hp.eq_two_or_odd with rfl | hmod
  · exact absurd rfl hodd
  · have h1 : p % 2 = 1 := hmod
    have h2 : (p - 1) % 2 = 0 := by
      have hp1 : 1 ≤ p := hp.one_le
      have hdiv := Nat.div_add_mod p 2
      rw [h1] at hdiv
      have hsub : p - 1 = 2 * (p / 2) := by
        have := congrArg (· - 1) hdiv
        simpa [Nat.add_sub_cancel] using this.symm
      rw [hsub]
      exact Nat.mul_mod_right 2 (p / 2)
    have hdiv2 := Nat.div_add_mod (p - 1) 2
    rw [h2, Nat.add_zero] at hdiv2
    have hp1 : 1 ≤ p := hp.one_le
    rw [hdiv2, Nat.sub_add_cancel hp1]

private lemma choose_pred_cast_zmod {p : ℕ} [Fact p.Prime] :
    ∀ {k : ℕ}, k < p → ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have hp : p.Prime := Fact.out
    have hk' : k < p := Nat.lt_of_succ_lt hk
    have ih := choose_pred_cast_zmod hk'
    have hrec : (p - 1).choose (k + 1) * (k + 1) = (p - 1).choose k * (p - 1 - k) := by
      have h1 := Nat.choose_succ_right_eq (p - 1) k
      simpa [Nat.mul_comm] using h1
    have hcast := congrArg (fun t : ℕ => (t : ZMod p)) hrec
    simp only [Nat.cast_mul] at hcast
    have hsub_add : (p - 1 - k) + (k + 1) = p := by
      have hp2 : k ≤ p - 1 := Nat.le_sub_one_of_lt hk'
      calc
        (p - 1 - k) + (k + 1) = (p - 1 - k + k) + 1 := by ring
        _ = (p - 1) + 1 := by rw [Nat.sub_add_cancel hp2]
        _ = p := Nat.sub_add_cancel hp.one_le
    have hsub_cast : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      have h0 : (((p - 1 - k) + (k + 1) : ℕ) : ZMod p) = 0 := by
        rw [hsub_add, ZMod.natCast_self]
      rw [Nat.cast_add] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hndvd : ¬ p ∣ k + 1 := fun hdvd =>
      Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos k) hdvd) hk
    rw [hsub_cast, ih] at hcast
    set diff : ZMod p := ((p - 1).choose (k + 1) : ZMod p) - (-1 : ZMod p) ^ (k + 1)
    have hmul : diff * ((k + 1 : ℕ) : ZMod p) = 0 := by
      dsimp only [diff]
      rw [sub_mul, hcast, pow_succ']
      ring
    have hval : ((diff.val * (k + 1) : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hmul
    have hdvd : p ∣ diff.val * (k + 1) := (ZMod.natCast_eq_zero_iff _ p).mp hval
    have hdvd_diff : p ∣ diff.val := (hp.dvd_mul.mp hdvd).resolve_right hndvd
    have hdiff0 : diff = 0 := by
      rw [← ZMod.natCast_zmod_val diff]
      exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd_diff
    exact sub_eq_zero.mp hdiff0

private lemma choose_cast_zmod_lucas {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    (n.choose k : ZMod p) = ((n % p).choose (k % p) : ZMod p) * ((n / p).choose (k / p) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  simpa [Nat.cast_mul] using h

private lemma choose_add_prime_lt {p : ℕ} [Fact p.Prime] {r k : ℕ} (hr : r < p) (hk : k < p) :
    ((p + r).choose k : ZMod p) = (r.choose k : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [choose_cast_zmod_lucas (p := p) (p + r) k]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hk,
    Nat.add_div_left r hp, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hk]
  simp

private lemma choose_add_prime_add {p : ℕ} [Fact p.Prime] {r j : ℕ} (hr : r < p) (hj : j < p) :
    ((p + r).choose (p + j) : ZMod p) = (r.choose j : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [choose_cast_zmod_lucas (p := p) (p + r) (p + j)]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr, Nat.add_mod_left, Nat.mod_eq_of_lt hj,
    Nat.add_div_left r hp, Nat.div_eq_of_lt hr, Nat.add_div_left j hp, Nat.div_eq_of_lt hj]
  simp

private lemma centralBinom_cast_zmod_zero {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hge : p ≤ 2 * k) (hk : k < p) :
    ((2 * k).choose k : ZMod p) = 0 := by
  rw [choose_cast_zmod_lucas (p := p) (2 * k) k]
  have hmod : (2 * k) % p = 2 * k - p := by
    have h1 : 2 * k = p + (2 * k - p) := (Nat.add_sub_of_le hge).symm
    have hlt : 2 * k - p < p := by
      have h2 : 2 * k < p + p := by
        calc
          2 * k = k + k := by ring
          _ < p + p := Nat.add_lt_add hk hk
      exact Nat.sub_lt_left_of_lt_add hge h2
    conv_lhs => rw [h1]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  have hlt_k : 2 * k - p < k := by
    have h2 : 2 * k < k + p := by
      calc
        2 * k = k + k := by ring
        _ < k + p := Nat.add_lt_add_left hk k
    exact Nat.sub_lt_left_of_lt_add hge (by simpa [Nat.add_comm] using h2)
  rw [hmod, Nat.mod_eq_of_lt hk, Nat.choose_eq_zero_of_lt hlt_k]
  simp

private lemma centralBinom_add_prime_cast_zmod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((2 * (p + k)).choose (p + k) : ZMod p) = 2 * ((2 * k).choose k : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  by_cases hlt : 2 * k < p
  · rw [choose_cast_zmod_lucas (p := p) (2 * (p + k)) (p + k)]
    have heq : 2 * (p + k) = 2 * k + p * 2 := by ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt,
      Nat.add_mod_left, Nat.mod_eq_of_lt hk,
      Nat.add_div_left k hp, Nat.div_eq_of_lt hk]
    simp [mul_comm]
  · have hge : p ≤ 2 * k := Nat.le_of_not_lt hlt
    rw [centralBinom_cast_zmod_zero hge hk, mul_zero]
    rw [choose_cast_zmod_lucas (p := p) (2 * (p + k)) (p + k)]
    have hu_lt_k : 2 * k - p < k := by
      have h2 : 2 * k < p + k := by
        calc
          2 * k = k + k := by ring
          _ < p + k := Nat.add_lt_add_right hk k
      exact Nat.sub_lt_left_of_lt_add hge h2
    have hu_lt_p : 2 * k - p < p := Nat.lt_trans hu_lt_k hk
    have heq : 2 * (p + k) = (2 * k - p) + p * 3 := by
      have h1 : p + (2 * k - p) = 2 * k := Nat.add_sub_of_le hge
      linarith
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt_p,
      Nat.add_mod_left, Nat.mod_eq_of_lt hk, Nat.choose_eq_zero_of_lt hu_lt_k]
    simp

private lemma a_add_prime_cast_zmod {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {r : ℕ} (hr : r < p) :
    ((a (p + r) : ℤ) : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold a
  push_cast
  have hlen : p + r + 1 = p + (r + 1) := by ring
  rw [hlen, Finset.sum_range_add]
  have hsplit : p = (r + 1) + (p - (r + 1)) := (Nat.add_sub_of_le hr).symm
  have hfirst :
      ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (((p + r).choose k : ℕ) : ZMod p) ^ 4 =
      ∑ k ∈ Finset.range (r + 1), (-1 : ZMod p) ^ k * ((r.choose k : ℕ) : ZMod p) ^ 4 := by
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_range_add]
    have htail :
        ∑ t ∈ Finset.range (p - (r + 1)),
          (-1 : ZMod p) ^ (r + 1 + t) * (((p + r).choose (r + 1 + t) : ℕ) : ZMod p) ^ 4 = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hlt_p : r + 1 + t < p := by
        have ht' : t < p - (r + 1) := Finset.mem_range.mp ht
        have := Nat.add_lt_add_left ht' (r + 1)
        rwa [Nat.add_sub_of_le hr] at this
      have hgt_r : r < r + 1 + t := Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_right _ _)
      rw [choose_add_prime_lt hr hlt_p, Nat.choose_eq_zero_of_lt hgt_r]
      simp
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt_p : k < p := Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hr
    rw [choose_add_prime_lt hr hk_lt_p]
  have hsecond :
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ZMod p) ^ (p + j) * (((p + r).choose (p + j) : ℕ) : ZMod p) ^ 4 =
      -(∑ j ∈ Finset.range (r + 1), (-1 : ZMod p) ^ j * ((r.choose j : ℕ) : ZMod p) ^ 4) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt_p : j < p := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hr
    rw [choose_add_prime_add hr hj_lt_p, pow_add]
    have hp_odd : (-1 : ZMod p) ^ p = -1 := by
      rw [odd_prime_eq hp hodd]
      exact neg_one_pow_odd _
    rw [hp_odd]
    ring
  rw [hfirst, hsecond, add_neg_cancel]

private lemma a_pred_cast_zmod {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ((a (p - 1) : ℤ) : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold a
  push_cast
  have hlen : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [hlen]
  have hsum :
      ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (((p - 1).choose k : ℕ) : ZMod p) ^ 4 =
      ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [choose_pred_cast_zmod (Finset.mem_range.mp hk)]
    have h4 : ((-1 : ZMod p) ^ k) ^ 4 = 1 := by
      rw [← pow_mul, show k * 4 = 2 * (2 * k) by ring, neg_one_pow_even]
    rw [h4, mul_one]
  rw [hsum, odd_prime_eq hp hodd]
  exact sum_neg_one_pow_odd _

private lemma c_add_prime_cast_zmod {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {r : ℕ} (hr : r < p) :
    ((c (p + r) : ℤ) : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold c
  push_cast
  have hlen : p + r + 1 = p + (r + 1) := by ring
  rw [hlen, Finset.sum_range_add]
  have hsplit : p = (r + 1) + (p - (r + 1)) := (Nat.add_sub_of_le hr).symm
  have hfirst :
      ∑ k ∈ Finset.range p,
        (-1 : ZMod p) ^ k * (((p + r).choose k : ℕ) : ZMod p) ^ 2 *
          (((2 * k).choose k : ℕ) : ZMod p) *
          (((2 * (p + r - k)).choose (p + r - k) : ℕ) : ZMod p) =
      ∑ k ∈ Finset.range (r + 1),
        (-1 : ZMod p) ^ k * ((r.choose k : ℕ) : ZMod p) ^ 2 *
          (((2 * k).choose k : ℕ) : ZMod p) *
          (2 * (((2 * (r - k)).choose (r - k) : ℕ) : ZMod p)) := by
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_range_add]
    have htail :
        ∑ t ∈ Finset.range (p - (r + 1)),
          (-1 : ZMod p) ^ (r + 1 + t) * (((p + r).choose (r + 1 + t) : ℕ) : ZMod p) ^ 2 *
            (((2 * (r + 1 + t)).choose (r + 1 + t) : ℕ) : ZMod p) *
            (((2 * (p + r - (r + 1 + t))).choose (p + r - (r + 1 + t)) : ℕ) : ZMod p) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hlt_p : r + 1 + t < p := by
        have ht' : t < p - (r + 1) := Finset.mem_range.mp ht
        have := Nat.add_lt_add_left ht' (r + 1)
        rwa [Nat.add_sub_of_le hr] at this
      have hgt_r : r < r + 1 + t := Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_right _ _)
      rw [choose_add_prime_lt hr hlt_p, Nat.choose_eq_zero_of_lt hgt_r]
      simp
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le_r : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hk_lt_p : k < p := Nat.lt_of_le_of_lt hk_le_r hr
    have hrk_lt_p : r - k < p := Nat.lt_of_le_of_lt (Nat.sub_le r k) hr
    have hsub : p + r - k = p + (r - k) := Nat.add_sub_assoc hk_le_r p
    rw [choose_add_prime_lt hr hk_lt_p, hsub, centralBinom_add_prime_cast_zmod hrk_lt_p]
  have hsecond :
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ZMod p) ^ (p + j) * (((p + r).choose (p + j) : ℕ) : ZMod p) ^ 2 *
          (((2 * (p + j)).choose (p + j) : ℕ) : ZMod p) *
          (((2 * (p + r - (p + j))).choose (p + r - (p + j)) : ℕ) : ZMod p) =
      -(∑ j ∈ Finset.range (r + 1),
        (-1 : ZMod p) ^ j * ((r.choose j : ℕ) : ZMod p) ^ 2 *
          (((2 * j).choose j : ℕ) : ZMod p) *
          (2 * (((2 * (r - j)).choose (r - j) : ℕ) : ZMod p))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt_p : j < p := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hr
    have hsub : p + r - (p + j) = r - j := Nat.add_sub_add_left p r j
    rw [choose_add_prime_add hr hj_lt_p, centralBinom_add_prime_cast_zmod hj_lt_p, hsub, pow_add]
    have hp_odd : (-1 : ZMod p) ^ p = -1 := by
      rw [odd_prime_eq hp hodd]
      exact neg_one_pow_odd _
    rw [hp_odd]
    ring
  rw [hfirst, hsecond, add_neg_cancel]

private lemma c_pred_cast_zmod {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ((c (p - 1) : ℤ) : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  set m : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * m + 1 := odd_prime_eq hp hodd
  have hpred : p - 1 = 2 * m := by
    rw [hp_eq]
    exact Nat.add_sub_cancel (2 * m) 1
  unfold c
  push_cast
  have hlen : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [hlen]
  have hm_lt : m < p := by linarith
  have hsingle :
      ∑ k ∈ Finset.range p,
        (-1 : ZMod p) ^ k * (((p - 1).choose k : ℕ) : ZMod p) ^ 2 *
          (((2 * k).choose k : ℕ) : ZMod p) *
          (((2 * (p - 1 - k)).choose (p - 1 - k) : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ m * (((p - 1).choose m : ℕ) : ZMod p) ^ 2 *
        (((2 * m).choose m : ℕ) : ZMod p) *
        (((2 * (p - 1 - m)).choose (p - 1 - m) : ℕ) : ZMod p) := by
    refine Finset.sum_eq_single m ?_ (fun h => absurd (Finset.mem_range.mpr hm_lt) h)
    intro k hk hne
    have hk_lt : k < p := Finset.mem_range.mp hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcomp_ge : p ≤ 2 * (p - 1 - k) := by
        have hk_le : k ≤ 2 * m := by linarith
        rw [hpred]
        have hkm : m + 1 ≤ 2 * m - k := by
          have h1 : m + 1 + k ≤ 2 * m := by linarith
          exact Nat.le_sub_of_add_le h1
        linarith
      have hcomp_lt : p - 1 - k < p := by
        exact Nat.lt_of_le_of_lt (Nat.sub_le (p - 1) k) (Nat.sub_lt hp.pos (by norm_num))
      rw [centralBinom_cast_zmod_zero hcomp_ge hcomp_lt, mul_zero]
    · have hge : p ≤ 2 * k := by linarith
      rw [centralBinom_cast_zmod_zero hge hk_lt, mul_zero, zero_mul]
  rw [hsingle]
  have hsub_m : p - 1 - m = m := by
    rw [hpred]
    have : m + m = 2 * m := by ring
    rw [← this, Nat.add_sub_cancel]
  rw [hsub_m, ← hpred, choose_pred_cast_zmod hm_lt]
  have h4 : ((-1 : ZMod p) ^ m) ^ 2 * (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m = 1 := by
    calc
      ((-1 : ZMod p) ^ m) ^ 2 * (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m
          = ((-1 : ZMod p) ^ m) ^ 4 := by ring
      _ = (-1 : ZMod p) ^ (2 * (2 * m)) := by rw [← pow_mul]; congr 1; ring
      _ = 1 := neg_one_pow_even (2 * m)
  calc
    (-1 : ZMod p) ^ m * ((-1 : ZMod p) ^ m) ^ 2 * (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m
        = (-1 : ZMod p) ^ m * (((-1 : ZMod p) ^ m) ^ 2 * (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m) := by ring
    _ = (-1 : ZMod p) ^ m * 1 := by rw [h4]
    _ = (-1 : ZMod p) ^ m := mul_one _

/--
Conjecture: Let $p$ be any odd prime, and let $A(p)$ be the $p \times p$ determinant with
$(i,j)$-entry equal to $a(i+j)$ for all $i, j = 0, \dots, p-1$. Then
$A(p) \equiv (-1)^{(p-1)/2} \pmod p$.

Proved in [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    let A : Matrix (Fin p) (Fin p) ℤ := fun i j => a (i.val + j.val)
    A.det ≡ (-1 : ℤ) ^ ((p - 1) / 2) [ZMOD p] := by
  intro A
  rw [← ZMod.intCast_eq_intCast_iff]
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  change f A.det = f ((-1 : ℤ) ^ ((p - 1) / 2))
  rw [RingHom.map_det f A]
  have hzero : ∀ i j : Fin p, p ≤ i.val + j.val → (A.map f) i j = 0 := by
    intro i j hij
    change ((a (i.val + j.val) : ℤ) : ZMod p) = 0
    have hr : i.val + j.val - p < p := by
      have hi : i.val < p := i.isLt
      have hj : j.val < p := j.isLt
      have hsum : i.val + j.val < p + p := Nat.add_lt_add hi hj
      exact Nat.sub_lt_left_of_lt_add hij hsum
    have heq : i.val + j.val = p + (i.val + j.val - p) := (Nat.add_sub_of_le hij).symm
    rw [heq]
    exact a_add_prime_cast_zmod hp hodd hr
  have hdiag : ∀ i j : Fin p, i.val + j.val + 1 = p → (A.map f) i j = 1 := by
    intro i j hij
    change ((a (i.val + j.val) : ℤ) : ZMod p) = 1
    have heq : i.val + j.val = p - 1 := Nat.eq_sub_of_add_eq hij
    rw [heq]
    exact a_pred_cast_zmod hp hodd
  change (A.map f).det = f ((-1 : ℤ) ^ ((p - 1) / 2))
  rw [det_antiTriangular p (A.map f) 1 hzero hdiag, one_pow, mul_one]
  set m : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * m + 1 := odd_prime_eq hp hodd
  have htri : p * (p - 1) / 2 = 2 * (m * m) + m := by
    have hpred : p - 1 = 2 * m := by
      rw [hp_eq]
      exact Nat.add_sub_cancel (2 * m) 1
    rw [hpred, hp_eq]
    have heq : (2 * m + 1) * (2 * m) = 2 * (2 * (m * m) + m) := by ring
    rw [heq, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  rw [htri, pow_add, neg_one_pow_even, one_mul, map_pow, map_neg, map_one]

/--
Conjecture: Let $p$ be any odd prime, and let $C(p)$ be the $p \times p$ determinant with
$(i,j)$-entry equal to $c(i+j)$ for all $i, j = 0, \dots, p-1$. Then $C(p) \equiv 1 \pmod p$.

Proved in [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
theorem conjecture_2 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    let C : Matrix (Fin p) (Fin p) ℤ := fun i j => c (i.val + j.val)
    C.det ≡ 1 [ZMOD p] := by
  intro C
  rw [← ZMod.intCast_eq_intCast_iff]
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  change f C.det = f 1
  rw [RingHom.map_det f C, map_one]
  set m : ℕ := (p - 1) / 2
  have hzero : ∀ i j : Fin p, p ≤ i.val + j.val → (C.map f) i j = 0 := by
    intro i j hij
    change ((c (i.val + j.val) : ℤ) : ZMod p) = 0
    have hr : i.val + j.val - p < p := by
      have hsum : i.val + j.val < p + p := Nat.add_lt_add i.isLt j.isLt
      exact Nat.sub_lt_left_of_lt_add hij hsum
    have heq : i.val + j.val = p + (i.val + j.val - p) := (Nat.add_sub_of_le hij).symm
    rw [heq]
    exact c_add_prime_cast_zmod hp hodd hr
  have hdiag : ∀ i j : Fin p, i.val + j.val + 1 = p → (C.map f) i j = (-1 : ZMod p) ^ m := by
    intro i j hij
    change ((c (i.val + j.val) : ℤ) : ZMod p) = (-1 : ZMod p) ^ m
    have heq : i.val + j.val = p - 1 := Nat.eq_sub_of_add_eq hij
    rw [heq]
    exact c_pred_cast_zmod hp hodd
  change (C.map f).det = 1
  rw [det_antiTriangular p (C.map f) ((-1 : ZMod p) ^ m) hzero hdiag]
  have hp_eq : p = 2 * m + 1 := odd_prime_eq hp hodd
  have htri : p * (p - 1) / 2 = 2 * (m * m) + m := by
    have hpred : p - 1 = 2 * m := by
      rw [hp_eq]
      exact Nat.add_sub_cancel (2 * m) 1
    rw [hpred, hp_eq]
    have heq : (2 * m + 1) * (2 * m) = 2 * (2 * (m * m) + m) := by ring
    rw [heq, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  rw [htri, ← pow_mul, ← pow_add, hp_eq]
  have heven : 2 * (m * m) + m + m * (2 * m + 1) = 2 * (2 * (m * m) + m) := by ring
  rw [heven, neg_one_pow_even]

end OeisA228304
