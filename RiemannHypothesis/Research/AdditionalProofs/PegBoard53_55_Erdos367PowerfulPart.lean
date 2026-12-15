import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic

/-!
# Peg Board Points #53–#55 — Erdős Problem 367 (`2`-Full Part Consecutive Products)

Unconditional Lean 4.36 proofs of the three solved targets from
`FormalConjectures/ErdosProblems/367.lean`:
- Point `#53`: `Erdos367.erdos_367.variants.k_le_two`
- Point `#54`: `Erdos367.erdos_367.variants.k_ge_three_lower`
- Point `#55`: `Erdos367.erdos_367.parts.ii`

Proof summary:
1. `B r n ∣ n`, so for `0 < n` we have `B 2 n ≤ n`. For `k ≤ 2` and `n ≥ 1`, every
   `m ∈ Finset.Ico n (n + k)` satisfies `B 2 m ≤ m ≤ 2 * n`, yielding
   `∏ m ∈ Finset.Ico n (n + k), B 2 m ≤ 4 * n ^ 2`.
2. Conversely, whenever `n ≠ 0` and `d ^ 2 ∣ n`, every prime factor of `d` has multiplicity at
   least `2` in `n`, so `d ^ 2 ∣ B 2 n` and hence `d ^ 2 ≤ B 2 n`.
3. Consider the Pell sequence `(pellU k, pellV k)` corresponding to `(3 + 2√2) ^ k` in `ℤ[√2]`,
   and the shifted pair `x_k = pellU k + 2 * pellV k`, `y_k = pellU k + pellV k`, satisfying
   `x_k ^ 2 + 1 = 2 * y_k ^ 2` and `x_k ≤ 7 ^ k`.
   For every odd prime `p`, Frobenius in `(ZMod p)[√2]` gives `m ∈ {p - 1, p + 1}` with
   `(3 + 2√2) ^ m ≡ 1 (mod p)`. Lifting to `(ZMod (p ^ 2))[√2]` via `(1 + z) ^ p = 1` when
   `z ^ 2 = 0` yields `(3 + 2√2) ^ (m * p) ≡ 1 (mod p ^ 2)`, hence `p ^ 2 ∣ (x_k - 1)` for
   `k = m * p ≤ 2 * p ^ 2`. Setting `n = x_k ^ 2 - 1` gives `p ^ 2 ∣ n`, `n + 1 = x_k ^ 2`,
   `n + 2 = 2 * y_k ^ 2`, so `2 * B 2 n * B 2 (n + 1) * B 2 (n + 2) ≥ p ^ 2 * n ^ 2`,
   while `n ≤ 7 ^ (4 * p ^ 2)` gives `p ^ 2 ≥ log n / (4 * log 7)`.
4. `erdos_367.parts.ii` follows from `erdos_367.variants.k_ge_three_lower` at `k = 3` since
   `Real.log n → ∞`.
-/

open Asymptotics Filter

namespace Erdos367

/--
`B r n` is the $r$-full part of $n$: the product of prime powers $p^a \| n$ with $a \geq r$.
-/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

section Helpers

private lemma B_dvd (r n : ℕ) : B r n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · have hprod : ∏ i ∈ n.factorization.support, i ^ n.factorization i = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    rw [B]
    conv_rhs => rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun i => i ^ n.factorization i)
      (Finset.filter_subset _ _)

private lemma B_pos {r n : ℕ} (hn : n ≠ 0) : 0 < B r n := by
  apply Nat.pos_of_ne_zero
  intro h0
  have hdvd := B_dvd r n
  rw [h0] at hdvd
  exact hn (zero_dvd_iff.mp hdvd)

private lemma B_le_self {r n : ℕ} (hn : 0 < n) : B r n ≤ n :=
  Nat.le_of_dvd hn (B_dvd r n)

private lemma sq_dvd_B_two {d n : ℕ} (hn : n ≠ 0) (hd : d ^ 2 ∣ n) : d ^ 2 ∣ B 2 n := by
  have hd2_ne : d ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at hd
    exact hn (zero_dvd_iff.mp hd)
  have hle : (d ^ 2).factorization ≤ n.factorization :=
    (Nat.factorization_le_iff_dvd hd2_ne hn).mpr hd
  have hprod : ∏ i ∈ (d ^ 2).factorization.support, i ^ (d ^ 2).factorization i = d ^ 2 := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hd2_ne
  conv_lhs => rw [← hprod]
  have hsub : (d ^ 2).factorization.support ⊆
      n.factorization.support.filter (fun i => 2 ≤ n.factorization i) := by
    intro p hp
    rw [Finset.mem_filter, Finsupp.mem_support_iff]
    have hp_pos : 0 < (d ^ 2).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hpow : (d ^ 2).factorization p = 2 * d.factorization p := by
      simp [Nat.factorization_pow]
    have hd_ge1 : 1 ≤ d.factorization p := by
      rw [hpow] at hp_pos
      linarith
    have h2le : 2 ≤ n.factorization p := by
      have hle_p : (d ^ 2).factorization p ≤ n.factorization p := hle p
      rw [hpow] at hle_p
      linarith
    exact ⟨by linarith, h2le⟩
  have hdvd1 : ∏ i ∈ (d ^ 2).factorization.support, i ^ (d ^ 2).factorization i ∣
      ∏ i ∈ (d ^ 2).factorization.support, i ^ n.factorization i :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow i (hle i)
  have hdvd2 : ∏ i ∈ (d ^ 2).factorization.support, i ^ n.factorization i ∣ B 2 n :=
    Finset.prod_dvd_prod_of_subset _ _ (fun i => i ^ n.factorization i) hsub
  exact dvd_trans hdvd1 hdvd2

private lemma sq_le_B_two {d n : ℕ} (hn : n ≠ 0) (hd : d ^ 2 ∣ n) : d ^ 2 ≤ B 2 n :=
  Nat.le_of_dvd (B_pos hn) (sq_dvd_B_two hn hd)

/-- The quadratic extension `R[√2]` modeled as pairs `(re, im)` with `im` scaling `√2`. -/
@[ext]
private structure Q2 (R : Type*) where
  re : R
  im : R

namespace Q2

variable {R : Type*}

instance [Zero R] : Zero (Q2 R) := ⟨⟨0, 0⟩⟩
instance [Zero R] [One R] : One (Q2 R) := ⟨⟨1, 0⟩⟩
instance [Add R] : Add (Q2 R) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance [Neg R] : Neg (Q2 R) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance [Sub R] : Sub (Q2 R) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance [Add R] [Mul R] [OfNat R 2] : Mul (Q2 R) :=
  ⟨fun x y => ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re [Zero R] : (0 : Q2 R).re = 0 := rfl
@[simp] lemma zero_im [Zero R] : (0 : Q2 R).im = 0 := rfl
@[simp] lemma one_re [Zero R] [One R] : (1 : Q2 R).re = 1 := rfl
@[simp] lemma one_im [Zero R] [One R] : (1 : Q2 R).im = 0 := rfl
@[simp] lemma add_re [Add R] (x y : Q2 R) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im [Add R] (x y : Q2 R) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re [Neg R] (x : Q2 R) : (-x).re = -x.re := rfl
@[simp] lemma neg_im [Neg R] (x : Q2 R) : (-x).im = -x.im := rfl
@[simp] lemma sub_re [Sub R] (x y : Q2 R) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im [Sub R] (x y : Q2 R) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re [Add R] [Mul R] [OfNat R 2] (x y : Q2 R) :
    (x * y).re = x.re * y.re + 2 * x.im * y.im := rfl
@[simp] lemma mul_im [Add R] [Mul R] [OfNat R 2] (x y : Q2 R) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

instance [CommRing R] : CommRing (Q2 R) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

private def ofR [CommRing R] : R →+* Q2 R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

private def sqrt2 [CommRing R] : Q2 R := ⟨0, 1⟩

private lemma sqrt2_sq [CommRing R] : (sqrt2 : Q2 R) ^ 2 = ofR 2 := by
  rw [sq]
  ext <;> simp [sqrt2, ofR]

private lemma mk_eq [CommRing R] (a b : R) :
    (⟨a, b⟩ : Q2 R) = ofR a + ofR b * sqrt2 := by
  ext <;> simp [ofR, sqrt2]

private lemma natCast_eq [CommRing R] (n : ℕ) : (n : Q2 R) = ofR (n : R) := by
  rw [map_natCast]

private instance charP_zmod (p : ℕ) [Fact p.Prime] : CharP (Q2 (ZMod p)) p where
  cast_eq_zero_iff n := by
    rw [natCast_eq]
    constructor
    · intro h
      have hre : (n : ZMod p) = 0 := congrArg Q2.re h
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro hdvd
      ext
      · exact (ZMod.natCast_eq_zero_iff n p).mpr hdvd
      · rfl

end Q2

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let p := pellPair k
    (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

private def pellU (k : ℕ) : ℕ := (pellPair k).1
private def pellV (k : ℕ) : ℕ := (pellPair k).2

private lemma pellU_zero : pellU 0 = 1 := rfl
private lemma pellV_zero : pellV 0 = 0 := rfl
private lemma pellU_succ (k : ℕ) : pellU (k + 1) = 3 * pellU k + 4 * pellV k := rfl
private lemma pellV_succ (k : ℕ) : pellV (k + 1) = 2 * pellU k + 3 * pellV k := rfl

private lemma pell_sq_identity (k : ℕ) : pellU k ^ 2 = 2 * pellV k ^ 2 + 1 := by
  induction k with
  | zero => simp [pellU_zero, pellV_zero]
  | succ k ih =>
    rw [pellU_succ, pellV_succ]
    calc
      (3 * pellU k + 4 * pellV k) ^ 2
          = 9 * pellU k ^ 2 + 24 * pellU k * pellV k + 16 * pellV k ^ 2 := by ring
      _ = 9 * (2 * pellV k ^ 2 + 1) + 24 * pellU k * pellV k + 16 * pellV k ^ 2 := by rw [ih]
      _ = 8 * (2 * pellV k ^ 2 + 1) + 24 * pellU k * pellV k + 18 * pellV k ^ 2 + 1 := by ring
      _ = 8 * pellU k ^ 2 + 24 * pellU k * pellV k + 18 * pellV k ^ 2 + 1 := by rw [← ih]
      _ = 2 * (2 * pellU k + 3 * pellV k) ^ 2 + 1 := by ring

private lemma pellU_pos (k : ℕ) : 1 ≤ pellU k := by
  induction k with
  | zero => simp [pellU_zero]
  | succ k ih =>
    rw [pellU_succ]
    linarith

private lemma pellV_ge_two {k : ℕ} (hk : 1 ≤ k) : 2 ≤ pellV k := by
  cases k with
  | zero => linarith
  | succ j =>
    rw [pellV_succ]
    have hu := pellU_pos j
    linarith

private lemma pell_upper (k : ℕ) : pellU k + 2 * pellV k ≤ 7 ^ k := by
  induction k with
  | zero => simp [pellU_zero, pellV_zero]
  | succ k ih =>
    rw [pellU_succ, pellV_succ, pow_succ']
    linarith

private lemma pell_pow_eq (R : Type*) [CommRing R] (k : ℕ) :
    (⟨(3 : R), (2 : R)⟩ : Q2 R) ^ k = ⟨(pellU k : R), (pellV k : R)⟩ := by
  induction k with
  | zero =>
    ext <;> simp [pellU_zero, pellV_zero]
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · simp only [Q2.mul_re, pellU_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · simp only [Q2.mul_im, pellV_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

private lemma one_add_pow_of_sq_zero {S : Type*} [CommRing S] {z : S} (hz : z ^ 2 = 0) (r : ℕ) :
    (1 + z) ^ r = 1 + (r : S) * z := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hmul : (1 + (k : S) * z) * (1 + z) = 1 + ((k : S) + 1) * z + (k : S) * z ^ 2 := by ring
    rw [hmul, hz, mul_zero, add_zero]
    push_cast
    ring

private lemma add_pow_prime_charP {S : Type*} [CommRing S] {p : ℕ} (hp : p.Prime) [CharP S p]
    (x y : S) : (x + y) ^ p = x ^ p + y ^ p := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.sub_self, pow_zero, mul_one]
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp1).symm
  conv_lhs => arg 1; arg 1; rw [hp_eq]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hmid : ∑ k ∈ Finset.range (p - 1),
      x ^ (k + 1) * y ^ (p - (k + 1)) * (p.choose (k + 1) : S) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k + 1 < p := by
      have := Finset.mem_range.mp hk
      linarith
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (Nat.succ_ne_zero k) hk_lt
    have hzero : (p.choose (k + 1) : S) = 0 := (CharP.cast_eq_zero_iff S p _).mpr hdvd
    rw [hzero, mul_zero]
  rw [hmid, zero_add, add_comm]

private lemma pell_exists_mod_p (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p + 1 ∧
      (⟨(3 : ZMod p), (2 : ZMod p)⟩ : Q2 (ZMod p)) ^ m = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set ω : Q2 (ZMod p) := ⟨3, 2⟩
  set ωInv : Q2 (ZMod p) := ⟨3, -2⟩
  have hω_inv : ω * ωInv = 1 := by
    ext <;> simp [ω, ωInv] <;> norm_num
  have hodd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by linarith
    exact hp.eq_two_or_odd.resolve_left hne2
  set t : ℕ := (p - 1) / 2
  have h2t : 2 * t = p - 1 := by
    have hdiv : 2 ∣ p - 1 := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by linarith)
      have hmod : (p - 1) % 2 = 0 := by
        have hlt : (p - 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hadd := Nat.add_mod (p - 1) 1 2
        rw [hp1, hodd] at hadd
        rcases Nat.lt_succ_iff.mp hlt with hle
        rcases eq_or_lt_of_le hle with h1 | h0
        · rw [h1] at hadd
          norm_num at hadd
        · exact Nat.lt_one_iff.mp h0
      exact Nat.dvd_of_mod_eq_zero hmod
    exact Nat.mul_div_cancel' hdiv
  have hp_eq : 2 * t + 1 = p := by
    rw [h2t]
    exact Nat.sub_add_cancel (by linarith)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    linarith
  have h2t_sq : ((2 : ZMod p) ^ t) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, h2t]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  have hω_pow_p : ω ^ p = Q2.ofR (3 : ZMod p) + Q2.ofR ((2 : ZMod p) * (2 : ZMod p) ^ t) * Q2.sqrt2 := by
    have hω_decomp : ω = Q2.ofR (3 : ZMod p) + Q2.ofR (2 : ZMod p) * Q2.sqrt2 := Q2.mk_eq 3 2
    rw [hω_decomp, add_pow_prime_charP hp, mul_pow, ← map_pow, ← map_pow]
    rw [ZMod.pow_card (3 : ZMod p), ZMod.pow_card (2 : ZMod p)]
    have hsq2_pow : (Q2.sqrt2 : Q2 (ZMod p)) ^ p = Q2.ofR ((2 : ZMod p) ^ t) * Q2.sqrt2 := by
      calc
        (Q2.sqrt2 : Q2 (ZMod p)) ^ p = Q2.sqrt2 ^ (2 * t + 1) :=
          congrArg ((Q2.sqrt2 : Q2 (ZMod p)) ^ ·) hp_eq.symm
        _ = (Q2.sqrt2 ^ 2) ^ t * Q2.sqrt2 := by rw [pow_succ, pow_mul]
        _ = Q2.ofR ((2 : ZMod p) ^ t) * Q2.sqrt2 := by rw [Q2.sqrt2_sq, ← map_pow]
    rw [hsq2_pow, ← mul_assoc, ← map_mul]
  rcases sq_eq_one_iff.mp h2t_sq with hpos | hneg
  · refine ⟨p - 1, by linarith, by linarith, ?_⟩
    have hωp : ω ^ p = ω := by
      rw [hω_pow_p, hpos, mul_one, ← Q2.mk_eq]
    have hsub : (p - 1) + 1 = p := Nat.sub_add_cancel (by linarith)
    calc
      ω ^ (p - 1) = ω ^ (p - 1) * (ω * ωInv) := by rw [hω_inv, mul_one]
      _ = (ω ^ (p - 1) * ω) * ωInv := by ring
      _ = ω ^ p * ωInv := by rw [← pow_succ, hsub]
      _ = ω * ωInv := by rw [hωp]
      _ = 1 := hω_inv
  · refine ⟨p + 1, by linarith, le_rfl, ?_⟩
    have hωp : ω ^ p = ωInv := by
      rw [hω_pow_p, hneg]
      ext <;> simp [ωInv, Q2.ofR, Q2.sqrt2]
    rw [pow_succ, hωp, mul_comm, hω_inv]

private lemma pell_exists_mod_p_sq (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * p ^ 2 ∧ p ^ 2 ∣ (pellU k + 2 * pellV k - 1) := by
  obtain ⟨m, hm1, hmp, hωm⟩ := pell_exists_mod_p p hp hp3
  rw [pell_pow_eq (ZMod p) m] at hωm
  have hu_mod : (pellU m : ZMod p) = 1 := congrArg Q2.re hωm
  have hv_mod : (pellV m : ZMod p) = 0 := congrArg Q2.im hωm
  have hu_ge1 : 1 ≤ pellU m := pellU_pos m
  have hu_dvd : p ∣ pellU m - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub hu_ge1, Nat.cast_one, hu_mod, sub_self]
  have hv_dvd : p ∣ pellV m := (ZMod.natCast_eq_zero_iff (pellV m) p).mp hv_mod
  obtain ⟨a, ha⟩ := hu_dvd
  obtain ⟨b, hb⟩ := hv_dvd
  have hu_eq : pellU m = 1 + p * a := by
    have := Nat.sub_add_cancel hu_ge1
    linarith
  set z : Q2 (ZMod (p ^ 2)) :=
    Q2.ofR (p : ZMod (p ^ 2)) * ⟨(a : ZMod (p ^ 2)), (b : ZMod (p ^ 2))⟩
  have hp2_zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    have hcast : ((p : ZMod (p ^ 2)) ^ 2) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
    rw [hcast, ZMod.natCast_self]
  have hz_sq : z ^ 2 = 0 := by
    dsimp only [z]
    rw [mul_pow, ← map_pow, hp2_zero, map_zero, zero_mul]
  have hωm_mod2 : (⟨(3 : ZMod (p ^ 2)), (2 : ZMod (p ^ 2))⟩ : Q2 (ZMod (p ^ 2))) ^ m = 1 + z := by
    rw [pell_pow_eq (ZMod (p ^ 2)) m, hu_eq, hb]
    ext
    · simp only [z, Q2.add_re, Q2.one_re, Q2.mul_re, Q2.ofR, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    · simp only [z, Q2.add_im, Q2.one_im, Q2.mul_im, Q2.ofR, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, zero_mul, add_zero, zero_add, Nat.cast_mul]
  set k : ℕ := m * p
  have hωk_mod2 : (⟨(3 : ZMod (p ^ 2)), (2 : ZMod (p ^ 2))⟩ : Q2 (ZMod (p ^ 2))) ^ k = 1 := by
    rw [pow_mul, hωm_mod2, one_add_pow_of_sq_zero hz_sq p]
    have hpz : (p : Q2 (ZMod (p ^ 2))) * z = 0 := by
      dsimp only [z]
      rw [Q2.natCast_eq, ← mul_assoc, ← map_mul, ← sq, hp2_zero, map_zero, zero_mul]
    rw [hpz, add_zero]
  rw [pell_pow_eq (ZMod (p ^ 2)) k] at hωk_mod2
  have huk : (pellU k : ZMod (p ^ 2)) = 1 := congrArg Q2.re hωk_mod2
  have hvk : (pellV k : ZMod (p ^ 2)) = 0 := congrArg Q2.im hωk_mod2
  have hk1 : 1 ≤ k := by
    dsimp only [k]
    nlinarith
  have hkle : k ≤ 2 * p ^ 2 := by
    dsimp only [k]
    nlinarith
  refine ⟨k, hk1, hkle, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  have hx_ge1 : 1 ≤ pellU k + 2 * pellV k := by
    have := pellU_pos k
    linarith
  rw [Nat.cast_sub hx_ge1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    huk, hvk, mul_zero, add_zero, sub_self]

private lemma prod_Ico_three (f : ℕ → ℕ) (n : ℕ) :
    ∏ m ∈ Finset.Ico n (n + 3), f m = f n * f (n + 1) * f (n + 2) := by
  have h1 : Finset.Ico n (n + 3) = insert (n + 2) (Finset.Ico n (n + 2)) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_insert]
    constructor
    · intro ⟨hlo, hhi⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hhi) with hlt | heq
      · exact Or.inr ⟨hlo, hlt⟩
      · exact Or.inl heq
    · rintro (rfl | ⟨hlo, hhi⟩) <;> constructor <;> linarith
  have h2 : Finset.Ico n (n + 2) = insert (n + 1) (Finset.Ico n (n + 1)) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_insert]
    constructor
    · intro ⟨hlo, hhi⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hhi) with hlt | heq
      · exact Or.inr ⟨hlo, hlt⟩
      · exact Or.inl heq
    · rintro (rfl | ⟨hlo, hhi⟩) <;> constructor <;> linarith
  have h3 : Finset.Ico n (n + 1) = {n} := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · intro ⟨hlo, hhi⟩; linarith
    · rintro rfl; constructor <;> linarith
  have hnot2 : n + 2 ∉ Finset.Ico n (n + 2) := by simp
  have hnot1 : n + 1 ∉ Finset.Ico n (n + 1) := by simp
  rw [h1, Finset.prod_insert hnot2, h2, Finset.prod_insert hnot1, h3, Finset.prod_singleton]
  ring

end Helpers

/--
van Doorn notes in the comments that for $k \leq 2$ we trivially have
$\prod_{n \leq m < n+k} B_2(m) \ll n^2$.
-/
theorem erdos_367.variants.k_le_two : ∀ k : ℕ, k ≤ 2 →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro k hk
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.rpow_two]
  have hprod_nat : ∏ m ∈ Finset.Ico n (n + k), B 2 m ≤ 4 * n ^ 2 := by
    calc
      ∏ m ∈ Finset.Ico n (n + k), B 2 m
          ≤ ∏ _m ∈ Finset.Ico n (n + k), (2 * n) := by
            refine Finset.prod_le_prod fun m hm => ?_
            have hm' := Finset.mem_Ico.mp hm
            have hm_pos : 0 < m := by linarith
            have hm_le : m ≤ 2 * n := by linarith
            exact le_trans (B_le_self hm_pos) hm_le
      _ = (2 * n) ^ (Finset.Ico n (n + k)).card := Finset.prod_const (2 * n)
      _ = (2 * n) ^ k := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_right (by linarith) hk
      _ = 4 * n ^ 2 := by ring
  have hcast : ((∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ ((4 * n ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hprod_nat
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast

/--
But this fails for all $k \geq 3$, and in fact
$\prod_{n \leq m < n+3} B_2(m) \gg n^2 \log n$ infinitely often.
-/
theorem erdos_367.variants.k_ge_three_lower :
    ∃ c > (0 : ℝ), ∃ᶠ (n : ℕ) in atTop,
      c * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
        ((∏ m ∈ .Ico n (n + 3), B 2 m : ℕ) : ℝ) := by
  have hlog7_pos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num)
  refine ⟨1 / (8 * Real.log 7), by positivity, ?_⟩
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N 3)
  have hp3 : 3 ≤ p := le_trans (le_max_right N 3) hp_ge
  have hpN : N ≤ p := le_trans (le_max_left N 3) hp_ge
  obtain ⟨k, hk1, hkle, hdvd_x⟩ := pell_exists_mod_p_sq p hp_prime hp3
  set x : ℕ := pellU k + 2 * pellV k
  set y : ℕ := pellU k + pellV k
  have hx_ge5 : 5 ≤ x := by
    have hu := pellU_pos k
    have hv := pellV_ge_two hk1
    dsimp only [x]
    linarith
  set n : ℕ := x ^ 2 - 1
  have hn_add1 : n + 1 = x ^ 2 := Nat.sub_add_cancel (by nlinarith)
  have hn_add2 : n + 2 = 2 * y ^ 2 := by
    have hid : x ^ 2 + 1 = 2 * y ^ 2 := by
      have hpell := pell_sq_identity k
      dsimp only [x, y]
      calc
        (pellU k + 2 * pellV k) ^ 2 + 1
            = pellU k ^ 2 + 4 * pellU k * pellV k + 4 * pellV k ^ 2 + 1 := by ring
        _ = (2 * pellV k ^ 2 + 1) + 4 * pellU k * pellV k + 4 * pellV k ^ 2 + 1 := by rw [hpell]
        _ = 2 * (2 * pellV k ^ 2 + 1) + 4 * pellU k * pellV k + 2 * pellV k ^ 2 := by ring
        _ = 2 * pellU k ^ 2 + 4 * pellU k * pellV k + 2 * pellV k ^ 2 := by rw [← hpell]
        _ = 2 * (pellU k + pellV k) ^ 2 := by ring
    linarith
  have hn_factor : n = (x - 1) * (x + 1) := by
    have hx1 : x - 1 + 1 = x := Nat.sub_add_cancel (by linarith)
    have hmul : (x - 1) * (x + 1) + 1 = x ^ 2 := by nlinarith
    linarith
  have hp2_dvd_n : p ^ 2 ∣ n := by
    rw [hn_factor]
    exact dvd_mul_of_dvd_left hdvd_x (x + 1)
  have hp2_le_xsub : p ^ 2 ≤ x - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt (by linarith)) hdvd_x
  have hn_ge_p2 : p ^ 2 ≤ n := by
    rw [hn_factor]
    nlinarith
  have hn_ge_N : N ≤ n := by nlinarith
  have hn_ne : n ≠ 0 := by nlinarith
  have hn1_ne : n + 1 ≠ 0 := by linarith
  have hn2_ne : n + 2 ≠ 0 := by linarith
  have hB0 : p ^ 2 ≤ B 2 n := sq_le_B_two hn_ne hp2_dvd_n
  have hB1 : x ^ 2 ≤ B 2 (n + 1) := sq_le_B_two hn1_ne (by rw [hn_add1])
  have hB2 : y ^ 2 ≤ B 2 (n + 2) := sq_le_B_two hn2_ne ⟨2, by rw [hn_add2]; ring⟩
  have hprod_nat : p ^ 2 * n ^ 2 ≤ 2 * ∏ m ∈ Finset.Ico n (n + 3), B 2 m := by
    rw [prod_Ico_three]
    have hmul : p ^ 2 * x ^ 2 * (2 * y ^ 2) ≤ 2 * (B 2 n * B 2 (n + 1) * B 2 (n + 2)) := by
      have h12 : p ^ 2 * x ^ 2 ≤ B 2 n * B 2 (n + 1) := Nat.mul_le_mul hB0 hB1
      have h123 : p ^ 2 * x ^ 2 * y ^ 2 ≤ B 2 n * B 2 (n + 1) * B 2 (n + 2) :=
        Nat.mul_le_mul h12 hB2
      linarith
    rw [← hn_add1, ← hn_add2] at hmul
    nlinarith
  have hn_upper : n ≤ 7 ^ (4 * p ^ 2) := by
    have hx_le : x ≤ 7 ^ k := pell_upper k
    have hx2_le : x ^ 2 ≤ 7 ^ (2 * k) := by
      calc
        x ^ 2 ≤ (7 ^ k) ^ 2 := Nat.pow_le_pow_left hx_le 2
        _ = 7 ^ (k * 2) := (pow_mul 7 k 2).symm
        _ = 7 ^ (2 * k) := by rw [mul_comm]
    have hpow_le : 7 ^ (2 * k) ≤ 7 ^ (4 * p ^ 2) :=
      Nat.pow_le_pow_right (by norm_num) (by linarith)
    linarith
  have hlog_le : Real.log (n : ℝ) ≤ 4 * (p : ℝ) ^ 2 * Real.log 7 := by
    have hn_pos_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    have hcast_u : (n : ℝ) ≤ (7 : ℝ) ^ (4 * p ^ 2) := by
      have h := Nat.cast_le (α := ℝ).mpr hn_upper
      simpa using h
    calc
      Real.log (n : ℝ) ≤ Real.log ((7 : ℝ) ^ (4 * p ^ 2)) := Real.log_le_log hn_pos_R hcast_u
      _ = ((4 * p ^ 2 : ℕ) : ℝ) * Real.log 7 := Real.log_pow 7 (4 * p ^ 2)
      _ = 4 * (p : ℝ) ^ 2 * Real.log 7 := by push_cast; ring
  have hprod_R : (p : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤
      2 * ((∏ m ∈ Finset.Ico n (n + 3), B 2 m : ℕ) : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hprod_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  refine ⟨n, hn_ge_N, ?_⟩
  have hdiv : Real.log (n : ℝ) / (4 * Real.log 7) ≤ (p : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hstep : (Real.log (n : ℝ) / (4 * Real.log 7)) * (n : ℝ) ^ 2 ≤
      2 * ((∏ m ∈ Finset.Ico n (n + 3), B 2 m : ℕ) : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)) hprod_R
  have heq : 1 / (8 * Real.log 7) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
      ((Real.log (n : ℝ) / (4 * Real.log 7)) * (n : ℝ) ^ 2) / 2 := by
    field_simp
    ring
  rw [heq]
  linarith

/--
Or perhaps even $\prod_{n \leq m < n+k} B_2(m) \ll_k n^2$?

van Doorn notes in the comments that this fails for all $k \geq 3$.
-/
theorem erdos_367.parts.ii : ¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro hall
  have h3 := hall 3 (by norm_num)
  obtain ⟨C, hC⟩ := h3.bound
  obtain ⟨c, hc_pos, hfreq⟩ := erdos_367.variants.k_ge_three_lower
  have hlog_big : ∀ᶠ n : ℕ in atTop, C < c * Real.log (n : ℝ) := by
    have htend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_gt_atTop (C / c)] with n hn
    have hmul : (C / c) * c < Real.log (n : ℝ) * c := mul_lt_mul_of_pos_right hn hc_pos
    rw [div_mul_cancel₀ C (ne_of_gt hc_pos)] at hmul
    linarith
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      C < c * Real.log (n : ℝ) ∧
      ‖((∏ m ∈ Finset.Ico n (n + 3), B 2 m : ℕ) : ℝ)‖ ≤ C * ‖(n : ℝ) ^ (2 : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlog_big, hC] with n h1 h2 h3'
    exact ⟨h1, h2, h3'⟩
  obtain ⟨n, hlow, hn1, hC_lt, hbig⟩ := (hfreq.and_eventually hev).exists
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Real.rpow_two] at hbig
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith)
    positivity
  have hlt : C * (n : ℝ) ^ 2 < c * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hC_lt hn2_pos
    linarith
  linarith

end Erdos367
