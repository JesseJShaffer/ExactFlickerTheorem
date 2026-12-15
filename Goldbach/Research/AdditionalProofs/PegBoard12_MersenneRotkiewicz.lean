import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Peg Board Point #12 — Rotkiewicz's Theorem on Squarefree Mersenne Numbers

Clean-room Lean 4.36 formalization matching upstream:
- `Mathlib.NumberTheory.LucasLehmer` (`mersenne`)
- `FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean` (`IsWieferichPrimeBase`,
  `IsWieferichPrime`)
- `FormalConjectures/Wikipedia/Mersenne.lean`
  (`Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`)

Pure discrete proof using `orderOf (2 : ZMod p)`, square-zero lifting in `ZMod (p ^ 2)`,
and `pow_gcd_eq_one`.
-/

/-- Verbatim definition from `Mathlib.NumberTheory.LucasLehmer`. -/
def mersenne (p : ℕ) : ℕ :=
  2 ^ p - 1

/-- Verbatim upstream definition from `FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean`. -/
structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1

/-- Verbatim upstream abbreviation from `FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean`. -/
abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

namespace Mersenne

private theorem nat_dvd_two_pow_sub_one_iff (N k : ℕ) :
    N ∣ 2 ^ k - 1 ↔ (2 : ZMod N) ^ k = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

private theorem one_add_pow_of_sq_zero {R : Type*} [CommRing R] {x : R}
    (hx : x * x = 0) : ∀ m : ℕ, (1 + x) ^ m = 1 + (m : R) * x
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, one_add_pow_of_sq_zero hx m]
    calc
      (1 + (m : R) * x) * (1 + x)
          = 1 + ((m : R) + 1) * x + (m : R) * (x * x) := by ring
      _ = 1 + ((m + 1 : ℕ) : R) * x := by rw [hx, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]

/-- If a Wieferich prime `p` divides `mersenne n = 2 ^ n - 1`, then `p ^ 2 ∣ mersenne n`. -/
theorem sq_dvd_mersenne_of_dvd_of_isWieferich
    {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ mersenne n) (hw : IsWieferichPrime p) :
    p ^ 2 ∣ mersenne n := by
  by_cases hn0 : n = 0
  · subst hn0
    exact dvd_zero (p ^ 2)
  have : Fact p.Prime := ⟨hp⟩
  have h2n : (2 : ZMod p) ^ n = 1 := (nat_dvd_two_pow_sub_one_iff p n).1 hdvd
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn0] at h2n
    exact zero_ne_one h2n
  set d := orderOf (2 : ZMod p)
  have hdn : d ∣ n := orderOf_dvd_of_pow_eq_one h2n
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h20)
  have hpd : p ∣ 2 ^ d - 1 := (nat_dvd_two_pow_sub_one_iff p d).2 (pow_orderOf_eq_one (2 : ZMod p))
  have h2dp : (2 : ZMod (p ^ 2)) ^ (d * p) = 1 := by
    obtain ⟨k, hk⟩ := hpd
    have h2d_eq : (2 : ZMod (p ^ 2)) ^ d = 1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
      have hnat : 2 ^ d = 1 + p * k := by
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        exact (Nat.sub_eq_iff_eq_add' h1).mp hk
      have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hcast
    have hp_sq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    have hx_sq : ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) *
        ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) = 0 := by
      calc
        ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))
            = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := by
              ring
        _ = 0 := by rw [hp_sq, zero_mul]
    rw [pow_mul, h2d_eq, one_add_pow_of_sq_zero hx_sq p, ← mul_assoc, hp_sq, zero_mul, add_zero]
  have h2pm1 : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 :=
    (nat_dvd_two_pow_sub_one_iff (p ^ 2) (p - 1)).1 hw.sq_dvd_pow_sub_one
  have hgcd : Nat.gcd (d * p) (p - 1) = d := by
    have hcop : Nat.Coprime p (p - 1) :=
      (Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)
    rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel d hcop, Nat.gcd_eq_left hdp]
  have h2d : (2 : ZMod (p ^ 2)) ^ d = 1 := by
    have hg := pow_gcd_eq_one.mpr ⟨h2dp, h2pm1⟩
    rwa [hgcd] at hg
  obtain ⟨m, hm⟩ := hdn
  have h2n_sq : (2 : ZMod (p ^ 2)) ^ n = 1 := by
    rw [hm, pow_mul, h2d, one_pow]
  exact (nat_dvd_two_pow_sub_one_iff (p ^ 2) n).2 h2n_sq

/-- Every prime divisor of a squarefree Mersenne number is non-Wieferich. -/
theorem not_isWieferich_of_mem_primeFactors_of_squarefree_mersenne
    {n p : ℕ} (hsq : Squarefree (mersenne n)) (hp : p ∈ (mersenne n).primeFactors) :
    p.Prime ∧ ¬ IsWieferichPrime p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  refine ⟨hp_prime, fun hw => ?_⟩
  have hsq_dvd : p ^ 2 ∣ mersenne n :=
    sq_dvd_mersenne_of_dvd_of_isWieferich hp_prime (Nat.dvd_of_mem_primeFactors hp) hw
  rw [sq] at hsq_dvd
  exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsq p hsq_dvd))

private theorem le_mersenne (n : ℕ) : n ≤ mersenne n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    exact Nat.le_sub_one_of_lt (Nat.lt_two_pow_self (n := k + 1))

/--
Rotkiewicz's theorem (1965): if infinitely many values `M_n = 2^n - 1` are squarefree, then
infinitely many primes fail `IsWieferichPrime`.
-/
theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  intro hinf
  by_contra hnot_inf
  have hfin : {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Finite :=
    Set.not_infinite.mp hnot_inf
  let S : Finset ℕ := hfin.toFinset
  let P : ℕ := ∏ p ∈ S, p
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun p hp => ?_
    exact ((hfin.mem_toFinset).1 hp).1.pos
  have hsub : {n : ℕ | Squarefree (mersenne n)} ⊆ Set.Iic P := by
    intro n hn
    have hpf_sub : (mersenne n).primeFactors ⊆ S := by
      intro p hp
      exact (hfin.mem_toFinset).2
        (not_isWieferich_of_mem_primeFactors_of_squarefree_mersenne hn hp)
    have hdvd : mersenne n ∣ P := by
      rw [← Nat.prod_primeFactors_of_squarefree hn]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hpf_sub
    exact le_trans (le_mersenne n) (Nat.le_of_dvd hP_pos hdvd)
  exact hinf ((Set.finite_Iic P).subset hsub)

end Mersenne
