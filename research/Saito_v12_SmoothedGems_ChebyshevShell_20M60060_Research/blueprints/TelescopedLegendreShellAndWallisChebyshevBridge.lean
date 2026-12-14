import Mathlib

namespace Saito.Run28.Shell

open scoped BigOperators

def upper (n : ℕ) : ℕ := n*n+2*n

theorem two_large_factors {n d q : ℕ} (hd : n < d) (hq : n < q) :
    upper n < d*q := by
  have h := Nat.mul_le_mul (Nat.succ_le_of_lt hd) (Nat.succ_le_of_lt hq)
  unfold upper
  nlinarith only [h]

theorem large_factor_cofactor_le {n d q : ℕ} (hq : n < q)
    (h : d*q ≤ upper n) : d ≤ n := by
  by_contra! hn
  exact (Nat.not_lt_of_ge h) (two_large_factors hn hq)

theorem no_large_square {m n q : ℕ} (hm : 0 < m) (hu : m ≤ upper n)
    (hq : n < q) : ¬ q*q ∣ m := by
  intro h
  exact (Nat.not_lt_of_ge ((Nat.le_of_dvd hm h).trans hu)) (two_large_factors hq hq)

theorem unique_late_prime {n m p q : ℕ} (hm : 0 < m) (hu : m ≤ upper n)
    (hp : p.Prime) (hq : q.Prime) (hnp : n < p) (hnq : n < q)
    (hpm : p ∣ m) (hqm : q ∣ m) : p = q := by
  obtain ⟨d, hd⟩ := hpm
  subst m
  rcases (Nat.Prime.dvd_mul hq).mp hqm with hit | hit
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hit).symm
  · have hdpos : 0 < d := by by_contra! h; have : d = 0 := Nat.eq_zero_of_le_zero h; simp [this] at hm
    have hqd := Nat.le_of_dvd hdpos hit
    have bound : d*p ≤ upper n := by simpa [Nat.mul_comm] using hu
    have hdn : d ≤ n := large_factor_cofactor_le hnp bound
    exact False.elim ((Nat.not_lt_of_ge (hqd.trans hdn)) hnq)

theorem composite_cofactor_window {n d q : ℕ} (hq : n < q) (hd : 1 < d)
    (hu : d*q ≤ upper n) : 2 ≤ d ∧ d ≤ n :=
  ⟨hd,large_factor_cofactor_le hq hu⟩

/-- Every occurrence is retained. Each large prime occurrence is moved either
    to its prime address or to the complementary mixed shell. -/
def bank (n : ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: xs => (if p ≤ n then p else 1) * bank n xs

def tail (n : ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: xs => (if p ≤ n then 1 else p) * tail n xs

theorem split_list (n : ℕ) (xs : List ℕ) : xs.prod = bank n xs * tail n xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases h : p ≤ n <;> simp [bank, tail, h, ih, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]

def target (n m : ℕ) : ℕ := if m.Prime then tail n m.primeFactorsList else 1
def unseen (n m : ℕ) : ℕ := if m.Prime then 1 else tail n m.primeFactorsList

theorem pointwise_factorization {n m : ℕ} (hm : 0 < m) :
    m = bank n m.primeFactorsList * unseen n m * target n m := by
  have h := split_list n m.primeFactorsList
  rw [Nat.prod_primeFactorsList (Nat.ne_of_gt hm)] at h
  by_cases hp : m.Prime <;> simpa [unseen,target,hp,Nat.mul_assoc] using h

theorem weighted_shell (n : ℕ) (s : Finset ℕ) (w : ℕ → ℕ)
    (hs : ∀ m ∈ s, n*n < m) :
    (∏ m ∈ s, m ^ w m) =
      (∏ m ∈ s, (bank n m.primeFactorsList) ^ w m) *
      (∏ m ∈ s, (unseen n m) ^ w m) * (∏ m ∈ s, (target n m) ^ w m) := by
  classical
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m hmem
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (hs m hmem)
  calc
    m ^ w m = (bank n m.primeFactorsList * unseen n m * target n m) ^ w m :=
      congrArg (fun a : ℕ => a ^ w m) (pointwise_factorization hm)
    _ = _ := by simp only [mul_pow, Nat.mul_assoc]

/-- This coordinate permutation regroups the exact candidate set by d.
    Its summand can encode natural, nonnegative integer exponents. -/
theorem cofactor_coordinate_transpose (ds qs : Finset ℕ) (price : ℕ → ℕ → ℕ) :
    (∑ d ∈ ds, ∑ q ∈ qs, price d q) = (∑ q ∈ qs, ∑ d ∈ ds, price d q) :=
  Finset.sum_comm

theorem wallis (n : ℕ) : n.centralBinom^2*(3*n+1) ≤ 16^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    have hp : 0 < (n+1)^2 := by positivity
    have polynomial : (2*n+1)^2*(3*(n+1)+1) ≤ 4*(n+1)^2*(3*n+1) := by nlinarith
    have scaled : (n+1)^2*((n+1).centralBinom^2*(3*(n+1)+1)) ≤ (n+1)^2*(16^(n+1)) := by
      calc
        _ = ((n+1)*(n+1).centralBinom)^2*(3*(n+1)+1) := by ring
        _ = (4*n.centralBinom^2)*((2*n+1)^2*(3*(n+1)+1)) := by rw [hrec]; ring
        _ ≤ (4*n.centralBinom^2)*(4*(n+1)^2*(3*n+1)) := Nat.mul_le_mul_left _ polynomial
        _ = (16*(n+1)^2)*(n.centralBinom^2*(3*n+1)) := by ring
        _ ≤ (16*(n+1)^2)*(16^n) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring
    by_contra! bad
    exact (not_lt_of_ge scaled) (Nat.mul_lt_mul_of_pos_left bad hp)

/-- Integer polynomials behind the two sharper rational Wallis directions.
    Multiplying the upper correction by its positive denominators gives a
    constant defect. The lower correction gives a positive linear defect. -/
theorem correction_polynomial (n : ℤ) :
    let H : ℤ → ℤ → ℤ → ℤ := fun a b j =>
      8*(4*j+1)*(b*j+a)+b
    (2*n+1)^2*H 1 4 (n+1)*(4*n+1) + 36 =
      4*(n+1)^2*H 1 4 n*(4*(n+1)+1) ∧
    (2*n+1)^2*H 1 2 (n+1)*(2*n+1) =
      4*(n+1)^2*H 1 2 n*(2*(n+1)+1) + (12*n+2) := by
  dsimp
  constructor <;> ring

end Saito.Run28.Shell
