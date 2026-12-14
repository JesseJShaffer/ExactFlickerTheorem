import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Saito.Run29.Dyadic

private theorem gap {k : ℕ} (hk : 2 ≤ k) : (2 : ℕ)^(k+1) < 2^(2*k) := by
  exact Nat.pow_lt_pow_right (by norm_num) (by linarith)

theorem octave_bounds {k m : ℕ} (hk : 2 ≤ k) (hl : 2^(2*k) < m)
    (hu : m ≤ 2^(2*k) + 2^(k+1)) : 2^(2*k) ≤ m ∧ m < 2^(2*k+1) := by
  constructor
  · exact hl.le
  · rw [pow_succ]
    have := gap hk
    linarith

theorem binomial_two_valuation {k : ℕ} (hk : 2 ≤ k) :
    ((2^(2*k) + 2^(k+1)).choose (2^(k+1))).factorization 2 = 0 := by
  let b := Nat.log 2 (2^(2*k) + 2^(k+1)) + 1
  rw [Nat.factorization_choose' (b := b) Nat.prime_two (Nat.lt_succ_self _)]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨_, hcarry⟩ := Finset.mem_filter.mp hi
  by_cases h : i ≤ 2*k
  · have hz : 2^(2*k) % 2^i = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h)
    rw [hz, Nat.add_zero] at hcarry
    exact (Nat.not_le_of_gt (Nat.mod_lt _ (by positivity))) hcarry
  · have hexp : 2*k+1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
    have hpow : (2:ℕ)^(2*k+1) ≤ 2^i := Nat.pow_le_pow_of_le (by norm_num) hexp
    rw [pow_succ] at hpow
    have hk' := gap hk
    have hp : 0 < (2:ℕ)^(2*k) := by positivity
    have ha : 2^(2*k) < 2^i := by linarith
    have hb : 2^(k+1) < 2^i := by linarith
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha] at hcarry
    linarith

theorem square_clock (a q : ℕ) : ((2*a)^2)%q = (4*(a^2%q))%q := by
  have h : (2*a)^2 = 4*a^2 := by ring
  rw [h]
  exact (Nat.mul_mod_mod 4 (a^2) q).symm

def V : ℕ → Type
  | 0 => ℤ
  | n+1 => V n × V n

def plus : (n : ℕ) → V n → V n → V n
  | 0, a,b => a+b
  | n+1,a,b => (plus n a.1 b.1, plus n a.2 b.2)

def minus : (n : ℕ) → V n → V n → V n
  | 0,a,b => a-b
  | n+1,a,b => (minus n a.1 b.1, minus n a.2 b.2)

def energy : (n : ℕ) → V n → ℤ
  | 0,a => a*a
  | n+1,a => energy n a.1 + energy n a.2

def walsh : (n : ℕ) → V n → V n
  | 0,a => a
  | n+1,a => (plus n (walsh n a.1) (walsh n a.2), minus n (walsh n a.1) (walsh n a.2))

theorem parallelogram (n : ℕ) (a b : V n) :
    energy n (plus n a b) + energy n (minus n a b) = 2*(energy n a+energy n b) := by
  induction n with
  | zero => change (a+b)*(a+b)+(a-b)*(a-b)=2*(a*a+b*b); ring
  | succ n ih =>
    change (energy n (plus n a.1 b.1)+energy n (plus n a.2 b.2))+
      (energy n (minus n a.1 b.1)+energy n (minus n a.2 b.2))=_
    simp only [energy]
    linarith [ih a.1 b.1, ih a.2 b.2]

theorem walsh_parseval (n : ℕ) (a : V n) : energy n (walsh n a) = 2^n*energy n a := by
  induction n with
  | zero => simp [walsh, energy]
  | succ n ih =>
    change energy n (plus n (walsh n a.1) (walsh n a.2)) +
      energy n (minus n (walsh n a.1) (walsh n a.2)) = _
    rw [parallelogram, ih, ih, pow_succ]
    simp only [energy]
    ring

end Saito.Run29.Dyadic
