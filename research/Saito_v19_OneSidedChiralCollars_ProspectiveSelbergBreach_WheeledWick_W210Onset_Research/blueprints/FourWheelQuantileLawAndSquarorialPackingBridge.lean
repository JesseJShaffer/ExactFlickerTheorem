import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace Saito.Run36.FourWheelPacking

theorem safe_upper_quantile_forces_pure_semiprime {m U : ℕ}
    (hm : 1 < m) (hc : ¬m.Prime) (hu : m ≤ U) (hp : U < m.minFac^3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m=p*q := by
  let p := m.minFac
  let q := m/p
  have hprime : p.Prime := Nat.minFac_prime hm.ne'
  have hmul : q*p=m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have hq : p ≤ q := Nat.minFac_le_div (by linarith) hc
  have hqt : 1 < q := lt_of_lt_of_le hprime.one_lt hq
  refine ⟨p,q,hprime,?_,by rw [Nat.mul_comm]; exact hmul.symm⟩
  by_contra hs
  have ht := Nat.minFac_prime hqt.ne'
  have hdiv : q ∣ m := ⟨p,hmul.symm⟩
  have ht2 : p ≤ q.minFac := Nat.minFac_le_of_dvd ht.two_le
    (dvd_trans (Nat.minFac_dvd q) hdiv)
  have hsq : p*p ≤ q := le_trans (Nat.mul_le_mul ht2 ht2)
    (by simpa only [pow_two] using Nat.minFac_sq_le_self (by linarith : 0 < q) hs)
  have hh := Nat.mul_le_mul_right p hsq
  change U < p^3 at hp
  rw [hmul] at hh
  nlinarith

theorem exact_quantile_cube_crossing_equiv (C : ℕ) (above : ℕ → ℕ)
    (order : Antitone above) (ends : ∃ t, 10*above t ≤ C)
    {u k : ℕ} (hk : k^3 ≤ u) (hu : u < (k+1)^3) :
    10*above k ≤ C ↔ (Nat.find ends)^3 ≤ u := by
  constructor
  · intro h
    exact le_trans (Nat.pow_le_pow_left (Nat.find_min' ends h) 3) hk
  · intro h
    have hl : Nat.find ends ≤ k := by
      by_contra! hn
      have hh := Nat.pow_le_pow_left (show k+1 ≤ Nat.find ends from hn) 3
      linarith
    exact le_trans (Nat.mul_le_mul_left 10 (order hl)) (Nat.find_spec ends)

theorem squarorial_rail_packing_superadditive {ι : Type*} (R : Finset ι)
    (reserve slots : ι → ℕ) (h : ∀ r ∈ R, reserve r ≤ slots r) :
    ∑ r ∈ R, reserve r ≤ ∑ r ∈ R, slots r := Finset.sum_le_sum h

theorem wheel_210_strict_exception_certificate_schema {N p q r q90 : ℕ}
    (_lo : N^2 < p*q*r) (hi : p*q*r ≤ N^2+2*N)
    (hp : q90 < p) (hq : p ≤ q) (hr : q ≤ r) : q90^3 < N^2+2*N := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (le_refl p) hq) (le_trans hq hr)
  have hcube : q90^3 < p^3 := by gcongr
  exact lt_of_lt_of_le hcube (le_trans (by simpa [pow_succ] using hh) hi)

end Saito.Run36.FourWheelPacking
