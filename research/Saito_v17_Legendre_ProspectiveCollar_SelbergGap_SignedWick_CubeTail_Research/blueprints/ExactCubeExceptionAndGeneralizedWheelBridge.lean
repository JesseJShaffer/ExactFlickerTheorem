import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Saito.Run34.CubeWheel

private theorem odd_gap {a p : ℕ} (hp : Odd p) (ha : Odd a) (lt : p < a) :
    p+2 ≤ a := by
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := ha
  have h : x < y := by linarith
  linarith [Nat.succ_le_of_lt h]

theorem exact_cube_only_exception {p n a b : ℕ} (hp : Odd p)
    (pp : 3 ≤ p) (ha : Odd a) (hb : Odd b) (pa : p ≤ a) (pb : p ≤ b)
    (lo : n^2 < p^3) (hi : p*a*b ≤ n^2+2*n) : a=p ∧ b=p := by
  have s : n < p*p := by
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self h,
      Nat.mul_le_mul_left (p*p*p) (show 1 ≤ p by linarith)]
  constructor
  · by_contra! h
    have u := odd_gap hp ha (lt_of_le_of_ne pa (Ne.symm h))
    have v := Nat.mul_le_mul (Nat.mul_le_mul_left p u) pb
    nlinarith
  · by_contra! h
    have u := odd_gap hp hb (lt_of_le_of_ne pb (Ne.symm h))
    have v := Nat.mul_le_mul (Nat.mul_le_mul_left p pa) u
    nlinarith

theorem strict_upper_cube_forces_semiprime {u p a b : ℕ}
    (hc : u < p^3) (ha : p ≤ a) (hb : p ≤ b) : u < p*a*b := by
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left p ha) hb]

private theorem end_incompatible {q m a b : ℕ} (cop : a.Coprime b)
    (hq : q.Prime) (ht : ¬ q ∣ 2) (hm : q ∣ m) (hb : q ∣ b)
    (he : q ∣ m+2*(a+3*b)) : False := by
  have hd := (Nat.dvd_add_iff_right hm).mpr he
  have hs := (hq.dvd_mul.mp hd).resolve_left ht
  have h3 : q ∣ 3*b := dvd_mul_of_dvd_right hb 3
  have hh : q ∣ a := (Nat.dvd_add_iff_left h3).mpr hs
  have h := Nat.dvd_gcd hh hb
  rw [cop.gcd_eq_one] at h
  exact hq.not_dvd_one h

private theorem no_two {q : ℕ} (hq : 2 < q) : ¬ q ∣ 2 := fun hd =>
  (not_le_of_gt hq) (Nat.le_of_dvd (by norm_num) hd)

theorem same_owner_fibonacci_jump_exclusion_one {q m a b : ℕ}
    (cop : a.Coprime b) (hq : q.Prime) (h : 2 < q) :
    ¬ (q ∣ m ∧ q ∣ m+2*b ∧ q ∣ m+2*(a+3*b)) := by
  rintro ⟨hm,hs,he⟩
  exact end_incompatible cop hq (no_two h) hm
    ((hq.dvd_mul.mp ((Nat.dvd_add_iff_right hm).mpr hs)).resolve_left (no_two h)) he

theorem same_owner_fibonacci_jump_exclusion_two {q m a b : ℕ}
    (cop : a.Coprime b) (hq : q.Prime) (h : 2 < q) :
    ¬ (q ∣ m ∧ q ∣ m+4*b ∧ q ∣ m+2*(a+3*b)) := by
  rintro ⟨hm,hs,he⟩
  have hd := (Nat.dvd_add_iff_right hm).mpr hs
  have h4 : ¬ q ∣ 4 := by
    change ¬ q ∣ 2*2
    exact fun d => (hq.dvd_mul.mp d).elim (no_two h) (no_two h)
  exact end_incompatible cop hq (no_two h) hm ((hq.dvd_mul.mp hd).resolve_left h4) he

end Saito.Run34.CubeWheel
