import Goldbach.Research.OffsetTimingReciprocalWave
import Goldbach.Research.PairedFTDMWave
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Wilson

/-! Exact factorial remainders, the cube-shell prime detector and the
reciprocal digit tail of a placed off-diagonal Goldbach witness. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

open Goldbach.Research.OffsetTimingReciprocalWave (subcubic_semiprime_factorization)
open Goldbach.Research.PairedFTDMWave (pulseRSC pulse_species_prime_iff)
open ExactSpecies.ExactSpecies_canonicalDefinitions (classify5Tuple)

/-- The running remainder after the m-th factorial place of u/v. -/
def factRem (u v : ℕ) : ℕ → ℕ
  | 0 => u % v
  | m + 1 => ((m + 1) * factRem u v m) % v

def factDigit (u v k : ℕ) : ℕ := if 2 ≤ k then k * factRem u v (k - 1) / v else 0

theorem factRem_eq (u v m : ℕ) : factRem u v m = m.factorial * u % v := by
  induction m with
  | zero => simp [factRem]
  | succ m ih => rw [factRem, ih, Nat.mul_mod_mod, Nat.factorial_succ, Nat.mul_assoc]

theorem digit_and_remainder {u v k : ℕ} (hk : 2 ≤ k) :
    v * factDigit u v k + factRem u v k = k * factRem u v (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk))
  simpa [factDigit, hk, factRem, Nat.add_comm] using Nat.div_add_mod ((j + 1) * factRem u v j) v

/-- One factorial remainder separates all primes from both semiprime species
on the rough cube shell. The square case uses the two factors in (q+q)!. -/
theorem cube_shell_factorial {p n : ℕ} (hp : 5 ≤ p) (hr : p ≤ n.minFac)
    (hlo : p * p ≤ n) (hhi : n < p ^ 3) :
    n.Prime ↔ factRem 1 n (p * p - 1) ≠ 0 := by
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₂ : 2 ≤ p * p := (by norm_num : 2 ≤ 5 * 5).trans (Nat.mul_le_mul hp hp)
  have hpsub : p * p - 1 + 1 = p * p := Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp₂)
  rw [factRem_eq, Nat.mul_one, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hn hd
    have hle : n ≤ p * p - 1 := hn.dvd_factorial.mp hd
    linarith only [hle, hpsub, hlo]
  · intro hsurv
    by_contra hn
    have hpred : p - 1 + 1 = p := Nat.sub_add_cancel hp₀
    obtain ⟨q, r, hq, hr', hpq, hqr, hprod, _⟩ := subcubic_semiprime_factorization
      (hp₂.trans hlo) (show p - 1 < n.minFac by linarith only [hpred, hr]) le_rfl (hpred.symm ▸ hhi) hn
    rw [hpred] at hpq
    apply hsurv
    rw [hprod] at hhi ⊢
    rcases lt_or_eq_of_le hqr with hlt | rfl
    · have hrbound : r < p * p := Nat.lt_of_mul_lt_mul_left (a := p)
        ((Nat.mul_le_mul_right r hpq).trans_lt (by simpa [pow_succ, Nat.mul_assoc] using hhi))
      have hrle : r ≤ p * p - 1 := Nat.le_sub_one_of_lt hrbound
      exact ((Nat.coprime_primes hq hr').mpr hlt.ne).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_factorial hq.pos (Nat.le_trans (Nat.le_of_lt hlt) hrle)) (Nat.dvd_factorial hr'.pos hrle)
    · have hs : q + q < p * p := by
        by_contra! h
        have h₁ := Nat.mul_le_mul h h
        have h₂ := Nat.mul_lt_mul_of_pos_left hhi (by norm_num : 0 < 4)
        have h₃ := Nat.mul_le_mul_right (p ^ 3) (by linarith only [hp] : 4 ≤ p)
        nlinarith only [h₁, h₂, h₃]
      have hqf := Nat.dvd_factorial hq.pos (le_refl q)
      exact (Nat.mul_dvd_mul hqf hqf).trans ((Nat.factorial_mul_factorial_dvd_factorial_add q q).trans
        (Nat.factorial_dvd_factorial (Nat.le_sub_one_of_lt hs)))

/-- The same shell test reads the native exact-species prime channel. -/
theorem shell_receiver {A p n : ℕ} (hp : 5 ≤ p) (hr : p ≤ n.minFac)
    (hlo : p * p ≤ n) (hhi : n < p ^ 3) :
    classify5Tuple (pulseRSC A n) = .P_A ↔ factRem 1 n (p * p - 1) ≠ 0 :=
  (pulse_species_prime_iff A n ((by norm_num : 2 ≤ 5 * 5).trans ((Nat.mul_le_mul hp hp).trans hlo))).trans
    (cube_shell_factorial hp hr hlo hhi)

/-- Once p divides m!, the numerator p+q at denominator pq has precisely
p times the remainder of 1/q. This also explains termination at q. -/
theorem reciprocal_remainder {p q m : ℕ} (h : p ∣ m.factorial) :
    factRem (p + q) (p * q) m = p * factRem 1 q m := by
  rw [factRem_eq, factRem_eq, Nat.mul_one, Nat.mul_add]
  have hd : p * q ∣ m.factorial * q := Nat.mul_dvd_mul_right h q
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod, Nat.mul_comm m.factorial p,
    Nat.mul_mod_mul_left]

theorem reciprocal_digit {p q k : ℕ} (hp : 0 < p) (hk : p < k) :
    factDigit (p + q) (p * q) k = factDigit 1 q k := by
  have h₂ : 2 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hp) hk)
  simp only [factDigit, ite_eq_left h₂,
    reciprocal_remainder (Nat.dvd_factorial hp (Nat.le_sub_one_of_lt hk)),
    Nat.mul_left_comm k p, Nat.mul_div_mul_left _ _ hp]

/-- The last digit and the zero remainder at the greater prime on a placed pair. -/
theorem witness_wilson_lock {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    factDigit (p + q) (p * q) q = q - 1 ∧ factRem (p + q) (p * q) q = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hw := congrArg ZMod.val (ZMod.wilsons_lemma q)
  have hneg : (-1 : ZMod q).val = q - 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    exact ZMod.val_neg_one j
  rw [ZMod.val_natCast, hneg] at hw
  constructor
  · rw [reciprocal_digit hp.pos hlt, factDigit, ite_eq_left hq.two_le, factRem_eq, Nat.mul_one,
      Nat.mul_div_cancel_left _ hq.pos]
    exact hw
  · rw [reciprocal_remainder (Nat.dvd_factorial hp.pos hlt.le), factRem_eq, Nat.mul_one,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hq.pos le_rfl), Nat.mul_zero]

/-- The smaller candidate cutoff p=3 leaves the composite 25 alive at depth 8.
At p=5 its square dies, and the placed witness 100=11+89 has final digit 88. -/
theorem factorial_checkpoints :
    factRem 1 25 8 = 20 ∧ factRem 1 25 24 = 0 ∧ factDigit 100 (11 * 89) 89 = 88 :=
  ⟨rfl, rfl, (witness_wilson_lock (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 89) (by norm_num)).1⟩

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
