import Goldbach.Research.TernaryContinuance.FactorialDigits
import Mathlib.Data.Nat.Factorial.BigOperators

/-! The top factorial digit of a prime power, including the boundary k=p
where the last multiplier contributes two copies of p. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

private def block (a s : ℕ) : ℕ := ∏ i ∈ Finset.range s, (a + i + 1)

private theorem factorial_block (a s : ℕ) : (a + s).factorial = a.factorial * block a s := by
  rw [Nat.factorial_eq_prod_range_add_one (a + s), Finset.prod_range_add, Finset.prod_range_add_one_eq_factorial]
  rfl

/-- Extract every multiple of p and reduce each intervening block by Wilson. -/
private theorem wilson_blocks {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ∃ b : ℕ, ((j + 1) * p - 1).factorial = p ^ j * b ∧
      (b : ZMod p) = (-1) ^ (j + 1) * (j.factorial : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  induction j with
  | zero =>
    exact ⟨(p - 1).factorial, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨b, hprod, hu⟩ := ih
    let a := (j + 1) * p
    have ha : 0 < a := Nat.mul_pos (Nat.succ_pos _) hp.pos
    have hlen : (j + 1 + 1) * p - 1 = a + (p - 1) := by
      dsimp [a]; rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_assoc hp.pos]
    have hf : a.factorial = a * (a - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel ha, Nat.factorial_succ]
      rw [Nat.sub_add_cancel ha]
    have hb : (block a (p - 1) : ZMod p) = -1 := calc
      _ = ∏ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) := by simp [block, a]
      _ = ((p - 1).factorial : ZMod p) := by rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
      _ = -1 := ZMod.wilsons_lemma p
    refine ⟨(j + 1) * b * block a (p - 1), ?_, ?_⟩
    · rw [hlen, factorial_block, hf, hprod, pow_succ]
      dsimp [a]
      ac_rfl
    · rw [Nat.cast_mul, Nat.cast_mul, hu, hb, pow_succ (-1 : ZMod p) (j + 1),
        Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring

/-- FD-7 in natural coordinates. The least factorial multiple is kp, and
the last digit retains the signed Wilson block product modulo p. -/
theorem prime_power_depth_digit {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k ≤ p) :
    depth (p ^ k) = k * p ∧ factDigit 1 (p ^ k) (k * p) =
      k * (((if k % 2 = 0 then 1 else p - 1) * (k - 1).factorial) % p) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  obtain ⟨b, hfactor, hunit⟩ := wilson_blocks hp j
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let t := (j + 1) * p
  have ht : 2 ≤ t := by
    exact hp.two_le.trans (by simpa [t] using Nat.mul_le_mul_right p (Nat.succ_pos j))
  have ht1 : 1 ≤ t := Nat.le_trans (Nat.le_succ 1) ht
  have hv : 2 ≤ p ^ (j + 1) := hp.two_le.trans (by
    rw [pow_succ]; simpa using Nat.mul_le_mul_right p (Nat.pow_pos hp.pos (n := j)))
  have hu : (b : ZMod p) ≠ 0 := by
    rw [hunit]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (fun h => (Nat.not_succ_le_self j) (hkp.trans (hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff ..).mp h))))
  have hrem : factRem 1 (p ^ (j + 1)) (t - 1) = p ^ j * (b % p) := by
    rw [factRem_eq, Nat.mul_one, hfactor, pow_succ, Nat.mul_mod_mul_left]
  have hb : b % p ≠ 0 := fun h => hu ((ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero h))
  have htprod : t.factorial = t * (t - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel ht1, Nat.factorial_succ]
    rw [Nat.sub_add_cancel ht1]
  have hd : p ^ (j + 1) ∣ t.factorial := by
    refine ⟨(j + 1) * b, ?_⟩
    rw [htprod, hfactor, pow_succ]; dsimp [t]; ac_rfl
  have spec := depth_spec hv
  have hdepth : depth (p ^ (j + 1)) = t := by
    apply le_antisymm ((spec.2.2.2 _ ht1).mpr hd)
    by_contra! hlt
    have hz := (remainder_zero_iff (Nat.coprime_one_left _)).mpr
      ((spec.2.2.2 (t - 1) (Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht))).mp
        (Nat.le_sub_one_of_lt hlt))
    exact (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hb) (hrem.symm.trans hz)
  have hsign : ((if (j + 1) % 2 = 0 then 1 else p - 1 : ℕ) : ZMod p) = (-1) ^ (j + 1) := by
    split_ifs with h
    · rw [(Nat.even_iff.mpr h).neg_one_pow, Nat.cast_one]
    · have hodd : Odd (j + 1) := Nat.odd_iff.mpr ((Nat.mod_two_eq_zero_or_one (j + 1)).resolve_left h)
      rw [hodd.neg_one_pow, Nat.cast_sub hp.pos]
      simp
  have hval : b % p = ((if (j + 1) % 2 = 0 then 1 else p - 1) * j.factorial) % p := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, hsign, hunit]
  refine ⟨hdepth, ?_⟩
  change factDigit 1 (p ^ (j + 1)) t = _
  rw [factDigit, ite_eq_left ht, hrem, pow_succ]
  have hnum : t * (p ^ j * (b % p)) = (p ^ j * p) * ((j + 1) * (b % p)) := by
    dsimp [t]; ac_rfl
  rw [hnum, Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos hp.pos _) hp.pos), hval, Nat.succ_sub_one]

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
