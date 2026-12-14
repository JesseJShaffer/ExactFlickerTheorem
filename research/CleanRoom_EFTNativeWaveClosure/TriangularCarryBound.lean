module

public import MiddleFrameAverage

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The signed carry before division by the physical strike modulus. -/
def integerDivisorCarry (L H d : ℕ) : ℤ :=
  ((L % d : ℕ) : ℤ) - (((L + H) % d : ℕ) : ℤ)

def triangularCarrySum (L H d M : ℕ) : ℤ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, integerDivisorCarry (L + i + j) H d

theorem integer_carry_cast_div (L H d : ℕ) :
    (integerDivisorCarry L H d : ℚ) / d = physicalDivisorCarry L H d := by
  simp only [integerDivisorCarry, physicalDivisorCarry, Int.cast_sub, Int.cast_natCast]

private theorem periodic_sum_at (f : ℕ → ℤ) (d : ℕ) (hf : ∀ x, f (x + d) = f x)
    (a : ℕ) : (∑ j ∈ Finset.range d, f (a + j)) = ∑ j ∈ Finset.range d, f j := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h₁ : (∑ j ∈ Finset.range (d + 1), f (a + j)) =
        (∑ j ∈ Finset.range d, f (a + j)) + f a := by
      rw [Finset.sum_range_succ, hf]
    have h₂ : (∑ j ∈ Finset.range (d + 1), f (a + j)) =
        (∑ j ∈ Finset.range d, f (a + 1 + j)) + f a := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, add_assoc, add_comm 1]
    exact (add_right_cancel (h₂.symm.trans h₁)).trans ih

private theorem sum_periodic_cycles (f : ℕ → ℤ) (d n a : ℕ)
    (hf : ∀ x, f (x + d) = f x) (hz : (∑ j ∈ Finset.range d, f j) = 0) :
    (∑ j ∈ Finset.range (d * n + a), f j) = ∑ j ∈ Finset.range a, f j := by
  have hc (j : ℕ) : f (d * n + j) = f j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, show d * n + d + j = (d * n + j) + d by ac_rfl, hf, ih]
  have hzero : (∑ j ∈ Finset.range (d * n), f j) = 0 := by
    clear hc
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, periodic_sum_at f d hf, hz, add_zero]
  rw [Finset.sum_range_add, hzero, zero_add]
  exact Finset.sum_congr rfl fun j _ => hc j

private theorem sum_periodic_remainder (f : ℕ → ℤ) (d M : ℕ)
    (hf : ∀ x, f (x + d) = f x) (hz : (∑ j ∈ Finset.range d, f j) = 0) :
    (∑ j ∈ Finset.range M, f j) = ∑ j ∈ Finset.range (M % d), f j := by
  conv_lhs => rw [← Nat.div_add_mod M d]
  exact sum_periodic_cycles f d (M / d) (M % d) hf hz

private theorem carry_periodic (L H d i : ℕ) :
    integerDivisorCarry (L + (i + d)) H d = integerDivisorCarry (L + i) H d := by
  unfold integerDivisorCarry
  rw [← add_assoc, show L + i + d + H = (L + i + H) + d by ac_rfl]
  simp

private theorem carry_full_sum_zero (L H d : ℕ) :
    (∑ j ∈ Finset.range d, integerDivisorCarry (L + j) H d) = 0 := by
  have hf (x : ℕ) : (((x + d) % d : ℕ) : ℤ) = ((x % d : ℕ) : ℤ) := by simp
  unfold integerDivisorCarry
  rw [Finset.sum_sub_distrib, periodic_sum_at (fun x => ((x % d : ℕ) : ℤ)) d hf L]
  have herr (j : ℕ) : (((L + j + H) % d : ℕ) : ℤ) = (((L + H + j) % d : ℕ) : ℤ) := by
    rw [show L + j + H = L + H + j by ac_rfl]
  simp_rw [herr]
  rw [periodic_sum_at (fun x => ((x % d : ℕ) : ℤ)) d hf (L + H), sub_self]

/-- Both shift axes retain only their incomplete divisor periods. -/
theorem triangular_carry_eq_remainder_shifts (L H d M : ℕ) :
    triangularCarrySum L H d M = triangularCarrySum L H d (M % d) := by
  unfold triangularCarrySum
  simp_rw [sum_periodic_remainder (fun j => integerDivisorCarry (L + _ + j) H d)
    d M (carry_periodic (L + _) H d) (carry_full_sum_zero (L + _) H d)]
  rw [Finset.sum_comm]
  have hflip (i j : ℕ) : L + i + j = L + j + i := by ac_rfl
  simp_rw [hflip]
  simp_rw [sum_periodic_remainder (fun j => integerDivisorCarry (L + _ + j) H d)
    d M (carry_periodic (L + _) H d) (carry_full_sum_zero (L + _) H d)]

private def wrapPulse (L H d : ℕ) : ℤ :=
  if d ≤ L % d + H % d then 1 else 0

private theorem integer_carry_eq_wrap (L H d : ℕ) (hd : 0 < d) :
    integerDivisorCarry L H d = (d : ℤ) * wrapPulse L H d - (H % d : ℕ) := by
  let r := L % d
  let t := H % d
  have hr : r < d := Nat.mod_lt _ hd
  have ht : t < d := Nat.mod_lt _ hd
  have hmod : (L + H) % d = (r + t) % d := Nat.add_mod _ _ _
  unfold integerDivisorCarry wrapPulse
  change (r : ℤ) - (((L + H) % d : ℕ) : ℤ) =
    (d : ℤ) * (if d ≤ r + t then 1 else 0) - (t : ℤ)
  rw [hmod]
  by_cases hw : d ≤ r + t
  · have hsum : r + t - d + d < d + d := by
      rw [Nat.sub_add_cancel hw]
      exact Nat.add_lt_add hr ht
    have hw' : r + t - d < d := Nat.lt_of_add_lt_add_right hsum
    rw [ite_eq_left hw, Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt hw', Nat.cast_sub hw, Nat.cast_add]
    ring
  · rw [ite_eq_right hw, Nat.mod_eq_of_lt (Nat.lt_of_not_ge hw), Nat.cast_add]
    ring

private theorem wrap_full_sum (L H d : ℕ) (hd : 0 < d) :
    (∑ j ∈ Finset.range d, wrapPulse (L + j) H d) = (H % d : ℕ) := by
  have h := carry_full_sum_zero L H d
  simp_rw [integer_carry_eq_wrap _ H d hd, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  apply mul_left_cancel₀ hd'
  linarith only [h]

/-- The absolute numerator is bounded by one residual shift period
times the number of crossing residues in the endpoint displacement. -/
theorem triangular_carry_abs_le (L H d M : ℕ) (hd : 0 < d) :
    |triangularCarrySum L H d M| ≤ (d : ℤ) * (M % d) * (H % d) := by
  rw [triangular_carry_eq_remainder_shifts]
  let s := M % d
  let t := H % d
  let a := ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, wrapPulse (L + i + j) H d
  have hs : s ≤ d := (Nat.mod_lt M hd).le
  have hp (x : ℕ) : 0 ≤ wrapPulse x H d := by
    unfold wrapPulse
    split <;> norm_num
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hp (L + i + j)
  have hau : a ≤ (s : ℤ) * t := by
    calc
      a ≤ ∑ _i ∈ Finset.range s, (t : ℤ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← wrap_full_sum (L + i) H d hd]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs) (fun j _ _ => hp _)
      _ = _ := by simp
  have hD : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg _
  have hS : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg _
  have hT : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg _
  have hs' : (s : ℤ) ≤ d := by exact_mod_cast hs
  have hsum : triangularCarrySum L H d s = (d : ℤ) * a - (s : ℤ) * s * t := by
    unfold triangularCarrySum a
    simp_rw [integer_carry_eq_wrap _ H d hd, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, t]
    ring
  change |triangularCarrySum L H d s| ≤ (d : ℤ) * s * t
  rw [hsum, abs_le]
  constructor
  · have low := mul_le_mul_of_nonneg_right hs' (mul_nonneg hS hT)
    nlinarith only [low, mul_nonneg hD ha]
  · have high := mul_le_mul_of_nonneg_left hau hD
    nlinarith only [high, mul_nonneg (mul_nonneg hS hS) hT]

/-- The shortened physical quotient after a cut on the whole lifted
strike modulus, which includes the kept source. -/
theorem above_product_cut_quotient_bound {L U p d Q v : ℕ}
    (hcut : Q < p * d) (hlo : L < p * d * v) (hhi : p * d * v ≤ U) :
    v ∈ Finset.Icc 1 (U / (Q + 1)) := by
  have hv : 0 < v := Nat.pos_of_ne_zero fun hz => by simp [hz] at hlo
  refine Finset.mem_Icc.mpr ⟨hv, (Nat.le_div_iff_mul_le (Nat.succ_pos Q)).mpr ?_⟩
  rw [mul_comm v]
  exact (Nat.mul_le_mul_right v hcut).trans hhi

/-- The positional weight follows the same physical product through
the reciprocal change of summation order. -/
theorem weighted_lifted_product_cut_dual (S : Finset ℕ) (L U p Q : ℕ)
    (weight : ℕ → ℤ) :
    (∑ t ∈ S.powerset.filter (fun t => Q < p * ∏ s ∈ t, s),
      (-1 : ℤ) ^ t.card *
        ∑ v ∈ Finset.Ioc (L / (p * ∏ s ∈ t, s)) (U / (p * ∏ s ∈ t, s)),
          weight (p * (∏ s ∈ t, s) * v)) =
    ∑ v ∈ Finset.Icc 1 (U / (Q + 1)),
      ∑ t ∈ S.powerset.filter (fun t => Q < p * ∏ s ∈ t, s),
        if L < p * (∏ s ∈ t, s) * v ∧ p * (∏ s ∈ t, s) * v ≤ U
        then (-1 : ℤ) ^ t.card * weight (p * (∏ s ∈ t, s) * v) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  let d := ∏ s ∈ t, s
  have hcut : Q < p * d := (Finset.mem_filter.mp ht).2
  have hpd : 0 < p * d := (Nat.zero_le Q).trans_lt hcut
  have hclip : Finset.Ioc (L / (p * d)) (U / (p * d)) =
      (Finset.Icc 1 (U / (Q + 1))).filter (fun v => L < p * d * v ∧ p * d * v ≤ U) := by
    ext v
    rw [Finset.mem_Ioc, Finset.mem_filter, Nat.div_lt_iff_lt_mul hpd, Nat.le_div_iff_mul_le hpd,
      mul_comm v]
    exact ⟨fun h => ⟨above_product_cut_quotient_bound hcut h.1 h.2, h⟩, And.right⟩
  rw [← Finset.sum_filter, ← hclip, Finset.mul_sum]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
