import Mathlib

namespace Saito.Run28.SweetSpot

/-- Largest possible q-cofactor after the two strict owner cuts. -/
def bankEnd (n W : ℕ) : ℕ :=
  (n ^ 2 + 2 * n) / (W + 1) ^ 2

/-- A bank index left after the first unknown prime square. -/
def unseen (n W P : ℕ) : Finset ℕ :=
  (Finset.range (bankEnd n W + 1)).filter fun b => P ^ 2 ≤ b

/-- Any raw incidence has its actual cofactor inside the displayed bank. -/
theorem physical_cofactor_le (n W j q b : ℕ) (hj : W < j) (hq : W < q)
    (hu : j * (q * b) ≤ n ^ 2 + 2 * n) : b ≤ bankEnd n W := by
  unfold bankEnd
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < (W + 1) ^ 2)).2
  have hw : (W + 1) ^ 2 ≤ j * q := by
    simpa [pow_two] using
      Nat.mul_le_mul (Nat.succ_le_of_lt hj) (Nat.succ_le_of_lt hq)
  calc
    b * (W + 1) ^ 2 ≤ b * (j * q) := Nat.mul_le_mul_left b hw
    _ = j * (q * b) := by ring
    _ ≤ n ^ 2 + 2 * n := hu

/-- An integer at most (n+1)^2-1 is strictly below (P(W+1))^2
    whenever n+1 is at most P(W+1). -/
theorem bankEnd_lt_of_bound (n W P : ℕ) (h : n + 1 ≤ P * (W + 1)) :
    bankEnd n W < P ^ 2 := by
  unfold bankEnd
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (W + 1) ^ 2)).2
  have hsq := Nat.mul_le_mul h h
  nlinarith [hsq]

/-- The exact integer cutoff also gives the reverse implication. -/
theorem bankEnd_lt_iff (n W P : ℕ) :
    bankEnd n W < P ^ 2 ↔ n + 1 ≤ P * (W + 1) := by
  constructor
  · intro h
    by_contra hback
    have hbase : P * (W + 1) ≤ n :=
      Nat.le_of_lt_succ (Nat.lt_of_not_ge hback)
    have hsq := Nat.mul_le_mul hbase hbase
    have hnum := (Nat.div_lt_iff_lt_mul
      (by positivity : 0 < (W + 1) ^ 2)).1 h
    nlinarith [hsq]
  · exact bankEnd_lt_of_bound n W P

theorem unseen_empty (n W P : ℕ) (h : n + 1 ≤ P * (W + 1)) :
    unseen n W P = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hm := Finset.mem_filter.mp hb
  have hle : b ≤ bankEnd n W := Nat.le_of_lt_succ (Finset.mem_range.mp hm.1)
  exact (Nat.not_le_of_lt (bankEnd_lt_of_bound n W P h)) (hm.2.trans hle)

/-- The upper interval, filtered against all head-prime divisors. -/
def screenedUnseen (n W C P : ℕ) : Finset ℕ :=
  (unseen n W P).filter fun b =>
    (Finset.range (C+1)).filter (fun q => Nat.Prime q ∧ q ∣ b) = ∅

theorem screened_empty (n W C P : ℕ) (h : n + 1 ≤ P * (W + 1)) :
    screenedUnseen n W C P = ∅ := by
  simp [screenedUnseen, unseen_empty n W P h]

theorem physical_b_lt_square (n W P j q b : ℕ) (hj : W < j) (hq : W < q)
    (hu : j * (q * b) ≤ n ^ 2 + 2 * n) (h : n + 1 ≤ P * (W + 1)) :
    b < P ^ 2 :=
  lt_of_le_of_lt (physical_cofactor_le n W j q b hj hq hu)
    (bankEnd_lt_of_bound n W P h)

theorem sweetSpot_20000000 :
    unseen 20000000 60060 401 = ∅ :=
  unseen_empty _ _ _ (by norm_num)

theorem screened_20000000 : screenedUnseen 20000000 60060 397 401 = ∅ :=
  screened_empty _ _ _ _ (by norm_num)

theorem exact_bank_20000000 :
    bankEnd 20000000 60060 = 110885 := by
  norm_num [bankEnd]

theorem raw_horizon_20000000 :
    60060 ^ 3 < (20000000 : ℕ) ^ 2 := by norm_num

/-- Concrete independent witness of population at the base shell. -/
theorem actual_raw_member_20000000 :
    ∃ j q b : ℕ, 60060 < j ∧ 60060 < q ∧ Nat.Prime q ∧ q ≤ b ∧
      163553086 < q*b ∧
      20000000^2 < j*(q*b) ∧ j*(q*b) ≤ 20000000^2+2*20000000 := by
  refine ⟨110738, 60077, 60125, ?_⟩
  norm_num

theorem sweetSpot_50000000 :
    unseen 50000000 120120 431 = ∅ :=
  unseen_empty _ _ _ (by norm_num)

theorem screened_50000000 : screenedUnseen 50000000 120120 421 431 = ∅ :=
  screened_empty _ _ _ _ (by norm_num)

theorem exact_bank_50000000 :
    bankEnd 50000000 120120 = 173261 := by
  norm_num [bankEnd]

theorem raw_horizon_50000000 :
    120120 ^ 3 < (50000000 : ℕ) ^ 2 := by norm_num

theorem actual_raw_member_50000000 :
    ∃ j q b : ℕ, 120120 < j ∧ 120120 < q ∧ Nat.Prime q ∧ q ≤ b ∧
      458502021 < q*b ∧
      50000000^2 < j*(q*b) ∧ j*(q*b) ≤ 50000000^2+2*50000000 := by
  refine ⟨173188, 120121, 120172, ?_⟩
  norm_num

end Saito.Run28.SweetSpot
