module

public import TriprimeWavePayment

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The physical successor square shortens the complementary quotient twice. -/
theorem diagonal_complement_cut {q r c z N A : ℕ}
    (hk : N < q*r) (hc : r < c)
    (hx : q*r*(c*z) < (N+1)*(N+1)) :
    z < q ∧ ((N+1)*(N+1) ≤ q*r*((r+1)*(A+1)) → z ≤ A) := by
  constructor
  · by_contra! hz
    have h : N+1 ≤ c*z := by
      rw [mul_comm]
      exact hk.trans_le (Nat.mul_le_mul hz hc.le)
    exact hx.not_ge (Nat.mul_le_mul hk h)
  · intro h
    by_contra! hz
    exact hx.not_ge (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hz)))

/-- The trial on the fixed r axis is outside even the unreserved power cut.
This fixes the shift at zero for every source above r. -/
theorem diagonal_no_trial {q r c N : ℕ} (hk : N < q*r) (hc : r < c)
    (a : ℕ) (ha : 0 < a) : N^4 < r^3*(q*c*a)^4 := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have h : N < q*c*a := hk.trans_le ((Nat.mul_le_mul_left q hc.le).trans
    (Nat.le_mul_of_pos_right _ ha))
  exact (Nat.pow_lt_pow_left h (by norm_num : (4 : ℕ) ≠ 0)).trans_le
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos hr))

/-- Exact depth may exceed the prefix. Only the product of distinct labels
is needed for this vanishing statement. -/
theorem radical_marked_high_zero {A z : ℕ}
    (hA : (∏ t ∈ z.primeFactors, t) ≤ A) : markedHigh z A 0 = 0 := by
  have hl : vaughanLow z 0 = 0 := by
    unfold vaughanLow shadowDivisorWeight
    refine Finset.sum_eq_zero fun t ht => ?_
    have hp : 0 < ∏ i ∈ t, i :=
      Finset.prod_pos fun i hi => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht hi)).1.pos
    simp [hp.ne']
  rw [markedHigh,hl,add_zero]
  unfold vaughanHigh shadowDivisorWeight
  refine Finset.sum_eq_zero fun t ht => ?_
  have h : (∏ i ∈ t, i) ≤ A := le_trans
    (Finset.prod_le_prod_of_subset_of_one_le (Finset.mem_powerset.mp ht)
      (fun i hi _ => (Nat.mem_primeFactors.mp hi).1.one_lt.le)) hA
  simp [h]

private theorem label_le_radical {z p : ℕ} (hp : p ∈ z.primeFactors) :
    p ≤ ∏ i ∈ z.primeFactors, i := by
  have h : ({p} : Finset ℕ) ⊆ z.primeFactors := Finset.singleton_subset_iff.mpr hp
  simpa using Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => i) h
    (fun i hi _ => (Nat.mem_primeFactors.mp hi).1.one_lt.le)

/-- On a diagonal hit no second mark survives the C cutoff. -/
theorem diagonal_unique_mark {q r c z A C : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hc : c.Prime) (hz : 0 < z) (hqr : q < r) (hrc : r < c)
    (hA : (∏ i ∈ z.primeFactors, i) ≤ A) (hAC : A ≤ C) (hCr : C ≤ r) :
    singlePrimeMarks (q*r) (c*z) C = {c} := by
  have hp := Nat.mul_pos hc.pos hz
  have hlt := hCr.trans_lt hrc
  have ht (p : ℕ) (hd : p ∈ z.primeFactors) : p ≤ C :=
    (label_le_radical hd).trans (hA.trans hAC)
  apply Finset.ext
  intro p
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨hpf,hCp,_⟩ := Finset.mem_filter.mp h
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hpf
    rcases hpp.dvd_mul.mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hpp hc).mp h
    · exact False.elim (hCp.not_ge (ht p (Nat.mem_primeFactors.mpr ⟨hpp,h,hz.ne'⟩)))
  · rintro rfl
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hc,dvd_mul_right p z,hp.ne'⟩, hlt, ?_⟩
    rw [Nat.mul_div_cancel_left _ hc.pos]
    intro hd
    rcases hc.dvd_mul.mp hd with h|h
    · rcases hc.dvd_mul.mp h with h|h
      · exact (hqr.trans hrc).ne' ((Nat.prime_dvd_prime_iff_eq hc hq).mp h)
      · exact hrc.ne' ((Nat.prime_dvd_prime_iff_eq hc hr).mp h)
    · exact hlt.not_ge (ht p (Nat.mem_primeFactors.mpr ⟨hc,h,hz.ne'⟩))

/-- Both parts on the whole marked bank, including repeated prime powers
inside z. The second read vanishes separately. -/
theorem diagonal_whole_payment {q r c z A C : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hc : c.Prime) (hz : 0 < z) (hqr : q < r) (hrc : r < c)
    (hA : (∏ i ∈ z.primeFactors, i) ≤ A) (hAC : A ≤ C) (hCr : C ≤ r)
    (w : ℕ → ℚ) (d : ℕ → ℕ) (hd : d c = 0) :
    (∑ p ∈ singlePrimeMarks (q*r) (c*z) C,
      w p * markedHigh (c*z/p) A (d p)) = 0 ∧
    (∑ p ∈ singlePrimeMarks (q*r) (c*z) C,
      w p * markedLow (c*z/p) A (d p)) = if z = 1 then w c else 0 := by
  rw [diagonal_unique_mark hq hr hc hz hqr hrc hA hAC hCr, Finset.sum_singleton,
    Finset.sum_singleton, hd, Nat.mul_div_cancel_left _ hc.pos, radical_marked_high_zero hA,
    mul_zero]
  have h := vaughan_all_rank_transfer hz A
  have hh := radical_marked_high_zero hA
  unfold markedHigh at hh
  simp only [markedLow]
  have hl : vaughanLow z A - vaughanLow z 0 = if z = 1 then 1 else 0 := by
    linarith only [h,hh]
  rw [hl]
  by_cases he : z = 1 <;> simp [he]

/-- A nonempty set of separated labels gives the same number of credits
in the high read and compulsory negative units in the prefix. -/
theorem placed_interval_two_signs {A D u c : ℕ} (hc : c ∈ u.primeFactors)
    (hz : 1 < u/c) (hd : 1 ≤ D) (ha : D ≤ A) (E : Finset ℕ) (he : E.Nonempty)
    (hh : ∀ p ∈ E, p ∈ (u/c).primeFactors ∧ D < p ∧ p ≤ A ∧
      ∀ t ∈ (u/c/p).primeFactors, A < t*t ∧ A < p*t) :
    (E.card : ℚ) ≤ markedHigh (u/c) A D ∧ markedLow (u/c) A D ≤ -(E.card : ℚ) := by
  have hn : u ≠ c := by
    intro heq
    rw [heq,Nat.div_self (Nat.mem_primeFactors.mp hc).1.pos] at hz
    exact lt_irrefl _ hz
  have hp := interval_label_credit hz hd ha E he hh
  have h := marked_source_cancellation hc A D
  rw [ite_eq_right hn] at h
  change (E.card : ℚ) ≤ markedHigh (u/c) A D at hp
  exact ⟨hp,by linarith⟩

/-- Uniform square-endpoint threshold for the entire marked residual.
Only the upper endpoint, the two source labels, and a mark above r are used. -/
theorem diagonal_shell_extinction {q r c z N A C : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hc : c.Prime) (hz : 0 < z)
    (hqr : q < r) (hrc : r < c) (hk : N < q*r)
    (hu : q*r*(c*z) < (N+1)*(N+1))
    (hclip : (N+1)*(N+1) ≤ q*r*((r+1)*(A+1))) (hAC : A ≤ C) (hCr : C ≤ r)
    (w : ℕ → ℚ) (d : ℕ → ℕ)
    (htry : 0 < d c → r^3*(q*c*d c)^4 ≤ N^4) :
    (∑ p ∈ singlePrimeMarks (q*r) (c*z) C,
      w p * markedHigh (c*z/p) A (d p)) = 0 ∧
    (∑ p ∈ singlePrimeMarks (q*r) (c*z) C,
      w p * markedLow (c*z/p) A (d p)) = if z = 1 then w c else 0 := by
  have hA := (Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd z)).trans
    ((diagonal_complement_cut hk hrc hu).2 hclip)
  have hd : d c = 0 := Nat.eq_zero_of_not_pos fun hp =>
    (diagonal_no_trial hk hrc _ hp).not_ge (htry hp)
  exact diagonal_whole_payment hq hr hc hz hqr hrc hA hAC hCr w d hd


end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
