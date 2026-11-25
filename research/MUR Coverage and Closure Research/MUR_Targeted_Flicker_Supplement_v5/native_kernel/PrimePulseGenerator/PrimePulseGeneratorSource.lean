module

public import Topologies.Domains.PvenDomains
public import Topologies.PureBaseN

set_option autoImplicit false

namespace ExactFlickerTheorem.PrimePulseGenerator.PrimePulseGeneratorSource

@[expose] public section

/-- Pure arithmetic divisibility pulse `B_pulse(q, p, d) = (p + d) / q - (p + d - 1) / q` (`∈ {0, 1}`). -/
def bPulse (q p d : ℕ) : ℕ :=
  (p + d) / q - (p + d - 1) / q

/-- Executable survivor indicator `∏_{q ∈ primes} (1 - bPulse q p_n d)`. -/
def survivorIndicator (primes : List ℕ) (p_n d : ℕ) : ℕ :=
  primes.foldl (fun acc q => acc * (1 - bPulse q p_n d)) 1

/-- Cumulative prefix non-survivor product `∏_{j=1}^k (1 - S_n(j))`. -/
def failPrefixProdNat (primes : List ℕ) (p_n k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc j => acc * (1 - survivorIndicator primes p_n (j + 1))) 1

/-- First-survivor one-hot selector `J_n(d) = S_n(d) * ∏_{j=1}^{d-1} (1 - S_n(j))`. -/
def firstSurvivorSelectorNat (primes : List ℕ) (p_n d : ℕ) : ℕ :=
  survivorIndicator primes p_n d * failPrefixProdNat primes p_n (d - 1)

/-- Exact arithmetic next-prime gap `1 + ∑_{k=1}^{p_n - 1} ∏_{d=1}^k (1 - S_n(d))` (`P(n+1)` Version 3 / `S1ML-EQ-154`). -/
def nextPrimeGapNat (primes : List ℕ) (p_n : ℕ) : ℕ :=
  1 + (List.range (p_n - 1)).foldl (fun sum k => sum + failPrefixProdNat primes p_n (k + 1)) 0

/-- Exact zero-run gap next-prime evaluator `p_{n+1} = p_n + nextPrimeGapNat primes p_n` (`P(n+1)` Version 3 / Part II Version 1). -/
def nextPrimeNat (primes : List ℕ) (p_n : ℕ) : ℕ :=
  p_n + nextPrimeGapNat primes p_n

/-- One-hot first-survivor next-prime evaluator `p_n + ∑_{d=1}^{p_n - 1} d * J_n(d)` (`P(n+1)` Version 2 / `S1ML-EQ-153`). -/
def nextPrimeOneHotNat (primes : List ℕ) (p_n : ℕ) : ℕ :=
  p_n + (List.range (p_n - 1)).foldl
    (fun sum k => sum + (k + 1) * firstSurvivorSelectorNat primes p_n (k + 1)) 0

/-- Ring-generic prefix failure product and one-hot first-survivor selector over any `[CommRing R]`. -/
def failProd {R : Type*} [CommRing R] (S : ℕ → R) (idx : ℕ) : R :=
  ∏ j ∈ Finset.range idx, (1 - S j)

def firstSurvivorSelector {R : Type*} [CommRing R] (S : ℕ → R) (idx : ℕ) : R :=
  S idx * failProd S idx

/-- Set of candidates `n ≥ 2` surviving all proper pulse channels `2 ≤ q < n`. -/
def ArithmeticPulsePrimeSet : Set ℕ :=
  {n : ℕ | 2 ≤ n ∧ ∀ q : ℕ, 2 ≤ q → q < n → bPulse q (n - 1) 1 = 0}

private theorem div_sub_pred_div_of_dvd {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (hdvd : q ∣ m) :
    m / q - (m - 1) / q = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  rcases k with _ | k'
  · rw [mul_zero] at hm
    linarith
  · have h_decomp : q * (k' + 1) - 1 = (q - 1) + k' * q := by
      apply Nat.sub_eq_of_eq_add
      have hqk : q * (k' + 1) = q + k' * q := by ring
      have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
      linarith
    have h_lt : q - 1 < q := Nat.sub_lt hq Nat.zero_lt_one
    have h1 : (q * (k' + 1)) / q = k' + 1 := Nat.mul_div_right (k' + 1) hq
    have h2 : (q * (k' + 1) - 1) / q = k' := by
      rw [h_decomp, Nat.add_mul_div_right _ _ hq,
        Nat.div_eq_zero_iff.mpr (Or.inr h_lt), zero_add]
    rw [h1, h2, Nat.add_sub_cancel_left]

private theorem div_sub_pred_div_of_not_dvd {m q : ℕ} (hq : 1 ≤ q) (hndvd : ¬ (q ∣ m)) :
    m / q - (m - 1) / q = 0 := by
  have hmod_ne : m % q ≠ 0 := fun hzero => hndvd (Nat.dvd_of_mod_eq_zero hzero)
  have hmod_pos : 1 ≤ m % q := Nat.pos_of_ne_zero hmod_ne
  have h_dm : q * (m / q) + m % q = m := Nat.div_add_mod m q
  have h_pred : m - 1 = (m % q - 1) + (m / q) * q := by
    apply Nat.sub_eq_of_eq_add
    have hsub : m % q - 1 + 1 = m % q := Nat.sub_add_cancel hmod_pos
    have hcomm : (m / q) * q = q * (m / q) := mul_comm _ _
    linarith
  have h_lt : m % q - 1 < q := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt m hq)
  have h2 : (m - 1) / q = m / q := by
    rw [h_pred, Nat.add_mul_div_right _ _ hq,
      Nat.div_eq_zero_iff.mpr (Or.inr h_lt), zero_add]
  rw [h2, Nat.sub_self]

theorem bPulse_le_one {q p d : ℕ} (hq : 1 ≤ q) : bPulse q p d ≤ 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le (p + d)) with h0 | hpos
  · unfold bPulse
    rw [← h0]
    simp
  · unfold bPulse
    by_cases hdvd : q ∣ (p + d)
    · rw [div_sub_pred_div_of_dvd hpos hq hdvd]
    · rw [div_sub_pred_div_of_not_dvd hq hdvd]
      exact Nat.zero_le 1

theorem bPulse_eq_one_iff_dvd {q p d : ℕ} (hq : 1 ≤ q) (hpd : 1 ≤ p + d) :
    bPulse q p d = 1 ↔ q ∣ (p + d) := by
  unfold bPulse
  by_cases hdvd : q ∣ (p + d)
  · rw [div_sub_pred_div_of_dvd hpd hq hdvd]
    exact ⟨fun _ => hdvd, fun _ => rfl⟩
  · rw [div_sub_pred_div_of_not_dvd hq hdvd]
    exact ⟨fun h => absurd h (by linarith), fun h => absurd h hdvd⟩

theorem bPulse_eq_zero_iff_not_dvd {q p d : ℕ} (hq : 1 ≤ q) (hpd : 1 ≤ p + d) :
    bPulse q p d = 0 ↔ ¬ (q ∣ (p + d)) := by
  unfold bPulse
  by_cases hdvd : q ∣ (p + d)
  · rw [div_sub_pred_div_of_dvd hpd hq hdvd]
    exact ⟨fun h => absurd h (by linarith), fun h => absurd hdvd h⟩
  · rw [div_sub_pred_div_of_not_dvd hq hdvd]
    exact ⟨fun _ => hdvd, fun _ => rfl⟩

private theorem selector_add_failProd_succ {R : Type*} [CommRing R] (S : ℕ → R) (idx : ℕ) :
    firstSurvivorSelector S idx + failProd S (idx + 1) = failProd S idx := by
  unfold firstSurvivorSelector failProd
  rw [Finset.prod_range_succ]
  ring

theorem sum_firstSurvivorSelector_add_failProd {R : Type*} [CommRing R] (S : ℕ → R) (m : ℕ) :
    (∑ idx ∈ Finset.range m, firstSurvivorSelector S idx) + failProd S m = 1 := by
  induction m with
  | zero => simp [firstSurvivorSelector, failProd]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc, selector_add_failProd_succ]
    exact ih

private theorem failProd_eq_one_of_le {R : Type*} [CommRing R] (S : ℕ → R) (idxStar idx : ℕ)
    (h_before : ∀ j < idxStar, S j = 0) (h_le : idx ≤ idxStar) :
    failProd S idx = 1 := by
  unfold failProd
  apply Finset.prod_eq_one
  intro j hj
  rw [h_before j (lt_of_lt_of_le (Finset.mem_range.mp hj) h_le), sub_zero]

private theorem failProd_eq_zero_of_gt {R : Type*} [CommRing R] (S : ℕ → R) (idxStar idx : ℕ)
    (h_hit : S idxStar = 1) (h_gt : idxStar < idx) :
    failProd S idx = 0 := by
  unfold failProd
  apply Finset.prod_eq_zero (Finset.mem_range.mpr h_gt)
  rw [h_hit, sub_self]

theorem firstSurvivorSelector_one_hot {R : Type*} [CommRing R]
    (S : ℕ → R) (idxStar idx : ℕ)
    (h_hit : S idxStar = 1) (h_before : ∀ j < idxStar, S j = 0) :
    firstSurvivorSelector S idx = if idx = idxStar then 1 else 0 := by
  by_cases h_eq : idx = idxStar
  · subst h_eq
    simp only [↓reduceIte]
    unfold firstSurvivorSelector
    rw [h_hit, failProd_eq_one_of_le S idx idx h_before le_rfl, mul_one]
  · simp only [h_eq, ↓reduceIte]
    unfold firstSurvivorSelector
    rcases lt_or_gt_of_ne h_eq with hlt | hgt
    · rw [h_before idx hlt, zero_mul]
    · rw [failProd_eq_zero_of_gt S idxStar idx h_hit hgt, mul_zero]

private theorem weighted_selector_sum_abel_identity {R : Type*} [CommRing R]
    (S : ℕ → R) (m : ℕ) :
    (∑ idx ∈ Finset.range m, ((idx : R) + 1) * firstSurvivorSelector S idx) +
      ((m : R) + 1) * failProd S m =
      1 + ∑ idx ∈ Finset.range m, failProd S (idx + 1) := by
  induction m with
  | zero =>
    simp [firstSurvivorSelector, failProd]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep :
        (((m : R) + 1) * firstSurvivorSelector S m) +
          (((m + 1 : ℕ) : R) + 1) * failProd S (m + 1) =
          ((m : R) + 1) * failProd S m + failProd S (m + 1) := by
      unfold firstSurvivorSelector failProd
      rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
      ring
    calc
      (∑ idx ∈ Finset.range m, ((idx : R) + 1) * firstSurvivorSelector S idx +
          ((m : R) + 1) * firstSurvivorSelector S m) +
          (((m + 1 : ℕ) : R) + 1) * failProd S (m + 1)
          = (∑ idx ∈ Finset.range m, ((idx : R) + 1) * firstSurvivorSelector S idx) +
              ((((m : R) + 1) * firstSurvivorSelector S m) +
                (((m + 1 : ℕ) : R) + 1) * failProd S (m + 1)) := by ring
      _ = ((∑ idx ∈ Finset.range m, ((idx : R) + 1) * firstSurvivorSelector S idx) +
            ((m : R) + 1) * failProd S m) + failProd S (m + 1) := by
          rw [hstep]; ring
      _ = (1 + ∑ idx ∈ Finset.range m, failProd S (idx + 1)) + failProd S (m + 1) := by
          rw [ih]
      _ = 1 + (∑ idx ∈ Finset.range m, failProd S (idx + 1) + failProd S (m + 1)) := by ring

private theorem foldl_mul_le_one (L : List ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ L, f x ≤ 1) :
    ∀ acc : ℕ, acc ≤ 1 → L.foldl (fun a x => a * f x) acc ≤ 1 := by
  induction L with
  | nil =>
    intro acc hacc
    exact hacc
  | cons x xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    calc
      acc * f x ≤ 1 * 1 := Nat.mul_le_mul hacc (hf x List.mem_cons_self)
      _ = 1 := mul_one 1

theorem survivorIndicator_le_one (primes : List ℕ) (p_n d : ℕ) :
    survivorIndicator primes p_n d ≤ 1 := by
  unfold survivorIndicator
  exact foldl_mul_le_one primes (fun q => 1 - bPulse q p_n d)
    (fun q _ => Nat.sub_le 1 _) 1 le_rfl

private theorem list_range_foldl_mul_eq_finset_prod (f : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun acc j => acc * f j) 1 = ∏ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, Finset.prod_range_succ]

private theorem list_range_foldl_add_eq_finset_sum (f : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun sum j => sum + f j) 0 = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, Finset.sum_range_succ]

/-- **`P(n+1)` Versions 2 = 3 Equivalence (`S1ML-EQ-153` ↔ `S1ML-EQ-154`):**
    Whenever at least one offset `1 ≤ d < p_n` survives (`survivorIndicator primes p_n d = 1`),
    the one-hot first-survivor sum `nextPrimeOneHotNat` equals the zero-run gap sum `nextPrimeNat` identically! -/
theorem nextPrimeOneHotNat_eq_nextPrimeNat {primes : List ℕ} {p_n dStar : ℕ}
    (hd_lo : 1 ≤ dStar) (hd_hi : dStar < p_n)
    (h_hit : survivorIndicator primes p_n dStar = 1) :
    nextPrimeOneHotNat primes p_n = nextPrimeNat primes p_n := by
  let S_Z : ℕ → ℤ := fun idx => (survivorIndicator primes p_n (idx + 1) : ℤ)
  have h_fail_cast : ∀ k : ℕ, (failPrefixProdNat primes p_n k : ℤ) = failProd S_Z k := by
    intro k
    unfold failPrefixProdNat failProd
    rw [list_range_foldl_mul_eq_finset_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Nat.cast_sub (survivorIndicator_le_one primes p_n (j + 1)), Nat.cast_one]
  have h_sel_cast : ∀ idx : ℕ,
      (firstSurvivorSelectorNat primes p_n (idx + 1) : ℤ) = firstSurvivorSelector S_Z idx := by
    intro idx
    unfold firstSurvivorSelectorNat firstSurvivorSelector
    simp only [Nat.add_sub_cancel]
    rw [Nat.cast_mul, h_fail_cast]
  have h_star_lt : dStar - 1 < p_n - 1 := by
    have h1 : dStar - 1 + 1 = dStar := Nat.sub_add_cancel hd_lo
    have h2 : p_n - 1 + 1 = p_n := Nat.sub_add_cancel (hd_lo.trans (Nat.le_of_lt hd_hi))
    exact Nat.lt_of_add_lt_add_right (by linarith)
  have h_hit_Z : S_Z (dStar - 1) = 1 := by
    dsimp only [S_Z]
    rw [Nat.sub_add_cancel hd_lo, h_hit, Nat.cast_one]
  have h_end_zero : failProd S_Z (p_n - 1) = 0 :=
    failProd_eq_zero_of_gt S_Z (dStar - 1) (p_n - 1) h_hit_Z h_star_lt
  have h_abel := weighted_selector_sum_abel_identity S_Z (p_n - 1)
  rw [h_end_zero, mul_zero, add_zero] at h_abel
  apply Nat.cast_injective (R := ℤ)
  unfold nextPrimeOneHotNat nextPrimeNat nextPrimeGapNat
  rw [list_range_foldl_add_eq_finset_sum, list_range_foldl_add_eq_finset_sum]
  push_cast
  have h_lhs :
      (∑ x ∈ Finset.range (p_n - 1),
        ((x : ℤ) + 1) * (firstSurvivorSelectorNat primes p_n (x + 1) : ℤ)) =
      ∑ x ∈ Finset.range (p_n - 1), ((x : ℤ) + 1) * firstSurvivorSelector S_Z x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h_sel_cast]
  have h_rhs :
      (∑ x ∈ Finset.range (p_n - 1), (failPrefixProdNat primes p_n (x + 1) : ℤ)) =
      ∑ x ∈ Finset.range (p_n - 1), failProd S_Z (x + 1) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h_fail_cast]
  rw [h_lhs, h_rhs, h_abel]

theorem worked_examples_p3_to_p13_rfl :
    nextPrimeNat [2, 3] 3 = 5 ∧ nextPrimeNat [2, 3, 5] 5 = 7 ∧
    nextPrimeNat [2, 3, 5, 7] 7 = 11 ∧ nextPrimeNat [2, 3, 5, 7, 11] 11 = 13 ∧
    nextPrimeNat [2, 3, 5, 7, 11, 13] 13 = 17 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end

end ExactFlickerTheorem.PrimePulseGenerator.PrimePulseGeneratorSource
