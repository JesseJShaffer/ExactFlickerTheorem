module

public import PrimePulseGenerator.PrimePulseGeneratorSource
public import Topologies.GeometricTopologies

set_option autoImplicit false

namespace ExactFlickerTheorem.PrimePulseGenerator.PrimeKnowledgeRules

@[expose] public section

/-- A finite list `primes : List ℕ` is √`X`-complete if every prime `q ≤ isqrtExec X` appears in `primes` and all entries are `≥ 2`. -/
def IsSqrtCompletePrimeList (primes : List ℕ) (X : ℕ) : Prop :=
  (∀ q ∈ primes, 2 ≤ q) ∧
  (∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec X → q ∈ primes)

/-- A finite list `primes : List ℕ` is `p_n`-complete if it contains all primes `q ≤ p_n` and only primes `≤ p_n`. -/
def IsAnchorCompletePrimeList (primes : List ℕ) (p_n : ℕ) : Prop :=
  (∀ q ∈ primes, Nat.Prime q ∧ q ≤ p_n) ∧
  (∀ q : ℕ, Nat.Prime q → q ≤ p_n → q ∈ primes)

theorem prime_iff_no_prime_dvd_le_isqrtExec {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime n ↔ ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec n → ¬ (q ∣ n) := by
  constructor
  · intro hp q hq hq_le hdvd
    have hsq : q * q ≤ n :=
      (Nat.mul_le_mul hq_le hq_le).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).1
    rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
    · exact hq.ne_one rfl
    · have h2q : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq.two_le
      linarith
  · intro hno
    by_contra hnp
    obtain ⟨_, hmin_le⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec hn hnp
    have hmin_prime : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    exact hno n.minFac hmin_prime hmin_le (Nat.minFac_dvd n)

private theorem foldl_mul_acc_shift (L : List ℕ) (f : ℕ → ℕ) :
    ∀ a : ℕ, L.foldl (fun acc q => acc * f q) a = a * L.foldl (fun acc q => acc * f q) 1 := by
  induction L with
  | nil =>
    intro a
    simp
  | cons q qs ih =>
    intro a
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * f q), ih (f q), mul_assoc]

private theorem nat_mul_eq_one_iff {a b : ℕ} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    rcases a with _ | _ | a''
    · simp at h
    · exact ⟨rfl, by linarith⟩
    · rcases b with _ | b'
      · simp at h
      · exfalso
        have hge : 2 ≤ (a'' + 2) * (b' + 1) :=
          calc
            2 = 2 * 1 := (mul_one 2).symm
            _ ≤ (a'' + 2) * (b' + 1) := Nat.mul_le_mul (Nat.le_add_left 2 a'') (Nat.succ_pos b')
        linarith
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem survivorIndicator_eq_one_iff_forall_not_dvd
    {primes : List ℕ} {p_n d : ℕ}
    (hpos : ∀ q ∈ primes, 1 ≤ q) (hpd : 1 ≤ p_n + d) :
    PrimePulseGeneratorSource.survivorIndicator primes p_n d = 1 ↔
      ∀ q ∈ primes, ¬ (q ∣ (p_n + d)) := by
  unfold PrimePulseGeneratorSource.survivorIndicator
  induction primes with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, one_mul, List.forall_mem_cons]
    rw [foldl_mul_acc_shift qs (fun r => 1 - PrimePulseGeneratorSource.bPulse r p_n d)
      (1 - PrimePulseGeneratorSource.bPulse q p_n d)]
    have hq1 : 1 ≤ q := hpos q List.mem_cons_self
    have hqs_pos : ∀ r ∈ qs, 1 ≤ r := fun r hr => hpos r (List.mem_cons_of_mem q hr)
    rw [nat_mul_eq_one_iff, ih hqs_pos]
    have hfactor_iff : 1 - PrimePulseGeneratorSource.bPulse q p_n d = 1 ↔ ¬ (q ∣ (p_n + d)) := by
      rw [← PrimePulseGeneratorSource.bPulse_eq_zero_iff_not_dvd hq1 hpd]
      have hle := PrimePulseGeneratorSource.bPulse_le_one (p := p_n) (d := d) hq1
      rcases eq_or_lt_of_le (Nat.zero_le (PrimePulseGeneratorSource.bPulse q p_n d)) with h0 | hgt0
      · rw [← h0]; simp
      · have h1 : PrimePulseGeneratorSource.bPulse q p_n d = 1 :=
          le_antisymm hle (Nat.succ_le_of_lt hgt0)
        rw [h1]; simp
    rw [hfactor_iff]

theorem survivorIndicator_eq_one_iff_prime_below_nextPrime_sq
    {primes : List ℕ} {p_n p_next d : ℕ}
    (hp : 3 ≤ p_n) (hd_pos : 1 ≤ d)
    (h_adj : ∀ m : ℕ, p_n < m → m < p_next → ¬ Nat.Prime m)
    (h_sq : p_n + d < p_next * p_next)
    (h_comp : IsAnchorCompletePrimeList primes p_n) :
    PrimePulseGeneratorSource.survivorIndicator primes p_n d = 1 ↔ Nat.Prime (p_n + d) := by
  have hpos : ∀ q ∈ primes, 1 ≤ q := fun q hq => (h_comp.1 q hq).1.pos
  have hpd1 : 1 ≤ p_n + d := by linarith
  have hpd2 : 2 ≤ p_n + d := by linarith
  rw [survivorIndicator_eq_one_iff_forall_not_dvd hpos hpd1]
  constructor
  · intro hno
    by_contra hnp
    obtain ⟨_, hmin_sqrt⟩ := Topologies.GeometricTopologies.composite_minFac_le_isqrtExec hpd2 hnp
    set r := (p_n + d).minFac
    have hr_prime : Nat.Prime r := Nat.minFac_prime (by linarith)
    have hr_sq : r * r ≤ p_n + d :=
      (Nat.mul_le_mul hmin_sqrt hmin_sqrt).trans
        (Topologies.Domains.NaturalNumbers.isqrtExec_spec (p_n + d)).1
    have hr_lt_next : r < p_next := by
      by_contra hge
      have hle_r : p_next ≤ r := Nat.le_of_not_gt hge
      have hsq_ge : p_next * p_next ≤ r * r := Nat.mul_le_mul hle_r hle_r
      exact (Nat.not_lt_of_ge (hsq_ge.trans hr_sq)) h_sq
    have hr_le_pn : r ≤ p_n := by
      by_contra hgt
      exact h_adj r (Nat.lt_of_not_ge hgt) hr_lt_next hr_prime
    exact hno r (h_comp.2 r hr_prime hr_le_pn) (Nat.minFac_dvd (p_n + d))
  · intro hprime q hq hdvd
    obtain ⟨hq_prime, hq_le⟩ := h_comp.1 q hq
    rcases hprime.eq_one_or_self_of_dvd q hdvd with rfl | rfl
    · exact hq_prime.ne_one rfl
    · linarith

theorem survivorIndicator_eq_one_iff_prime_on_square_horizon
    {primes : List ℕ} {p_n d : ℕ}
    (hp : 3 ≤ p_n) (hd_pos : 1 ≤ d) (h_sq : p_n + d < (p_n + 1) * (p_n + 1))
    (h_comp : IsAnchorCompletePrimeList primes p_n) :
    PrimePulseGeneratorSource.survivorIndicator primes p_n d = 1 ↔ Nat.Prime (p_n + d) :=
  survivorIndicator_eq_one_iff_prime_below_nextPrime_sq hp hd_pos
    (fun _ hm1 hm2 => by linarith) h_sq h_comp

private theorem foldl_range_mul_eq_prod (f : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun acc j => acc * f j) 1 = ∏ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, Finset.prod_range_succ]

private theorem foldl_range_add_eq_sum (f : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun sum j => sum + f j) 0 = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, Finset.sum_range_succ]

theorem nextPrimeNat_eq_next_prime
    {primes : List ℕ} {p_n p_next : ℕ}
    (_hp : Nat.Prime p_n) (hp3 : 3 ≤ p_n) (hp_next : Nat.Prime p_next)
    (h_lt : p_n < p_next) (h_bertrand : p_next < 2 * p_n)
    (h_adj : ∀ m : ℕ, p_n < m → m < p_next → ¬ Nat.Prime m)
    (h_comp : IsAnchorCompletePrimeList primes p_n) :
    PrimePulseGeneratorSource.nextPrimeNat primes p_n = p_next := by
  set dStar := p_next - p_n
  have hd_add : p_n + dStar = p_next := Nat.add_sub_of_le (Nat.le_of_lt h_lt)
  have hd_pos : 1 ≤ dStar := Nat.sub_pos_of_lt h_lt
  have hd_lt_pn : dStar < p_n := by linarith
  have hnext_sq : p_next < p_next * p_next := by
    have h2 : 2 ≤ p_next := hp_next.two_le
    have hmul : p_next * 2 ≤ p_next * p_next := Nat.mul_le_mul_left p_next h2
    linarith
  have h_surv_dStar : PrimePulseGeneratorSource.survivorIndicator primes p_n dStar = 1 := by
    rw [survivorIndicator_eq_one_iff_prime_below_nextPrime_sq hp3 hd_pos h_adj
      (hd_add.symm ▸ hnext_sq) h_comp, hd_add]
    exact hp_next
  have h_surv_lt : ∀ d : ℕ, 1 ≤ d → d < dStar →
      PrimePulseGeneratorSource.survivorIndicator primes p_n d = 0 := by
    intro d hd1 hd_lt
    have hle1 := PrimePulseGeneratorSource.survivorIndicator_le_one primes p_n d
    have hne1 : PrimePulseGeneratorSource.survivorIndicator primes p_n d ≠ 1 := by
      intro heq1
      rw [survivorIndicator_eq_one_iff_prime_below_nextPrime_sq hp3 hd1 h_adj
        (by linarith) h_comp] at heq1
      exact h_adj (p_n + d) (by linarith) (by linarith) heq1
    rcases eq_or_lt_of_le (Nat.zero_le (PrimePulseGeneratorSource.survivorIndicator primes p_n d))
      with h0 | hpos
    · exact h0.symm
    · exfalso
      exact hne1 (le_antisymm hle1 (Nat.succ_le_of_lt hpos))
  have h_fail_lt : ∀ k : ℕ, k < dStar - 1 →
      PrimePulseGeneratorSource.failPrefixProdNat primes p_n (k + 1) = 1 := by
    intro k hk
    unfold PrimePulseGeneratorSource.failPrefixProdNat
    rw [foldl_range_mul_eq_prod]
    apply Finset.prod_eq_one
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_lt : j + 1 < dStar := by
      have := Nat.sub_add_cancel hd_pos
      linarith
    rw [h_surv_lt (j + 1) (Nat.succ_pos j) hj_lt]
    rfl
  have h_fail_ge : ∀ k : ℕ, dStar - 1 ≤ k →
      PrimePulseGeneratorSource.failPrefixProdNat primes p_n (k + 1) = 0 := by
    intro k hk
    unfold PrimePulseGeneratorSource.failPrefixProdNat
    rw [foldl_range_mul_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [Nat.sub_add_cancel hd_pos, h_surv_dStar]
    rfl
  have h_star_le : dStar - 1 ≤ p_n - 1 := Nat.sub_le_sub_right (Nat.le_of_lt hd_lt_pn) 1
  have h_split :
      Finset.range (p_n - 1) = Finset.range (dStar - 1) ∪ Finset.Ico (dStar - 1) (p_n - 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    constructor
    · intro hk
      rcases lt_or_ge k (dStar - 1) with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr ⟨hge, hk⟩
    · rintro (hlt | ⟨_, hk⟩)
      · exact lt_of_lt_of_le hlt h_star_le
      · exact hk
  have h_disj : Disjoint (Finset.range (dStar - 1)) (Finset.Ico (dStar - 1) (p_n - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact (Nat.not_le_of_gt (Finset.mem_range.mp hk1)) (Finset.mem_Ico.mp hk2).1
  unfold PrimePulseGeneratorSource.nextPrimeNat PrimePulseGeneratorSource.nextPrimeGapNat
  rw [foldl_range_add_eq_sum, h_split, Finset.sum_union h_disj]
  have h_left :
      (∑ k ∈ Finset.range (dStar - 1),
        PrimePulseGeneratorSource.failPrefixProdNat primes p_n (k + 1)) = dStar - 1 := by
    have h1 : ∀ k ∈ Finset.range (dStar - 1),
        PrimePulseGeneratorSource.failPrefixProdNat primes p_n (k + 1) = 1 :=
      fun k hk => h_fail_lt k (Finset.mem_range.mp hk)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have h_right :
      (∑ k ∈ Finset.Ico (dStar - 1) (p_n - 1),
        PrimePulseGeneratorSource.failPrefixProdNat primes p_n (k + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact h_fail_ge k (Finset.mem_Ico.mp hk).1
  rw [h_left, h_right, add_zero]
  have hd_sub : 1 + (dStar - 1) = dStar := by
    have := Nat.sub_add_cancel hd_pos
    linarith
  rw [hd_sub, hd_add]

end

end ExactFlickerTheorem.PrimePulseGenerator.PrimeKnowledgeRules
