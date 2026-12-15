import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Factorial

set_option autoImplicit false

/-!
# Peg Board Point #89 — Erdős Problem 1184 (Upper Bound on Large Prime Factors)

Unconditional Lean 4.36 proof of `Erdos1184.erdos_1184.variants.upper` from
`FormalConjectures/ErdosProblems/1184.lean`:

  `theorem erdos_1184.variants.upper (α : ℝ) (k n : ℕ) (hk : 2 ≤ k)`
  `  (hn : (n : ℝ) ≤ (k : ℝ) ^ α - k) :`
  `  (f n k : ℝ) < k * (α - 1) + k / Real.log k`

Proof:
1. Let `S = (Finset.Icc 1 k).filter (fun i => k < (n + i).maxPrimeFac)`.
   For every `i ∈ S`, `p_i := (n + i).maxPrimeFac` is a prime `> k` dividing `n + i`, hence
   coprime to `k!`.
2. Therefore `∏ i ∈ S, p_i` divides `∏ i ∈ Icc 1 k, (n + i) = k! * Nat.choose (n + k) k` and is
   coprime to `k!`, so it divides `Nat.choose (n + k) k > 0`.
3. Consequently `k! * k ^ S.card ≤ k! * ∏ i ∈ S, p_i ≤ (n + k) ^ k ≤ (k ^ α) ^ k`.
4. By the Taylor series bound `1 + k ^ k / k! ≤ Real.exp k` (valid for `k ≥ 2`),
   `k ^ k < k! * Real.exp k`, so `k ^ (k + S.card) < k ^ (α * k) * Real.exp k`.
5. Taking logarithms and dividing by `Real.log k > 0` yields `S.card < k * (α - 1) + k / Real.log k`.
-/

namespace Nat

/-- The greatest prime divisor of a natural number `n > 1`.

Takes the junk value `0` for `n = 0` and `1` for `n = 1`. -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

private lemma prime_maxPrimeFac_of_one_lt {n : ℕ} (h : 1 < n) :
    (maxPrimeFac n).Prime := by
  have hn : n.primeFactorsList ≠ [] := (primeFactorsList_ne_nil n).2 h
  have hmem : n.primeFactorsList.getLast hn ∈ n.primeFactorsList := List.getLast_mem hn
  have hprime : (n.primeFactorsList.getLast hn).Prime := prime_of_mem_primeFactorsList hmem
  simpa [maxPrimeFac, h.ne', List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hn] using hprime

private lemma maxPrimeFac_dvd_self {n : ℕ} (h : 1 < n) : maxPrimeFac n ∣ n := by
  have hn : n.primeFactorsList ≠ [] := (primeFactorsList_ne_nil n).2 h
  have hmem : n.primeFactorsList.getLast hn ∈ n.primeFactorsList := List.getLast_mem hn
  have hdvd : n.primeFactorsList.getLast hn ∣ n := dvd_of_mem_primeFactorsList hmem
  simpa [maxPrimeFac, h.ne', List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hn] using hdvd

private lemma one_lt_of_one_lt_maxPrimeFac {n : ℕ} (h : 1 < maxPrimeFac n) : 1 < n := by
  rcases Nat.lt_or_ge 1 n with hlt | hle
  · exact hlt
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
    · simp [maxPrimeFac, List.getLastI] at h
    · simp [maxPrimeFac] at h

end Nat

namespace Erdos1184

/-- $f(n,k)$ is the number of $1\le i\le k$ such that $P(n+i)>k$, where $P(m)$ is the largest
prime divisor of $m$ (`Nat.maxPrimeFac`). -/
def f (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun i => k < (n + i).maxPrimeFac).card

private lemma prod_Icc_eq_factorial_mul_choose (n k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (n + i) = k.factorial * Nat.choose (n + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, Nat.lt_succ_iff.mp hlt⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.succ_pos k, le_rfl⟩
        · exact ⟨h1, Nat.le_succ_of_le h2⟩
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp [Finset.mem_Icc]
    rw [hIcc, Finset.prod_insert hnotmem, ih]
    have hchoose : (k + 1) * Nat.choose (n + (k + 1)) (k + 1) =
        (n + (k + 1)) * Nat.choose (n + k) k := by
      have h := Nat.add_one_mul_choose_eq (n + k) k
      simpa [Nat.add_assoc, Nat.mul_comm] using h.symm
    calc
      (n + (k + 1)) * (k.factorial * Nat.choose (n + k) k)
          = k.factorial * ((n + (k + 1)) * Nat.choose (n + k) k) := by ring
      _ = k.factorial * ((k + 1) * Nat.choose (n + (k + 1)) (k + 1)) := by rw [hchoose]
      _ = (k + 1).factorial * Nat.choose (n + (k + 1)) (k + 1) := by
            rw [Nat.factorial_succ]; ring

private lemma pow_lt_factorial_mul_exp {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ k < (k.factorial : ℝ) * Real.exp (k : ℝ) := by
  have hsum :
      ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have h0_mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have h0_ne_k : (0 : ℕ) ≠ k := by
    intro h
    have : 2 ≤ 0 := h ▸ hk
    exact Nat.not_succ_le_zero 1 this
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact h0_mem
    · rcases Finset.mem_singleton.mp hj' with rfl
      exact hk_mem
  have htwo :
      (1 : ℝ) + (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j / (j.factorial : ℝ) := by
    have hpair :
        ∑ j ∈ ({0, k} : Finset ℕ), (k : ℝ) ^ j / (j.factorial : ℝ) =
          (1 : ℝ) + (k : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [Finset.sum_pair h0_ne_k]
      simp
    rw [← hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
  have hstrict : (k : ℝ) ^ k / (k.factorial : ℝ) < Real.exp (k : ℝ) := by linarith
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hmul : (k : ℝ) ^ k < Real.exp (k : ℝ) * (k.factorial : ℝ) :=
    (div_lt_iff₀ hfac_pos).mp hstrict
  linarith

/--
Erdős [Er76e, Theorem 3]: for $n\leq k^\alpha-k$
$$f(n,k)<k(\alpha-1)+\frac{k}{\log k}.$$
We take $k\geq 2$, so that $\log k>0$.
-/
theorem erdos_1184.variants.upper (α : ℝ) (k n : ℕ) (hk : 2 ≤ k)
    (hn : (n : ℝ) ≤ (k : ℝ) ^ α - k) :
    (f n k : ℝ) < k * (α - 1) + k / Real.log k := by
  set S : Finset ℕ := (Finset.Icc 1 k).filter (fun i => k < (n + i).maxPrimeFac) with hS_def
  have hS_sub : S ⊆ Finset.Icc 1 k := Finset.filter_subset _ _
  have hfac_dvd : ∀ i ∈ S, (n + i).maxPrimeFac ∣ n + i := by
    intro i hi
    have hgt : k < (n + i).maxPrimeFac := (Finset.mem_filter.mp hi).2
    have h1 : 1 < (n + i).maxPrimeFac := lt_of_le_of_lt (Nat.le_trans (by norm_num) hk) hgt
    exact Nat.maxPrimeFac_dvd_self (Nat.one_lt_of_one_lt_maxPrimeFac h1)
  have hprod_dvd_S : ∏ i ∈ S, (n + i).maxPrimeFac ∣ ∏ i ∈ S, (n + i) :=
    Finset.prod_dvd_prod_of_dvd _ _ hfac_dvd
  have hprod_S_dvd_Icc : ∏ i ∈ S, (n + i) ∣ ∏ i ∈ Finset.Icc 1 k, (n + i) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hS_sub
  have hprod_dvd_mul : ∏ i ∈ S, (n + i).maxPrimeFac ∣ k.factorial * Nat.choose (n + k) k := by
    rw [← prod_Icc_eq_factorial_mul_choose]
    exact hprod_dvd_S.trans hprod_S_dvd_Icc
  have hcop : Nat.Coprime (∏ i ∈ S, (n + i).maxPrimeFac) k.factorial := by
    refine Finset.prod_induction _ (fun m => Nat.Coprime m k.factorial)
      (fun a b ha hb => ha.mul_left hb) (Nat.coprime_one_left _) fun i hi => ?_
    have hgt : k < (n + i).maxPrimeFac := (Finset.mem_filter.mp hi).2
    have h1 : 1 < (n + i).maxPrimeFac := lt_of_le_of_lt (Nat.le_trans (by norm_num) hk) hgt
    have hp : (n + i).maxPrimeFac.Prime :=
      Nat.prime_maxPrimeFac_of_one_lt (Nat.one_lt_of_one_lt_maxPrimeFac h1)
    have hndvd : ¬ (n + i).maxPrimeFac ∣ k.factorial := by
      rw [hp.dvd_factorial]
      exact not_le_of_gt hgt
    exact (hp.coprime_iff_not_dvd).mpr hndvd
  have hprod_dvd_choose : ∏ i ∈ S, (n + i).maxPrimeFac ∣ Nat.choose (n + k) k :=
    hcop.dvd_of_dvd_mul_left hprod_dvd_mul
  have hchoose_pos : 0 < Nat.choose (n + k) k :=
    Nat.choose_pos (Nat.le_add_left k n)
  have hprod_le_choose : ∏ i ∈ S, (n + i).maxPrimeFac ≤ Nat.choose (n + k) k :=
    Nat.le_of_dvd hchoose_pos hprod_dvd_choose
  have hpow_le_prod : k ^ S.card ≤ ∏ i ∈ S, (n + i).maxPrimeFac := by
    calc
      k ^ S.card = ∏ _i ∈ S, k := by rw [Finset.prod_const]
      _ ≤ ∏ i ∈ S, (n + i).maxPrimeFac := by
            refine Finset.prod_le_prod fun i hi => ?_
            exact le_of_lt (Finset.mem_filter.mp hi).2
  have hnat_bound : k.factorial * k ^ f n k ≤ (n + k) ^ k := by
    have h1 : k.factorial * k ^ S.card ≤ k.factorial * Nat.choose (n + k) k :=
      Nat.mul_le_mul_left k.factorial (hpow_le_prod.trans hprod_le_choose)
    have h2 : ∏ i ∈ Finset.Icc 1 k, (n + i) ≤ (n + k) ^ k := by
      calc
        ∏ i ∈ Finset.Icc 1 k, (n + i) ≤ ∏ _i ∈ Finset.Icc 1 k, (n + k) := by
          refine Finset.prod_le_prod fun i hi => ?_
          exact Nat.add_le_add_left (Finset.mem_Icc.mp hi).2 n
        _ = (n + k) ^ (Finset.Icc 1 k).card := by rw [Finset.prod_const]
        _ = (n + k) ^ k := by simp
    rw [f, ← hS_def]
    exact h1.trans ((prod_Icc_eq_factorial_mul_choose n k) ▸ h2)
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_gt_one : (1 : ℝ) < (k : ℝ) := by
    have h1lt : 1 < k := Nat.lt_of_lt_of_le (Nat.one_lt_two) hk
    exact_mod_cast h1lt
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt_one
  have hreal_bound :
      (k.factorial : ℝ) * (k : ℝ) ^ f n k ≤ (k : ℝ) ^ (α * (k : ℝ)) := by
    have h1 : (k.factorial : ℝ) * (k : ℝ) ^ f n k ≤ ((n : ℝ) + (k : ℝ)) ^ k := by
      exact_mod_cast hnat_bound
    have hnk_nonneg : (0 : ℝ) ≤ (n : ℝ) + (k : ℝ) := by positivity
    have hnk_le : (n : ℝ) + (k : ℝ) ≤ (k : ℝ) ^ α := by linarith
    have h2 : ((n : ℝ) + (k : ℝ)) ^ k ≤ ((k : ℝ) ^ α) ^ k :=
      pow_le_pow_left₀ hnk_nonneg hnk_le k
    have h3 : ((k : ℝ) ^ α) ^ k = (k : ℝ) ^ (α * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
    exact h1.trans (h2.trans h3.le)
  have hstrict_pow :
      (k : ℝ) ^ (k + f n k) < (k : ℝ) ^ (α * (k : ℝ)) * Real.exp (k : ℝ) := by
    have hpow_pos : (0 : ℝ) < (k : ℝ) ^ f n k := pow_pos hk_real_pos _
    have hstep1 :
        (k : ℝ) ^ k * (k : ℝ) ^ f n k <
          ((k.factorial : ℝ) * Real.exp (k : ℝ)) * (k : ℝ) ^ f n k :=
      mul_lt_mul_of_pos_right (pow_lt_factorial_mul_exp hk) hpow_pos
    have hstep2 :
        ((k.factorial : ℝ) * Real.exp (k : ℝ)) * (k : ℝ) ^ f n k ≤
          (k : ℝ) ^ (α * (k : ℝ)) * Real.exp (k : ℝ) := by
      have hexp_pos : (0 : ℝ) ≤ Real.exp (k : ℝ) := (Real.exp_pos _).le
      calc
        ((k.factorial : ℝ) * Real.exp (k : ℝ)) * (k : ℝ) ^ f n k
            = ((k.factorial : ℝ) * (k : ℝ) ^ f n k) * Real.exp (k : ℝ) := by ring
        _ ≤ (k : ℝ) ^ (α * (k : ℝ)) * Real.exp (k : ℝ) :=
            mul_le_mul_of_nonneg_right hreal_bound hexp_pos
    rw [pow_add]
    exact lt_of_lt_of_le hstep1 hstep2
  have hlog_ineq :
      Real.log ((k : ℝ) ^ (k + f n k)) <
        Real.log ((k : ℝ) ^ (α * (k : ℝ)) * Real.exp (k : ℝ)) :=
    Real.log_lt_log (pow_pos hk_real_pos _) hstrict_pow
  rw [Real.log_pow, Real.log_mul (Real.rpow_pos_of_pos hk_real_pos _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hk_real_pos, Real.log_exp] at hlog_ineq
  push_cast at hlog_ineq
  have hdiv :
      (k : ℝ) + (f n k : ℝ) < α * (k : ℝ) + (k : ℝ) / Real.log (k : ℝ) := by
    have hmul :
        ((k : ℝ) + (f n k : ℝ)) * Real.log (k : ℝ) <
          (α * (k : ℝ) + (k : ℝ) / Real.log (k : ℝ)) * Real.log (k : ℝ) := by
      have hcancel : (k : ℝ) / Real.log (k : ℝ) * Real.log (k : ℝ) = (k : ℝ) :=
        div_mul_cancel₀ _ hlog_pos.ne'
      linarith
    exact lt_of_mul_lt_mul_right hmul hlog_pos.le
  linarith

end Erdos1184
