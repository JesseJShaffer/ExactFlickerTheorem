module

public import Topologies.Domains.SignedIntegerDomains
public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (chi4Int chi4Int_natCast)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega primeDivisorSupport)

/-! ## 1. Lifted Quotient `(Q_{pd}, R_{pd})` Identity (`F5`) -/

/-- Exact mixed-radix lifted division-remainder decomposition modulo `p * d` (`F5`). -/
theorem lifted_quotient_remainder_identity (X d p : ℕ) (hd : 0 < d) (hp : 0 < p) :
    (p * d) * ((X / d) / p) + (X % d + d * ((X / d) % p)) = X ∧
    X % d + d * ((X / d) % p) < p * d := by
  have h1 := Nat.div_add_mod X d; have h2 := Nat.div_add_mod (X / d) p; have hr1 := Nat.mod_lt X hd
  have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (Nat.mod_lt (X / d) hp))
  refine ⟨?_, by linarith⟩
  calc (p * d) * ((X / d) / p) + (X % d + d * ((X / d) % p))
      = d * (p * ((X / d) / p) + (X / d) % p) + X % d := by ring
    _ = X := by rw [h2, h1]
theorem lifted_quotient_eq (X d p : ℕ) (hd : 0 < d) (hp : 0 < p) : X / (p * d) = (X / d) / p := by
  obtain ⟨heq, hlt⟩ := lifted_quotient_remainder_identity X d p hd hp
  conv_lhs => rw [← heq]
  rw [Nat.mul_add_div (Nat.mul_pos hp hd), Nat.div_eq_of_lt hlt, add_zero]
theorem lifted_remainder_eq (X d p : ℕ) (hd : 0 < d) (hp : 0 < p) :
    X % (p * d) = X % d + d * ((X / d) % p) := by
  obtain ⟨heq, hlt⟩ := lifted_quotient_remainder_identity X d p hd hp
  conv_lhs => rw [← heq]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-! ## 2. Anchored Prefix/Tail Bisection Wave-Tail Phase & Chiral Retention -/

theorem waveTail_mod_four_eq (A t r : ℕ) (h4 : 4 ∣ A) : (t * A + r) % 4 = r % 4 := by
  obtain ⟨k, rfl⟩ := h4
  rw [show t * (4 * k) + r = r + (t * k) * 4 by ring, Nat.add_mul_mod_self_right]
theorem waveTail_chi4_retention (A t r : ℕ) (h4 : 4 ∣ A) :
    chi4Int ((t * A + r : ℕ) : ℤ) = chi4Int (r : ℤ) := by
  obtain ⟨k, hk⟩ := h4
  have h2 : (t * A + r) % 2 = r % 2 := by
    rw [hk, show t * (4 * k) + r = r + (2 * t * k) * 2 by ring, Nat.add_mul_mod_self_right]
  rw [chi4Int_natCast, chi4Int_natCast, h2, waveTail_mod_four_eq A t r ⟨k, hk⟩]
/-- Contiguous window sum `∑_{i < len} f (a + i)` over `[a, a + len)`. -/
def windowSum (f : ℕ → ℕ) (a len : ℕ) : ℕ := ∑ i ∈ Finset.range len, f (a + i)
theorem windowSum_add (f : ℕ → ℕ) (a m n : ℕ) :
    windowSum f a (m + n) = windowSum f a m + windowSum f (a + m) n := by
  unfold windowSum; rw [Finset.sum_range_add]; congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc]
theorem periodic_add_mul (f : ℕ → ℕ) (A : ℕ) (hper : ∀ n, f (n + A) = f n) (n t : ℕ) :
    f (n + t * A) = f n := by
  induction t with | zero => simp | succ t ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
theorem windowSum_periodic_period (f : ℕ → ℕ) (A : ℕ) (hper : ∀ n, f (n + A) = f n) (a : ℕ) :
    windowSum f a A = windowSum f 0 A := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have hL : windowSum f a (1 + A) = f a + windowSum f (a + 1) A := by rw [windowSum_add]; simp [windowSum]
    have hR : windowSum f a (A + 1) = windowSum f a A + f (a + A) := by rw [windowSum_add]; simp [windowSum]
    have h1A : windowSum f a (1 + A) = windowSum f a (A + 1) := by rw [Nat.add_comm 1 A]
    have := hper a; linarith
theorem windowSum_periodic_mul (f : ℕ → ℕ) (A : ℕ) (hper : ∀ n, f (n + A) = f n) (a t : ℕ) :
    windowSum f a (t * A) = t * windowSum f 0 A := by
  induction t with
  | zero => simp [windowSum]
  | succ t ih => rw [Nat.succ_mul, windowSum_add, ih, windowSum_periodic_period f A hper (a + t * A)]; ring
/-- Exact anchored prefix/tail bisection sum for any `A`-periodic observable `f`. -/
theorem anchored_prefix_tail_bisection_sum (f : ℕ → ℕ) (a H A t r : ℕ) (hper : ∀ n, f (n + A) = f n) :
    windowSum f a (H + t * A + r) = windowSum f a H + t * windowSum f 0 A + windowSum f (a + H) r := by
  rw [windowSum_add, windowSum_add, windowSum_periodic_mul f A hper]; congr 1; unfold windowSum
  exact Finset.sum_congr rfl fun i _ => by
    rw [show a + (H + t * A) + i = (a + H + i) + t * A by ring, periodic_add_mul f A hper]

/-! ## 3. `F28` Fourth-Root `Ω ≥ 4` Extinction on `N_y` -/

private theorem pow_length_le_list_prod {m : ℕ} :
    ∀ l : List ℕ, (∀ x ∈ l, m ≤ x) → m ^ l.length ≤ l.prod
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h x List.mem_cons_self)
      (pow_length_le_list_prod xs fun y hy => h y (List.mem_cons_of_mem x hy))
private theorem le_three_of_pow_le_lt_pow_four {q_min k u E : ℕ}
    (hu : 1 ≤ u) (huE : u < E) (hE : E ≤ q_min ^ 4) (hpow : q_min ^ k ≤ u) : k ≤ 3 := by
  have hq1 : 1 ≤ q_min := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hE; norm_num at hE; linarith
  by_contra hgt
  have := (Nat.pow_le_pow_right hq1 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))).trans hpow; linarith
/-- `F28` Fourth-Root Extinction (`primeFactorsList.length ≤ 3` below `q_min^4`). -/
theorem f28_fourth_root_primeFactorsList_extinction {q_min u E : ℕ}
    (hu : 1 ≤ u) (huE : u < E) (hE : E ≤ q_min ^ 4)
    (hrough : ∀ p : ℕ, Nat.Prime p → p ∣ u → q_min ≤ p) : u.primeFactorsList.length ≤ 3 :=
  le_three_of_pow_le_lt_pow_four hu huE hE <|
    (pow_length_le_list_prod _ fun p hp =>
      hrough p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)).trans
      (Nat.prod_primeFactorsList (by linarith)).le
/-- `F28` Fourth-Root Extinction for canonical kernel `bigOmega` (`bigOmega u ≤ 3`). -/
theorem f28_fourth_root_bigOmega_extinction {q_min u E : ℕ}
    (hu : 1 ≤ u) (huE : u < E) (hE : E ≤ q_min ^ 4)
    (hrough : ∀ p : ℕ, Nat.Prime p → p ∣ u → q_min ≤ p) : bigOmega u ≤ 3 := by
  rcases eq_or_lt_of_le hu with rfl | hu_gt1
  · have hemp : primeDivisorSupport 1 = ∅ := by
      ext p; rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff le_rfl]
      simp only [Finset.notMem_empty, iff_false, not_and]; exact fun hp hd => absurd hd hp.not_dvd_one
    unfold bigOmega; rw [hemp, Finset.sum_empty]; exact Nat.zero_le 3
  · have hu2 : 2 ≤ u := Nat.succ_le_of_lt hu_gt1
    exact le_three_of_pow_le_lt_pow_four hu huE hE <|
      (Nat.pow_le_pow_left (hrough _ (Nat.minFac_prime (by linarith)) (Nat.minFac_dvd u)) _).trans
        (GPFownershipRules.gpfOf_mul_transfer_and_dual_depth_envelope hu2 hu2 hu2).2.1

/-! ## 4. `#116` `T5` Local & Cumulative `J_ℓ` Exact Integer Recurrence -/

/-- Local `#116` `T5` discrepancy `J_ℓ = C_- - (ℓ - 1) * M_ℓ`. -/
def t5Discrepancy (C_minus ell M_ell : ℤ) : ℤ := C_minus - (ell - 1) * M_ell
theorem t5Discrepancy_step_add (C dC ell M dM : ℤ) :
    t5Discrepancy (C + dC) ell (M + dM) = t5Discrepancy C ell M + t5Discrepancy dC ell dM := by
  unfold t5Discrepancy; ring
theorem t5Discrepancy_finset_sum {ι : Type*} (S : Finset ι) (C_minus M_ell : ι → ℤ) (ell : ℤ) :
    ∑ i ∈ S, t5Discrepancy (C_minus i) ell (M_ell i) =
      (∑ i ∈ S, C_minus i) - (ell - 1) * (∑ i ∈ S, M_ell i) := by
  simp only [t5Discrepancy, Finset.sum_sub_distrib, Finset.mul_sum]

/-! ## 5. All-Rank Universal Triangular Geodes `G_d(r)` & `R39C-LEAN-02` Sign-Duality -/

def triNum (d : ℕ) : ℕ := d * (d + 1) / 2
def altSign (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1
/-- Universal Triangular Crystal-Geode polynomial `G_d(r)` in `ℤ` (`∀ d ≥ 2, ∀ r : ℕ`). -/
def triangularGeodeZ (d r : ℕ) : ℤ :=
  (triNum d : ℤ) * (∑ k ∈ Finset.range (d - 1), altSign k * (Nat.choose r k : ℤ)) +
    altSign (d - 1) * ((triNum d : ℤ) - 1) * (Nat.choose r (d - 1) : ℤ) +
    altSign d * (triNum (d - 1) : ℤ) * (Nat.choose r d : ℤ)
/-- Sign-stripped Geode core `B_d(r)` satisfying `G_d(r) = (-1)^d * B_d(r)` for `r ≥ 1`. -/
def geodeCoreB (d r : ℕ) : ℤ :=
  (triNum d : ℤ) * (Nat.choose (r - 1) (d - 2) : ℤ) -
    ((triNum d : ℤ) - 1) * (Nat.choose r (d - 1) : ℤ) +
    (triNum (d - 1) : ℤ) * (Nat.choose r d : ℤ)

private theorem two_mul_triNum_int (d : ℕ) : (2 : ℤ) * (triNum d : ℤ) = (d : ℤ) * ((d : ℤ) + 1) := by
  have h2 : 2 ∣ d * (d + 1) := by
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h1])) _
  exact_mod_cast Nat.mul_div_cancel' h2
private theorem triNum_pos_int {d : ℕ} (hd : 2 ≤ d) : (0 : ℤ) < (triNum d : ℤ) := by
  have := two_mul_triNum_int d; have : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  nlinarith
private theorem altSign_succ (k : ℕ) : altSign (k + 1) = -altSign k := by
  unfold altSign; rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp [h0, show (k + 1) % 2 = 1 by rw [Nat.add_mod, h0]]
  · simp [h1, show (k + 1) % 2 = 0 by rw [Nat.add_mod, h1]]
private theorem sum_altSign_choose_zero (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), altSign k * (Nat.choose 0 k : ℤ) = 1 := by
  induction m with | zero => simp [altSign] | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_zero_succ]; simp
private theorem sum_altSign_choose_succ (r' m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), altSign k * (Nat.choose (r' + 1) k : ℤ) = altSign m * (Nat.choose r' m : ℤ) := by
  induction m with
  | zero => simp [altSign]
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, altSign_succ]; ring
private theorem choose_absorb_left_int (r' k : ℕ) :
    ((r' + 1 : ℕ) : ℤ) * (Nat.choose r' k : ℤ) = ((k + 1 : ℕ) : ℤ) * (Nat.choose (r' + 1) (k + 1) : ℤ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq r' k).trans (Nat.mul_comm _ _)
private theorem choose_absorb_right_int (r k : ℕ) :
    ((k + 1 : ℕ) : ℤ) * (Nat.choose r (k + 1) : ℤ) = ((r : ℤ) - (k : ℤ)) * (Nat.choose r k : ℤ) := by
  rcases le_or_gt k r with hkr | hrk
  · have hnat : (k + 1) * Nat.choose r (k + 1) = (r - k) * Nat.choose r k := by
      rw [Nat.mul_comm (k + 1), Nat.choose_succ_right_eq, Nat.mul_comm]
    have hint : ((k + 1 : ℕ) : ℤ) * (Nat.choose r (k + 1) : ℤ) = ((r - k : ℕ) : ℤ) * (Nat.choose r k : ℤ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hkr] at hint
  · rw [Nat.choose_eq_zero_of_lt hrk, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hrk)]; simp

theorem triangularGeodeZ_zero (d : ℕ) (hd : 2 ≤ d) : triangularGeodeZ d 0 = (triNum d : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; unfold triangularGeodeZ
  rw [Nat.add_sub_cancel (m + 1) 1, sum_altSign_choose_zero m, Nat.choose_zero_succ, Nat.choose_zero_succ]; simp
theorem triangularGeodeZ_succ_eq_altSign_mul_core (d r' : ℕ) (hd : 2 ≤ d) :
    triangularGeodeZ d (r' + 1) = altSign d * geodeCoreB d (r' + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; unfold triangularGeodeZ geodeCoreB
  rw [Nat.add_sub_cancel (m + 1) 1, Nat.add_sub_cancel m 2, Nat.add_sub_cancel r' 1,
    sum_altSign_choose_succ r' m, altSign_succ m, altSign_succ (m + 1), altSign_succ m]; ring
theorem geodeCoreB_master_factorization (d r' : ℕ) (hd : 2 ≤ d) :
    2 * ((r' + 1 : ℕ) : ℤ) * geodeCoreB d (r' + 1) =
      (((d - 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - (d : ℤ)) *
        (((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ))) * (Nat.choose (r' + 1) (d - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; unfold geodeCoreB
  rw [Nat.add_sub_cancel (m + 1) 1, Nat.add_sub_cancel m 2, Nat.add_sub_cancel r' 1]
  have hT1 := two_mul_triNum_int (m + 2); have hT0 := two_mul_triNum_int (m + 1)
  have hab1 := choose_absorb_left_int r' m; have hab2 := choose_absorb_right_int (r' + 1) (m + 1)
  push_cast at hT1 hT0 hab1 hab2 ⊢
  linear_combination ((r' : ℤ) + 1) * (Nat.choose r' m : ℤ) * hT1 -
    ((r' : ℤ) + 1) * (Nat.choose (r' + 1) (m + 1) : ℤ) * hT1 +
    ((r' : ℤ) + 1) * (Nat.choose (r' + 1) (m + 2) : ℤ) * hT0 +
    ((m : ℤ) + 2) * ((m : ℤ) + 3) * hab1 + ((r' : ℤ) + 1) * ((m : ℤ) + 1) * hab2
theorem geodeCoreB_nonneg (d r' : ℕ) (hd : 2 ≤ d) : 0 ≤ geodeCoreB d (r' + 1) := by
  have hprod : 0 ≤ (((r' + 1 : ℕ) : ℤ) - (d : ℤ)) * (((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ)) := by
    rw [show (((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ)) = (((r' + 1 : ℕ) : ℤ) - (d : ℤ)) - 1 by push_cast; ring]
    rcases le_or_gt ((((r' + 1 : ℕ) : ℤ) - (d : ℤ))) 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  have hrhs : 0 ≤ 2 * ((r' + 1 : ℕ) : ℤ) * geodeCoreB d (r' + 1) := by
    rw [geodeCoreB_master_factorization d r' hd, mul_assoc ((d - 1 : ℕ) : ℤ)]
    exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) hprod) (Int.natCast_nonneg _)
  nlinarith [show (0 : ℤ) < 2 * ((r' + 1 : ℕ) : ℤ) by positivity]
theorem triangularGeodeZ_odd_le_indicator (d : ℕ) (hd : 2 ≤ d) (hodd : d % 2 = 1) (r : ℕ) :
    triangularGeodeZ d r ≤ if r = 0 then (triNum d : ℤ) else 0 := by
  cases r with
  | zero => simp [triangularGeodeZ_zero d hd]
  | succ r' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [triangularGeodeZ_succ_eq_altSign_mul_core d r' hd,
      show altSign d = -1 by unfold altSign; simp [hodd]]; linarith [geodeCoreB_nonneg d r' hd]
theorem triangularGeodeZ_even_ge_indicator (d : ℕ) (hd : 2 ≤ d) (heven : d % 2 = 0) (r : ℕ) :
    (if r = 0 then (triNum d : ℤ) else 0) ≤ triangularGeodeZ d r := by
  cases r with
  | zero => simp [triangularGeodeZ_zero d hd]
  | succ r' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [triangularGeodeZ_succ_eq_altSign_mul_core d r' hd,
      show altSign d = 1 by unfold altSign; simp [heven], one_mul]; exact geodeCoreB_nonneg d r' hd
private theorem triangularGeodeZ_succ_eq_of_eq (d r' : ℕ) (hd : 2 ≤ d) (v : ℤ)
    (h : (((d - 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - (d : ℤ)) *
      (((r' + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ))) * (Nat.choose (r' + 1) (d - 1) : ℤ) =
      2 * ((r' + 1 : ℕ) : ℤ) * (altSign d * v)) : triangularGeodeZ d (r' + 1) = v := by
  have hfac := geodeCoreB_master_factorization d r' hd
  have hcore : geodeCoreB d (r' + 1) = altSign d * v := by nlinarith [show (0 : ℤ) < 2 * ((r' + 1 : ℕ) : ℤ) by positivity]
  have hs2 : altSign d * altSign d = 1 := by unfold altSign; split_ifs <;> norm_num
  rw [triangularGeodeZ_succ_eq_altSign_mul_core d r' hd, hcore, ← mul_assoc, hs2, one_mul]
/-- Universal roots & sub-degree evaluation of `G_d(r)` (`∀ d ≥ 2`). -/
theorem triangularGeodeZ_universal_roots (d : ℕ) (hd : 2 ≤ d) :
    (∀ r : ℕ, 1 ≤ r → r < d - 1 → triangularGeodeZ d r = 0) ∧
    triangularGeodeZ d (d - 1) = altSign d ∧ triangularGeodeZ d d = 0 ∧ triangularGeodeZ d (d + 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine ⟨fun r hr1 hrlt => ?_, ?_, ?_, ?_⟩
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
    refine triangularGeodeZ_succ_eq_of_eq (m + 2) r' hd 0 ?_; rw [Nat.choose_eq_zero_of_lt hrlt]; simp
  · rw [Nat.add_sub_cancel (m + 1) 1]
    refine triangularGeodeZ_succ_eq_of_eq (m + 2) m hd (altSign (m + 2)) ?_
    have hs2 : altSign (m + 2) * altSign (m + 2) = 1 := by unfold altSign; split_ifs <;> norm_num
    rw [Nat.add_sub_cancel (m + 1) 1, Nat.choose_self, hs2]; push_cast; ring
  · refine triangularGeodeZ_succ_eq_of_eq (m + 2) (m + 1) hd 0 ?_; push_cast; ring
  · refine triangularGeodeZ_succ_eq_of_eq (m + 2) (m + 2) hd 0 ?_; push_cast; ring

def popMomentZ (xs : List ℕ) (k : ℕ) : ℤ := (xs.map (fun r => (Nat.choose r k : ℤ))).sum
def strikeBinCount (xs : List ℕ) (k : ℕ) : ℕ := (xs.filter (· == k)).length
def survivorCount (xs : List ℕ) : ℕ := strikeBinCount xs 0
def compositeCount (xs : List ℕ) : ℕ := (xs.filter (fun r => !(r == 0))).length
def geodeMomentEvalZ (d : ℕ) (xs : List ℕ) : ℤ :=
  (triNum d : ℤ) * (∑ k ∈ Finset.range (d - 1), altSign k * popMomentZ xs k) +
    altSign (d - 1) * ((triNum d : ℤ) - 1) * popMomentZ xs (d - 1) +
    altSign d * (triNum (d - 1) : ℤ) * popMomentZ xs d
theorem survivorCount_add_compositeCount (xs : List ℕ) :
    survivorCount xs + compositeCount xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons r rs ih => cases r <;> (simp [survivorCount, strikeBinCount, compositeCount] at ih ⊢; linarith)
theorem geodeMomentEvalZ_eq_sum (d : ℕ) (xs : List ℕ) :
    geodeMomentEvalZ d xs = (xs.map (triangularGeodeZ d)).sum := by
  induction xs with
  | nil => simp [geodeMomentEvalZ, popMomentZ]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]; unfold geodeMomentEvalZ triangularGeodeZ
    have hpop : ∀ k, popMomentZ (r :: rs) k = (Nat.choose r k : ℤ) + popMomentZ rs k := fun _ => rfl
    have hsum : ∑ k ∈ Finset.range (d - 1), altSign k * popMomentZ (r :: rs) k =
        (∑ k ∈ Finset.range (d - 1), altSign k * (Nat.choose r k : ℤ)) +
        (∑ k ∈ Finset.range (d - 1), altSign k * popMomentZ rs k) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [hpop k, mul_add]
    rw [hsum, hpop (d - 1), hpop d]; ring
private theorem list_sum_map_le (f g : ℕ → ℤ) (h : ∀ r, f r ≤ g r) :
    ∀ xs : List ℕ, (xs.map f).sum ≤ (xs.map g).sum
  | [] => le_rfl
  | r :: rs => add_le_add (h r) (list_sum_map_le f g h rs)
private theorem list_sum_weighted_bin (k : ℕ) (c : ℤ) (xs : List ℕ) :
    (xs.map (fun r => if r = k then c else 0)).sum = c * (strikeBinCount xs k : ℤ) := by
  induction xs with
  | nil => simp [strikeBinCount]
  | cons r rs ih =>
    by_cases hrk : r = k
    · subst hrk; simp [strikeBinCount, ih]; ring
    · have hbeq : (r == k) = false := beq_false_of_ne hrk; simp [strikeBinCount, hrk, hbeq, ih]
theorem triangularGeode_pop_odd_lower (d : ℕ) (hd : 2 ≤ d) (hodd : d % 2 = 1) (xs : List ℕ) :
    geodeMomentEvalZ d xs ≤ (triNum d : ℤ) * (survivorCount xs : ℤ) := by
  rw [geodeMomentEvalZ_eq_sum, survivorCount, ← list_sum_weighted_bin 0 (triNum d : ℤ) xs]
  exact list_sum_map_le _ _ (triangularGeodeZ_odd_le_indicator d hd hodd) xs
theorem triangularGeode_pop_even_upper (d : ℕ) (hd : 2 ≤ d) (heven : d % 2 = 0) (xs : List ℕ) :
    (triNum d : ℤ) * (survivorCount xs : ℤ) ≤ geodeMomentEvalZ d xs := by
  rw [geodeMomentEvalZ_eq_sum, survivorCount, ← list_sum_weighted_bin 0 (triNum d : ℤ) xs]
  exact list_sum_map_le _ _ (triangularGeodeZ_even_ge_indicator d hd heven) xs

/-- `R39C-LEAN-02` Sign-Duality: odd `d ≥ 3` yields sound `L_d ≤ P` and composite cap `R - L_d ≥ C`. -/
theorem r39c_odd_geode_sound_composite_cap (d : ℕ) (hd : 2 ≤ d) (hodd : d % 2 = 1) (xs : List ℕ) :
    let L_d : ℤ := (geodeMomentEvalZ d xs + (triNum d : ℤ) - 1) / (triNum d : ℤ)
    L_d ≤ (survivorCount xs : ℤ) ∧ (compositeCount xs : ℤ) ≤ (xs.length : ℤ) - L_d := by
  dsimp only
  have hT := triNum_pos_int hd; have hF := triangularGeode_pop_odd_lower d hd hodd xs
  have hdm := Int.mul_ediv_add_emod (geodeMomentEvalZ d xs + (triNum d : ℤ) - 1) (triNum d : ℤ)
  have hrem := Int.emod_nonneg (geodeMomentEvalZ d xs + (triNum d : ℤ) - 1) (ne_of_gt hT)
  have hpart : (survivorCount xs : ℤ) + (compositeCount xs : ℤ) = (xs.length : ℤ) := by
    exact_mod_cast survivorCount_add_compositeCount xs
  exact ⟨by nlinarith, by nlinarith⟩

/-- `R39C-LEAN-02` Even-degree `U_d ≥ P` bound + explicit `d = 4` counterexample breaking `R - U_4 ≥ C`. -/
theorem r39c_even_geode_upper_and_counterexample :
    (∀ d : ℕ, 2 ≤ d → d % 2 = 0 → ∀ xs : List ℕ,
      (survivorCount xs : ℤ) ≤ geodeMomentEvalZ d xs / (triNum d : ℤ)) ∧
    (let xs := List.replicate 10 3; let U_4 : ℤ := geodeMomentEvalZ 4 xs / (triNum 4 : ℤ)
     geodeMomentEvalZ 4 xs = 10 ∧ U_4 = 1 ∧ (xs.length : ℤ) - U_4 < (compositeCount xs : ℤ)) := by
  refine ⟨fun d hd heven xs => ?_, ?_⟩
  · have hT := triNum_pos_int hd; have hF := triangularGeode_pop_even_upper d hd heven xs
    have hdm := Int.mul_ediv_add_emod (geodeMomentEvalZ d xs) (triNum d : ℤ)
    have hrem := Int.emod_lt_of_pos (geodeMomentEvalZ d xs) hT; nlinarith
  · dsimp only
    have hg43 : triangularGeodeZ 4 3 = 1 := by simpa [altSign] using (triangularGeodeZ_universal_roots 4 (by norm_num)).2.1
    have hF : geodeMomentEvalZ 4 (List.replicate 10 3) = 10 := by
      rw [geodeMomentEvalZ_eq_sum, List.map_replicate, hg43, List.sum_replicate]; norm_num
    rw [hF, show (triNum 4 : ℤ) = 10 by norm_num [triNum], show compositeCount (List.replicate 10 3) = 10 by simp [compositeCount]]
    norm_num

/-! ## 6. Saito W5 Rank-7 Exact Geode Collapse Identities & Integer Recovery -/

private theorem triangularGeodeZ_rank7_pointwise (r : ℕ) (hr : r ≤ 7) :
    triangularGeodeZ 5 r = (if r = 0 then 15 else 0) - (if r = 4 then 1 else 0) - 20 * (if r = 7 then 1 else 0) ∧
    triangularGeodeZ 6 r = (if r = 0 then 21 else 0) + (if r = 5 then 1 else 0) ∧
    triangularGeodeZ 7 r = (if r = 0 then 28 else 0) - (if r = 6 then 1 else 0) := by
  obtain ⟨h5l, h5p, h5s, h5n⟩ := triangularGeodeZ_universal_roots 5 (by norm_num)
  obtain ⟨h6l, h6p, h6s, h6n⟩ := triangularGeodeZ_universal_roots 6 (by norm_num)
  obtain ⟨h7l, h7p, h7s, _⟩ := triangularGeodeZ_universal_roots 7 (by norm_num)
  have h57 : triangularGeodeZ 5 7 = -20 := by
    refine triangularGeodeZ_succ_eq_of_eq 5 6 (by norm_num) (-20) ?_
    rw [show Nat.choose 7 4 = 35 from rfl]; norm_num [altSign]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r'
  · exact ⟨by simpa [triNum] using triangularGeodeZ_zero 5 (by norm_num), by simpa [triNum] using triangularGeodeZ_zero 6 (by norm_num), by simpa [triNum] using triangularGeodeZ_zero 7 (by norm_num)⟩
  · exact ⟨by simpa using h5l 1 (by norm_num) (by norm_num), by simpa using h6l 1 (by norm_num) (by norm_num), by simpa using h7l 1 (by norm_num) (by norm_num)⟩
  · exact ⟨by simpa using h5l 2 (by norm_num) (by norm_num), by simpa using h6l 2 (by norm_num) (by norm_num), by simpa using h7l 2 (by norm_num) (by norm_num)⟩
  · exact ⟨by simpa using h5l 3 (by norm_num) (by norm_num), by simpa using h6l 3 (by norm_num) (by norm_num), by simpa using h7l 3 (by norm_num) (by norm_num)⟩
  · exact ⟨by simpa [altSign] using h5p, by simpa using h6l 4 (by norm_num) (by norm_num), by simpa using h7l 4 (by norm_num) (by norm_num)⟩
  · exact ⟨by simpa using h5s, by simpa [altSign] using h6p, by simpa using h7l 5 (by norm_num) (by norm_num)⟩
  · exact ⟨by simpa using h5n, by simpa using h6s, by simpa [altSign] using h7p⟩
  · exact ⟨by simpa using h57, by simpa using h6n, by simpa using h7s⟩
  · linarith
/-- Saito W5 Rank-7 Exact Geode Collapse (`d = 5, 6, 7` when every slot has `r ≤ 7`). -/
theorem saito_w5_rank7_geode_collapse (xs : List ℕ) (h7 : ∀ r ∈ xs, r ≤ 7) :
    geodeMomentEvalZ 5 xs = 15 * (survivorCount xs : ℤ) - (strikeBinCount xs 4 : ℤ) - 20 * (strikeBinCount xs 7 : ℤ) ∧
    geodeMomentEvalZ 6 xs = 21 * (survivorCount xs : ℤ) + (strikeBinCount xs 5 : ℤ) ∧
    geodeMomentEvalZ 7 xs = 28 * (survivorCount xs : ℤ) - (strikeBinCount xs 6 : ℤ) := by
  rw [geodeMomentEvalZ_eq_sum, geodeMomentEvalZ_eq_sum, geodeMomentEvalZ_eq_sum]
  induction xs with
  | nil => simp [survivorCount, strikeBinCount]
  | cons r rs ih =>
    obtain ⟨ih5, ih6, ih7⟩ := ih fun x hx => h7 x (List.mem_cons_of_mem r hx)
    obtain ⟨hr5, hr6, hr7⟩ := triangularGeodeZ_rank7_pointwise r (h7 r List.mem_cons_self)
    have hbin : ∀ k, (strikeBinCount (r :: rs) k : ℤ) = (if r = k then (1 : ℤ) else 0) + (strikeBinCount rs k : ℤ) := fun k => by
      have h := list_sum_weighted_bin k 1 (r :: rs)
      simp only [List.map_cons, List.sum_cons, list_sum_weighted_bin, one_mul] at h; exact h.symm
    have hP : (survivorCount (r :: rs) : ℤ) = (if r = 0 then (1 : ℤ) else 0) + (survivorCount rs : ℤ) := hbin 0
    simp only [List.map_cons, List.sum_cons, ih5, ih6, ih7, hr5, hr6, hr7, hP, hbin 4, hbin 5, hbin 6, hbin 7]
    split_ifs <;> exact ⟨by ring, by ring, by ring⟩
theorem saito_w5_u6_exact_recovery (P B_5 : ℕ) (hB : B_5 < 21) : (21 * P + B_5) / 21 = P := by
  rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hB, add_zero]
theorem saito_w5_l7_exact_recovery (P B_6 : ℕ) (hB : B_6 < 28) :
    (28 * (P : ℤ) - (B_6 : ℤ) + 27) / 28 = (P : ℤ) := by
  rw [show 28 * (P : ℤ) - (B_6 : ℤ) + 27 = 28 * (P : ℤ) + (27 - (B_6 : ℤ)) by ring,
    Int.mul_add_ediv_left _ _ (by norm_num), Int.ediv_eq_zero_of_lt (by linarith) (by linarith), add_zero]

/-! ## 7. Non-Additive 2D `G2` Champion `P5_2D_diag_m2` (`R39C-LEAN-03`) -/

/-- Exact degree-5 Bonferroni base `G_{5,bonf}(R) = ∑_{k=0}^5 (-1)^k C(R, k)`. -/
def bonfG5 (R : ℕ) : ℤ := ∑ k ∈ Finset.range 6, (if k % 2 = 0 then (1 : ℤ) else -1) * (Nat.choose R k : ℤ)
theorem bonfG5_zero : bonfG5 0 = 1 := sum_altSign_choose_zero 5
theorem bonfG5_of_pos {R : ℕ} (hR : 1 ≤ R) : bonfG5 R = -(Nat.choose (R - 1) 5 : ℤ) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hR
  simpa [bonfG5, altSign, show altSign 5 = -1 by norm_num [altSign]] using sum_altSign_choose_succ r' 5
/-- Non-additive 2D degree-5 champion `P5_2D_diag_m2` anchored on `G_{5,bonf}`. -/
def p5_2d_diag_m2 (a b : ℕ) : ℤ :=
  9 * bonfG5 (a + b) + (Nat.choose a 2 : ℤ) * (Nat.choose b 2 : ℤ) * ((a + b : ℤ) - 5)
theorem p5_2d_diag_m2_zero : p5_2d_diag_m2 0 0 = 9 := by simp [p5_2d_diag_m2, bonfG5_zero]
private theorem two_mul_choose_two_int (n : ℕ) : 2 * (Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h := choose_absorb_right_int n 1; rw [Nat.choose_one_right] at h; push_cast at h ⊢; linarith
private theorem choose_five_mul_120_int (n : ℕ) :
    120 * (Nat.choose n 5 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4) := by
  have h5 := choose_absorb_right_int n 4; have h4 := choose_absorb_right_int n 3
  have h3 := choose_absorb_right_int n 2; have h2 := two_mul_choose_two_int n; push_cast at h5 h4 h3
  linear_combination 24 * h5 + 6 * ((n : ℤ) - 4) * h4 +
    2 * ((n : ℤ) - 4) * ((n : ℤ) - 3) * h3 + ((n : ℤ) - 4) * ((n : ℤ) - 3) * ((n : ℤ) - 2) * h2

/-- `R39C-LEAN-03`: Universal non-positivity of `P5_2D_diag_m2` on `ℕ² \ {(0, 0)}`. -/
theorem p5_2d_diag_m2_nonpos (a b : ℕ) (hne : (a, b) ≠ (0, 0)) : p5_2d_diag_m2 a b ≤ 0 := by
  have hR1 : 1 ≤ a + b := by by_contra h0; exact hne (Prod.ext (by linarith) (by linarith))
  unfold p5_2d_diag_m2; rw [bonfG5_of_pos hR1]
  rcases le_or_gt (a + b) 5 with hle5 | hgt5
  · have hle5Z : ((a + b : ℕ) : ℤ) ≤ 5 := by exact_mod_cast hle5
    have hnn := mul_nonneg (Int.natCast_nonneg (Nat.choose a 2)) (Int.natCast_nonneg (Nat.choose b 2))
    have hc5 := Int.natCast_nonneg (Nat.choose (a + b - 1) 5); push_cast at hle5Z; nlinarith
  · by_cases hab : 2 ≤ a ∧ 2 ≤ b
    · obtain ⟨ha2, hb2⟩ := hab; obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hgt5)
      rw [show a + b - 1 = m + 5 by rw [hm]; exact Nat.add_sub_cancel (m + 5) 1]
      have hca := two_mul_choose_two_int a; have hcb := two_mul_choose_two_int b
      have hc5 := choose_five_mul_120_int (m + 5); have hmZ : (a : ℤ) + (b : ℤ) = (m : ℤ) + 6 := by exact_mod_cast hm
      have hgm1 : 4 * (a : ℤ) * (b : ℤ) ≤ ((m : ℤ) + 6) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
      have hgm2 : 4 * ((a : ℤ) - 1) * ((b : ℤ) - 1) ≤ ((m : ℤ) + 4) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
      have hnn2 : 0 ≤ 4 * ((a : ℤ) - 1) * ((b : ℤ) - 1) := by
        nlinarith [show (2 : ℤ) ≤ a by exact_mod_cast ha2, show (2 : ℤ) ≤ b by exact_mod_cast hb2]
      have hcore : 10 * ((a : ℤ) * ((a : ℤ) - 1)) * ((b : ℤ) * ((b : ℤ) - 1)) ≤
          3 * ((m : ℤ) + 5) * ((m : ℤ) + 4) * ((m : ℤ) + 3) * ((m : ℤ) + 2) := by
        have hprod := mul_le_mul hgm1 hgm2 hnn2 (by positivity)
        have hdiff : 48 * ((m : ℤ) + 5) * ((m : ℤ) + 4) * ((m : ℤ) + 3) * ((m : ℤ) + 2) -
            10 * ((m : ℤ) + 6) ^ 2 * ((m : ℤ) + 4) ^ 2 =
            2 * ((m : ℤ) + 4) * (19 * (m : ℤ) ^ 3 + 160 * (m : ℤ) ^ 2 + 324 * (m : ℤ)) := by ring
        have hnn : 0 ≤ 2 * ((m : ℤ) + 4) * (19 * (m : ℤ) ^ 3 + 160 * (m : ℤ) ^ 2 + 324 * (m : ℤ)) := by positivity
        linarith
      have hscaled := mul_le_mul_of_nonneg_left hcore (by positivity : (0 : ℤ) ≤ 12 * ((m : ℤ) + 1))
      have h480_lhs : 480 * ((Nat.choose a 2 : ℤ) * (Nat.choose b 2 : ℤ) * ((a + b : ℤ) - 5)) =
          12 * ((m : ℤ) + 1) * (10 * ((a : ℤ) * ((a : ℤ) - 1)) * ((b : ℤ) * ((b : ℤ) - 1))) := by
        rw [hmZ]; linear_combination 120 * ((m : ℤ) + 1) * (2 * (Nat.choose b 2 : ℤ)) * hca +
          120 * ((m : ℤ) + 1) * ((a : ℤ) * ((a : ℤ) - 1)) * hcb
      have h480_rhs : 480 * (9 * (Nat.choose (m + 5) 5 : ℤ)) =
          12 * ((m : ℤ) + 1) * (3 * ((m : ℤ) + 5) * ((m : ℤ) + 4) * ((m : ℤ) + 3) * ((m : ℤ) + 2)) := by
        push_cast at hc5; linear_combination 36 * hc5
      linarith
    · have hzero : (Nat.choose a 2 : ℤ) * (Nat.choose b 2 : ℤ) = 0 := by
        rcases not_and_or.mp hab with ha | hb
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ha)]; simp
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hb)]; simp
      rw [hzero]; linarith [Int.natCast_nonneg (Nat.choose (a + b - 1) 5)]

/-- Explicit `(3, 3)` counterexample showing triangular `G_5` fails inside `P5_2D_diag_m2`. -/
theorem triangularGeode5_breaks_p5_2d_diag_m2_at_3_3 :
    triangularGeodeZ 5 6 = 0 ∧
    9 * triangularGeodeZ 5 (3 + 3) + (Nat.choose 3 2 : ℤ) * (Nat.choose 3 2 : ℤ) * ((3 + 3 : ℤ) - 5) = 9 := by
  have hg56 : triangularGeodeZ 5 6 = 0 := (triangularGeodeZ_universal_roots 5 (by norm_num)).2.2.2
  exact ⟨hg56, by norm_num [hg56]⟩

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
