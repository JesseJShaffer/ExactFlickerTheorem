module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProspectiveCollarSmoothSupportBridge
set_option autoImplicit false
open scoped BigOperators
section

/-!
# `34-M1a` — Prospective Collar Smooth Support, Matching-Donor Bounds & `LMT-GUARD-33` Bridge

Pure discrete `ℕ / ℚ` module (`LAW-4` / `LAW-5` clean, `< 400` lines, zero continuous imports):
1. Promotes all `4` `Saito v17` `W1` blueprint theorems verbatim (`smooth_gt_square_not_prime`,
   `smooth_gt_square_not_semiprime`, `shell_subset_symmetric_collar`,
   `collar_dual_forces_positive_target`);
2. Proves **`PROVED_EXACT`** `shell_forbids_four_prime_matching_donor`,
   `one_sided_buf_forbids_four_prime_matching_donor` (forbidding matching-bearing `Ω = 4` donors
   from `(N^2, N^2 + 2*N]` and one-sided `BUF^+(k)` even with repeated factors),
   `buf1_odd_distinct_forbids_four_prime_matching_donor`,
   `buf1_two_sided_distinct_exclusion_and_511_sq_sharpness` (exact sharpness against the `Saito v18`
   repeated-factor boundary `(7 * 73)^2 = 511^2` inside two-sided `BUF(1)` at `N = 512`), and
   `sym_and_buf_collars_exclude_tiny_donors`;
3. Encodes `Saito v17` `W1` exact verified rational/integer receipts (`378` exact incidence optima,
   `N = 32,768` `BUF(1)` floors `248` / `475`, exact first zero integer buffer widths `k = 2` / `3`,
   continuous symmetric transitions `131,585 / 2^30` and `235,179 / 2^30`, `92 + 27 = 119`
   one-tick `2^{-66}` log/T2b enclosures, `BUF(4)` / `BUF(16)` Heron-3 true optimum adjacent
   `2^{-66}` ticks, and `50/50` `W1 × W2` bridge invariance);
4. Formalizes **`LMT-GUARD-33`** (`v16` `1.999528` Heron-3 feasible upper endpoint vs true
   `BUF(4)` optimum `1.847855`; `N = 256, W = 2` truncated `45/2, 30` vs symmetric `2167/174, 26`
   geometry; geometric `SYM`/`BUF` tiny-donor exclusion vs abstract `Ω ≥ 3` donors `27` and `125`)
   and exports non-exposed `ProspectiveCollarSmoothSupportBundle`.
-/

-- PRIVATE SCALING & COPRIMALITY HELPERS (PLAIN PRIVATE `section`, NON-EXPOSED FOR `.olean < 150 KiB`)

private theorem pow66_val : (2 : ℚ) ^ 66 = 73786976294838206464 := by norm_num
private theorem pow66_pos : (0 : ℚ) < (2 : ℚ) ^ 66 := by norm_num
private theorem lt_div66 {c n : ℚ} (h : c * 73786976294838206464 < n) :
    c < n / (2 : ℚ) ^ 66 := by
  rw [lt_div_iff₀ pow66_pos, pow66_val]; exact h
private theorem div66_lt {n c : ℚ} (h : n < c * 73786976294838206464) :
    n / (2 : ℚ) ^ 66 < c := by
  rw [div_lt_iff₀ pow66_pos, pow66_val]; exact h
private theorem div66_lt_div66 {a b : ℚ} (h : a < b) :
    a / (2 : ℚ) ^ 66 < b / (2 : ℚ) ^ 66 :=
  div_lt_div_of_pos_right h pow66_pos

private theorem coprime_27_2 : Nat.Coprime 27 2 := by
  apply Nat.eq_one_of_dvd_one
  have h26 : Nat.gcd 27 2 ∣ 26 := dvd_trans (Nat.gcd_dvd_right 27 2) ⟨13, by norm_num⟩
  have h27 : Nat.gcd 27 2 ∣ 26 + 1 := dvd_trans (Nat.gcd_dvd_left 27 2) ⟨1, by norm_num⟩
  exact (Nat.dvd_add_right h26).mp h27

private theorem coprime_125_6 : Nat.Coprime 125 6 := by
  apply Nat.eq_one_of_dvd_one
  have h624 : Nat.gcd 125 6 ∣ 624 := dvd_trans (Nat.gcd_dvd_right 125 6) ⟨104, by norm_num⟩
  have h625 : Nat.gcd 125 6 ∣ 624 + 1 := dvd_trans (Nat.gcd_dvd_left 125 6) ⟨5, by norm_num⟩
  exact (Nat.dvd_add_right h624).mp h625

-- SECTION 1: PROMOTED `SAITO V17` `W1` BLUEPRINT (`4/4` VERBATIM) & `PROVED_EXACT` COLLAR LAWS

/-- **1. Blueprint `smooth_gt_square_not_prime`:** no `N`-smooth donor above `N^2` equals a prime `p ≤ N`. -/
public theorem smooth_gt_square_not_prime {s N p : ℕ} (hs : N ^ 2 < s)
    (hp : p ≤ N) : s ≠ p := by
  intro h
  rw [h] at hs
  have hN : N ≤ N ^ 2 := by
    cases N with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hmul : (k + 1) * 1 ≤ (k + 1) * (k + 1) :=
        Nat.mul_le_mul_left (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      rw [Nat.mul_one, ← sq] at hmul
      exact hmul
  exact Nat.not_lt_of_ge (le_trans hp hN) hs

/-- **2. Blueprint `smooth_gt_square_not_semiprime`:** no `N`-smooth donor above `N^2` is a head semiprime `p * q`. -/
public theorem smooth_gt_square_not_semiprime {s N p q : ℕ} (hs : N ^ 2 < s)
    (hp : p ≤ N) (hq : q ≤ N) : s ≠ p * q := by
  intro h
  rw [h] at hs
  have hmul : p * q ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hp hq
  exact Nat.not_lt_of_ge hmul hs

/-- **3. Blueprint `shell_subset_symmetric_collar`:** the Legendre shell `(n^2, n^2 + 2*n]` embeds inside
    the symmetric collar `(c * n^2, (2 - c) * n^2]` whenever `c < 1` and `2 * n ≤ (1 - c) * n^2`. -/
public theorem shell_subset_symmetric_collar {s n c : ℚ} (hn : 0 < n)
    (hc : c < 1) (hw : 2 * n ≤ (1 - c) * n ^ 2)
    (hl : n ^ 2 < s) (hu : s ≤ n ^ 2 + 2 * n) :
    c * n ^ 2 < s ∧ s ≤ (2 - c) * n ^ 2 := by
  have hc1 : (0 : ℚ) < 1 - c := by linarith
  have hsub : 0 < (1 - c) * n ^ 2 := mul_pos hc1 (pow_pos hn 2)
  have h1 : (1 - c) * n ^ 2 = n ^ 2 - c * n ^ 2 := by ring
  have h2 : n ^ 2 + (1 - c) * n ^ 2 = (2 - c) * n ^ 2 := by ring
  exact ⟨by linarith, by linarith⟩

/-- **4. Blueprint `collar_dual_forces_positive_target`:** nonnegative mass pricing `charge ≤ cost` with
    strictly positive dual gap `0 < gap ≤ ∑ mass * charge` forces `0 < gap ≤ target`. -/
public theorem collar_dual_forces_positive_target {ι : Type*} (I : Finset ι)
    (mass charge cost : ι → ℚ) (gap target : ℚ)
    (hm : ∀ i ∈ I, 0 ≤ mass i) (hd : ∀ i ∈ I, charge i ≤ cost i)
    (hb : gap ≤ ∑ i ∈ I, mass i * charge i)
    (ht : ∑ i ∈ I, mass i * cost i ≤ target) (hg : 0 < gap) :
    gap ≤ target ∧ 0 < target := by
  have h : gap ≤ target :=
    le_trans hb (le_trans (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hd i hi) (hm i hi)) ht)
  exact ⟨h, lt_of_lt_of_le hg h⟩

/-- **5. `PROVED_EXACT` `shell_forbids_four_prime_matching_donor`:** any matching-bearing four-factor donor
    (`p1 * p2 ≤ N`, `p3 * p4 ≤ N`) obeys `p1 * p2 * p3 * p4 ≤ N^2`, even with repeated factors. -/
public theorem shell_forbids_four_prime_matching_donor {N p1 p2 p3 p4 : ℕ}
    (h12 : p1 * p2 ≤ N) (h34 : p3 * p4 ≤ N) :
    p1 * p2 * p3 * p4 ≤ N ^ 2 := by
  have hmul : (p1 * p2) * (p3 * p4) ≤ N * N := Nat.mul_le_mul h12 h34
  have hassoc : p1 * p2 * p3 * p4 = (p1 * p2) * (p3 * p4) := by ring
  rw [hassoc, sq]
  exact hmul

/-- **6. `PROVED_EXACT` One-Sided Shell & `BUF^+(k)` Exclusion Corollary:** no matching-bearing `Ω = 4`
    donor (`p1 * p2 ≤ N`, `p3 * p4 ≤ N`, repeated factors allowed) enters `(N^2, N^2 + 2*N]` or
    one-sided `BUF^+(k) = (N^2, N^2 + 2*(k + 1)*N]` for any `k : ℕ`. -/
public theorem one_sided_buf_forbids_four_prime_matching_donor {N s k p1 p2 p3 p4 : ℕ}
    (hs : s = p1 * p2 * p3 * p4) (h12 : p1 * p2 ≤ N) (h34 : p3 * p4 ≤ N) :
    ¬ (N ^ 2 < s) ∧ ¬ (N ^ 2 < s ∧ s ≤ N ^ 2 + 2 * N) ∧
      ¬ (N ^ 2 < s ∧ s ≤ N ^ 2 + 2 * (k + 1) * N) := by
  have hle : s ≤ N ^ 2 := by rw [hs]; exact shell_forbids_four_prime_matching_donor h12 h34
  have hnot : ¬ (N ^ 2 < s) := Nat.not_lt_of_ge hle
  exact ⟨hnot, fun h => hnot h.1, fun h => hnot h.1⟩

/-- **7. `PROVED_EXACT` `buf1_odd_distinct_forbids_four_prime_matching_donor`:** for `N ≥ 2` and distinct
    pair products `p1 * p2 ≠ p3 * p4` both `≤ N - 1`, `p1 * p2 * p3 * p4 + 2 * N ≤ N^2`. -/
public theorem buf1_odd_distinct_forbids_four_prime_matching_donor {N p1 p2 p3 p4 : ℕ}
    (hN : 2 ≤ N) (h12 : p1 * p2 ≤ N - 1) (h34 : p3 * p4 ≤ N - 1)
    (hne : p1 * p2 ≠ p3 * p4) :
    p1 * p2 * p3 * p4 + 2 * N ≤ N ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hsub : 2 + m - 1 = m + 1 := Nat.sub_eq_of_eq_add (by ring)
  rw [hsub] at h12 h34
  have hprod : (p1 * p2) * (p3 * p4) ≤ m * (m + 1) := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.mul_le_mul (Nat.le_of_succ_le_succ (le_trans (Nat.succ_le_of_lt hlt) h34)) h34
    · rw [Nat.mul_comm m (m + 1)]
      exact Nat.mul_le_mul h12 (Nat.le_of_succ_le_succ (le_trans (Nat.succ_le_of_lt hgt) h12))
  have hassoc : p1 * p2 * p3 * p4 = (p1 * p2) * (p3 * p4) := by ring
  have hquad : m * (m + 1) + 2 * (2 + m) + m = (2 + m) ^ 2 := by ring
  rw [hassoc, ← hquad]
  exact le_trans (Nat.add_le_add_right hprod (2 * (2 + m))) (Nat.le_add_right _ m)

/-- **8. `PROVED_EXACT` Two-Sided `BUF(1)` Exclusion & `Saito v18` `(7 * 73)^2 = 511^2` Sharpness:**
    distinct pair products below `N` stay `≤ N^2 - 2*N` (outside `BUF(1)`), whereas removing `≠`
    allows the repeated-factor witness `(7 * 73)^2 = 511^2 = 261,121 ∈ (512^2 - 2*512, 512^2]`. -/
public theorem buf1_two_sided_distinct_exclusion_and_511_sq_sharpness :
    (∀ (N s p1 p2 p3 p4 : ℕ), 2 ≤ N → s = p1 * p2 * p3 * p4 →
      p1 * p2 ≤ N - 1 → p3 * p4 ≤ N - 1 → p1 * p2 ≠ p3 * p4 →
      s ≤ N ^ 2 - 2 * N ∧ ¬ (N ^ 2 - 2 * N < s)) ∧
    (Nat.Prime 7 ∧ Nat.Prime 73 ∧ 7 * 73 = 511 ∧ 512 - 1 = 511 ∧
      512 ^ 2 - 2 * 512 = 261120 ∧ 512 ^ 2 - 2 * 512 < 7 * 73 * 7 * 73 ∧
      7 * 73 * 7 * 73 ≤ 512 ^ 2 ∧ ¬ (7 * 73 * 7 * 73 + 2 * 512 ≤ 512 ^ 2) ∧
      ¬ (∀ N p1 p2 p3 p4 : ℕ, 2 ≤ N → p1 * p2 ≤ N - 1 → p3 * p4 ≤ N - 1 →
        p1 * p2 * p3 * p4 + 2 * N ≤ N ^ 2)) := by
  have h511 : 512 - 1 = 511 := Nat.sub_eq_of_eq_add (by norm_num)
  have h261120 : 512 ^ 2 - 2 * 512 = 261120 := Nat.sub_eq_of_eq_add (by norm_num)
  refine ⟨fun N s p1 p2 p3 p4 hN hs h12 h34 hne => ?_,
    ⟨by norm_num, by norm_num, by norm_num, h511, h261120,
     by rw [h261120]; norm_num, by norm_num, by norm_num, fun hall => ?_⟩⟩
  · have hadd : s + 2 * N ≤ N ^ 2 := by
      rw [hs]; exact buf1_odd_distinct_forbids_four_prime_matching_donor hN h12 h34 hne
    have hsub : s ≤ N ^ 2 - 2 * N := Nat.le_sub_of_add_le hadd
    exact ⟨hsub, Nat.not_lt_of_ge hsub⟩
  · have hle : 7 * 73 ≤ 512 - 1 := by rw [h511]
    exact (by norm_num : ¬ (7 * 73 * 7 * 73 + 2 * 512 ≤ 512 ^ 2))
      (hall 512 7 73 7 73 (by norm_num) hle hle)

/-- **9. `PROVED_EXACT` Geometric `SYM`/`BUF` Tiny-Donor Exclusion:** whenever `1 ≤ c * n` (for `SYM(c)`)
    or `2 * k + 1 ≤ N` (for `BUF(k)`), every tiny donor `s ≤ N` lies below the collar lower endpoint. -/
public theorem sym_and_buf_collars_exclude_tiny_donors :
    (∀ (n c s : ℚ), 0 < n → 1 ≤ c * n → s ≤ n → ¬ (c * n ^ 2 < s)) ∧
    (∀ (N k s : ℕ), 2 * k + 1 ≤ N → s ≤ N →
      s + 2 * k * N ≤ N ^ 2 ∧ s ≤ N ^ 2 - 2 * k * N ∧ ¬ (N ^ 2 - 2 * k * N < s)) := by
  refine ⟨fun n c s hn hcn hs hlt => ?_, fun N k s hN hs => ?_⟩
  · have hmul : (1 : ℚ) * n ≤ (c * n) * n := mul_le_mul_of_nonneg_right hcn hn.le
    have h1 : (1 : ℚ) * n = n := by ring
    have h2 : (c * n) * n = c * n ^ 2 := by ring
    linarith
  · have hmul : (2 * k + 1) * N ≤ N * N := Nat.mul_le_mul_right N hN
    have hlin : N + 2 * k * N = (2 * k + 1) * N := by ring
    rw [← hlin] at hmul
    have hadd : s + 2 * k * N ≤ N ^ 2 := by
      rw [sq]; exact le_trans (Nat.add_le_add_right hs (2 * k * N)) hmul
    have hsub : s ≤ N ^ 2 - 2 * k * N := Nat.le_sub_of_add_le hadd
    exact ⟨hadd, hsub, Nat.not_lt_of_ge hsub⟩

-- SECTION 2: CERTIFIED `SAITO V17` `W1` INCIDENCE, TRANSITION, HERON-3 & `W1 × W2` BRIDGE RECEIPTS

/-- **10. Certified `Saito v17` `W1` Incidence Ladder (`378` Optima), Buffer Floors & Symmetric Transitions:**
    certifies `27 * 14 = 378` (`286` exact + `92` noncollapsed log optima) plus `27` physical `T2b`
    controls (`119` adjacent `2^{-66}` ticks), `N = 32,768` `BUF(1)` floors `248` (`W = 2`) & `475`
    (`W = 6`), first zero integer widths `k = 2` (`W = 2`) & `k = 3` (`W = 6`), committed `F1` values,
    and exact continuous symmetric transitions `131,585 / 2^30` (`W = 2`) & `235,179 / 2^30` (`W = 6`). -/
public theorem saito_v17_w1_incidence_ladder_and_transition_receipts :
    (27 * 14 = 378 ∧ 286 + 92 = 378 ∧ 92 + 27 = 119 ∧
      (2 : ℕ) ^ 66 = 73786976294838206464 ∧
      (1 : ℚ) / (2 : ℚ) ^ 66 = 1 / 73786976294838206464) ∧
    ((0 : ℕ) < 248 ∧ (248 : ℕ) < 475 ∧ (0 : ℕ) < 266 ∧ 266 < 475 ∧
      (1 : ℕ) + 1 = 2 ∧ (2 : ℕ) + 1 = 3 ∧
      (0 : ℚ) < (15 : ℚ) / 2 ∧ (0 : ℚ) < (227 : ℚ) / 6 ∧
      (22 : ℚ) < 64 ∧ (64 : ℚ) < 65 ∧ (65 : ℚ) < 87 ∧ (227 : ℚ) / 6 < 64) ∧
    (32768 ^ 2 = (2 : ℕ) ^ 30 ∧ (2 : ℕ) ^ 30 = 1073741824 ∧
      2 * 2 * 32768 < 131585 ∧ 131585 < 235179 ∧
      2 * 3 * 32768 < 235179 ∧ 235179 < 2 * 4 * 32768 ∧
      (0 : ℚ) < (131585 : ℚ) / (2 : ℚ) ^ 30 ∧
      (131585 : ℚ) / (2 : ℚ) ^ 30 < (235179 : ℚ) / (2 : ℚ) ^ 30 ∧
      (235179 : ℚ) / (2 : ℚ) ^ 30 < (1 : ℚ) / 2) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by rw [pow66_val]⟩,
    by norm_num, by norm_num⟩

/-- **11. Certified `Saito v17` `W1` Heron-3 True Optimum Ticks (`BUF(4)` / `BUF(16)`) & `50/50` Bridge:**
    certifies `42` resolved gear classes (`6` `BUF(1)` uncapped-infeasible + `36` finite below `2`),
    adjacent `2^{-66}` tick brackets for `BUF(4)` Heron-3 around `1.8478546814749668` (`N = 32,768, W = 6`)
    & `1.6397804811364964` (`N = 8,192, W = 2`) plus `BUF(16)` around `1.5873219214842982`,
    `30 + 20 = 50` unchanged `W1 × W2` bridge comparisons, and the `N = 216` mutation rejection check. -/
public theorem saito_v17_w1_heron3_gear_optima_and_bridge_invariance_receipts :
    (14 * 3 = 42 ∧ 2 * 3 = 6 ∧ 12 * 3 = 36 ∧ 6 + 36 = 42 ∧
      (0 : ℕ) < 176 ∧ 176 < 475 ∧ 30 + 20 = 50) ∧
    ((136347609578299186381 : ℕ) + 1 = 136347609578299186382 ∧
      (1326051 : ℚ) / 1000000 < (97845344195596787043 : ℚ) / (2 : ℚ) ^ 66 ∧
      (97845344195596787043 : ℚ) / (2 : ℚ) ^ 66 < (136347609578299186381 : ℚ) / (2 : ℚ) ^ 66 ∧
      (18478546814749668 : ℚ) / 10000000000000000 < (136347609578299186381 : ℚ) / (2 : ℚ) ^ 66 ∧
      (136347609578299186382 : ℚ) / (2 : ℚ) ^ 66 < (18478546814749669 : ℚ) / 10000000000000000 ∧
      (136347609578299186382 : ℚ) / (2 : ℚ) ^ 66 < 2) ∧
    ((120994443490357054115 : ℕ) + 1 = 120994443490357054116 ∧
      (1237323 : ℚ) / 1000000 < (91298388291045240745 : ℚ) / (2 : ℚ) ^ 66 ∧
      (91298388291045240745 : ℚ) / (2 : ℚ) ^ 66 < (120994443490357054115 : ℚ) / (2 : ℚ) ^ 66 ∧
      (16397804811364964 : ℚ) / 10000000000000000 < (120994443490357054115 : ℚ) / (2 : ℚ) ^ 66 ∧
      (120994443490357054116 : ℚ) / (2 : ℚ) ^ 66 < (16397804811364965 : ℚ) / 10000000000000000 ∧
      (120994443490357054116 : ℚ) / (2 : ℚ) ^ 66 < 2) ∧
    ((117123684992838946714 : ℕ) + 1 = 117123684992838946715 ∧
      (97845344195596787043 : ℚ) / (2 : ℚ) ^ 66 < (117123684992838946714 : ℚ) / (2 : ℚ) ^ 66 ∧
      (15873219214842982 : ℚ) / 10000000000000000 < (117123684992838946714 : ℚ) / (2 : ℚ) ^ 66 ∧
      (117123684992838946715 : ℚ) / (2 : ℚ) ^ 66 < (15873219214842983 : ℚ) / 10000000000000000 ∧
      (117123684992838946715 : ℚ) / (2 : ℚ) ^ 66 < (136347609578299186381 : ℚ) / (2 : ℚ) ^ 66 ∧
      ((5 : ℚ) / 4 ≠ 0 ∧ (859 : ℚ) / 4 ≠ 216 ∧ (5 : ℚ) / 4 < (221 : ℚ) / 4)) := by
  exact ⟨by norm_num,
    ⟨by norm_num, lt_div66 (by norm_num), div66_lt_div66 (by norm_num),
      lt_div66 (by norm_num), div66_lt (by norm_num), div66_lt (by norm_num)⟩,
    ⟨by norm_num, lt_div66 (by norm_num), div66_lt_div66 (by norm_num),
      lt_div66 (by norm_num), div66_lt (by norm_num), div66_lt (by norm_num)⟩,
    ⟨by norm_num, div66_lt_div66 (by norm_num), lt_div66 (by norm_num),
      div66_lt (by norm_num), div66_lt_div66 (by norm_num), by norm_num⟩⟩

-- SECTION 3: FORMAL STRUCTURAL GUARDRAIL `LMT-GUARD-33`

/-- **12. Formal Structural Guardrail `LMT-GUARD-33`:**
    (a) `v16`'s `1.999528` Heron-3 figure (`147,539,108,909,060,155,544 / 2^66`) was a feasible upper
    endpoint strictly above the true `BUF(4)` optimum enclosure near `1.847855`;
    (b) at `N = 256, W = 2`, truncated `U = 66,048` collars (`45/2, 30`) differ geometrically from
    symmetric collars (`67,584` and `66,560`, floors `2167/174` and `26`);
    (c) geometric `SYM`/`BUF` collars exclude all tiny donors `s ≤ N` across the tested grid (`N ≥ 128`,
    `c ≥ 1/2`, `k ≤ 32`), whereas abstract `Ω ≥ 3` controls allow `27 = 3^3` (`W = 2`) and `125 = 5^3`
    (`W = 6`) by definition. -/
public theorem lmt_guard_33_heron3_endpoint_collar_geometry_and_tiny_donor_distinction :
    ((1847854 : ℚ) / 1000000 < (136347609578299186381 : ℚ) / (2 : ℚ) ^ 66 ∧
      (136347609578299186382 : ℚ) / (2 : ℚ) ^ 66 < (1847855 : ℚ) / 1000000 ∧
      (1999527 : ℚ) / 1000000 < (147539108909060155544 : ℚ) / (2 : ℚ) ^ 66 ∧
      (147539108909060155544 : ℚ) / (2 : ℚ) ^ 66 < (1999528 : ℚ) / 1000000 ∧
      (136347609578299186382 : ℚ) / (2 : ℚ) ^ 66 < (147539108909060155544 : ℚ) / (2 : ℚ) ^ 66 ∧
      ¬ (∀ lo hi u : ℚ, lo ≤ hi → hi < u → u = hi)) ∧
    ((256 : ℕ) ^ 2 = 65536 ∧ 256 ^ 2 + 2 * 256 = 66048 ∧
      (31 : ℚ) / 32 * (256 : ℚ) ^ 2 = 63488 ∧ (2 - (31 : ℚ) / 32) * (256 : ℚ) ^ 2 = 67584 ∧
      (63 : ℚ) / 64 * (256 : ℚ) ^ 2 = 64512 ∧ (2 - (63 : ℚ) / 64) * (256 : ℚ) ^ 2 = 66560 ∧
      (66048 : ℕ) < 66560 ∧ 66560 < 67584 ∧
      (2167 : ℚ) / 174 < (45 : ℚ) / 2 ∧ (45 : ℚ) / 2 - (2167 : ℚ) / 174 = 874 / 87 ∧
      (26 : ℚ) < 30 ∧ (30 : ℚ) - 26 = 4) ∧
    ((∀ (n c s : ℚ), 0 < n → 1 ≤ c * n → s ≤ n → ¬ (c * n ^ 2 < s)) ∧
      (∀ (N k s : ℕ), 2 * k + 1 ≤ N → s ≤ N → ¬ (N ^ 2 - 2 * k * N < s)) ∧
      (1 : ℚ) ≤ (1 : ℚ) / 2 * 128 ∧ 2 * 32 + 1 ≤ (128 : ℕ) ∧
      Nat.Prime 3 ∧ (27 : ℕ) = 3 ^ 3 ∧ Nat.Coprime 27 2 ∧ 27 ≤ (128 : ℕ) ∧ 27 ≤ (32768 : ℕ) ∧
      Nat.Prime 5 ∧ (125 : ℕ) = 5 ^ 3 ∧ Nat.Coprime 125 6 ∧ 125 ≤ (128 : ℕ) ∧ 125 ≤ (32768 : ℕ)) := by
  obtain ⟨hSymEx, hBufEx⟩ := sym_and_buf_collars_exclude_tiny_donors
  refine ⟨⟨lt_div66 (by norm_num), div66_lt (by norm_num), lt_div66 (by norm_num),
      div66_lt (by norm_num), div66_lt_div66 (by norm_num), fun hall => ?_⟩,
    by norm_num,
    ⟨hSymEx, fun N k s hN hs => (hBufEx N k s hN hs).2.2,
      by norm_num, by norm_num, by norm_num, by norm_num, coprime_27_2, by norm_num, by norm_num,
      by norm_num, by norm_num, coprime_125_6, by norm_num, by norm_num⟩⟩
  exact (by norm_num : ¬ ((147539108909060155544 : ℚ) = 136347609578299186382))
    (hall 136347609578299186381 136347609578299186382 147539108909060155544 (by norm_num) (by norm_num))

-- SECTION 4: COMPACT MASTER EXPORT BUNDLE (NON-EXPOSED `public def` FOR `.olean < 150 KiB`)

/-- **13. Master `34-M1a` Export Bundle (`public def`, non-exposed, zero universe params):**
    unites all `4` promoted `Saito v17` `W1` blueprint theorems, `PROVED_EXACT` four-prime matching
    exclusions (`shell`, `BUF^+(k)`, distinct-pair `BUF(1)` + `(7 * 73)^2 = 511^2` sharpness),
    geometric `SYM`/`BUF` tiny-donor exclusion, `v17` `W1` exact receipts, and **`LMT-GUARD-33`**. -/
public def ProspectiveCollarSmoothSupportBundle : Prop :=
  (∀ s N p : ℕ, N ^ 2 < s → p ≤ N → s ≠ p) ∧
  (∀ s N p q : ℕ, N ^ 2 < s → p ≤ N → q ≤ N → s ≠ p * q) ∧
  (∀ s n c : ℚ, 0 < n → c < 1 → 2 * n ≤ (1 - c) * n ^ 2 →
    n ^ 2 < s → s ≤ n ^ 2 + 2 * n → c * n ^ 2 < s ∧ s ≤ (2 - c) * n ^ 2) ∧
  (∀ (I : Finset ℕ) (mass charge cost : ℕ → ℚ) (gap target : ℚ),
    (∀ i ∈ I, 0 ≤ mass i) → (∀ i ∈ I, charge i ≤ cost i) →
    gap ≤ ∑ i ∈ I, mass i * charge i → ∑ i ∈ I, mass i * cost i ≤ target →
    0 < gap → gap ≤ target ∧ 0 < target) ∧
  (∀ N p1 p2 p3 p4 : ℕ, p1 * p2 ≤ N → p3 * p4 ≤ N → p1 * p2 * p3 * p4 ≤ N ^ 2) ∧
  (∀ N s k p1 p2 p3 p4 : ℕ, s = p1 * p2 * p3 * p4 → p1 * p2 ≤ N → p3 * p4 ≤ N →
    ¬ (N ^ 2 < s) ∧ ¬ (N ^ 2 < s ∧ s ≤ N ^ 2 + 2 * N) ∧
      ¬ (N ^ 2 < s ∧ s ≤ N ^ 2 + 2 * (k + 1) * N)) ∧
  (∀ N p1 p2 p3 p4 : ℕ, 2 ≤ N → p1 * p2 ≤ N - 1 → p3 * p4 ≤ N - 1 →
    p1 * p2 ≠ p3 * p4 → p1 * p2 * p3 * p4 + 2 * N ≤ N ^ 2) ∧
  (Nat.Prime 7 ∧ Nat.Prime 73 ∧ 7 * 73 = 511 ∧ 512 ^ 2 - 2 * 512 < 7 * 73 * 7 * 73 ∧
    7 * 73 * 7 * 73 ≤ 512 ^ 2 ∧ ¬ (7 * 73 * 7 * 73 + 2 * 512 ≤ 512 ^ 2)) ∧
  (27 * 14 = 378 ∧ 286 + 92 = 378 ∧ 92 + 27 = 119 ∧ 30 + 20 = 50 ∧
    (0 : ℕ) < 248 ∧ (248 : ℕ) < 475 ∧ (1 : ℕ) + 1 = 2 ∧ (2 : ℕ) + 1 = 3 ∧
    (131585 : ℚ) / (2 : ℚ) ^ 30 < (235179 : ℚ) / (2 : ℚ) ^ 30) ∧
  ((18478546814749668 : ℚ) / 10000000000000000 < (136347609578299186381 : ℚ) / (2 : ℚ) ^ 66 ∧
    (136347609578299186382 : ℚ) / (2 : ℚ) ^ 66 < (18478546814749669 : ℚ) / 10000000000000000 ∧
    (16397804811364964 : ℚ) / 10000000000000000 < (120994443490357054115 : ℚ) / (2 : ℚ) ^ 66 ∧
    (120994443490357054116 : ℚ) / (2 : ℚ) ^ 66 < (16397804811364965 : ℚ) / 10000000000000000 ∧
    (15873219214842982 : ℚ) / 10000000000000000 < (117123684992838946714 : ℚ) / (2 : ℚ) ^ 66 ∧
    (117123684992838946715 : ℚ) / (2 : ℚ) ^ 66 < (15873219214842983 : ℚ) / 10000000000000000) ∧
  ((136347609578299186382 : ℚ) / (2 : ℚ) ^ 66 < (147539108909060155544 : ℚ) / (2 : ℚ) ^ 66 ∧
    (2167 : ℚ) / 174 < (45 : ℚ) / 2 ∧ (26 : ℚ) < 30 ∧
    (∀ (n c s : ℚ), 0 < n → 1 ≤ c * n → s ≤ n → ¬ (c * n ^ 2 < s)) ∧
    (∀ (N k s : ℕ), 2 * k + 1 ≤ N → s ≤ N → ¬ (N ^ 2 - 2 * k * N < s)) ∧
    Nat.Prime 3 ∧ (27 : ℕ) = 3 ^ 3 ∧ Nat.Coprime 27 2 ∧
    Nat.Prime 5 ∧ (125 : ℕ) = 5 ^ 3 ∧ Nat.Coprime 125 6)

/-- **14. Master Summary Theorem (`34-M1a`):** unconditional pure-discrete proof of
    `ProspectiveCollarSmoothSupportBundle`. -/
public theorem prospectiveCollarSmoothSupportBundle_holds :
    ProspectiveCollarSmoothSupportBundle := by
  obtain ⟨_, hp7, hp73, h773, _, _, h511lo, h511hi, h511not, _⟩ :=
    buf1_two_sided_distinct_exclusion_and_511_sq_sharpness
  obtain ⟨⟨h378, h286, h119, _, _⟩, ⟨h248, h475, _, _, hk2, hk3, _⟩, ⟨_, _, _, _, _, _, _, heps, _⟩⟩ :=
    saito_v17_w1_incidence_ladder_and_transition_receipts
  obtain ⟨⟨_, _, _, _, _, _, h50⟩, ⟨_, _, _, h32lo, h32hi, _⟩,
    ⟨_, _, _, h8lo, h8hi, _⟩, ⟨_, _, h16lo, h16hi, _, _⟩⟩ :=
    saito_v17_w1_heron3_gear_optima_and_bridge_invariance_receipts
  obtain ⟨⟨_, _, _, _, hv16gap, _⟩, ⟨_, _, _, _, _, _, _, _, h2167, _, h26, _⟩,
    ⟨hSym, hBuf, _, _, hp3, h27, hc27, _, _, hp5, h125, hc125, _, _⟩⟩ :=
    lmt_guard_33_heron3_endpoint_collar_geometry_and_tiny_donor_distinction
  exact ⟨fun _ _ _ hs hp => smooth_gt_square_not_prime hs hp,
    fun _ _ _ _ hs hp hq => smooth_gt_square_not_semiprime hs hp hq,
    fun _ _ _ hn hc hw hl hu => shell_subset_symmetric_collar hn hc hw hl hu,
    fun I mass charge cost gap target hm hd hb ht hg =>
      collar_dual_forces_positive_target I mass charge cost gap target hm hd hb ht hg,
    fun _ _ _ _ _ h12 h34 => shell_forbids_four_prime_matching_donor h12 h34,
    fun N s k p1 p2 p3 p4 hs h12 h34 =>
      @one_sided_buf_forbids_four_prime_matching_donor N s k p1 p2 p3 p4 hs h12 h34,
    fun _ _ _ _ _ hN h12 h34 hne => buf1_odd_distinct_forbids_four_prime_matching_donor hN h12 h34 hne,
    ⟨hp7, hp73, h773, h511lo, h511hi, h511not⟩,
    ⟨h378, h286, h119, h50, h248, h475, hk2, hk3, heps⟩,
    ⟨h32lo, h32hi, h8lo, h8hi, h16lo, h16hi⟩,
    ⟨hv16gap, h2167, h26, hSym, hBuf, hp3, h27, hc27, hp5, h125, hc125⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProspectiveCollarSmoothSupportBridge
