import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Peg Board Point #14 — Rowland's Prime-Generating Recurrence Theorem

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/Wikipedia/RowlandSequence.lean`
  (`RowlandSequence.rowlandSeq`, `RowlandSequence.rowlandDiff`,
   `RowlandSequence.rowland_diff_eq_one_or_prime`)

Pure discrete `ℕ` proof following Eric S. Rowland (2008):
- Establish the `rowlandSeq n₁ = 3 * n₁` jump invariant: letting `p = (2 * n₁ - 1).minFac`
  (an odd prime) and `s = (p - 1) / 2 ≥ 1`, every intermediate step `n₁ < n < n₁ + s` has
  `rowlandDiff n = 1`, while the terminal step satisfies `rowlandDiff (n₁ + s) = p` (prime)
  and restores `rowlandSeq (n₁ + s) = 3 * (n₁ + s)`.
- Close `∀ n ≥ 2, rowlandDiff n = 1 ∨ (rowlandDiff n).Prime` by elementary induction from
  the anchor `n₁ = 5` (`rowlandSeq 5 = 15 = 3 * 5`).
-/

namespace RowlandSequence

/-- Verbatim upstream definition from `FormalConjectures/Wikipedia/RowlandSequence.lean`. -/
def rowlandSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | n + 2 =>
    let prev := rowlandSeq (n + 1)
    prev + Nat.gcd (n + 2) prev

/-- Verbatim upstream definition from `FormalConjectures/Wikipedia/RowlandSequence.lean`. -/
def rowlandDiff (n : ℕ) : ℕ :=
  rowlandSeq n - rowlandSeq (n - 1)

private theorem rowlandSeq_step (k : ℕ) (hk : 1 ≤ k) :
    rowlandSeq (k + 1) = rowlandSeq k + Nat.gcd (k + 1) (rowlandSeq k) := by
  cases k with
  | zero => exact absurd hk (by norm_num)
  | succ m => rfl

private theorem rowlandDiff_step (k : ℕ) (hk : 1 ≤ k) :
    rowlandDiff (k + 1) = Nat.gcd (k + 1) (rowlandSeq k) := by
  unfold rowlandDiff
  rw [Nat.add_sub_cancel, rowlandSeq_step k hk, Nat.add_sub_cancel_left]

private theorem rowlandSeq_init :
    rowlandSeq 1 = 7 ∧ rowlandSeq 2 = 8 ∧ rowlandSeq 3 = 9 ∧
      rowlandSeq 4 = 10 ∧ rowlandSeq 5 = 15 := by
  have h1 : rowlandSeq 1 = 7 := rfl
  have h2 : rowlandSeq 2 = 8 := by
    rw [rowlandSeq_step 1 (by norm_num), h1]; norm_num
  have h3 : rowlandSeq 3 = 9 := by
    rw [rowlandSeq_step 2 (by norm_num), h2]; norm_num
  have h4 : rowlandSeq 4 = 10 := by
    rw [rowlandSeq_step 3 (by norm_num), h3]; norm_num
  have h5 : rowlandSeq 5 = 15 := by
    rw [rowlandSeq_step 4 (by norm_num), h4]; norm_num
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem rowlandDiff_init :
    rowlandDiff 2 = 1 ∧ rowlandDiff 3 = 1 ∧ rowlandDiff 4 = 1 ∧ rowlandDiff 5 = 5 := by
  rcases rowlandSeq_init with ⟨h1, h2, h3, h4, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rowlandDiff_step 1 (by norm_num), h1]; norm_num
  · rw [rowlandDiff_step 2 (by norm_num), h2]; norm_num
  · rw [rowlandDiff_step 3 (by norm_num), h3]; norm_num
  · rw [rowlandDiff_step 4 (by norm_num), h4]; norm_num

private theorem gcd_eq_one_of_lt_minFac {n₁ j : ℕ} (hn₁ : 2 ≤ n₁)
    (hj : 2 * j + 3 < (2 * n₁ - 1).minFac) :
    Nat.gcd (n₁ + j + 1) (3 * n₁ + j) = 1 := by
  set g := Nat.gcd (n₁ + j + 1) (3 * n₁ + j)
  have hg1 : g ∣ n₁ + j + 1 := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ 3 * n₁ + j := Nat.gcd_dvd_right _ _
  have hg_dvd_m : g ∣ 2 * n₁ - 1 := by
    have hdiff : (3 * n₁ + j) - (n₁ + j + 1) = 2 * n₁ - 1 := by
      have h1 : n₁ + j + 1 ≤ 3 * n₁ + j := by linarith
      have h2 : 1 ≤ 2 * n₁ := by linarith
      have h3 : 2 * n₁ - 1 + 1 = 2 * n₁ := Nat.sub_add_cancel h2
      have h4 : (3 * n₁ + j) - (n₁ + j + 1) + (n₁ + j + 1) = 3 * n₁ + j :=
        Nat.sub_add_cancel h1
      linarith
    rw [← hdiff]
    exact Nat.dvd_sub hg2 hg1
  have hg_dvd_lin : g ∣ 2 * j + 3 := by
    have hlin : 3 * (n₁ + j + 1) - (3 * n₁ + j) = 2 * j + 3 := by
      have h1 : 3 * n₁ + j ≤ 3 * (n₁ + j + 1) := by linarith
      have h2 : 3 * (n₁ + j + 1) - (3 * n₁ + j) + (3 * n₁ + j) = 3 * (n₁ + j + 1) :=
        Nat.sub_add_cancel h1
      linarith
    rw [← hlin]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hg1 3) hg2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by linarith)
  have hg_le : g ≤ 2 * j + 3 := Nat.le_of_dvd (by linarith) hg_dvd_lin
  by_contra hg_ne1
  have hg_gt1 : 1 < g := by
    rcases Nat.eq_or_lt_of_le hg_pos with h | h
    · exact absurd h.symm hg_ne1
    · exact h
  have hmf_prime : g.minFac.Prime := Nat.minFac_prime (ne_of_gt hg_gt1)
  have hmf_dvd_m : g.minFac ∣ 2 * n₁ - 1 := (Nat.minFac_dvd g).trans hg_dvd_m
  have hmin_le : (2 * n₁ - 1).minFac ≤ g.minFac :=
    Nat.minFac_le_of_dvd hmf_prime.two_le hmf_dvd_m
  have hmf_le_g : g.minFac ≤ g := Nat.minFac_le hg_pos
  linarith

private theorem rowland_jump_step {n₁ : ℕ} (hn₁ : 2 ≤ n₁) (hseq : rowlandSeq n₁ = 3 * n₁) :
    ∃ n₂ : ℕ, n₁ < n₂ ∧ rowlandSeq n₂ = 3 * n₂ ∧
      (∀ n, n₁ < n → n ≤ n₂ → rowlandDiff n = 1 ∨ (rowlandDiff n).Prime) := by
  set m := 2 * n₁ - 1
  have hm_ge3 : 3 ≤ m := by
    have h1 : 1 ≤ 2 * n₁ := by linarith
    have h2 : 2 * n₁ - 1 + 1 = 2 * n₁ := Nat.sub_add_cancel h1
    linarith
  have hm_ne1 : m ≠ 1 := by linarith
  set p := m.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hm_ne1
  have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
  have hm_odd : Odd m := by
    refine ⟨n₁ - 1, ?_⟩
    have h1 : 1 ≤ n₁ := by linarith
    have h2 : n₁ - 1 + 1 = n₁ := Nat.sub_add_cancel h1
    have h3 : 1 ≤ 2 * n₁ := by linarith
    have h4 : 2 * n₁ - 1 + 1 = 2 * n₁ := Nat.sub_add_cancel h3
    linarith
  have hp_odd : Odd p := by
    obtain ⟨t, ht⟩ := hp_dvd_m
    exact (Nat.odd_mul.mp (ht ▸ hm_odd)).1
  obtain ⟨s, hs⟩ := hp_odd
  have hs_pos : 1 ≤ s := by
    have hp2 : 2 ≤ p := hp_prime.two_le
    linarith
  have hrun : ∀ j, j < s →
      rowlandSeq (n₁ + j) = 3 * n₁ + j ∧
        (∀ t, 1 ≤ t → t ≤ j → rowlandDiff (n₁ + t) = 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by simpa using hseq, fun t ht1 ht0 => by linarith⟩
    | succ j ih =>
      intro hjs
      have hj_lt : j < s := lt_trans (Nat.lt_succ_self j) hjs
      obtain ⟨hseq_j, hdiff_j⟩ := ih hj_lt
      have h2j3_lt_p : 2 * j + 3 < p := by linarith
      have hgcd1 : Nat.gcd (n₁ + j + 1) (3 * n₁ + j) = 1 :=
        gcd_eq_one_of_lt_minFac hn₁ h2j3_lt_p
      have hseq_next : rowlandSeq (n₁ + (j + 1)) = 3 * n₁ + (j + 1) := by
        rw [← add_assoc, rowlandSeq_step (n₁ + j) (by linarith), hseq_j, hgcd1]
        linarith
      have hdiff_next : rowlandDiff (n₁ + (j + 1)) = 1 := by
        rw [← add_assoc, rowlandDiff_step (n₁ + j) (by linarith), hseq_j, hgcd1]
      refine ⟨hseq_next, fun t ht1 ht_le => ?_⟩
      rcases eq_or_lt_of_le ht_le with rfl | ht_lt
      · exact hdiff_next
      · exact hdiff_j t ht1 (Nat.lt_succ_iff.mp ht_lt)
  obtain ⟨hseq_prev, hdiff_prev⟩ := hrun (s - 1) (Nat.sub_lt hs_pos zero_lt_one)
  have hs_cancel : s - 1 + 1 = s := Nat.sub_add_cancel hs_pos
  have hgcd_end : Nat.gcd (n₁ + s) (3 * n₁ + (s - 1)) = p := by
    set g := Nat.gcd (n₁ + s) (3 * n₁ + (s - 1))
    have hg1 : g ∣ n₁ + s := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ 3 * n₁ + (s - 1) := Nat.gcd_dvd_right _ _
    have hg_dvd_p : g ∣ p := by
      have hlin : 3 * (n₁ + s) - (3 * n₁ + (s - 1)) = p := by
        have h1 : 3 * n₁ + (s - 1) ≤ 3 * (n₁ + s) := by linarith
        have h2 : 3 * (n₁ + s) - (3 * n₁ + (s - 1)) + (3 * n₁ + (s - 1)) = 3 * (n₁ + s) :=
          Nat.sub_add_cancel h1
        linarith
      rw [← hlin]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hg1 3) hg2
    have hp_dvd_ns : p ∣ n₁ + s := by
      have h2ns : 2 * (n₁ + s) = m + p := by
        have h1 : 1 ≤ 2 * n₁ := by linarith
        have h2 : 2 * n₁ - 1 + 1 = 2 * n₁ := Nat.sub_add_cancel h1
        linarith
      have hp_dvd_2ns : p ∣ 2 * (n₁ + s) := by
        rw [h2ns]
        exact Nat.dvd_add hp_dvd_m (dvd_refl p)
      have hcop : Nat.Coprime p 2 := by
        rw [Nat.coprime_comm]
        exact (Nat.coprime_primes Nat.prime_two hp_prime).mpr (by linarith)
      exact hcop.dvd_of_dvd_mul_left hp_dvd_2ns
    have hp_dvd_prev : p ∣ 3 * n₁ + (s - 1) := by
      have hsum : 3 * n₁ + (s - 1) = (n₁ + s) + m := by
        have h1 : 1 ≤ 2 * n₁ := by linarith
        have h2 : 2 * n₁ - 1 + 1 = 2 * n₁ := Nat.sub_add_cancel h1
        linarith
      rw [hsum]
      exact Nat.dvd_add hp_dvd_ns hp_dvd_m
    have hp_dvd_g : p ∣ g := Nat.dvd_gcd hp_dvd_ns hp_dvd_prev
    exact Nat.dvd_antisymm hg_dvd_p hp_dvd_g
  have hstep_idx : n₁ + (s - 1) + 1 = n₁ + s := by linarith
  have hdiff_end : rowlandDiff (n₁ + s) = p := by
    rw [← hstep_idx, rowlandDiff_step (n₁ + (s - 1)) (by linarith), hseq_prev, hstep_idx, hgcd_end]
  have hseq_end : rowlandSeq (n₁ + s) = 3 * (n₁ + s) := by
    rw [← hstep_idx, rowlandSeq_step (n₁ + (s - 1)) (by linarith), hseq_prev, hstep_idx, hgcd_end]
    linarith
  refine ⟨n₁ + s, by linarith, hseq_end, fun n hn_gt hn_le => ?_⟩
  rcases eq_or_lt_of_le hn_le with rfl | hn_lt
  · exact Or.inr (hdiff_end ▸ hp_prime)
  · set t := n - n₁
    have ht1 : 1 ≤ t := by
      have h1 : n₁ ≤ n := le_of_lt hn_gt
      have h2 : n - n₁ + n₁ = n := Nat.sub_add_cancel h1
      linarith
    have ht_le : t ≤ s - 1 := by
      have h1 : n₁ ≤ n := le_of_lt hn_gt
      have h2 : n - n₁ + n₁ = n := Nat.sub_add_cancel h1
      linarith
    have hn_eq : n₁ + t = n := Nat.add_sub_of_le (le_of_lt hn_gt)
    rw [← hn_eq]
    exact Or.inl (hdiff_prev t ht1 ht_le)

private theorem rowland_cover (M : ℕ) :
    ∃ n₁ : ℕ, M ≤ n₁ ∧ 2 ≤ n₁ ∧ rowlandSeq n₁ = 3 * n₁ ∧
      (∀ n, 2 ≤ n → n ≤ n₁ → rowlandDiff n = 1 ∨ (rowlandDiff n).Prime) := by
  induction M with
  | zero =>
    refine ⟨5, Nat.zero_le 5, by norm_num, ?_, ?_⟩
    · rw [rowlandSeq_init.2.2.2.2]
    · intro n hn2 hn5
      rcases rowlandDiff_init with ⟨hd2, hd3, hd4, hd5⟩
      rcases n with _ | _ | _ | _ | _ | _ | m
      · linarith
      · linarith
      · exact Or.inl hd2
      · exact Or.inl hd3
      · exact Or.inl hd4
      · exact Or.inr (hd5 ▸ Nat.prime_five)
      · linarith
  | succ M ih =>
    obtain ⟨n₁, hMn₁, hn₁2, hseq, hcov⟩ := ih
    rcases eq_or_lt_of_le hMn₁ with hEq | hMlt
    · obtain ⟨n₂, hn₁_lt_n₂, hseq₂, hjump⟩ := rowland_jump_step hn₁2 hseq
      refine ⟨n₂, hEq ▸ hn₁_lt_n₂, le_trans hn₁2 (le_of_lt hn₁_lt_n₂), hseq₂, fun n hn2 hn_le => ?_⟩
      rcases le_or_gt n n₁ with hle | hgt
      · exact hcov n hn2 hle
      · exact hjump n hgt hn_le
    · exact ⟨n₁, hMlt, hn₁2, hseq, hcov⟩

/--
Rowland's theorem (2008): for every `n ≥ 2`, the step `d(n) = a(n) - a(n - 1)` equals `1` or is
prime.
-/
theorem rowland_diff_eq_one_or_prime {n : ℕ} (hn : 2 ≤ n) :
    rowlandDiff n = 1 ∨ (rowlandDiff n).Prime := by
  obtain ⟨n₁, hn_le, _, _, hcov⟩ := rowland_cover n
  exact hcov n hn hn_le

end RowlandSequence
