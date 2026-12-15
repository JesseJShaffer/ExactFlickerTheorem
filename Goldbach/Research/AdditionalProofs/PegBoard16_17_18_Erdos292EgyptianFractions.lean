import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Peg Board Points #16, #17, #18 — Erdős Problem 292 (Egyptian Fractions)

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/ErdosProblems/292.lean`
  - `Erdos292.A`
  - `Erdos292.erdos_292.variants.prime_pow`
  - `Erdos292.erdos_292.variants.mul` (Straus)
  - `Erdos292.erdos_292.variants.two_mul` (van Doorn)

Pure discrete proof over `ℕ` and `ℚ` with zero real or complex imports.
-/

namespace Erdos292

/-- The set $A$ of $n\in \mathbb{N}$ such that there exist $1\leq m_1<\cdots <m_k=n$ with
$\sum\tfrac{1}{m_i}=1$. -/
def A : Set ℕ :=
  {n | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∑ m ∈ S, (1 : ℚ) / m = 1}

private theorem prime_pow_dvd_lcm_two {p k a b : ℕ} (hp : p.Prime)
    (h : p ^ k ∣ Nat.lcm a b) : p ^ k ∣ a ∨ p ^ k ∣ b := by
  by_cases ha : a = 0
  · left
    rw [ha]
    exact dvd_zero (p ^ k)
  by_cases hb : b = 0
  · right
    rw [hb]
    exact dvd_zero (p ^ k)
  have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hk : k ≤ (Nat.lcm a b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hlcm0).mp h
  rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply] at hk
  rcases le_sup_iff.mp hk with hka | hkb
  · left
    exact (hp.pow_dvd_iff_le_factorization ha).mpr hka
  · right
    exact (hp.pow_dvd_iff_le_factorization hb).mpr hkb

private theorem prime_pow_dvd_finset_lcm {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (T : Finset ℕ) (h : p ^ k ∣ T.lcm id) : ∃ m ∈ T, p ^ k ∣ m := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at h
    have hle : p ^ k ≤ 1 := Nat.le_of_dvd Nat.one_pos h
    have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk)
    exact False.elim (not_lt_of_ge hle hgt)
  | @insert a s has ih =>
    rw [Finset.lcm_insert] at h
    change p ^ k ∣ Nat.lcm a (s.lcm id) at h
    rcases prime_pow_dvd_lcm_two hp h with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · rcases ih hs with ⟨m, hm, hpm⟩
      exact ⟨m, Finset.mem_insert_of_mem hm, hpm⟩

private theorem one_not_mem_of_gt_one {n : ℕ} (hn : 1 < n) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 n) (hnS : n ∈ S)
    (hsum : ∑ m ∈ S, (1 : ℚ) / m = 1) : 1 ∉ S := by
  intro h1S
  have h1_split : (1 : ℚ) / (1 : ℕ) + ∑ m ∈ S.erase 1, (1 : ℚ) / m = 1 := by
    rw [Finset.add_sum_erase S (fun m => (1 : ℚ) / m) h1S, hsum]
  have hn_erase : n ∈ S.erase 1 := Finset.mem_erase.mpr ⟨Nat.ne_of_gt hn, hnS⟩
  have hnonneg : ∀ m ∈ S.erase 1, (0 : ℚ) ≤ (1 : ℚ) / m := by
    intro m _
    exact div_nonneg zero_le_one (Nat.cast_nonneg m)
  have hterm_le : (1 : ℚ) / n ≤ ∑ m ∈ S.erase 1, (1 : ℚ) / m :=
    Finset.single_le_sum hnonneg hn_erase
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 0 < n := lt_trans Nat.zero_lt_one hn
    exact_mod_cast this
  have hterm_pos : (0 : ℚ) < (1 : ℚ) / n := div_pos zero_lt_one hn_pos
  have _ := hsub
  simp only [Nat.cast_one, div_one] at h1_split
  linarith

/-- $A$ does not contain any prime power. -/
theorem erdos_292.variants.prime_pow : ∀ n ∈ A, ¬ IsPrimePow n := by
  intro n hnA hpp
  rcases hnA with ⟨S, hsub, hnS, hsum⟩
  rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, hpk⟩
  subst hpk
  set T : Finset ℕ := S.erase (p ^ k)
  set L : ℕ := T.lcm id
  have hnot_dvd : ¬ p ^ k ∣ L := by
    intro hdvd
    rcases prime_pow_dvd_finset_lcm hp hk T hdvd with ⟨m, hmT, hpm⟩
    have hm_ne : m ≠ p ^ k := (Finset.mem_erase.mp hmT).1
    have hmS : m ∈ S := (Finset.mem_erase.mp hmT).2
    have hm_icc := Finset.mem_Icc.mp (hsub hmS)
    have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm_icc.1
    have hle : p ^ k ≤ m := Nat.le_of_dvd hm_pos hpm
    have hlt : m < p ^ k := lt_of_le_of_ne hm_icc.2 hm_ne
    exact not_lt_of_ge hle hlt
  have hsplit : (1 : ℚ) / ((p ^ k : ℕ) : ℚ) + ∑ m ∈ T, (1 : ℚ) / (m : ℚ) = 1 := by
    rw [Finset.add_sum_erase S (fun m => (1 : ℚ) / m) hnS, hsum]
  have hterm_mul : ∀ m ∈ T, (L : ℚ) * ((1 : ℚ) / (m : ℚ)) = ((L / m : ℕ) : ℚ) := by
    intro m hmT
    have hmS : m ∈ S := (Finset.mem_erase.mp hmT).2
    have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (hsub hmS)).1
    have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm_pos
    have hm_dvd : m ∣ L := Finset.dvd_lcm hmT
    have hcancel : m * (L / m) = L := Nat.mul_div_cancel' hm_dvd
    have hcancel_q : (m : ℚ) * ((L / m : ℕ) : ℚ) = (L : ℚ) := by exact_mod_cast hcancel
    field_simp [hm_ne]
    linarith
  have hmulL : (L : ℚ) / ((p ^ k : ℕ) : ℚ) + ∑ m ∈ T, ((L / m : ℕ) : ℚ) = (L : ℚ) := by
    have h1 := congrArg (fun x : ℚ => (L : ℚ) * x) hsplit
    simp only [mul_add, mul_one, Finset.mul_sum] at h1
    rw [Finset.sum_congr rfl hterm_mul, mul_one_div] at h1
    exact h1
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk_ne : ((p ^ k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpk_pos
  have hmul_pk : (L : ℚ) + ((p ^ k : ℕ) : ℚ) * ∑ m ∈ T, ((L / m : ℕ) : ℚ) =
      ((p ^ k : ℕ) : ℚ) * (L : ℚ) := by
    have h2 := congrArg (fun x : ℚ => ((p ^ k : ℕ) : ℚ) * x) hmulL
    simp only [mul_add] at h2
    rw [mul_div_cancel₀ _ hpk_ne] at h2
    exact h2
  have hnat_eq : L + p ^ k * ∑ m ∈ T, (L / m) = p ^ k * L := by
    have hq : ((L + p ^ k * ∑ m ∈ T, (L / m) : ℕ) : ℚ) = ((p ^ k * L : ℕ) : ℚ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
      exact hmul_pk
    exact Nat.cast_injective hq
  have hdvd_L : p ^ k ∣ L := by
    have hsum_dvd : p ^ k ∣ L + p ^ k * ∑ m ∈ T, (L / m) := by
      rw [hnat_eq]
      exact dvd_mul_right (p ^ k) L
    exact (Nat.dvd_add_left (dvd_mul_right (p ^ k) (∑ m ∈ T, (L / m)))).mp hsum_dvd
  exact hnot_dvd hdvd_L

/-- Straus observed that $A$ is closed under multiplication. -/
theorem erdos_292.variants.mul : ∀ m ∈ A, ∀ n ∈ A, m * n ∈ A := by
  intro m hmA n hnA
  rcases hmA with ⟨S₁, hsub₁, hm₁, hsum₁⟩
  rcases hnA with ⟨S₂, hsub₂, hn₂, hsum₂⟩
  have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp (hsub₁ hm₁)).1
  have hn_ge1 : 1 ≤ n := (Finset.mem_Icc.mp (hsub₂ hn₂)).1
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm_ge1
  set S : Finset ℕ := S₁.erase m ∪ S₂.image (m * ·)
  have hdisj : Disjoint (S₁.erase m) (S₂.image (m * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx_ne : x ≠ m := (Finset.mem_erase.mp hx1).1
    have hx_le : x ≤ m := (Finset.mem_Icc.mp (hsub₁ (Finset.mem_erase.mp hx1).2)).2
    have hx_lt : x < m := lt_of_le_of_ne hx_le hx_ne
    rcases Finset.mem_image.mp hx2 with ⟨b, hbS₂, hmb⟩
    have hb_ge1 : 1 ≤ b := (Finset.mem_Icc.mp (hsub₂ hbS₂)).1
    have hm_le : m ≤ m * b := by
      calc
        m = m * 1 := (mul_one m).symm
        _ ≤ m * b := Nat.mul_le_mul_left m hb_ge1
    rw [hmb] at hm_le
    exact not_lt_of_ge hm_le hx_lt
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · have hx_icc := Finset.mem_Icc.mp (hsub₁ (Finset.mem_erase.mp hx1).2)
      refine ⟨hx_icc.1, ?_⟩
      calc
        x ≤ m := hx_icc.2
        _ = m * 1 := (mul_one m).symm
        _ ≤ m * n := Nat.mul_le_mul_left m hn_ge1
    · rcases Finset.mem_image.mp hx2 with ⟨b, hbS₂, rfl⟩
      have hb_icc := Finset.mem_Icc.mp (hsub₂ hbS₂)
      exact ⟨Nat.mul_pos hm_pos (lt_of_lt_of_le Nat.zero_lt_one hb_icc.1),
        Nat.mul_le_mul_left m hb_icc.2⟩
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, hn₂, rfl⟩)
  · rw [Finset.sum_union hdisj]
    have hfirst : ∑ x ∈ S₁.erase m, (1 : ℚ) / x = 1 - (1 : ℚ) / m := by
      have h := Finset.add_sum_erase S₁ (fun x => (1 : ℚ) / x) hm₁
      rw [hsum₁] at h
      linarith
    have hinj : Function.Injective (fun b : ℕ => m * b) :=
      mul_right_injective₀ (Nat.ne_of_gt hm_pos)
    have hsecond : ∑ x ∈ S₂.image (m * ·), (1 : ℚ) / x = (1 : ℚ) / m := by
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
      calc
        ∑ b ∈ S₂, (1 : ℚ) / ((m * b : ℕ) : ℚ)
            = ∑ b ∈ S₂, ((1 : ℚ) / (m : ℚ)) * ((1 : ℚ) / (b : ℚ)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              push_cast
              ring
        _ = ((1 : ℚ) / (m : ℚ)) * ∑ b ∈ S₂, (1 : ℚ) / (b : ℚ) := (Finset.mul_sum _ _ _).symm
        _ = (1 : ℚ) / (m : ℚ) := by rw [hsum₂, mul_one]
    rw [hfirst, hsecond]
    ring

/-- van Doorn observed that if $n\in A$ (with $n>1$) then $2n\in A$ also. -/
theorem erdos_292.variants.two_mul : ∀ n ∈ A, 1 < n → 2 * n ∈ A := by
  intro n hnA hn_gt1
  rcases hnA with ⟨S, hsub, hnS, hsum⟩
  have h1_not_S : 1 ∉ S := one_not_mem_of_gt_one hn_gt1 hsub hnS hsum
  set S' : Finset ℕ := insert 2 (S.image (2 * ·))
  have h2_not_img : 2 ∉ S.image (2 * ·) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨b, hbS, hb2⟩
    have hb1 : b = 1 := by
      have h : 2 * b = 2 * 1 := by simpa using hb2
      exact mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ 0) h
    exact h1_not_S (hb1 ▸ hbS)
  refine ⟨S', ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact ⟨by norm_num, Nat.le_mul_of_pos_right 2 (lt_trans Nat.zero_lt_one hn_gt1)⟩
    · rcases Finset.mem_image.mp hx_img with ⟨b, hbS, rfl⟩
      have hb_icc := Finset.mem_Icc.mp (hsub hbS)
      exact ⟨Nat.mul_pos (by norm_num) (lt_of_lt_of_le Nat.zero_lt_one hb_icc.1),
        Nat.mul_le_mul_left 2 hb_icc.2⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, hnS, rfl⟩)
  · rw [Finset.sum_insert h2_not_img]
    have hinj : Function.Injective (fun b : ℕ => 2 * b) :=
      mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    have htail : ∑ b ∈ S, (1 : ℚ) / ((2 * b : ℕ) : ℚ) = (1 : ℚ) / 2 := by
      calc
        ∑ b ∈ S, (1 : ℚ) / ((2 * b : ℕ) : ℚ)
            = ∑ b ∈ S, ((1 : ℚ) / 2) * ((1 : ℚ) / (b : ℚ)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              push_cast
              ring
        _ = ((1 : ℚ) / 2) * ∑ b ∈ S, (1 : ℚ) / (b : ℚ) := (Finset.mul_sum _ _ _).symm
        _ = (1 : ℚ) / 2 := by rw [hsum, mul_one]
    rw [htail]
    norm_num

end Erdos292
