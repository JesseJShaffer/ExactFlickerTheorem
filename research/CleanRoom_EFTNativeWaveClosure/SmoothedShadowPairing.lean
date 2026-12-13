module

public import TriangularCarryBound

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The row's signed squarefree divisor read with an arbitrary weight
on the physical divisor label. -/
def shadowDivisorWeight (S : Finset ℕ) (F : ℕ → ℚ) : ℚ :=
  ∑ t ∈ S.powerset, (-1 : ℚ) ^ t.card * F (∏ s ∈ t, s)

/-- Pair the two copies of every divisor obtained by toggling a given
prime hit at the same physical address. -/
theorem shadow_divisor_weight_pivot {S : Finset ℕ} {p : ℕ}
    (hp : p ∈ S) (F : ℕ → ℚ) :
    shadowDivisorWeight S F =
      shadowDivisorWeight (S.erase p) (fun d => F d - F (p * d)) := by
  let T := S.erase p
  have hpT : p ∉ T := Finset.notMem_erase p S
  have hdisj : Disjoint T.powerset (T.powerset.image (insert p)) :=
    Finset.disjoint_left.mpr fun s hs hsi => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hsi
      exact hpT (Finset.mem_powerset.mp hs (Finset.mem_insert_self p t))
  have hinj : ∀ s ∈ (T.powerset : Set (Finset ℕ)), ∀ t ∈ (T.powerset : Set (Finset ℕ)),
      insert p s = insert p t → s = t := by
    intro s hs t ht h
    exact (Finset.erase_insert (fun hmem => hpT (Finset.mem_powerset.mp hs hmem))).symm.trans
      ((congrArg (fun R : Finset ℕ => R.erase p) h).trans
        (Finset.erase_insert fun hmem => hpT (Finset.mem_powerset.mp ht hmem)))
  unfold shadowDivisorWeight
  have hST : insert p T = S := Finset.insert_erase hp
  rw [show S.powerset = T.powerset ∪ T.powerset.image (insert p) by
    rw [← hST, Finset.powerset_insert], Finset.sum_union hdisj, Finset.sum_image hinj,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hps := fun h : p ∈ s => hpT (Finset.mem_powerset.mp hs h)
  rw [Finset.card_insert_of_notMem hps, Finset.prod_insert hps, pow_succ]
  ring

/-- Two separate prime labels give the mixed difference on the same
physical divisor coordinate. -/
theorem shadow_divisor_weight_two_pivots {S : Finset ℕ} {p q : ℕ}
    (hp : p ∈ S) (hq : q ∈ S) (hqp : q ≠ p) (F : ℕ → ℚ) :
    shadowDivisorWeight S F =
      shadowDivisorWeight ((S.erase p).erase q)
        (fun d => F d - F (p * d) - F (q * d) + F (p * q * d)) := by
  rw [shadow_divisor_weight_pivot hp F,
    shadow_divisor_weight_pivot (Finset.mem_erase.mpr ⟨hqp, hq⟩)]
  unfold shadowDivisorWeight
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_assoc]
  ring

/-- A pointwise bound for the pivot difference only needs the divisor
subsets that remain after removing the chosen prime label. -/
theorem shadow_divisor_weight_abs_le_pivot {S : Finset ℕ} {p : ℕ}
    (hp : p ∈ S) (F : ℕ → ℚ) :
    |shadowDivisorWeight S F| ≤
      ∑ t ∈ (S.erase p).powerset, |F (∏ s ∈ t, s) - F (p * ∏ s ∈ t, s)| := by
  rw [shadow_divisor_weight_pivot hp F, shadowDivisorWeight]
  calc
    _ ≤ ∑ t ∈ (S.erase p).powerset,
        |(-1 : ℚ) ^ t.card * (F (∏ s ∈ t, s) - F (p * ∏ s ∈ t, s))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem shadow_divisor_weight_single_hit (p : ℕ) (F : ℕ → ℚ) :
    shadowDivisorWeight {p} F = F 1 - F p := by
  rw [shadow_divisor_weight_pivot (Finset.mem_singleton_self p) F]
  simp [shadowDivisorWeight]

theorem shadow_divisor_weight_double_hit {p q : ℕ} (h : q ≠ p) (F : ℕ → ℚ) :
    shadowDivisorWeight {p, q} F = F 1 - F p - F q + F (p * q) := by
  rw [shadow_divisor_weight_pivot (Finset.mem_insert_self p {q}) F,
    Finset.erase_insert (by simpa using h.symm), shadow_divisor_weight_single_hit]
  simp only [mul_one]
  ring

/-- When the cutoff is above both singleton moduli, the two-hit
supply contribution has the sign that gives credit. -/
theorem shadow_supply_double_hit_nonneg {p q : ℕ} (h : q ≠ p) (F : ℕ → ℚ)
    (hunit : F 1 = 0) (hp : F p = 0) (hq : F q = 0) (hpq : 0 ≤ F (p * q)) :
    0 ≤ shadowDivisorWeight {p, q} F := by
  rw [shadow_divisor_weight_double_hit h F, hunit, hp, hq, sub_zero, sub_zero, zero_add]
  exact hpq

/-- A lower wall on the actual prime addresses bounds the number of
distinct proper-source labels, fully independently of a numeric scan. -/
theorem rough_shadow_support_card_lt {x Y j : ℕ} (hx : 0 < x)
    (hrough : ∀ p ∈ x.primeFactors, Y < p) (hwall : x < (Y + 1) ^ j) :
    x.primeFactors.card < j := by
  have hprod : (Y + 1) ^ x.primeFactors.card ≤ ∏ p ∈ x.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => hrough p hp
  have hle := hprod.trans (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))
  by_contra! hj
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (Nat.one_le_of_lt (Nat.succ_pos Y)) hj).trans hle)) hwall

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
