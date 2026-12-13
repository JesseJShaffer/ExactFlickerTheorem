module

public import VaughanPrefixTransfer
public import VaughanOwnerHead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The supported initial mask has been added back. Only the divisor
interval strictly above D and through A remains on a nonunit cofactor. -/
theorem owner_interval_lift {z D A : ℕ} (hz : 1 < z) (hd : D ≤ A) :
    vaughanHigh z A + vaughanLow z D =
      -shadowDivisorWeight z.primeFactors (fun d => if D < d ∧ d ≤ A then 1 else 0) := by
  have h := vaughan_all_rank_transfer (show 0 < z by linarith) A
  rw [ite_eq_right hz.ne'] at h
  have hh : vaughanLow z A = vaughanLow z D +
      shadowDivisorWeight z.primeFactors (fun d => if D < d ∧ d ≤ A then 1 else 0) := by
    unfold vaughanLow shadowDivisorWeight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hD : (∏ p ∈ s, p) ≤ D
    · simp [hD, hD.trans hd, not_lt.mpr hD]
    · simp [hD, lt_of_not_ge hD]
  linarith only [hh,h]

/-- A net negative residual after the lift requires an owner no larger
than the square root of A. In particular no unit debit survives. -/
theorem owner_interval_above_square {z D A : ℕ} (hz : 1 < z) (hd : 1 ≤ D)
    (ha : D ≤ A) (hcut : A < z.minFac * z.minFac) :
    vaughanHigh z A + vaughanLow z D =
      ((z.primeFactors.filter (fun p => D < p ∧ p ≤ A)).card : ℚ) := by
  have h := vaughan_all_rank_transfer (show 0 < z by linarith) D
  rw [ite_eq_right hz.ne', vaughan_above_square_exact hz hd (ha.trans_lt hcut)] at h
  have hs : z.primeFactors.filter (· ≤ A) =
      z.primeFactors.filter (· ≤ D) ∪ z.primeFactors.filter (fun p => D < p ∧ p ≤ A) := by
    ext p
    by_cases hp : p ≤ D
    · simp [hp, hp.trans ha]
    · simp [hp, lt_of_not_ge hp]
  have hj : Disjoint (z.primeFactors.filter (· ≤ D))
      (z.primeFactors.filter (fun p => D < p ∧ p ≤ A)) := by
    refine Finset.disjoint_left.mpr fun p hs ht => ?_
    exact (Finset.mem_filter.mp ht).2.1.not_ge (Finset.mem_filter.mp hs).2
  rw [vaughan_above_square_exact hz (hd.trans ha) hcut, hs, Finset.card_union_of_disjoint hj,
    Nat.cast_add]
  linarith

theorem owner_interval_two_credits {p s z D A : ℕ} (hz : 1 < z) (hd : 1 ≤ D)
    (hp : p ∈ z.primeFactors) (hs : s ∈ z.primeFactors)
    (hpD : D < p) (hps : p < s) (hsA : s ≤ A)
    (hcut : A < z.minFac * z.minFac) :
    2 ≤ vaughanHigh z A + vaughanLow z D := by
  have hsub : ({p,s} : Finset ℕ) ⊆ z.primeFactors.filter (fun t => D < t ∧ t ≤ A) := by
    intro t h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_filter.mpr ⟨hp,hpD,hps.le.trans hsA⟩
    · rw [Finset.mem_singleton.mp h]
      exact Finset.mem_filter.mpr ⟨hs,hpD.trans hps,hsA⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hps.ne] at hcard
  rw [owner_interval_above_square hz hd ((hpD.trans hps).le.trans hsA) hcut]
  exact_mod_cast hcard

/-- Any product of the five original labels that fits the cap is at most
B. Here b is the largest label's exponent. Missing two of the B labels
costs at least twice 191/1000. -/
theorem exterior_fixed_axis_bound {B g P : ℚ}
    (hB : 929/1000 < B) (hg : 298/1000 < g) (hu : g ≤ 310/1000)
    (hcap : P ≤ 999/1000)
    (h : P ≤ B ∨ P ≤ B+g-2*(191/1000) ∨ B+g-225/1000 ≤ P) : P ≤ B := by
  rcases h with h | h | h
  · exact h
  · linarith
  · linarith

/-- An exterior long factor carrying both first-owner marks clears
the attached level even after the ordered mask consumes 72/1000. -/
theorem exterior_owner_axis_room {P g : ℚ}
    (hp : 993/1000 ≤ P) (hg : g ≤ 310/1000) :
    g + 72/1000 + 97/46000 ≤ -79023/23000 + 177/46*P - 1/1000 := by
  linarith

/-- When the 1/500 trial fails, the Bc and B times trial
placements give a smaller ceiling on z than the 1/25 trial. -/
theorem exterior_far_mark {B q c : ℚ}
    (hK : 501/500 ≤ B+q) (hBc : 999/1000 < B+c)
    (hmiss : 997/1000 + (B+1/500)/4 < B+q+1/500+c) :
    5983/5000 < B+q+c := by
  linarith

/-- Above the 3/125 head the competing singleton primes consume a
distinct part of z/p. Count the labels even for nonsquarefree z/p. -/
theorem owner_extra_label_cap {S : Finset ℕ} {N u : ℕ}
    (hu : u ^ 125 ≤ N ^ 96)
    (hprod : (∏ s ∈ S, s) ≤ u) (hlarge : ∀ s ∈ S, N ^ 3 < s ^ 125) :
    S.card ≤ 31 := by
  by_contra! h
  have hle : (N ^ 3 + 1) ^ S.card ≤ u ^ 125 := by
    rw [← Finset.prod_const]
    calc
      _ ≤ ∏ s ∈ S, s ^ 125 := Finset.prod_le_prod fun s hs => hlarge s hs
      _ = (∏ s ∈ S, s) ^ 125 := Finset.prod_pow S 125 id
      _ ≤ u ^ 125 := Nat.pow_le_pow_left hprod _
  have hh : (N ^ 3) ^ 32 < (N ^ 3 + 1) ^ 32 :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by norm_num)
  have h32 : 32 ≤ S.card := h
  have hfalse := hh.trans_le ((Nat.pow_le_pow_right (Nat.succ_pos _) h32).trans (hle.trans hu))
  rw [← pow_mul] at hfalse
  exact (lt_irrefl (N ^ 96)) hfalse

/-- Distribute at most one extra first-owner credit across all admissible
labels. Each of the competing labels is distinct from the first owner. -/
theorem owner_shared_credit {z D A p : ℕ} {S : Finset ℕ}
    (hz : 1 < z) (hd : 1 ≤ D) (hp : p ∈ z.primeFactors)
    (hpD : D < p) (hpA : p ≤ A) (hcut : A < z.minFac * z.minFac)
    (hsub : ∀ s ∈ S, s ∈ z.primeFactors ∧ p < s ∧ s ≤ A)
    (hcap : S.card ≤ 31) :
    32 * (S.card : ℚ) ≤ 31 * (vaughanHigh z A + vaughanLow z D) := by
  have hnot : p ∉ S := fun h => (lt_irrefl p) (hsub p h).2.1
  have hle : insert p S ⊆ z.primeFactors.filter (fun t => D < t ∧ t ≤ A) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact Finset.mem_filter.mpr ⟨hp,hpD,hpA⟩
    · obtain ⟨hm, hlt, ha⟩ := hsub t h
      exact Finset.mem_filter.mpr ⟨hm, hpD.trans hlt, ha⟩
  rw [owner_interval_above_square hz hd (hpD.le.trans hpA) hcut]
  have hh := Finset.card_le_card hle
  rw [Finset.card_insert_of_notMem hnot] at hh
  have hq : (S.card : ℚ) ≤ 31 := by exact_mod_cast hcap
  have hu : (S.card : ℚ) + 1 ≤
      ((z.primeFactors.filter (fun t => D < t ∧ t ≤ A)).card : ℚ) := by exact_mod_cast hh
  linarith only [hq, hu]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
