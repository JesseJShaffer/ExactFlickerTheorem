import Goldbach.Research.LegendreContactSweep.ShearAbel

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

variable {a b : ℚ} {h K : ℕ}

theorem shift_ends (v : ℕ → ℚ) (hv : ∀ i, |v i| ≤ 1) (h K : ℕ) :
    |(∑ i ∈ range (K+h), v i) - ∑ i ∈ range K, v i| ≤ h ∧
    |(∑ i ∈ range (K+h), v i) - ∑ i ∈ range K, v (i+h)| ≤ h := by
  have bound (m : ℕ) : |∑ i ∈ range h, v (m+i)| ≤ h := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => hv _).trans ?_)
    simp
  constructor
  · rw [sum_range_add,add_sub_cancel_left]
    exact bound K
  · rw [Nat.add_comm K h,sum_range_add,show ∑ i ∈ range K, v (i+h) =
        ∑ i ∈ range K, v (h+i) by exact sum_congr rfl fun i _ => by rw [add_comm i]]
    rw [add_sub_cancel_right]
    simpa using bound 0

theorem shift_squeeze (v A : ℕ → ℚ) (C : ℚ) (hv : ∀ i, |v i| ≤ 1)
    (hA : |∑ i ∈ range K, A i| ≤ C)
    (hs : (∀ i < K, v i ≤ A i+b ∧ A i ≤ v (i+h)+b) ∨
          (∀ i < K, A i ≤ v i+b ∧ v (i+h) ≤ A i+b)) :
    |∑ i ∈ range (K+h), v i| ≤ (K:ℚ)*b+h+C := by
  obtain ⟨hl,hu⟩ := shift_ends v hv h K
  rw [abs_le] at hl hu hA ⊢
  have sum_aux (f g : ℕ → ℚ) (hfg : ∀ i < K, f i ≤ g i+b) :
      ∑ i ∈ range K, f i ≤ (∑ i ∈ range K, g i) + (K:ℚ)*b := by
    have ht := sum_le_sum (s := range K) (fun i hi => hfg i (mem_range.mp hi))
    rwa [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at ht
  rcases hs with h1|h2
  · have hx := sum_aux v A (fun i hi => (h1 i hi).1)
    have hy := sum_aux A (fun i => v (i+h)) (fun i hi => (h1 i hi).2)
    constructor <;> linarith only [hl,hu,hA,hx,hy]
  · have hx := sum_aux A v (fun i hi => (h2 i hi).1)
    have hy := sum_aux (fun i => v (i+h)) A (fun i hi => (h2 i hi).2)
    constructor <;> linarith only [hl,hu,hA,hx,hy]

def gapWindow (δ : ℕ → ℚ) (K : ℕ) (a b : ℚ) : Prop :=
  (∀ i < K, a ≤ δ i ∧ δ i ≤ b) ∨
  (∀ i < K, -b ≤ δ i ∧ δ i ≤ -a)

theorem gap_abel (F δ : ℕ → ℚ) (h : ℕ) (hf : ∀ i, 0 ≤ F i ∧ F i ≤ 1/4)
    (ha : 0 < a) (hm : Monotone δ) (hs : gapWindow δ K a b) :
    |∑ i ∈ range K, (F (i+h)-F i)*(δ i)⁻¹| ≤ h*a⁻¹/4 := by
  by_cases hK : K=0
  · rw [hK,range_zero,sum_empty,abs_zero]
    positivity
  let g := fun i : ℕ => (δ (min i (K-1)))⁻¹
  have hl : ∀ i, min i (K-1) < K := fun i =>
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hK) Nat.one_pos)
  have he : ∑ i ∈ range K, (F (i+h)-F i)*(δ i)⁻¹ =
      ∑ i ∈ range K, (F (i+h)-F i)*g i := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    simp only [g,min_eq_left (Nat.le_sub_one_of_lt hi')]
  rw [he]
  have ho (i : ℕ) : δ (min i (K-1)) ≤ δ (min (i+1) (K-1)) :=
    hm (min_le_min (Nat.le_succ _) le_rfl)
  apply shift_abel F g h hf
  · intro i _
    unfold g
    rw [abs_inv,← one_div,← one_div a]
    refine one_div_le_one_div_of_le ha ?_
    rcases hs with hs|hs
    · exact (hs _ (hl _)).1.trans (le_abs_self _)
    · exact le_trans (neg_le_neg_iff.mp (by simpa using (hs _ (hl i)).2 :
        - -δ (min i (K-1)) ≤ -a)) (neg_le_abs _)
  · intro i _
    rcases hs with hs|hs
    · simpa only [one_div] using one_div_le_one_div_of_le (ha.trans_le (hs _ (hl i)).1) (ho i)
    · have hn : 0 < -δ (min (i+1) (K-1)) := by linarith only [ha,(hs _ (hl (i+1))).2]
      have hh := one_div_le_one_div_of_le hn (neg_le_neg (ho i))
      simp only [one_div,inv_neg,neg_le_neg_iff] at hh
      exact hh
  · rcases hs with hs|hs
    · exact Or.inl ⟨inv_nonneg.mpr (ha.le.trans (hs _ (hl _)).1),
        inv_nonneg.mpr (ha.le.trans (hs _ (hl _)).1)⟩
    · have hh (i : ℕ) : g i ≤ 0 :=
        inv_nonpos.mpr ((hs _ (hl i)).2.trans (neg_nonpos.mpr ha.le))
      exact Or.inr ⟨hh _,hh _⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
