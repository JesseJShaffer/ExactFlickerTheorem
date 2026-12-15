import ChargedColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def columnLabels (N : ℕ) :=
  (range N).biUnion (fun i => markedColumn (N*N) (2*N) (i+1))

theorem label_lower {N p : ℕ} (h : p ∈ columnLabels N) : N < p := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp h
  have ht := (Nat.div_lt_iff_lt_mul (Nat.succ_pos i)).mp (mem_Ioc.mp hp).1
  exact lt_of_not_ge fun h' => ht.not_ge (Nat.mul_le_mul h' (mem_range.mp hi))

theorem label_capture {N x H j : ℕ} (hj : 0 < j) (hu : j ≤ N)
    (hl : N*N ≤ x) (hh : x+H ≤ N*N+2*N) :
    markedColumn x H j ⊆ columnLabels N := by
  intro p hp
  refine mem_biUnion.mpr ⟨j-1,mem_range.mpr (by
    linarith [Nat.sub_add_cancel hj]),?_⟩
  rw [Nat.sub_add_cancel hj]
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hp
  exact mem_Ioc.mpr ⟨(Nat.div_le_div_right hl).trans_lt ha,hb.trans
    (Nat.div_le_div_right hh)⟩

theorem octave_charge (H k : ℕ) :
    (∑ i ∈ range (2^k), H/(i+1)) ≤ (k+1)*H := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.succ_mul]
    refine Nat.add_le_add ih ?_
    refine le_trans (b := ∑ _i ∈ range (2^k), H/2^k) (sum_le_sum (fun i _ =>
      Nat.div_le_div_left (show 2^k ≤ 2^k+i+1 by linarith) (by positivity))) ?_
    rw [sum_const,card_range,smul_eq_mul]
    exact Nat.mul_div_le _ _

theorem marked_count {j : ℕ} (hj : 0 < j) (x H : ℕ) :
    (markedColumn x H j).card ≤ H/j+1 := by
  rw [markedColumn,Nat.card_Ioc,Nat.add_div hj,add_assoc,Nat.add_sub_cancel_left]
  exact Nat.add_le_add_left (by split <;> norm_num) _

theorem label_budget (N : ℕ) :
    (columnLabels N).card ≤ (2*Nat.log 2 N+5)*N := by
  have he := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  apply (card_biUnion_le).trans
  refine le_trans (sum_le_sum (fun i _ => marked_count (Nat.succ_pos i) (N*N) (2*N))) ?_
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  have hb : (∑ i ∈ range N, 2*N/(i+1)) ≤ (Nat.log 2 N+1+1)*(2*N) :=
    le_trans (sum_le_sum_of_subset_of_nonneg (range_mono he.le) fun _ _ _ => Nat.zero_le _)
      (octave_charge _ _)
  linarith only [hb]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
