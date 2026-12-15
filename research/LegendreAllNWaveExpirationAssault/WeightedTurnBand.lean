import CofactorTurnSchedule
import SquareRayCount
import PairedCofactorTurns
import PricedCrestTurns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem complete_paid_chunks {N W A T C L D P : ℕ} {c f : ℕ → ℤ} {u d : ℕ → ℕ}
    (hw : ∀ i, c (i+W) = c i) (hc : ∀ i, |c i| ≤ (C:ℤ)) (hf : ∀ p, |f p| ≤ (P:ℤ))
    (hp : 0 < W) (hd : 0 < D) (ht : D^2*W ≤ T) (hn : 16*T^33 ≤ N)
    (ha : 0 < A) (hh : N ≤ T*A) (he : A+T^15*L ≤ N+1)
    (hr : ∀ i ∈ clippedTurns N A L T W D, rayTurn N T W D (A+T^15*i) (u i) (d i)) :
    (T:ℤ)*|paidChunk c f N A (T^15*L) -
      turnRead c f N A (T^15) (clippedTurns N A L T W D) u d| ≤ 40*(C:ℤ)*P*N^2 := by
  let B := T^15
  let S := slowBlocks N W (T^10) A B (D*T^2) T (range L)
  have ht' := (Nat.mul_pos (pow_pos hd 2) hp).trans_le ht
  have hb : 0 < B := pow_pos ht' _
  have h0 : ∀ i ∈ range L, A+B*i+B ≤ N+1 := fun i hi => by
    have hy := Nat.add_le_add_left (Nat.mul_le_mul_left B (mem_range.mp hi)) A
    rw [Nat.mul_succ,←add_assoc] at hy
    exact hy.trans he
  have h1 : ∀ i ∈ range L, A+B*i ≤ N := fun i hi => by linarith [h0 i hi]
  have h2 : T^25 ≤ N := (Nat.pow_le_pow_right ht' (by norm_num : 25 ≤ 33)).trans (by linarith)
  have h3 : T^3*B*S.card ≤ 6*N := by
    exact few_slow_blocks hp hd ht h2 ha h1
  have hh' : T^2*B*S.card ≤ 6*N :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht'
      (by norm_num : 2 ≤ 3)))).trans h3
  have hb' : B*L ≤ N := by unfold B; linarith
  let E := 2*(C:ℤ)*P*B*N*T*T
  let F := 28*(C:ℤ)*P*B*N
  have hitem (i : ℕ) (hi : i ∈ range L) :
      (T:ℤ)*|paidChunk c f N (A+B*i) B -
        (if i ∈ S then 0 else turnRow c f N (A+B*i) B (u i) (d i))| ≤
        F+(if i ∈ S then E else 0) := by
    have ha' := ha.trans_le (Nat.le_add_right A (B*i))
    have hh1 := hh.trans (Nat.mul_le_mul_left T (Nat.le_add_right A (B*i)))
    by_cases hs : i ∈ S
    · rw [ite_eq_left hs,ite_eq_left hs,sub_zero]
      apply (mul_le_mul_of_nonneg_left (short_paid_chunk hc hf ht' ha' hh1 (B := B))
        (Int.natCast_nonneg T)).trans
      unfold F E
      linarith only [show 0 ≤ (C:ℤ)*P*B*N by positivity]
    rw [ite_eq_right hs,ite_eq_right hs,add_zero]
    exact_mod_cast paid_fast_chunk (hr i (mem_sdiff.mpr ⟨hi,hs⟩)) hw hc hf ht' hn
      ha' hh1 (h0 i hi)
  rw [paidChunk_divide,sum_clipped_turns,←sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Int.natCast_nonneg T)).trans
  rw [mul_sum]
  apply (sum_le_sum hitem).trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  have hc' : ((range L).filter (· ∈ S)).card ≤ S.card :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  have hS := Nat.mul_le_mul_left (T^2*B) hc'
  unfold F E
  exact_mod_cast (show L*(28*C*P*B*N)+((range L).filter (· ∈ S)).card*(2*C*P*B*N*T*T)
      ≤ 40*C*P*N^2 by
    linarith only [Nat.mul_le_mul_right (C*P*N) hb',Nat.mul_le_mul_right (C*P*N) (hS.trans hh')])


theorem weighted_turn_band {N W A T C L D P : ℕ} {c f : ℕ → ℤ} {u d : ℕ → ℕ}
    (hw : ∀ i, c (i+W) = c i) (hc : ∀ i, |c i| ≤ (C:ℤ)) (hf : ∀ p, |f p| ≤ (P:ℤ))
    (hp : 0 < W) (hd : 0 < D) (ht : D^2*W ≤ T) (hn : 16*T^33 ≤ N)
    (ha : 0 < A) (hh : N ≤ T*A) (he : A+L ≤ N+1)
    (hr : ∀ i ∈ clippedTurns N A (L/T^15) T W D, rayTurn N T W D (A+T^15*i) (u i) (d i)) :
    (T:ℤ)*|paidChunk c f N A L -
      turnRead c f N A (T^15) (clippedTurns N A (L/T^15) T W D) u d| ≤ 42*(C:ℤ)*P*N^2 := by
  let B := T^15
  have ht' := (Nat.mul_pos (pow_pos hd 2) hp).trans_le ht
  have hb : 0 < B := pow_pos ht' _
  have h1 := complete_paid_chunks (L := L/B) hw hc hf hp hd ht hn ha hh
    ((Nat.add_le_add_left (Nat.mul_div_le L B) A).trans he) hr
  have hs := short_paid_chunk (B := L%B) hc hf ht'
    (ha.trans_le (Nat.le_add_right A (B*(L/B))))
    (hh.trans (Nat.mul_le_mul_left T (Nat.le_add_right _ _)))
  have he' : (L%B)*T*T ≤ N := by
    apply (Nat.mul_le_mul_right T (Nat.mul_le_mul_right T (Nat.mod_lt L hb).le)).trans
    rw [show B*T*T=T^17 by unfold B;ring]
    exact (Nat.pow_le_pow_right ht' (by norm_num : 17 ≤ 33)).trans (by linarith)
  conv_lhs => arg 2; arg 1; arg 1; arg 5; rw [←Nat.div_add_mod L B]
  rw [paidChunk_add,add_sub_right_comm]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Int.natCast_nonneg T)).trans
  rw [mul_add]
  have hv : (T:ℤ)*(2*C*P*(L%B:ℕ)*N*T) ≤ 2*(C:ℤ)*P*N^2 := by
    exact_mod_cast (show T*(2*C*P*(L%B)*N*T) ≤ 2*C*P*N^2 by
      linarith only [Nat.mul_le_mul_right (C*P*N) he'])
  exact (add_le_add h1 (mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg T))).trans
    (by linarith only [hv])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
