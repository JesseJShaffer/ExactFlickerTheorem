import SquareRayCount
import SquareRayCharges
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem crestChunk_add (c : ℕ → ℤ) (N J B R : ℕ) :
    crestChunk c N J (B+R) = crestChunk c N J B + crestChunk c N (J+B) R := by
  unfold crestChunk
  rw [sum_range_add]
  simp only [add_assoc]

theorem crestChunk_divide (c : ℕ → ℤ) (N J B L : ℕ) :
    crestChunk c N J (B*L) = ∑ i ∈ range L, crestChunk c N (J+B*i) B := by
  induction L with
  | zero => simp [crestChunk]
  | succ l ih => rw [Nat.mul_succ,crestChunk_add,ih,sum_range_succ]

theorem complete_chunks {N W A T C L : ℕ} {c : ℕ → ℤ}
    (hw : ∀ i, c (i+W) = c i) (hc : ∀ i, |c i| ≤ (C:ℤ))
    (hp : 0 < W) (ht : W ≤ T) (hn : 16*T^33 ≤ N)
    (ha : 0 < A) (hh : N ≤ T*A) (he : A+T^15*L ≤ N+1) :
    (T:ℤ)*|crestChunk c N A (T^15*L)| ≤ 28*(C:ℤ)*N^2 := by
  let B := T^15
  let S := slowBlocks N W (T^10) A B (T^2) T (range L)
  have ht' := hp.trans_le ht
  have hb : 0 < B := pow_pos ht' _
  have h0 : ∀ i ∈ range L, A+B*i+B ≤ N+1 := fun i hi => by
    have hy := Nat.add_le_add_left (Nat.mul_le_mul_left B (mem_range.mp hi)) A
    rw [Nat.mul_succ,←add_assoc] at hy
    exact hy.trans he
  have h1 : ∀ i ∈ range L, A+B*i ≤ N := fun i hi => by linarith [h0 i hi]
  have h2 : T^25 ≤ N := (Nat.pow_le_pow_right ht' (by norm_num : 25 ≤ 33)).trans (by linarith)
  have h3 : T^3*B*S.card ≤ 6*N := by
    simpa only [one_mul] using few_slow_blocks hp (by norm_num : 0 < 1)
      (by simpa using ht : 1^2*W ≤ T) h2 ha h1
  have hh' : T^2*B*S.card ≤ 6*N :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht'
      (by norm_num : 2 ≤ 3)))).trans h3
  have hb' : B*L ≤ N := by unfold B; linarith
  let E := 2*(C:ℤ)*B*N*T*T
  let F := 16*(C:ℤ)*B*N
  have hitem (i : ℕ) (hi : i ∈ range L) :
      (T:ℤ)*|crestChunk c N (A+B*i) B| ≤ F+(if i ∈ S then E else 0) := by
    have ha' := ha.trans_le (Nat.le_add_right A (B*i))
    have hh1 := hh.trans (Nat.mul_le_mul_left T (Nat.le_add_right A (B*i)))
    by_cases hs : i ∈ S
    · rw [ite_eq_left hs]
      apply (mul_le_mul_of_nonneg_left (short_crest_chunk hc ht' ha' hh1 (B := B))
        (Int.natCast_nonneg T)).trans
      unfold F E
      linarith only [show 0 ≤ (C:ℤ)*B*N by positivity]
    have he' := unexceptional_block (R := T^10) (T := T) (L := T^2) hp (by positivity) (by positivity)
      (by norm_num : 0 < 1) hi (by simpa only [one_mul] using hs) ha' (h1 i hi) hh1
    simp only [one_pow,one_mul,Nat.cast_one] at he'
    obtain ⟨m,hm,d,hd⟩ := he'
    rw [ite_eq_right hs,add_zero]
    exact_mod_cast fast_crest_chunk hw hc ht' ht hn ha' hh1 (h0 i hi) hm hd
  rw [crestChunk_divide]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Int.natCast_nonneg T)).trans
  rw [mul_sum]
  apply (sum_le_sum hitem).trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  have hc' : ((range L).filter (· ∈ S)).card ≤ S.card :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  have hS := Nat.mul_le_mul_left (T^2*B) hc'
  unfold F E
  exact_mod_cast (show L*(16*C*B*N)+((range L).filter (· ∈ S)).card*(2*C*B*N*T*T)
      ≤ 28*C*N^2 by
    linarith only [Nat.mul_le_mul_right (C*N) hb',Nat.mul_le_mul_right (C*N) (hS.trans hh')])

/-- An absolute signed bound on the entire band. W may grow with T. -/
theorem vertical_area_bound {N W A T C L : ℕ} {c : ℕ → ℤ}
    (hw : ∀ i, c (i+W) = c i) (hc : ∀ i, |c i| ≤ (C:ℤ))
    (hp : 0 < W) (ht : W ≤ T) (hn : 16*T^33 ≤ N)
    (ha : 0 < A) (hh : N ≤ T*A) (he : A+L ≤ N+1) :
    (T:ℤ)*|crestChunk c N A L| ≤ 30*(C:ℤ)*N^2 := by
  let B := T^15
  have ht' := hp.trans_le ht
  have hb : 0 < B := pow_pos ht' _
  have h1 := complete_chunks (L := L/B) hw hc hp ht hn ha hh
    ((Nat.add_le_add_left (Nat.mul_div_le L B) A).trans he)
  have hs := short_crest_chunk (B := L%B) hc ht'
    (ha.trans_le (Nat.le_add_right A (B*(L/B))))
    (hh.trans (Nat.mul_le_mul_left T (Nat.le_add_right _ _)))
  have he' : (L%B)*T*T ≤ N := by
    apply (Nat.mul_le_mul_right T (Nat.mul_le_mul_right T (Nat.mod_lt L hb).le)).trans
    rw [show B*T*T=T^17 by unfold B;ring]
    exact (Nat.pow_le_pow_right ht' (by norm_num : 17 ≤ 33)).trans (by linarith)
  conv_lhs => arg 2; arg 1; arg 4; rw [←Nat.div_add_mod L B]
  rw [crestChunk_add]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Int.natCast_nonneg T)).trans
  rw [mul_add]
  have hv : (T:ℤ)*(2*C*(L%B:ℕ)*N*T) ≤ 2*(C:ℤ)*N^2 := by
    exact_mod_cast (show T*(2*C*(L%B)*N*T) ≤ 2*C*N^2 by
      linarith only [Nat.mul_le_mul_right (C*N) he'])
  exact (add_le_add h1 (mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg T))).trans
    (by linarith only [hv])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
