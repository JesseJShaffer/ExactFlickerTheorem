import SquareRayOffset
import SquareRayWidth
import PairedAreaTransport
import ShiftedCrestBudget
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def turnCost (N T : ℕ) := 2*turnSlack N T*(T+1)

theorem turnCost_bound {N T : ℕ} (ht : 0 < T) (hn : T^2 ≤ N) :
    T*turnCost N T ≤ 12*N := by
  have he : T^2*turnSlack N T ≤ 3*N := by
    rw [turnSlack]
    linarith only [hn,Nat.mul_div_le (2*N) (T^2)]
  unfold turnCost
  linarith only [he,Nat.mul_le_mul_left (T*turnSlack N T) ht]

theorem rimArea_return {N T J u : ℕ} {d : ℤ} (ht : 0 < T) (hn : 16*T^33 ≤ N)
    (hj : 0 < J) (hu : 0 < u) (hu' : u ≤ 2*T^13) (hh : N ≤ T*J)
    (hk : J+T^15 ≤ N+1)
    (he : (T:ℚ)^2*|(u:ℚ)*squareSlope N J-d| < 1) :
    ∀ i < T^15, |rimArea N (J+i)-rimArea N (J+i+u)| ≤ (turnCost N T:ℤ) := by
  obtain ⟨v,_,_,hv,ha,hb⟩ := turn_cleared hj (by
    linarith only [hk,show 1 ≤ T^15 from pow_pos ht _]) hh hu hu' he
  intro i hi
  have hj' := Nat.le_add_right J i
  have hj0 := hj.trans_le hj'
  have hs : J+i ≤ N := by linarith
  have hc := square_turn_cost ht hn hh hj' (by linarith) hs hu' hv
  have ht' : N/3/(J+i) ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ hj0
    exact ((Nat.div_mul_le_self _ _).trans (Nat.div_le_self N 3)).trans
      (hh.trans (Nat.mul_le_mul_left T hj'))
  have hm := Nat.sub_add_cancel (show N/3 ≤ 2*N by linarith [Nat.mul_div_le N 3])
  unfold rimArea
  apply (paired_area (u := u) (D := turnSlack N T) (d := v) hj0
    (fun x hx hy => turn_covers ht hj' hs hc ha hb hx (by linarith))).trans
  unfold turnCost
  exact_mod_cast Nat.mul_le_mul_left (2*turnSlack N T) (Nat.add_le_add_right ht' 1)

def crestChunk (c : ℕ → ℤ) (N J B : ℕ) :=
  ∑ i ∈ range B, (c (J+i+1)-c (J+i))*rimArea N (J+i)

theorem short_crest_chunk {N J B T C : ℕ} {c : ℕ → ℤ}
    (hc : ∀ i, |c i| ≤ (C:ℤ)) (ht : 0 < T) (hj : 0 < J) (hh : N ≤ T*J) :
    |crestChunk c N J B| ≤ (2*C*B*N*T:ℤ) := by
  unfold crestChunk
  apply (abs_sum_le_sum_abs _ _).trans
  have he : (∑ _ ∈ range B, 2*(C:ℤ)*(N*T)) = 2*C*B*N*T := by
    rw [sum_const,card_range,nsmul_eq_mul]; ring
  rw [←he]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  have hi := Nat.le_add_right J i
  have hv := (abs_sub _ _).trans (add_le_add (hc (J+i+1)) (hc (J+i)))
  exact mul_le_mul (by linarith only [hv]) (rimArea_bound (hj.trans_le hi) ht
    (hh.trans (Nat.mul_le_mul_left T hi))) (abs_nonneg _) (by positivity)

theorem fast_crest_chunk {N J T C W : ℕ} {c : ℕ → ℤ}
    (hw : ∀ i, c (i+W) = c i) (hc : ∀ i, |c i| ≤ (C:ℤ))
    (ht : 0 < T) (hW : W ≤ T) (hn : 16*T^33 ≤ N)
    (hj : 0 < J) (hh : N ≤ T*J) (hk : J+T^15 ≤ N+1)
    {m : ℕ} (hm : m ≤ T^10*T^2) {d : ℤ}
    (he : (T:ℚ)^2*|((W:ℚ)*m+1)*squareSlope N J-d| < 1) :
    (T:ℤ)*|crestChunk c N J (T^15)| ≤ 16*(C:ℤ)*T^15*N := by
  let u := W*m+1
  have hu : u ≤ 2*T^13 := by
    unfold u
    linarith only [Nat.mul_le_mul hW hm,show 1 ≤ T^13 from pow_pos ht _]
  have hd := rimArea_return ht hn hj (Nat.succ_pos _) hu hh hk
    (by push_cast; exact he : (T:ℚ)^2*|((W*m+1:ℕ):ℚ)*squareSlope N J-d| < 1)
  have hh' : |crestChunk c N J (T^15)| ≤
      (C:ℤ)*(↑(T^15:ℕ)*turnCost N T+2*u*(N*T)) := by
    apply paired_crest_shift (W := W) (m := m) (c := fun i => c (J+i))
      (F := fun i => rimArea N (J+i)) _ rfl (fun i => hc _) _ _
    · intro i; rw [←add_assoc,hw]
    · intro i
      exact rimArea_bound (hj.trans_le (Nat.le_add_right J i)) ht
        (hh.trans (Nat.mul_le_mul_left T (Nat.le_add_right _ _)))
    · intro i hi
      rw [←add_assoc]
      exact hd i hi
  have hn' : T^2 ≤ N := (Nat.pow_le_pow_right ht (by norm_num : 2 ≤ 33)).trans
    (by linarith)
  have hb' : T*(T^15*turnCost N T+2*u*(N*T)) ≤ 16*T^15*N := by
    linarith only [Nat.mul_le_mul_left (T^15) (turnCost_bound ht hn'),
      Nat.mul_le_mul_right (T^2*N) hu]
  apply (mul_le_mul_of_nonneg_left hh' (Int.natCast_nonneg T)).trans
  exact_mod_cast (show T*(C*(T^15*turnCost N T+2*u*(N*T))) ≤ 16*C*T^15*N by
    linarith only [Nat.mul_le_mul_left C hb'])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
