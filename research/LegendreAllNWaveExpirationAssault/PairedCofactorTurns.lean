import PricedCrestTurns
import SquareRayOffset
import SquareRayWidth
import SquareRayCharges
import WeightedQuotientWindow
import ShiftedCrestBudget
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def rayTurn (N T W D J u d : ℕ) : Prop :=
  (∃ m, u = W*m+1) ∧ u ≤ 2*T^13 ∧ D ∣ d ∧ 0 < d ∧ d ≤ 3*T^15 ∧
  T^2*(u*(N*N)) ≤ T^2*(d*(J*J))+J*J ∧ T^2*(d*(J*J)) ≤ T^2*(u*(N*N))+J*J

theorem ray_turn_exists {N T W D J : ℕ} (ht : 0 < T) (hl : D^2*W ≤ T)
    (hj : 0 < J) (hj' : J ≤ N) (hh : N ≤ T*J)
    {m : ℕ} (hm : m ≤ D^2*(T^10*T^2)) {v : ℤ}
    (he : ((T^2:ℕ):ℚ)*|((W:ℚ)*m+1)*squareSlope N J-D*v| < 1) :
    ∃ u d, rayTurn N T W D J u d := by
  let u := W*m+1
  have hu : u ≤ 2*T^13 := by
    unfold u
    linarith only [Nat.mul_le_mul_left W hm,Nat.mul_le_mul_right (T^10*T^2) hl,
      show 1 ≤ T^13 from pow_pos ht _]
  obtain ⟨d,hd,hp,hb,ha,hc⟩ := turn_cleared (v := (D:ℤ)*v) hj hj' hh
    (Nat.succ_pos _) hu (by push_cast at he ⊢;exact he)
  exact ⟨u,d,⟨m,rfl⟩,hu,by exact_mod_cast (show (D:ℤ) ∣ d from ⟨v,hd⟩),hp,hb,ha,hc⟩

theorem window_return {N J T W D u d P : ℕ} {f : ℕ → ℤ}
    (hr : rayTurn N T W D J u d) (hf : ∀ p, |f p| ≤ (P:ℤ))
    (ht : 0 < T) (hn : 16*T^33 ≤ N) (hj : 0 < J)
    (hh : N ≤ T*J) (hk : J+T^15 ≤ N+1) :
    ∀ i < T^15, |paidRim f N (J+i)-paidRim (fun p => f (p+d)) N (J+i+u)| ≤
      2*(P:ℤ)*turnCost N T := by
  obtain ⟨_,hu,_,_,hv,ha,hb⟩ := hr
  intro i hi
  have hj' := Nat.le_add_right J i
  have hj0 := hj.trans_le hj'
  have hs : J+i ≤ N := by linarith
  have hc := square_turn_cost ht hn hh hj' (by linarith) hs hu hv
  have ht' : N/3/(J+i) ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ hj0
    exact ((Nat.div_mul_le_self _ _).trans (Nat.div_le_self N 3)).trans
      (hh.trans (Nat.mul_le_mul_left T hj'))
  have hm := Nat.sub_add_cancel (show N/3 ≤ 2*N by linarith [Nat.mul_div_le N 3])
  unfold paidRim
  apply (paid_area_transfer (u := u) (D := turnSlack N T) (d := d) hf hj0
    (fun x hx hy => turn_covers ht hj' hs hc ha hb hx (by linarith))).trans
  unfold turnCost
  exact_mod_cast (show 4*P*turnSlack N T*(N/3/(J+i)+1) ≤ 2*P*(2*turnSlack N T*(T+1)) by
    linarith only [Nat.mul_le_mul_left (P*turnSlack N T) ht'])

theorem paid_fast_chunk {N J T W D u d C P : ℕ} {c f : ℕ → ℤ}
    (hr : rayTurn N T W D J u d)
    (hw : ∀ i, c (i+W) = c i) (hc : ∀ i, |c i| ≤ (C:ℤ)) (hf : ∀ p, |f p| ≤ (P:ℤ))
    (ht : 0 < T) (hn : 16*T^33 ≤ N)
    (hj : 0 < J) (hh : N ≤ T*J) (hk : J+T^15 ≤ N+1) :
    (T:ℤ)*|paidChunk c f N J (T^15) - turnRow c f N J (T^15) u d| ≤
      28*(C:ℤ)*P*T^15*N := by
  have hd := window_return hr hf ht hn hj hh hk
  obtain ⟨⟨m,hm⟩,hu,_⟩ := hr
  have hh' : |paidChunk c f N J (T^15) - turnRow c f N J (T^15) u d| ≤
      (C:ℤ)*(↑(T^15:ℕ)*(2*P*turnCost N T)+2*u*(P*(N*T))) := by
    unfold paidChunk turnRow
    simp_rw [paidRim_sub,add_assoc J]
    apply paired_crest_transport (W := W) (m := m) (c := fun i => c (J+i))
      (F := fun i => paidRim f N (J+i)) (G := fun i => paidRim (fun p => f (p+d)) N (J+(i+u)))
      _ hm (fun i => hc _) _ _
    · intro i; rw [←add_assoc,hw]
    · intro i
      exact paidRim_abs hf (hj.trans_le (Nat.le_add_right J i)) ht
        (hh.trans (Nat.mul_le_mul_left T (Nat.le_add_right _ _)))
    · intro i hi
      rw [←add_assoc]
      exact hd i hi
  have hn' : T^2 ≤ N := (Nat.pow_le_pow_right ht (by norm_num : 2 ≤ 33)).trans
    (by linarith)
  have hb : T*(T^15*(2*turnCost N T)+2*u*(N*T)) ≤ 28*T^15*N := by
    linarith only [Nat.mul_le_mul_left (T^15) (turnCost_bound ht hn'),
      Nat.mul_le_mul_right (T^2*N) hu]
  apply (mul_le_mul_of_nonneg_left hh' (Int.natCast_nonneg T)).trans
  exact_mod_cast (show T*(C*(T^15*(2*P*turnCost N T)+2*u*(P*(N*T)))) ≤ 28*C*P*T^15*N by
    linarith only [Nat.mul_le_mul_left (C*P) hb])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
