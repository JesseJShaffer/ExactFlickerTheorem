import WeightedQuotientWindow
import ShiftedCrestBudget
import ChargedColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def paidRim (f : ℕ → ℤ) (N j : ℕ) := paidArea f (N*N) (2*N-N/3) (N/3) j

def paidChunk (c f : ℕ → ℤ) (N J B : ℕ) :=
  ∑ i ∈ range B, (c (J+i+1)-c (J+i))*paidRim f N (J+i)

def turnRow (c f : ℕ → ℤ) (N J B u d : ℕ) :=
  ∑ i ∈ range B, c (J+i+u)*paidRim (fun p => f (p+d)-f p) N (J+i+u)

theorem paidRim_abs {f : ℕ → ℤ} {P N j T : ℕ} (hf : ∀ p, |f p| ≤ (P:ℤ))
    (hj : 0 < j) (ht : 0 < T) (hh : N ≤ T*j) :
    |paidRim f N j| ≤ (P:ℤ)*(N*T) := by
  have h := rimArea_bound hj ht hh
  rw [rimArea,Int.abs_natCast,←marked_area hj] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg P))
  rw [Nat.cast_sum,mul_sum]
  unfold paidRim paidArea
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun s _ => ?_
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using
    (sum_le_sum (s := markedColumn (N*N+s) (2*N-N/3) j) (fun p _ => hf p))

theorem paidRim_sub (f g : ℕ → ℤ) (N j : ℕ) :
    paidRim (fun p => f p - g p) N j = paidRim f N j - paidRim g N j := by
  simp only [paidRim,paidArea,sum_sub_distrib]

theorem paidChunk_add (c f : ℕ → ℤ) (N J B R : ℕ) :
    paidChunk c f N J (B+R) = paidChunk c f N J B + paidChunk c f N (J+B) R := by
  unfold paidChunk
  rw [sum_range_add]
  simp only [add_assoc]

theorem paidChunk_divide (c f : ℕ → ℤ) (N J B L : ℕ) :
    paidChunk c f N J (B*L) = ∑ i ∈ range L, paidChunk c f N (J+B*i) B := by
  induction L with
  | zero => simp [paidChunk]
  | succ l ih => rw [Nat.mul_succ,paidChunk_add,ih,sum_range_succ]

theorem short_paid_chunk {N J B T C P : ℕ} {c f : ℕ → ℤ}
    (hc : ∀ i, |c i| ≤ (C:ℤ)) (hf : ∀ p, |f p| ≤ (P:ℤ))
    (ht : 0 < T) (hj : 0 < J) (hh : N ≤ T*J) :
    |paidChunk c f N J B| ≤ (2*C*P*B*N*T:ℤ) := by
  unfold paidChunk
  apply (abs_sum_le_sum_abs _ _).trans
  have he : (∑ _ ∈ range B, 2*(C:ℤ)*(P*(N*T))) = 2*C*P*B*N*T := by
    rw [sum_const,card_range,nsmul_eq_mul]; ring
  rw [←he]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  have hi := Nat.le_add_right J i
  have hv := (abs_sub _ _).trans (add_le_add (hc (J+i+1)) (hc (J+i)))
  exact mul_le_mul (by linarith only [hv]) (paidRim_abs hf (hj.trans_le hi) ht
    (hh.trans (Nat.mul_le_mul_left T hi))) (abs_nonneg _) (by positivity)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
