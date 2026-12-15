import PricedCrestTurns
import WeightedQuotientWindow
import ChargedColumns
import ColumnSupport
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem paid_rows_ext {c f g : ℕ → ℤ} {N A L : ℕ}
    (ha : 0 < A) (he : A+L ≤ N+1)
    (h : ∀ j p, A ≤ j → j < A+L → N < p →
      N*N < p*j → p*j ≤ N*N+2*N → f p = g p) :
    paidChunk c f N A L = paidChunk c g N A L := by
  refine sum_congr rfl fun i hi => congrArg ((c (A+i+1)-c (A+i)) * ·) ?_
  have hi' := mem_range.mp hi
  have hj : 0 < A+i := by linarith
  unfold paidRim paidArea
  refine sum_congr rfl fun s hs => sum_congr rfl fun p hp => ?_
  have hs' := mem_range.mp hs
  have hh : N*N+s+(2*N-N/3) ≤ N*N+2*N := by
    linarith [Nat.sub_add_cancel (show N/3 ≤ 2*N by linarith [Nat.div_le_self N 3])]
  exact h _ _ (by linarith) (by linarith)
    (label_lower (label_capture hj (by linarith) (by linarith) hh hp))
    ((Nat.le_add_right _ s).trans_lt ((Nat.div_lt_iff_lt_mul hj).mp (mem_Ioc.mp hp).1))
    (((Nat.le_div_iff_mul_le hj).mp (mem_Ioc.mp hp).2).trans hh)

def highLabel (f : ℕ → ℤ) (z p : ℕ) := if z ≤ p then f p else 0

theorem high_band_parts {c f : ℕ → ℤ} {N A L z : ℕ}
    (ha : 0 < A) (he : A+L ≤ N+1) (hz : 0 < z) :
    ∃ B R, B ≤ L ∧ R ≤ 2 ∧ paidChunk c (highLabel f z) N A L =
      paidChunk c f N A B + paidChunk c (highLabel f z) N (A+B) R := by
  let k := N*N/z
  let B := min L (k+1-A)
  let R := min (L-B) 2
  have hb : B ≤ L := min_le_left .. 
  have hr : R ≤ L-B := min_le_left ..
  have hv : B+R ≤ L := by linarith [Nat.sub_add_cancel hb]
  have h0 : paidChunk c (highLabel f z) N A B = paidChunk c f N A B := by
    refine paid_rows_ext ha (by linarith) fun j p hj hl _ hp _ => ?_
    have h1 : j ≤ k := by
      have h2 : B ≤ k+1-A := min_le_right ..
      have h3 : A ≤ k+1 := by
        by_contra! h4
        rw [Nat.sub_eq_zero_of_le h4.le] at h2
        linarith
      linarith [Nat.sub_add_cancel h3]
    have h4 := (Nat.le_div_iff_mul_le hz).mp h1
    rw [highLabel,ite_eq_left (le_of_not_gt (fun he' =>
      hp.not_ge ((Nat.mul_le_mul_right j he'.le).trans (by linarith only [h4]))))]
  have h1 : paidChunk c (highLabel f z) N (A+B+R) (L-(B+R)) = 0 := by
    trans paidChunk c (fun _ => 0) N (A+B+R) (L-(B+R))
    · refine paid_rows_ext (by linarith) (by linarith [Nat.sub_add_cancel hv])
        fun j p hj hl hp _ ht => ?_
      have he' : B+R < L := by linarith [Nat.sub_add_cancel hv]
      have h2 : B=k+1-A := min_eq_right (le_of_not_gt fun ho =>
        (show B < L by linarith).ne (min_eq_left ho.le))
      have h3 : R=2 := min_eq_right (le_of_not_gt fun ho => by
        have hr' : R=L-B := min_eq_left ho.le
        linarith [Nat.sub_add_cancel hb])
      have h4 : k+1+2 ≤ j := by
        rcases le_total (k+1) A with ho|ho
        · linarith
        linarith [Nat.sub_add_cancel ho]
      have hf : N*N < (k+1)*z := (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self k)
      rw [highLabel,ite_eq_right]
      intro h
      have hh := Nat.mul_le_mul_right (k+1) h
      have hi := Nat.mul_le_mul_left p h4
      linarith only [ht,hf,hh,hi,hp]
    simp [paidChunk,paidRim,paidArea]
  refine ⟨B,R,hb,min_le_right ..,?_⟩
  have hh := paidChunk_add c (highLabel f z) N A (B+R) (L-(B+R))
  rw [Nat.add_sub_of_le hv,paidChunk_add,h0] at hh
  rw [hh,←add_assoc A B,h1,add_zero]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
