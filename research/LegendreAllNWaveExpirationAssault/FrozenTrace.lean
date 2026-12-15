import CofactorPrefix
import OrderedPayments
import ExteriorGrid
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

/-- Physical origin Z runs from zero. The prime bank and cofactor cut stay fixed. -/
def frozenTrace (N K Z : ℕ) : ℤ :=
  ∑ p ∈ oldExterior N, (crest30 (max 5 (min K (Z/p))) - 1)

theorem trace_nonpos (N K Z : ℕ) : frozenTrace N K Z ≤ 0 := by
  apply sum_nonpos
  intro p _
  rcases crest_values (max 5 (min K (Z/p))) with h|h <;> simp [h]

theorem trace_start (N K : ℕ) : frozenTrace N K 0 = 0 := by
  unfold frozenTrace
  norm_num [crest30]

theorem clipped_crest (K t : ℕ) :
    crest30 (min K t) = ∑ i ∈ range t, if i < K then markStep i else 0 := by
  induction t with
  | zero => norm_num [crest30]
  | succ t ih =>
    rw [sum_range_succ,← ih]
    rcases lt_or_ge t K with h|h
    · rw [ite_eq_left h,min_eq_right h.le,min_eq_right h,markStep]
      ring
    · rw [ite_eq_right (not_lt.mpr h),min_eq_left h,min_eq_left (h.trans (Nat.le_succ _)),add_zero]

theorem trace_shell {N K : ℕ} (hn : 10 ≤ N) (hk : 5 ≤ K) :
    frozenTrace N K (shellTop N) - frozenTrace N K (N*N) = signedPrefix N K := by
  rw [frozenTrace,frozenTrace,signedPrefix,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨_,hy,hp'⟩ := exterior_source hp
  have ht := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mp hy
  rw [shell_top_eval] at ht
  have hl : 5 ≤ N*N/p := (Nat.le_div_iff_mul_le hp'.pos).mpr
    (by nlinarith only [ht,Nat.mul_le_mul_right N hn])
  have hu : N*N/p ≤ shellTop N/p := Nat.div_le_div_right (by rw [shell_top_eval]; simp)
  rw [max_eq_right (le_min hk hl),max_eq_right (le_min hk (hl.trans hu)),
      sub_sub_sub_cancel_right,clipped_crest,clipped_crest,cofactorCells,sum_Ico_eq_sub _ hu]

theorem trace_source_step {p K : ℕ} (x : ℕ) :
    (crest30 (max 5 (min K ((x+1)/p))) - 1) - (crest30 (max 5 (min K (x/p))) - 1) =
    if p ∣ x+1 ∧ 5 ≤ x/p ∧ x/p < K then markStep (x/p) else 0 := by
  rw [sub_sub_sub_cancel_right,Nat.succ_div]
  by_cases hd : p ∣ x+1
  · rw [ite_eq_left hd]
    rcases lt_or_ge (x/p) 5 with he|he
    · have h : min K (x/p+1) ≤ 5 := (min_le_right _ _).trans he
      rw [max_eq_left h,max_eq_left ((min_le_right K (x/p)).trans he.le),
          ite_eq_right (fun ht => he.not_ge ht.2.1),sub_self]
    rcases lt_or_ge (x/p) K with hs|hs
    · rw [min_eq_right hs,min_eq_right hs.le,max_eq_right he,
          max_eq_right (he.trans (Nat.le_succ _)),ite_eq_left ⟨hd,he,hs⟩]
      rfl
    · rw [min_eq_left hs,min_eq_left (hs.trans (Nat.le_succ _)),
          ite_eq_right (fun ht => hs.not_gt ht.2.2),sub_self]
  · simp [hd]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
