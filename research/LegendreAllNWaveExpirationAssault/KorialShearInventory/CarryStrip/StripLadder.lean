import StripCounts
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b k R S U j : ℕ}

theorem gap_cut (h : R ≤ S) (t : S ≤ U) :
    gapPrimes R U = gapPrimes R S ∪ gapPrimes S U ∧ Disjoint (gapPrimes R S) (gapPrimes S U) := by
  constructor
  · ext p
    simp only [gapPrimes,mem_filter,mem_union,mem_Ioc]
    constructor
    · rintro ⟨⟨a,d⟩,hp⟩
      rcases le_or_gt p S with e|e
      · exact Or.inl ⟨⟨a,e⟩,hp⟩
      exact Or.inr ⟨⟨e,d⟩,hp⟩
    rintro (⟨⟨a,d⟩,hp⟩|⟨⟨a,d⟩,hp⟩)
    · exact ⟨⟨a,d.trans t⟩,hp⟩
    exact ⟨⟨h.trans_lt a,d⟩,hp⟩
  refine disjoint_left.mpr fun p hp hq => ?_
  exact (mem_Ioc.mp (mem_filter.mp hq).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hp).1).2

theorem strip_octave (hk : 14 ≤ k) (hb : 2^k ≤ b)
    (hr : (2^k)^2 ≤ R) (hu : 2*R*(2^k)^2 ≤ N) :
    (k+2)^2 * stripBill N b R (2*R) ≤ 21*N := by
  have h (p) (hp : p ∈ gapPrimes R (2*R)) :
      (k+2)*R*(strikeOn (headRows N b) p).card ≤ 7*N := by
    obtain ⟨hl,he⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl.le)).trans
      (strip_column hk hb (mem_filter.mp hp).2.pos ((Nat.mul_le_mul_right _ he).trans hu))
  have he := sum_le_sum h
  rw [←mul_sum,sum_const,smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (show 0 < R by exact lt_of_lt_of_le (by positivity) hr)
  unfold stripBill
  linarith only [Nat.mul_le_mul_left (k+2) he,Nat.mul_le_mul_right N (strip_keys hk hr)]

theorem strip_ladder (hk : 14 ≤ k) (hb : 2^k ≤ b)
    (hr : (2^k)^2 ≤ R) (hu : 2^j*R*(2^k)^2 ≤ N) :
    (k+2)^2 * stripBill N b R (2^j*R) ≤ 21*j*N := by
  induction j with
  | zero => simp [stripBill,gapPrimes]
  | succ j ih =>
    have h : R ≤ 2^j*R := Nat.le_mul_of_pos_left _ (by positivity)
    have h' : 2^j*R ≤ 2*(2^j*R) := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ' 2 j,mul_assoc 2 (2^j) R] at hu ⊢
    have hs := ih ((Nat.mul_le_mul_right _ h').trans hu)
    have ht := strip_octave hk hb (hr.trans h) hu
    obtain ⟨hc,hd⟩ := gap_cut h h'
    unfold stripBill at hs ht ⊢
    rw [hc,sum_union hd]
    linarith only [hs,ht]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
