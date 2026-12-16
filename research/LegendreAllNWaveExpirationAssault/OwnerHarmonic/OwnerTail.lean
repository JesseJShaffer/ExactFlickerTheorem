import OwnerPacket
import LagScale
import HeightRungs
import HeightInterior
import SparseRungs

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b p x y k P L M a d j : ℕ}

theorem live_cut_fit (hn : 1<N) (hs : heightStart N) (hsq : heightRoot N^7 ≤ N.sqrt) :
    let b := heightRoot N^7
    let P := heightCut N (heightSpan N)
    2^heightSpan N ≤ b ∧ N < (b+1)^3 ∧ b ≤ P ∧ P ≤ N := by
  intro b P
  have he : 2^heightSpan N ≤ b :=
    ((Nat.pow_le_pow_right Nat.two_pos (show heightSpan N ≤ 2^sparseIndex N from
      Nat.div_le_self ..)).trans (Nat.pow_le_pow_left (by norm_num : 2≤4) _)).trans
        (height_fit hn hs).2.1
  have h2 : (2:ℕ)^19 ≤ heightRoot N ^ 2 := by
    rw [heightRoot,←pow_mul]
    apply Nat.pow_le_pow_right Nat.two_pos
    have hi : 10 ≤ Nat.log 2 N / 19 :=
      (Nat.le_div_iff_mul_le (by norm_num)).mpr
        ((by norm_num : 10*19 ≤ 40000000000000).trans hs)
    linarith only [hi]
  have hu : N < b^3 := by
    apply (height_root_rung hn).2.trans_le
    rw [mul_pow,show b^3 = heightRoot N^2 * heightRoot N^19 by unfold b; ring]
    exact Nat.mul_le_mul_right _ h2
  have hv : b ≤ N/2^heightSpan N := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    exact (Nat.mul_le_mul_left _ he).trans (Nat.le_sqrt.mp hsq)
  have ht : N/2^heightSpan N < N := by
    refine Nat.div_lt_self (by linarith) (one_lt_pow₀ (by norm_num) ?_)
    have hw := lag_width hn hs
    linarith
  exact ⟨he,hu.trans_le (Nat.pow_le_pow_left (Nat.le_succ _) _),Nat.le_succ_of_le hv,ht⟩

theorem sleeve_paid (hn : 1<N) (hs : heightStart N) (hsq : heightRoot N^7 ≤ N.sqrt)
    (hm : N ≤ 256000*2^sparseIndex N*M) :
    sleeve N (heightRoot N^7) (heightCut N (heightSpan N)) (lagStop N)*655360 ≤ M := by
  let P := heightCut N (heightSpan N)
  let L := lagStop N
  let g := 2^sparseIndex N
  have hb := (live_cut_fit hn hs hsq).1
  have hr : N/(heightRoot N^7) ≤ P := (Nat.div_le_div_left hb (by positivity)).trans
    (Nat.le_succ _)
  have hl : 11 ≤ L := by
    refine (show 11≤(2:ℕ)^4 by norm_num).trans (Nat.pow_le_pow_right Nat.two_pos ?_)
    rw [Nat.le_div_iff_mul_le Nat.two_pos]
    linarith only [lag_width hn hs,Nat.zero_le (sparseIndex N)]
  have ht : sleeve N (heightRoot N^7) P L ≤ 3*L*P := by
    unfold sleeve
    linarith only [Nat.mul_le_mul_right P hl,hr]
  obtain ⟨h0,h1⟩ := lag_width_budget hn hs
  have hp : P*2^heightSpan N ≤ 2*N := by
    unfold P heightCut
    linarith only [Nat.div_mul_le_self N (2^heightSpan N),h1]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L*g*2^40 by unfold L g lagStop; positivity)
  calc
    _ ≤ 3*L*655360*(P*(L*g*2^40)) := by
      rw [show 3*L*655360*(P*(L*g*2^40))=3*L*P*655360*(L*g*2^40) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
    _ ≤ 3*L*655360*(P*2^heightSpan N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h0)
    _ ≤ 3*L*655360*(2*(256000*g*M)) :=
      Nat.mul_le_mul_left _ (hp.trans (Nat.mul_le_mul_left _ hm))
    _ ≤ M*(L*g*2^40) := by linarith only [Nat.zero_le (L*g*M)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
