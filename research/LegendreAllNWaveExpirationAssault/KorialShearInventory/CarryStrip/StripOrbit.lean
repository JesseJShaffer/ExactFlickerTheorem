import StripCore
import MateOrder
import MateParity
import ReciprocalCarry
import MixedShearCells
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N M b p q : ℕ}

theorem strip_label {l r : ℕ} (hl : 1 ≤ l) (hp : p ∈ stripKeys l r M) :
    M*(l+1) ≤ p := by
  have h : l+1 ≤ 2*l := by linarith only [hl]
  exact (Nat.mul_le_mul_left M h).trans ((by ring : M*(2*l) = 2*M*l).le.trans
    (mem_Ioc.mp (mem_filter.mp hp).1).1.le)

theorem strip_product (h2 : 2 ≤ b) (hb : N < (b+1)^3) (hm : 2 ≤ M)
    (hp : p ∈ stripKeys b (gridRoot N) M) (hq : gridRoot N < q) :
    M*N < p*q := by
  have hd : M*(b+1) ≤ p := strip_label (le_trans (by norm_num) h2) hp
  exact (Nat.mul_lt_mul_of_pos_left (paired_cube_cut hb) (by positivity : 0 < M)).trans_le
    ((mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul hd hq))

/-- An occupied mixed shear gives a short ordinary quotient. Returning through a
    large digit works even for a composite, with the lower label held fixed. -/
theorem strip_mate (h2 : 2 ≤ b) (hb : N < (b+1)^3) (hm : 2 ≤ M)
    (hp : p ∈ stripKeys b (gridRoot N) M) (hq : q ∈ shearRow N b p) :
    let a := shearMate N p q
    let U := N*N+2*N
    M*N < p*q ∧ U/(p*q) = a ∧ M*a < N+2 ∧
    (gridRoot N < a → U/(p*a) = q) := by
  intro a U
  have hd := strip_product h2 hb hm hp (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hp' := strip_subset (le_trans (by norm_num) hm) _ _ hp
  obtain ⟨hx,_,ha,_⟩ := mate_cell h2 hb hp' hq
  change p*q*a ∈ headRows N b at hx
  have he : 2*(b+1) ≤ p := (Nat.mul_le_mul_right _ hm).trans
    (strip_label (le_trans (by norm_num) h2) hp)
  refine ⟨hd,(beyond_carry_strip h2 hb he hp' hq).2,?_,?_⟩
  · refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le N)
    have hl := (mem_Ioc.mp (mem_filter.mp hx).1).2
    change p*q*a ≤ N*N+2*N at hl
    linarith only [hl,Nat.mul_lt_mul_of_pos_right hd (show 0 < a from ha)]
  intro h
  apply raw_factor_of_long (p:=p) (q:=a) (w:=q)
  · rw [mul_right_comm]
    exact (mem_filter.mp hx).1
  exact (Nat.mul_le_mul_right _ hm).trans (strip_product h2 hb hm hp h).le

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
