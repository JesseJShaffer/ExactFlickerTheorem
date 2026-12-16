import Topologies.ModularTopologies
import Goldbach.Research.PairedContinuation.OMCReciprocalCutlineAndRamanujanFoldEngine
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Topologies.ModularTopologies CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.OMCReciprocalCutlineAndRamanujanFoldEngine
variable {N U d w e p q : ℕ}

/-- Rebase the full quotient and remainder at a displaced product U = dw + e. -/
theorem rebase_at_factor (hw : 0 < w) (he : U = d*w + e) (a : ℕ) :
    qrRebase a w (qrEncode U a) = (d+e/w, e%w) := by
  rw [qrRebase,qrDecode_qrEncode,he,qrEncode,add_comm (d*w) e,
    Nat.add_mul_div_right _ _ hw,Nat.add_mul_mod_self_right,add_comm (e/w) d]

/-- The remainder may span multiple whole quotients when d exceeds the root. -/
theorem quotient_return_full (hw : 0 < U/d) :
    qrRebase d (U/d) (qrEncode U d) = (d + U%d/(U/d), U%d%(U/d)) ∧
    (d*d ≤ U → qrRebase d (U/d) (qrEncode U d) = (d,U%d)) := by
  refine ⟨rebase_at_factor hw (Nat.div_add_mod U d).symm d,fun hs => ?_⟩
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at hw
  obtain ⟨h,k⟩ := sqrt_quotient_reciprocity U d hd hs
  rw [qrRebase,qrDecode_qrEncode,qrEncode,h,k]

def shearMate (N p q : ℕ) := oddClip ((N*N+2*N)/(p*q))

theorem mate_address (N p q : ℕ) :
    mixedAddress N p q = p*q*shearMate N p q := by
  rw [mixedAddress,shearMate,Nat.div_div_eq_div_mul,mul_comm q p]

theorem mate_data (hx : p*q*w ∈ shellSet N) (ho : Odd (p*q*w))
    (hd : N < p*q) (hq : q ≤ N) :
    0 < w ∧ w ≤ N ∧ N < p*w ∧ shearMate N p q = w ∧ shearMate N p w = q := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have hw : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hl)
  have hwN : w ≤ N := by
    apply le_of_not_gt
    intro he
    have h := (Nat.mul_le_mul hd he).trans hu
    linarith only [h]
  have he : N < p*w := by
    apply lt_of_not_ge
    intro ht
    exact hl.not_ge ((mul_right_comm p q w).le.trans (Nat.mul_le_mul ht hq))
  refine ⟨hw,hwN,he,?_,?_⟩
  · exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_of_lt hd)
      (long_column_address hx ho hd (dvd_mul_right _ _))
  apply Nat.eq_of_mul_eq_mul_left (Nat.one_le_of_lt he)
  exact (long_column_address hx ho he ((mul_right_comm p q w).symm ▸
    dvd_mul_right (p*w) q)).trans (mul_right_comm p q w)

/-- The common displacement e gives two reciprocal endpoint digits, each zero or one. -/
theorem mate_carries (hx : p*q*w ∈ shellSet N) (ho : Odd (p*q*w))
    (hd : N < p*q) (hq : q ≤ N) :
    let U := N*N+2*N
    let e := U-p*q*w
    qrRebase (p*q) w (qrEncode U (p*q)) = (p*q+e/w,e%w) ∧
    qrRebase (p*q) (p*w) (qrEncode U (p*q)) = (q+e/(p*w),e%(p*w)) ∧
    e/(p*w) ≤ 1 ∧ e/(p*q) ≤ 1 := by
  intro U e
  obtain ⟨hw,_,hv,_,_⟩ := mate_data hx ho hd hq
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have he : U = p*q*w+e := (Nat.add_sub_of_le hu).symm
  have hq' : U = q*(p*w)+e := by rw [he]; ring
  have hlt : e < 2*N := by unfold U at he; linarith only [hl,he]
  refine ⟨rebase_at_factor hw he _,rebase_at_factor (Nat.one_le_of_lt hv) hq' _,?_,?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.one_le_of_lt hv)).mpr
      (hlt.trans_le (Nat.mul_le_mul_left _ hv.le)))
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.one_le_of_lt hd)).mpr
    (hlt.trans_le (Nat.mul_le_mul_left _ hd.le)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
