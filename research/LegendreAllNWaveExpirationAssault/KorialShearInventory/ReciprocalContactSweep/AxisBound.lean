import AxisStrands
import AxisTransfer
import AxisPair
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {D E : Finset ℕ} {L U P T R B p W : ℕ}

theorem arm_expected_upper (hd : QuadSupport D idQ) (hr : D ⊆ Icc 1 R)
    (he : QuadSupport E idQ) (hp : 0 < P) (hP : P ≤ T) (hT : T ≤ 2*P) :
    axisExpected D E L U P T ≤ ((U-L:ℕ):ℚ)/totalG E idQ *
       (1/totalG D idQ + R^2/(P:ℚ)) := by
  let C : ℚ := ((U-L:ℕ):ℚ)/totalG E idQ
  have hc : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (totalG_pos he).le
  have hp0 : (0:ℚ) < P := Nat.cast_pos.mpr hp
  have hh : ((T-P:ℕ):ℚ) ≤ P := Nat.cast_le.mpr
    (Nat.sub_le_iff_le_add.mpr (by linarith only [hT]))
  calc
    _ ≤ (∑ p ∈ Ioc P T, axisArm D p) * (C/P) := by
      rw [sum_mul]
      refine sum_le_sum fun p hi => mul_le_mul_of_nonneg_left ?_ (arm_nonneg D p)
      rw [div_right_comm]
      exact div_le_div_of_nonneg_left hc hp0 (Nat.cast_le.mpr (mem_Ioc.mp hi).1.le)
    _ ≤ ((P:ℚ)/totalG D idQ + R^2)*(C/P) :=
      mul_le_mul_of_nonneg_right ((arm_clip hd hr hP).trans
        (add_le_add (div_le_div_of_nonneg_right hh (totalG_pos hd).le) le_rfl)) (by positivity)
    _ = C * (1/totalG D idQ + R^2/(P:ℚ)) := by
      rw [← mul_div_assoc,mul_comm _ C,mul_div_assoc,add_div,div_right_comm (P:ℚ),
        div_self hp0.ne']

def axialContacts (W L U P T : ℕ) : ℚ :=
  ∑ p ∈ Ioc P T with p.Prime, ∑ u ∈ Ioc (L/p) (U/p) with u.Coprime W, (1:ℚ)

theorem axial_contacts_pay (hd : QuadSupport D idQ) (hr : D ⊆ Icc 1 R)
    (he : QuadSupport E idQ) (hw : ∀ e ∈ E, e ∣ W) (hp : R ≤ P) :
    axialContacts W L U P T ≤ axisPair D E L U P T := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset Nat.Prime (Ioc P T)) (fun p _ _ =>
      mul_nonneg (arm_nonneg D p) (sum_nonneg (fun u _ => arm_nonneg E u))))
  refine sum_le_sum fun p hi => ?_
  obtain ⟨hi,hpr⟩ := mem_filter.mp hi
  have hs : axisArm D p = 1 := by
    apply arm_clear hd
    intro d hdd h
    rcases (Nat.dvd_prime hpr).mp h with h|h
    · exact h
    · exact False.elim ((hp.trans_lt (mem_Ioc.mp hi).1).not_ge (h ▸ (mem_Icc.mp (hr hdd)).2))
  rw [hs,one_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun u => u.Coprime W) _) (fun u _ _ => arm_nonneg E u))
  refine sum_le_sum fun u hu => le_of_eq (arm_clear he ?_).symm
  intro d hdd h
  exact Nat.eq_one_of_dvd_one ((mem_filter.mp hu).2.gcd_eq_one ▸
    Nat.dvd_gcd h (hw d hdd) : d ∣ 1)

theorem axial_contacts_uniform {Y : ℕ} (hd : QuadSupport D idQ) (hr : D ⊆ Icc 1 R)
    (he : QuadSupport E idQ) (hs : E ⊆ Icc 1 Y) (hw : ∀ e ∈ E, e ∣ W)
    (hB : 2 ≤ B) (hp : R ≤ P) (hP : P ≤ T) (hT : T ≤ 2*P)
    (hl : L ≤ U) (hx : T^2 ≤ L) (hspace : 8*B^7*R^4*Y^2*U ≤ P^3) :
    axialContacts W L U P T ≤ ((U-L:ℕ):ℚ)/totalG E idQ *
      (1/totalG D idQ + R^2/(P:ℚ)) + R^2*Y^2*(74*(P:ℚ)/B) := by
  have hp0 : 0 < P := ((mem_Icc.mp (hr hd.unit)).2).trans hp
  refine (axial_contacts_pay hd hr he hw hp).trans ?_
  have h := (abs_le.mp (axis_pair_uniform hd hr he hs hB hP hT hl hx hspace)).2
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add
    (arm_expected_upper hd hr he hp0 hP hT) le_rfl)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
