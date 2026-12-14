module

public import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.FlickerSawtoothCycleIdentity
public import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.MobiusFiberExtractionAndQuarticCutoff
public import RiemannHypothesis.Research.DirectRHJointHead.DirectRHJointHeadCapstone
public import RiemannHypothesis.Research.DirectRHJointHead.JointHeadReassociation
public import RiemannHypothesis.Research.DirectRHJointHead.SquarefreeMobiusM2Shift
public import RiemannHypothesis.Research.BlockGroupedAbel2.BlockGroupedAbel2
public import RiemannHypothesis.Research.BlockGroupedAbel2.DirectRHBlockGroupedCapstone
public import RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
public import RiemannHypothesis.Research.DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
public import Operations.ReciprocityRules.ComplexReciprocalRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHMabsFiberSawtooth

@[expose] public noncomputable section
open Finset DirectRHJointHead DirectRHBlockGroupedAbel2 RiemannHypothesis.Research
open DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
open Operations.ReciprocityRules.ComplexReciprocalRules

variable {B Q q₀ : ℕ} {cut : Fin (B+1) → ℕ}

theorem three_tier_nonvanishing_hierarchy (a : ℂ) (r : ℝ) :
    1 - (‖a‖ + r) ≤ (1 + a).re - r ∧ (1 + a).re - r ≤ ‖1 + a‖ - r := by
  refine ⟨?_,sub_le_sub (abs_le.mp (Complex.abs_re_le_norm (1+a))).2 le_rfl⟩
  rw [Complex.add_re,Complex.one_re]
  linarith [(abs_le.mp (Complex.abs_re_le_norm a)).1]

theorem mabs_strictly_beats_mre (a : ℂ) (r : ℝ)
    (h : (1+a).im ≠ 0 ∨ (1+a).re < 0) :
    (1+a).re - r < ‖1+a‖ - r := by
  suffices (1+a).re < ‖1+a‖ by linarith
  rcases h with h|h
  · refine lt_of_le_of_ne (abs_le.mp (Complex.abs_re_le_norm (1+a))).2 ?_
    intro he
    have hs := Complex.sq_norm (1+a)
    rw [← he, Complex.normSq_apply] at hs
    nlinarith [sq_pos_of_ne_zero h]
  · exact h.trans_le (norm_nonneg _)

theorem absorb_packet_mabs (I : Finset ℕ) (c p w : ℕ → ℂ) (Q : ℕ)
    (Z target : ℂ) {l r : ℕ} (hl : 2 ≤ l) (hr : l ≤ r) (rest : ℝ) :
    ‖1 + jointHead I c p w Q l Z target‖ -
      (‖packet p (defectG I c w) Q l r‖ + rest) ≤
    ‖1 + jointHead I c p w Q r Z target‖ - rest := by
  rw [jointHead_advance I c p w Q Z target hl hr,← add_assoc]
  let u := 1 + jointHead I c p w Q l Z target
  let v := packet p (defectG I c w) Q l r
  have h : ‖u‖ ≤ ‖u+v‖ + ‖v‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (u+v) v
  change ‖u‖ - (‖v‖ + rest) ≤ ‖u+v‖ - rest
  linarith

/-- The full complex head controls the product norm at every cut, even at a single knot. -/
theorem mabs_jointHead_lower (I : Finset ℕ) (c p w : ℕ → ℂ) (Z target : ℂ)
    (hc : TailPartition cut q₀ Q) :
    ‖1 + jointHead I c p w Q q₀ Z target‖ -
      packetTailNorm p (abelDefectBlock I c w) Q cut ≤ ‖Z*target‖ := by
  let v := ∑ b : Fin B, packet p (defectG I c w) Q (cut b.castSucc) (cut b.succ)
  have hv : ‖v‖ ≤ packetTailNorm p (abelDefectBlock I c w) Q cut := norm_sum_le _ _
  have he : 1 + jointHead I c p w Q q₀ Z target = Z*target - v := by
    have hc' : Z*target - 1 = jointHead I c p w Q q₀ Z target + v :=
      jointHead_conservation I c p w Z target hc
    rw [← sub_eq_iff_eq_add.mpr hc']
    ring
  rw [he,sub_le_iff_le_add]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hv)

theorem mabs_jointHead_receiver (I : Finset ℕ) (c p w : ℕ → ℂ) (Z target : ℂ)
    (hc : TailPartition cut q₀ Q)
    (h : packetTailNorm p (abelDefectBlock I c w) Q cut <
      ‖1 + jointHead I c p w Q q₀ Z target‖) :
    0 < ‖Z * target‖ ∧ target ≠ 0 := by
  have ht := (sub_pos.mpr h).trans_le (mabs_jointHead_lower I c p w Z target hc)
  exact ⟨ht,fun hz => (norm_pos_iff.mp ht) (by rw [hz,mul_zero])⟩

theorem disk_ratio_mabs_receiver (I : Finset ℕ) (c w : ℕ → ℂ) (s Z : ℂ)
    (hs : 1/2 < s.re) (hc : TailPartition cut q₀ Q)
    (h : packetTailNorm (phase148 s) (abelDefectBlock I c w) Q cut <
      ‖1 + jointHead I c (phase148 s) w Q q₀ Z (riemannZeta s / riemannZeta (2*s))‖) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 := by
  have hn : s ≠ 0 := fun e => by rw [e,Complex.zero_re] at hs; norm_num at hs
  have ht := (mabs_jointHead_receiver I c (phase148 s) w Z _ hc h).2
  exact ⟨(mobiusUnitInversion_criticalLine_iff_unitCircle hn).2.2.2.mp hs,
    fun e => ht (by rw [e,zero_div])⟩

theorem phase148_fiber_two_three_split (s : ℂ) (hQ : 9 ≤ Q) :
    let f := fun q : ℕ => (q:ℂ)^(-s)
    harmonicPartial (phase148 s) Q =
      harmonicPartial f Q - (2:ℂ)^(-(2*s)) * harmonicPartial f (Q/4) -
        (3:ℂ)^(-(2*s)) * harmonicPartial f (Q/9) +
        ∑ m ∈ Icc 5 Q.sqrt, m2Term f Q m := by
  let f := fun q : ℕ => (q:ℂ)^(-s)
  have hp (m : ℕ) : f (m^2) = (m:ℂ)^(-(2*s)) := by
    dsimp only [f]
    rw [sq,Nat.cast_mul,Complex.natCast_mul_cpow,← sq,← Complex.cpow_nat_mul]
    norm_num
  have h2 : f 4 = (2:ℂ)^(-(2*s)) := by simpa using hp 2
  have h3 : f 9 = (3:ℂ)^(-(2*s)) := by simpa using hp 3
  have h := sqFree_fiber_peel_two_three f (by simp [f])
    (fun a b _ _ => by dsimp only [f]; rw [Nat.cast_mul,Complex.natCast_mul_cpow]) hQ
  rw [h2,h3] at h
  exact h

/-- Weighting a window by the shifted phase recovers the precise harmonic
coefficient above, plus both signed endpoint digits. -/
theorem phase148_sawtooth_window (s : ℂ) (Q : ℕ) {L U : ℕ} (h : L ≤ U) :
    (∑ d ∈ Icc 1 Q, phase148 (s-1) d * ((∑ x ∈ Ioc L U, divPulseQ d x : ℚ) : ℂ)) =
      ((U-L : ℕ):ℂ) * harmonicPartial (phase148 s) Q +
        ∑ d ∈ Icc 1 Q, phase148 (s-1) d * ((sawQ d L - sawQ d U : ℚ):ℂ) := by
  rw [harmonicPartial,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_Icc.mp hd).1
  have hn : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd')
  have hstep : phase148 (s-1) d = phase148 s d * (d:ℂ) := by
    simp only [phase148,sqFreeWeight,zsmul_eq_mul,show -(s-1) = -s+1 by ring,
      Complex.cpow_add _ _ hn,Complex.cpow_one,mul_assoc]
  rw [flicker_sawtooth_window_telescope hd' h,Rat.cast_add,mul_add,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_natCast,hstep]
  field_simp

end
end ExactFlickerTheorem.Research.DirectRHMabsFiberSawtooth
