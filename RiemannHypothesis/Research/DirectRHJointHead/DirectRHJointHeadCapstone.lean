module

public import RiemannHypothesis.Research.DirectRHJointHead.JointHeadReassociation
public import RiemannHypothesis.Research.DirectRHJointHead.SquarefreeMobiusM2Shift
public import RiemannHypothesis.Research.BlockGroupedAbel2.BlockGroupedAbel2
public import RiemannHypothesis.Research.BlockGroupedAbel2.DirectRHBlockGroupedCapstone
public import RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
public import RiemannHypothesis.Research.DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
public import Operations.ReciprocityRules.ComplexReciprocalRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHJointHead

@[expose] public noncomputable section
open Finset DirectRHBlockGroupedAbel2 RiemannHypothesis.Research
open DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
open Operations.ReciprocityRules.ComplexReciprocalRules

variable {B Q q₀ : ℕ} {cut : Fin (B+1) → ℕ}

def packetTailNorm (p G : ℕ → ℂ) (Q : ℕ) (cut : Fin (B+1) → ℕ) :=
  ∑ b : Fin B, ‖packet p G Q (cut b.castSucc) (cut b.succ)‖

theorem jointHead_packet_ball (I : Finset ℕ) (c p w : ℕ → ℂ) (Z target : ℂ)
    (hc : TailPartition cut q₀ Q)
    (h : ‖jointHead I c p w Q q₀ Z target‖ +
      packetTailNorm p (abelDefectBlock I c w) Q cut < 1) :
    ‖Z*target - 1‖ < 1 ∧ 0 < (Z*target).re ∧ target ≠ 0 := by
  have ht : ‖Z*target - 1‖ < 1 := by
    rw [jointHead_conservation I c p w Z target hc]
    exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))).trans_lt h
  exact ⟨ht, eulerBall_re_pos_nonvanishing_weld.1 Z target ht⟩

theorem jointHead_at_two (I : Finset ℕ) (c p w : ℕ → ℂ) (Q : ℕ) (Z target : ℂ) :
    jointHead I c p w Q 2 Z target =
      headP p Q * abelDefectBlock I c w 2 + totalSaddle I c p w Q Z target := by
  simp only [jointHead,Ico_self,sum_empty,add_zero]
  rfl

theorem jointHead_le_grouped (I : Finset ℕ) (c p w : ℕ → ℂ) (Q : ℕ)
    (cut : Fin (B+1) → ℕ) (Z target : ℂ) :
    ‖jointHead I c p w Q 2 Z target‖ + packetTailNorm p (abelDefectBlock I c w) Q cut ≤
      groupedNorm p (abelDefectBlock I c w) Q cut + ‖totalSaddle I c p w Q Z target‖ := by
  rw [jointHead_at_two,groupedNorm,add_right_comm]
  exact add_le_add (norm_add_le _ _) le_rfl

theorem strict_cancellation (u v : ℂ)
    (h : u.re*v.re + u.im*v.im < ‖u‖*‖v‖) : ‖u+v‖ < ‖u‖+‖v‖ := by
  have hs : ‖u+v‖^2 < (‖u‖+‖v‖)^2 := by
    rw [add_sq, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) hs

/-- Strict unless the two vectors attain equality in the triangle inequality. -/
theorem jointHead_lt_grouped (I : Finset ℕ) (c p w : ℕ → ℂ) (Q : ℕ)
    (cut : Fin (B+1) → ℕ) (Z target : ℂ)
    (h : let u := headP p Q * abelDefectBlock I c w 2
         let v := totalSaddle I c p w Q Z target
         u.re*v.re + u.im*v.im < ‖u‖*‖v‖) :
    ‖jointHead I c p w Q 2 Z target‖ + packetTailNorm p (abelDefectBlock I c w) Q cut <
      groupedNorm p (abelDefectBlock I c w) Q cut + ‖totalSaddle I c p w Q Z target‖ := by
  rw [jointHead_at_two,groupedNorm,add_right_comm]
  exact add_lt_add_left (strict_cancellation _ _ h) _

/-- Moving a complete packet into the head cannot increase the bound. -/
theorem absorb_packet_le (I : Finset ℕ) (c p w : ℕ → ℂ) (Q : ℕ)
    (Z target : ℂ) {l r : ℕ} (hl : 2 ≤ l) (hr : l ≤ r) (rest : ℝ) :
    ‖jointHead I c p w Q r Z target‖ + rest ≤
      ‖jointHead I c p w Q l Z target‖ +
      (‖packet p (abelDefectBlock I c w) Q l r‖ + rest) := by
  rw [jointHead_advance I c p w Q Z target hl hr, ← add_assoc]
  exact add_le_add (norm_add_le _ _) le_rfl

/-- Moving the head to the next existing knot also preserves real-part slack. -/
theorem absorb_packet_half (I : Finset ℕ) (c p w : ℕ → ℂ) (Q : ℕ)
    (Z target : ℂ) {l r : ℕ} (hl : 2 ≤ l) (hr : l ≤ r) (rest : ℝ) :
    (1 + jointHead I c p w Q l Z target).re -
      (‖packet p (defectG I c w) Q l r‖ + rest) ≤
    (1 + jointHead I c p w Q r Z target).re - rest := by
  rw [jointHead_advance I c p w Q Z target hl hr, ← add_assoc]
  simp only [Complex.add_re]
  linarith [(abs_le.mp (Complex.abs_re_le_norm (packet p (defectG I c w) Q l r))).1]

/-- The unit convolution must hold on the actual support. -/
theorem normalized_grouped_receiver (I : Finset ℕ) (c w : ℕ → ℂ) (s target : ℂ)
    (hc : TailPartition cut q₀ Q)
    (hu : ∑ q ∈ Icc 1 Q, phase148 s q * weightedTailSum I c w q = 1)
    (h : let p := phase148 s
         let G := abelDefectBlock I c w
         ‖headP p Q * G 2 +
           (∑ q ∈ Ico 2 q₀, (headP p q - headP p Q) * (G q - G (q+1))) +
           saddleTerm I c p w Q target‖ + packetTailNorm p G Q cut < 1) :
    let Z := weightedTailSum I c w 1
    ‖Z*target - 1‖ < 1 ∧ 0 < (Z*target).re ∧ target ≠ 0 := by
  apply jointHead_packet_ball I c (phase148 s) w _ target hc
  unfold jointHead saddleAll lowPart
  simp only [show tailD I c w = weightedTailSum I c w from rfl,hu,sub_self,zero_mul,
    zero_add,add_zero]
  exact h

theorem normalized_grouped_two (I : Finset ℕ) (c w : ℕ → ℂ) (s target : ℂ)
    (hc : KnotPartition cut Q)
    (hu : ∑ q ∈ Icc 1 Q, phase148 s q * weightedTailSum I c w q = 1)
    (h : groupedNorm (phase148 s) (abelDefectBlock I c w) Q cut +
      ‖saddleTerm I c (phase148 s) w Q target‖ < 1) :
    let Z := weightedTailSum I c w 1
    ‖Z*target - 1‖ < 1 ∧ 0 < (Z*target).re ∧ target ≠ 0 := by
  apply jointHead_packet_ball I c (phase148 s) w _ target (tail_at_two.mpr hc)
  apply (jointHead_le_grouped _ _ _ _ _ _ _ _).trans_lt
  simpa only [totalSaddle,lowError,hu,sub_self,zero_mul,zero_add,add_zero] using h

theorem ball_implies_half_plane {a : ℂ} {r : ℝ} (h : ‖a‖ + r < 1) :
    r < (1+a).re := by
  rw [Complex.add_re, Complex.one_re]
  linarith [(abs_le.mp (Complex.abs_re_le_norm a)).1]

theorem half_plane_strict :
    ∃ (a : ℂ) (r : ℝ), 0 ≤ r ∧ r < (1+a).re ∧ 1 ≤ ‖a‖ + r := by
  refine ⟨1,0,le_rfl,?_⟩
  norm_num

theorem re_pos_jointHead_receiver (I : Finset ℕ) (c p w : ℕ → ℂ) (Z target : ℂ)
    (hc : TailPartition cut q₀ Q)
    (h : packetTailNorm p (abelDefectBlock I c w) Q cut <
      (1 + jointHead I c p w Q q₀ Z target).re) :
    0 < (Z*target).re ∧ target ≠ 0 := by
  let v := ∑ b : Fin B, packet p (defectG I c w) Q (cut b.castSucc) (cut b.succ)
  have hv : ‖v‖ ≤ packetTailNorm p (abelDefectBlock I c w) Q cut := norm_sum_le _ _
  have he : Z*target = 1 + jointHead I c p w Q q₀ Z target + v := by
    rw [add_assoc, ← jointHead_conservation I c p w Z target hc]
    ring
  have ht : 0 < (Z*target).re := by
    rw [he, Complex.add_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm v)).1]
  exact ⟨ht, fun e => by rw [e,mul_zero,Complex.zero_re] at ht; exact (lt_irrefl _ ht)⟩

theorem disk_ratio_jointHead_receiver (I : Finset ℕ) (c w : ℕ → ℂ) (s Z : ℂ)
    (hs : 1/2 < s.re) (hc : TailPartition cut q₀ Q)
    (h : packetTailNorm (phase148 s) (abelDefectBlock I c w) Q cut <
      (1 + jointHead I c (phase148 s) w Q q₀ Z (riemannZeta s / riemannZeta (2*s))).re) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 := by
  have hn : s ≠ 0 := fun e => by rw [e, Complex.zero_re] at hs; norm_num at hs
  have ht := (re_pos_jointHead_receiver I c (phase148 s) w Z _ hc h).2
  exact ⟨(mobiusUnitInversion_criticalLine_iff_unitCircle hn).2.2.2.mp hs,
    fun e => ht (by rw [e,zero_div])⟩

theorem phase148_m2_shift (s : ℂ) (Q : ℕ) :
    harmonicPartial (phase148 s) Q =
      ∑ m ∈ Icc 1 Q.sqrt, m2Term (fun q : ℕ => (q:ℂ)^(-s)) Q m := by
  apply sqFree_harmonicPartial_mobius_shift (fun q : ℕ => (q:ℂ)^(-s))
  intro a b _ _
  rw [Nat.cast_mul,Complex.natCast_mul_cpow]

theorem phase148_subsaddle (s : ℂ) (Q : ℕ) :
    let f := fun q : ℕ => (q:ℂ)^(-s)
    harmonicPartial (phase148 s) Q =
      harmonicPartial f Q + ∑ m ∈ Icc 2 Q.sqrt,
        (ArithmeticFunction.moebius m : ℂ) * (m:ℂ)^(-(2*s)) * harmonicPartial f (Q / m^2) := by
  dsimp only
  have h := sqFree_m2_split (fun q : ℕ => (q:ℂ)^(-s)) (by simp)
    (fun a b _ _ => by rw [Nat.cast_mul,Complex.natCast_mul_cpow]) Q
  refine h.trans (congrArg (_ + ·) (sum_congr rfl fun m _ => ?_))
  have hp : ((↑(m^2 : ℕ) : ℂ)^(-s)) = (m:ℂ)^(-(2*s)) := by
    rw [sq,Nat.cast_mul,Complex.natCast_mul_cpow,← sq,← Complex.cpow_nat_mul]
    norm_num
  rw [m2Term,hp]
  rfl

end
end ExactFlickerTheorem.Research.DirectRHJointHead
