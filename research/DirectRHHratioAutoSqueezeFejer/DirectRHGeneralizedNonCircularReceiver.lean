module

public import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.ReverseTriangleMabsAndFiberCapstone
public import RiemannHypothesis.Research.DirectRHJointHead.JointHeadReassociation
public import RiemannHypothesis.Research.DirectRHJointHead.DirectRHJointHeadCapstone
public import RiemannHypothesis.Research.BlockGroupedAbel2.BlockGroupedAbel2
public import RiemannHypothesis.Research.BlockGroupedAbel2.DirectRHBlockGroupedCapstone
public import RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
public import RiemannHypothesis.Research.DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
public import Operations.ReciprocityRules.ComplexReciprocalRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHHratioAutoSqueezeFejer

@[expose] public noncomputable section
open Finset DirectRHJointHead DirectRHBlockGroupedAbel2 DirectRHMabsFiberSawtooth
open RiemannHypothesis.Research
open DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
open Operations.ReciprocityRules.ComplexReciprocalRules

variable {B Q q₀ : ℕ} {cut : Fin (B+1) → ℕ}

/-- The affine extension is defined even outside valid cuts. On valid cuts it
is just the finite proxy product less the unabsorbed tail. -/
def headFreeGen (I : Finset ℕ) (c p w : ℕ → ℂ) (Q q₀ : ℕ) (Z H_star : ℂ) : ℂ :=
  1 + jointHead I c p w Q q₀ Z H_star

theorem one_add_jointHead_eq_headFreeGen_add_defect (I : Finset ℕ) (c p w : ℕ → ℂ)
    (Q q₀ : ℕ) (Z target H_star : ℂ) :
    1 + jointHead I c p w Q q₀ Z target =
      headFreeGen I c p w Q q₀ Z H_star + Z * (target - H_star) := by
  unfold headFreeGen jointHead saddleAll lowPart
  dsimp only
  ring

theorem headFreeGen_packet (I : Finset ℕ) (c p w : ℕ → ℂ) (Z H_star : ℂ)
    (hl : 2 ≤ q₀) (hr : q₀ ≤ Q) :
    headFreeGen I c p w Q q₀ Z H_star =
      Z * H_star - packet p (defectG I c w) Q q₀ Q := by
  have h := jointHead_advance I c p w Q Z H_star hl hr
  rw [jointHead_terminal I c p w (hl.trans hr)] at h
  rw [headFreeGen, ← sub_eq_iff_eq_add.mpr h]
  ring

theorem headFreeGen_finite (I : Finset ℕ) (c p w : ℕ → ℂ) (Z H_star : ℂ)
    (hl : 2 ≤ q₀) (hr : q₀ ≤ Q) :
    headFreeGen I c p w Q q₀ Z H_star = Z * H_star -
      ∑ q ∈ Ico q₀ Q, (harmonicPartial p Q - harmonicPartial p q) *
        (tailD I c w q - tailD I c w (q+1)) := by
  rw [headFreeGen_packet I c p w Z H_star hl hr,packet_backward _ _ _ hl hr]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  have h : 1 ≤ q := Nat.le_trans (by norm_num : 1 ≤ 2) (hl.trans (mem_Ico.mp hq).1)
  change _ = (partialH p Q - partialH p q) * _
  rw [partial_head p (h.trans (mem_Ico.mp hq).2.le),partial_head p h]
  unfold defectG
  ring

/-- Two independent error budgets, with a denominator separated from zero. -/
theorem norm_div_sub_div_le {a₁ a₂ b₁ b₂ : ℂ} {ε₁ ε₂ : ℝ}
    (ha : a₂ ≠ 0) (hb : b₂ ≠ 0) (h₁ : ‖a₁ - b₁‖ ≤ ε₁) (h₂ : ‖a₂ - b₂‖ ≤ ε₂) :
    ‖a₁ / a₂ - b₁ / b₂‖ ≤ (ε₁ + ‖b₁ / b₂‖ * ε₂) / ‖a₂‖ := by
  have he : a₁ / a₂ - b₁ / b₂ = ((a₁-b₁) - b₁ / b₂ * (a₂-b₂)) / a₂ := by
    field_simp
    ring
  rw [he,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add h₁ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)

def ratioError (H₁ H₂ : ℂ) (ε₁ ε₂ : ℝ) : ℝ :=
  (ε₁ + ‖H₁ / H₂‖ * ε₂) / (‖H₂‖ - ε₂)

theorem ratioError_bound {a₁ a₂ H₁ H₂ : ℂ} {ε₁ ε₂ : ℝ}
    (h₁ : ‖a₁ - H₁‖ ≤ ε₁) (h₂ : ‖a₂ - H₂‖ ≤ ε₂) (hsep : ε₂ < ‖H₂‖) :
    a₂ ≠ 0 ∧ H₂ ≠ 0 ∧ ‖a₁ / a₂ - H₁ / H₂‖ ≤ ratioError H₁ H₂ ε₁ ε₂ := by
  have hle : ‖H₂‖ - ε₂ ≤ ‖a₂‖ := by
    have h := norm_sub_norm_le H₂ a₂
    rw [norm_sub_rev] at h
    linarith
  have h₀ := sub_pos.mpr hsep
  have ha := norm_pos_iff.mp (h₀.trans_le hle)
  have hb := norm_pos_iff.mp (((norm_nonneg _).trans h₂).trans_lt hsep)
  refine ⟨ha,hb,(norm_div_sub_div_le ha hb h₁ h₂).trans ?_⟩
  exact div_le_div_of_nonneg_left
    (add_nonneg ((norm_nonneg _).trans h₁) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans h₂)))
    h₀ hle

theorem mabs_noncirc_gen_lower (I : Finset ℕ) (c p w : ℕ → ℂ) (Z target H_star : ℂ)
    {ε : ℝ} (hc : TailPartition cut q₀ Q) (he : ‖target - H_star‖ ≤ ε) :
    ‖headFreeGen I c p w Q q₀ Z H_star‖ - packetTailNorm p (abelDefectBlock I c w) Q cut -
      ‖Z‖ * ε ≤ ‖Z * target‖ := by
  have h := mabs_jointHead_lower I c p w Z H_star hc
  have h' := norm_sub_norm_le (Z*H_star) (Z*target)
  rw [← mul_sub,norm_mul Z (H_star - target), norm_sub_rev] at h'
  exact sub_le_iff_le_add.mpr (h.trans (by
    linarith only [h', mul_le_mul_of_nonneg_left he (norm_nonneg Z)]))

theorem mabs_noncirc_gen_receiver (I : Finset ℕ) (c p w : ℕ → ℂ) (Z target H_star : ℂ)
    {ε : ℝ} (hc : TailPartition cut q₀ Q) (he : ‖target - H_star‖ ≤ ε)
    (h : packetTailNorm p (abelDefectBlock I c w) Q cut + ‖Z‖ * ε <
      ‖headFreeGen I c p w Q q₀ Z H_star‖) :
    0 < ‖Z * target‖ ∧ target ≠ 0 := by
  have hp := mabs_noncirc_gen_lower I c p w Z target H_star hc he
  have ht : 0 < ‖Z * target‖ := by linarith only [h,hp]
  exact ⟨ht,fun hz => (norm_pos_iff.mp ht) (by rw [hz,mul_zero])⟩

theorem mabs_noncirc_twice (I : Finset ℕ) (c p w : ℕ → ℂ) (Z target H_star : ℂ)
    {ε : ℝ} (hc : TailPartition cut q₀ Q) (he : ‖target - H_star‖ ≤ ε)
    (h : 2 * ‖Z‖ * ε + packetTailNorm p (abelDefectBlock I c w) Q cut <
      ‖headFreeGen I c p w Q q₀ Z H_star‖) :
    ‖Z‖ * ε < ‖Z * target‖ ∧ (0 < ε → 0 < ‖Z‖ * ε) := by
  have hp := mabs_noncirc_gen_lower I c p w Z target H_star hc he
  have ht : ‖Z‖ * ε < ‖Z * target‖ := by linarith only [h,hp]
  refine ⟨ht,fun hε => mul_pos (norm_pos_iff.mpr ?_) hε⟩
  intro hz
  simp [hz] at ht

theorem disk_ratio_mabs_noncirc_gen_receiver (I : Finset ℕ) (c w : ℕ → ℂ) (s Z H_star : ℂ)
    {ε : ℝ} (hs : 1/2 < s.re) (hc : TailPartition cut q₀ Q)
    (he : ‖riemannZeta s / riemannZeta (2*s) - H_star‖ ≤ ε)
    (h : packetTailNorm (phase148 s) (abelDefectBlock I c w) Q cut + ‖Z‖ * ε <
      ‖headFreeGen I c (phase148 s) w Q q₀ Z H_star‖) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 := by
  have hn : s ≠ 0 := fun e => by rw [e,Complex.zero_re] at hs; norm_num at hs
  have ht := (mabs_noncirc_gen_receiver I c (phase148 s) w Z _ H_star hc he h).2
  exact ⟨(mobiusUnitInversion_criticalLine_iff_unitCircle hn).2.2.2.mp hs,
    fun e => ht (by rw [e,zero_div])⟩

/-- The finite numerator and denominator use exactly the same sampled taper. -/
def taperedHead (s : ℂ) (w : ℕ → ℂ) (X : ℕ) : ℂ :=
  harmonicPartial (fun j => (j:ℂ)^(-s) * w j) X

def FactoredBudget (s : ℂ) : Prop :=
  ∃ (X B Q q₀ : ℕ) (cut : Fin (B+1) → ℕ) (I : Finset ℕ) (c w : ℕ → ℂ) (Z : ℂ)
    (ε₁ ε₂ : ℝ), TailPartition cut q₀ Q ∧ q₀ < Q ∧
      let H₁ := taperedHead s w X
      let H₂ := taperedHead (2*s) w X
      ‖riemannZeta s - H₁‖ ≤ ε₁ ∧ ‖riemannZeta (2*s) - H₂‖ ≤ ε₂ ∧ ε₂ < ‖H₂‖ ∧
      packetTailNorm (phase148 s) (abelDefectBlock I c w) Q cut +
        ‖Z‖ * ratioError H₁ H₂ ε₁ ε₂ < ‖headFreeGen I c (phase148 s) w Q q₀ Z (H₁/H₂)‖

theorem disk_of_factored_budget {s : ℂ} (hs : 1/2 < s.re) (hf : FactoredBudget s) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 := by
  obtain ⟨X,B,Q,q₀,cut,I,c,w,Z,ε₁,ε₂,hc,_,h⟩ := hf
  dsimp only at h
  obtain ⟨h₁,h₂,hsep,hm⟩ := h
  exact disk_ratio_mabs_noncirc_gen_receiver I c w s Z _ hs hc
    (ratioError_bound h₁ h₂ hsep).2.2 hm

/-- A proposed proxy must beat its own error radius, for every packet choice. -/
theorem strict_budget_requires_separation (I : Finset ℕ) (c p w : ℕ → ℂ)
    (Z H_star : ℂ) {ε : ℝ} (hc : TailPartition cut q₀ Q)
    (h : packetTailNorm p (abelDefectBlock I c w) Q cut + ‖Z‖ * ε <
      ‖headFreeGen I c p w Q q₀ Z H_star‖) : ε < ‖H_star‖ := by
  have hb := mabs_jointHead_lower I c p w Z H_star hc
  rw [norm_mul] at hb
  unfold headFreeGen at h
  by_contra! he
  linarith only [h,hb,mul_le_mul_of_nonneg_left he (norm_nonneg Z)]

theorem strict_budget_requires_alignment (I : Finset ℕ) (c p w : ℕ → ℂ)
    (Z target H_star : ℂ) {ε : ℝ} (hc : TailPartition cut q₀ Q)
    (he : ‖target - H_star‖ ≤ ε)
    (h : packetTailNorm p (abelDefectBlock I c w) Q cut + ‖Z‖ * ε <
      ‖headFreeGen I c p w Q q₀ Z H_star‖) :
    ‖target‖^2 < 2 * (starRingEnd ℂ H_star * target).re := by
  have hl := he.trans_lt (strict_budget_requires_separation I c p w Z H_star hc h)
  have hsq := pow_lt_pow_left₀ hl (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,
    mul_comm target (starRingEnd ℂ H_star)] at hsq
  rw [Complex.sq_norm]
  linarith

theorem twice_budget_requires_separation (I : Finset ℕ) (c p w : ℕ → ℂ)
    (Z H_star : ℂ) {ε : ℝ} (hc : TailPartition cut q₀ Q)
    (h : 2 * ‖Z‖ * ε + packetTailNorm p (abelDefectBlock I c w) Q cut <
      ‖headFreeGen I c p w Q q₀ Z H_star‖) : 2 * ε < ‖H_star‖ := by
  apply strict_budget_requires_separation I c p w Z H_star hc
  linarith only [h]

theorem direct_rh_v346b_capstone (budget : ∀ s : ℂ, 1/2 < s.re → FactoredBudget s) :
    ∀ s : ℂ, 1/2 < s.re → riemannZeta s ≠ 0 :=
  fun s hs => (disk_of_factored_budget hs (budget s hs)).2

end
end ExactFlickerTheorem.Research.DirectRHHratioAutoSqueezeFejer
