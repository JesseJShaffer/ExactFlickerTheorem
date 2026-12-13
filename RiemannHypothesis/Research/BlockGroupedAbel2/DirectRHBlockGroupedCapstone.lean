module

public import RiemannHypothesis.Research.BlockGroupedAbel2.BlockGroupedAbel2
public import RiemannHypothesis.Research.BlockGroupedAbel2.WaveShearTileDecomposition
public import RiemannHypothesis.Research.BlockGroupedAbel2.RulerKnotMacroAbel
public import Goldbach.Research.PairedContinuation.AdaptiveBankWaveShearBridge
public import RiemannHypothesis.Research.FLogCurves.AnalyticCurveBridge
public import RiemannHypothesis.Research.DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
public import RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
public import Operations.ReciprocityRules.ComplexReciprocalRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHBlockGroupedAbel2

@[expose] public noncomputable section

open Finset RiemannHypothesis.Research
open DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
open Operations.ReciprocityRules.ComplexReciprocalRules

variable {B Q : ℕ}

def phase148 (s : ℂ) := sqFreeWeight (fun q : ℕ => (q:ℂ) ^ (-s))

def outerMacroNorm (p G : ℕ → ℂ) (Q : ℕ) (cut : Fin (B+1) → ℕ) :=
  ‖headP p Q * G 2‖ +
    ∑ b : Fin B, ‖outerStep p G Q (cut b.castSucc) (cut b.succ)‖

def innerTileNorm (p G : ℕ → ℂ) (cut : Fin (B+1) → ℕ) :=
  ∑ b : Fin B, ‖innerTile p G (cut b.castSucc) (cut b.succ)‖

/-- This is the grouped quantity in the replay. The macro step and residual
interfere within each tile before taking a norm. -/
def groupedNorm (p G : ℕ → ℂ) (Q : ℕ) (cut : Fin (B+1) → ℕ) :=
  ‖headP p Q * G 2‖ +
    ∑ b : Fin B, ‖packet p G Q (cut b.castSucc) (cut b.succ)‖

theorem grouped_le_split (p G : ℕ → ℂ) (Q : ℕ) (cut : Fin (B+1) → ℕ) :
    groupedNorm p G Q cut ≤ outerMacroNorm p G Q cut + innerTileNorm p G cut := by
  unfold groupedNorm outerMacroNorm innerTileNorm
  rw [add_assoc, ← sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum fun _ _ => norm_add_le _ _)

theorem grouped_le_ungrouped (p G : ℕ → ℂ) {cut : Fin (B+1) → ℕ}
    (hc : KnotPartition cut Q) :
    groupedNorm p G Q cut ≤ ‖headP p Q * G 2‖ +
      ∑ q ∈ Ico 2 Q, ‖(headP p q - headP p Q) * (G q - G (q+1))‖ := by
  let f (q : ℕ) := ‖(headP p q - headP p Q) * (G q - G (q+1))‖
  have ht := knot_telescope (fun i => ∑ q ∈ Ico 2 (cut i), f q)
  rw [hc.2.2, hc.1, Ico_self, sum_empty, sub_zero] at ht
  refine add_le_add le_rfl (le_trans ?_ ht.le)
  refine sum_le_sum fun b _ => ?_
  have h : 2 ≤ cut b.castSucc := hc.1 ▸ hc.2.1.monotone (Fin.zero_le _)
  have k := (hc.2.1 (Fin.castSucc_lt_succ (i := b))).le
  rw [packet_backward p G Q h k, ← sum_Ico_consecutive f h k, add_sub_cancel_left]
  exact norm_sum_le _ _

theorem absorbed_packets (I : Finset ℕ) (c w : ℕ → ℂ) (s : ℂ)
    {cut : Fin (B+1) → ℕ} (hc : KnotPartition cut Q) :
    let p := phase148 s
    let G := abelDefectBlock I c w
    abelTerm I c p w Q = headP p Q * G 2 +
      ∑ b : Fin B, packet p G Q (cut b.castSucc) (cut b.succ) := by
  dsimp only
  rw [← blockGrouped_abel2_exact _ _ hc]
  unfold abelTerm abelDefectBlock weightedTailSum
  refine sum_congr rfl fun q _ => congrArg (phase148 s q * ·) ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by rw [one_mul, mul_sub]

theorem absorbed_bound (I : Finset ℕ) (c w : ℕ → ℂ) (s : ℂ)
    {cut : Fin (B+1) → ℕ} (hc : KnotPartition cut Q) :
    ‖abelTerm I c (phase148 s) w Q‖ ≤
      groupedNorm (phase148 s) (abelDefectBlock I c w) Q cut := by
  rw [absorbed_packets I c w s hc]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))

/-- The low part is zero for normalized full convolutions. A clipped tail
requires this term even when the terminal weight vanishes. -/
def lowError (I : Finset ℕ) (c p w : ℕ → ℂ) (Q : ℕ) (Z target : ℂ) :=
  (Z - weightedTailSum I c w 1) * target +
    (∑ q ∈ Icc 1 Q, p q * weightedTailSum I c w q) - 1

def totalSaddle (I : Finset ℕ) (c p w : ℕ → ℂ) (Q : ℕ) (Z target : ℂ) :=
  saddleTerm I c p w Q target + lowError I c p w Q Z target

theorem complete_error (I : Finset ℕ) (c w : ℕ → ℂ) (Q : ℕ) (s Z target : ℂ) :
    Z * target - 1 = abelTerm I c (phase148 s) w Q +
      totalSaddle I c (phase148 s) w Q Z target := by
  have h := (squarefree_absorbed_abel_saddle_ring_exact I c
    (fun q => (q:ℂ) ^ (-s)) w Q target).1.1
  unfold totalSaddle lowError phase148
  rw [add_comm (saddleTerm _ _ _ _ _ _), ← add_assoc, add_comm (abelTerm _ _ _ _ _)]
  linear_combination h

theorem packet_ball (I : Finset ℕ) (c w : ℕ → ℂ) (s Z target : ℂ)
    {cut : Fin (B+1) → ℕ} (hc : KnotPartition cut Q)
    (h : groupedNorm (phase148 s) (abelDefectBlock I c w) Q cut +
      ‖totalSaddle I c (phase148 s) w Q Z target‖ < 1) :
    ‖Z*target - 1‖ < 1 ∧ 0 < (Z*target).re ∧ target ≠ 0 := by
  have ht : ‖Z*target - 1‖ < 1 := by
    rw [complete_error I c w Q s]
    exact ((norm_add_le _ _).trans (add_le_add (absorbed_bound I c w s hc) le_rfl)).trans_lt h
  exact ⟨ht, eulerBall_re_pos_nonvanishing_weld.1 Z target ht⟩

theorem directRH_blockGrouped_abel2_capstone (I : Finset ℕ) (c w : ℕ → ℂ) (s Z target : ℂ)
    {cut : Fin (B+1) → ℕ} (hc : KnotPartition cut Q) :
    let p := phase148 s
    let G := abelDefectBlock I c w
    let L := outerMacroNorm p G Q cut + innerTileNorm p G cut
    abelTerm I c p w Q = headP p Q * G 2 +
      (∑ b : Fin B, packet p G Q (cut b.castSucc) (cut b.succ)) ∧
    ‖abelTerm I c p w Q‖ ≤ L ∧
    (L + ‖totalSaddle I c p w Q Z target‖ < 1 →
      ‖Z*target - 1‖ < 1 ∧ 0 < (Z*target).re ∧ target ≠ 0) := by
  have hk := grouped_le_split (phase148 s) (abelDefectBlock I c w) Q cut
  exact ⟨absorbed_packets _ _ _ _ hc, (absorbed_bound _ _ _ _ hc).trans hk,
    fun h => packet_ball I c w s Z target hc ((add_le_add hk le_rfl).trans_lt h)⟩

theorem normalized_saddle_receiver (I : Finset ℕ) (c w : ℕ → ℂ) (s target : ℂ)
    {cut : Fin (B+1) → ℕ} (hc : KnotPartition cut Q)
    (hu : ∑ q ∈ Icc 1 Q, phase148 s q * weightedTailSum I c w q = 1)
    (h : outerMacroNorm (phase148 s) (abelDefectBlock I c w) Q cut +
      innerTileNorm (phase148 s) (abelDefectBlock I c w) cut +
      ‖saddleTerm I c (phase148 s) w Q target‖ < 1) :
    let Z := weightedTailSum I c w 1
    ‖Z*target - 1‖ < 1 ∧ 0 < (Z*target).re ∧ target ≠ 0 := by
  apply (directRH_blockGrouped_abel2_capstone I c w s _ target hc).2.2
  simpa [totalSaddle, lowError, hu] using h

theorem disk_ratio_receiver (I : Finset ℕ) (c w : ℕ → ℂ) (s Z : ℂ) (hs : 1/2 < s.re)
    {cut : Fin (B+1) → ℕ} (hc : KnotPartition cut Q)
    (h : groupedNorm (phase148 s) (abelDefectBlock I c w) Q cut +
      ‖totalSaddle I c (phase148 s) w Q Z (riemannZeta s / riemannZeta (2*s))‖ < 1) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 := by
  have hn : s ≠ 0 := fun e => by rw [e, Complex.zero_re] at hs; norm_num at hs
  have ht := (packet_ball I c w s Z _ hc h).2.2
  exact ⟨(mobiusUnitInversion_criticalLine_iff_unitCircle hn).2.2.2.mp hs,
    fun e => ht (by rw [e, zero_div])⟩


/-- Only the coefficient at the locked slot vanishes. A backward difference
at that slot can still carry the tail of later coefficients. -/
theorem square_block_zero (s : ℂ) {r p n : ℕ} (hp : Nat.Prime p)
    (hn : p ∣ FlickerWaveform.EuclideanAnchorBridge.primorialAnchor.prod n)
    (hr : p^2 ∣ r) (t : ℕ) :
    phase148 s (t*FlickerWaveform.EuclideanAnchorBridge.squareorialAnchor.prod n+r) = 0 := by
  unfold phase148 sqFreeWeight
  rw [ArithmeticFunction.moebius_sq, ite_eq_right (squarorial_lock hp hn hr t), zero_smul]

theorem wave_grouped_bound (I : Finset ℕ) (c w : ℕ → ℂ) (s : ℂ)
    {W n : ℕ} (hw : W = 36 ∨ W = 900) (hq : 2 < Q)
    (hl : n*W < Q) (hu : Q ≤ (n+1)*W) :
    ‖abelTerm I c (phase148 s) w Q‖ ≤
      groupedNorm (phase148 s) (abelDefectBlock I c w) Q (waveCuts W Q (n := n+1)) :=
  absorbed_bound I c w s (wave_partition (by rcases hw with rfl | rfl <;> norm_num) hq hl hu)

theorem ruler_grouped_bound (I : Finset ℕ) (c w : ℕ → ℂ) (s : ℂ)
    (A : FLogPLogGLogCurves.Ruler) {k : ℕ} (hk : StartsAtTwo A k)
    (hl : A.mark (k+B) < Q) (hu : Q ≤ A.mark (k+B+1)) :
    ‖abelTerm I c (phase148 s) w Q‖ ≤
      groupedNorm (phase148 s) (abelDefectBlock I c w) Q (clippedRungs A k B Q) ∧
    ∀ j : ℕ, let f := fun i : ℕ => FLogPLogGLogCurves.curve A (2 + (i:ℚ)*1)
      f j - 2*f (j+1) + f (j+2) < 0 :=
  ⟨absorbed_bound I c w s (clipped_partition A hk hl hu),
    FLogPLogGLogCurves.curve_abel_sign A (by norm_num) (by norm_num)⟩

open CleanRoom.EFTNativeWaveClosure

/-- GEM-07b inside #148. The omitted prime squares are screened by the same
complement in BOTH terms. The whole expression multiplies one common phase. -/
theorem phase148_bank_exact (s : ℂ) (big : Bool) {q : ℕ} (hq : 0 < q) (δ : ℚ) :
    let tail := cofactorBankPulse (outsideBank big q) q
    phase148 s q =
      ((δ*tail + (cofactorBankPulse (sqBank big) q - δ)*tail : ℚ) : ℂ) * (q:ℂ)^(-s) := by
  dsimp only
  rw [← tile_covariance]
  unfold phase148 sqFreeWeight
  rw [ArithmeticFunction.moebius_sq]
  by_cases h : Squarefree q
  · simp [cofactorBankPulse, h, (union_clear_iff big hq).mpr h]
  · simp [cofactorBankPulse, h, mt (union_clear_iff big hq).mp h]

end

end ExactFlickerTheorem.Research.DirectRHBlockGroupedAbel2
