module

public import CoupledMiddleModulus
public import MacroStripCertificateV3

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge
open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

@[expose] public section

/-- A positive-weight start satisfies the budget if the weighted
sum of the physical discrepancies does. -/
theorem frame_average_selects_start (J : Finset ℕ) (weight error : ℕ → ℚ)
    (budget : ℚ) (hw : ∀ j ∈ J, 0 ≤ weight j)
    (hpos : 0 < ∑ j ∈ J, weight j)
    (havg : (∑ j ∈ J, weight j * error j) ≤ (∑ j ∈ J, weight j) * budget) :
    ∃ j ∈ J, 0 < weight j ∧ error j ≤ budget := by
  by_contra! hnone
  have hex : ∃ j ∈ J, 0 < weight j := by
    by_contra! hz
    have hsum := Finset.sum_nonpos hz
    exact (not_lt_of_ge hsum) hpos
  have hnn (j : ℕ) (hj : j ∈ J) : 0 ≤ weight j * (error j - budget) := by
    rcases (hw j hj).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · exact mul_nonneg hp.le (sub_nonneg.mpr (hnone j hj hp).le)
  obtain ⟨j, hj, hwp⟩ := hex
  have hl : 0 < ∑ t ∈ J, weight t * (error t - budget) :=
    Finset.sum_pos' hnn ⟨j, hj, mul_pos hwp (sub_pos.mpr (hnone j hj hwp))⟩
  simp_rw [mul_sub] at hl
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hl
  linarith

/-- The reserve and repeat credit select an integer start for the same
physical width. The upper square is excluded by the clip hypothesis. -/
theorem shared_bank_average_selects_contained_frame
    (S J : Finset ℕ) (N H a b : ℕ) (weight credit : ℕ → ℚ) (reserve edgeCap : ℚ)
    (hclip : ∀ L ∈ J, N * N ≤ L ∧ L + H ≤ N * N + 2 * N)
    (hw : ∀ L ∈ J, 0 ≤ weight L) (hpos : 0 < ∑ L ∈ J, weight L)
    (hmain : reserve + edgeCap < (H : ℚ) * sieveDensity S * (1 - primeSourceReciprocalMass a b))
    (havg : (∑ L ∈ J, weight L * (sharedBankSignedError S L H a b - credit L)) ≤
      (∑ L ∈ J, weight L) * reserve) :
    ∃ L ∈ J, N * N ≤ L ∧ L + H ≤ N * N + 2 * N ∧
      (∑ p ∈ primeSourceClip a b, (sieveCoprimeCount S (L / p) ((L + H) / p) : ℚ)) +
        edgeCap < (sieveCoprimeCount S L (L + H) : ℚ) + credit L := by
  obtain ⟨L, hL, _, hbound⟩ := frame_average_selects_start J weight
    (fun L => sharedBankSignedError S L H a b - credit L) reserve hw hpos havg
  obtain ⟨hlo, hhi⟩ := hclip L hL
  refine ⟨L, hL, hlo, hhi, ?_⟩
  unfold sharedBankSignedError at hbound
  rw [mul_sub, mul_one] at hmain
  linarith

def placedFrameRepeatCredit (W q K L U : ℕ) : ℕ :=
  let I := waveCofactorSources W q U
  ∑ p ∈ I, (macroRepeatProjection I (waveCofactorProjectedRows W K L U) p).card

def waveLateEdgeDebit (W q K L U a b : ℕ) : ℕ :=
  ∑ p ∈ (waveCofactorSources W q U).filter (fun p => K < p ∧ ¬ (a < p ∧ p ≤ b)),
    (waveCofactorCell W K (L + 1) U p).card

private theorem wave_debit_early_middle_edges {W q K L U a b : ℕ} (hK : K ≤ a) :
    waveCofactorDebit W q K (L + 1) U =
      (∑ p ∈ (waveCofactorSources W q U).filter (fun p => p ≤ K),
        (waveCofactorCell W K (L + 1) U p).card) +
      (waveSourceBandDebit W q K L U a b + waveLateEdgeDebit W q K L U a b) := by
  let I := waveCofactorSources W q U
  let f := fun p => (waveCofactorCell W K (L + 1) U p).card
  have hsplit := Finset.sum_filter_add_sum_filter_not I (fun p => p ≤ K) f
  have hmiddle :
      (I.filter (fun p => ¬ p ≤ K)).filter (fun p => a < p ∧ p ≤ b) =
        I.filter (fun p => a < p ∧ p ≤ b) := by
    ext p
    simp only [Finset.mem_filter, not_le]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hK.trans_lt h.2.1⟩, h.2⟩⟩
  have hcuts := Finset.sum_filter_add_sum_filter_not (I.filter (fun p => ¬ p ≤ K))
    (fun p => a < p ∧ p ≤ b) f
  rw [hmiddle, Finset.filter_filter] at hcuts
  simp only [not_le] at hcuts
  simp only [not_le] at hsplit
  simpa only [waveCofactorDebit, waveSourceBandDebit, waveLateEdgeDebit, I, f, hcuts] using hsplit.symm

private theorem late_margin_lt_of_edge_cap {mid edge supply credit : ℕ} {cap : ℚ}
    (hedge : (edge : ℚ) ≤ cap) (hmid : (mid : ℚ) + cap < (supply : ℚ) + (credit : ℚ)) :
    mid + edge < supply + credit := by
  have h : (mid : ℚ) + (edge : ℚ) < (supply : ℚ) + (credit : ℚ) :=
    (add_le_add (le_refl (mid : ℚ)) hedge).trans_lt hmid
  exact_mod_cast h

/-- Exact early-source cancellation transfers the selected shared-bank
margin and real repeat credit into the V3 prime floor on the same clip. -/
theorem shared_bank_average_gives_shell_prime {W q K N H a b : ℕ} (J : Finset ℕ)
    (weight : ℕ → ℚ) (reserve edgeCap : ℚ)
    (hW : 0 < W) (hN : 1 ≤ N) (hK : K ≤ a) (hq : q ≤ a) (hbirth : b * b ≤ N * N)
    (hKL : K < N * N + 1)
    (hbank : ∀ r ∈ W.primeFactors, r ≤ K)
    (hhead : ∀ r : ℕ, r.Prime → r < q → r ∣ W)
    (hclip : ∀ L ∈ J, N * N ≤ L ∧ L + H ≤ N * N + 2 * N)
    (hedge : ∀ L ∈ J, (waveLateEdgeDebit W q K L (L + H) a b : ℚ) ≤ edgeCap)
    (hw : ∀ L ∈ J, 0 ≤ weight L) (hpos : 0 < ∑ L ∈ J, weight L)
    (hmain : reserve + edgeCap <
      (H : ℚ) * sieveDensity (sharedPredecessorBank K) * (1 - primeSourceReciprocalMass a b))
    (havg : (∑ L ∈ J, weight L * (sharedBankSignedError (sharedPredecessorBank K) L H a b -
      (placedFrameRepeatCredit W q K (L + 1) (L + H) : ℚ))) ≤
      (∑ L ∈ J, weight L) * reserve) :
    ∃ p : ℕ, p.Prime ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  obtain ⟨L, hL, hlo, hhi, hmargin⟩ :=
    shared_bank_average_selects_contained_frame (sharedPredecessorBank K) J N H a b weight
      (fun L => (placedFrameRepeatCredit W q K (L + 1) (L + H) : ℚ))
      reserve edgeCap hclip hw hpos hmain havg
  let U := L + H
  have hLU : L ≤ U := Nat.le_add_right L H
  have h1 : 1 ≤ L := (Nat.mul_le_mul hN hN).trans hlo
  have h2 : 2 ≤ L + 1 := Nat.succ_le_succ h1
  have hcut : K < L + 1 := hKL.trans_le (Nat.add_le_add_right hlo 1)
  have hbound := (hbirth.trans hlo).trans hLU
  have hdebit := wave_source_debit_eq_shared_bank (W := W) (q := q) hW hK hq hLU
    (hbirth.trans hlo) (Nat.le_sqrt.mpr hbound) hbank
  have hsupply := wave_screened_supply_eq_shared_bank (U := U) h1 hbank hW
  rw [← Nat.cast_sum, ← hdebit, ← hsupply] at hmargin
  have hsplit := wave_debit_early_middle_edges (W := W) (q := q) (L := L) (U := U) (b := b) hK
  have hearly := wave_early_source_cancellation (W := W) (q := q) (U := U)
    hW h2 hcut hhead
  dsimp only at hearly
  have hstrict : waveCofactorDebit W q K (L + 1) U <
      (waveCofactorCarrier W (L + 1) U).card + placedFrameRepeatCredit W q K (L + 1) U := by
    have hlate := late_margin_lt_of_edge_cap (hedge L hL) hmargin
    rw [hsplit, hearly]
    refine (Nat.add_lt_add_left hlate _).trans_eq ?_
    exact (Nat.add_left_comm _ _ _).trans (Nat.add_assoc _ _ _).symm
  let I := waveCofactorSources W q U
  let D := waveCofactorProjectedRows W K (L + 1) U
  have C := macro_strip_v3_of_screened_cofactors (W := W) (q := q) (K := K) (L := L + 1) (U := U)
    hW h2 hhead
    (macroRepeatProjection I D) (fun _ _ => Finset.Subset.rfl)
  obtain ⟨p, hp, hpr⟩ := C.prime_at_strict_margin hstrict
  obtain ⟨hpl, hpu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  exact ⟨p, hpr, hlo.trans_lt (Nat.lt_of_succ_le hpl), by dsimp [U] at hpu; nlinarith only [hpu, hhi]⟩

/-- A subcatalog of ordered pairs supplies credit for the actual V3
projected ledger. The rank bound is applied only on screened rows. -/
theorem macro_repeat_credit_ge_screened_pairs {W q K L U : ℕ}
    (hW : 1 ≤ W) (hL : 2 ≤ L)
    (hhead : ∀ r : ℕ, r.Prime → r < q → r ∣ W)
    (pairs : ℕ → ℕ) (rankCap : ℕ)
    (hpairs : ∀ x ∈ waveCofactorCarrier W L U,
      2 * pairs x ≤ (if K < x.minFac then shadowMMinus x x * (shadowMMinus x x - 1) else 0))
    (hcap : ∀ x ∈ waveCofactorCarrier W L U, K < x.minFac → shadowMMinus x x ≤ rankCap) :
    2 * (∑ x ∈ waveCofactorCarrier W L U, pairs x) ≤
      rankCap * (∑ p ∈ waveCofactorSources W q U,
        (macroRepeatProjection (waveCofactorSources W q U)
          (waveCofactorProjectedRows W K L U) p).card) := by
  rw [macro_all_lane_screened_credit hW hL hhead, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun x hx => (hpairs x hx).trans ?_)
  by_cases hc : K < x.minFac
  · simp only [hc, ite_true, shadowExcess]
    exact Nat.mul_le_mul_right _ (hcap x hx hc)
  · simp [hc]

private theorem sum_forward_difference (F : ℕ → ℤ) (x M : ℕ) :
    (∑ i ∈ Finset.range M, (F (x + i + 1) - F (x + i))) = F (x + M) - F x := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_succ, Nat.succ_eq_add_one]
    ring_nf

/-- Averaging a quotient pulse over two independent shift intervals is
a three-read finite difference of its second discrete antiderivative. -/
theorem triangular_shift_second_difference (F Q : ℕ → ℤ)
    (hQ : ∀ x, Q x = F (x + 2) - 2 * F (x + 1) + F x) (x M : ℕ) :
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, Q (x + i + j)) =
      F (x + M + M) - 2 * F (x + M) + F x := by
  let G := fun u => F (u + 1) - F u
  have hG (u : ℕ) : Q u = G (u + 1) - G u := by
    rw [hQ, show u + 2 = u + 1 + 1 from rfl]
    dsimp [G]
    ring_nf
  simp_rw [hG, sum_forward_difference]
  have hr (i : ℕ) :
      G (x + i + M) - G (x + i) =
        (F ((x + M) + i + 1) - F ((x + M) + i)) - (F (x + i + 1) - F (x + i)) := by
    rw [show x + i + M = x + M + i by ac_rfl]
  simp_rw [hr]
  rw [Finset.sum_sub_distrib, sum_forward_difference, sum_forward_difference]
  ring_nf

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
