module

public import MacroStripCertificateV3
public import KuramaWaveGeometryV3
public import FullSubwavePromotion
public import WaveCofactorMeanBalance
public import Goldbach.Research.PairedContinuation.Rewire4DiscreteCapstoneConsumersAndPrimeGapsBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire4DiscreteCapstoneConsumersAndPrimeGapsBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge

/-- The uniform Tail 9 producer can use any predecessor cutoff whose
retained strikes fall below the phase supply plus certified overlap. -/
def Tail9V3BlockMargin (n δ i K : ℕ) : Prop :=
  let W := (generatedStage n).primorial
  let q := genPrimeAt (n + 1)
  let L := i * W + δ
  let U := (i + q) * W + δ - 1
  let I := waveCofactorSources W q U
  let D := waveCofactorProjectedRows W K L U
  waveCofactorDebit W q K L U < (waveCofactorCarrier W L U).card +
    ∑ p ∈ I, (macroRepeatProjection I D p).card

private theorem stage_width_lower (n : ℕ) : 2 ≤ (generatedStage n).primorial := by
  rw [(generatedStage_invariant n).2.2.1]
  exact genPrimorial_two_le n

theorem tail9_v3_next_width (n : ℕ) :
    (generatedStage (n + 1)).primorial = genPrimeAt (n + 1) * (generatedStage n).primorial := by
  rw [(generatedStage_invariant (n + 1)).2.2.1, (generatedStage_invariant n).2.2.1]
  simpa only [Nat.mul_comm] using genPrimorial_succ n

/-- A packed Tail 8 certificate transfers to the exact-cofactor margin
on the same physical block. Its caps may come from the Burau unions. -/
theorem tail9_v3_block_margin_of_packed_cofactors {n δ i K : ℕ} (hi : 1 ≤ i)
    {I : Finset ℕ} {hit credit : ℕ → Finset ℕ} {cap : ℕ → ℕ} :
    let W := (generatedStage n).primorial
    let q := genPrimeAt (n + 1)
    let L := i * W + δ
    let U := (i + q) * W + δ - 1
    let R := waveCofactorCarrier W L U
    MacroStripCertificateV3 R I hit cap credit →
    (∑ b ∈ I, cap b) < R.card + (∑ b ∈ I, (credit b).card) →
      Tail9V3BlockMargin n δ i K := by
  dsimp only
  intro C hmargin
  let W := (generatedStage n).primorial
  let q := genPrimeAt (n + 1)
  let L := i * W + δ
  let U := (i + q) * W + δ - 1
  have hW := stage_width_lower n
  have hL : 2 ≤ L := by dsimp only [L]; nlinarith [Nat.mul_le_mul_right W hi]
  have hhead : ∀ p : ℕ, p.Prime → p < q → p ∣ W := native_prime_below_next_dvd_stage n
  have hcount := macro_all_lane_exact_balance (K := K) (U := U) (L := L) (by nlinarith : 1 ≤ W) hL hhead
  have hfloor := C.prime_floor_add
  dsimp only [Tail9V3BlockMargin] at hcount ⊢
  linarith

/-- Tail 4 and Tail 8 supply a prime on the selected `q`-subwave block. -/
theorem tail9_v3_margin_gives_placed_prime {n δ i K : ℕ} (hi : 1 ≤ i)
    (hmargin : Tail9V3BlockMargin n δ i K) :
    let W := (generatedStage n).primorial
    let q := genPrimeAt (n + 1)
    ∃ x : ℕ, x.Prime ∧ i * W + δ ≤ x ∧ x < (i + q) * W + δ := by
  dsimp only
  let W := (generatedStage n).primorial
  let q := genPrimeAt (n + 1)
  let L := i * W + δ
  let U := (i + q) * W + δ - 1
  let I := waveCofactorSources W q U
  let D := waveCofactorProjectedRows W K L U
  have hW := stage_width_lower n
  have hL : 2 ≤ L := by dsimp only [L]; nlinarith [Nat.mul_le_mul_right W hi]
  have hhead : ∀ p : ℕ, p.Prime → p < q → p ∣ W := native_prime_below_next_dvd_stage n
  have C := macro_strip_v3_of_screened_cofactors (K := K) (U := U) (Nat.one_le_of_lt (by nlinarith : 0 < W))
    hL hhead (macroRepeatProjection I D) (fun _ _ => Finset.Subset.rfl)
  obtain ⟨p, hrow, hp⟩ := C.prime_at_strict_margin hmargin
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hrow).1
  have hu : 1 ≤ (i + q) * W + δ := by nlinarith [Nat.mul_le_mul_right W hi]
  have hend := Nat.sub_add_cancel hu
  exact ⟨p, hp, hlo, by nlinarith [show p ≤ (i + q) * W + δ - 1 from hhi]⟩

/-- Even at an unaligned old start, all copies belong to one translated
new-width block. Euclidean carry retains the old phase at each copy. -/
theorem tail9_v3_q_block_live {n δ i K : ℕ} (hi : 1 ≤ i)
    (hmargin : Tail9V3BlockMargin n δ i K) :
    ¬ (∀ k : ℕ, k < genPrimeAt (n + 1) →
      waveIsDead (generatedStage n).primorial δ (i + k)) := by
  let W := (generatedStage n).primorial
  let q := genPrimeAt (n + 1)
  let j := i / q
  let delta := (i % q) * W + δ
  have hqw : q * j + i % q = i := Nat.div_add_mod i q
  have hstart : j * (q * W) + delta = i * W + δ := by
    dsimp only [delta]
    calc
      _ = (q * j + i % q) * W + δ := by ring
      _ = _ := by rw [hqw]
  have hend : (j + 1) * (q * W) + delta = (i + q) * W + δ := by nlinarith [hstart]
  obtain ⟨x, hp, hlo, hhi⟩ := tail9_v3_margin_gives_placed_prime hi hmargin
  have hlive : ¬ waveIsDead (q * W) delta j := by
    intro hdead
    exact hdead x (Finset.mem_Ico.mpr ⟨hstart.symm ▸ hlo, hend.symm ▸ hhi⟩) hp
  intro hdead
  apply hlive
  apply (full_subwave_dead_iff (lt_of_lt_of_le (by norm_num : 0 < 2) (stage_width_lower n))).mpr
  intro k hk y hy
  apply hdead k hk y
  have he : (q * j + k) * W + delta = (i + k) * W + δ := by nlinarith [hstart]
  have he' : (q * j + k + 1) * W + delta = (i + k + 1) * W + δ := by nlinarith [he]
  exact Finset.mem_Ico.mpr ⟨he ▸ (Finset.mem_Ico.mp hy).1, he' ▸ (Finset.mem_Ico.mp hy).2⟩

/-- The chained receiver supplies a live next-width frame with exact
position and consumes its square-shell placement through RW-4. -/
theorem tail9_v3_selected_promoted_frame {n N δ j K : ℕ}
    (hj : 1 ≤ j)
    (hlo : N * N < j * (generatedStage (n + 1)).primorial + δ)
    (hhi : (j + 1) * (generatedStage (n + 1)).primorial + δ ≤ (N + 1) * (N + 1))
    (hmargin : Tail9V3BlockMargin n δ (genPrimeAt (n + 1) * j) K) :
    KuramaTails1To8HardenedV2 ∧ ∃ x : ℕ, x.Prime ∧ N * N < x ∧ x < (N + 1) * (N + 1) := by
  let q := genPrimeAt (n + 1)
  have hqi : 1 ≤ q * j := Nat.mul_pos (genPrimeAt_prime (n + 1)).pos hj
  have hlive : ¬ waveIsDead (generatedStage (n + 1)).primorial δ j := by
    rw [tail9_v3_next_width]
    intro hdead
    exact tail9_v3_q_block_live hqi hmargin
      ((full_subwave_dead_iff (by have := stage_width_lower n; nlinarith)).mp hdead)
  obtain ⟨_, x, hp, hxl, hxu, _⟩ := rw4_legendre_live_frame_consumer hlo hhi hlive
  exact ⟨kurama_tails_1_to_8_hardened_v2, x, hp, hxl, hxu⟩

/-- Stage relay. `hmargin` is the arithmetic producer obligation through
the physical takeover horizon recorded in `hhorizon`. -/
theorem tail9_v3_stage_handoff {n δ J H : ℕ}
    (hδ : δ < (generatedStage n).primorial)
    (hhorizon : (H - 1) * (H - 1) + 2 * (generatedStage (n + 1)).primorial ≤
      J * (generatedStage n).primorial + δ)
    (hmargin : ∀ i : ℕ, 1 ≤ i → i + genPrimeAt (n + 1) ≤ J →
      ∃ K : ℕ, Tail9V3BlockMargin n δ i K) :
    ∀ N : ℕ, (generatedStage (n + 1)).primorial ≤ N → N < H →
      ∃ x : ℕ, x.Prime ∧ N * N < x ∧ x < (N + 1) * (N + 1) := by
  have hw := stage_width_lower n
  have hq := (genPrimeAt_prime (n + 1)).pos
  rw [tail9_v3_next_width] at hhorizon ⊢
  apply q_run_single_wave_stage_handoff (show 0 < (generatedStage n).primorial by nlinarith) hq hδ hhorizon
  intro i hi hJ
  obtain ⟨K, hK⟩ := hmargin i hi hJ
  exact tail9_v3_q_block_live hi hK

/-- Select the next-width phase among the old aligned starts. The shell
needs room for the new width and one old-width displacement. -/
theorem tail9_v3_phase_flexible_shell {n δ N : ℕ}
    (hδ : δ < (generatedStage n).primorial)
    (hwidth : (generatedStage (n + 1)).primorial + (generatedStage n).primorial ≤ 2 * N + 1)
    (hmargin : ∀ i : ℕ, 1 ≤ i → N * N < i * (generatedStage n).primorial + δ →
      i * (generatedStage n).primorial + δ ≤ N * N + (generatedStage n).primorial →
      ∃ K : ℕ, Tail9V3BlockMargin n δ i K) :
    let B := (generatedStage (n + 1)).primorial
    ∃ δ' j : ℕ, δ' < B ∧ N * N < j * B + δ' ∧
      (j + 1) * B + δ' ≤ (N + 1) * (N + 1) ∧ ¬ waveIsDead B δ' j := by
  dsimp only
  let W := (generatedStage n).primorial
  let q := genPrimeAt (n + 1)
  have hw : 0 < W := lt_of_lt_of_le (by norm_num : 0 < 2) (stage_width_lower n)
  have hq : 0 < q := (genPrimeAt_prime (n + 1)).pos
  have hWq : W ≤ q * W := Nat.le_mul_of_pos_left W hq
  rw [tail9_v3_next_width] at hwidth ⊢
  have hwN : W ≤ N := by nlinarith
  obtain ⟨i, hi, hlo, hstart, _⟩ := single_wave_after_square hw hδ hwN
  obtain ⟨K, hK⟩ := hmargin i hi hlo hstart
  let j := i / q
  let delta := (i % q) * W + δ
  have hcarry : q * j + i % q = i := Nat.div_add_mod i q
  have hpos : j * (q * W) + delta = i * W + δ := by
    dsimp only [delta]
    calc
      _ = (q * j + i % q) * W + δ := by ring
      _ = _ := by rw [hcarry]
  have hend : (j + 1) * (q * W) + delta = (i + q) * W + δ := by nlinarith [hpos]
  have hphase : delta < q * W := by
    have hm := Nat.mul_le_mul_right W (Nat.succ_le_of_lt (Nat.mod_lt i hq))
    dsimp only [delta]
    nlinarith
  refine ⟨delta, j, hphase, hpos.symm ▸ hlo, ?_, ?_⟩
  · rw [hend]
    change q * W + W ≤ 2 * N + 1 at hwidth
    nlinarith
  · intro hd
    obtain ⟨p, hp, hlp, hup⟩ := tail9_v3_margin_gives_placed_prime hi hK
    exact hd p (Finset.mem_Ico.mpr ⟨hpos.symm ▸ hlp, hend.symm ▸ hup⟩) hp

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
