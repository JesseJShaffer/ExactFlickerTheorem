module

public import Goldbach.Research.JhObstruction.JhHeadPromotion
public import Goldbach.Research.JhObstruction.JhOptionC
public import Goldbach.Research.FLogCurves.HeadScales
public import Goldbach.Research.FLogCurves.ReciprocalRungs
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open FLogPLogGLogCurves
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open ExactSpecies.RSC_canonicalDefinitions

/-- Select by the physical address without a search limit on the stage. -/
theorem m6_stage_at {d b N : ℕ} (hd : 0 < d) (hl : d * genPrimorial b ≤ 2*N) :
    let n := plog (2*N/d) - 1
    b ≤ n ∧ plog (2*N/d) = n+1 ∧
    d^2 * genPrimorial n ^ 2 ≤ 4*N^2 ∧
    4*N^2 < d^2 * (genPrimeAt (n+1) * genPrimorial n) ^ 2 := by
  have hu : genPrimorial b ≤ 2*N/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
  have hx := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le b)) hu
  rw [generated_mark] at hu
  have hp := (plog_galois hx _).mp hu
  have he := (Nat.sub_add_cancel (show 1 ≤ plog (2*N/d) by linarith)).symm
  exact ⟨Nat.le_sub_of_add_le hp, he, (relay_square_iff hd _ _).mp he⟩

theorem m6_stage_pass {d n : ℕ} (hd : 0 < d) :
    StagePass d n ↔ ∀ N, plog (2*N/d) = n+1 →
      markStart (genPrimorial n) N < JhSq (genPrimorial n) (markHeight (genPrimorial n) N) := by
  constructor
  · intro step N ha
    obtain ⟨hl,hu⟩ := (relay_stage_iff hd n N).mp ha
    exact step N hl hu
  · exact fun step N hl hu => step N ((relay_stage_iff hd n N).mpr ⟨hl,hu⟩)

/-- Read both square cuts on X², including the reciprocal rung at X. -/
theorem m6_address_scales {d N n : ℕ} (hd : 0 < d) (ha : plog (2*N/d) = n+1) :
    let X := 2*N/d
    ⌊pLogQ X⌋₊ = n+1 ∧ ⌊sqPlogQ (X^2 : ℕ)⌋₊ = n+1 ∧
    ⌊sqFlogQ (X^2 : ℕ)⌋₊ = ⌊fLogQ X⌋₊ ∧ n+2 ≤ ⌊fLogQ X⌋₊ ∧
    1 + gLogQ (⌊fLogQ X⌋₊ + 1) < 1/(X:ℚ) ∧ 1/(X:ℚ) ≤ 1 + gLogQ ⌊fLogQ X⌋₊ := by
  have hl := ((relay_stage_iff hd _ _).mp ha).1
  have hx : 0 < 2*N/d :=
    lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n))
      ((Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm]))
  obtain ⟨hf,hp,_,_,_,hl',hg⟩ := five_ruler_read hx
  obtain ⟨_,_,hs,ht,_⟩ := five_ruler_read (pow_pos hx 2)
  rw [hp,ha] at hl'
  exact ⟨hp.trans ha,ht.trans ((sqPlog_square _).trans ha),
    hs.trans ((sqFlog_square _).trans hf.symm),hl',hg⟩

/-- Keep the individual P-k index of each actual board address. -/
theorem m6_board_birth {n t h x k : ℕ} (ht : 1 ≤ t)
    (hx : x ∈ board (generatedStage n).primorial t h) (hk : IsPurePk k x) :
    let W := genPrimorial n
    k ≤ plog (W*x) - (n+1) ∧ k ≤ plog (W*((t+h)*W-1)) - (n+1) := by
  have hb := (birth_ceiling_iff (show 0 < x from hk.1) n k).mp (pure_k_birth ht hx hk)
  rw [(generatedStage_invariant n).2.2.1] at hx
  obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hx
  exact ⟨hb,pure_k_ceiling hk hc (Nat.le_sub_one_of_lt (Finset.mem_Ico.mp ha).2)⟩

/-- Freeze a larger z, or use the minimal cube cut. The two prices
    refer to the same board and retain the same spill multiplicities. -/
theorem m6_block_head {n t h y z R : ℕ} (hr : 0 < R) (hn : plog (R^6) ≤ n)
    (ht : genPrimorial n ≤ t) (hh : 1 ≤ h) (hy : y ≤ (genPrimorial n).sqrt)
    (hz : icbrtNat ((t+h)*genPrimorial n-1) ≤ z) :
    let W := genPrimorial n
    let q := genPrimeAt (n+1)
    R*y ≤ z ∧ (headBill W t h q z y < headSupply W t h q z ↔
      headSpill W t h q z y < blockPure W t h) := by
  have hs := (stage_head_separation hr hn ht hh hy).trans hz
  have hyz := (Nat.le_mul_of_pos_left y hr).trans hs
  have hc := (icbrtNat_spec ((t+h)*genPrimorial n-1)).2.trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ hz) 3)
  rw [pow_succ, pow_two] at hc
  exact ⟨hs,cofactor_head_pass_iff (generatedStage_invariant n).2.2.1.symm
    (le_trans (by norm_num : 1 ≤ 2) ((genPrimorial_two_le n).trans ht)) hc hyz⟩

theorem m6_mark_head {d R n N h y : ℕ} (hd : 2 ≤ d) (ha : plog (2*N/d) = n+1)
    (hr : 0 < R) (hn : plog (R^6) ≤ n) (hh : 1 ≤ h) (hy : y ≤ (genPrimorial n).sqrt) :
    let W := genPrimorial n
    R*y ≤ icbrtNat ((markStart W N + h)*W-1) := by
  simpa only [markStart,waveIndex0,pow_two] using relay_head_separation hd ha hr hn hh hy

/-- A successful old certificate promotes at the exact same endpoint.
    The new head and cube cut may both rise. -/
theorem m6_promoted_pass {n t h y Y z Z : ℕ} (ht : 1 ≤ t)
    (hy : y ≤ z) (hY : Y ≤ Z) (hyy : y ≤ Y) (hzz : z ≤ Z) :
    let W := genPrimorial n
    let q := genPrimeAt (n+1)
    icbrtNat ((t+h)*(q*W)-1) ≤ z →
    headBill W (t*q) (h*q) q z y < headSupply W (t*q) (h*q) q z →
    headBill (genPrimorial (n+1)) t h (genPrimeAt (n+2)) Z Y <
      headSupply (genPrimorial (n+1)) t h (genPrimeAt (n+2)) Z := by
  dsimp only
  intro hz hp
  have hc := (icbrtNat_spec _).2.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hz) 3)
  rw [(promoted_marks _ _ _ _).2,pow_succ,pow_two] at hc
  have hm := promoted_margin (generatedStage_invariant n).2.2.1.symm ht hy hY hyy hzz hc
  dsimp only at hm
  rw [genPrimorial_succ]
  linarith

end

end ExactFlickerTheorem.Research.FirstWave
