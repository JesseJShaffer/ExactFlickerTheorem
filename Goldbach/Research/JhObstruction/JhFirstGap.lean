module

public import Goldbach.Research.JhObstruction.JhNarrow
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


open Topologies.CoordinateGridTopology

/-- At width 2D, the first possible start is delayed by the square
carry on the slot of D². The right endpoint itself is outside. -/
def gapDelay (W D : ℕ) := Nat.sqrt (W - (D*D)%W - 1)

def gapStart (W h D : ℕ) := waveIndex0 W (D*D) + h * gapDelay W D + 1

theorem gap_delay_cut {W D : ℕ} (hw : 0 < W) :
    let s := gapDelay W D
    (D*D)%W + s*s < W ∧ W ≤ (D*D)%W + (s+1)*(s+1) := by
  let R := (D*D)%W
  let s := gapDelay W D
  have hr : R < W := Nat.mod_lt _ hw
  have he : W-R-1 + 1 = W-R := Nat.sub_add_cancel (Nat.sub_pos_of_lt hr)
  have h0 : s*s ≤ W-R-1 := Nat.sqrt_le _
  have h1 : W-R-1 < (s+1)*(s+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self s)
  change R + s*s < W ∧ W ≤ R + (s+1)*(s+1)
  constructor <;> linarith [Nat.sub_add_cancel hr.le]

theorem shifted_square_mark {W h D : ℕ} (hw : 0 < W) (hd : 2*D = h*W) (j : ℕ) :
    (D+j)*(D+j) = (waveIndex0 W (D*D) + h*j)*W + (D*D)%W + j*j := by
  have he := ofGridCoord_toGridCoord hw (D*D)
  change W*waveIndex0 W (D*D)+(D*D)%W = D*D at he
  nlinarith [congrArg (· * j) hd]

theorem first_mark_gap {W h D : ℕ} (hw : 0 < W) (hh : 0 < h) (hd : 2*D = h*W) :
    SquareGap W (gapStart W h D) h ∧ ∀ t, SquareGap W t h → gapStart W h D ≤ t := by
  let s := gapDelay W D
  let A := waveIndex0 W (D*D)
  let R := (D*D)%W
  obtain ⟨hl,hu⟩ := gap_delay_cut (D := D) hw
  change R + s*s < W at hl
  change W ≤ R + (s+1)*(s+1) at hu
  constructor
  · apply gap_of_shell (n := D+s) _ _ hh hw
    · change (D+s)*(D+s) < (A+h*s+1)*W
      have he := shifted_square_mark hw hd s
      change (D+s)*(D+s) = (A+h*s)*W + R + s*s at he
      nlinarith
    · change (A+h*s+1+h)*W ≤ (D+s+1)*(D+s+1)
      have he := shifted_square_mark hw hd (s+1)
      change _ = (A+h*(s+1))*W + R + (s+1)*(s+1) at he
      nlinarith
  · intro t hg
    generalize hn : Nat.sqrt (t*W) = N at *
    have ht := hg.1
    have ht' := hg.2
    rw [hn] at ht ht'
    have hdn : D ≤ N := by nlinarith
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hdn
    have he := shifted_square_mark hw hd j
    change _ = (A+h*j)*W + R + j*j at he
    have hj : A+h*j+1 ≤ t :=
      Nat.lt_of_mul_lt_mul_right (by nlinarith : (A+h*j)*W < t*W)
    have he' := shifted_square_mark hw hd (j+1)
    change _ = (A+h*(j+1))*W + R + (j+1)*(j+1) at he'
    have hc : W ≤ R + (j+1)*(j+1) := by nlinarith [Nat.mul_le_mul_right W hj]
    have hs : s ≤ j := le_of_not_gt fun h => hl.not_ge
      (hc.trans (Nat.add_le_add_left (Nat.mul_self_le_mul_self h) R))
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left h hs) A) 1) hj

theorem gap_obstruction_floor {W h D : ℕ} (hw : 2 ≤ W) (hh : 0 < h) (hd : 2*D = h*W) :
    gapStart W h D ≤ JhSq W h :=
  (first_mark_gap (by linarith : 0 < W) hh hd).2 _ (first_gap_obstruction hw hh).2.2.1

theorem generated_gap_floors (n : ℕ) :
    let W := (generatedStage n).primorial
    W + 2*Nat.sqrt (W-1) + 1 ≤ JhSq W 2 ∧ gapStart W 3 (3*(W/2)) ≤ JhSq W 3 := by
  let W := (generatedStage n).primorial
  have hw : 2 ≤ W := (stage_floor n).1
  have he : 2*(W/2) = W := Nat.mul_div_cancel' (generated_even n)
  have ha := gap_obstruction_floor hw (by norm_num : 0 < 2) (D := W) rfl
  rw [gapStart,gapDelay,waveIndex0,Nat.mul_div_cancel _ (by linarith : 0 < W),
    Nat.mul_mod_left,Nat.sub_zero] at ha
  exact ⟨ha,gap_obstruction_floor hw (by norm_num) (by linarith)⟩

end

end ExactFlickerTheorem.Research.FirstWave
