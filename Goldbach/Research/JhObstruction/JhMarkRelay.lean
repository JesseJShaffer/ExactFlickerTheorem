module

public import Goldbach.Research.JhObstruction.JhShellGrid
public import Goldbach.Research.JhObstruction.JhSquareGap
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


/-- Exact shell conclusion returned by #172. -/
def ShellPrime (N : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ N*N < p ∧ p < (N+1)*(N+1)

theorem JhSq_height_mono {W h k : ℕ} (hw : 2 ≤ W) (hh : 0 < h) (hle : h ≤ k) :
    JhSq W h ≤ JhSq W k := by
  obtain ⟨ht,hb,hg,_⟩ := first_gap_obstruction hw (hh.trans_le hle)
  have he := Nat.mul_le_mul_right W (Nat.add_le_add_left hle (JhSq W k))
  apply le_of_not_gt
  intro hlt
  apply (first_gap_obstruction hw hh).2.2.2 _ ht hlt ⟨hg.1,he.trans hg.2⟩
  intro x hx
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
  exact hb x (Finset.mem_Ico.mpr ⟨hl,hu.trans_le he⟩)

/-- A single live subwave suffices. Square exclusion is constructed
from the fitted endpoints before invoking the obstruction minimum. -/
theorem marked_shell_prime {W N h : ℕ} (hw : 2 ≤ W) (hh : 0 < h)
    (hfit : h ≤ markHeight W N) (hJ : markStart W N < JhSq W h) :
    ShellPrime N := by
  have hw' : 0 < W := by linarith
  obtain ⟨hl,hu⟩ := mark_fit hw' hh hfit
  have hg := gap_of_shell hl hu hh hw'
  have hn := (first_gap_obstruction hw hh).2.2.2 _ (Nat.succ_pos _) hJ hg
  have hex : ∃ i < h, ¬ waveIsDead W 0 (markStart W N + i) := by
    by_contra hd
    apply hn
    apply (blocked_iff_waves hw').mpr
    exact fun i hi => by_contra fun he => hd ⟨i,hi,he⟩
  obtain ⟨i,hi,hi'⟩ := hex
  apply live_frame_to_legendre _ _ hi'
  · rw [add_zero]
    exact hl.trans_le (Nat.mul_le_mul_right W (Nat.le_add_right _ _))
  · rw [add_zero]
    exact (Nat.mul_le_mul_right W (by linarith : markStart W N + i + 1 ≤ markStart W N + h)).trans hu

/-- k is twice the width in units of W, rounded down. The final N in
this half-band is floor(((k+1)W-1)/2). -/
def lastRoot (W k : ℕ) := ((k+1)*W-1)/2

def HalfBandPass (W k : ℕ) : Prop :=
  markStart W (lastRoot W k) < JhSq W (k-1)

theorem markStart_mono {W M N : ℕ} (he : M ≤ N) : markStart W M ≤ markStart W N :=
  Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_self_le_mul_self he)) 1

theorem half_band_pass {W N k : ℕ} (hw : 2 ≤ W) (hk : 2 ≤ k)
    (hl : k*W ≤ 2*N) (hu : 2*N < (k+1)*W) (hb : HalfBandPass W k) :
    markStart W N < JhSq W (markHeight W N) := by
  have he : N ≤ lastRoot W k := by
    unfold lastRoot
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
    rw [mul_comm]
    exact Nat.le_sub_one_of_lt hu
  have hpos : 0 < k-1 := Nat.sub_pos_of_lt hk
  have hf : k-1 ≤ markHeight W N := half_width_fit (by linarith) (by
    rw [Nat.sub_add_cancel (show 1 ≤ k by linarith)]; exact hl)
  exact ((markStart_mono he).trans_lt hb).trans_le (JhSq_height_mono hw hpos hf)

/-- The original integer-width version uses height 2m-1 even when
the carry would allow another complete wave. -/
theorem integer_band_pass {W N m : ℕ} (hw : 2 ≤ W) (hm : 1 ≤ m)
    (hl : m*W ≤ N) (hu : N < (m+1)*W)
    (hb : markStart W ((m+1)*W-1) < JhSq W (2*m-1)) :
    markStart W N < JhSq W (markHeight W N) := by
  have hpos := Nat.sub_pos_of_lt (show 1 < 2*m by linarith)
  exact ((markStart_mono (Nat.le_sub_one_of_lt hu)).trans_lt hb).trans_le
    (JhSq_height_mono hw hpos (option_c_fit (by linarith) hm hl))

/-- A usable target with no square at the first address of the block.
Monotonicity in h also allows shorter certificates at a given start. -/
theorem exact_height_pass_iff {W N : ℕ} (hw : 2 ≤ W) (hn : W ≤ N) :
    markStart W N < JhSq W (markHeight W N) ↔
    ∃ h, 0 < h ∧ h ≤ markHeight W N ∧ markStart W N < JhSq W h := by
  have hf : 1 ≤ markHeight W N := half_width_fit (by linarith) (by linarith)
  exact ⟨fun h => ⟨_,hf,le_rfl,h⟩,
    fun ⟨_,hh,he,hJ⟩ => hJ.trans_le (JhSq_height_mono hw hh he)⟩

end

end ExactFlickerTheorem.Research.FirstWave
