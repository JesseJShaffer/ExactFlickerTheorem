module

public import Goldbach.Research.JhObstruction.JhSix
public import Goldbach.Research.JhObstruction.JhNarrow
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


theorem six_squareless_single : JhSq 6 1 = 15 := by
  apply le_antisymm
  · obtain ⟨_,_,_,hm⟩ := first_gap_obstruction (W := 6) (h := 1) (by norm_num) (by norm_num)
    have hb := (first_obstruction (W := 6) (h := 1) (by norm_num) (by norm_num)).2.1
    rw [six_first_single] at hb
    exact le_of_not_gt fun he => hm 15 (by norm_num) he
      (gap_of_shell (n := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hb
  · rw [← six_first_single]
    exact Jh_le_JhSq (by norm_num) (by norm_num)

theorem six_live_after_nineteen (t : ℕ) (hl : 20 ≤ t) (hu : t < 49) :
    ¬ Blocked 6 t 2 := by
  have ha : ∃ r, r < 12 ∧ Nat.Prime (t * 6 + r) := by
    interval_cases t
    · exact ⟨7,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨7,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨7,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨5,by norm_num,by norm_num⟩
  obtain ⟨r,hr,hp⟩ := ha
  exact fun hb => hb _ (Finset.mem_Ico.mpr ⟨by linarith,by linarith⟩) hp

theorem six_squareless_dual : JhSq 6 2 = 49 := by
  obtain ⟨ht,hb,hg,hm⟩ := first_gap_obstruction (W := 6) (h := 2) (by norm_num) (by norm_num)
  apply le_antisymm
  · apply le_of_not_gt
    intro he
    apply hm 49 (by norm_num) he
      (gap_of_shell (n := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    intro x hx
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
    interval_cases x <;> norm_num
  · by_contra h
    rcases lt_trichotomy (JhSq 6 2) 19 with hl | hl | hl
    · exact six_live_pair_before_nineteen _ ht hl hb
    · rw [hl] at hg
      exact gap_excludes_square hg (x := 121) (Finset.mem_Ico.mpr (by norm_num)) 11 rfl
    · exact six_live_after_nineteen _ hl (lt_of_not_ge h) hb

theorem thirty_first_mark_contains_square : ¬ SquareGap 30 360 1 := by
  intro hg
  exact gap_excludes_square hg (x := 10816) (Finset.mem_Ico.mpr (by norm_num)) 104 rfl

/-- The same three-slot choice fixes 19 on the ordinary bank and
forces at least 23 when a square cannot be present. -/
theorem six_generated_floor : 19 ≤ Jh 6 2 ∧ 23 ≤ JhSq 6 2 := by
  have hw : 6 = (generatedStage 1).primorial := by
    rw [(generatedStage_invariant 1).2.2.1]
    exact genPrimeAt_small_values.2.2.2.1.symm
  have hn : Narrow 6 (genPrimeAt (1+1)) 2 7 {1,5,7} := by
    rw [genPrimeAt_small_values.2.1]
    norm_num [Narrow,Nat.Coprime,Finset.Nonempty]
  have he := generated_narrow_floor hw (by norm_num) hn
  have hc : ({1,5,7} : Finset ℕ).card = 3 := by simp
  have hp : genPrimeAt (1+3) = 11 := by rfl
  rw [hc,hp] at he
  exact ⟨(le_max_right _ _).trans he.1,(le_max_right _ _).trans he.2⟩

end

end ExactFlickerTheorem.Research.FirstWave
