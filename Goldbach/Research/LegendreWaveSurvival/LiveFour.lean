import Goldbach.Research.LegendreWaveSurvival.TurnSeed
import Goldbach.Research.JhObstruction.JhNarrow
import Goldbach.Research.JhObstruction.JhCapacity
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhSquareGap
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave PrimePulseGenerator.RecursivePrimeWaveBankPromotion

theorem stage_turns {n : ℕ} (hn : 3 ≤ n) : 210 ∣ genPrimorial n := by
  induction n, hn using Nat.le_induction with
  | base => rw [genPrimeAt_small_values.2.2.2.2.2]
  | succ n _ ih => rw [genPrimorial_succ]; exact dvd_mul_of_dvd_right ih _

/-- Half-open physical blocks, for every generated stage and every run length. -/
theorem four_live {n t h : ℕ} (hn : 3 ≤ n) (ht : 1 ≤ t) (hu : t ≤ 4*h) :
    ¬ Blocked (genPrimorial n) t h := by
  have hw := genPrimorial_two_le n
  rcases le_total t h with he|he
  · exact initial_waves_live hw ht he
  obtain ⟨b,hb⟩ := stage_turns hn
  rw [hb] at hw ⊢
  have hp : 0 < b := by linarith
  have hi : 1 ≤ t*b := Nat.mul_pos ht hp
  have hl : h*b ≤ t*b := Nat.mul_le_mul_right _ he
  have hh : t*b ≤ 4*(h*b) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hu
  obtain ⟨p,ha,hc,hd⟩ := firstTurn1 _ _ hi hl hh
  have hs : p < 210*(t*b+h*b) := by
    refine lt_of_le_of_ne hc ?_
    intro e
    rw [e] at hd
    exact Nat.not_prime_mul (by norm_num) (by nlinarith) hd
  intro hm
  exact hm p (Finset.mem_Ico.mpr ⟨by nlinarith only [ha],by nlinarith only [hs]⟩) hd

theorem first_four_bound {n h : ℕ} (hn : 3 ≤ n) (hh : 0 < h) :
    4*h + 1 ≤ Jh (genPrimorial n) h ∧ 4*h + 1 ≤ JhSq (genPrimorial n) h := by
  have he := first_lower_bound (genPrimorial_two_le n) hh (L := 4*h+1)
    (fun _ ht hu => four_live hn ht (Nat.le_of_lt_succ hu))
  exact ⟨he,he.trans (Jh_le_JhSq (genPrimorial_two_le n) hh)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
