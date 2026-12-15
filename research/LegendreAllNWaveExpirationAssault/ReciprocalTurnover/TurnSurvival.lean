import TurnPulse
import TurnFloor
import TurnShell
import TurnReturn
import TurnSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

/-- The single-strike score minus the exact adverse two-strike price. -/
def placedFloor (W N b : ℕ) : ℤ :=
  (∑ x ∈ pulse1Survivors W N b, placedScore N b x) - (splitSlots N W b).card

variable {N W b : ℕ}

theorem placed_floor_le (hW : 2 ∣ W) (hb : N < (b+1)^3) (h1 : 1 ≤ b)
    (hw : b ≤ N.sqrt) :
    placedFloor W N b ≤ (((pulse1Survivors W N b).filter Nat.Prime).card : ℤ) := by
  let A := pulse1Survivors W N b
  have hd (x : ℕ) (hx : x ∈ A) :
      placedScore N b x ≤ (if x.Prime then (1:ℤ) else 0) +
        if 1 < (struckLabels (gapPrimes b N.sqrt) x).card ∧ tileValue N x < 0 then 1 else 0 := by
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    obtain ⟨hs,hc⟩ := mem_filter.mp hx
    rw [placed_score_exact hs hr hb h1 hw]
    exact first_order_lower hs hc hW hr hb hw
  have he := sum_le_sum hd
  simp only [sum_add_distrib,sum_boole] at he
  rw [placedFloor,sub_le_iff_le_add,← split_loss_exact hW hb hw]
  exact he

theorem cube_turn_parameters (hn : 2 ≤ N) :
    1 ≤ icbrtNat N ∧ icbrtNat N ≤ N.sqrt ∧ N < (icbrtNat N+1)^3 := by
  have h := icbrtNat_spec N
  have h1 : 1 ≤ icbrtNat N := le_icbrtNat_of_cube_le (by norm_num; linarith)
  exact ⟨h1,Nat.le_sqrt.mpr ((show icbrtNat N * icbrtNat N ≤ icbrtNat N ^ 3 by
    rw [pow_succ,sq]; exact Nat.le_mul_of_pos_right _ h1).trans h.1),h.2⟩

theorem placed_floor_turn (hn : 2 ≤ N) :
    2 * placedFloor 2 N (icbrtNat N) ≤ turnRead N (icbrtNat N) (unitShell 2 N) := by
  obtain ⟨h1,hw,hb⟩ := cube_turn_parameters hn
  rw [cube_turn_count hn]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℤ) ≤ 2)
  refine (placed_floor_le (dvd_refl 2) hb h1 hw).trans (Int.ofNat_le.mpr (card_le_card ?_))
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,hp⟩

theorem placed_floor_survival (hn : 2 ≤ N)
    (h : (splitSlots N 2 (icbrtNat N)).card <
      (∑ x ∈ pulse1Survivors 2 N (icbrtNat N), placedScore N (icbrtNat N) x)) :
    ShellPrime N := by
  have hl : 0 < placedFloor 2 N (icbrtNat N) := sub_pos.mpr h
  exact (shell_turn_iff hn).mpr ((mul_pos (by norm_num : (0:ℤ) < 2) hl).trans_le
    (placed_floor_turn hn))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
