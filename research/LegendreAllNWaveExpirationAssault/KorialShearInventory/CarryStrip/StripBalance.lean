import StripCore
import StripContact
import QuotaColumns
import QuotaBalance
import PairBalance
import PairRates
import PairBandRead
import LiftedSupply
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N M b : ℕ}

def stripRate (N b M : ℕ) : ℚ :=
  clippedRate (headRows N b) (stripKeys (gridRoot N) N M) (fun _ => 1) M / 3 +
  clippedRate (headRows N b) (stripKeys b (gridRoot N) M) (upperSign N) M / 5

theorem strip_cs (N b M : ℕ) :
    (stripRest N b M:ℚ)^2 ≤ stripRate N b M * stripCost N b M := by
  have hpos (a c : ℕ) (p) (h : p ∈ stripKeys a c M) := (mem_filter.mp h).2.pos
  have hnon (S : Finset ℕ) (f : ℕ → ℤ) : 0 ≤ clippedRate (headRows N b) S f M :=
    sum_nonneg fun _ _ => by positivity
  unfold stripRest stripCost stripRate
  push_cast
  exact cross_price
    (clipped_pair_square _ _ M (hpos (gridRoot N) N))
    (clipped_pair_square _ _ M (hpos b (gridRoot N)))
    (by positivity) (by positivity) (hnon _ _) (hnon _ _)

theorem strip_rate_le (hm : 1 ≤ M) (N b : ℕ) : stripRate N b M ≤ pairRate N b (gridRoot N) := by
  have h (a d : ℕ) (f : ℕ → ℤ) :
      clippedRate (headRows N b) (stripKeys a d M) f M ≤
        clippedRate (headRows N b) (gapPrimes a d) f M :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (strip_subset hm a d))
      (fun _ _ _ => by positivity)
  exact le_trans (add_le_add
    (div_le_div_of_nonneg_right (h _ _ _) (by norm_num))
    (div_le_div_of_nonneg_right (h _ _ _) (by norm_num))) (quota_rate_le N b M)

theorem strip_shell_floor (hb : N < (b+1)^3) (hm : 1 ≤ M) :
    let A := headRows N b
    let C := ∑ x ∈ A, missedLowerRepeats (gridRoot N) x
    (max 0 ((A.card:ℚ) - (A.filter Nat.Prime).card + C -
      stripContact N b M - stripStarts N b M))^2 ≤ stripRate N b M * stripCost N b M := by
  intro A C
  have h : (bandRead N b (gridRoot N):ℚ) + C = (A.filter Nat.Prime).card := by
    have he := band_read_terminal hb
    rw [←Nat.cast_sum] at he
    dsimp only [A,C]
    exact_mod_cast he
  have hd : (A.card:ℚ) ≤ bandRead N b (gridRoot N) + stripContact N b M +
      stripStarts N b M + stripRest N b M := by exact_mod_cast strip_balance hm N b
  apply le_trans _ (strip_cs N b M)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) (by linarith only [h,hd])) 2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
