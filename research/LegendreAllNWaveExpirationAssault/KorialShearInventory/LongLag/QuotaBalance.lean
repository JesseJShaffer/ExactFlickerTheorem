import QuotaColumns
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import LagClipped
import PairBalance
import PairRates
import PairBandRead
import LiftedSupply
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def quotaStarts (N b M : ℕ) :=
  clippedHits (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) M +
  clippedHits (headRows N b) (gapPrimes b (gridRoot N)) (upperSign N) M

def quotaRest (N b M : ℕ) :=
  clippedTail (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) M +
  clippedTail (headRows N b) (gapPrimes b (gridRoot N)) (upperSign N) M

def quotaRate (N b M : ℕ) : ℚ :=
  clippedRate (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) M / 3 +
  clippedRate (headRows N b) (gapPrimes b (gridRoot N)) (upperSign N) M / 5

def quotaCost (N b M : ℕ) :=
  3 * clippedSquare (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) M +
  5 * clippedSquare (headRows N b) (gapPrimes b (gridRoot N)) (upperSign N) M

theorem quota_first_hits (N b M : ℕ) :
    quotaStarts N b M ≤ firstHits (headRows N b) (gapPrimes 0 N) M := by
  refine le_trans (Nat.add_le_add
    (clipped_head_le _ _ _ (f:=fun _ => 1) (fun _ => le_rfl))
    (clipped_head_le _ _ _ (f:=upperSign N) (fun _ => sub_le_self _ (Int.natCast_nonneg _)))) ?_
  have hd : Disjoint (gapPrimes (gridRoot N) N) (gapPrimes b (gridRoot N)) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (mem_Ioc.mp (mem_filter.mp hp).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hq).1).2
  unfold firstHits
  rw [←sum_union hd]
  apply sum_le_sum_of_subset
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨h,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,(mem_Ioc.mp h).2⟩,hp⟩
  obtain ⟨h,hp⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,(mem_Ioc.mp h).2.trans (grid_root_le N)⟩,hp⟩

theorem quota_balance (N b M : ℕ) :
    ((headRows N b).card:ℤ) ≤ bandRead N b (gridRoot N) + quotaStarts N b M + quotaRest N b M := by
  have h := clipped_total (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) M
  have h' := clipped_total (headRows N b) (gapPrimes b (gridRoot N)) (upperSign N) M
  rw [←band_read_split b (grid_root_le N),quotaStarts,quotaRest,Nat.cast_add,Nat.cast_add]
  linarith only [h,h']

theorem quota_rate_le (N b M : ℕ) : quotaRate N b M ≤ pairRate N b (gridRoot N) :=
  add_le_add (div_le_div_of_nonneg_right (clipped_rate_le _ _ _ _) (by norm_num))
    (div_le_div_of_nonneg_right (clipped_rate_le _ _ _ _) (by norm_num))

theorem quota_cs (N b M : ℕ) :
    (quotaRest N b M:ℚ)^2 ≤ quotaRate N b M * quotaCost N b M := by
  have hpos (a c : ℕ) (p) (h : p ∈ gapPrimes a c) := (mem_filter.mp h).2.pos
  have hnon (S : Finset ℕ) (f : ℕ → ℤ) : 0 ≤ clippedRate (headRows N b) S f M :=
    sum_nonneg fun _ _ => by positivity
  unfold quotaRest quotaCost quotaRate
  push_cast
  exact cross_price
    (clipped_pair_square _ _ M (hpos (gridRoot N) N))
    (clipped_pair_square _ _ M (hpos b (gridRoot N)))
    (by positivity) (by positivity) (hnon _ _) (hnon _ _)
/-- Finite form using the measured heads, valid without any size condition on N or M. -/
theorem quota_shell_floor {N b : ℕ} (hb : N < (b+1)^3) (M : ℕ) :
    let A := headRows N b
    let C := ∑ x ∈ A, missedLowerRepeats (gridRoot N) x
    (max 0 ((A.card:ℚ) - (A.filter Nat.Prime).card + C - quotaStarts N b M))^2 ≤
      quotaRate N b M * quotaCost N b M := by
  intro A C
  have h : (bandRead N b (gridRoot N):ℚ) + C = (A.filter Nat.Prime).card := by
    have he := band_read_terminal hb
    rw [←Nat.cast_sum] at he
    dsimp only [A,C]
    exact_mod_cast he
  have hd : (A.card:ℚ) ≤ bandRead N b (gridRoot N) + quotaStarts N b M + quotaRest N b M := by
    exact_mod_cast quota_balance N b M
  apply le_trans _ (quota_cs N b M)
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) (by linarith only [h,hd])) 2


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
