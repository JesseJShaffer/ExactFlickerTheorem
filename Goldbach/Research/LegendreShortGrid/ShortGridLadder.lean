import Goldbach.Research.LegendreShortGrid.ShortSquareColumns
import Goldbach.Research.LegendreShortGrid.ShortSquareGrid
import Goldbach.Research.LegendreShortGrid.ShortGridCompare
import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreShortGrid.ShortBankEdges
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.JhObstruction.JhRelayAnchors
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralOuter
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N x b c : ℕ}

/-- Fixed physical address charge. The mask on the product grid will move,
    while this function and the cube cut stay fixed. -/
def gridCharge (N x : ℕ) :=
  (squareRemovedAt N 0 x).card - residualInClip N N x

def remainingGrid (N b : ℕ) := ∑ x ∈ headRows N b, gridCharge N x

theorem grid_charge_exact (hx : x ∈ shellSet N) :
    gridCharge N x + residualInClip N N x = (squareRemovedAt N 0 x).card := by
  apply Nat.sub_add_cancel
  by_cases hd : N < shellBank N x
  · rw [←large_bank_clip hx ((grid_root_le N).trans_lt hd),←outer_digit_set hx,
      ←square_removed_primes (Nat.zero_le _)]
    exact card_filter_le ..
  simp [residualInClip,hd]

theorem fixed_grid_column (hx : x ∈ headRows N b) :
    squareRemovedAt N b x = squareRemovedAt N 0 x := by
  have h (d : ℕ) (hd : d ∣ x) : isZRough b d :=
    fun _ hp hpx => (mem_filter.mp hx).2 _ hp (hpx.trans hd)
  have ht (d : ℕ) : isZRough 0 d := by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hp).1
    exact False.elim (by linarith only [hl,hu])
  ext d
  simp only [squareRemovedAt,squareRemoved,mem_filter,ht,true_and]
  exact ⟨fun hi => ⟨⟨hi.1.1,hi.1.2.2⟩,hi.2⟩,
    fun hi => ⟨⟨hi.1.1,h d hi.2,hi.1.2⟩,hi.2⟩⟩

/-- This identity has no lower bound on b. It includes all prior screens. -/
theorem fixed_grid_margin (N b : ℕ) :
    nonSquareGrid N b b + (headRows N (gridRoot N)).card =
      secondarySupply N b + remainingGrid N b := by
  have h : nonSquareGrid N b b = remainingGrid N b +
      ∑ x ∈ headRows N b, residualInClip N N x := by
    rw [non_square_transpose le_rfl,remainingGrid,←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [fixed_grid_column hx,grid_charge_exact (mem_filter.mp hx).1]
  rw [h,secondarySupply]
  ac_rfl

theorem remaining_grid_antitone (N : ℕ) : Antitone (remainingGrid N) := by
  intro b c hbc
  apply sum_le_sum_of_subset
  intro x hx
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hm,fun p hp => hr p ?_⟩
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans hbc⟩,hp⟩

theorem grid_first_owner_drop (N b : ℕ) :
    remainingGrid N b = remainingGrid N (b+1) +
      if (b+1).Prime then ∑ x ∈ strikeOn (headRows N b) (b+1), gridCharge N x else 0 := by
  rw [remainingGrid,remainingGrid,head_rows_step]
  split
  · rw [add_comm]
    exact (sum_filter_add_sum_filter_not (headRows N b) ((b+1) ∣ ·) (gridCharge N)).symm
  rw [add_zero]

theorem grid_ladder_increases (hbc : b ≤ c) :
    secondarySupply N b + nonSquareGrid N c c ≤
      secondarySupply N c + nonSquareGrid N b b := by
  linarith only [fixed_grid_margin N b,fixed_grid_margin N c,remaining_grid_antitone N hbc]

/-- At the last step each remaining composite pays precisely once. -/
theorem remaining_grid_terminal (hn : 1 ≤ N) :
    remainingGrid N (gridRoot N) + ((shellSet N).filter Nat.Prime).card =
      (headRows N (gridRoot N)).card := by
  let z := gridRoot N
  have hs := (Nat.le_mul_self N).trans (Nat.le_add_right (N*N) (2*N))
  have h1 : 1 ≤ z := le_icbrtNat_of_cube_le (by rw [one_pow]; exact hn.trans hs)
  have hb : N < (z+1)^3 := hs.trans_lt (icbrtNat_spec _).2
  have hsing : singletonTotal N z N = 0 := by
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨hm,hr⟩ := mem_filter.mp hx
    simp [singletonCost,(unit_bank_rough hm).mpr hr]
  have hempty (x : ℕ) : shortEdges N z x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro ⟨p,q⟩ he
    have hq := (digit_read (mem_product.mp (mem_filter.mp he).1).2).2.1
    exact hq.not_ge (short_below_cut hb he).2
  have hd := non_square_defect hb h1 le_rfl le_rfl
  have hu : unpaidShort N z z = 0 := by simp [unpaidShort,hempty]
  rw [hsing,hu] at hd
  linarith only [hd,fixed_grid_margin N z]

theorem early_grid_survival (hn : 1 ≤ N) (hc : c ≤ gridRoot N)
    (h : remainingGrid N c < (headRows N (gridRoot N)).card) : FirstWave.ShellPrime N := by
  have hp : 0 < ((shellSet N).filter Nat.Prime).card := by
    linarith only [h,remaining_grid_terminal hn,remaining_grid_antitone N hc]
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hi,pp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact ⟨p,pp,hl,by nlinarith only [hu]⟩

/-- The strict comparison at the early cut is the outstanding requirement. -/
theorem grid_ladder_reduction
    (h : ∀ N : ℕ, 30 ≤ N → remainingGrid N (icbrtNat N) < (headRows N (gridRoot N)).card) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro m hm
  rcases lt_or_ge m 30 with hsmall | hlarge
  · exact FirstWave.first_thirty_shells hm hsmall
  exact early_grid_survival hm
    (le_icbrtNat_of_cube_le ((icbrtNat_spec m).1.trans (by nlinarith)))
    (h m hlarge)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
