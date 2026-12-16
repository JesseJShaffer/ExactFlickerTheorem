import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.JhObstruction.JhRelayAnchors

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x r : ℕ}

def conicScreen (N r : ℕ) := (railRows N).filter (isZRough r)

def conicFirst (N r : ℕ) := ∑ x ∈ conicScreen N r, (fullCells N x).card

def conicBill (N r : ℕ) :=
  ∑ x ∈ conicScreen N r, (fullCells N x).card * ((railCells N x).card - 1)

/-- The second point can have a contracted denominator.
This charges a power with one primitive representation and a second scaled one. -/
theorem conic_point_price (hn : 2 ≤ N) (hx : x ∈ railRows N) :
    (fullCells N x).card ≤ (if x.Prime then 1 else 0) +
      (fullCells N x).card * ((railCells N x).card - 1) := by
  by_cases hm : 1 < (railCells N x).card
  · exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hm)).trans (Nat.le_add_left ..)
  have h := le_of_not_gt hm
  by_cases hz : (fullCells N x).card = 0
  · exact hz.trans_le (Nat.zero_le _)
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have hp := (rail_cell_read hi hn hr).mp
    ((single_rail_card hi).mpr ⟨⟨v,mem_filter.mp hv⟩,h⟩)
  rw [ite_eq_left hp]
  exact ((card_le_card (filter_subset ..)).trans h).trans (Nat.le_add_right ..)

theorem conic_mixed_floor (hn : 2 ≤ N) (r : ℕ) :
    conicFirst N r ≤ ((shellSet N).filter Nat.Prime).card + conicBill N r := by
  have h := sum_le_sum (s := conicScreen N r)
    (fun x hx => conic_point_price hn (mem_filter.mp hx).1)
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  apply h.trans
  apply Nat.add_le_add_right
  exact card_le_card (filter_subset_filter _ (fun _ hx =>
    (mem_filter.mp (mem_filter.mp hx).1).1))

theorem conic_pair_reduction
    (h : ∀ N : ℕ, 30 ≤ N → conicBill N N.sqrt < conicFirst N N.sqrt) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro N hN
  rcases lt_or_ge N 30 with hl|hl
  · exact FirstWave.first_thirty_shells hN hl
  have hp : 0 < ((shellSet N).filter Nat.Prime).card := by
    linarith only [conic_mixed_floor (by linarith : 2 ≤ N) N.sqrt,h N hl]
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hi,he⟩ := mem_filter.mp hp
  exact ⟨p,he,(mem_Ioc.mp hi).1,by nlinarith [(mem_Ioc.mp hi).2]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
