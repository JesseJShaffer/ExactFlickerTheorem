import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaCrossing.GammaAddress
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhRelayAnchors
import Goldbach.Research.JhObstruction.JhMarkRelay
import Topologies.PrimeModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar Topologies.PrimeModularSignatures

def railRows (N : ℕ) := (shellSet N).filter fun x => x%12 ∈ mod12UnitRailsFinset

/-- A row is charged once regardless of the number of second cells. -/
def repeatedRows (N : ℕ) := (railRows N).filter fun x => 1 < (railCells N x).card

def fullRows (N : ℕ) := (railRows N).filter fun x =>
  ∃ v ∈ railCells N x, x.Coprime (2*v.1*v.2)

variable {N x : ℕ}

theorem full_row_read (hx : x ∈ railRows N) :
    x ∈ fullRows N ↔ ∃ v ∈ railCells N x,
      (gammaEntry x v.1 v.2).num = ((2*v.1*v.2:ℕ):ℤ) ∧ (gammaEntry x v.1 v.2).den = x := by
  have hh := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1
  simp only [fullRows,mem_filter,hx,true_and,gamma_entry_full hh]

theorem crossover_exact (hn : 2 ≤ N) :
    fullRows N \ repeatedRows N = (shellSet N).filter Nat.Prime := by
  ext y
  rw [mem_sdiff,mem_filter]
  constructor
  · rintro ⟨h,hc⟩
    obtain ⟨hm,hu⟩ := mem_filter.mp h
    obtain ⟨hx,hr⟩ := mem_filter.mp hm
    exact ⟨hx,(rail_cell_read hx hn hr).mp ((single_rail_card hx).mpr
      ⟨hu,le_of_not_gt fun e => hc (mem_filter.mpr ⟨hm,e⟩)⟩)⟩
  rintro ⟨hy,hp⟩
  have hr := prime_mod_twelve_mem_unitRails hp (by nlinarith [(mem_Ioc.mp hy).1])
  have hm : y ∈ railRows N := mem_filter.mpr ⟨hy,hr⟩
  obtain ⟨hu,hc⟩ := (single_rail_card hy).mp ((rail_cell_read hy hn hr).mpr hp)
  exact ⟨mem_filter.mpr ⟨hm,hu⟩,fun h => hc.not_gt (mem_filter.mp h).2⟩

theorem crossover_balance (hn : 2 ≤ N) :
    ((shellSet N).filter Nat.Prime).card + (fullRows N ∩ repeatedRows N).card =
      (fullRows N).card := by
  rw [←crossover_exact hn,card_sdiff_add_card_inter]

theorem crossover_sufficient (hn : 2 ≤ N)
    (h : (repeatedRows N).card < (fullRows N).card) : FirstWave.ShellPrime N := by
  have hu : (fullRows N ∩ repeatedRows N).card ≤ (repeatedRows N).card :=
    card_le_card inter_subset_right
  have hp : 0 < ((shellSet N).filter Nat.Prime).card := by
    linarith only [hu,h,crossover_balance hn]
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hi,he⟩ := mem_filter.mp hp
  exact ⟨p,he,(mem_Ioc.mp hi).1,by nlinarith [(mem_Ioc.mp hi).2]⟩

/-- This is a sufficient geometric inequality. Its all-shell premise is open. -/
theorem crossover_reduction
    (h : ∀ N : ℕ, 30 ≤ N → (repeatedRows N).card < (fullRows N).card) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro N hn
  rcases lt_or_ge N 30 with hs|hs
  · exact FirstWave.first_thirty_shells hn hs
  exact crossover_sufficient (by linarith) (h N hs)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
