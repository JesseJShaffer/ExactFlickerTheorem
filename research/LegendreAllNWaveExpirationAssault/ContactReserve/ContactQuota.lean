import ContactTiles
import ContactScale
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootOverlap
import LagScale
import ReciprocalPhaseDepth
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave CubicRSCTrapezoidGrammar

def contactRead (N W M : ℕ) :=
  contactExposed (contactWindow N) (phaseHead N) (contactTop N) W M

def contactRoom (N W k M : ℕ) : Prop :=
  16*k*M*W.totient ≤ contactDepth N

variable {N k M W : ℕ}

/-- Both ends of each cofactor slot are charged at once. -/
theorem contact_cost (hn : 0 < N)
    (hp : lagScale N * (gapPrimes (phaseHead N) (contactTop N)).card ≤ 7 * contactTop N)
    (he : contactTop N * contactDepth N ≤ N) (h : contactRoom N W k M) :
    k*lagScale N * (2*M*((gapPrimes (phaseHead N) (contactTop N)).card * W.totient)) < N := by
  have h1 := Nat.mul_le_mul_right (k*2*M*W.totient) hp
  have h2 := Nat.mul_le_mul_left (contactTop N) h
  linarith only [h1,h2,he,hn]

theorem contact_read_price (hy : contactTop N ≤ N) (hw : contactRuler (phaseHead N) W)
    (hp : k*lagScale N * (2*M*((gapPrimes (phaseHead N) (contactTop N)).card * W.totient)) < N) :
    let P := ((contactWindow N).filter Nat.Prime).card
    P ≤ (contactRead N W M).card ∧ k*lagScale N*((contactRead N W M).card - P) < N := by
  intro P
  obtain ⟨h1,h2⟩ := contact_tile_bounds (N:=N) (Subset.refl _) hy hw M
  refine ⟨h1,lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hp⟩
  rw [Nat.sub_le_iff_le_add,add_comm]
  exact h2

theorem contact_prime_read (hb : phaseHead N ≤ N) :
    (contactWindow N).filter Nat.Prime = (shellSet N).filter Nat.Prime := by
  ext x
  refine ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩,?_⟩
  intro h
  obtain ⟨hx,hp⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨prime_in_window hx hp hb _,hp⟩

theorem contact_window_alive (hp : 0 < ((contactWindow N).filter Nat.Prime).card) :
    ShellPrime N := by
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨hs,ht⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp hs).1
  exact ⟨x,ht,ha,by nlinarith only [hb]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
