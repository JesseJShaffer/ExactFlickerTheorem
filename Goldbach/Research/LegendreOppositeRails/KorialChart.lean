import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreKorialRows.KorialStep
import Goldbach.Research.LegendreOppositeRails.OppositeReturn
import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.LegendreConicPairs.PairTiles
import ExactSpecies.FourRailPrimeSpecies
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock ExactSpecies.FourRailPrimeSpecies
variable {N b x p j : ℕ}

/-- All marks through the square head. Above it take only the opposite
rails for the physical parent. The set depends on x only through x % 12. -/
def bundleBank (N b x : ℕ) := (gapPrimes b N).filter fun p => p ≤ N.sqrt ∨ ¬railAccept x p

def bundleStrikes (N b x : ℕ) := (bundleBank N b x).filter (· ∣ x)

def bundleClear (N b : ℕ) := (bundleRows N b).filter fun x => bundleStrikes N b x = ∅

theorem bundle_prime (hp : p ∈ bundleBank N b x) : b < p ∧ p ≤ N ∧ p.Prime := by
  obtain ⟨h,g⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2,g⟩

theorem bundle_unit (hb : 3 ≤ b) (hx : x ∈ bundleRows N b) : x ∈ railRows N := by
  obtain ⟨hi,hs⟩ := mem_filter.mp hx
  have h (p : ℕ) (hp : p.Prime) (hl : p ≤ 3) : ¬p ∣ x :=
    fun hd => ((above_bank_iff.mp hs) p hp hd).not_ge (hl.trans hb)
  refine mem_filter.mpr ⟨hi,rough_purePk_mod12_rail_determined_by_factors ?_⟩
  rw [show 6=2*3 by rfl,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (h 2 Nat.prime_two (by norm_num))).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (h 3 Nat.prime_three le_rfl)).symm⟩

theorem bundle_above_head (hs : b ≤ N.sqrt) (hx : x ∈ conicScreen N N.sqrt) :
    bundleStrikes N b x = oppositeMarks x := by
  rw [bundleStrikes,bundleBank,oppositeMarks,conic_sources hx]
  have h := above_bank_iff.mp (mem_filter.mp hx).2
  ext p
  simp only [mem_filter,gapPrimes,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨⟨_,hn⟩,hp⟩,hr⟩,hd⟩
    have hl := h p hp hd
    exact ⟨⟨⟨⟨hl,hn⟩,hp⟩,hd⟩,hr.resolve_left hl.not_ge⟩
  rintro ⟨⟨⟨⟨hl,hn⟩,hp⟩,hd⟩,hr⟩
  exact ⟨⟨⟨⟨hs.trans_lt hl,hn⟩,hp⟩,Or.inr hr⟩,hd⟩

theorem bundle_screen (hb : 3 ≤ b) (hs : b ≤ N.sqrt) (hx : x ∈ bundleClear N b) :
    x ∈ conicScreen N N.sqrt ∧ oppositeMarks x = ∅ := by
  obtain ⟨hr,hz⟩ := mem_filter.mp hx
  have hc : x ∈ conicScreen N N.sqrt := by
    refine mem_filter.mpr ⟨bundle_unit hb hr,above_bank_iff.mpr ?_⟩
    intro p hp hd
    have hl := above_bank_iff.mp (mem_filter.mp hr).2 p hp hd
    by_contra! h
    have ha : p ∈ gapPrimes b N :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,h.trans (Nat.sqrt_le_self _)⟩,hp⟩
    have hh : p ∈ bundleStrikes N b x := mem_filter.mpr ⟨mem_filter.mpr ⟨ha,Or.inl h⟩,hd⟩
    rw [hz] at hh
    exact notMem_empty p hh
  exact ⟨hc,(bundle_above_head hs hc).symm.trans hz⟩

theorem bundle_long (hn : N < (b+1)^3) (hj : 3 ≤ j)
    {S : Finset ℕ} (hS : S ∈ powersetCard j (bundleBank N b x)) :
    N < rayProduct S := by
  obtain ⟨hd,hk⟩ := mem_powersetCard.mp hS
  calc
    N < (b+1)^3 := hn
    _ ≤ (b+1)^S.card := Nat.pow_le_pow_right (Nat.succ_pos b) (hj.trans_eq hk.symm)
    _ = ∏ _ ∈ S, (b+1) := (prod_const _).symm
    _ ≤ rayProduct S := prod_le_prod fun _ h => (bundle_prime (hd h)).1

theorem bundle_address (hb : 3 ≤ b) (hn : N < (b+1)^3) (hj : 3 ≤ j)
    (hx : x ∈ bundleRows N b) {S : Finset ℕ} (hS : S ∈ rayHits (bundleBank N b x) j x) :
    rayProduct S * oddClip ((N*N+2*N)/rayProduct S) = x := by
  have hg := rail_six_unit (mem_filter.mp (bundle_unit hb hx)).2
  exact long_column_address (mem_filter.mp hx).1
    (hg.of_dvd_right (show 2 ∣ 6 by norm_num)).odd_of_right
    (bundle_long hn hj (mem_filter.mp hS).1) (mem_filter.mp hS).2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
