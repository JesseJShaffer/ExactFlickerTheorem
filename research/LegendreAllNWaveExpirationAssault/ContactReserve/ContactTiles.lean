import ContactCover
import FlickerWaveform.PrefixCoset_Definition
import Topologies.ModularTopologies
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open FlickerWaveform.PrefixCoset_Definition Topologies.ModularTopologies
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

/-- Only the prime factors of the ruler need to be screened. -/
def contactRuler (b W : ℕ) : Prop :=
  0 < W ∧ ∀ p : ℕ, p.Prime → p ∣ W → p ≤ b

def contactColumn (A : Finset ℕ) (W : ℕ) (j : ℕ × ℕ) :=
  A.filter fun x => j.1 ∣ x ∧ x / j.1 % W = j.2

def contactKeys (b y W : ℕ) := gapPrimes b y ×ˢ unitResidueFinset W

def contactExposed (A : Finset ℕ) (b y W M : ℕ) :=
  A \ contactInterior (contactKeys b y W) (contactColumn A W) M

variable {N x p W b y r : ℕ} {A : Finset ℕ}

theorem contact_ruler_power (hw : contactRuler b W) (k : ℕ) : contactRuler b (W^k) :=
  ⟨Nat.pow_pos hw.1, fun a hp ha => hw.2 a hp (hp.dvd_of_dvd_pow ha)⟩

theorem contact_slot (hw : contactRuler b W) (hx : isZRough b x) (hd : p ∣ x) :
    x / p % W ∈ unitResidueFinset W := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw.1),?_⟩
  have he : x.Coprime W := by
    by_contra h
    obtain ⟨a,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (above_bank_iff.mp hx a hp ha).not_ge (hw.2 a hp hb)
  have ht := he.of_dvd_left (Nat.div_dvd_of_dvd hd)
  change Nat.gcd (x/p%W) W = 1
  rw [←Nat.gcd_rec,Nat.gcd_comm]
  exact ht

theorem contact_lift_iff (hw : 0 < W) (hp : 0 < p) :
    x ∈ contactColumn A W (p,r) ↔ x ∈ A ∧ x % (W*p) = p*r := by
  simp only [contactColumn,mem_filter,lifted_remainder_eq x p W hp hw]
  refine and_congr_right fun _ => ⟨fun ⟨hd,he⟩ => by
    rw [Nat.mod_eq_zero_of_dvd hd,zero_add,he],fun h => ?_⟩
  have hd := Nat.dvd_of_mod_eq_zero (show x % p = 0 by
    have ht := congrArg (· % p) h
    simpa [Nat.add_mod] using ht)
  rw [Nat.mod_eq_zero_of_dvd hd,zero_add] at h
  exact ⟨hd,Nat.eq_of_mul_eq_mul_left hp h⟩

theorem contact_key_cover (ha : A ⊆ rootWindow N b y) (hy : y ≤ N)
    (hw : contactRuler b W) (x : ℕ) (hx : x ∈ A) :
    ¬ x.Prime ↔ ∃ j ∈ contactKeys b y W, x ∈ contactColumn A W j := by
  obtain ⟨hs,hb,_⟩ := mem_filter.mp (ha hx)
  constructor
  · intro hn
    have ht := mt (actualProperSources_empty_iff_prime (shell_bounds hs).1).mp hn
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ht
    obtain ⟨hp,he,hd⟩ := (proper_read_on_shell hs).mp hp
    have hu := window_source (ha hx) hp hd he
    exact ⟨(p,x/p%W),mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr hu,hp⟩,
      contact_slot hw hb hd⟩,mem_filter.mpr ⟨hx,hd,rfl⟩⟩
  · rintro ⟨⟨p,r⟩,hj,hc⟩ hn
    obtain ⟨hi,hp⟩ := mem_filter.mp (mem_product.mp hj).1
    have he := (proper_read_on_shell hs).mpr
      ⟨hp,(mem_Ioc.mp hi).2.trans hy,(mem_filter.mp hc).2.1⟩
    rw [(actualProperSources_empty_iff_prime (shell_bounds hs).1).mpr hn] at he
    exact notMem_empty _ he

theorem contact_tile_bounds (ha : A ⊆ rootWindow N b y) (hy : y ≤ N)
    (hw : contactRuler b W) (M : ℕ) :
    (A.filter Nat.Prime).card ≤ (contactExposed A b y W M).card ∧
    (contactExposed A b y W M).card ≤ (A.filter Nat.Prime).card +
      2*M*((gapPrimes b y).card*W.totient) := by
  have h := contact_cover_bounds (contact_key_cover ha hy hw) M
  rwa [show (contactKeys b y W).card = _ from
    (card_product ..).trans (congrArg ((gapPrimes b y).card * ·)
      (unitResidueFinset_card_eq_totient W))] at h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
