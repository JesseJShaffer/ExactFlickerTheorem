import FMSBands
import FMSReflection
import ExponentTable
import FifthPressure
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Topologies.ModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx Topologies.ModularSignatures

variable {N b x : ℕ}

theorem tower_contrast {m w t c g : ℕ} (h : towerState m w t)
    (h2 : 2*(c+g+1) = t) (hc : c ≤ w)
    (h3 : m = 3 → 1 ≤ c) (h4 : m = 4 → w ≤ c+1)
    (hf : m < 4 → c = w → c ≤ 1) :
    (c = g+1 ∨ g = c+1) ∨ (c = 0 ∧ g = 0) ∨
      (c = 1 ∧ g = 1 ∧ m = 3 ∧ w = 2) := by
  have hlow : m < 4 → 1 < w → c < w := fun hm hw =>
    lt_of_le_of_ne hc (fun he => hw.not_ge (he ▸ hf hm he))
  clear hf
  unfold towerState at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h
  all_goals norm_num at h3 h4 hlow
  all_goals interval_cases c <;> norm_num at h3 h4 hlow hc <;>
    first | linarith | right; left; constructor <;> linarith |
      right; right; refine ⟨?_,?_,rfl,rfl⟩ <;> linarith |
      left; first | left; linarith | right; linarith

def lowRead (N b x : ℕ) := (placedDigits N x b (gridRoot N)).card
def highRead (N x : ℕ) := (placedDigits N x (gridRoot N) N).card
def fmsContrast (N b x : ℕ) : ℤ := (lowRead N b x:ℤ) - highRead N x

theorem fms_contrast_cases (hn : 30 ≤ N) (hx : x ∈ headRows N (fifthMark N)) :
    let c := lowRead N (fifthMark N) x
    let g := highRead N x
    ((c = g+1 ∨ g = c+1) ∨ (c = 0 ∧ g = 0) ∨
      (c = 1 ∧ g = 1 ∧ bigOmega x = 3 ∧ smallOmega x = 2)) ∧
      (c = 0 ∧ g = 0 ↔ x.Prime) := by
  intro c g
  obtain ⟨h2,hz,hc,hw⟩ := fifth_scales hn
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have hp : 2 ≤ x := by nlinarith only [hl,hn]
  have ht := power_stretch_reverse_backfill_omega_lt (Nat.one_le_of_lt hl) hr (hu.trans_lt hw)
  have hs : 2*(c+g+1) = divisorCountTau x :=
    fms_two_bands h2 (by linarith) hz (grid_root_le N) hx
  obtain ⟨hlc,ha,hb,hd⟩ := fms_band_limits h2 hc hx
  refine ⟨tower_contrast (tower_read (Nat.one_le_of_lt hl) ht) hs hlc ha hb hd,?_⟩
  rw [←properFMSZeroSet_empty_iff_prime hp,←card_eq_zero]
  have hv := t7_properFMSZeroSet_card_add_two_eq_tau hp
  exact ⟨fun h => by linarith only [h.1,h.2,hs,hv],
    fun h => ⟨by linarith only [hs,hv,h],by linarith only [hs,hv,h]⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
