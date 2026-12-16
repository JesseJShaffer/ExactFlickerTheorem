import PowerSubsets
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N x d : ℕ} {S : Finset ℕ}

def shortPowers (N x : ℕ) :=
  (primeDivisorSupport x).powerset.filter fun S => sourceProduct x S ≤ N

def longPowers (N x : ℕ) :=
  (primeDivisorSupport x).powerset.filter fun S => N < sourceProduct x S

def unitaryDigits (N x : ℕ) :=
  (placedDigits N x 0 N).filter fun d => d.Coprime (x/d)

theorem power_horizon (hx : x ∈ shellSet N) (hs : S ⊆ primeDivisorSupport x) :
    sourceProduct x S ≤ N ↔ N < sourceProduct x (primeDivisorSupport x \ S) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have he := (source_product_split (Nat.one_le_of_lt hl) hs).1
  exact ⟨fun h => lt_of_not_ge fun hh => hl.not_ge
    (he.ge.trans (Nat.mul_le_mul h hh)),
    fun h => le_of_not_gt fun hh =>
      (by nlinarith only [hu] : x < (N+1)*(N+1)).not_ge ((Nat.mul_le_mul hh h).trans he.le)⟩

theorem short_long_powers (hx : x ∈ shellSet N) :
    (shortPowers N x).card = (longPowers N x).card := by
  let A := primeDivisorSupport x
  refine card_bij' (fun S _ => A \ S) (fun S _ => A \ S) ?_ ?_ ?_ ?_
  · intro S hs
    obtain ⟨ha,hb⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
      (power_horizon hx (mem_powerset.mp ha)).mp hb⟩
  · intro S hs
    obtain ⟨ha,hb⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(power_horizon hx sdiff_subset).mpr ?_⟩
    rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha)]
  all_goals exact fun S hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hs).1)

theorem power_half_count (hx : x ∈ shellSet N) :
    2 * (shortPowers N x).card = 2^smallOmega x := by
  have he := card_filter_add_card_filter_not (s:=(primeDivisorSupport x).powerset)
    (fun S => sourceProduct x S ≤ N)
  simp only [not_le,card_powerset] at he
  rw [two_mul]
  exact (congrArg ((shortPowers N x).card + ·) (short_long_powers hx)).trans he

theorem unitary_address (hx : x ∈ shellSet N) (hs : S ∈ shortPowers N x) :
    sourceProduct x S ∈ unitaryDigits N x ∧ primeDivisorSupport (sourceProduct x S) = S := by
  have hp := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  obtain ⟨ha,hb⟩ := mem_filter.mp hs
  obtain ⟨he,hc⟩ := source_product_split hp (mem_powerset.mp ha)
  have hd : sourceProduct x S ∣ x := ⟨_,he.symm⟩
  have hn := Nat.pos_of_dvd_of_pos hd hp
  have hv := Nat.div_eq_of_eq_mul_right hn he.symm
  refine ⟨mem_filter.mpr ⟨(placed_digit_iff hx).mpr ⟨hn,hb,hd⟩,?_⟩,
    source_product_support hp (mem_powerset.mp ha)⟩
  rwa [hv]

theorem unitary_source (hx : x ∈ shellSet N) (hd : d ∈ unitaryDigits N x) :
    primeDivisorSupport d ∈ shortPowers N x ∧ sourceProduct x (primeDivisorSupport d) = d := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hd
  obtain ⟨h0,hb,dv⟩ := (placed_digit_iff hx).mp ha
  have he := Nat.mul_div_cancel' dv
  have ht := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hu := Nat.div_pos (Nat.le_of_dvd ht dv) h0
  have h := whole_powers_recover h0 hu hc
  rw [he] at h
  have hs := clock_support_mul h0 hu
  rw [he] at hs
  exact ⟨mem_filter.mpr ⟨mem_powerset.mpr (hs.symm ▸ subset_union_left),h.le.trans hb⟩,h⟩

theorem unitary_grid_count (hx : x ∈ shellSet N) :
    2*(unitaryDigits N x).card = 2^smallOmega x := by
  rw [←power_half_count hx]
  congr 1
  exact card_bij' (fun d _ => primeDivisorSupport d) (fun S _ => sourceProduct x S)
    (fun _ h => (unitary_source hx h).1) (fun _ h => (unitary_address hx h).1)
    (fun _ h => (unitary_source hx h).2) (fun _ h => (unitary_address hx h).2)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
