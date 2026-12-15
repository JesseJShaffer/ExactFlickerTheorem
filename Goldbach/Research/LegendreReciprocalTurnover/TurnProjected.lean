import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalTurnover.TurnReturn
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b z p : ℕ}

def shellBank (N x : ℕ) := bankPart (icbrtNat (N*N+2*N)) x

theorem small_bank_prime (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hd : 1 < shellBank N x)
    (hl : shellBank N x ≤ icbrtNat (N*N+2*N)) :
    (shellBank N x).Prime := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have he : isZRough b (shellBank N x) :=
    fun q hq h => hr _ hq (h.trans (bank_dvd _ h0))
  by_contra hn
  have hh := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hd) hn
  exact ((hl.trans_lt (cube_separation hb)).not_ge
    ((Nat.pow_le_pow_left (above_head hd he) 2).trans hh))

theorem outer_dvd_residue (hx : x ∈ shellSet N) (hp : p ∈ upperBand z x) :
    p ∣ x / bankPart z x := by
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  obtain ⟨pp,_,hd⟩ := (proper_read_on_shell hx).mp hp
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  exact (pp.dvd_mul.mp (show p ∣ bankPart z x * (x / bankPart z x) by
    rw [Nat.mul_div_cancel' (bank_dvd _ h0)]; exact hd)).resolve_left
      (fun h => hl.not_ge ((bank_support h0 pp).mp h).2)

theorem outer_column_unique (hx : x ∈ shellSet N) (hu : x < bankPart z x * (z+1)^2) :
    (upperBand z x).card ≤ 1 := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have he (p : ℕ) (hp : p ∈ upperBand z x) : p = x / bankPart z x := by
    have hd := outer_dvd_residue hx hp
    have pp := ((proper_read_on_shell hx).mp (mem_filter.mp hp).1).1
    exact (Nat.prime_dvd_prime_iff_eq pp ((bank_residual_prime h0 hu).resolve_left
      fun h => pp.not_dvd_one (h ▸ hd))).mp hd
  exact card_le_one.mpr fun p hp q hq => (he p hp).trans (he q hq).symm

/-- All late dependence fits on the unit bank and its lone early primes.
    In particular a repeated early prime has no residual correction. -/
theorem projected_sign (hx : x ∈ shellSet N) (hr : isZRough b x) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    lateValue N x + (if shellBank N x ≤ N.sqrt then ((outerBand N x).card:ℤ) else 0) =
      lowerSign N x := by
  let z := icbrtNat (N*N+2*N)
  have hd := (outer_cut_ge N : N.sqrt ≤ z)
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  rw [lateValue]
  dsimp only [lowerSign]
  rw [middle_digits hx hr hb h1 hc]
  by_cases h : shellBank N x ≤ N.sqrt
  · have ht : innerBand N x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hq,hl⟩ := mem_filter.mp hq
      obtain ⟨hq,hz⟩ := mem_filter.mp hq
      obtain ⟨pp,_,hdv⟩ := (proper_read_on_shell hx).mp hq
      have he : q ∣ shellBank N x := (bank_support h0 pp).mpr ⟨hdv,hz⟩
      exact hl.not_ge ((Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (bank_dvd z h0) h0) he).trans h)
    have hlt : bankPart (icbrtNat (N*N+2*N)) x ≤ N := h.trans (Nat.sqrt_le_self N)
    rw [ite_eq_left h,ite_eq_left (Or.inl hlt),ht]
    simp
  rw [ite_eq_right h,add_zero]
  by_cases hz : shellBank N x ≤ z
  · have hl := lt_of_not_ge h
    have pp := small_bank_prime hx hr hb ((h1.trans hc).trans_lt hl) hz
    have he : innerBand N x = {shellBank N x} := by
      ext q
      rw [innerBand,mem_filter,lowerBand,mem_filter,proper_read_on_shell hx,mem_singleton]
      refine ⟨fun hq => (Nat.prime_dvd_prime_iff_eq hq.1.1.1 pp).mp
        ((bank_support h0 hq.1.1.1).mpr ⟨hq.1.1.2.2,hq.1.2⟩),?_⟩
      rintro rfl
      have hh : z ≤ N := le_of_not_gt fun h' =>
        (show N*N+2*N < (N+1)^3 by nlinarith).not_ge
          ((Nat.pow_le_pow_left h' 3).trans (icbrtNat_spec _).1)
      exact ⟨⟨⟨pp,hz.trans hh,bank_dvd z h0⟩,hz⟩,hl⟩
    rw [he]
    simp
  have hu : x < bankPart z x * (z+1)^2 := by
    have hs := (mem_Ioc.mp hx).2.trans_lt (icbrtNat_spec _).2
    refine hs.trans_le ?_
    change (z+1)^3 ≤ _
    rw [pow_succ',pow_two]
    exact Nat.mul_le_mul_right _ (lt_of_not_ge hz)
  have he := upper_band_from_bank hx hu
  unfold outerBand
  split
  · rename_i ht
    rw [he.mpr ht]
    simp
  rename_i ht
  rw [le_antisymm (outer_column_unique hx hu) (Nat.one_le_iff_ne_zero.mpr (mt he.mp ht))]
  simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
