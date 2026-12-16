import WindowGeometry
import PowerHalf
import TierProduct
import TierShell
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx

def windowDigits (N c x : ℕ) :=
  (placedDigits N x 0 c).filter fun d => d.Coprime (x/d)

def windowColumn (N d : ℕ) (S : Finset ℕ) :=
  (Ioc (N*N/d) ((N*N+2*N)/d)).filter fun u => d*u ∈ S ∧ d.Coprime u

/-- Counts clipped pairs. The short side may be composite. -/
def columnMass (N c : ℕ) (S : Finset ℕ) :=
  ∑ d ∈ Ioc 0 c, (windowColumn N d S).card

variable {N c d x : ℕ} {S : Finset ℕ}

theorem column_mass_rows (hS : S ⊆ shellSet N) :
    columnMass N c S = ∑ x ∈ S, (windowDigits N c x).card := by
  have hc (d : ℕ) (hd : d ∈ Ioc 0 c) :
      (windowColumn N d S).card = (S.filter fun x => d ∈ windowDigits N c x).card := by
    have hp := (mem_Ioc.mp hd).1
    refine card_bij' (fun u _ => d*u) (fun x _ => x/d) ?_ ?_
      (fun u _ => Nat.mul_div_cancel_left u hp)
      (fun x hx => Nat.mul_div_cancel'
        (((placed_digit_iff (hS (mem_filter.mp hx).1)).mp (mem_filter.mp (mem_filter.mp hx).2).1).2.2))
    · intro u hu
      obtain ⟨_,h,hr⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨h,mem_filter.mpr ⟨(placed_digit_iff (hS h)).mpr
        ⟨hp,(mem_Ioc.mp hd).2,dvd_mul_right ..⟩,by rwa [Nat.mul_div_cancel_left u hp]⟩⟩
    intro x hx
    obtain ⟨hs,hdg⟩ := mem_filter.mp hx
    obtain ⟨hm,hr⟩ := mem_filter.mp hdg
    have h := hS hs
    have hdv := ((placed_digit_iff h).mp hm).2.2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr
      (by rw [Nat.div_mul_cancel hdv]; exact (mem_Ioc.mp h).1),
      Nat.div_le_div_right (mem_Ioc.mp h).2⟩,by rwa [Nat.mul_div_cancel' hdv],hr⟩
  unfold columnMass
  rw [sum_congr rfl hc]
  have hv (d : ℕ) : (S.filter fun x => d ∈ windowDigits N c x).card =
      ∑ x ∈ S, if d ∈ windowDigits N c x then 1 else 0 := by simp
  simp only [hv]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_boole,Nat.cast_id]
  exact congrArg card (filter_mem_eq_inter .. |>.trans <| inter_eq_right.mpr
    (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1))

theorem no_outer_digits (hc : 1 ≤ c) (ht : c ≤ N)
    (hx : x ∈ tierCarrier N 2) (ha : x ∉ outerAddresses N c) :
    windowDigits N c x = unitaryDigits N x := by
  obtain ⟨hi,hr⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  have ho : x.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp
    fun he => (above_bank_iff.mp hr 2 Nat.prime_two (even_iff_two_dvd.mp he)).false)
  ext d
  simp only [windowDigits,unitaryDigits,mem_filter,placed_digit_iff hi]
  refine ⟨fun h => ⟨⟨h.1.1,h.1.2.1.trans ht,h.1.2.2⟩,h.2⟩,?_⟩
  rintro ⟨⟨hp,hd,dv⟩,hu⟩
  refine ⟨⟨hp,le_of_not_gt fun h => ?_,dv⟩,hu⟩
  have he := Nat.mul_div_cancel' dv
  have hdl : d < x/d := by
    by_contra! hq
    exact (mem_Ioc.mp hi).1.not_ge (he ▸ Nat.mul_le_mul hd (hq.trans hd))
  apply ha
  exact mem_image.mpr ⟨(d,x/d),mem_filter.mpr ⟨mem_factorPairs.mpr
    ⟨show d*(x/d) ∈ unitShell 2 N by rw [he]; exact mem_filter.mpr ⟨hi,ho⟩,hc.trans_lt h,hdl⟩,h⟩,he⟩

theorem window_digit_parity (hc : 1 ≤ c) (ht : c ≤ N)
    (hx : x ∈ tierCarrier N 2) (ha : x ∉ outerAddresses N c) :
    (windowDigits N c x).card % 2 = if x.Prime then 1 else 0 := by
  rw [no_outer_digits hc ht hx ha]
  have hs := (mem_sdiff.mp hx).1
  have hi := (mem_filter.mp hs).1
  have hw := unitary_grid_count hi
  have he := (tier_product_exact (hc.trans ht) (by norm_num) hs).symm.trans
    (tier_shell_local (hc.trans ht) (by norm_num) hx)
  suffices h : (unitaryDigits N x).card % 2 = if smallOmega x = 1 then 1 else 0 by
    rw [h]; split_ifs at he ⊢ <;> norm_num at *
  split
  · next h => rw [h,pow_one] at hw
              rw [show (unitaryDigits N x).card = 1 by linarith]
  next h =>
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ smallOmega x from
      lt_of_le_of_ne (clock_nonunit (shell_bounds hi).1) (Ne.symm h))
    rw [hj,pow_add] at hw
    exact Nat.mod_eq_zero_of_dvd ⟨2^j,by linarith⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
