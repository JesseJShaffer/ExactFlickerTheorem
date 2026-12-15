import Goldbach.Research.LegendreReciprocalBands.ReciprocalSmallBranch
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules
open LegendreClosure.KRootReciprocalTower

/-- Two screens read the same physical slots. The only untested proper
    sources are in the indicated open-closed interval. -/
def rootWindow (N b y : ℕ) :=
  (shellSet N).filter (fun x => isZRough b x ∧ (upperBand y x).card = 0)

def gapPrimes (b y : ℕ) := (Ioc b y).filter Nat.Prime

/-- A set image merges different orders of the same short factor.
    Equal prime factors on different steps remain permitted. -/
def rootColumns (b y : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | j+1 => (gapPrimes b y ×ˢ rootColumns b y j).image (fun s => s.1*s.2)

variable {N x m d j b y a : ℕ}

theorem window_source (hx : x ∈ rootWindow N b y) (hp : a.Prime) (ha : a ∣ x)
    (hn : a ≤ N) : b < a ∧ a ≤ y := by
  obtain ⟨h,hb,hy⟩ := mem_filter.mp hx
  refine ⟨above_bank_iff.mp hb a hp ha,le_of_not_gt fun ht => ?_⟩
  exact hy.not_gt (card_pos.mpr ⟨a,mem_filter.mpr
    ⟨(proper_read_on_shell h).mpr ⟨hp,hn,ha⟩,ht⟩⟩)

theorem column_contains (hm : 0 < m)
    (hf : ∀ p : ℕ, p.Prime → p ∣ m → b < p ∧ p ≤ y) :
    m ∈ rootColumns b y (bigOmega m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : m = 1
    · subst m
      have hz : bigOmega 1 = 0 := by
        have ht := (clock_hyperbola (show 1 ≤ 1 by rfl) (show 1 ≤ 1 by rfl)).1
        rw [one_mul] at ht
        linarith
      simp [hz,rootColumns]
    have hp := Nat.minFac_prime he
    have hd := Nat.minFac_dvd m
    obtain ⟨u,hu⟩ := hd
    have hu1 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hm : 0 < m.minFac*u)
    have hul : u < m := by
      calc
        _ = 1*u := (one_mul _).symm
        _ < m.minFac*u := Nat.mul_lt_mul_of_pos_right hp.one_lt hu1
        _ = m := hu.symm
    have he' : u ∣ m := ⟨m.minFac,by rw [mul_comm]; exact hu⟩
    have hu' := ih u hul hu1 (fun p h h' => hf p h (h'.trans he'))
    have hb : bigOmega m = bigOmega u + 1 := by
      calc
        _ = bigOmega (m.minFac*u) := congrArg _ hu
        _ = _ := by rw [(clock_hyperbola hp.pos hu1).1,bigOmega_prime_eq_one hp,add_comm]
    rw [hb,rootColumns]
    exact mem_image.mpr ⟨(m.minFac,u),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr (hf _ hp (Nat.minFac_dvd m)),hp⟩,hu'⟩,hu.symm⟩

theorem column_size (hm : m ∈ rootColumns b y j) : 0 < m ∧ m ≤ y^j := by
  induction j generalizing m with
  | zero =>
    simp [rootColumns] at hm
    simp [hm]
  | succ j ih =>
    obtain ⟨⟨p,u⟩,hh,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hu⟩ := mem_product.mp hh
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    rw [pow_succ']
    exact ⟨Nat.mul_pos hp.pos (ih hu).1,Nat.mul_le_mul (mem_Ioc.mp hi).2 (ih hu).2⟩

/-- For k = d+1, the first cut excludes rank 2k. The second requires
    rank at least 2k if all sources are internal. -/
theorem window_exterior (hx : x ∈ rootWindow N b y)
    (hb : N < (b+1)^(d+1)) (hy : y^(2*d+1) ≤ N*N) (hy1 : 1 ≤ y) :
    ∃ a : ℕ, a.Prime ∧ N < a ∧ a ∣ x := by
  have hh := (mem_filter.mp hx).1
  have h2 := (shell_bounds hh).1
  have h1 : 1 ≤ x := by linarith
  have hu : x < (b+1)^(2*(d+1)) := calc
    _ < (N+1)^2 := lt_of_le_of_lt (mem_Ioc.mp hh).2 (by nlinarith)
    _ ≤ ((b+1)^(d+1))^2 := Nat.pow_le_pow_left hb 2
    _ = _ := by rw [←pow_mul,mul_comm (d+1)]
  have hl := power_stretch_reverse_backfill_omega_lt h1 (mem_filter.mp hx).2.1 hu
  by_contra! hn
  have hs : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ y := by
    intro p hp hd
    exact (window_source hx hp hd (le_of_not_gt fun h => hn p hp h hd)).2
  have hl' := all_below_power (show IsKLike (bigOmega x) x from ⟨h1,rfl⟩)
    ((clock_nonunit h2).trans (clock_bounds h1)) hs
  exact (mem_Ioc.mp hh).1.not_ge (hl'.trans ((Nat.pow_le_pow_right hy1
    (show bigOmega x ≤ 2*d+1 by linarith)).trans hy))

theorem window_factor (hx : x ∈ rootWindow N b y) (hc : ¬x.Prime)
    (hb : N < (b+1)^(d+1)) (hy : y^(2*d+1) ≤ N*N) (hy1 : 1 ≤ y) :
    ∃ j ∈ Icc 1 d, ∃ m ∈ rootColumns b y j, ∃ a : ℕ, a.Prime ∧ N < a ∧ x = m*a := by
  obtain ⟨a,ha,hn,m,rfl⟩ := window_exterior hx hb hy hy1
  have hm := (reciprocal_shell_cut (show m*a ∈ shellSet N by
    rw [mul_comm]; exact (mem_filter.mp hx).1)).mpr hn
  have hpos : 1 ≤ m := Nat.pos_of_mul_pos_left (Nat.one_le_of_lt
    (mem_Ioc.mp (mem_filter.mp hx).1).1 : 0 < a*m)
  have h2 : 2 ≤ m := lt_of_le_of_ne hpos (fun he => hc (by rw [←he,mul_one]; exact ha))
  have hl := power_stretch_reverse_backfill_omega_lt hpos
    (bilateral_read.mp (mem_filter.mp hx).2.1).2 (hm.trans_lt hb)
  refine ⟨bigOmega m,mem_Icc.mpr ⟨(clock_nonunit h2).trans (clock_bounds hpos),
    Nat.le_of_lt_succ hl⟩,m,column_contains hpos ?_,a,ha,hn,mul_comm _ _⟩
  intro p hp hd
  exact window_source hx hp (hd.trans (dvd_mul_left m a))
    ((Nat.le_of_dvd hpos hd).trans hm)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
