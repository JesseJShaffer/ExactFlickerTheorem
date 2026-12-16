import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
variable {N t x y p : ℕ}

def chartPeriod (t : ℕ) := if t=5 then 4 else 12

theorem chart_period_dvd {x y : ℕ} (hx : otherRail x=t) (hy : otherRail y=t) (hxy : x≤y) :
    chartPeriod t ∣ y-x := by
  apply (Nat.modEq_iff_dvd' hxy).mp
  unfold otherRail at hx hy
  have h4 (i : ℕ) : (i%12)%4 = i%4 := Nat.mod_mod_of_dvd i (by norm_num)
  by_cases ht : t=5
  · rw [chartPeriod,ite_eq_left ht]
    change x%4=y%4
    rw [←h4 x,←h4 y]
    rw [ht] at hx hy
    split at hx <;> split at hy <;> simp_all
  rw [chartPeriod,ite_eq_right ht]
  change x%12=y%12
  split at hx <;> split at hy <;> simp_all

theorem chart_lag_bound (hx : x ∈ chartRows N t N.sqrt)
    (hy : y ∈ chartRows N t N.sqrt) (h : x<y) :
    x.gcd y * chartPeriod t ∣ y-x ∧ x.gcd y * chartPeriod t < 2*N := by
  obtain ⟨hq,ht⟩ := mem_filter.mp hx
  obtain ⟨hr,hu⟩ := mem_filter.mp hy
  have hc := (rail_six_unit (mem_filter.mp (mem_filter.mp hq).1).2).of_dvd_left
    (Nat.gcd_dvd_left x y)
  have hd : chartPeriod t ∣ 6^2 := by unfold chartPeriod; split <;> norm_num
  have hv := ((hc.pow_right 2).of_dvd_right hd).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y)) (chart_period_dvd ht hu h.le)
  have hl := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hr' := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr).1).1).2
  have h1 : y-x < 2*N := by linarith only [hl,hr',Nat.sub_add_cancel h.le]
  exact ⟨hv,(Nat.le_of_dvd (Nat.sub_pos_of_lt h) hv).trans_lt h1⟩

theorem chart_shared_prime (hx : x ∈ chartRows N t N.sqrt)
    (hy : y ∈ chartRows N t N.sqrt) (h : x≠y) :
    x.gcd y=1 ∨ x.gcd y ∈ gapPrimes N.sqrt N := by
  have hu : x.gcd y * chartPeriod t < 2*N := by
    rcases h.lt_or_gt with h'|h'
    · exact (chart_lag_bound hx hy h').2
    rw [Nat.gcd_comm]; exact (chart_lag_bound hy hx h').2
  have hle : x.gcd y ≤ N := by
    unfold chartPeriod at hu
    split at hu <;> linarith
  by_cases he : x.gcd y=1
  · exact Or.inl he
  have h0 := Nat.gcd_pos_of_pos_left y (Nat.zero_lt_of_lt
    (mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1)
  have hh (p : ℕ) (hp : p.Prime) (hd : p ∣ x.gcd y) : N.sqrt < p :=
    above_bank_iff.mp (mem_filter.mp (mem_filter.mp hx).1).2 p hp
      (hd.trans (Nat.gcd_dvd_left ..))
  have hp : (x.gcd y).Prime := by
    by_contra hn
    exact (hh _ (Nat.minFac_prime he) (Nat.minFac_dvd _)).not_ge
      (Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self h0 hn).trans hle))
  exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh _ hp (dvd_refl _),hle⟩,hp⟩)

theorem shared_source_eq (hx : x ∈ chartRows N t N.sqrt)
    (hy : y ∈ chartRows N t N.sqrt) (h : x≠y) (hp : p.Prime) :
    p ∣ x ∧ p ∣ y ↔ p=x.gcd y := by
  constructor
  · rintro ⟨h1,h2⟩
    have he := Nat.dvd_gcd h1 h2
    rcases chart_shared_prime hx hy h with ho|hg
    · exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one (ho ▸ he)))
    exact (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hg).2).mp he
  intro he
  rw [he]
  exact ⟨Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
