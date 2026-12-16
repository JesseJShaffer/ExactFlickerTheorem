import Goldbach.Research.LegendreNormExchange.ProjectiveFrame
import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreNormExchange.ChartHead
import Goldbach.Research.LegendreNormExchange.ChartRate
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreNormExchange.NormDivision
import Goldbach.Research.LegendreNormExchange.NormPivot
import Goldbach.Research.LegendreNormExchange.ExchangePrime
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreConicPairs.ParentRails
import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PrimePulseGenerator.PrimePulseGeneratorSource
variable {N t s p x : ℕ} {a b : ℤ}

/-- The numerator and denominator are the two determinants of the fixed pivot.
They represent the two orientations of norm division. -/
def shearDirection (p : ℕ) (a b : ℤ) (v : ℕ × ℕ) :=
  projectiveDirection p (a*v.2-b*v.1) (a*v.2+b*v.1)

theorem shear_pulse (hp : p.Prime) (h : normPivot p (railShift x) a b)
    {v : ℕ × ℕ} (hv : railCell x v.1 v.2) :
    shearDirection p a b v = 0 ∨ shearDirection p a b v = p ↔ p ∣ x := by
  rw [shearDirection,(projective_poles hp ..).2,←Int.natCast_dvd_natCast]
  have hn : (p:ℤ) ∣ (v.1:ℤ)^2+railShift x*v.2^2 ↔ (p:ℤ) ∣ x := by
    rw [cell_signed_value hv]; split <;> simp
  rw [←hn,←(Nat.prime_iff_prime_int.mp hp).dvd_mul]
  rw [show (a*v.2-b*v.1)*(a*v.2+b*v.1) =
    (a^2+railShift x*b^2)*(v.2:ℤ)^2 - b^2*((v.1:ℤ)^2+railShift x*v.2^2) by ring]
  rw [dvd_sub_right (dvd_mul_of_dvd_left ((pivot_dvd h).mpr (dvd_refl _)) _),
    (Nat.prime_iff_prime_int.mp hp).dvd_mul,or_iff_right]
  exact fun hd => pivot_free hp h ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)

def chartComb (N t s p : ℕ) (a b : ℤ) : ℚ :=
  ∑ x ∈ chartRows N t s, ∑ v ∈ fullCells N x,
    (projectiveComb p (shearDirection p a b v) : ℚ)

theorem projective_rate (hp : p.Prime) (hg : 3<p) (ht : p%12=1 ∨ p%12=t) :
    chartRateAt t p = 2/((p:ℚ)+1) := by
  have hc : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have he : p ∣ 2*3 := h
    rcases hp.dvd_mul.mp he with h1|h1
    · exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_two (by linarith) h1
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) hg h1)
  simp [chartRateAt,chartSign,
    ExactSpecies.FourRailPrimeSpecies.rough_purePk_mod12_rail_determined_by_factors hc,ht]
  ring

theorem comb_contact_exact (N s : ℕ) (hp : p.Prime) (hg : 3<p)
    (ht : p%12=1 ∨ p%12=t) (h : normPivot p (railShift t) a b) :
    chartComb N t s p a b / (p+1) =
      chartContact N t s p - chartRateAt t p * chartSupply N t s := by
  rw [projective_rate hp hg ht,chartComb,chartContact,chartSupply,mul_sum,←sum_sub_distrib,
    div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hs,he⟩ := mem_filter.mp hx
  have hh : normPivot p (railShift x) a b := by rwa [←exchange_shift,he]
  have hw (v : ℕ × ℕ) (hv : v ∈ fullCells N x) :
      (projectiveComb p (shearDirection p a b v):ℚ) =
        (if p ∣ x then (p:ℚ)-1 else -2) := by
    have hv' : railCell x v.1 v.2 := (mem_filter.mp (mem_filter.mp hv).1).2
    have hl : shearDirection p a b v ≤ p := (projective_poles hp ..).1
    simp only [projective_comb_read hp.pos hl,shear_pulse hp hh hv']
    split <;> norm_num
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,chart_contact_pulse hs hp.pos]
  split <;> push_cast <;> field_simp <;> ring

theorem comb_head_exact (N : ℕ) (hp : p.Prime) (hg : 3<p)
    (ht : p%12=1 ∨ p%12=t) (h : normPivot p (railShift t) a b) :
    chartLoss N t p = chartComb N t (p-1) p a b / (p+1) := by
  have hx := chart_loss_read (N:=N) (t:=t) (p:=p-1) (by rw [Nat.sub_add_cancel (by linarith : 1≤p)]; linarith)
  rw [Nat.sub_add_cancel (by linarith : 1≤p),ite_eq_left hp] at hx
  exact hx.trans (comb_contact_exact N (p-1) hp hg ht h).symm

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
