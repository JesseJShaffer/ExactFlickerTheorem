import Goldbach.Research.LegendreProjectiveLags.ChartSpacing
import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreConicPairs.ChartCharacters
import Goldbach.Research.LegendreProjectiveLags.ContactGram
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N t p x y : ℕ}

/-- The owner is read directly on the pair. There is no sum over source labels. -/
def commonWeight (F : ℚ) (x y : ℕ) : ℚ :=
  if x.gcd y = 1 then 0 else denseWeight F (x.gcd y)

def commonPrice (N : ℕ) : ℚ :=
  ∑ t ∈ chartLabels, ∑ v ∈ (chartRows N t N.sqrt).offDiag,
    commonWeight (chartSupply N t N.sqrt) v.1 v.2 *
      (((fullCells N v.1).card:ℚ) * (fullCells N v.2).card)

theorem lag_transpose_single (F : ℚ)
    (hx : x ∈ chartRows N t N.sqrt) (hy : y ∈ chartRows N t N.sqrt) (hne : x≠y) :
    (∑ p ∈ gapPrimes N.sqrt N,
      if p ∣ x ∧ p ∣ y then denseWeight F p else 0) = commonWeight F x y := by
  have he (p : ℕ) (hp : p ∈ gapPrimes N.sqrt N) :
      (if p ∣ x ∧ p ∣ y then denseWeight F p else 0) =
        if p=x.gcd y then denseWeight F p else 0 := by
    simp only [shared_source_eq hx hy hne (mem_filter.mp hp).2]
  rw [sum_congr rfl he,sum_ite_eq',commonWeight]
  rcases chart_shared_prime hx hy hne with h|h
  · simp [h,gapPrimes,Nat.not_prime_one]
  rw [ite_eq_left h,ite_eq_right (mem_filter.mp h).2.ne_one]

theorem lag_filter (N t p : ℕ) :
    (markedChart N t p).offDiag = ((chartRows N t N.sqrt).offDiag).filter
      fun v => p ∣ v.1 ∧ p ∣ v.2 := by
  ext v
  simp only [mem_offDiag,markedChart,mem_filter]
  tauto

theorem lag_transpose (N : ℕ) : lagPrice N = commonPrice N := by
  rw [lagPrice,commonPrice]
  apply sum_congr rfl
  intro t _
  simp only [lagMark,lag_filter,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hv
  rw [←lag_transpose_single _ hx hy hn,sum_mul]
  exact sum_congr rfl fun p _ => by split <;> simp

theorem lag_cofactor_pair {u v : ℕ}
    (hu : p*u ∈ chartRows N t N.sqrt) (hv : p*v ∈ chartRows N t N.sqrt)
    (hp : p.Prime) (h : u<v) :
    u.Coprime v ∧ chartPeriod t ∣ v-u ∧ p*(v-u)<2*N := by
  have h1 := Nat.mul_lt_mul_of_pos_left h hp.pos
  have he := (shared_source_eq hu hv h1.ne hp).mp ⟨dvd_mul_right ..,dvd_mul_right ..⟩
  obtain ⟨hd,_⟩ := chart_lag_bound hu hv h1
  rw [←he,←Nat.mul_sub] at hd
  have hg := he
  rw [Nat.gcd_mul_left] at hg
  refine ⟨Nat.eq_of_mul_eq_mul_left hp.pos (hg.symm.trans (mul_one _).symm),
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hd,?_⟩
  have hl := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).1).1
  have hr := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1).1).2
  rw [Nat.mul_sub]
  linarith only [hl,hr,Nat.sub_add_cancel h1.le]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
