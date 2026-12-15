import OwnerTurnoverRead
import WeightedTurnBand
import CofactorTurnSchedule
import PairedCofactorTurns
import PricedCrestTurns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem periodic_paid_band {N T A L D : ℕ} {f : ℕ → ℤ}
    (hd : 0 < D) (ht : D^2*30 ≤ T) (hn : 16*T^33 ≤ N)
    (ha : 0 < A) (hh : N ≤ T*A) (he : A+L ≤ N+1)
    (hf : ∀ p, |f p| ≤ ((1:ℕ):ℤ)) (hper : ∀ p d, D ∣ d → f (p+d)=f p) :
    (T:ℤ)*|paidChunk crestSign f N A L| ≤ 42*(N:ℤ)^2 := by
  have he' := (Nat.add_le_add_left (Nat.mul_div_le L (T^15)) A).trans he
  obtain ⟨u,d,hr⟩ := turn_schedule (by norm_num) hd ht ha hh he'
  have hz : turnRead crestSign f N A (T^15) (clippedTurns N A (L/T^15) T 30 D) u d = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hp := (hr i hi).2.2.1
    simp only [turnRow,paidRim,paidArea,hper _ _ hp,sub_self,sum_const_zero,mul_zero]
  have h := weighted_turn_band (L := L) crestSign_cycle crestSign_bound hf
    (by norm_num) hd ht hn ha hh he hr
  simpa only [hz,sub_zero,Nat.cast_one,mul_one] using h

theorem periodic_prices_bound {D d p : ℕ} (hd : D ∣ d) :
    D ∣ p+d ↔ D ∣ p := Nat.dvd_add_left hd

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
