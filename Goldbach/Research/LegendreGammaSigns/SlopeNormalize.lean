import Goldbach.Research.LegendreGammaCrossing.InertForm
import Goldbach.Research.LegendreGammaCrossing.RoundCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {x a b k : ℕ}

theorem normalize_reflected (hr : x%12 = 11) (ha : a^2 < x)
    (he : a^2+x = 3*b^2) :
    ∃ c d, inertCell x c d ∧ ∀ p : ℕ, p ∣ c → p ∣ d → p ∣ a ∧ p ∣ b := by
  rcases reduce_inert_form hr ha he with h|⟨h,h1,h2⟩
  · exact ⟨a,b,h,fun p hp hq => ⟨hp,hq⟩⟩
  refine ⟨_,_,h,?_⟩
  intro p hp hq
  have h3 : 3*(2*b-a) = a+2*(3*b-2*a) := by
    linarith only [Nat.sub_add_cancel h1.le,Nat.sub_add_cancel h2.le]
  have h4 : 2*(2*b-a) = b+(3*b-2*a) := by
    linarith only [Nat.sub_add_cancel h1.le,Nat.sub_add_cancel h2.le]
  exact ⟨(Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hp 2)).mpr
      (h3 ▸ dvd_mul_of_dvd_right hq 3),
    (Nat.dvd_add_iff_left hp).mpr (h4 ▸ dvd_mul_of_dvd_right hq 2)⟩

theorem normalize_positive (hr : roundRoute k x) (hn : ∀ t, t*t ≠ x)
    (hz : 0 < a+b) (ha : a^2 < x) (hb : b^2 < x) (he : x ∣ a^2+k*b^2) :
    (a^2+k*b^2 = x ∨ a^2+k*b^2 = x*3) ∧
    ∃ c d, roundCell k x c d ∧ ∀ p : ℕ, p ∣ c → p ∣ d → p ∣ a ∧ p ∣ b := by
  rcases round_reduce hr hn hz ha hb he with h|⟨rfl,h⟩|⟨rfl,i,rfl,h⟩
  · exact ⟨Or.inl h.2.2.1,a,b,h,fun p hp hq => ⟨hp,hq⟩⟩
  · exact ⟨Or.inl (by nlinarith only [h.2.2.1]),b,a,h,fun p hp hq => ⟨hq,hp⟩⟩
  exact ⟨Or.inr (by nlinarith only [h.2.2.1]),b,i,h,
    fun p hp hq => ⟨dvd_mul_of_dvd_right hq 3,hp⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
