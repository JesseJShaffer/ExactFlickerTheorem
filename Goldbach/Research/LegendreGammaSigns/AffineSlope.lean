import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaCrossing.InertForm
import Goldbach.Research.LegendreGammaCrossing.RoundCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N x a b g v : ℕ} {k : ℤ}

/-- The two positive charts and the reflected chart share one phase. -/
def railShift (x : ℕ) : ℤ := if x%12 = 11 then -3 else if x%12 = 7 then 3 else 1

def slopeHit (k : ℤ) (m : ℕ) : Prop := ∃ t : ℤ, (m:ℤ) ∣ t^2+k

theorem slope_restrict (h : slopeHit k x) (hd : g ∣ x) : slopeHit k g := by
  obtain ⟨t,hh⟩ := h
  exact ⟨t,(Int.ofNat_dvd.mpr hd).trans hh⟩

theorem cell_signed_value (h : railCell x a b) :
    (a:ℤ)^2+railShift x*b^2 = (if x%12 = 11 then -(x:ℤ) else (x:ℤ)) := by
  unfold railCell at h
  unfold railShift
  split at h
  · rename_i hr
    rw [ite_eq_left hr,ite_eq_left hr]
    have ht : (a:ℤ)^2+x = 3*b^2 := by exact_mod_cast h.2.2
    linarith
  rename_i hr
  rw [ite_eq_right hr,ite_eq_right hr]
  split <;> rename_i hk
  · rw [ite_eq_left hk] at h
    exact_mod_cast h.2.2.1
  · rw [ite_eq_right hk] at h
    exact_mod_cast h.2.2.1

theorem full_slope (h : x ∈ fullRows N) : slopeHit (railShift x) x := by
  obtain ⟨ht,⟨a,b⟩,hw,hu⟩ := mem_filter.mp h
  have hc := (mem_rail_cells (mem_filter.mp ht).1 _).mp hw
  have hv : (x:ℤ) ∣ (a:ℤ)^2+railShift x*b^2 := by
    rw [cell_signed_value hc]
    split <;> simp
  have hb : x.Coprime b := (Nat.coprime_mul_iff_right.mp hu).2
  obtain ⟨i,j,he⟩ := hb.isCoprime
  refine ⟨a*j,?_⟩
  rw [show ((a:ℤ)*j)^2+railShift x = ((a:ℤ)^2+railShift x*b^2)*j^2 +
      x*(i*railShift x*(1+j*b)) by
    linear_combination -railShift x*(1+j*b)*he]
  exact dvd_add (dvd_mul_of_dvd_left hv _) (dvd_mul_right _ _)

theorem slope_shear_step (h : slopeHit k v) (hs : slopeHit k g)
    (hp : g.Prime) (hu : g.Coprime 2) (hk : ¬(g:ℤ) ∣ k) :
    slopeHit k (g*v) := by
  obtain ⟨t,f,he⟩ := h
  rw [slopeHit,Nat.cast_mul]
  by_cases hd : g ∣ v
  · have ht : ¬ (g:ℤ) ∣ t := by
      intro ht
      apply hk
      exact (dvd_add_right (dvd_pow ht (by norm_num : 2 ≠ 0))).mp
        (he ▸ dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hd) _)
    have hit : IsCoprime (g:ℤ) (2*t) := by
      have h1 : IsCoprime (g:ℤ) 2 := by exact_mod_cast hu.isCoprime
      have h2 := (hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr ht)).isCoprime
      have hr : IsCoprime (g:ℤ) t := by
        rw [Int.natCast_natAbs] at h2
        rcases le_total 0 t with h|h
        · rwa [abs_of_nonneg h] at h2
        rw [abs_of_nonpos h] at h2
        obtain ⟨r,s,e⟩ := h2
        exact ⟨r,-s,by linarith⟩
      exact h1.mul_right hr
    obtain ⟨m,j,hi⟩ := hit
    obtain ⟨w,hw⟩ := Int.ofNat_dvd.mpr hd
    refine ⟨t-v*j*f,m*f+w*j^2*f^2,?_⟩
    linear_combination he - v*f*hi + v*j^2*f^2*hw
  · obtain ⟨t',ha⟩ := hs
    have hc := (hp.coprime_iff_not_dvd.mpr hd).isCoprime
    obtain ⟨i,j,hi⟩ := id hc
    exact ⟨t'+i*g*(t-t'),hc.mul_dvd
      (by rw [show (t'+i*g*(t-t'))^2+k =
            t'^2+k + g*(i*(t-t')*(2*t'+i*g*(t-t'))) by ring]
          exact dvd_add ha (dvd_mul_right _ _))
      (by rw [show (t'+i*g*(t-t'))^2+k = t^2+k + v*(j*(t'-t)*(t'+i*g*(t-t')+t)) by
            linear_combination (t-t')*(t'+i*g*(t-t')+t)*hi]
          exact dvd_add (show (v:ℤ) ∣ t^2+k from ⟨f,he⟩) (dvd_mul_right _ _))⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
