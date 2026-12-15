import SupportCombs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
variable {P S : Finset ℕ} {p : ℕ}

def railLog (S : Finset ℕ) : ℝ := ∑ p ∈ S, Real.log p

def railMass (S : Finset ℕ) : ℝ := (combLoad S:ℝ)⁻¹

def railTop (L : ℝ) (S : Finset ℕ) : ℝ := max (L-railLog S) 0

def railDrop (L : ℝ) (p : ℕ) (S : Finset ℕ) :=
  min (Real.log p) (railTop L S)

def railArea (P : Finset ℕ) (f : Finset ℕ → ℝ) :=
  ∑ S ∈ P.powerset, railMass S * f S

theorem rail_sub (h : primeRails P) (hs : S ∈ P.powerset) : primeRails S :=
  fun _ hp => h _ (mem_powerset.mp hs hp)

theorem rail_erase (h : primeRails P) (p : ℕ) : primeRails (P.erase p) :=
  fun _ hp => h _ (mem_of_mem_erase hp)

theorem rail_log_nonneg (S : Finset ℕ) : 0 ≤ railLog S :=
  sum_nonneg fun _ _ => Real.log_natCast_nonneg _

theorem rail_mass_nonneg (S : Finset ℕ) : 0 ≤ railMass S := by
  unfold railMass
  positivity

theorem rail_load (hs : primeRails S) : railMass S * combLoad S = 1 := by
  have he : 0 < combLoad S := prod_pos fun _ h => Nat.sub_pos_of_lt (hs _ h).one_lt
  exact inv_mul_cancel₀ (by positivity)

theorem rail_mass_insert (hp : p.Prime) (h : p ∉ S) :
    railMass (insert p S) = railMass S / (p-1:ℝ) := by
  rw [railMass,comb_load_step h,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one,
    mul_inv_rev,railMass,div_eq_mul_inv]

theorem rail_top_insert (h : p ∉ S) (L : ℝ) :
    railTop L (insert p S) = railTop L S - railDrop L p S := by
  unfold railDrop railTop railLog
  rw [sum_insert h]
  have := Real.log_natCast_nonneg p
  rcases le_total (L-∑ q ∈ S, Real.log q) 0 with ha|ha
  · rw [max_eq_right ha,min_eq_right this,max_eq_right (by linarith),sub_zero]
  rw [max_eq_left ha]
  rcases le_total (Real.log p) (L-∑ q ∈ S, Real.log q) with hb|hb
  · rw [min_eq_left hb,max_eq_left (by linarith)]
    ring
  rw [min_eq_right hb,max_eq_right (by linarith),sub_self]

theorem rail_area_mono {f g : Finset ℕ → ℝ} (h : ∀ S ∈ P.powerset, f S ≤ g S) :
    railArea P f ≤ railArea P g :=
  sum_le_sum fun S hs => mul_le_mul_of_nonneg_left (h S hs) (rail_mass_nonneg S)

theorem rail_area_split (hp : p ∈ P) (f : Finset ℕ → ℝ) :
    railArea P f = railArea (P.erase p) f +
      ∑ S ∈ (P.erase p).powerset, railMass (insert p S)*f (insert p S) := by
  simpa only [railArea,insert_erase hp] using sum_powerset_insert (notMem_erase p P)
    (fun S => railMass S*f S)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
