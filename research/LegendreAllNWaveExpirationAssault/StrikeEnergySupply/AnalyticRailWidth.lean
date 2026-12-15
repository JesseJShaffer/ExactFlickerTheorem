import AnalyticRailBand
import AnalyticClipSupports
import AnalyticSignedHead
import AnalyticHeadGain
import AnalyticStrikeFold
import AnalyticNearPrice
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
open CubicRSCTrapezoidGrammar
variable {b p : ℕ} {S : Finset ℕ} {X : ℝ}

theorem mass_all (b : ℕ) :
    ∑ S ∈ (pulseBank b).powerset, railMass S = headGain b := by
  have he : headGain b = ∏ p ∈ pulseBank b, (1+(((p-1:ℕ):ℝ))⁻¹) := by
    refine prod_congr rfl fun p hp => ?_
    have h := (mem_filter.mp hp).2
    have hh : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h.one_lt)
    rw [Nat.cast_sub h.one_le,Nat.cast_one]
    field_simp
    ring
  rw [he,prod_one_add]
  exact sum_congr rfl (fun S _ => by simp only [railMass,combLoad,Nat.cast_prod,prod_inv_distrib])

theorem railSlope_le (hb : 1 ≤ b) :
    railSlope (pulseBank b) ≤ Real.log b + 3 := by
  have he : (Ioc 1 b).filter Nat.Prime = pulseBank b := by
    ext p
    simp only [pulseBank,mem_filter,mem_Ioc,mem_Icc,Nat.lt_iff_add_one_le]
  simpa only [nearPrice,one_mul,he,railSlope] using
    (near_price_control (le_refl 1) hb).2

theorem rail_inside (hp : p ∈ S) : Real.log p ≤ railLog S :=
  single_le_sum (f:=fun p : ℕ => Real.log p) (fun i _ => Real.log_natCast_nonneg i) hp

theorem rail_floor (hp : p.Prime) :
    p ∈ pulseBank ⌊Real.exp X⌋₊ ↔ Real.log p ≤ X := by
  simp only [pulseBank,mem_filter,mem_Icc,hp,hp.two_le,true_and,and_true]
  rw [Nat.le_floor_iff (Real.exp_pos _).le,Real.log_le_iff_le_exp (by have := hp.pos; positivity)]

theorem rail_head_size (hx : 32 ≤ X) :
    32 ≤ ⌊Real.exp X⌋₊ ∧ Real.log (⌊Real.exp X⌋₊:ℝ) ≤ X := by
  have hh : 32 ≤ ⌊Real.exp X⌋₊ := (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by
    push_cast
    linarith [Real.add_one_le_exp X])
  have h1 : (0:ℝ) < ⌊Real.exp X⌋₊ := Nat.cast_pos.mpr (by linarith)
  exact ⟨hh,(Real.log_le_iff_le_exp h1).mpr (Nat.floor_le (Real.exp_pos _).le)⟩

theorem rail_prefix_upper (b : ℕ) (hx : 32 ≤ X) :
    (∑ S ∈ railPrefix b X, railMass S) ≤ 5*X := by
  have hh := rail_head_size hx
  refine le_trans ?_ ((gain_log_limit hh.1).trans (by linarith [hh.2] : _ ≤ 5*X))
  rw [←mass_all]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => rail_mass_nonneg _)
  intro S hs
  obtain ⟨h1,h2⟩ := mem_filter.mp hs
  exact mem_powerset.mpr (fun p hp => (rail_floor (rail_sub (pulse_rails _) h1 _ hp)).mpr
    ((rail_inside hp).trans h2))

def railBelt (b : ℕ) (X : ℝ) :=
  railPrefix b (7*X/10) \ railPrefix b (X/25)

theorem rail_belt_lower (hb : 0 < b) (hx : 800 ≤ Real.log b) :
    3*Real.log b/20 ≤ ∑ S ∈ railBelt b (Real.log b), railMass S := by
  have h0 : Real.log b/25 ≤ 7*Real.log b/10 := by linarith
  have hi : railPrefix b (Real.log b/25) ⊆ railPrefix b (7*Real.log b/10) :=
    fun S hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.trans h0⟩
  unfold railBelt
  rw [sum_sdiff_eq_sub hi]
  linarith only [rail_prefix_mass hb (show 7*Real.log b/10 ≤ Real.log b by linarith),
    rail_prefix_upper b (show 32 ≤ Real.log b/25 by linarith)]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
