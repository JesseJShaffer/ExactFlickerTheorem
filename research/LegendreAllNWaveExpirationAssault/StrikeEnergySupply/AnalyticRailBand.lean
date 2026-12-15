import SupportCombs
import SupportCopies
import UnitColumnPacking
import AnalyticClipSupports
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
open CubicRSCTrapezoidGrammar
variable {b D : ℕ} {S : Finset ℕ}

def railPrefix (b : ℕ) (X : ℝ) :=
  (pulseBank b).powerset.filter fun S => railLog S ≤ X

theorem pulse_rails (b : ℕ) : primeRails (pulseBank b) :=
  fun _ hp => (mem_filter.mp hp).2

theorem rail_support_log (h : primeRails S) :
    Real.log ((∏ p ∈ S, p:ℕ):ℝ) = railLog S := by
  rw [Nat.cast_prod,Real.log_prod]
  · rfl
  exact fun p hp => Nat.cast_ne_zero.mpr (h p hp).ne_zero

theorem rail_source_card (S : Finset ℕ) (hs : primeRails S) (D : ℕ) :
    (∑ i ∈ range D with (i+1).primeFactors = S, (↑(D/(i+1)):ℝ)) ≤
      (D:ℝ)*railMass S := by
  by_cases he : ∃ j : ℕ, (j+1).primeFactors = S
  · obtain ⟨j,rfl⟩ := he
    have h := common_load_bound D (j+1)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < combLoad (j+1).primeFactors from
      Nat.cast_pos.mpr (prod_pos fun _ hp => Nat.sub_pos_of_lt (hs _ hp).one_lt))
    rw [mul_assoc,rail_load hs,mul_one,sum_mul,sum_filter]
    simp only [jointLevel, @eq_comm _ (j+1).primeFactors, mul_ite,mul_zero] at h
    exact_mod_cast h
  have hx : (range D).filter (fun i => (i+1).primeFactors = S) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun i hi => he ⟨i,(mem_filter.mp hi).2⟩
  rw [hx,sum_empty]
  exact mul_nonneg (Nat.cast_nonneg _) (rail_mass_nonneg S)

theorem rail_prefix_cover (hd : D ≤ b) {X : ℝ} (hl : Real.log D ≤ X) :
    (earlyProduction D:ℝ) ≤ D * ∑ S ∈ railPrefix b X, railMass S := by
  have hi (i : ℕ) (h : i ∈ range D) : (i+1).primeFactors ∈ railPrefix b X := by
    have hid := Nat.succ_le_of_lt (mem_range.mp h)
    have hs : primeRails (i+1).primeFactors := fun _ hp => Nat.prime_of_mem_primeFactors hp
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun p hp =>
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs p hp).two_le,
        (Nat.le_of_mem_primeFactors hp).trans (hid.trans hd)⟩,hs p hp⟩),?_⟩
    rw [←rail_support_log hs]
    exact (Real.log_le_log (Nat.cast_pos.mpr (prod_pos fun _ hp => (hs _ hp).pos))
      (Nat.cast_le.mpr ((Nat.le_of_dvd (Nat.succ_pos _) (Nat.prod_primeFactors_dvd _)).trans hid))).trans hl
  rw [earlyProduction,Nat.cast_sum,←sum_fiberwise_of_maps_to hi,mul_sum]
  exact sum_le_sum fun S hs => rail_source_card S (rail_sub (pulse_rails _) (mem_filter.mp hs).1) _

theorem rail_prefix_mass (hb : 0 < b) {X : ℝ} (h : X ≤ Real.log b) :
    X/2 ≤ ∑ S ∈ railPrefix b X, railMass S := by
  let k := ⌊X⌋₊
  by_cases hx : X ≤ 0
  · exact (show X/2 ≤ 0 by linarith).trans (sum_nonneg fun S _ => rail_mass_nonneg S)
  have hk : Real.log (↑(2^k:ℕ):ℝ) ≤ max X 0 := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    have he : (k:ℝ) ≤ max X 0 := (Nat.floor_le (le_of_not_ge hx)).trans (le_max_left _ _)
    nlinarith
  rw [max_eq_left (le_of_not_ge hx)] at hk
  have hD : 2^k ≤ b := Nat.cast_le (α:=ℝ) |>.mp
    ((Real.log_le_log_iff (by positivity) (by positivity)).mp (hk.trans h))
  have he := rail_prefix_cover hD hk
  have h1 : ((k:ℝ)+2)*(↑(2^k:ℕ):ℝ) ≤ 2*(earlyProduction (2^k):ℝ) := by exact_mod_cast early_lower k
  have h2 : X < (k:ℝ)+1 := Nat.lt_floor_add_one X
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2^k:ℕ) by positivity)
  linarith only [he,h1,mul_le_mul_of_nonneg_right
    (show X ≤ (k:ℝ)+2 by linarith) (Nat.cast_nonneg (2^k:ℕ) : (0:ℝ) ≤ _)]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
