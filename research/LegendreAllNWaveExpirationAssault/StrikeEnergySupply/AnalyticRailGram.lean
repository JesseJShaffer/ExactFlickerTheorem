import AnalyticClipSupports
import SupportCombs
import CombClip
import CombOrthogonality

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
variable {P S T : Finset ℕ} {A B : ℕ}

def railRead (P : Finset ℕ) (f : Finset ℕ → ℝ) (x : ℕ) :=
  ∑ S ∈ P.powerset, (railMass S * f S) * combTrack S x

def railBill (P : Finset ℕ) (f : Finset ℕ → ℝ) :=
  railArea P (fun S => f S * combLength S)

theorem rail_gram_pair (ha : A ≤ B) (hs : primeRails S) (ht : primeRails T)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(∑ x ∈ Ioc A B, (u*combTrack S x)*(v*combTrack T x)) -
      ((B:ℝ)-A)*u*v*jointLevel S T| ≤
      (u*combLength S)*(v*combLength T) := by
  have h := comb_gram_clip hs ht A B ha
  have h1 : |(combGram S T A B:ℝ)-((B:ℝ)-A)*jointLevel S T| ≤
      (combLength S:ℝ)*combLength T := by
    exact_mod_cast le_trans (le_add_of_nonneg_right (Int.natCast_nonneg _)) h
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hu hv)
  rw [←abs_of_nonneg (mul_nonneg hu hv),← abs_mul] at h2
  rw [abs_of_nonneg (mul_nonneg hu hv)] at h2
  have he : (∑ x ∈ Ioc A B, (u*combTrack S x)*(v*combTrack T x)) =
      u*v*(combGram S T A B:ℝ) := by
    simp only [combGram,Int.cast_sum,mul_sum,Int.cast_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [he, show u*v*(combGram S T A B:ℝ) - ((B:ℝ)-A)*u*v*jointLevel S T =
      u*v*((combGram S T A B:ℝ)-((B:ℝ)-A)*jointLevel S T) by ring]
  exact h2.trans_eq (by ring)

theorem rail_gram_clip (ha : A ≤ B) (h : primeRails P)
    {f : Finset ℕ → ℝ} (hf : ∀ S, 0 ≤ f S) :
    |(∑ x ∈ Ioc A B, railRead P f x ^ 2) -
      ((B:ℝ)-A)*railArea P (fun S => f S ^ 2)| ≤ (railBill P f)^2 := by
  let u := fun S => railMass S*f S
  have hu (S) : 0 ≤ u S := mul_nonneg (rail_mass_nonneg _) (hf S)
  have he : (∑ x ∈ Ioc A B, railRead P f x ^ 2) =
      ∑ S ∈ P.powerset, ∑ T ∈ P.powerset,
        ∑ x ∈ Ioc A B, (u S*combTrack S x)*(u T*combTrack T x) := by
    unfold railRead
    simp only [sq,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hm : ((B:ℝ)-A)*railArea P (fun S => f S ^ 2) =
      ∑ S ∈ P.powerset, ∑ T ∈ P.powerset,
        ((B:ℝ)-A)*u S*u T*jointLevel S T := by
    rw [railArea,mul_sum]
    refine sum_congr rfl fun S hs => ?_
    rw [sum_eq_single_of_mem S hs]
    · rw [jointLevel,ite_eq_left rfl]
      unfold u
      linear_combination -(((B:ℝ)-A)*railMass S*f S^2) * rail_load (rail_sub h hs)
    intro T _ ht
    simp [jointLevel,Ne.symm ht]
  have hc : railBill P f = ∑ S ∈ P.powerset, u S * combLength S :=
    sum_congr rfl fun _ _ => (mul_assoc ..).symm
  rw [he,hm,hc,sq,sum_mul,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun S hs => ?_
  rw [←sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun T ht =>
    rail_gram_pair ha (rail_sub h hs) (rail_sub h ht) (hu _) (hu _))

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
