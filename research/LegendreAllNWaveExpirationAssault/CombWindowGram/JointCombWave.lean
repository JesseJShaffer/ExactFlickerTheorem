import CombClip
import SupportCombs
import UnitColumnPacking
import CombOrthogonality
import SupportCopies
import CombTotalPrice

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

/-- All physical gears up to D, including their repeated power clocks. -/
def jointComb (D x : ℕ) : ℤ :=
  ∑ i ∈ range D, (↑(D/(i+1)):ℤ)*combTrack (i+1).primeFactors x

theorem joint_unit {D x : ℕ}
    (hx : ∀ p : ℕ, p.Prime → p ∣ x → D < p) :
    jointComb D x = (earlyProduction D:ℤ) := by
  rw [jointComb,earlyProduction,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : combTrack (i+1).primeFactors x = 1 := by
    apply comb_unit
    intro p hp hd
    exact (hx p (Nat.prime_of_mem_primeFactors hp) hd).not_ge
      ((Nat.le_of_dvd (Nat.succ_pos i) (Nat.dvd_of_mem_primeFactors hp)).trans (mem_range.mp hi))
  rw [he,mul_one]

theorem joint_comb_expand (A B D : ℕ) :
    (∑ x ∈ Ioc A B, jointComb D x ^ 2) =
      ∑ i ∈ range D, (↑(D/(i+1)):ℤ) * ∑ j ∈ range D, (↑(D/(j+1)):ℤ) *
        combGram (i+1).primeFactors (j+1).primeFactors A B := by
  simp only [combGram,jointComb,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun x _ => ?_
  ring

theorem joint_comb_row {A B : ℕ} (hab : A ≤ B) (D d : ℕ) :
    (∑ j ∈ range D, (↑(D/(j+1)):ℤ)*combGram d.primeFactors (j+1).primeFactors A B)
    ≤ ((B:ℤ)-A)*D + (combLength d.primeFactors:ℤ)*(2*(D:ℤ)^2) := by
  have h (j : ℕ) :=
    comb_gram_clip (S:=d.primeFactors) (T:=(j+1).primeFactors)
      (fun _ hp => Nat.prime_of_mem_primeFactors hp) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      A B hab
  have hu (j : ℕ) : combGram d.primeFactors (j+1).primeFactors A B ≤
      ((B:ℤ)-A)*jointLevel d.primeFactors (j+1).primeFactors +
        (combLength d.primeFactors:ℤ)*combLength (j+1).primeFactors := by
    have ha := ((le_add_of_nonneg_right (Int.natCast_nonneg _)).trans (h j))
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans ha))
  apply (sum_le_sum (s:=range D) fun j _ =>
    mul_le_mul_of_nonneg_left (hu j) (Int.natCast_nonneg (D/(j+1)))).trans
  simp only [mul_add,mul_left_comm (↑(D/(_+1)):ℤ) ((B:ℤ)-A),
    mul_left_comm (↑(D/(_+1)):ℤ) (combLength d.primeFactors:ℤ),sum_add_distrib,←mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (Int.ofNat_le.mpr hab)))
    (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _))
  · exact_mod_cast common_load_bound D d
  exact_mod_cast track_clip_price D

theorem joint_comb_energy {A B : ℕ} (hab : A ≤ B) (D : ℕ) :
    (∑ x ∈ Ioc A B, jointComb D x ^ 2) ≤
      ((B:ℤ)-A)*D*earlyProduction D + 4*(D:ℤ)^4 := by
  rw [joint_comb_expand]
  apply (sum_le_sum (s:=range D) fun j _ =>
    mul_le_mul_of_nonneg_left (joint_comb_row hab D (j+1)) (Int.natCast_nonneg (D/(j+1)))).trans
  simp only [mul_add,sum_add_distrib,←mul_assoc,←sum_mul]
  have hv := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (track_clip_price D))
    (show 0 ≤ 2*(D:ℤ)^2 by positivity)
  simp only [Nat.cast_sum, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hv
  rw [earlyProduction,Nat.cast_sum]
  ring_nf at hv ⊢
  linarith only [hv]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
