import OrderedFourOwners
import ColumnSupport
import ColumnTranspose
import LabelEnergy
import TripleSurplus
import PrefixColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def fourLabels (N K : ℕ) := orderedFour (columnLabels N) (labelRead N K)

def octaveFour (Z : ℕ) (K : ℕ → ℕ) := ∑ N ∈ Ico Z (2*Z), fourLabels N (K N)

def repeatedBound (Z : ℕ) : ℤ := 114*(10000*(Nat.log 2 Z:ℤ)^3*(Z:ℤ)^3)^2

theorem repeated_octave {Z : ℕ} (hz : 2^128 ≤ Z) :
    1024*(Z:ℤ)*repeatedBound Z ≤ (Z:ℤ)^8 := by
  let k := Nat.log 2 Z
  have hk : 128 ≤ k := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hz
  have ht : 2^66*k^8 ≤ Z := (octave_eight hk).trans (Nat.pow_log_le_self 2 (by linarith))
  have hh : 1024*114*10000^2*k^6 ≤ Z := by
    apply le_trans _ ht
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by linarith) (by norm_num))
  have he : 1024*114*10000^2*(k:ℤ)^6 ≤ (Z:ℤ) := by exact_mod_cast hh
  unfold repeatedBound
  unfold k at he
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (Z:ℤ)^7 by positivity)]

theorem octave_comparison {Z : ℕ} (hz : 2^128 ≤ Z) {K : ℕ → ℕ}
    (hu : ∀ N ∈ Ico Z (2*Z), K N ≤ N) :
    1024*(∑ N ∈ Ico Z (2*Z), cutExcess N (K N)^4) ≤
      2048*octaveFour Z K + (Z:ℤ)^8 := by
  have h : (∑ N ∈ Ico Z (2*Z), cutExcess N (K N)^4) ≤
      ∑ N ∈ Ico Z (2*Z), (2*fourLabels N (K N) + repeatedBound Z) := by
    refine sum_le_sum fun N hN => ?_
    obtain ⟨ha,hb⟩ := mem_Ico.mp hN
    rw [transpose_cut (hu N hN)]
    apply (quartic_loss _ _).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (label_square_cap hz ha hb.le _) 2)
      (by norm_num))
  rw [sum_add_distrib,←mul_sum,sum_const,Nat.card_Ico,show 2*Z-Z=Z by rw [two_mul,Nat.add_sub_cancel_left],
    nsmul_eq_mul] at h
  unfold octaveFour
  linarith only [h,repeated_octave hz]

theorem octave_forced {Z N : ℕ} (hz : 2^128 ≤ Z) {K : ℕ → ℕ}
    (hu : ∀ s ∈ Ico Z (2*Z), K s ≤ s) (hn : N ∈ Ico Z (2*Z))
    (he : (N:ℤ)^2 ≤ 2*cutExcess N (K N)) :
    (Z:ℤ)^8 < 33*octaveFour Z K := by
  have hr := (mem_Ico.mp hn).1
  have hc : (Z:ℤ)^2 ≤ (N:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hr 2
  have h := pow_le_pow_left₀ (sq_nonneg (Z:ℤ)) (hc.trans he) 4
  have hs : cutExcess N (K N)^4 ≤ ∑ t ∈ Ico Z (2*Z), cutExcess t (K t)^4 :=
    single_le_sum (f := fun t => cutExcess t (K t)^4) (fun _ _ => by positivity) hn
  have hp : 0 < (Z:ℤ)^8 := pow_pos (by exact_mod_cast (show 0 < Z by linarith)) _
  linarith only [hp,h,hs,octave_comparison hz hu]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
