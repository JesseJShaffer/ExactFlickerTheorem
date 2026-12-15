import PeriodicLabelBand
import LabelBandCuts
import OwnerTurnoverRead
import PricedCrestTurns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem high_band {N T A L D : ℕ} {f : ℕ → ℤ}
    (hd : 0 < D) (ht : D^2*30 ≤ T) (hn : 16*T^33 ≤ N)
    (ha : 0 < A) (hh : N ≤ T*A) (he : A+L ≤ N+1) {z : ℕ} (hz : 0 < z)
    (hf : ∀ p, |f p| ≤ ((1:ℕ):ℤ)) (hper : ∀ p d, D ∣ d → f (p+d)=f p) :
    (T:ℤ)*|paidChunk crestSign (highLabel f z) N A L| ≤ 43*(N:ℤ)^2 := by
  obtain ⟨B,R,hb,hr,h⟩ := high_band_parts (f := f) (c := crestSign) ha he hz
  have h1 := periodic_paid_band hd ht hn ha hh (show A+B ≤ N+1 by linarith) hf hper
  have hf' (p : ℕ) : |highLabel f z p| ≤ ((1:ℕ):ℤ) := by
    unfold highLabel
    split
    · exact hf p
    norm_num
  have hp : 0 < T := (Nat.mul_pos (pow_pos hd _) (by norm_num : 0 < 30)).trans_le ht
  have h2 := short_paid_chunk (B := R) crestSign_bound hf' hp
    (show 0 < A+B by linarith) (by nlinarith : N ≤ T*(A+B))
  have h3 : (T:ℤ)*(2*1*1*R*N*T) ≤ (N:ℤ)^2 := by
    exact_mod_cast (show T*(2*1*1*R*N*T) ≤ N^2 by
      linarith only [Nat.mul_le_mul_right N hn,
        Nat.mul_le_mul_right N (Nat.pow_le_pow_right hp (by norm_num : 2 ≤ 33)),
        Nat.mul_le_mul_right (N*T*T) hr,show 0 ≤ N*T*T by positivity])
  rw [h]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Int.natCast_nonneg T)).trans ?_
  rw [mul_add]
  push_cast at h2
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg T),h3]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
