import DistinctLabelProducts
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

private theorem propagate {a b c d T : ℤ} (ha : 0 < a) (ht : 0 < T) (hb : T*a ≤ 4*b)
    (hc : 2*T*b-d*a ≤ 4*c) (hd : 0 ≤ d) (he : 4*d ≤ T^2) :
    T*b ≤ 4*c := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left hc ht.le,
    mul_le_mul_of_nonneg_left hb hd,
    mul_le_mul_of_nonneg_right he (show 0 ≤ b by nlinarith only [hb,mul_pos ht ha])]

/-- For signed weights, a large positive total forces simultaneous positive
products of distinct labels. The allowed order depends on two measured costs. -/
theorem distinct_growth {S : Finset ℕ} {w : ℕ → ℤ} {T : ℤ} (ht : 0 < T)
    (hm : T ≤ 2*(∑ p ∈ S, w p)) (j : ℕ)
    (he : 32*(j:ℤ)*(∑ p ∈ S, w p^2) ≤ T^2)
    (hw : ∀ p ∈ S, 8*(j:ℤ)*|w p| ≤ T) :
    0 < distinctRead w j S ∧
    T * distinctRead w j S ≤ 4 * distinctRead w (j+1) S ∧
    ∀ p ∈ S, |distinctRead w j (S.erase p)| ≤ 2 * distinctRead w j S := by
  induction j with
  | zero =>
    simp only [distinctRead,mul_one]
    refine ⟨by norm_num,by linarith,fun _ _ => by norm_num⟩
  | succ j ih =>
    push_cast at he hw
    have hq : 0 ≤ ∑ p ∈ S, w p^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    obtain ⟨ha,hb,hc⟩ := ih (by linarith only [he,hq])
      (fun p hp => by linarith only [hw p hp,abs_nonneg (w p)])
    have hp : 0 < distinctRead w (j+1) S := by linarith only [mul_pos ht ha,hb]
    refine ⟨hp,?_,fun p h => ?_⟩
    · have hd : (∑ p ∈ S, w p^2*distinctRead w j (S.erase p)) ≤
          (∑ p ∈ S, w p^2)*(2*distinctRead w j S) := by
        rw [sum_mul]
        refine sum_le_sum (fun p h => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        exact (le_abs_self _).trans (hc p h)
      apply propagate (d := 8*((j:ℤ)+1)*(∑ p ∈ S, w p^2)) ha ht hb _ (by positivity)
        (by linarith only [he])
      rw [distinct_recurrence]
      linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ (j:ℤ)+1 by positivity),
        mul_le_mul_of_nonneg_right hm hp.le]
    · rw [show distinctRead w (j+1) (S.erase p) = distinctRead w (j+1) S -
          ((j:ℤ)+1)*w p*distinctRead w j (S.erase p) from by
            linarith only [distinct_erase w j S h]]
      apply (abs_sub _ _).trans
      rw [abs_of_pos hp,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℤ)+1)]
      have hh := mul_le_mul (hw p h) (hc p h) (abs_nonneg _) ht.le
      linarith only [hh,hb]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
