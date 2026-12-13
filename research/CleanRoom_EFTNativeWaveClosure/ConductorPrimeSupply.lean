module

public import ConductorTriangle

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem conductor_shell_bound {N : ℕ} (hn : 2 ≤ N) (B : ℕ) :
    864*|phaseTriangle (N*N) N (taperedDebit N B) +
      taperedMass N B * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) -
      (B:ℚ)*(N-1:ℚ)*(N:ℚ)^2| ≤ (B:ℚ)*(29*(N:ℚ)^3+468*(N:ℚ)^2) := by
  have he : phaseTriangle (N*N) N (taperedShadow N B) =
      phaseTriangle (N*N) N (taperedDebit N B) +
        taperedMass N B * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
    unfold phaseTriangle
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨h1,h2⟩ := tapered_frame_address hi hj
    exact tapered_shadow_split (by linarith) h1 h2 B
  rw [← he]
  exact conductor_triangle_error hn _ _

theorem conductor_shell_floor {N B : ℕ} (hn : 4000 ≤ N) (hb : 0 < B) :
    966/1000*(B:ℚ)*(N:ℚ)^3 < phaseTriangle (N*N) N (taperedDebit N B) +
      taperedMass N B * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have he := conductor_shell_bound (show 2 ≤ N by linarith) B
  have hl := (mul_le_mul_of_nonneg_left (neg_le_abs _) (show (0:ℚ) ≤ 864 by norm_num)).trans he
  have hn' : 4000 ≤ (N:ℚ) := by exact_mod_cast hn
  have hp : 0 < (B:ℚ)*(N:ℚ)^2 := by
    have : 0 < N := by linarith
    positivity
  linarith only [hl,mul_le_mul_of_nonneg_left hn' hp.le,hp]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
