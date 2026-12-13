module

public import ConductorPrimeSupply

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def conductorError (N B : ℕ) : ℚ :=
  min ((B:ℚ)*N*((N:ℚ)^2-1)/12)
      ((B:ℚ)*(29*(N:ℚ)^3+468*(N:ℚ)^2)/864)

theorem conductor_joint_error {N : ℕ} (hn : 2 ≤ N) (B : ℕ) :
    |phaseTriangle (N*N) N (taperedDebit N B) +
      taperedMass N B * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) -
      (B:ℚ)*(N-1:ℚ)*(N:ℚ)^2| ≤ conductorError N B := by
  refine le_min (tapered_shell_error (by linarith : 1 ≤ N) B) ?_
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_comm _ _).le.trans (conductor_shell_bound hn B)

theorem conductor_joint_floor {N : ℕ} (hn : 2 ≤ N) (B : ℕ) :
    (B:ℚ)*(N-1:ℚ)*(N:ℚ)^2 - conductorError N B -
       phaseTriangle (N*N) N (taperedDebit N B) ≤
      taperedMass N B * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  linarith only [(abs_le.mp (conductor_joint_error hn B)).1]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
