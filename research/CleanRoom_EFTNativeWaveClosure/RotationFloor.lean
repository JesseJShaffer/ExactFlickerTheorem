module

public import RotationPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem turn_prime_floor {N J : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hs : 2^(5*slotOctave J 100) ≤ N)
    (a c : ℕ → ℕ) (hc : ∀ i ∈ Finset.range N,terminalCut (cubeScale N) (a i) (c i)) :
    (∑ i ∈ Finset.range N,turnBalance N J i (a i) (c i)) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) :=
  lt_of_le_of_lt (Finset.sum_le_sum (fun i hi => turn_balance_comparison hn hi (a i) (c i)))
    (cube_choice_prime_floor hn hs a c hc)

theorem turn_first_prime_floor {N J : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hs : 2^(5*slotOctave J 100) ≤ N) :
    (713:ℚ)/1000*N.factorial*(N:ℚ)^3 -
      phaseTriangle (N*N) N (turnRemainder N J (200*cubeScale N)) <
    taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have h := turn_prime_floor hn hs (fun _ => 200*cubeScale N) (fun _ => 184)
    (fun _ _ => Or.inl ⟨rfl,rfl⟩)
  unfold turnBalance at h
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at h
  rw [show (713:ℚ)/1000*N.factorial*(N:ℚ)^3 =
    (N:ℚ)*((897-(↑(184:ℕ):ℚ))/1000*N.factorial*(N:ℚ)^2) by norm_num; ring]
  exact h


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
