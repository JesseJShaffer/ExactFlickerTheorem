module

public import TangentDebit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem tangent_triangle {N Q j : ℕ} (he : Q ≤ quadCover N)
    (hj : 1≤j) (hn : 2^(j*192)≤N) (hb : N≤2^((j+1)*192)) :
    (j:ℚ)*(phaseTriangle (N*N) N (quadRelayRest N Q (N/64))-
      phaseTriangle (N*N) N (tangentRest N Q)) ≤
      38400000*(N.factorial:ℚ)*N^3 := by
  let F := fun x => quadRelayRest N Q (N/64) x - tangentRest N Q x
  have ht := Finset.sum_le_sum (s:=Finset.range N)
    (fun i hi => tangent_clip (Finset.mem_range.mp hi) he hj hn hb)
  change (∑ i∈Finset.range N, (j:ℚ)*(∑ k∈Finset.range N,F (N*N+i+k+1))) ≤
    (∑ _i∈Finset.range N,38400000*(N.factorial:ℚ)*N^2) at ht
  rw [← Finset.mul_sum, Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  simp only [F,Finset.sum_sub_distrib] at ht
  exact ht.trans_eq (by ring)

theorem tangent_prime_floor {N Q j : ℕ} (he : Q ≤ quadCover N)
    (hj : 1≤j) (hn : 2^(j*192)≤N) (hb : N≤2^((j+1)*192)) :
    (966/1000-38400000/(j:ℚ))*(N.factorial:ℚ)*N^3 -
      phaseTriangle (N*N) N (tangentRest N Q) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have ha : 4000≤N := le_trans (by norm_num : 4000 ≤ 2^12)
    ((Nat.pow_le_pow_right (by norm_num : 0<(2:ℕ)) (by linarith : 12≤j*192)).trans hn)
  refine lt_of_le_of_lt ?_ (quad_relay_floor ha he (Nat.mul_div_le N 64))
  have hp : 0<(j:ℚ) := by exact_mod_cast (show 0<j by linarith)
  have hw := tangent_triangle he hj hn hb
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,mul_sub (j:ℚ) _ (phaseTriangle _ _ (quadRelayRest _ _ _))]
  rw [← mul_assoc,← mul_assoc,mul_sub (j:ℚ),mul_div_cancel₀ _ hp.ne']
  linarith only [hw]

theorem tangent_stage {N : ℕ} (hn : 192 ≤ Nat.log 2 N) :
    let j := Nat.log 2 N / 192
    1≤j ∧ 2^(j*192)≤N ∧ N≤2^((j+1)*192) := by
  have hp : N ≠ 0 := fun h => by simp [h] at hn
  refine ⟨(Nat.le_div_iff_mul_le (by norm_num)).mpr (by simpa using hn),
    (Nat.pow_le_pow_right (by norm_num : 0<(2:ℕ)) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 hp),?_⟩
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1<(2:ℕ)) N).le.trans ?_
  apply Nat.pow_le_pow_right (by norm_num)
  have ht := Nat.mod_lt (Nat.log 2 N) (by norm_num : 0<192)
  linarith only [ht,Nat.mod_add_div (Nat.log 2 N) 192]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
