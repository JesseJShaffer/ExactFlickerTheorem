module

public import PackedResidual

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


def packedCredit (N J a i b c : ℕ) (l : Bool) : ℚ :=
  (9574-10*((c:ℚ)+conductorExtra l))/10000 * N.factorial*(N:ℚ)^2 -
  ∑ j ∈ Finset.range N,packedRest N J a b l (N*N+i+j+1)

theorem packed_clip_balance {N J a i b c : ℕ} (l : Bool)
    (hn : 5757600 ≤ Nat.log 2 N) (hj : 3 ≤ J) (ha : 2*J+17 ≤ a)
    (hs : 2^(5*slotOctave J (1600*a)) ≤ N)
    (hi : i ∈ Finset.range N) (hc : conductorEarly (cubeScale N) b c) :
    packedCredit N J a i b c l +
      (∑ j ∈ Finset.range N,taperedDebit N N.factorial (N*N+i+j+1)) ≤
      (966:ℚ)/1000 * N.factorial*(N:ℚ)^2 := by
  have hp := lt_of_lt_of_le (by positivity) hs
  obtain ⟨hb,he⟩ := conductor_early_price hn hc (N*N+i)
  have hm := Finset.sum_le_sum (s:=Finset.range N) (fun j hj =>
    packed_residual_row (J:=J) (a:=a) l hp hb
      (tapered_frame_address hi hj).1 (tapered_frame_address hi hj).2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hm
  unfold cubeClip at he
  rw [← slot_rank_translate] at he
  have hz : (0:ℚ) ≤ ↑N.factorial*N := by positivity
  have hq := mul_le_mul_of_nonneg_left he hz
  have hl := mul_le_mul_of_nonneg_left (conductor_late_price hn hi l) hz
  have hw := packed_clip hn hj ha hs hi
  unfold packedCredit
  linarith only [hm,hq,hl,hw]

/-- The combined first-source and square charges reserve 86 units per
10,000. Every late or early decision can be made separately per shift. -/
theorem packed_prime_floor {N J a : ℕ}
    (hn : 5757600 ≤ Nat.log 2 N) (hj : 3 ≤ J) (ha : 2*J+17 ≤ a)
    (hs : 2^(5*slotOctave J (1600*a)) ≤ N)
    (b c : ℕ → ℕ) (l : ℕ → Bool)
    (hc : ∀ i ∈ Finset.range N,conductorEarly (cubeScale N) (b i) (c i)) :
    (∑ i ∈ Finset.range N,packedCredit N J a i (b i) (c i) (l i)) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have ht := (turn_index_bounds hn)
  have hN : 4000 ≤ N :=
    (show 4000 ≤ (2:ℕ)^12 by norm_num).trans (by
      have he := ht.2.1
      rw [← pow_mul] at he
      exact (Nat.pow_le_pow_right (by norm_num) (show 12 ≤ turnIndex N * 64 by linarith [ht.1])).trans he)
  have hg := Finset.sum_le_sum (fun i hi => packed_clip_balance (l i) hn hj ha hs hi (hc i hi))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hg
  have hl := conductor_shell_floor hN (Nat.factorial_pos N)
  unfold phaseTriangle at hl ⊢
  linarith only [hl,hg]



end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
