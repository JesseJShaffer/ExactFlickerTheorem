module

public import RepeatOctavePrice

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem rep_paid_clip {N J a i : ℕ} (ha : 1 ≤ a)
    (hs : 2^(5*slotOctave J (1600*a)) ≤ N)
    (hc : 2400*2^J*(a+3) ≤ (2:ℕ)^a) (hi : i ∈ Finset.range N) :
    100*(∑ j ∈ Finset.range N,repPay N J a (N*N+i+j+1)) ≤ (↑N.factorial:ℚ)*N*N := by
  have hn := lt_of_lt_of_le (by positivity) hs
  have hg := Finset.sum_le_sum (s:=Finset.range N) (fun j hj =>
    rep_rank_price (J:=J) hn ha (tapered_frame_address hi hj).1 (tapered_frame_address hi hj).2)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at hg
  have ht := rep_top_clip (rep_octave_onset ha hs) hi hc
  have he := rep_base_clip hs (N*N+i)
  have hm : (0:ℚ) ≤ ↑N.factorial*N := by positivity
  linarith only [hg,mul_le_mul_of_nonneg_left ht hm,mul_le_mul_of_nonneg_left he hm]

theorem rep_paid_triangle {N J a : ℕ} (ha : 1 ≤ a)
    (hs : 2^(5*slotOctave J (1600*a)) ≤ N) (hc : 2400*2^J*(a+3) ≤ (2:ℕ)^a) :
    100*phaseTriangle (N*N) N (repPay N J a) ≤ (↑N.factorial:ℚ)*(N:ℚ)^3 := by
  unfold phaseTriangle
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun _ h => rep_paid_clip ha hs hc h)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  ring

def repRemainder (N J a x : ℕ) : ℚ :=
  if repClass J a x then min (taperedDebit N N.factorial x) 0 else taperedDebit N N.factorial x

theorem rep_signed_identity (N J a x : ℕ) :
    repRemainder N J a x + repPay N J a x = taperedDebit N N.factorial x := by
  unfold repRemainder repPay
  split
  · rw [min_add_max,add_zero]
  rw [add_zero]

theorem rep_prime_floor {N J a : ℕ} (ha : 1 ≤ a)
    (hs : 2^(5*slotOctave J (1600*a)) ≤ N) (hc : 2400*2^J*(a+3) ≤ (2:ℕ)^a) :
    taperedFloor N N.factorial - (↑N.factorial:ℚ)*(N:ℚ)^3/100 -
    phaseTriangle (N*N) N (repRemainder N J a) ≤
       taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have he := tapered_shell_floor (lt_of_lt_of_le (by positivity) hs) N.factorial
  have h := rep_paid_triangle ha hs hc
  unfold phaseTriangle at *
  simp_rw [← rep_signed_identity N J a,Finset.sum_add_distrib] at he
  linarith only [h,he]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
