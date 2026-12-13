module

public import ConductorResidual

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def conductorExtra (l : Bool) : ℚ := if l=true then 8 else 0

def conductorCredit (N J a i b c : ℕ) (l : Bool) : ℚ :=
  (956-(c:ℚ)-conductorExtra l)/1000 * N.factorial*(N:ℚ)^2 -
  ∑ j ∈ Finset.range N,conductorRest N J a b l (N*N+i+j+1)

theorem conductor_late_price {N i : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hi : i ∈ Finset.range N) (l : Bool) :
    (∑ j ∈ Finset.range N,conductorLate N l (N*N+i+j+1)) ≤ conductorExtra l/1000*N := by
  cases l with
  | false => simp [conductorLate,conductorExtra]
  | true => exact turn_fixed_clip hn hi

theorem conductor_clip_balance {N J a i b c : ℕ} (l : Bool)
    (hn : 5757600 ≤ Nat.log 2 N) (ha : 2*J+17 ≤ a)
    (hs : 2^(5*slotOctave J (1600*a)) ≤ N)
    (hi : i ∈ Finset.range N) (hc : conductorEarly (cubeScale N) b c) :
    conductorCredit N J a i b c l +
      (∑ j ∈ Finset.range N,taperedDebit N N.factorial (N*N+i+j+1)) ≤
      (966:ℚ)/1000 * N.factorial*(N:ℚ)^2 := by
  have hp := lt_of_lt_of_le (by positivity) hs
  obtain ⟨hb,he⟩ := conductor_early_price hn hc (N*N+i)
  have hm := Finset.sum_le_sum (s:=Finset.range N) (fun j hj =>
    conductor_residual_row (J:=J) (a:=a) l hp hb
      (tapered_frame_address hi hj).1 (tapered_frame_address hi hj).2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hm
  unfold cubeClip at he
  rw [← slot_rank_translate] at he
  have hz : (0:ℚ) ≤ ↑N.factorial*N := by positivity
  have hq := mul_le_mul_of_nonneg_left he hz
  have hl := mul_le_mul_of_nonneg_left (conductor_late_price hn hi l) hz
  have hw := rep_union_clip hn ha hs hi
  unfold conductorCredit
  linarith only [hm,hq,hl,hw]

/-- Either endpoint can be left in the signed balance. All the choices
concern one triangular shell, with one budget per shift. -/
theorem conductor_prime_floor {N J a : ℕ}
    (hn : 5757600 ≤ Nat.log 2 N) (ha : 2*J+17 ≤ a)
    (hs : 2^(5*slotOctave J (1600*a)) ≤ N)
    (b c : ℕ → ℕ) (l : ℕ → Bool)
    (hc : ∀ i ∈ Finset.range N,conductorEarly (cubeScale N) (b i) (c i)) :
    (∑ i ∈ Finset.range N,conductorCredit N J a i (b i) (c i) (l i)) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have ht := (turn_index_bounds hn)
  have hN : 4000 ≤ N :=
    (show 4000 ≤ (2:ℕ)^12 by norm_num).trans (by
      have he := ht.2.1
      rw [← pow_mul] at he
      exact (Nat.pow_le_pow_right (by norm_num) (show 12 ≤ turnIndex N * 64 by linarith [ht.1])).trans he)
  have hg := Finset.sum_le_sum (fun i hi => conductor_clip_balance (l i) hn ha hs hi (hc i hi))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hg
  have hl := conductor_shell_floor hN (Nat.factorial_pos N)
  unfold phaseTriangle at hl ⊢
  linarith only [hl,hg]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
