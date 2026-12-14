module

public import CubeResidualFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def terminalCut (t a c : ℕ) : Prop :=
  (a = 200*t ∧ c = 184) ∨ (a = 400*t ∧ c = 387) ∨
  (a = 600*t ∧ c = 611) ∨ (a = 800*t ∧ c = 864)

theorem cube_partial_clip {N a c t : ℕ} (ht : 2400 ≤ t) (hn : 2^(2399*t) ≤ N)
    (hc : terminalCut t a c) (L : ℕ) :
    1000*cubeClip N L a ≤ c*(N:ℚ) := by
  have h1 := cube_step_price (a:=0) (b:=200*t) (d:=1099)
    ht hn (by ring) (by linarith) (by norm_num) le_rfl (by ring) L
  have h2 := cube_step_price (a:=200*t) (b:=400*t) (d:=999)
    ht hn (by ring) (by linarith) (by norm_num) (by norm_num) (by ring) L
  have h3 := cube_step_price (a:=400*t) (b:=600*t) (d:=899)
    ht hn (by ring) (by linarith) (by norm_num) (by norm_num) (by ring) L
  have h4 := cube_step_price (a:=600*t) (b:=800*t) (d:=799)
    ht hn (by ring) le_rfl (by norm_num) (by norm_num) (by ring) L
  rw [cube_first_clip] at h1
  push_cast at h1 h2 h3 h4
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    push_cast <;> linarith only [h1,h2,h3,h4,Nat.cast_nonneg N (α:=ℚ)]

def cubeClipBalance (N J i a c : ℕ) : ℚ :=
  (905-(c:ℚ))/1000*N.factorial*(N:ℚ)^2 -
    ∑ j ∈ Finset.range N,slotResidual N J a (N*N+i+j+1)

/-- Pay only the positive terms in the chosen bands for this shift. -/
theorem cube_chosen_balance {N J i t a c : ℕ} (hi : i ∈ Finset.range N)
    (ht : 2400 ≤ t) (ho : 2^(2399*t) ≤ N) (hs : 2^(5*slotOctave J 100) ≤ N)
    (hc : terminalCut t a c) :
    cubeClipBalance N J i a c + (∑ j ∈ Finset.range N,taperedDebit N N.factorial (N*N+i+j+1)) ≤
      (915:ℚ)/1000*N.factorial*(N:ℚ)^2 := by
  have hn := lt_of_lt_of_le (by positivity) ho
  have ha : a ≤ 800*t := by
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith
  have hz : 2^a ≤ N :=
    (Nat.pow_le_pow_right (show 0<2 by norm_num) (by linarith : a ≤ 2399*t)).trans ho
  have hcell := Finset.sum_le_sum (s:=Finset.range N)
    (fun j hj => slot_residual_address (J:=J) hn hz
      (tapered_frame_address hi hj).1 (tapered_frame_address hi hj).2)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hcell
  have he := cube_partial_clip ht ho hc (N*N+i)
  unfold cubeClip at he
  rw [← slot_rank_translate] at he
  have he' := mul_le_mul_of_nonneg_left he (by positivity : (0:ℚ) ≤ (↑N.factorial:ℚ)*N)
  have hl := slot_low_clip hn hs hi
  push_cast at hl
  unfold cubeClipBalance
  linarith only [hcell,he',hl]

/-- The cut can be selected independently on every shift of the triangular average. -/
theorem cube_choice_prime_floor {N J : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hs : 2^(5*slotOctave J 100) ≤ N)
    (a c : ℕ → ℕ) (hc : ∀ i ∈ Finset.range N,terminalCut (cubeScale N) (a i) (c i)) :
    (∑ i ∈ Finset.range N,cubeClipBalance N J i (a i) (c i)) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  obtain ⟨ht,ho,_⟩ := cube_scale_range hn
  have hn' : 1000 ≤ N :=
    (show 1000 ≤ (2:ℕ)^10 by norm_num).trans
      ((Nat.pow_le_pow_right (show 0<2 by norm_num) (by linarith : 10 ≤ 2399*cubeScale N)).trans ho)
  have hm : 1000 ≤ (N:ℚ) := by exact_mod_cast hn'
  have hpos := Nat.factorial_pos N
  have hl : (915:ℚ)/1000*N^2 < ((N:ℚ)-1)*(11*N-1)/12 := by
    nlinarith only [hm,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N (α:=ℚ))]
  have hb := mul_lt_mul_of_pos_left hl (show (0:ℚ)<(↑N.factorial:ℚ)*N by positivity)
  have h := tapered_shell_floor (show 1 ≤ N by linarith) N.factorial
  have hu := Finset.sum_le_sum (fun i hi => cube_chosen_balance hi ht ho hs (hc i hi))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hu
  unfold taperedFloor phaseTriangle at h
  unfold phaseTriangle
  linarith only [h,hb,hu]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
