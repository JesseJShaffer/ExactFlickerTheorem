module

public import HarmonicPhysicalFold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section




def slotLowCharge (N J x : ℕ) : ℚ :=
  if slotLow J x then max (taperedDebit N N.factorial x) 0 else 0

def slotReserve (J k : ℕ) : ℕ := 2 * 2^J * 2^(J-3) * k

def slotOctave (J k : ℕ) : ℕ := 2 * 2^J * (slotReserve J k)^2

theorem slot_reserve_clip {N J k : ℕ}
    (hon : 2^(5*slotOctave J k) ≤ N) (L : ℕ) :
    (∑ x ∈ Finset.Ioc L (L+N),
      if x.primeFactors.card ≤ J then (2:ℚ)^(J-3)*k else 0) ≤ N := by
  let a := slotOctave J k
  let M : ℚ := slotReserve J k
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have he : (2:ℚ)^J*(M*M) ≤ 1+(a:ℚ)/2 := by
    unfold M a slotOctave
    push_cast
    linarith
  have hd : ((↑((2:ℕ)^a)):ℚ)^5 ≤ N := by
    have hb : (2^a)^5 ≤ N := by rw [← pow_mul,mul_comm a]; exact hon
    exact_mod_cast hb
  have hh := (rung_low_rank_clip L N a J hM he).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2 * 2^J)
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold M slotReserve
  split <;> push_cast <;> ring

theorem slot_rank_translate (L N : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ Finset.range N,f (L+j+1)) = ∑ x ∈ Finset.Ioc L (L+N), f x := by
  refine Finset.sum_bij (fun j _ => L+j+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact Finset.mem_Ioc.mpr (by constructor <;> linarith [Finset.mem_range.mp hj])
  · intro a _ b _ he
    linarith
  · intro b hb
    have h := Finset.mem_Ioc.mp hb
    have ht := Nat.sub_add_cancel (show L+1 ≤ b from h.1)
    exact ⟨b-(L+1),Finset.mem_range.mpr (by linarith only [h.2,ht]),by linarith only [ht]⟩

theorem slot_low_clip {N J k : ℕ} (hn : 0 < N) (hon : 2^(5*slotOctave J k) ≤ N)
    {i : ℕ} (hi : i ∈ Finset.range N) :
    (k:ℚ)*(∑ j ∈ Finset.range N,slotLowCharge N J (N*N+i+j+1)) ≤
      (↑N.factorial:ℚ)*N*N := by
  have hx := slot_reserve_clip hon (N*N+i)
  rw [← slot_rank_translate] at hx
  let Z : ℚ := (↑N.factorial:ℚ)*N
  have hz : 0 ≤ Z := by unfold Z; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hz)
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hl,hu⟩ := tapered_frame_address hi hj
  unfold slotLowCharge
  split
  · rename_i hv
    rw [ite_eq_left hv.2.2.1]
    have hh : max (taperedDebit N N.factorial (N*N+i+j+1)) 0 ≤ Z*2^(J-3) :=
      max_le (slot_low_debit hn hl hu hv) (by positivity)
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k : (0:ℚ) ≤ k)).trans_eq (by ring)
  · rw [mul_zero]
    split <;> positivity

/-- Uniform cap on the entire positive part of the bounded odd ranks and
the squarefree quartets. No surplus assumption. -/
theorem slot_low_positive_cap {N J k : ℕ} (hon : 2^(5*slotOctave J k) ≤ N) :
    (k:ℚ)*phaseTriangle (N*N) N (slotLowCharge N J) ≤ (↑N.factorial:ℚ)*(N:ℚ)^3 := by
  have hn : 0 < N := (by positivity : 0 < (2:ℕ)^(5*slotOctave J k)).trans_le hon
  unfold phaseTriangle
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun _ h => slot_low_clip hn hon h)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  ring


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
