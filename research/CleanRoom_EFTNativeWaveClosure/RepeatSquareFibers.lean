module

public import RepeatSquareBands

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

def repFiber (N u : ℕ) := (repShell N).filter fun x =>
  ∃ p ∈ x.primeFactors, x = p^2*u

theorem rep_fiber_unique {u : ℕ} (hu : 1 ≤ u) (N : ℕ) :
    (repFiber N u).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx,p,_,he⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,r,_,hf⟩ := Finset.mem_filter.mp hy
  have hp := Finset.mem_Ioc.mp hx
  have hr := Finset.mem_Ioc.mp hy
  rw [← pow_two,he] at hp
  rw [← pow_two,hf] at hr
  rw [he,hf,shell_fixed_cofactor_square_unique hu hp hr]

theorem rep_tail_count (N : ℕ) {T : ℕ} (ht : 0 < T) :
    ((repShell N).filter (repLarge (N/T))).card ≤ T*T := by
  have hsub : (repShell N).filter (repLarge (N/T)) ⊆
      (Finset.Icc 1 (T*T)).biUnion (repFiber N) := by
    intro x hx
    obtain ⟨hx,p,hp,hg,u,he⟩ := Finset.mem_filter.mp hx
    have hh := Finset.mem_Ioc.mp hx
    have hu : 1 ≤ u := by
      by_contra! h
      rw [show u=0 by linarith,mul_zero] at he
      exact (Nat.zero_lt_of_lt hh.1).ne' he
    have hb : u ≤ T*T := by
      have hf : N+1 ≤ p*T := (Nat.div_lt_iff_lt_mul ht).mp hg
      have h1 : x < p*p*(T*T) :=
        calc
          x < (N+1)*(N+1) := by linarith [hh.2]
          _ ≤ p*T*(p*T) := Nat.mul_le_mul hf hf
          _ = p*p*(T*T) := by ring
      rw [he] at h1
      exact (lt_of_mul_lt_mul_left' h1).le
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_Icc.mpr ⟨hu,hb⟩,
      Finset.mem_filter.mpr ⟨hx,p,hp,by rw [pow_two,he]⟩⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum (fun u h => rep_fiber_unique (Finset.mem_Icc.mp h).1 N)).trans ?_
  simp

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
