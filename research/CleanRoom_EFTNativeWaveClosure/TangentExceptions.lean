module

public import TangentBand

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def tangentExceptions (T G : ℕ) (S : Finset (ℕ × ℕ)) :=
  (Finset.range G).biUnion fun a => (Finset.range G).biUnion fun b =>
    S.filter fun x => tangentShort T x.1 x.2 a b

theorem tangent_exceptions_bound {N T G : ℕ} {S : Finset (ℕ × ℕ)}
    (hn : T^4≤N) (ht : 0<T) (hg : G≤T) (hx : tangentCluster N S) :
    T*(tangentExceptions T G S).card ≤ G*G*(2100*N) := by
  let V (a b : ℕ) := S.filter fun x => tangentShort T x.1 x.2 a b
  let I := Finset.range G
  have hw (a : ℕ) (ha : a∈I) (b : ℕ) : T*(V a b).card ≤ 2100*N :=
    tangent_short_card hn ht (fun x h => hx x (Finset.mem_filter.mp h).1)
      ((Finset.mem_range.mp ha).le.trans hg) (fun _ h => (Finset.mem_filter.mp h).2)
  have hA : (tangentExceptions T G S).card ≤ ∑ a∈I,∑ b∈I,(V a b).card :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
  refine (Nat.mul_le_mul_left T hA).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _a∈I,∑ _b∈I,2100*N := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun b _ => hw a ha b)
    _ = _ := by simp only [I,Finset.sum_const,smul_eq_mul,Finset.card_range,mul_assoc]

theorem tangent_regular_face {N T G : ℕ} {S : Finset (ℕ × ℕ)}
    (ht : 16384≤T) (hg : 2*G≤T) (hx : tangentCluster N S) {x : ℕ × ℕ}
    (h : x ∈ S \ tangentExceptions T G S) :
    ∃ a b c d,tangentFace T x.1 x.2 a b c d ∧ G≤a ∧ G≤c := by
  obtain ⟨hs,he⟩ := Finset.mem_sdiff.mp h
  refine tangent_choice (hx x hs) ht hg fun a ha b hb hu => he ?_
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_range.mpr ha,
    Finset.mem_biUnion.mpr ⟨b,Finset.mem_range.mpr hb,Finset.mem_filter.mpr ⟨hs,hu⟩⟩⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
