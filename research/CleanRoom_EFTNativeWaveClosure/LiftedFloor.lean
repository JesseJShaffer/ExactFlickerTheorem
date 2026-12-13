module

public import LiftedShape

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_combined_floor {N J a : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hj : 5 ≤ J) (ha : 2*J+17 ≤ a) (hs : 2^(5*slotOctave J (1600*a)) ≤ N) :
    1858/10000 * (N.factorial:ℚ)*(N:ℚ)^3 -
      phaseTriangle (N*N) N (liftedSurplus N J a) <
    taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have hf := lifted_half_floor hn
  have he (i : ℕ) (hi : i ∈ Finset.range N) :
      10000*((∑ j ∈ Finset.range N, liftedRest N (liftedCut N) (N*N+i+j+1)) -
        ∑ j ∈ Finset.range N, liftedSurplus N J a (N*N+i+j+1)) ≤
      122*((N.factorial:ℚ)*N*N) := by
    have hv := Finset.sum_le_sum (s:=Finset.range N)
      (fun j _ => (lifted_receipt N J a (N*N+i+j+1)).1)
    rw [Finset.sum_add_distrib] at hv
    linarith only [hv,lifted_due_clip hn (by linarith : 3 ≤ J) ha hs hi]
  have hm := Finset.sum_le_sum he
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hm
  unfold phaseTriangle at hf ⊢
  unfold liftedCut at hm
  linarith only [hm,hf]

theorem lifted_surplus_signed (N J a x : ℕ) :
    liftedSurplus N J a x = max (liftedSurplus N J a x) 0 +
      min (liftedRest N (liftedCut N) x) 0 := by
  have he := (lifted_receipt N J a x).2
  have hm : min (liftedRest N (liftedCut N) x) 0 ≤ liftedSurplus N J a x :=
    le_max_left _ _
  have hv : min (liftedSurplus N J a x) 0 = min (liftedRest N (liftedCut N) x) 0 :=
    le_antisymm (min_le_min_right _ he) (le_min hm (min_le_right _ _))
  rw [← hv,max_add_min,add_zero]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
