module

public import ConductorChoice

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

theorem packed_pulse_count (L H : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Finset.Ioc L (L+H)).filter (fun x => d ∣ x)).card*d < H+d := by
  rw [divisible_Ioc_card_eq _ _ _ (Nat.le_add_right _ _) hd,Nat.sub_mul]
  have h := Nat.div_add_mod L d
  rw [mul_comm d] at h
  have hle : L/d*d ≤ (L+H)/d*d := Nat.mul_le_mul_right d (Nat.div_le_div_right (Nat.le_add_right L H))
  linarith only [Nat.div_mul_le_self (L+H) d,h,Nat.mod_lt L hd,Nat.sub_add_cancel hle]

def packedSquare (T x : ℕ) : Prop :=
  ∃ w ∈ Finset.Ioc T x, w*w ∣ x

instance packedSquareTest (T x : ℕ) : Decidable (packedSquare T x) := by
  unfold packedSquare
  infer_instance

def packedBase (u x : ℕ) : Prop := ∃ w ∈ Finset.Icc 1 x, x=w^2*u

instance packedBaseTest (u x : ℕ) : Decidable (packedBase u x) := by
  unfold packedBase
  infer_instance

def packedSquareFiber (N u : ℕ) := (repShell N).filter (packedBase u)

theorem packed_square_injective {u : ℕ} (hu : 1 ≤ u) (N : ℕ) :
    (packedSquareFiber N u).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx,p,_,he⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,r,_,hf⟩ := Finset.mem_filter.mp hy
  have hp := Finset.mem_Ioc.mp hx
  have hr := Finset.mem_Ioc.mp hy
  rw [← pow_two,he] at hp
  rw [← pow_two,hf] at hr
  rw [he,hf,shell_fixed_cofactor_square_unique hu hp hr]

theorem packed_square_tail (N : ℕ) {T : ℕ} (ht : 0 < T) :
    ((repShell N).filter (packedSquare (N/T))).card ≤ T*T := by
  have hsub : (repShell N).filter (packedSquare (N/T)) ⊆
      (Finset.Icc 1 (T*T)).biUnion (packedSquareFiber N) := by
    intro x hx
    obtain ⟨hx,w,hw,u,he⟩ := Finset.mem_filter.mp hx
    have hh := Finset.mem_Ioc.mp hx
    obtain ⟨hg,hx'⟩ := Finset.mem_Ioc.mp hw
    have hu : 1 ≤ u := by
      by_contra! h
      rw [show u=0 by linarith,mul_zero] at he
      exact (Nat.zero_lt_of_lt hh.1).ne' he
    have hb : u ≤ T*T := by
      have hf : N+1 ≤ w*T := (Nat.div_lt_iff_lt_mul ht).mp hg
      have h1 : x < w*w*(T*T) := calc
        x < (N+1)*(N+1) := by linarith [hh.2]
        _ ≤ w*T*(w*T) := Nat.mul_le_mul hf hf
        _ = w*w*(T*T) := by ring
      rw [he] at h1
      exact (lt_of_mul_lt_mul_left' h1).le
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_Icc.mpr ⟨hu,hb⟩,
      Finset.mem_filter.mpr ⟨hx,w,Finset.mem_Icc.mpr ⟨Nat.zero_lt_of_lt hg,hx'⟩,by rw [pow_two,he]⟩⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum (fun u h => packed_square_injective (Finset.mem_Icc.mp h).1 N)).trans ?_
  simp


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
