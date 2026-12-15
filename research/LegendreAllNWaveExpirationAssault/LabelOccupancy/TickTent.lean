import LabelTicks
import EvenLabelEnergy
import LiftedSupply

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def tickTent (H : ℕ) (i j : Contact) :=
  (min (halfLabel i) (halfLabel j) + H) - max (halfLabel i) (halfLabel j)

def tickPair (N H : ℕ) (i j : Contact) : ℤ :=
  (tickTent H i j:ℤ)*upperSign N i.2*upperSign N j.2

def tickDiagonal (N : ℕ) (S : Finset Contact) : ℤ :=
  ∑ i ∈ S, upperSign N i.2 ^ 2

def tickForward (N H : ℕ) (S : Finset Contact) : ℤ :=
  ∑ i ∈ S, ∑ j ∈ S,
    if halfLabel i < halfLabel j then tickPair N H i j else 0

theorem tick_overlap (H : ℕ) (i j : Contact) :
    (labelTicks H i ∩ labelTicks H j).card = tickTent H i j := by
  rw [labelTicks,labelTicks,Ico_inter_Ico,Nat.card_Ico,min_add_add_right,tickTent]

theorem pair_tick_read {i j : Contact} {S : Finset Contact}
    (N H : ℕ) (hi : i ∈ S) :
    (∑ k ∈ occupiedTicks H S,
      (if k ∈ labelTicks H i then upperSign N i.2 else 0) *
      (if k ∈ labelTicks H j then upperSign N j.2 else 0)) = tickPair N H i j := by
  have hs : labelTicks H i ∩ labelTicks H j ⊆ occupiedTicks H S :=
    fun _ hk => mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hk).1⟩
  rw [tickPair,←tick_overlap,mul_assoc,←nsmul_eq_mul,←sum_const,
    ←inter_eq_right.mpr hs,←filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases h : k ∈ labelTicks H i <;> by_cases h' : k ∈ labelTicks H j <;> simp [h,h']

theorem tent_square_swap (N H : ℕ) (S : Finset Contact) :
    tickEnergy N H S = ∑ i ∈ S, ∑ j ∈ S, tickPair N H i j := by
  simp only [tickEnergy,tickSum,sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => pair_tick_read N H hi

/-- Only label differences strictly smaller than 2H survive. -/
theorem tent_split {N b : ℕ} (hn : 64 ≤ N) (h2 : 2 ≤ b) (H : ℕ) :
    tickEnergy N H (contacts N b) = H*tickDiagonal N (contacts N b)
      + 2*tickForward N H (contacts N b) := by
  let S := contacts N b
  let F := fun i j => if halfLabel i < halfLabel j then tickPair N H i j else 0
  have hw (i : Contact) (hi : i ∈ S) :
      (∑ j ∈ S, tickPair N H i j) =
        (H:ℤ)*upperSign N i.2 ^ 2 + (∑ j ∈ S, F i j) + ∑ j ∈ S, F j i := by
    rw [←sum_ite_eq_of_mem S i (fun j => (H:ℤ)*upperSign N j.2 ^ 2) hi,
      ←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rcases lt_trichotomy (halfLabel i) (halfLabel j) with h|h|h
    · have he : i ≠ j := fun e => h.ne (congrArg halfLabel e)
      simp [he,F,h,h.not_gt]
    · have he := contact_injection hn h2 hi hj (by rw [←double_label h2 hi,←double_label h2 hj,h])
      subst j
      simp [F,tickPair,tickTent,sq,mul_assoc]
    have he : i ≠ j := fun e => h.ne' (congrArg halfLabel e)
    simp [he,F,h,h.not_gt,tickPair,tickTent,min_comm,max_comm,mul_right_comm]
  rw [tent_square_swap,sum_congr rfl hw,sum_add_distrib,sum_add_distrib,←mul_sum,
    sum_comm (f:=fun i j => F j i)]
  change _ = _ + 2 * ∑ i ∈ S, ∑ j ∈ S, F i j
  rw [tickDiagonal,two_mul,add_assoc]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
