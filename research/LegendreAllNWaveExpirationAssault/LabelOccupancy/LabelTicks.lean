import EvenLabelEnergy
import LiftedSupply

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b H k : ℕ} {i j : Contact}

/-- H consecutive right endpoints include each contact. No padding by shell rows. -/
def halfLabel (i : Contact) := evenLabel i / 2
def labelTicks (H : ℕ) (i : Contact) := Ico (halfLabel i) (halfLabel i + H)
def occupiedTicks (H : ℕ) (S : Finset Contact) := S.biUnion (labelTicks H)
def tickSum (N H : ℕ) (S : Finset Contact) (k : ℕ) : ℤ :=
  ∑ i ∈ S, if k ∈ labelTicks H i then upperSign N i.2 else 0

def tickEnergy (N H : ℕ) (S : Finset Contact) : ℤ :=
  ∑ k ∈ occupiedTicks H S, (tickSum N H S k)^2

theorem double_label (h2 : 2 ≤ b) (hi : i ∈ contacts N b) :
    2*halfLabel i = evenLabel i := by
  obtain ⟨_,_,hp,hu,_,_⟩ := contact_coordinates h2 hi
  exact Nat.two_mul_div_two_of_even (hp.add_odd hu)

theorem tick_owner (hn : 64 ≤ N) (h2 : 2 ≤ b) (hh : H ≤ N.sqrt+1)
    (hi : i ∈ contacts N b) (hj : j ∈ contacts N b)
    (hik : k ∈ labelTicks H i) (hjk : k ∈ labelTicks H j) :
    i.1 = j.1 := by
  obtain ⟨l,r⟩ := mem_Ico.mp hik
  obtain ⟨l',r'⟩ := mem_Ico.mp hjk
  apply (contact_neighborhood hn h2 hi hj).mpr
  rw [←double_label h2 hi,←double_label h2 hj]
  constructor <;> linarith

theorem tick_first_moment (N H : ℕ) (S : Finset Contact) :
    ∑ k ∈ occupiedTicks H S, tickSum N H S k = (H:ℤ)*∑ i ∈ S, upperSign N i.2 := by
  unfold tickSum
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hs : labelTicks H i ⊆ occupiedTicks H S := fun _ hk => mem_biUnion.mpr ⟨i,hi,hk⟩
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,
    labelTicks,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]

theorem tick_square (N H : ℕ) (S : Finset Contact) :
    (H:ℤ)^2 * (∑ i ∈ S, upperSign N i.2)^2 ≤
      ((occupiedTicks H S).card:ℤ)*tickEnergy N H S := by
  have h := sum_mul_sq_le_sq_mul_sq (occupiedTicks H S) (fun _ => (1:ℤ)) (tickSum N H S)
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,tick_first_moment,mul_pow,
    tickEnergy] using h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
