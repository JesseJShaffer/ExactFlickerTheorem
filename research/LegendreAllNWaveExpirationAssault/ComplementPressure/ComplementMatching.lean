import EvenLabelEnergy
import LiftedColumns
import LiftedSupply
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b R t : ℕ} {M : Finset Contact} {f : Contact → Contact}

/-- A partial matching is given on its matched endpoints only. The test
uses even labels and upper signs. No owner equality is assumed. -/
def localOpposites (N b R : ℕ) (M : Finset Contact) (f : Contact → Contact) : Prop :=
  M ⊆ contacts N b ∧ ∀ i ∈ M, f i ∈ M ∧ f (f i) = i ∧
    evenLabel i ≤ evenLabel (f i) + R ∧ evenLabel (f i) ≤ evenLabel i + R ∧
    upperSign N i.2 + upperSign N (f i).2 = 0

def labelSlice (N b t : ℕ) := (contacts N b).filter fun i => i.1 = t

def remainingMass (N b : ℕ) (M : Finset Contact) (t : ℕ) : ℤ :=
  ∑ i ∈ labelSlice N b t \ M, |upperSign N i.2|

def matchedPressure (N b : ℕ) (M : Finset Contact) : ℤ :=
  ∑ t ∈ Ico N.sqrt (gridRoot N), (t:ℤ)*(remainingMass N b M t)^2

theorem label_slice_sum (ht : t ∈ Ico N.sqrt (gridRoot N)) :
    (∑ i ∈ labelSlice N b t, upperSign N i.2) = earlyCharge N b (t+1) := by
  rw [labelSlice,sum_filter,contacts,sum_sigma,sum_eq_single_of_mem _ ht]
  · simp [earlyCharge]
  intro u _ hu
  simp [hu]

theorem matching_annuls (hn : 64 ≤ N) (h2 : 2 ≤ b) (hr : R ≤ 2*N.sqrt)
    (hm : localOpposites N b R M f) (t : ℕ) :
    ∑ i ∈ labelSlice N b t ∩ M, upperSign N i.2 = 0 := by
  apply sum_involution (fun i _ => f i)
  · exact fun i hi => (hm.2 i (mem_inter.mp hi).2).2.2.2.2
  · intro i hi hne he
    have h := (hm.2 i (mem_inter.mp hi).2).2.2.2.2
    change f i = i at he
    rw [he] at h
    exact hne (by linarith)
  · intro i hi
    obtain ⟨ht,hs⟩ := mem_inter.mp hi
    obtain ⟨hf,_,l,r,_⟩ := hm.2 i hs
    have he := (contact_neighborhood hn h2 (hm.1 hs) (hm.1 hf)).mpr
      ⟨l.trans (Nat.add_le_add_left hr _),r.trans (Nat.add_le_add_left hr _)⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hm.1 hf,he.symm.trans (mem_filter.mp ht).2⟩,hf⟩
  exact fun i hi => (hm.2 i (mem_inter.mp hi).2).2.1

theorem remaining_abs_charge (hn : 64 ≤ N) (h2 : 2 ≤ b) (hr : R ≤ 2*N.sqrt)
    (hm : localOpposites N b R M f) (ht : t ∈ Ico N.sqrt (gridRoot N)) :
    |earlyCharge N b (t+1)| ≤ remainingMass N b M t := by
  have he := sum_sdiff (inter_subset_left (s₁:=labelSlice N b t) (s₂:=M))
    (f:=fun i => upperSign N i.2)
  rw [matching_annuls hn h2 hr hm,add_zero,label_slice_sum ht] at he
  have hf : labelSlice N b t \ (labelSlice N b t ∩ M) = labelSlice N b t \ M := by
    ext i
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [hf] at he
  rw [←he]
  exact abs_sum_le_sum_abs .. 

/-- Cancellation happens before the square. This pays for opposite pairs
even against contacts outside the chosen local radius. -/
theorem matching_bound (hn : 64 ≤ N) (h2 : 2 ≤ b) (hr : R ≤ 2*N.sqrt)
    (hm : localOpposites N b R M f) :
    earlyMoment N b ≤ matchedPressure N b M := by
  apply sum_le_sum
  intro t ht
  rw [←sq_abs (earlyCharge N b (t+1))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (remaining_abs_charge hn h2 hr hm ht) 2)
    (Int.natCast_nonneg _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
