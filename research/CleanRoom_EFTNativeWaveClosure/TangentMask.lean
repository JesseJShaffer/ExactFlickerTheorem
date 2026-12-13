module

public import TangentCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

private theorem tangent_dvd_all {S : Finset ℕ} (hp : ∀ p∈S,Nat.Prime p) (n : ℕ) :
    (∏ p∈S,p) ∣ n ↔ ∀ p∈S,p ∣ n := by
  constructor
  · exact fun h _ hx => dvd_trans (Finset.dvd_prod_of_mem id hx) h
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    intro hf
    have h1 := hp p (Finset.mem_insert_self p s)
    have h2 := fun q (hq : q∈s) => hp q (Finset.mem_insert_of_mem hq)
    have ht : p.Coprime (∏ q∈s,q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes h1 (h2 q hq)).mpr (fun e => h (e ▸ hq))
    rw [Finset.prod_insert h]
    exact ht.mul_dvd_of_dvd_of_dvd (hf p (Finset.mem_insert_self p s))
      (ih h2 fun q hq => hf q (Finset.mem_insert_of_mem hq))

theorem tangent_union {S T : Finset ℕ} (hs : ∀ p∈S,Nat.Prime p)
    (ht : ∀ p∈T,Nat.Prime p) (x : ℤ) :
    tangentHit (∏ p∈S ∪ T,p) x =
      tangentHit (∏ p∈S,p) x*tangentHit (∏ p∈T,p) x := by
  have hu : ∀ p∈S ∪ T,Nat.Prime p := fun p h => (Finset.mem_union.mp h).elim (hs p) (ht p)
  have hi (d : ℕ) : (d:ℤ)∣x ↔ d∣x.natAbs := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  unfold tangentHit
  simp only [hi,tangent_dvd_all hu,tangent_dvd_all hs,tangent_dvd_all ht,
    Finset.forall_mem_union]
  split_ifs <;> norm_num
  all_goals tauto

def tangentLabels (D : ℕ) := squarefreeSubsets D ×ˢ squarefreeSubsets D
def tangentFactor (z : Finset ℕ × Finset ℕ) := ∏ p ∈ z.1 ∪ z.2,p
def tangentWeight (D : ℕ) (z : Finset ℕ × Finset ℕ) :=
  selbergOptWeight (squarefreeSubsets D) z.1 * selbergOptWeight (squarefreeSubsets D) z.2
def tangentMask (D : ℕ) (x : ℤ) :=
  ∑ z∈tangentLabels D, tangentWeight D z*tangentHit (tangentFactor z) x

theorem tangent_mask_square (D : ℕ) (x : ℤ) :
    tangentMask D x =
      (∑ s∈squarefreeSubsets D,selbergOptWeight (squarefreeSubsets D) s*
        tangentHit (∏ p∈s,p) x)^2 := by
  unfold tangentMask tangentLabels
  rw [Finset.sum_product,sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  dsimp only [tangentWeight,tangentFactor]
  rw [tangent_union (collar_mask_labels hs) (collar_mask_labels ht)]
  ring

theorem tangent_mask_one {p D : ℕ} (hp : p.Prime) (hd : 1≤D) (hx : D<p) :
    tangentMask D p = 1 := by
  have h0 : ∅ ∈ squarefreeSubsets D := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simpa using hd⟩
  rw [tangent_mask_square,Finset.sum_eq_single_of_mem ∅ h0,
    (collar_mask_normalized D hd).1]
  · simp [tangentHit]
  intro s hs he
  obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hz : ¬ (∏ p∈s,p : ℕ) ∣ p := fun h => by
    have hq' := collar_mask_labels hs q hq
    have hv := hp.eq_one_or_self_of_dvd _ (dvd_trans (Finset.dvd_prod_of_mem id hq) h)
    have hl := (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hq)).1).2
    exact (hl.trans_lt hx).ne (hv.resolve_left hq'.ne_one)
  simp only [tangentHit,Int.natCast_dvd_natCast,ite_eq_right hz,mul_zero]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
