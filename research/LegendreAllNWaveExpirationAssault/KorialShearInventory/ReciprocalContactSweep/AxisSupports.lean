import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {W R d n : ℕ}
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

/-- W = 0 keeps all prime strands. W positive restricts them to the anchor. -/
def axisSupport (W R : ℕ) :=
  (Icc 1 R).filter fun d => primeRad d = d ∧ d ∣ W

theorem axis_subset (W R : ℕ) : axisSupport W R ⊆ Icc 1 R := filter_subset _ _

theorem axis_quad (W : ℕ) (hR : 1 ≤ R) :
    QuadSupport (axisSupport W R) idQ := by
  have hf (m : ℕ) (h : m ∈ axisSupport W R) : Squarefree m :=
    (mem_filter.mp h).2.1 ▸ Nat.squarefree_prod_primeFactors m
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hR⟩,by simp [primeRad],one_dvd _⟩,?_,
    hf,ArithmeticFunction.isMultiplicative_id.natCast,?_,?_⟩
  · intro d m h hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp (axis_subset _ _ hm)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h hl,
      (Nat.le_of_dvd hl h).trans hu⟩,Nat.prod_primeFactors_of_squarefree
      ((hf m hm).squarefree_of_dvd h),h.trans (mem_filter.mp hm).2.2⟩
  · intro v hv
    simpa [idQ] using (Nat.cast_pos (α := ℚ)).mpr hv
  · intro d hd
    rw [kernelG_id_eq_totient,Nat.cast_pos,Nat.totient_pos]
    exact (mem_Icc.mp (axis_subset _ _ hd)).1

/-- Group the whole source harmonic by its horizontal coordinate. -/
theorem axis_harmonic (R : ℕ) : harmonicQ R ≤ totalG (axisSupport 0 R) idQ := by
  have hm (m : ℕ) (h : m ∈ Icc 1 R) : primeRad m ∈ axisSupport 0 R := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    have dv := Nat.prod_primeFactors_dvd m
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv hl,
      (Nat.le_of_dvd hl dv).trans hu⟩,?_,dvd_zero _⟩
    exact congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) (rad_support_eq m)
  rw [harmonicQ,← sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro d hd
  have hdp : 0 < d := (mem_Icc.mp (axis_subset _ _ hd)).1
  let S := (Icc 1 R).filter fun m => primeRad m = d
  have hs : S ⊆ factorBox d.primeFactors R := by
    intro m h
    obtain ⟨ht,rfl⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ht,(rad_support_eq m).symm.subset⟩
  have dv (m : ℕ) (h : m ∈ S) : d ∣ m := (mem_filter.mp h).2 ▸ Nat.prod_primeFactors_dvd m
  refine (mass_mapped_div hs dv).trans ?_
  have hf : Squarefree d := (mem_filter.mp hd).2.1 ▸ Nat.squarefree_prod_primeFactors d
  have he := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hf,mul_comm d.totient] at he
  have heq := Nat.eq_of_mul_eq_mul_left hdp he
  have hm' := mass_box d.primeFactors R fun _ h => Nat.prime_of_mem_primeFactors h
  rw [← Nat.cast_prod,← Nat.cast_prod,← heq,Nat.prod_primeFactors_of_squarefree hf] at hm'
  rw [kernelG_id_eq_totient,div_le_div_iff₀ (Nat.cast_pos.mpr hdp)
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hdp)),one_mul]
  exact hm'

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
