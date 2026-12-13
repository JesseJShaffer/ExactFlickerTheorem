module

public import TangentTensor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

theorem tangent_plane_bound {a b c d : ℕ} (he : a*d=b*c+1)
    (A B j : ℕ) (P U : ℤ) :
    let D := 2^j
    tangentSum A B (tangentPlane D a b c d P U) ≤
      (A:ℚ)*B*(1/selbergG (squarefreeSubsets D))^2+
      2*(D:ℚ)^12*((A:ℚ)+B) := by
  intro D
  rw [tangent_expand]
  refine (Finset.sum_le_sum (fun z hz => Finset.sum_le_sum
    (fun y hy => tangent_term he A B P U hz hy))).trans ?_
  let F := tangentLabels D
  let w := fun z => tangentWeight D z/tangentFactor z
  let E := 2*(D:ℚ)^8*((A:ℚ)+B)
  have hp : (F.card:ℚ)≤(D:ℚ)^2 := by exact_mod_cast tangent_label_size D
  change (∑ z∈F,∑ y∈F,((A:ℚ)*B*(w z*w y)+E)) ≤ _
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul]
  have hw : (∑ z∈F,w z)=1/selbergG (squarefreeSubsets D) :=
    tangent_label_mean (Nat.one_le_pow _ _ (by norm_num))
  rw [hw,sq (1/selbergG (squarefreeSubsets D))]
  refine add_le_add le_rfl ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hp hp (Nat.cast_nonneg _) (by positivity))
    (show 0≤E by unfold E; positivity)).trans_eq (by unfold E; ring)

theorem tangent_scaled_plane {a b c d j : ℕ} (he : a*d=b*c+1)
    (P U : ℤ) (ha : ((2:ℕ)^j)^16≤a) (hc : ((2:ℕ)^j)^16≤c) :
    (j:ℚ)^2*tangentSum (13*a) (13*c) (tangentPlane (2^j) a b c d P U) ≤
      728*(a:ℚ)*c := by
  let D := (2:ℕ)^j
  let V := selbergG (squarefreeSubsets D)
  have hg : 1+(j:ℚ)/2≤V := tangent_diag j
  have hv : 0<V := lt_of_lt_of_le (by positivity) hg
  have hm : (j:ℚ)*(1/V) ≤ 2 := by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_iff₀ hv).mpr (by linarith only [hg])
  have hb : (j:ℚ)^2*(1/V)^2 ≤ 4 := by
    rw [← mul_pow]
    nlinarith only [hm,show 0≤(j:ℚ)*(1/V) by positivity]
  have ht : (j:ℚ)^2*(D:ℚ)^12 ≤ (D:ℚ)^16 := by
    have hj : (j:ℚ) ≤ D := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
    have hd : (1:ℚ) ≤ D := by exact_mod_cast Nat.one_le_pow j 2 (by norm_num)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg j) hj 2)
      (show 0≤(D:ℚ)^12 by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hd (by norm_num)
  have ha' : (D:ℚ)^16≤a := by exact_mod_cast ha
  have hc' : (D:ℚ)^16≤c := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_left (tangent_plane_bound he (13*a) (13*c) j P U)
    (sq_nonneg (j:ℚ))).trans ?_
  change (j:ℚ)^2*((↑(13*a:ℕ):ℚ)*↑(13*c:ℕ)*(1/V)^2+
    2*(D:ℚ)^12*(↑(13*a:ℕ)+↑(13*c:ℕ))) ≤ _
  rw [Nat.cast_mul,Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hb (show 0≤(a:ℚ)*c by positivity),
    mul_le_mul_of_nonneg_left (ht.trans ha') (Nat.cast_nonneg (α:=ℚ) c),
    mul_le_mul_of_nonneg_left (ht.trans hc') (Nat.cast_nonneg (α:=ℚ) a)]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
