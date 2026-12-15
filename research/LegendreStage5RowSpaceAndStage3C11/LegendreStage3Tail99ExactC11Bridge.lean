import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreTail98ASliceDispersion.Cap2ASlicePartitionAndPureRatCS
import Goldbach.Research.LegendreTail98ASliceDispersion.TypeIIDiagOffDiagAndKuramaASliceCapstone
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.AdaptiveEvenGeodeRelayCapstone
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.JhObstruction.JhMarkRelay
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreStage5RowSpaceAndStage3C11
open LegendreHeadCapAndAdaptiveGeode LegendreTail98ASliceDispersion
open Park01Legendre942 Finset FirstWave LegendreQuadMajorantAndSqfreeDepth LegendreTail98LargeLcmAndBlockPure
open GoldbachO1GreedyDualOffDiag PrimePulseGenerator.RecursivePrimeWaveBankPromotion

noncomputable section

/-- Keep the next source of the generated bank. The original wave lanes and
the physical cofactor digit stay fixed throughout the subtraction. -/
def FirstSourceGap (n : ℕ) : Prop :=
  ∀ t ∈ freshGaps n 2, dualTrough n t →
    cap2Card n t - cap2DivCount n t (genPrimeAt (n+1)) < blockPure (genPrimorial n) t 2

variable {n p : ℕ}

theorem support_first_source (h : genPrimeAt (n+1) ≤ scanY n 2) :
    cap2SetSelbergSupport n (genPrimeAt (n+1)) = {1,genPrimeAt (n+1)} := by
  have hp := genPrimeAt_prime (n+1)
  ext d
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hd
    by_cases he : d = 1
    · exact Or.inl he
    obtain ⟨hi,_,hs⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hm := Nat.minFac_prime he
    have hh := (hs d.minFac (Nat.mem_primeFactors.mpr
      ⟨hm,Nat.minFac_dvd d,Nat.ne_of_gt hl⟩)).1
    have hb : genPrimeAt (n+1) ≤ d.minFac := le_of_not_gt fun hn =>
      (genPrimeAt_and_genPrimorial_spec n).2.2.2.2.2 _ hh hn hm
    exact Or.inr (le_antisymm hu (hb.trans (Nat.le_of_dvd hl (Nat.minFac_dvd d))))
  · rintro (rfl|rfl)
    · exact (cap2Set_quadSupport n _ hp.pos).unit
    · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,le_rfl⟩,?_⟩
      rw [hp.primeFactors,prod_singleton]
      exact ⟨rfl,fun a ha => (mem_singleton.mp ha).symm ▸ ⟨genPrimeAt_step_lt n,h⟩⟩

theorem first_mass (hp : p.Prime) :
    totalG {1,p} idQ = (p:ℚ) / (p-1:ℚ) := by
  have h : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  rw [totalG,sum_insert (by simpa using hp.ne_one.symm : 1 ∉ ({p} : Finset ℕ)),sum_singleton,
    kernelG_id_eq_totient,kernelG_id_eq_totient,Nat.totient_one,Nat.totient_prime hp,
    Nat.cast_sub hp.pos,Nat.cast_one]
  field_simp
  ring

theorem first_best (hp : p.Prime) : best {1,p} idQ p = -1 := by
  have he : ({1,p} : Finset ℕ).filter (p ∣ ·) = {p} := by
    ext d
    simp only [mem_filter,mem_insert,mem_singleton]
    exact ⟨fun a => a.1.resolve_left (fun h => hp.not_dvd_one (h ▸ a.2)),
      fun a => ⟨Or.inr a,a.symm ▸ dvd_refl _⟩⟩
  have h : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have h₀ : (p:ℚ) ≠ 0 := by linarith
  have h₁ : (p:ℚ)-1 ≠ 0 := by linarith
  rw [best,he,sum_singleton,kernelG_id_eq_totient,Nat.totient_prime hp,first_mass hp,
    ArithmeticFunction.moebius_apply_prime hp,Int.cast_neg,Int.cast_one,Nat.cast_sub hp.pos,
    Nat.cast_one,show idQ p = (p:ℚ) by rw [idQ,ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply]]
  field_simp

theorem first_lcm (p : ℕ) : cap2LcmImage {1,p} = {1,p} := by
  ext m
  simp only [cap2LcmImage,mem_image,mem_product,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    dsimp only at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨(1,1),by simp⟩
    · exact ⟨(m,m),by simp⟩

theorem first_lambda (hp : p.Prime) (hs : QuadSupport {1,p} idQ) :
    lambda2Weight {1,p} p = -1 := by
  rw [lambda2Weight_prime hs hp (by simp),first_best hp]
  norm_num

theorem first_large_empty (hp : p.Prime) (hu : p ≤ scanY n 2) :
    (cap2LcmImage {1,p}).filter (fun m => scanY n 2 < m) = ∅ := by
  have h : 1 ≤ scanY n 2 := Nat.le_trans hp.pos hu
  simp [first_lcm,hu,h]

theorem first_small_exact (hp : p.Prime) (hu : p ≤ scanY n 2)
    (hs : QuadSupport {1,p} idQ) (t : ℕ) :
    cap2SmallLcmErr n t {1,p} = (cap2Card n t : ℚ)/p - cap2DivCount n t p := by
  have h : 1 ≤ scanY n 2 := Nat.le_trans hp.pos hu
  rw [cap2SmallLcmErr,first_lcm,filter_true_of_mem]
  · rw [sum_insert (by simpa using hp.ne_one.symm : 1 ∉ ({p} : Finset ℕ)),sum_singleton,
      cap2Err_one,first_lambda hp hs,cap2Err]
    ring
  · intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl <;> assumption

/-- For every start the signed error is already the least of the three
available caps, including empty slices and exact ties. -/
theorem first_error_exact (hp : p.Prime) (hu : p ≤ scanY n 2)
    (hs : QuadSupport {1,p} idQ) (t : ℕ) :
    errorBudget n t {1,p} = cap2CoherentErr n t {1,p} ∧
    mainMass n t {1,p} + errorBudget n t {1,p} =
      ((cap2Card n t - cap2DivCount n t p : ℕ) : ℚ) := by
  have hz : cap2LargeLcmErr n t {1,p} = 0 := by rw [cap2LargeLcmErr,first_large_empty hp hu,sum_empty]
  have hl : largeLcmUpper n t {1,p} = 0 := by rw [largeLcmUpper,first_large_empty hp hu,sum_empty]
  have he : cap2CoherentErr n t {1,p} = cap2SmallLcmErr n t {1,p} := by
    rw [cap2_signed_split,hz,add_zero]
  have hg := (le_abs_self _).trans (cap2GroupedTri_bounds n t {1,p}).1
  rw [he] at hg
  have hn : cap2DivCount n t p ≤ cap2Card n t := card_filter_le _ _
  have hm : mainMass n t {1,p} = (cap2Card n t : ℚ) - (cap2Card n t : ℚ)/p := by
    have h₀ : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [mainMass,first_mass hp,div_div_eq_mul_div]
    field_simp
  have hb : cap2SmallLcmErr n t {1,p} ≤ mainMass n t {1,p} := by
    have h₂ : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℚ) (cap2Card n t)) (by norm_num) h₂
    rw [first_small_exact hp hu hs,hm]
    linarith only [h,Nat.cast_nonneg (α := ℚ) (cap2DivCount n t p)]
  rw [errorBudget,hl,add_zero,min_eq_right hg,min_eq_right hb,he,hm,
    first_small_exact hp hu hs,Nat.cast_sub hn]
  exact ⟨rfl,by ring⟩

theorem generated_first_exact (h : genPrimeAt (n+1) ≤ scanY n 2) (t : ℕ) :
    let p := genPrimeAt (n+1)
    let D := cap2SetSelbergSupport n p
    mainMass n t D + errorBudget n t D = ((cap2Card n t - cap2DivCount n t p : ℕ) : ℚ) ∧
    mainMass n t D + cap2CoherentErr n t D = ((cap2Card n t - cap2DivCount n t p : ℕ) : ℚ) := by
  have hp := genPrimeAt_prime (n+1)
  have hs := cap2Set_quadSupport n _ hp.pos
  rw [support_first_source h] at hs
  obtain ⟨he,hm⟩ := first_error_exact hp h hs t
  dsimp only
  rw [support_first_source h, ← he]
  exact ⟨hm,hm⟩

theorem first_source_floor (hy : genPrimeAt (n+1) ≤ scanY n 2)
    (h : FirstSourceGap n) : Tail99BlockPureFloor n := by
  intro t ht hm
  refine ⟨genPrimeAt (n+1),mem_Icc.mpr ⟨(genPrimeAt_prime _).pos,hy⟩,?_⟩
  have hp := blockPure_add_composites_eq_two_totient (genPrimorial_two_le n)
    (mem_Icc.mp (mem_filter.mp ht).1).1
  dsimp only
  rw [← hp,Nat.cast_add,(generated_first_exact hy t).1]
  exact add_lt_add_left (Nat.cast_lt.mpr (h t ht hm)) _

theorem first_source_budget (hy : genPrimeAt (n+1) ≤ scanY n 2)
    (h : FirstSourceGap n) : Cap2TroughBudget n := by
  intro t ht hm
  refine ⟨genPrimeAt (n+1),(genPrimeAt_prime _).pos,?_⟩
  exact lt_of_eq_of_lt (generated_first_exact hy t).2 (Nat.cast_lt.mpr (h t ht hm))

theorem three_head_contains_first : genPrimeAt (3+1) ≤ scanY 3 2 := by
  rw [head_stage_3.2]
  exact Nat.le_of_ble_eq_true rfl

theorem three_support_11_eq : cap2SetSelbergSupport 3 11 = {1,11} :=
  support_first_source three_head_contains_first

theorem three_c11_totalG : totalG (cap2SetSelbergSupport 3 11) idQ = 11/10 := by
  rw [three_support_11_eq,first_mass (by norm_num : Nat.Prime 11)]
  norm_num

theorem three_c11_best : best (cap2SetSelbergSupport 3 11) idQ 11 = -1 := by
  rw [three_support_11_eq,first_best (by norm_num : Nat.Prime 11)]

theorem three_c11_lcm : cap2LcmImage (cap2SetSelbergSupport 3 11) = {1,11} := by
  rw [three_support_11_eq,first_lcm]

theorem three_c11_lambda : lambda2Weight (cap2SetSelbergSupport 3 11) 11 = -1 := by
  have hs := cap2Set_quadSupport 3 11 (by norm_num)
  rw [three_support_11_eq] at hs ⊢
  exact first_lambda (by norm_num) hs

theorem three_c11_largeLcmUpper_eq_zero (t : ℕ) :
    largeLcmUpper 3 t (cap2SetSelbergSupport 3 11) = 0 := by
  rw [largeLcmUpper,three_support_11_eq,first_large_empty (by norm_num : Nat.Prime 11)
    three_head_contains_first,sum_empty]

theorem three_c11_main_add_errorBudget_eq_nat (t : ℕ) :
    let D := cap2SetSelbergSupport 3 11
    mainMass 3 t D + errorBudget 3 t D =
      ((cap2Card 3 t - cap2DivCount 3 t 11 : ℕ) : ℚ) :=
  (generated_first_exact three_head_contains_first t).1

theorem three_c11_main_add_errorBudget_le_nat (t : ℕ) :
    let D := cap2SetSelbergSupport 3 11
    mainMass 3 t D + errorBudget 3 t D ≤
      ((cap2Card 3 t - cap2DivCount 3 t 11 : ℕ) : ℚ) :=
  (three_c11_main_add_errorBudget_eq_nat t).le

theorem tail99_stage_three_of_c11_nat_gap
    (gap : ∀ t ∈ freshGaps 3 2, dualTrough 3 t →
      cap2Card 3 t - cap2DivCount 3 t 11 < blockPure (genPrimorial 3) t 2) :
    Tail99BlockPureFloor 3 :=
  first_source_floor three_head_contains_first gap

/-- A direct integer alternative on the first three outstanding stages. -/
theorem kurama_first_source_route
    (early : FirstSourceGap 3 ∧ FirstSourceGap 4 ∧ FirstSourceGap 5)
    (later : ∀ n : ℕ, 6 ≤ n → ASliceDispersionBudget n) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  apply legendre_v347b_selberg_relay_capstone
  intro n hn
  rcases hn.eq_or_lt with rfl|h
  · exact first_source_budget three_head_contains_first early.1
  rcases (show 4 ≤ n from h).eq_or_lt with rfl|h5
  · exact first_source_budget (by rw [head_stage_4.2]; exact Nat.le_of_ble_eq_true rfl) early.2.1
  rcases (show 5 ≤ n from h5).eq_or_lt with rfl|h6
  · exact first_source_budget (by rw [head_stage_5.2]; exact Nat.le_of_ble_eq_true rfl) early.2.2
  · exact cap2_trough_budget_of_aSlice_dispersion_sq (later n h6)

end
end ExactFlickerTheorem.Research.LegendreStage5RowSpaceAndStage3C11
