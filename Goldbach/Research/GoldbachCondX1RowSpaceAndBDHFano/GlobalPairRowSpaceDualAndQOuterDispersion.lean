import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairCarrierAndLambda2Grouping
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreTail98ASliceDispersion.Cap2ASlicePartitionAndPureRatCS
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.GoldbachCondX1RowSpaceAndBDHFano
open Finset GoldbachO1GreedyDualOffDiag LegendreTail98ASliceDispersion
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
noncomputable section
variable {E q : ℕ} {A D : Finset ℕ}

/-- The product is the actual address of the common zero digit of the two support moduli. -/
theorem pair_zero_digit {d e W : ℕ} (hw : 0 < W) (h : OddSupport D) (hd : d ∈ D)
    (he : e ∈ D) {x y : ℕ} (hv : (q,x,y) ∈ globalPairCand E A) :
    ∃ u : WaveShearQuotientWitness, u.A = W ∧ u.d = d.lcm e ∧
      u.cardinal = (E-x)*(E-y) ∧ q*q ∣ u.cardinal ∧
      (u.isZeroFiberHit ↔ d ∣ (E-x)*(E-y) ∧ e ∣ (E-x)*(E-y)) := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_global.mp hv).2
  obtain ⟨u,ha,hb,hc,hu⟩ := lcm_zero_fiber W ((E-x)*(E-y)) d e hw
    (Nat.pos_of_ne_zero (h.free d hd).ne_zero) (Nat.pos_of_ne_zero (h.free e he).ne_zero)
  exact ⟨u,ha,hb,hc,by rw [hc]; exact Nat.mul_dvd_mul (arm_data hx).2.2.1 (arm_data hy).2.2.1,hu⟩

def pairRowCentered (D : Finset ℕ) (E x₁ x₂ : ℕ) : ℚ :=
  (scanWeight D (best D pairDensity2P) ((E-x₁)*(E-x₂)))^2 - 1 / totalG D pairDensity2P
def rowRead (E : ℕ) (D : Finset ℕ) (v : ℕ × ℕ) := pairRowCentered D E v.1 v.2
def modRead (E : ℕ) (A D : Finset ℕ) (q m : ℕ) :=
  pairLambda2 D pairDensity2P m *
    ∑ v ∈ pairSlice E A q, (strikeE m ((E-v.1)*(E-v.2)) - 1 / pairDensity2P m)
def qSliceErr (E : ℕ) (A D : Finset ℕ) (q : ℕ) :=
  ∑ m ∈ globalLcmImage D, modRead E A D q m

theorem qSliceErr_eq_sum_pairRowCentered (E : ℕ) (A : Finset ℕ) (h : OddSupport D) (q : ℕ) :
    qSliceErr E A D q = ∑ v ∈ pairSlice E A q, rowRead E D v := by
  simp only [qSliceErr,modRead,mul_sum,rowRead,pairRowCentered,centered_read (pairDensity2P_quadSupport h)]
  exact sum_comm

def diagonal {ι : Type} (S : Finset ι) (g : ι → ℚ) := ∑ v ∈ S, (g v)^2
def crossTerms {ι : Type} [DecidableEq ι] (S : Finset ι) (g : ι → ℚ) :=
  ∑ v ∈ S, ∑ w ∈ S.erase v, g v * g w

theorem row_expand {ι : Type} [DecidableEq ι] (S : Finset ι) (g : ι → ℚ) :
    (∑ v ∈ S, g v)^2 = diagonal S g + crossTerms S g := by
  rw [sq,sum_mul_sum,diagonal,crossTerms,← sum_add_distrib]
  exact sum_congr rfl fun v hv => by rw [sq]; exact (add_sum_erase S (fun w => g v * g w) hv).symm

def qMass (E : ℕ) (A : Finset ℕ) (q : ℕ) := (q:ℚ) * (pairSlice E A q).card
def outer (E : ℕ) (w f : ℕ → ℚ) := ∑ q ∈ extremisLateUnshieldedBank E, w q * f q
def qWt (E : ℕ) (A : Finset ℕ) (q : ℕ) := (q:ℚ)^2 / qMass E A q

def qOuterRowDiag (E : ℕ) (A D : Finset ℕ) (w : ℕ → ℚ) :=
  outer E w fun q => diagonal (pairSlice E A q) (rowRead E D)
def qOuterRowOffDiag (E : ℕ) (A D : Finset ℕ) (w : ℕ → ℚ) :=
  outer E w fun q => crossTerms (pairSlice E A q) (rowRead E D)
def qOuterRowDiagMass (E : ℕ) (A D : Finset ℕ) := qOuterRowDiag E A D (qWt E A)
def qOuterRowOffDiagMass (E : ℕ) (A D : Finset ℕ) := qOuterRowOffDiag E A D (qWt E A)

theorem qOuter_dual (E : ℕ) (A : Finset ℕ) (h : OddSupport D) (w : ℕ → ℚ) :
    outer E w (fun q => diagonal (globalLcmImage D) (modRead E A D q)) +
      outer E w (fun q => crossTerms (globalLcmImage D) (modRead E A D q)) =
      qOuterRowDiag E A D w + qOuterRowOffDiag E A D w := by
  unfold qOuterRowDiag qOuterRowOffDiag outer
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_add,← mul_add,← row_expand,← row_expand,← qSliceErr_eq_sum_pairRowCentered E A h]
  rfl

theorem qOuter_mass_sq_eq_rowDiag_add_rowOffDiag (E : ℕ) (A : Finset ℕ) (h : OddSupport D) :
    (∑ q ∈ extremisLateUnshieldedBank E, ((q:ℚ)*qSliceErr E A D q)^2 / qMass E A q) =
    qOuterRowDiagMass E A D + qOuterRowOffDiagMass E A D := by
  unfold qOuterRowDiagMass qOuterRowOffDiagMass qOuterRowDiag qOuterRowOffDiag outer
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_add,← row_expand,← qSliceErr_eq_sum_pairRowCentered E A h,qWt,mul_pow,div_mul_eq_mul_div]

theorem qOuter_unweighted_sq (E : ℕ) (A : Finset ℕ) (h : OddSupport D) :
    (∑ q ∈ extremisLateUnshieldedBank E, ((q:ℚ)*qSliceErr E A D q)^2) =
    qOuterRowDiag E A D (fun q => (q:ℚ)^2) + qOuterRowOffDiag E A D (fun q => (q:ℚ)^2) := by
  unfold qOuterRowDiag qOuterRowOffDiag outer
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_add,← row_expand,← qSliceErr_eq_sum_pairRowCentered E A h,mul_pow]

def shares (v w : ℕ × ℕ) := v.1 = w.1 ∨ v.1 = w.2 ∨ v.2 = w.1 ∨ v.2 = w.2
instance sharesTest (v w : ℕ × ℕ) : Decidable (shares v w) := by unfold shares; infer_instance

def armCross (S : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℚ) (joint : Prop) [Decidable joint] :=
  ∑ v ∈ S, ∑ w ∈ ((S.erase v).erase v.swap).filter (fun w => shares v w ↔ joint), g v * g w

theorem split_cross (S : Finset ℕ) (g : ℕ × ℕ → ℚ) (sym : ∀ v, g v.swap = g v) :
    crossTerms S.offDiag g = diagonal S.offDiag g + armCross S.offDiag g True +
      armCross S.offDiag g False := by
  unfold crossTerms diagonal armCross
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hv
  have hm : v.swap ∈ S.offDiag.erase v := mem_erase.mpr
    ⟨fun h => hn (congrArg Prod.snd h),mem_offDiag.mpr ⟨hy,hx,hn.symm⟩⟩
  rw [← add_sum_erase _ _ hm,sym,sq,add_assoc]
  simp only [iff_true,iff_false]
  rw [sum_filter_add_sum_filter_not]

def qOuterRowSharedArmMass (E : ℕ) (A D : Finset ℕ) :=
  outer E (qWt E A) fun q => armCross (pairSlice E A q) (rowRead E D) True
def qOuterRowDisjointMass (E : ℕ) (A D : Finset ℕ) :=
  outer E (qWt E A) fun q => armCross (pairSlice E A q) (rowRead E D) False

theorem qOuter_rowOffDiag_eq_mirrorTwin_add_sharedArm_add_disjoint (E : ℕ) (A D : Finset ℕ) :
    qOuterRowOffDiagMass E A D =
    qOuterRowDiagMass E A D + qOuterRowSharedArmMass E A D + qOuterRowDisjointMass E A D := by
  unfold qOuterRowOffDiagMass qOuterRowOffDiag qOuterRowDiagMass qOuterRowDiag
    qOuterRowSharedArmMass qOuterRowDisjointMass outer pairSlice
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have sym (v : ℕ × ℕ) : rowRead E D v.swap = rowRead E D v := by
    simp only [rowRead,pairRowCentered,Prod.fst_swap,Prod.snd_swap,mul_comm (E-v.2)]
  dsimp only
  rw [split_cross _ _ sym,mul_add,mul_add]

theorem mass_cs (S : Finset ℕ) (F w : ℕ → ℚ) (hn : ∀ i ∈ S, 0 ≤ w i)
    (hz : ∀ i ∈ S, w i = 0 → F i = 0) :
    (∑ i ∈ S, F i)^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, (F i)^2 / w i := by
  let T := S.filter fun i => 0 < w i
  have red (g : ℕ → ℚ) (h : ∀ i ∈ S, w i = 0 → g i = 0) : ∑ i ∈ T, g i = ∑ i ∈ S, g i := by
    refine sum_subset (filter_subset _ _) fun i hi ho => h i hi ?_
    exact (hn i hi).eq_or_lt.resolve_right (fun hp => ho (mem_filter.mpr ⟨hi,hp⟩)) |>.symm
  have hc := rat_weighted_cs T F (fun _ => 1) w (fun _ hi => (mem_filter.mp hi).2)
  simp only [mul_one,one_pow] at hc
  rw [red F hz,red w (fun _ _ h => h),red _ (by intro i _ he; simp [he]),mul_comm] at hc
  exact hc

theorem global_mass (E : ℕ) (A : Finset ℕ) :
    globalN2 E A = ∑ q ∈ extremisLateUnshieldedBank E, qMass E A q := by
  rw [globalN2,pair_sum]
  simp [qMass,mul_comm]

theorem global_qread (E : ℕ) (A : Finset ℕ) (h : OddSupport D) :
    globalPairCohErr E A D = ∑ q ∈ extremisLateUnshieldedBank E, (q:ℚ)*qSliceErr E A D q := by
  rw [globalPairCohErr,pair_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [qSliceErr_eq_sum_pairRowCentered E A h,mul_sum]
  rfl

theorem globalPairCohErr_sq_le_qOuter_mass_rowspace_cs (E : ℕ) (A : Finset ℕ) (h : OddSupport D) :
    globalPairCohErr E A D ^ 2 ≤ globalN2 E A * (qOuterRowDiagMass E A D + qOuterRowOffDiagMass E A D) := by
  rw [← qOuter_mass_sq_eq_rowDiag_add_rowOffDiag E A h,global_mass,global_qread E A h]
  refine mass_cs _ (fun q => (q:ℚ)*qSliceErr E A D q) (qMass E A) ?_ ?_
  · intro q _
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro q _ hz
  simp only [qMass,mul_eq_zero,Nat.cast_eq_zero,card_eq_zero] at hz
  rcases hz with rfl|hz
  · simp
  rw [qSliceErr_eq_sum_pairRowCentered E A h,hz,sum_empty,mul_zero]

theorem globalPairCohErr_sq_le_mOuter_invf_cs (E : ℕ) (A : Finset ℕ) (hs : OddSupport D) :
    globalPairCohErr E A D ^ 2 ≤
      (∑ m ∈ (globalLcmImage D).erase 1, |pairLambda2 D pairDensity2P m| / pairDensity2P m) *
      ∑ m ∈ (globalLcmImage D).erase 1,
        |pairLambda2 D pairDensity2P m| * pairDensity2P m * (globalPairErr E A m)^2 := by
  let S := (globalLcmImage D).erase 1
  let L := pairLambda2 D pairDensity2P
  let T := S.filter fun m => L m ≠ 0
  have red (f : ℕ → ℚ) (hn : ∀ m, L m = 0 → f m = 0) :
      ∑ m ∈ T, f m = ∑ m ∈ S, f m := by
    refine sum_subset (filter_subset _ _) fun m hm ho => hn m ?_
    by_contra hl
    exact ho (mem_filter.mpr ⟨hm,hl⟩)
  have hp (m : ℕ) (hm : m ∈ T) : 0 < |L m| * pairDensity2P m := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hm
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_erase.mp hi).2
    obtain ⟨hd,he⟩ := mem_product.mp hv
    have h := pairDensity2P_quadSupport hs
    exact mul_pos (abs_pos.mpr hn) (h.pos _ (Nat.lcm_pos (support_pos h hd) (support_pos h he)))
  have h := rat_weighted_cs T L (globalPairErr E A) (fun m => |L m| * pairDensity2P m) hp
  have hL : (∑ m ∈ T, L m ^ 2 / (|L m| * pairDensity2P m)) = ∑ m ∈ T, |L m| / pairDensity2P m := by
    refine sum_congr rfl fun m hm => ?_
    have hv := (abs_pos.mpr (mem_filter.mp hm).2).ne'
    rw [← sq_abs (L m),sq,← div_div_eq_mul_div,mul_div_cancel_left₀ _ hv]
  rw [hL,red _ (by intro m he; simp [he]),red _ (by intro m he; simp [he]),
    red _ (by intro m he; simp [he])] at h
  have one : pairDensity2P 1 = 1 := (pairDensity2P_quadSupport hs).mult.map_one
  rw [globalPairCohErr_eq_lcm_grouped E A hs,
    ← erase_zero _ (fun m => pairLambda2 D pairDensity2P m * globalPairErr E A m) 1 (by simp [globalPairErr,strikeE,one])]
  exact h

end
end ExactFlickerTheorem.Research.GoldbachCondX1RowSpaceAndBDHFano
