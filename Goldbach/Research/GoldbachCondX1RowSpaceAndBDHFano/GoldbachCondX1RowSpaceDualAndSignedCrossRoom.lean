import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairCarrierAndLambda2Grouping
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairRowSpaceDualAndQOuterDispersion
import Goldbach.Research.LegendreTail98ASliceDispersion.TypeIIDiagOffDiagAndKuramaASliceCapstone
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.PairedContinuation.GoldbachAlphaZeroCS
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.PronicPairBudget.PronicRungBracket
import Goldbach.Research.AlphaZeroBounds.GoldbachAlphaZeroOneSidedBridge
import Goldbach.limits.PrimeToPrimeComplementRelationships
import LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.GoldbachCondX1RowSpaceAndBDHFano
open Finset GoldbachO1GreedyDualOffDiag V331 GoldbachPronicPairBudget LegendreTail98ASliceDispersion
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)
noncomputable section
variable {E x d e : ℕ} {A D : Finset ℕ}

def density1P := sourceProduct fun p => (p:ℚ)-1

theorem density1P_support (h : OddSupport D) : QuadSupport D density1P := by
  apply source_quad h
  · intro p hp
    have : (2:ℚ) ≤ p := by exact_mod_cast hp
    linarith
  · intro p hp
    have : (3:ℚ) ≤ p := by exact_mod_cast hp
    linarith

def residualMod (u d : ℕ) := d / d.gcd u

theorem residual_hit (hd : 0 < d) (u v : ℕ) :
    residualMod u d ∣ v ↔ d ∣ u*v := by
  have hg := Nat.gcd_pos_of_pos_left u hd
  have ht : residualMod u d ∣ (u / d.gcd u) * v ↔ d ∣ u*v := by
    rw [residualMod,Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left d u) hg,
      ← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right d u)]
  exact ⟨fun h => ht.mp (dvd_mul_of_dvd_right h _),
    fun h => (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left (ht.mpr h)⟩

theorem conditional_digit {W : ℕ} (hw : 0 < W) (hd : 0 < d) (u v : ℕ) :
    ∃ a : WaveShearQuotientWitness, a.A = W ∧ a.d = residualMod u d ∧
    a.cardinal = v ∧ (a.isZeroFiberHit ↔ d ∣ u*v) := by
  have hr : 0 < residualMod u d :=
    Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d u)) hd
  obtain ⟨a,ha,hb,hc,_⟩ := mkWaveShearQuotientWitness W hw _ hr v
  exact ⟨a,ha,hb,hc,by rw [zeroFiberHit_iff_dvd,hb,hc,residual_hit hd]⟩

theorem residual_lcm (hd : 0 < d) (he : 0 < e) (u : ℕ) :
    residualMod u (d.lcm e) = (residualMod u d).lcm (residualMod u e) := by
  have h (v : ℕ) : residualMod u (d.lcm e) ∣ v ↔ (residualMod u d).lcm (residualMod u e) ∣ v := by
    rw [residual_hit (Nat.lcm_pos hd he),Nat.lcm_dvd_iff,Nat.lcm_dvd_iff,residual_hit hd,residual_hit he]
  exact Nat.dvd_antisymm ((h _).mpr (dvd_refl _)) ((h _).mp (dvd_refl _))

def condExpectMask (D : Finset ℕ) (u₁ : ℕ) : ℚ :=
  ∑ m ∈ globalLcmImage D, pairLambda2 D pairDensity2P m / density1P (residualMod u₁ m)
def maskWeight (D : Finset ℕ) (u d : ℕ) :=
  ∑ e ∈ D.filter (fun e => residualMod u e = d), best D pairDensity2P e

theorem mask_read (h : OddSupport D) (u : ℕ) (F : ℕ → ℚ) :
    ∑ d ∈ D, maskWeight D u d * F d =
    ∑ e ∈ D, best D pairDensity2P e * F (residualMod u e) := by
  have hi (e : ℕ) (he : e ∈ D) : residualMod u e ∈ D :=
    h.closed (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left e u)) he
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hi (fun e => best D pairDensity2P e * F (residualMod u e)))
  refine sum_congr rfl fun d _ => ?_
  rw [maskWeight,sum_mul]
  exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

theorem condExpectMask_eq_kernel_diagonal (h : OddSupport D) (u : ℕ) :
    condExpectMask D u = ∑ r ∈ D, kernelG density1P r * (column D density1P (maskWeight D u) r)^2 := by
  rw [← kernel_diagonal (density1P_support h)]
  have hg := pairLambda_group D pairDensity2P (fun m => 1 / density1P (residualMod u m))
  simp only [mul_one_div] at hg
  rw [condExpectMask,hg,mainForm]
  let F (d e : ℕ) := 1 / density1P (d.lcm e)
  have inner (w : ℕ → ℚ) (d : ℕ) : (∑ e ∈ D, w d * w e / density1P (d.lcm e)) =
      w d * ∑ e ∈ D, w e * F d e := by
    simp only [F,mul_sum,mul_one_div,mul_div_assoc]
  simp only [inner]
  rw [mask_read h u (fun d => ∑ e ∈ D, maskWeight D u e * F d e)]
  have hp := density1P_support h
  refine sum_congr rfl fun d hd => ?_
  rw [mask_read h u (F _),mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [residual_lcm (support_pos hp hd) (support_pos hp he)]
  simp only [F,mul_one_div,mul_div_assoc]

def pairCondCentered (D : Finset ℕ) (E x₁ x₂ : ℕ) : ℚ :=
  (scanWeight D (best D pairDensity2P) ((E-x₁)*(E-x₂)))^2 - condExpectMask D (E-x₁)

def xSlice (E : ℕ) (A : Finset ℕ) (x : ℕ) :=
  (globalPairCand E A).filter fun v => v.2.1 = x
def xMass (E : ℕ) (A : Finset ℕ) (x : ℕ) := ∑ v ∈ xSlice E A x, (v.1:ℚ)
def condRead (E : ℕ) (D : Finset ℕ) (v : ℕ × ℕ × ℕ) :=
  (v.1:ℚ) * pairCondCentered D E v.2.1 v.2.2
def globalPairCondErr (E : ℕ) (A D : Finset ℕ) :=
  ∑ x ∈ primeBlockA E A, ∑ v ∈ xSlice E A x, condRead E D v
def bias (E : ℕ) (A D : Finset ℕ) :=
  ∑ x ∈ primeBlockA E A, xMass E A x * (condExpectMask D (E-x) - 1 / totalG D pairDensity2P)

theorem x_group (E : ℕ) (A : Finset ℕ) (F : ℕ × ℕ × ℕ → ℚ) :
    ∑ x ∈ primeBlockA E A, ∑ v ∈ xSlice E A x, F v = ∑ v ∈ globalPairCand E A, F v := by
  have h (v : ℕ × ℕ × ℕ) (hv : v ∈ globalPairCand E A) : v.2.1 ∈ primeBlockA E A :=
    (mem_filter.mp (mem_offDiag.mp (mem_global.mp hv).2).1).1
  exact sum_fiberwise_of_maps_to h F

theorem globalPairCohErr_eq_cond_add_bias (E : ℕ) (A D : Finset ℕ) :
    globalPairCohErr E A D = globalPairCondErr E A D + bias E A D := by
  rw [globalPairCohErr,← x_group,globalPairCondErr,bias,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [xMass,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [← (mem_filter.mp hv).2,condRead,pairCondCentered]
  ring

def xCondRowDiagWt (E : ℕ) (A D : Finset ℕ) :=
  ∑ x ∈ primeBlockA E A, diagonal (xSlice E A x) (condRead E D) / xMass E A x
def xCondRowOffDiagWt (E : ℕ) (A D : Finset ℕ) :=
  ∑ x ∈ primeBlockA E A, crossTerms (xSlice E A x) (condRead E D) / xMass E A x

theorem xCond_weighted_sq_eq_rowDiag_add_rowOffDiag (E : ℕ) (A D : Finset ℕ) :
    (∑ x ∈ primeBlockA E A, (∑ v ∈ xSlice E A x, condRead E D v)^2 / xMass E A x) =
    xCondRowDiagWt E A D + xCondRowOffDiagWt E A D := by
  simp only [row_expand,add_div,sum_add_distrib,xCondRowDiagWt,xCondRowOffDiagWt]

theorem globalPairCondErr_sq_le_xCond_rowSpace_cs (E : ℕ) (A D : Finset ℕ) :
    globalPairCondErr E A D ^ 2 ≤ globalN2 E A * (xCondRowDiagWt E A D + xCondRowOffDiagWt E A D) := by
  rw [← xCond_weighted_sq_eq_rowDiag_add_rowOffDiag,globalN2,← x_group,globalPairCondErr]
  refine mass_cs _ (fun x => ∑ v ∈ xSlice E A x, condRead E D v) (xMass E A) ?_ ?_
  · exact fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  intro x _ hx
  have hh (v : ℕ × ℕ × ℕ) (_ : v ∈ xSlice E A x) : (0:ℚ) ≤ v.1 := Nat.cast_nonneg _
  have h0 := (sum_eq_zero_iff_of_nonneg hh).mp hx
  exact sum_eq_zero fun v hv => by rw [condRead,h0 v hv,zero_mul]

theorem globalPairCondErr_sq_le_xCond_rowDiag_of_nonpos_offDiag
    (hn : xCondRowOffDiagWt E A D ≤ 0) :
    globalPairCondErr E A D ^ 2 ≤ globalN2 E A * xCondRowDiagWt E A D :=
  (globalPairCondErr_sq_le_xCond_rowSpace_cs E A D).trans
    (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right hn) (sum_nonneg fun _ _ => Nat.cast_nonneg _))

/-- Oppositely signed physical arm totals cannot increase each other's square.
Charge the larger of their two disjoint masses, including zero rows on the first side. -/
def signMass (S : Finset ℕ) (f w : ℕ → ℚ) :=
  max (∑ i ∈ S.filter (fun i => 0 ≤ f i), w i)
    (∑ i ∈ S.filter (fun i => ¬0 ≤ f i), w i)

theorem signed_mass_cs (S : Finset ℕ) (f w : ℕ → ℚ) (hn : ∀ i ∈ S, 0 ≤ w i)
    (hz : ∀ i ∈ S, w i = 0 → f i = 0) :
    (∑ i ∈ S, f i)^2 ≤ signMass S f w * ∑ i ∈ S, (f i)^2 / w i := by
  let U := S.filter fun i => 0 ≤ f i
  let V := S.filter fun i => ¬0 ≤ f i
  have splitSum (g : ℕ → ℚ) : ∑ i ∈ S, g i = ∑ i ∈ U, g i + ∑ i ∈ V, g i :=
    (sum_filter_add_sum_filter_not S (fun i => 0 ≤ f i) g).symm
  have sub (T : Finset ℕ) (ht : T ⊆ S) (hm : ∑ i ∈ T, w i ≤ signMass S f w) :
      (∑ i ∈ T, f i)^2 ≤ signMass S f w * ∑ i ∈ T, (f i)^2 / w i := by
    have a := mass_cs T f w (fun i hi => hn i (ht hi)) (fun i hi => hz i (ht hi))
    exact a.trans (mul_le_mul_of_nonneg_right hm (sum_nonneg fun i hi =>
      div_nonneg (sq_nonneg _) (hn i (ht hi))))
  have hp : 0 ≤ ∑ i ∈ U, f i := sum_nonneg fun _ h => (mem_filter.mp h).2
  have hm : ∑ i ∈ V, f i ≤ 0 := sum_nonpos fun _ h => le_of_not_ge (mem_filter.mp h).2
  rw [splitSum f,splitSum (fun i => (f i)^2 / w i),mul_add]
  refine le_trans ?_ (add_le_add (sub U (filter_subset _ _) (le_max_left _ _))
    (sub V (filter_subset _ _) (le_max_right _ _)))
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hp hm]

def xCondSignMass (E : ℕ) (A D : Finset ℕ) :=
  signMass (primeBlockA E A) (fun x => ∑ v ∈ xSlice E A x, condRead E D v) (xMass E A)

theorem globalPairCondErr_sq_le_signMass (E : ℕ) (A D : Finset ℕ) :
    globalPairCondErr E A D ^ 2 ≤ xCondSignMass E A D *
      (xCondRowDiagWt E A D + xCondRowOffDiagWt E A D) := by
  rw [← xCond_weighted_sq_eq_rowDiag_add_rowOffDiag,xCondSignMass,globalPairCondErr]
  refine signed_mass_cs _ _ _ ?_ ?_
  · exact fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  intro x _ hx
  have hh (v : ℕ × ℕ × ℕ) (_ : v ∈ xSlice E A x) : (0:ℚ) ≤ v.1 := Nat.cast_nonneg _
  have h0 := (sum_eq_zero_iff_of_nonneg hh).mp hx
  exact sum_eq_zero fun v hv => by rw [condRead,h0 v hv,zero_mul]

theorem rowDiag_of_sign_reserve (h : xCondSignMass E A D * xCondRowOffDiagWt E A D ≤
    (globalN2 E A - xCondSignMass E A D) * xCondRowDiagWt E A D) :
    globalPairCondErr E A D ^ 2 ≤ globalN2 E A * xCondRowDiagWt E A D := by
  refine (globalPairCondErr_sq_le_signMass E A D).trans ?_
  rw [mul_add]
  rw [sub_mul] at h
  exact le_sub_iff_add_le'.mp h

def fixedCost (E : ℕ) (A D : Finset ℕ) := globalN2 E A / totalG D pairDensity2P + |bias E A D|
def crossRoom (E : ℕ) (A D : Finset ℕ) (P : ℚ) : Prop :=
  fixedCost E A D < P ∧ globalN2 E A * (xCondRowDiagWt E A D + xCondRowOffDiagWt E A D)
    < (P - fixedCost E A D)^2

theorem room_of_diagonal {P : ℚ} (h : fixedCost E A D < P)
    (hn : xCondRowOffDiagWt E A D ≤ 0)
    (hd : globalN2 E A * xCondRowDiagWt E A D < (P - fixedCost E A D)^2) :
    crossRoom E A D P :=
  ⟨h,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right hn)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _)) hd⟩

theorem pairZero_of_cond_variance {P V : ℚ} (h : PairPlan E A D)
    (cs : globalPairCondErr E A D ^ 2 ≤ V)
    (hc : fixedCost E A D < P ∧ V < (P-fixedCost E A D)^2) :
    pairZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤ P / denom E := by
  obtain ⟨B,hb,hv,hb'⟩ := (rational_budget_iff _ P _ ((sq_nonneg _).trans cs)).mpr hc
  refine (pairZero_signed h).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  rw [globalPairCohErr_eq_cond_add_bias]
  unfold fixedCost at hb'
  linarith only [hb',le_of_sq_le_sq (cs.trans hv) hb,le_abs_self (bias E A D)]

theorem pairZero_of_cross_room {P : ℚ} (h : PairPlan E A D) (hc : crossRoom E A D P) :
    pairZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤ P / denom E :=
  pairZero_of_cond_variance h (globalPairCondErr_sq_le_xCond_rowSpace_cs E A D) hc

theorem xCondSignMass_le (E : ℕ) (A D : Finset ℕ) : xCondSignMass E A D ≤ globalN2 E A := by
  have hn (i : ℕ) : 0 ≤ xMass E A i := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have eq : globalN2 E A = ∑ x ∈ primeBlockA E A, xMass E A x :=
    (x_group E A (fun v => (v.1:ℚ))).symm
  rw [eq,xCondSignMass,signMass]
  exact max_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hn _)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hn _)

theorem pairZero_of_sign_room {P : ℚ} (h : PairPlan E A D)
    (hc : fixedCost E A D < P ∧ xCondSignMass E A D *
      (xCondRowDiagWt E A D + xCondRowOffDiagWt E A D) < (P-fixedCost E A D)^2) :
    pairZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤ P / denom E :=
  pairZero_of_cond_variance h (globalPairCondErr_sq_le_signMass E A D) hc

theorem goldbach_binary_after_prefix_of_condX1_rowspace_cross_room
    (H : ∀ M : ℕ, 223093290 < 2*M → ResidualMidpoint M →
    let E := 2*M
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    2 < S.card ∧ ∃ (A D : Finset ℕ) (L P : ℚ), PairPlan E A D ∧ linearZero S E Q ≤ L ∧
      crossRoom E A D P ∧ pronicHarmonicUpper Q * (L+P/denom E) < (1-(2:ℚ)/S.card)^2) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_alpha0_after_prefix
  intro M hm hr
  obtain ⟨hs,A,D,L,P,h,hl,hc,he⟩ := H M hm hr
  exact ⟨hs,L,P/denom _,hl,pairZero_of_cross_room h hc,he⟩

end
end ExactFlickerTheorem.Research.GoldbachCondX1RowSpaceAndBDHFano
