module

public import Mathlib.Analysis.Real.Sqrt
public import Topologies.EuclideanFractionSignatures
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
public import RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
public import RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
public import RiemannHypothesis.Research.GRH19bFlagshipExplicitCubicTailD5To10Theorem
public import RiemannHypothesis.Research.GRH19bUnconditionalTailD5To10DischargeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.V331
@[expose] public section
open Topologies.EuclideanFractionSignatures Polynomial
open RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
open RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
open RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
open RiemannHypothesis.Research.GRH19bFlagshipExplicitCubicTailD5To10Theorem
open RiemannHypothesis.Research.GRH19bUnconditionalTailD5To10DischargeBridge

/-- Common hull of the three T4 enclosures including their outward padding. -/
def d5Hull : List (ℤ × ℤ) := [
  (-3754679934297,-662542622883), (14213597041943,14974057172627),
  (662964237067,3765229742533), (-10000000000004,-9999999999996),
  (-4,4), (999999999997,1000000000003)]

def d5Grid : List ℤ := [-4856970,-2334414,-741964,741964,2334414,4856970]
def d5Q := (radixAnchor 10 (by norm_num)).prod 6

theorem d5_single_box : checkPolyBoxIVT 5 d5Hull d5Grid d5Q = true := by
  rw [d5Q,radixAnchor_prod]
  rfl

/-- The printed lower endpoint already fails the unshifted coefficient test.
The measured coefficient and the analytic enclosure are distinct inputs. -/
theorem d5_eval_vs_coeff_guard :
    (1/5 : ℚ) < 45595/10000 ∧ checkPolyBoxIVT 5 d5Hull d5Grid d5Q = true :=
  ⟨by norm_num,d5_single_box⟩

theorem d5_bad_raw_ball {P : Polynomial ℝ}
    (hc : 45595/10000 ≤ |P.coeff 2|) :
    ¬ ∀ k ≤ 5, |P.coeff k - (hermiteProbPoly 5).coeff k| ≤ 1/5 := by
  intro h
  have h₂ := h 2 (by norm_num)
  have h0 : (hermiteProbPoly 5).coeff 2 = 0 := by
    have he : hermiteProbPoly 5 = X^5 - C (10:ℝ)*X^3 + C (15:ℝ)*X := by
      norm_num [hermiteProbPoly,map_ofNat]
      ring
    rw [he]
    norm_num [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X]
  rw [h0,sub_zero] at h₂
  linarith

def d5Enclosed (P : Polynomial ℝ) : Prop :=
  ∃ c α β : ℝ, c ≠ 0 ∧ α ≠ 0 ∧
    let T := tschirnhausNormalize (C c * P) 5 α β
    T.natDegree ≤ 5 ∧ ∀ i ≤ 5,
      ((d5Hull.getD i (0,0)).1 : ℝ)/↑(1000000000000:ℕ) ≤ T.coeff i ∧
      T.coeff i ≤ ((d5Hull.getD i (0,0)).2 : ℝ)/↑(1000000000000:ℕ)

theorem d5_hull_transfer {P : Polynomial ℝ} (h : d5Enclosed P) :
    IsHyperbolicRealPoly P := by
  obtain ⟨c,α,β,hc,hα,hd,hbox⟩ := h
  exact (isHyperbolicRealPoly_C_mul_iff hc).mp
    ((isHyperbolicRealPoly_tschirnhausNormalize_iff (d := 5) (β := β) hα).mp
      (isHyperbolicRealPoly_of_checkPolyBoxIVT (S := 1000000000000)
        (by norm_num) hd hbox d5_single_box))

def d5Part : FlagshipKernel → PairTailPartition
  | .xi => grh19b_95box_partitions_18[0]'(by exact Nat.zero_lt_succ _)
  | .chi4 => grh19b_95box_partitions_18[6]'(by exact Nat.succ_le_succ (by norm_num [grh19b_95box_partitions_18]))
  | .chi12 => grh19b_95box_partitions_18[12]'(by exact Nat.succ_le_succ (by norm_num [grh19b_95box_partitions_18]))

theorem d5_join (K : FlagshipKernel) :
    d5Part K ∈ grh19b_95box_partitions_18 ∧ (d5Part K).kernel = K ∧
    (d5Part K).deg = 5 ∧ (d5Part K).n0Tight ≤ 300 := by
  cases K <;> refine ⟨List.getElem_mem _,rfl,rfl,?_⟩
  · exact le_rfl
  · exact (by norm_num : 296 ≤ (300:ℕ))
  · exact le_rfl

def d5TailRow (K : FlagshipKernel) (n ppm : ℕ) : Prop :=
  ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ k ≤ 5,
    |(canonicalRescaledJensenPoly (flagshipGamma K) 5 n A δ).coeff k -
      (hermiteProbPoly 5).coeff k| ≤ ((ppm : ℝ)/1000000) * hermiteBallEps 5

/-- Exact coverage and transfer. Enclosing the analytic moments remains explicit. -/
theorem d5_tschirnhaus_zero_gap_cover (K : FlagshipKernel)
    (hfront : ∀ n ≤ 300, d5Enclosed (jensenPoly (flagshipGamma K) 5 n))
    (hboxes : ∀ b ∈ (d5Part K).boxes, ∀ n, b.nLo ≤ n → n ≤ b.nHi →
      d5TailRow K n b.worstErrOverMarginPpm)
    (hinf : ∃ ppm < 1000000, ∀ n, (d5Part K).nInfSingleBox ≤ n → d5TailRow K n ppm) :
    ∀ n, IsHyperbolicRealPoly (jensenPoly (flagshipGamma K) 5 n) := by
  obtain ⟨hm,hk,hd,hs⟩ := d5_join K
  have ht := flagship_unconditional_tail_of_95box_partition (d5Part K) hm
  rw [hk,hd] at ht
  intro n
  rcases le_total n 300 with hn|hn
  · exact d5_hull_transfer (hfront n hn)
  exact ht hboxes hinf n (hs.trans hn)

/-- Only the three low coefficients of the monic normalized polynomial
need numerical enclosures. The top three follow from cancellation. -/
theorem d5_low_three {P : Polynomial ℝ} {c : ℝ} (hc : c ≠ 0)
    (hm : (C c * P).Monic) (hdeg : (C c * P).natDegree = 5)
    (hv : 0 < (4/10:ℝ)*((C c * P).coeff 4)^2 - (C c * P).coeff 3)
    (h : let G := C c * P
         let α := Real.sqrt ((4/10*G.coeff 4^2 - G.coeff 3) / 10)
         let T := tschirnhausNormalize G 5 α (-G.coeff 4/5)
         ∀ i ≤ 2, ((d5Hull.getD i (0,0)).1:ℝ)/1000000000000 ≤ T.coeff i ∧
           T.coeff i ≤ ((d5Hull.getD i (0,0)).2:ℝ)/1000000000000) :
    d5Enclosed P := by
  have hcan := tschirnhaus_two_param_cancellation (d := 5) (by norm_num) hm hdeg
    (by norm_num at hv ⊢; exact hv)
  norm_num only [Nat.choose,Nat.cast_ofNat] at hcan
  obtain ⟨ha,hmo,hd,_,_,_,h4,h3,_⟩ := hcan
  refine ⟨c,_,_,hc,ha.ne',hd.le,?_⟩
  intro i hi
  by_cases hlow : i ≤ 2
  · have hh := h i hlow
    norm_num at hh ⊢
    exact hh
  have h5 := hmo.coeff_natDegree
  rw [hd] at h5
  have hlo : 3 ≤ i := by linarith
  interval_cases i
  · rw [h3]
    norm_num [d5Hull,List.getD]
  · rw [h4]
    norm_num [d5Hull,List.getD]
  · rw [h5]
    norm_num [d5Hull,List.getD]
end
end ExactFlickerTheorem.Research.V331
