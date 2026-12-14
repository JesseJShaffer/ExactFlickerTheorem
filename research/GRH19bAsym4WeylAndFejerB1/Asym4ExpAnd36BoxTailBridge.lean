module

public import Topologies.EuclideanFractionSignatures
public import RiemannHypothesis.Research.GRH19bStieltjesJacobi.GRH19bTschirnhausD6To8ZeroGap
public import RiemannHypothesis.Research.GRH19bUnconditionalTailD5To10DischargeBridge
import all RiemannHypothesis.Research.GRH19bFlagshipExplicitCubicTailD5To10Theorem
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
public import RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.GRH19bAsym4WeylAndFejerB1
@[expose] public section
open Topologies.EuclideanFractionSignatures V331 V338
open RiemannHypothesis.Research.GRH19bUnconditionalTailD5To10DischargeBridge
open RiemannHypothesis.Research.GRH19bFlagshipExplicitCubicTailD5To10Theorem
open RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

theorem exp_negative_fourth_order {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ Real.exp (-R) - (1-R+R^2/2-R^3/6) ∧
    Real.exp (-R) - (1-R+R^2/2-R^3/6) ≤ R^4/24 := by
  have low (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.exp (-x) - (1-x+x^2/2-x^3/6) := by
    linarith [(abs_le.mp (exp_negative_second_order hx).2).1]
  refine ⟨low R hR, sub_nonneg.mp ?_⟩
  apply nonneg_from_slope (f := fun t => t^4/24 -
    (Real.exp (-t) - (1-t+t^2/2-t^3/6))) (by norm_num) _ hR
  intro t
  have a := hasDerivAt_id' t
  refine ⟨_, ((a.pow 4).div_const 24).sub
    (a.neg.exp.sub (((a.const_sub 1).add ((a.pow 2).div_const 2)).sub
      ((a.pow 3).div_const 6))), fun ht => ?_⟩
  norm_num
  linarith [low t ht]

/-- Integrate two ordered slopes from the same zero on a closed window. -/
theorem slope_window {f g f' g' : ℝ → ℝ} {u : ℝ} (hf : f 0 = 0) (hg : g 0 = 0)
    (df : ∀ t ∈ Set.Icc 0 u, HasDerivAt f (f' t) t)
    (dg : ∀ t ∈ Set.Icc 0 u, HasDerivAt g (g' t) t)
    (hs : ∀ t ∈ Set.Icc 0 u, 0 ≤ f' t ∧ f' t ≤ g' t) :
    ∀ t ∈ Set.Icc 0 u, 0 ≤ f t ∧ f t ≤ g t := by
  have lift (w v : ℝ → ℝ) (h : w 0 = 0)
      (hw : ∀ t ∈ Set.Icc 0 u, HasDerivAt w (v t) t)
      (hv : ∀ t ∈ Set.Icc 0 u, 0 ≤ v t) (t : ℝ) (ht : t ∈ Set.Icc 0 u) : 0 ≤ w t := by
    have inc : MonotoneOn w (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hw x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hw x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hw x (interior_subset hx)).deriv]; exact hv x (interior_subset hx))
    exact h.ge.trans (inc ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
  intro t ht
  exact ⟨lift f f' hf df (fun x hx => (hs x hx).1) t ht,
    sub_nonneg.mp (lift (fun x => g x - f x) (fun x => g' x - f' x)
      (by simp [hg,hf]) (fun x hx => (dg x hx).sub (df x hx))
      (fun x hx => sub_nonneg.mpr (hs x hx).2) t ht)⟩

theorem cubic_window {f a b c e : ℝ → ℝ} {u M : ℝ}
    (hu : 0 ≤ u)
    (d1 : ∀ t ∈ Set.Icc 0 u, HasDerivAt f (a t) t)
    (d2 : ∀ t ∈ Set.Icc 0 u, HasDerivAt a (b t) t)
    (d3 : ∀ t ∈ Set.Icc 0 u, HasDerivAt b (c t) t)
    (d4 : ∀ t ∈ Set.Icc 0 u, HasDerivAt c (e t) t)
    (bound : ∀ t ∈ Set.Icc 0 u, 0 ≤ e t ∧ e t ≤ M) :
    let R := f u - (f 0 + a 0*u + b 0*u^2/2 + c 0*u^3/6)
    0 ≤ R ∧ R ≤ M*u^4/24 := by
  have h3 := slope_window (f := fun t => c t - c 0) (g := fun t => M*t)
    (f' := e) (g' := fun _ => M) (by simp) (by simp)
    (fun t ht => (d4 t ht).sub_const _)
    (fun t _ => ((hasDerivAt_id' t).const_mul M).congr_deriv (by ring)) bound
  have h2 := slope_window (f := fun t => b t - (b 0 + c 0*t)) (g := fun t => M*t^2/2)
    (by ring) (by ring)
    (fun t ht => ((d3 t ht).sub (((hasDerivAt_id' t).const_mul (c 0)).const_add _)).congr_deriv
      (by ring))
    (fun t _ => ((((hasDerivAt_id' t).pow 2).const_mul M).div_const 2).congr_deriv
      (by norm_num; ring)) h3
  have h1 := slope_window (f := fun t => a t - (a 0 + b 0*t + c 0*t^2/2)) (g := fun t => M*t^3/6)
    (by ring) (by ring)
    (fun t ht => by
      have z := hasDerivAt_id' t
      exact ((d2 t ht).sub (((z.const_mul (b 0)).const_add _).add
        (((z.pow 2).const_mul (c 0)).div_const 2))).congr_deriv (by norm_num; ring))
    (fun t _ => ((((hasDerivAt_id' t).pow 3).const_mul M).div_const 6).congr_deriv
      (by norm_num; ring)) h2
  exact slope_window (f := fun t => f t - (f 0 + a 0*t + b 0*t^2/2 + c 0*t^3/6))
    (g := fun t => M*t^4/24) (by ring) (by ring)
    (fun t ht => by
      have z := hasDerivAt_id' t
      exact ((d1 t ht).sub ((((z.const_mul (a 0)).const_add _).add
        (((z.pow 2).const_mul (b 0)).div_const 2)).add
        (((z.pow 3).const_mul (c 0)).div_const 6))).congr_deriv (by norm_num; ring))
    (fun t _ => ((((hasDerivAt_id' t).pow 4).const_mul M).div_const 24).congr_deriv
      (by norm_num; ring)) h1 u ⟨hu,le_rfl⟩

theorem exp_positive_fourth_order {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp u - (1+u+u^2/2+u^3/6) ∧
    Real.exp u - (1+u+u^2/2+u^3/6) ≤ (u^4/24) * Real.exp u := by
  have de : ∀ t ∈ Set.Icc 0 u, HasDerivAt Real.exp (Real.exp t) t :=
    fun t _ => Real.hasDerivAt_exp t
  have h := cubic_window (M := Real.exp u) hu de de de de
    (fun t ht => ⟨(Real.exp_pos t).le, Real.exp_le_exp.mpr ht.2⟩)
  simp only [Real.exp_zero, one_mul] at h
  exact ⟨h.1, by linarith [h.2]⟩

/-- V is in scaled window coordinates, centered at zero. -/
theorem negative_window_sandwich {V V1 V2 V3 V4 V5 : ℝ → ℝ} {s t : ℝ}
    (ht : t ≤ 0) (hw : |t| ≤ s)
    (d1 : ∀ x ∈ Set.Icc (-s) 0, HasDerivAt V (V1 x) x)
    (d2 : ∀ x ∈ Set.Icc (-s) 0, HasDerivAt V1 (V2 x) x)
    (d3 : ∀ x ∈ Set.Icc (-s) 0, HasDerivAt V2 (V3 x) x)
    (d4 : ∀ x ∈ Set.Icc (-s) 0, HasDerivAt V3 (V4 x) x)
    (d5 : ∀ x ∈ Set.Icc (-s) 0, HasDerivAt V4 (V5 x) x)
    (pos : ∀ x ∈ Set.Icc (-s) 0, 0 < V4 x ∧ 0 < V5 x)
    (budget : V4 0 / 24 * s ≤ V3 0 / 6) :
    let R := V t - (V 0 + V1 0*t + V2 0*t^2/2)
    0 ≤ -R ∧ -R ≤ V3 0 / 6 * |t|^3 := by
  have hh := (abs_nonneg t).trans hw
  rw [abs_of_nonpos ht] at hw
  have mem (x : ℝ) (hx : x ∈ Set.Icc 0 (-t)) : -x ∈ Set.Icc (-s) 0 :=
    ⟨neg_le_neg (hx.2.trans hw),neg_nonpos.mpr hx.1⟩
  have mz : (0:ℝ) ∈ Set.Icc (-s) 0 := ⟨neg_nonpos.mpr hh,le_rfl⟩
  have h4 : MonotoneOn V4 (Set.Icc (-s) 0) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (d5 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d5 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(d5 x (interior_subset hx)).deriv]; exact (pos x (interior_subset hx)).2.le)
  have h := cubic_window (f := fun x => V (-x)) (a := fun x => -V1 (-x))
    (b := fun x => V2 (-x)) (c := fun x => -V3 (-x)) (e := fun x => V4 (-x))
    (M := V4 0) (neg_nonneg.mpr ht)
    (fun x hx => ((d1 _ (mem x hx)).comp x (hasDerivAt_id' x).neg).congr_deriv (by ring))
    (fun x hx => ((d2 _ (mem x hx)).comp x (hasDerivAt_id' x).neg).neg.congr_deriv (by ring))
    (fun x hx => ((d3 _ (mem x hx)).comp x (hasDerivAt_id' x).neg).congr_deriv (by ring))
    (fun x hx => ((d4 _ (mem x hx)).comp x (hasDerivAt_id' x).neg).neg.congr_deriv (by ring))
    (fun x hx => ⟨(pos _ (mem x hx)).1.le, h4 (mem x hx) mz (mem x hx).2⟩)
  simp only [neg_zero,neg_neg] at h
  have lim := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hw (div_nonneg (pos 0 mz).1.le (by norm_num : (0:ℝ) ≤ 24))).trans budget)
    (pow_nonneg (neg_nonneg.mpr ht) 3)
  intro R
  unfold R
  rw [abs_of_nonpos ht]
  constructor <;> linarith [h.1,h.2]

structure AsymCut where
  lo : ℕ
  pivot : ℕ
  first : ℕ
  last : ℕ

def asymCut : FlagshipKernel → ℕ → AsymCut
  | .xi, 5 => ⟨300, 567, 769890, 995249⟩
  | .xi, 6 => ⟨461, 875, 818501, 999621⟩
  | .xi, 7 => ⟨716, 1332, 791943, 996558⟩
  | .xi, 8 => ⟨1099, 1969, 693619, 999652⟩
  | .xi, 9 => ⟨1714, 2847, 585393, 998322⟩
  | .xi, 10 => ⟨2601, 4008, 555915, 999409⟩
  | .chi4, 5 => ⟨296, 465, 589746, 997620⟩
  | .chi4, 6 => ⟨452, 730, 642279, 995574⟩
  | .chi4, 7 => ⟨702, 1133, 638279, 996865⟩
  | .chi4, 8 => ⟨1031, 1704, 688583, 998488⟩
  | .chi4, 9 => ⟨1591, 2500, 561606, 999208⟩
  | .chi4, 10 => ⟨2414, 3562, 528931, 998469⟩
  | .chi12, 5 => ⟨300, 423, 518206, 992375⟩
  | .chi12, 6 => ⟨454, 666, 572097, 995526⟩
  | .chi12, 7 => ⟨702, 1043, 577715, 995929⟩
  | .chi12, 8 => ⟨1029, 1581, 627163, 997005⟩
  | .chi12, 9 => ⟨1534, 2336, 593753, 997935⟩
  | .chi12, 10 => ⟨2327, 3346, 514119, 998718⟩
  | _, _ => ⟨0,0,0,0⟩

def oldPart : FlagshipKernel → ℕ → PairTailPartition
  | .xi, 9 => grh19b_95box_partitions_18[4]'(by norm_num [grh19b_95box_partitions_18])
  | .xi, 10 => grh19b_95box_partitions_18[5]'(by norm_num [grh19b_95box_partitions_18])
  | .chi4, 9 => grh19b_95box_partitions_18[10]'(by norm_num [grh19b_95box_partitions_18])
  | .chi4, 10 => grh19b_95box_partitions_18[11]'(by norm_num [grh19b_95box_partitions_18])
  | .chi12, 9 => grh19b_95box_partitions_18[16]'(by norm_num [grh19b_95box_partitions_18])
  | .chi12, 10 => grh19b_95box_partitions_18[17]'(by norm_num [grh19b_95box_partitions_18])
  | K, d => part K d

def compressed (K : FlagshipKernel) (d : ℕ) : PairTailPartition :=
  let c := asymCut K d
  ⟨K,d,c.lo,c.pivot,[⟨c.lo,c.pivot,c.first⟩, ⟨c.pivot,c.pivot,c.last⟩]⟩

def inRange (d : ℕ) := d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10

theorem asym_join (K : FlagshipKernel) {d : ℕ} (hd : inRange d) :
    oldPart K d ∈ grh19b_95box_partitions_18 ∧ (oldPart K d).kernel = K ∧
    (oldPart K d).deg = d ∧ (oldPart K d).n0Tight = (asymCut K d).lo ∧
    pairTailPartitionValid (compressed K d) = true ∧
    Nat.blt (asymCut K d).first ((radixAnchor 10 (by norm_num)).prod 6) = true ∧
    Nat.blt (asymCut K d).last ((radixAnchor 10 (by norm_num)).prod 6) = true := by
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> cases K <;>
    exact ⟨List.getElem_mem _,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem compressed_36box_tail_partition :
    (grh19b_95box_partitions_18.map (fun p => p.boxes.length)).sum = 95 ∧
    (grh19b_95box_partitions_18.map (fun p => (compressed p.kernel p.deg).boxes.length)).sum = 36 ∧
    ∀ K d, inRange d → pairTailPartitionValid (compressed K d) = true :=
  ⟨grh19b_95box_total_count,rfl,fun K _ hd => (asym_join K hd).2.2.2.2.1⟩

open Polynomial Filter
open RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine

/-- Interior samples use exactly the independent survey grid in millionths. -/
def samples : ℕ → List ℤ
  | 5 => [-2334414, -741964, 741964, 2334414]
  | 6 => [-2856970, -1355626, 0, 1355626, 2856970]
  | 7 => [-3324257, -1889176, -616707, 616707, 1889176, 3324257]
  | 8 => [-3750440, -2366759, -1154405, 0, 1154405, 2366759, 3750440]
  | 9 => [-4144547, -2802486, -1636519, -539080, 539080, 1636519, 2802486, 4144547]
  | 10 => [-4512746, -3205429, -2076848, -1023256, 0, 1023256, 2076848, 3205429, 4512746]
  | _ => []

noncomputable def sampleAt (d i : ℕ) : ℝ :=
  ((samples d).getD (i-1) 0 : ℝ) / ((radixAnchor 10 (by norm_num)).prod 6 : ℝ)

theorem sample_rise {d : ℕ} (hd : inRange d) (i : ℕ) (hi : 0 < i) (hu : i+1 < d) :
    sampleAt d i < sampleAt d (i+1) := by
  have h : (List.range (d-2)).all (fun k =>
      intLtBool ((samples d).getD k 0) ((samples d).getD (k+1) 0)) = true := by
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have bound : i-1 < d-2 := by
    apply Nat.lt_sub_iff_add_lt.mpr
    change i-1+1+1 < d
    rw [Nat.sub_add_cancel hi]
    exact hu
  have he := List.all_eq_true.mp h (i-1) (List.mem_range.mpr bound)
  have hr := intLtBool_sound he
  rw [Nat.sub_add_cancel hi] at hr
  unfold sampleAt
  rw [Nat.add_sub_cancel,radixAnchor_prod]
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr hr) (by positivity)

theorem canonical_top {K : FlagshipKernel} {d n : ℕ} {A δ : ℝ}
    (ha : 0 < A) (hδ : 0 < δ) :
    let P := canonicalRescaledJensenPoly (flagshipGamma K) d n A δ
    P.natDegree = d ∧ 0 < P.leadingCoeff := by
  intro P
  have hlin : (C δ * X - 1).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X.le)
      (by simp))
  have pos : 0 < P.coeff d := by
    dsimp only [P]
    unfold canonicalRescaledJensenPoly
    rw [finsetSum_coeff,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self d))]
    · have ht := coeff_pow_of_natDegree_le (m := d) hlin
      rw [Nat.mul_one] at ht
      rw [coeff_C_mul,ht,Nat.choose_self]
      simp only [coeff_sub,coeff_C_mul,coeff_X_one,coeff_one,one_ne_zero,↓reduceIte,sub_zero,mul_one]
      have a := flagshipGamma_pos K n
      have b := flagshipGamma_pos K (n+d)
      positivity
    · intro i hi hid
      have hlt := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hid
      exact coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le _ _).trans
        (natDegree_pow_le.trans ((Nat.mul_le_mul_left i hlin).trans (Nat.mul_one i).le))).trans_lt hlt)
  have he := le_antisymm (canonicalRescaledJensenPoly_natDegree_le (flagshipGamma K) d n A δ)
    (le_natDegree_of_ne_zero pos.ne')
  exact ⟨he,by change 0 < P.coeff P.natDegree; rw [he]; exact pos⟩

def signAt (d j : ℕ) (v : ℝ) :=
  ((d-j)%2 = 0 → 0 < v) ∧ ((d-j)%2 ≠ 0 → v < 0)

/-- A positive leading coefficient supplies both exterior tests. -/
theorem interior_ivt {P : ℝ[X]} {d : ℕ} (hd : inRange d) (hdeg : P.natDegree = d)
    (hp : 0 < P.leadingCoeff)
    (h : ∀ j, 0 < j → j < d → signAt d j (P.eval (sampleAt d j))) :
    IsHyperbolicRealPoly P := by
  have h2 : 2 ≤ d := by rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have dx : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; linarith)
  have dl : 0 < (P.comp (-X)).degree :=
    natDegree_pos_iff_degree_pos.mp (by simp [natDegree_comp,hdeg]; linarith)
  have cl : (P.comp (-X)).leadingCoeff = P.leadingCoeff * (-1)^d := by
    rw [leadingCoeff_comp (by simp),hdeg,leadingCoeff_neg,leadingCoeff_X]
  have left : ∀ᶠ x : ℝ in atTop, signAt d 0 (P.eval (-x)) := by
    by_cases he : Even d
    · rw [he.neg_one_pow,mul_one] at cl
      have ht := tendsto_atTop_of_leadingCoeff_nonneg dl (cl.symm ▸ hp.le)
      filter_upwards [ht.eventually_gt_atTop 0] with x hx
      simp [signAt,Nat.even_iff.mp he,show 0 < P.eval (-x) by simpa using hx]
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow,mul_neg_one] at cl
      have ht := tendsto_atBot_of_leadingCoeff_nonpos dl (cl.symm ▸ neg_nonpos.mpr hp.le)
      filter_upwards [ht.eventually_lt_atBot 0] with x hx
      simp [signAt,mt Nat.even_iff.mpr he,show P.eval (-x) < 0 by simpa using hx]
  obtain ⟨l,hl,hsl⟩ := ((eventually_gt_atTop (-sampleAt d 1)).and left).exists
  obtain ⟨r,hr,hsr⟩ := ((eventually_gt_atTop (sampleAt d (d-1))).and
    ((tendsto_atTop_of_leadingCoeff_nonneg dx hp.le).eventually_gt_atTop 0)).exists
  let x := fun j : ℕ => if j = 0 then -l else if j = d then r else sampleAt d j
  refine isHyperbolicRealPoly_of_strict_sign_alternation (fun h0 => ?_) hdeg x ?_ ?_
  · simp [h0] at hp
  · intro i hi
    by_cases iz : i = 0
    · subst i
      simpa [x,show 1 ≠ d by linarith] using (neg_lt.mp hl)
    by_cases e : i+1 = d
    · have ei : d-1=i := by rw [← e,Nat.add_sub_cancel]
      rw [ei] at hr
      simpa [x, iz, hi.ne,e,show d ≠ 0 by linarith] using hr
    simpa [x,iz,hi.ne,e] using sample_rise hd i (Nat.pos_of_ne_zero iz) (lt_of_le_of_ne hi e)
  · intro j hj
    by_cases jz : j=0
    · subst j
      exact hsl
    by_cases je : j=d
    · subst j
      simp [x,jz,hsr]
    simpa [x,jz,je,signAt] using h j (Nat.pos_of_ne_zero jz) (lt_of_le_of_ne hj je)

/-- m j is a signed model evaluation at test j. The charge is relative
to its absolute margin. No coefficient perturbation is required here. -/
def NodeRow (K : FlagshipKernel) (d n ppm : ℕ) : Prop :=
  ∃ (A δ : ℝ) (m : ℕ → ℝ), 0 < A ∧ 0 < δ ∧ ∀ j, 0 < j → j < d →
    signAt d j (m j) ∧
    |(canonicalRescaledJensenPoly (flagshipGamma K) d n A δ).eval (sampleAt d j) - m j| ≤
      ((ppm:ℝ) / 1000000) * |m j|

theorem node_tail {K : FlagshipKernel} {d n ppm : ℕ} (hd : inRange d)
    (hppm : ppm < 1000000) (h : NodeRow K d n ppm) :
    IsHyperbolicRealPoly (jensenPoly (flagshipGamma K) d n) := by
  obtain ⟨A,δ,m,ha,hδ,hs⟩ := h
  have ht := canonical_top (K := K) (d := d) (n := n) ha hδ
  apply isHyperbolicRealPoly_of_canonicalRescaled (flagshipGamma_pos K n) ha hδ
  apply interior_ivt hd ht.1 ht.2
  have ratio : (ppm:ℝ)/1000000 < 1 := by
    have hv : (ppm:ℝ) < 1000000 := by exact_mod_cast hppm
    linarith
  intro j hj hu
  obtain ⟨⟨hl,hr⟩,he⟩ := hs j hj hu
  constructor
  · intro h0
    have hp := hl h0
    rw [abs_of_pos hp] at he
    linarith [(abs_le.mp he).1,mul_lt_mul_of_pos_right ratio hp]
  · intro h0
    have hp := hr h0
    rw [abs_of_neg hp] at he
    linarith [(abs_le.mp he).2,mul_lt_mul_of_pos_right ratio (neg_pos.mpr hp)]

/-- Choose the node read or the earlier coefficient read at the same threshold. -/
def AsymInput (K : FlagshipKernel) (d : ℕ) : Prop :=
  ∀ n, (asymCut K d).lo ≤ n →
    let ppm := if n < (asymCut K d).pivot then (asymCut K d).first else (asymCut K d).last
    NodeRow K d n ppm ∨ TailRow K d n ppm

theorem asym_tail (K : FlagshipKernel) {d : ℕ} (hd : inRange d) (h : AsymInput K d)
    (n : ℕ) (hn : (asymCut K d).lo ≤ n) :
    IsHyperbolicRealPoly (jensenPoly (flagshipGamma K) d n) := by
  obtain ⟨hm,hk,hdeg,hlo,_,hf,hl⟩ := asym_join K hd
  obtain ⟨e,he,hek,hed,hen,_,_⟩ := grh19b_95box_mem_exists_T2_entry hm
  have hK := hek.trans hk
  have hD := hed.trans hdeg
  have he0 := hen.trans hlo
  have ppm : (if n < (asymCut K d).pivot then (asymCut K d).first else
      (asymCut K d).last) < 1000000 := by
    rw [radixAnchor_prod] at hf hl
    split
    · exact Nat.blt_eq.mp hf
    · exact Nat.blt_eq.mp hl
  rcases h n hn with hnode|⟨A,δ,ha,hδ,hc⟩
  · exact node_tail hd ppm hnode
  rw [← hK, ← hD]
  apply flagship_explicit_cubic_tail_receiver e he n (he0.symm ▸ hn)
  refine Or.inl ⟨A,δ,ha,hδ,fun k hk' => ?_⟩
  rw [hK,hD]
  exact (ppm_strictly_below_million_implies_within_hermiteBallEps (abs_nonneg _) ppm
    (hc k (hD ▸ hk'))).2

end
end ExactFlickerTheorem.Research.GRH19bAsym4WeylAndFejerB1
