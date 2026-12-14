module

public import RiemannHypothesis.Research.DirectRHHratioAutoSqueezeFejer.DirectRHGeneralizedNonCircularReceiver

public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
public import RiemannHypothesis.Research.DirectRHJointHead.JointHeadReassociation
public import RiemannHypothesis.Research.DirectRHJointHead.DirectRHJointHeadCapstone
public import RiemannHypothesis.Research.BlockGroupedAbel2.BlockGroupedAbel2
public import RiemannHypothesis.Research.BlockGroupedAbel2.DirectRHBlockGroupedCapstone
public import RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
public import RiemannHypothesis.Research.DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
public import Operations.ReciprocityRules.ComplexReciprocalRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHHratioAutoSqueezeFejer

@[expose] public noncomputable section
open Finset DirectRHJointHead DirectRHBlockGroupedAbel2
open RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open RiemannHypothesis.Research
open DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
open Operations.ReciprocityRules.ComplexReciprocalRules

variable {B Q q₀ : ℕ} {cut : Fin (B+1) → ℕ}

/-- The gap between a sum of norms and the norm of the sum subtracts directly
from the available product norm. -/
theorem mabs_multipacket_slack_upper (I : Finset ℕ) (c p w : ℕ → ℂ) (Z target : ℂ)
    (hc : TailPartition cut q₀ Q) :
    let T := packetTailNorm p (abelDefectBlock I c w) Q cut
    let V := ∑ b : Fin B, packet p (defectG I c w) Q (cut b.castSucc) (cut b.succ)
    0 ≤ T - ‖V‖ ∧
      ‖1 + jointHead I c p w Q q₀ Z target‖ - T ≤ ‖Z * target‖ - (T - ‖V‖) := by
  intro T V
  have he : Z * target - 1 = jointHead I c p w Q q₀ Z target + V :=
    jointHead_conservation I c p w Z target hc
  have eq : 1 + jointHead I c p w Q q₀ Z target = Z * target - V := by
    rw [← sub_eq_iff_eq_add.mpr he]
    ring
  refine ⟨sub_nonneg.mpr (norm_sum_le _ _),?_⟩
  rw [eq]
  linarith only [norm_sub_le (Z * target) V]

theorem mabs_single_packet_pos_iff (a v : ℂ) :
    0 < ‖a - v‖ - ‖v‖ ↔ 2 * (starRingEnd ℂ v * a).re < ‖a‖ ^ 2 := by
  rw [sub_pos, ← sq_lt_sq₀ (norm_nonneg v) (norm_nonneg (a-v)),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm,
    mul_comm a (starRingEnd ℂ v)]
  constructor <;> intro h <;> linarith only [h]

theorem mabs_single_packet_angle {a v : ℂ} (ha : a ≠ 0) (hv : v ≠ 0) :
    0 < ‖a - v‖ - ‖v‖ ↔
      2 * ‖v‖ * ((starRingEnd ℂ v * a).re / (‖v‖ * ‖a‖)) < ‖a‖ := by
  rw [mabs_single_packet_pos_iff]
  have h₁ := norm_pos_iff.mpr ha
  have h₂ := norm_pos_iff.mpr hv
  rw [← mul_div_assoc,div_lt_iff₀ (mul_pos h₂ h₁)]
  rw [← mul_lt_mul_iff_right₀ h₂]
  ring_nf

theorem mabs_joint_single_packet_iff (I : Finset ℕ) (c p w : ℕ → ℂ) (Z target : ℂ)
    (hl : 2 ≤ q₀) (hr : q₀ ≤ Q) :
    let v := packet p (defectG I c w) Q q₀ Q
    0 < ‖1 + jointHead I c p w Q q₀ Z target‖ - ‖v‖ ↔
      2 * (starRingEnd ℂ v * (Z * target)).re < ‖Z * target‖ ^ 2 := by
  dsimp only
  rw [← mabs_single_packet_pos_iff,← headFreeGen_packet I c p w Z target hl hr]
  rfl

/-- Every nonempty partition is weakly dominated by its own final packet.
The cut must be movable to the last interior knot. Ties are possible. -/
theorem headFreeGen_last_packet_dominates (I : Finset ℕ) (c p w : ℕ → ℂ)
    (Z H_star : ℂ) {m : ℕ} {knot : Fin (m+1+1) → ℕ}
    (hc : TailPartition knot q₀ Q) :
    let r := knot (Fin.last m).castSucc
    q₀ ≤ r ∧ r < Q ∧
      ‖headFreeGen I c p w Q q₀ Z H_star‖ -
        packetTailNorm p (abelDefectBlock I c w) Q knot ≤
      ‖headFreeGen I c p w Q r Z H_star‖ - ‖packet p (defectG I c w) Q r Q‖ := by
  intro r
  have hr : q₀ ≤ r := hc.2.1 ▸ hc.2.2.1.monotone (Fin.zero_le (Fin.last m).castSucc)
  have hQ : r < Q := hc.2.2.2 ▸ hc.2.2.1 (Fin.castSucc_lt_succ (i := Fin.last m))
  let f := fun b : Fin (m+1) => packet p (defectG I c w) Q (knot b.castSucc) (knot b.succ)
  have he : Z * H_star - 1 = jointHead I c p w Q q₀ Z H_star + ∑ i, f i :=
    jointHead_conservation I c p w Z H_star hc
  rw [Fin.sum_univ_castSucc] at he
  have hl : f (Fin.last m) = packet p (defectG I c w) Q r Q := by
    simp only [f,r,Fin.succ_last,hc.2.2.2]
  have hh : headFreeGen I c p w Q q₀ Z H_star =
      headFreeGen I c p w Q r Z H_star - ∑ i : Fin m, f i.castSucc := by
    rw [headFreeGen_packet I c p w Z H_star (hc.1.trans hr) hQ.le,← hl,
      headFreeGen, ← sub_eq_iff_eq_add.mpr he]
    ring
  refine ⟨hr,hQ,?_⟩
  change ‖_‖ - (∑ i, ‖f i‖) ≤ _
  rw [hh,Fin.sum_univ_castSucc,hl]
  have hb := (norm_sub_le (headFreeGen I c p w Q r Z H_star)
    (∑ i : Fin m, f i.castSucc)).trans
    (add_le_add le_rfl (norm_sum_le _ (fun i : Fin m => f i.castSucc)))
  linarith only [hb]

/-- Squaring the margin keeps the full cross term and the independent error. -/
theorem single_packet_budget_iff (a v : ℂ) {E : ℝ} (hE : 0 ≤ E) :
    ‖v‖ + E < ‖a - v‖ ↔
      2 * (starRingEnd ℂ v * a).re + E * (2 * ‖v‖ + E) < ‖a‖^2 := by
  rw [← sq_lt_sq₀ (add_nonneg (norm_nonneg v) hE) (norm_nonneg _),
    add_sq,Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.sq_norm,
    mul_comm a (starRingEnd ℂ v)]
  constructor <;> intro h <;> linarith only [h]

/-- A finite cut search suffices, even if the input permits arbitrary partitions. -/
theorem packet_search_iff (I : Finset ℕ) (c p w : ℕ → ℂ) (Z H_star : ℂ)
    (Q : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    (∃ (q₀ B : ℕ) (cut : Fin (B+1) → ℕ), TailPartition cut q₀ Q ∧ q₀ < Q ∧
      packetTailNorm p (abelDefectBlock I c w) Q cut + E <
        ‖headFreeGen I c p w Q q₀ Z H_star‖) ↔
    ∃ q ∈ Ico 2 Q, let v := packet p (defectG I c w) Q q Q
      2 * (starRingEnd ℂ v * (Z * H_star)).re + E * (2 * ‖v‖ + E) < ‖Z * H_star‖^2 := by
  constructor
  · rintro ⟨l,b,k,hk,hl,hs⟩
    cases b with
    | zero =>
      have e : l = Q := hk.2.1.symm.trans hk.2.2.2
      exact (ne_of_lt hl e).elim
    | succ m =>
      obtain ⟨h₁,h₂,h₃⟩ := headFreeGen_last_packet_dominates I c p w Z H_star hk
      refine ⟨_,mem_Ico.mpr ⟨hk.1.trans h₁,h₂⟩,?_⟩
      rw [headFreeGen_packet I c p w Z H_star (hk.1.trans h₁) h₂.le] at h₃
      exact (single_packet_budget_iff _ _ hE).mp (by linarith only [hs,h₃])
  · rintro ⟨q,hq,hs⟩
    obtain ⟨hl,hr⟩ := mem_Ico.mp hq
    let k : Fin (1+1) → ℕ := ![q,Q]
    have hc : TailPartition k q Q := by
      refine ⟨hl,rfl,Fin.strictMono_iff_lt_succ.mpr ?_,rfl⟩
      intro i
      rw [Subsingleton.elim i 0]
      exact hr
    refine ⟨q,1,k,hc,hr,?_⟩
    rw [packetTailNorm,Fin.sum_univ_one,headFreeGen_packet I c _ w Z H_star hl hr.le]
    exact (single_packet_budget_iff _ _ hE).mpr hs

theorem disk_single_packet_of_cross_term (I : Finset ℕ) (c w : ℕ → ℂ) (s Z H_star : ℂ)
    {ε : ℝ} (hs : 1/2 < s.re) (hl : 2 ≤ q₀) (hr : q₀ < Q)
    (he : ‖riemannZeta s / riemannZeta (2*s) - H_star‖ ≤ ε)
    (h : let v := packet (phase148 s) (defectG I c w) Q q₀ Q
         let E := ‖Z‖ * ε
         2 * (starRingEnd ℂ v * (Z * H_star)).re + E * (2 * ‖v‖ + E) < ‖Z * H_star‖^2) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 := by
  let k : Fin (1+1) → ℕ := ![q₀,Q]
  have hc : TailPartition k q₀ Q := by
    refine ⟨hl,rfl,Fin.strictMono_iff_lt_succ.mpr ?_,rfl⟩
    intro i
    rw [Subsingleton.elim i 0]
    exact hr
  apply disk_ratio_mabs_noncirc_gen_receiver I c w s Z H_star hs hc he
  rw [packetTailNorm,Fin.sum_univ_one,headFreeGen_packet I c _ w Z H_star hl hr.le]
  exact (single_packet_budget_iff _ _ (mul_nonneg (norm_nonneg Z)
    ((norm_nonneg _).trans he))).mpr h

def smoothstepW5 : ℝ → ℝ := quinticSmoothstep
def smoothstepW7 (u : ℝ) : ℝ := 1 - 35*u^4 + 84*u^5 - 70*u^6 + 20*u^7
def smoothstepW9 (u : ℝ) : ℝ := 1 - 126*u^5 + 420*u^6 - 540*u^7 + 315*u^8 - 70*u^9

theorem smoothstep_boundaries :
    (smoothstepW5 0 = 1 ∧ smoothstepW5 1 = 0) ∧
    (smoothstepW7 0 = 1 ∧ smoothstepW7 1 = 0) ∧
    (smoothstepW9 0 = 1 ∧ smoothstepW9 1 = 0) := by
  exact ⟨quinticSmoothstep_c2_boundary_and_monotone.1, by norm_num [smoothstepW7,smoothstepW9]⟩

theorem smoothstep_symmetry (u : ℝ) :
    smoothstepW5 u + smoothstepW5 (1-u) = 1 ∧
    smoothstepW7 u + smoothstepW7 (1-u) = 1 ∧
    smoothstepW9 u + smoothstepW9 (1-u) = 1 := by
  unfold smoothstepW5 quinticSmoothstep smoothstepW7 smoothstepW9
  exact ⟨by ring,by ring,by ring⟩

theorem smoothstepW7_hasDerivAt (u : ℝ) :
    HasDerivAt smoothstepW7 (-140*u^3*(1-u)^3) u := by
  unfold smoothstepW7
  convert ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 4 u).const_mul 35)).add
    ((hasDerivAt_pow 5 u).const_mul 84)).sub
    ((hasDerivAt_pow 6 u).const_mul 70)).add ((hasDerivAt_pow 7 u).const_mul 20) using 1
  norm_num
  ring

theorem smoothstepW9_hasDerivAt (u : ℝ) :
    HasDerivAt smoothstepW9 (-630*u^4*(1-u)^4) u := by
  unfold smoothstepW9
  convert (((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 5 u).const_mul 126)).add
    ((hasDerivAt_pow 6 u).const_mul 420)).sub ((hasDerivAt_pow 7 u).const_mul 540)).add
    ((hasDerivAt_pow 8 u).const_mul 315)).sub ((hasDerivAt_pow 9 u).const_mul 70) using 1
  norm_num
  ring

theorem smoothstep_derivatives (u : ℝ) :
    deriv smoothstepW5 u = -30*u^2*(1-u)^2 ∧
    deriv smoothstepW7 u = -140*u^3*(1-u)^3 ∧
    deriv smoothstepW9 u = -630*u^4*(1-u)^4 :=
  ⟨(quinticSmoothstep_c2_boundary_and_monotone.2.1 u).deriv,
    (smoothstepW7_hasDerivAt u).deriv,(smoothstepW9_hasDerivAt u).deriv⟩

theorem outward_range {w : ℝ → ℝ} {c : ℝ} {m : ℕ} (hc : c < 0)
    (hb : w 0 = 1 ∧ w 1 = 0) (hd : ∀ u : ℝ, HasDerivAt w (c*u^m*(1-u)^m) u) :
    StrictAntiOn w (Set.Icc 0 1) ∧ Set.MapsTo w (Set.Icc 0 1) (Set.Icc 0 1) := by
  have ha : StrictAntiOn w (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x _ => (hd x).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc (pow_pos hu.1 _))
      (pow_pos (sub_pos.mpr hu.2) _)
  refine ⟨ha,fun u hu => ⟨?_,?_⟩⟩
  · simpa only [hb.2] using ha.antitoneOn hu (Set.right_mem_Icc.mpr zero_le_one) hu.2
  · simpa only [hb.1] using ha.antitoneOn (Set.left_mem_Icc.mpr zero_le_one) hu hu.1

theorem smoothstep_strict_range :
    ∀ w ∈ ({smoothstepW5, smoothstepW7, smoothstepW9} : Set (ℝ → ℝ)),
      StrictAntiOn w (Set.Icc 0 1) ∧ Set.MapsTo w (Set.Icc 0 1) (Set.Icc 0 1) := by
  rintro w (rfl|rfl|h)
  · exact outward_range (by norm_num : (-30:ℝ) < 0) smoothstep_boundaries.1
      quinticSmoothstep_c2_boundary_and_monotone.2.1
  · exact outward_range (by norm_num : (-140:ℝ) < 0) smoothstep_boundaries.2.1 smoothstepW7_hasDerivAt
  · change w = smoothstepW9 at h
    rw [h]
    exact outward_range (by norm_num : (-630:ℝ) < 0) smoothstep_boundaries.2.2 smoothstepW9_hasDerivAt

theorem endpoint_jumps :
    iteratedDeriv 3 smoothstepW5 0 = -60 ∧
    iteratedDeriv 4 smoothstepW7 0 = -840 ∧
    iteratedDeriv 5 smoothstepW9 0 = -15120 := by
  unfold smoothstepW5 quinticSmoothstep smoothstepW7 smoothstepW9
  refine ⟨?_,?_,?_⟩
  all_goals
    simp (disch := fun_prop) only [iteratedDeriv_fun_add,iteratedDeriv_fun_sub,
      iteratedDeriv_const_mul,iteratedDeriv_const,iteratedDeriv_pow]
    norm_num [Nat.descFactorial]

theorem smoothstep_factorial_jump_ratios :
    |iteratedDeriv 4 smoothstepW7 0 / iteratedDeriv 3 smoothstepW5 0| = 14 ∧
    |iteratedDeriv 5 smoothstepW9 0 / iteratedDeriv 4 smoothstepW7 0| = 18 := by
  rw [endpoint_jumps.1,endpoint_jumps.2.1,endpoint_jumps.2.2]
  norm_num

/-- The open estimate has only finite taper choices, natural endpoints
and two component error allowances. No free complex coefficients. -/
def outwardWeight (X₀ X : ℕ) (w : ℝ → ℝ) (d : ℕ) : ℂ :=
  if d ≤ X₀ then 1 else if d ≤ X then ↑(w ((↑(d-X₀:ℕ) : ℝ) / ↑(X-X₀:ℕ))) else 0

def parityCoefficient (s : ℂ) (d : ℕ) : ℂ := (liouvilleParityZ d : ℂ) * (d:ℂ)^(-s)

def FiniteRatioBudget (s : ℂ) : Prop :=
  ∃ (X₀ X : ℕ) (taper : ℝ → ℝ) (ε₁ ε₂ : ℝ), 0 < X₀ ∧ X₀ < X ∧
    (taper = smoothstepW5 ∨ taper = smoothstepW7 ∨ taper = smoothstepW9) ∧
    let w := outwardWeight X₀ X taper
    let Q := X / (X.sqrt+1)
    let H₁ := taperedHead s w X
    let H₂ := taperedHead (2*s) w X
    let Z := harmonicPartial (fun d => parityCoefficient s d * w d) X
    let E := ‖Z‖ * ratioError H₁ H₂ ε₁ ε₂
    ‖riemannZeta s - H₁‖ ≤ ε₁ ∧ ‖riemannZeta (2*s) - H₂‖ ≤ ε₂ ∧ ε₂ < ‖H₂‖ ∧
      ∃ q ∈ Ico 2 Q,
        let v := packet (phase148 s) (defectG (Ioc X.sqrt X) (parityCoefficient s) w) Q q Q
        2 * (starRingEnd ℂ v * (Z * (H₁/H₂))).re + E * (2 * ‖v‖ + E) < ‖Z * (H₁/H₂)‖^2

theorem FiniteRatioBudget.toFactoredBudget {s : ℂ} (hf : FiniteRatioBudget s) :
    FactoredBudget s := by
  obtain ⟨X₀,X,taper,ε₁,ε₂,_,_,_,h⟩ := hf
  let w := outwardWeight X₀ X taper
  let Z := harmonicPartial (fun d => parityCoefficient s d * w d) X
  let H₁ := taperedHead s w X
  let H₂ := taperedHead (2*s) w X
  obtain ⟨h₁,h₂,hsep,hs⟩ := h
  have hb := (ratioError_bound h₁ h₂ hsep).2.2
  have hn := mul_nonneg (norm_nonneg Z) ((norm_nonneg _).trans hb)
  obtain ⟨q,b,k,hk,hq,hm⟩ := (packet_search_iff (Ioc X.sqrt X) (parityCoefficient s)
    (phase148 s) w Z (H₁/H₂) (X / (X.sqrt+1)) hn).mpr hs
  exact ⟨X,b,_,q,k,Ioc X.sqrt X,parityCoefficient s,w,Z,ε₁,ε₂,hk,hq,h₁,h₂,hsep,hm⟩

theorem disk_of_finite_ratio_budget {s : ℂ} (hs : 1/2 < s.re) (hf : FiniteRatioBudget s) :
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 :=
  disk_of_factored_budget hs hf.toFactoredBudget

end
end ExactFlickerTheorem.Research.DirectRHHratioAutoSqueezeFejer
