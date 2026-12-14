module

public import Goldbach.Research.PronicPairBudget.ResidueAverageDecoupling
public import Operations.OMC.OMC5iBER_Definition
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import Topologies.ModularTopologies
public import FlickerWaveform.PrefixCoset_Definition
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import PrimePulseGenerator.FactorialPrimorialGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachCovariant163

@[expose] public section


open Finset GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open PrimePulseGenerator.FactorialPrimorialGeneratorSource

variable {E W q r x : ℕ}

/-- Right-arm slots on the *left* physical ruler. Reflection stays defined past E. -/
def rightSlots (W E : ℕ) := (unitResidueFinset W).image (modularReflect W E)

def liftedRead (W q r : ℕ) (U : Finset ℕ) (x : ℕ) : ℕ :=
  if x % q = r then (if x % W ∈ U then 1 else 0) else 0

theorem reflected_slot_read (hw : 0 < W) (hx : x ≤ E) :
    x % W ∈ rightSlots W E ↔ (E-x) % W ∈ unitResidueFinset W := by
  have hh : modularReflect W E (x % W) = (E-x) % W := by
    have hr : x % W + modularReflect W E (x % W) ≡ x + (E-x) [MOD W] := by
      rw [Nat.add_sub_of_le hx]
      exact (modularReflect_add_mod_and_involutive hw (Nat.mod_lt x hw)).1
    have h := Nat.ModEq.add_left_cancel (Nat.mod_modEq x W) hr
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hw)).symm.trans h
  rw [← hh,rightSlots,mem_image]
  constructor
  · rintro ⟨a,ha,he⟩
    rw [← he,(modularReflect_add_mod_and_involutive hw
      (mem_range.mp (mem_filter.mp ha).1)).2]
    exact ha
  · exact fun h => ⟨_,h,(modularReflect_add_mod_and_involutive hw (Nat.mod_lt x hw)).2⟩

theorem rightSlots_card (hw : 0 < W) (E : ℕ) : (rightSlots W E).card = W.totient := by
  rw [rightSlots,← unitResidueFinset_card_eq_totient,card_image_iff]
  intro x hx y hy he
  have hr (a) (ha : a ∈ unitResidueFinset W) :=
    (modularReflect_add_mod_and_involutive (E := E) hw (mem_range.mp (mem_filter.mp ha).1)).2
  exact (hr _ hx).symm.trans ((congrArg (modularReflect W E) he).trans (hr _ hy))

/-- Equal late residues and slots force equal quotient phases. Reassemble via #163. -/
theorem lifted_grid_inj (hw : 0 < W) (hq : 0 < q) (hc : q.Coprime W) :
    Set.InjOn (fun x : ℕ => (x % q, x % W)) ↑(range (q*W)) := by
  intro a ha b hb h
  obtain ⟨hr,hs⟩ := Prod.mk.inj h
  have ht : W * (a/W) + a%W ≡ W * (b/W) + b%W [MOD q] := by
    rw [Nat.div_add_mod,Nat.div_add_mod]
    exact hr
  rw [hs] at ht
  have hk : a/W % q = b/W % q := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel (.refl _) ht)
  have hab : a % (q*W) = b % (q*W) := by
    rw [lifted_remainder_eq a W q hw hq,lifted_remainder_eq b W q hw hq,hs,hk]
  rwa [Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)] at hab

theorem liftedRead_periodic (W q r : ℕ) (U : Finset ℕ) (x : ℕ) :
    liftedRead W q r U (x+q*W) = liftedRead W q r U x := by
  rw [liftedRead,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_right]
  rfl

theorem lifted_grid_count (hw : 0 < W) (hr : r < q) (hc : q.Coprime W)
    {U : Finset ℕ} (hu : U ⊆ range W) (a t : ℕ) :
    windowSum (liftedRead W q r U) a (t * (q*W)) = t * U.card := by
  have hi := lifted_grid_inj hw (Nat.zero_lt_of_lt hr) hc
  let f := fun x : ℕ => (x % q, x % W)
  let g := fun z : ℕ × ℕ => if z.1 = r then (if z.2 ∈ U then 1 else 0 : ℕ) else 0
  have hgrid : (range (q*W)).image f = range q ×ˢ range W := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt hr)),
        mem_range.mpr (Nat.mod_lt _ hw)⟩
    · rw [card_image_iff.mpr hi,card_product,card_range,card_range,card_range]
  rw [windowSum_periodic_mul _ _ (liftedRead_periodic W q r U)]
  congr 1
  simp only [windowSum,zero_add]
  change ∑ i ∈ range (q*W), g (f i) = _
  rw [← sum_image hi,hgrid,sum_product]
  simp only [g,← ite_sum_zero,sum_ite_eq',ite_eq_left (mem_range.mpr hr),sum_boole,Nat.cast_id]
  congr 1
  ext i
  exact mem_filter.trans ⟨And.right,fun h => ⟨hu h,h⟩⟩

theorem lifted_arm_counts (hw : 0 < W) (hr : r < q) (hc : q.Coprime W) (E a t : ℕ) :
    let L := t * (q*W)
    windowSum (liftedRead W q r (range W)) a L = t*W ∧
    windowSum (liftedRead W q r (rightSlots W E)) a L = t*W.totient ∧
    windowSum (liftedRead W q r (unitResidueFinset W)) a L = t*W.totient ∧
    windowSum (liftedRead W q r (bilateralPrefixCoset W E)) a L =
      t*(bilateralPrefixCoset W E).card := by
  have hu : unitResidueFinset W ⊆ range W := filter_subset _ _
  have hy : rightSlots W E ⊆ range W := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hw)
  have hb : bilateralPrefixCoset W E ⊆ range W := (filter_subset _ _).trans hu
  dsimp only
  rw [lifted_grid_count hw hr hc (Subset.refl _),card_range,lifted_grid_count hw hr hc hy,
    rightSlots_card hw,lifted_grid_count hw hr hc hu,unitResidueFinset_card_eq_totient,
    lifted_grid_count hw hr hc hb]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Counts after t whole lifts. For one available address there is no distinct pair. -/
theorem period_ratios {m n : ℕ} (hn : 0 < n) (hl : n ≤ m) :
    let ρ := (n:ℚ) / m
    let D := ρ^2 * m * (m-1 : ℚ)
    let R := (n:ℚ) * (n-1 : ℚ) / D
    (n:ℚ)^2 / (ρ^2 * (m:ℚ)^2) = 1 ∧ R ≤ 1 ∧ (ρ < 1 → R < 1) := by
  dsimp only
  have hn' : (0:ℚ) < n := Nat.cast_pos.mpr hn
  have hm' : (0:ℚ) < m := Nat.cast_pos.mpr (hn.trans_le hl)
  have hl' : (n:ℚ) ≤ m := Nat.cast_le.mpr hl
  have hs : ((n:ℚ)/m)^2 * m * (m-1:ℚ) - n*(n-1:ℚ) = n * (1 - (n:ℚ)/m) := by
    field_simp
    ring
  refine ⟨by rw [div_pow,div_mul_cancel₀ _ (by positivity),div_self (by positivity)],?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hn.trans_le hl)) with he|he
  · rw [← he]
    norm_num
  · have hm : (1:ℚ) < m := by exact_mod_cast he
    have hd : 0 < ((n:ℚ)/m)^2 * m * (m-1:ℚ) := by positivity
    refine ⟨(div_le_one hd).mpr (sub_nonneg.mp ?_),fun h => (div_lt_one hd).mpr (sub_pos.mp ?_)⟩
    · rw [hs]
      exact mul_nonneg hn'.le (sub_nonneg.mpr ((div_le_one hm').mpr hl'))
    rw [hs]
    exact mul_pos hn' (sub_pos.mpr h)

theorem lifted_period_pair_decoupling_le_one (hw : 0 < W) (hr : r < q) (hc : q.Coprime W)
    (E a t : ℕ) (ht : 0 < t) :
    let L := t * (q*W)
    let n := windowSum (liftedRead W q r (rightSlots W E)) a L
    let m := windowSum (liftedRead W q r (range W)) a L
    let ρ := (W.totient:ℚ) / W
    let R := n * (n-1:ℚ) / (ρ^2 * m * (m-1:ℚ))
    n = t*W.totient ∧ (n:ℚ)^2 / (ρ^2 * (m:ℚ)^2) = 1 ∧ R ≤ 1 ∧ (ρ < 1 → R < 1) := by
  obtain ⟨hm,hn,_⟩ := lifted_arm_counts hw hr hc E a t
  have he : ((t*W.totient:ℕ):ℚ) / (↑(t*W:ℕ):ℚ) = (W.totient:ℚ) / W := by
    push_cast
    field_simp
  dsimp only
  rw [hn,hm,← he]
  exact ⟨rfl,period_ratios (Nat.mul_pos ht (Nat.totient_pos.mpr hw))
    (Nat.mul_le_mul_left t (Nat.totient_le W))⟩

/-- Read the complementary cofactor and the lifted position on one physical hit. -/
theorem lifted_active_hit (he : 50 ≤ E) (hq : q ∈ extremisLateUnshieldedBank E)
    (hx : x ∈ P_ext E) :
    let W := headPrimorial E
    let b := (Operations.OMC.OMC5iBER_Definition.mkOMCComplementFiberEntry (E-x) q).qr
    (E-x) % (W*q) = b.2 + q*(b.1%W) ∧
    (liftedRead W q (E%q) (rightSlots W E) x = 1 ↔
      x ∈ armRightHits (P_ext E) E q ∧ (E-x)%W ∈ unitResidueFinset W) := by
  intro W b
  obtain ⟨_,ho,hs⟩ := orthogonal_quotient_lift x hq
  have hxE : x ≤ E := ((mem_Ico.mp (mem_filter.mp hx).1).2.le.trans
    (extremisP0_sq_le_half_of_ge_50 he)).trans (Nat.div_le_self _ _)
  constructor
  · conv_lhs => rw [← ho]
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hs]
  · have hw : 0 < W := primorialUpTo_pos _
    rw [(active_residue he hq).2]
    by_cases h : x%q = E%q <;> simp [liftedRead,h,reflected_slot_read hw hxE,residueFiber,hx]

/-- Any prefix H, including zero or the entire clip, and any coprime head rung. -/
theorem lifted_clip (hw : 0 < W) (hc : q.Coprime W) (hr : r < q)
    {U : Finset ℕ} (hu : U ⊆ range W) {H L : ℕ} (hp : H ≤ L) :
    let f := liftedRead W q r U
    let A := q*W
    windowSum f 7 L = windowSum f 7 H + (L-H)/A * U.card + windowSum f (7+H) ((L-H)%A) := by
  intro f A
  have h0 := lifted_grid_count hw hr hc hu 0 1
  rw [one_mul,one_mul] at h0
  have hl : H + (L-H)/A * A + (L-H)%A = L := by
    rw [add_assoc,mul_comm ((L-H)/A),Nat.div_add_mod,Nat.add_sub_of_le hp]
  conv_lhs => rw [← hl]
  rw [anchored_prefix_tail_bisection_sum f 7 H A _ _ (liftedRead_periodic W q r U)]
  rw [show windowSum f 0 A = U.card from h0]

theorem extremis_lift_bisection (hq : q ∈ extremisLateUnshieldedBank E) (hr : r < q)
    {U : Finset ℕ} (hu : U ⊆ range (headPrimorial E))
    {H : ℕ} (hp : H ≤ extremisP0 E ^ 2 - 7) :
    let f := liftedRead (headPrimorial E) q r U
    let L := extremisP0 E ^ 2 - 7
    let A := q*headPrimorial E
    windowSum f 7 L = windowSum f 7 H + (L-H)/A * U.card + windowSum f (7+H) ((L-H)%A) :=
  lifted_clip (primorialUpTo_pos _) (orthogonal_quotient_lift (7+H) hq).1 hr hu hp

end

end ExactFlickerTheorem.Research.GoldbachCovariant163
