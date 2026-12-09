module

public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import FlickerWaveform.EuclideanAnchorBridge
public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open FlickerWaveform.EuclideanAnchorBridge
open LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
open scoped BigOperators
@[expose] public section

/-! # Mirrored Gram Rank Collapse, Cofactor Square-Horizon & Prefix Surface Bridge (`#169`, Pillar 35)
Pure discrete `ℕ / ℤ` canonical Stage-6 spine module (`LAW-4` & `LAW-5` clean, zero finite receipts):
1. Complete 6-branch mirrored valuation Gram reconstruction, explicit rank-`≤ v + 2` row-span witness,
   and `LS-G16`/`LS-T05` joint block Gram PSD with indefinite and nonsymmetric controls;
2. Cofactor square-horizon first-owner contraction (`p ≤ min (q - 1) (Nat.sqrt (U / q))`);
3. 2D asymmetric prefix surface `prefixSurface`, exact mixed-difference rectangle credit, outward
   interval lower bound, complete-lower-arm zero-overlap exit, and Blueprint 3 prefix credit laws;
4. Generalized head-only valuation-lock anchor `headOnlyMinAnchor H B` (`LS-T06`), power-bracketing
   depth characterization, exact K-orial equivalence, constructive `minKorialLength H B`, and the
   `(H, B) = (2, 3)` separation against `minimalLockAnchor 2 3 = 12`. -/

/-! ## Section 1: 6-Branch Mirrored Gram Reconstruction, Rank-`≤ v + 2` Witness & Joint Block PSD -/
def mirroredTailCoeff (p v l : ℕ) : ℤ :=
  if l < v then (p : ℤ) - 1 else if l = v then -1 else 0
private theorem reflect_inj (E : ℤ) : Function.Injective (fun x : ℤ => E - x) := fun _ _ h => by
  have h' := congrArg (fun z : ℤ => E - z) h; dsimp only at h'; rw [sub_sub_cancel, sub_sub_cancel] at h'; exact h'
/-- Transposing `(k, l)` reflects the carrier `S ↦ E - S`. -/
theorem mirroredGram_transpose (S : Finset ℤ) (E : ℤ) (p k l : ℕ) :
    mirroredGram S E p k l = mirroredGram (S.image (fun x => E - x)) E p l k := by
  unfold mirroredGram; rw [Finset.sum_image (fun _ _ _ _ h => reflect_inj E h)]
  exact Finset.sum_congr rfl fun _ _ => by rw [sub_sub_cancel, mul_comm]
private theorem maskedDelta_reflected (S : Finset ℤ) (E : ℤ) (p l : ℕ) :
    maskedDelta (S.image (fun x => E - x)) p l = ∑ x ∈ S, depthBand p l (E - x) := by
  rw [maskedDelta_eq_band_sum, Finset.sum_image (fun _ _ _ _ h => reflect_inj E h)]
private theorem dvd_pow_of_le_val {p v m : ℕ} {E : ℤ}
    (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) (hm : m ≤ v) : (p : ℤ) ^ m ∣ E :=
  dvd_trans (pow_dvd_pow (p : ℤ) hm) hv.1
private theorem not_dvd_pow_of_gt_val {p v m : ℕ} {E : ℤ}
    (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) (hm : v < m) : ¬ ((p : ℤ) ^ m ∣ E) :=
  fun hd => hv.2 (dvd_trans (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hm)) hd)
private theorem sum_depthPulse_reflected_eq {S : Finset ℤ} {E : ℤ} {p m : ℕ} (hdE : (p : ℤ) ^ m ∣ E) :
    (∑ x ∈ S, depthPulse p m (E - x)) = maskedDepthCount S p m := by
  unfold maskedDepthCount; refine Finset.sum_congr rfl fun x _ => ?_; unfold depthPulse
  have hiff : (p : ℤ) ^ m ∣ E - x ↔ (p : ℤ) ^ m ∣ x :=
    ⟨fun h => by rw [show x = E - (E - x) by ring]; exact Int.dvd_sub hdE h, Int.dvd_sub hdE⟩
  match (inferInstance : Decidable ((p : ℤ) ^ m ∣ x)) with
  | Decidable.isTrue hx => have hEx := hiff.mpr hx; simp only [hx, hEx, ↓reduceIte]
  | Decidable.isFalse hnx => have hnEx : ¬ ((p : ℤ) ^ m ∣ E - x) := fun h => hnx (hiff.mp h); simp only [hnx, hnEx, ↓reduceIte]

/-- Branch 1: left outer block `v < k` factors as `Δ_k^L * mirroredTailCoeff p v l`. -/
theorem mirroredGram_eq_left_outer_of_gt (S : Finset ℤ) (E : ℤ) (p v k l : ℕ)
    (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) (hk : v < k) :
    mirroredGram S E p k l = maskedDelta S p k * mirroredTailCoeff p v l := by
  rw [mirroredGram_eq_jointPulse_expansion]
  rcases Nat.lt_or_ge l v with hlv | hvl
  · have hl1v : l + 1 ≤ v := Nat.succ_le_of_lt hlv; have hl1k : l + 1 ≤ k := le_trans hl1v (Nat.le_of_lt hk)
    rw [mirroredJointPulse_eq_left_of_le S E p (k + 1) (l + 1) (Nat.le_succ_of_le hl1k) (dvd_pow_of_le_val hv hl1v),
        mirroredJointPulse_eq_left_of_le S E p (k + 1) l (le_trans (Nat.le_of_lt hlv) (Nat.le_of_lt (Nat.lt_succ_of_lt hk))) (dvd_pow_of_le_val hv (Nat.le_of_lt hlv)),
        mirroredJointPulse_eq_left_of_le S E p k (l + 1) hl1k (dvd_pow_of_le_val hv hl1v),
        mirroredJointPulse_eq_left_of_le S E p k l (le_trans (Nat.le_of_lt hlv) (Nat.le_of_lt hk)) (dvd_pow_of_le_val hv (Nat.le_of_lt hlv))]
    unfold mirroredTailCoeff maskedDelta; simp only [hlv, ↓reduceIte]; ring
  · rcases eq_or_lt_of_le hvl with rfl | hvl'
    · rw [mirroredJointPulse_eq_zero_of_not_dvd S E p (k + 1) (v + 1) (not_dvd_pow_of_gt_val hv (lt_min (Nat.lt_succ_of_lt hk) (Nat.lt_succ_self v))),
          mirroredJointPulse_eq_left_of_le S E p (k + 1) v (Nat.le_of_lt (Nat.lt_succ_of_lt hk)) hv.1,
          mirroredJointPulse_eq_zero_of_not_dvd S E p k (v + 1) (not_dvd_pow_of_gt_val hv (lt_min hk (Nat.lt_succ_self v))),
          mirroredJointPulse_eq_left_of_le S E p k v (Nat.le_of_lt hk) hv.1]
      unfold mirroredTailCoeff maskedDelta; simp only [Nat.lt_irrefl v, ↓reduceIte]; ring
    · rw [mirroredJointPulse_eq_zero_of_not_dvd S E p (k + 1) (l + 1) (not_dvd_pow_of_gt_val hv (lt_min (Nat.lt_succ_of_lt hk) (Nat.lt_succ_of_lt hvl'))),
          mirroredJointPulse_eq_zero_of_not_dvd S E p (k + 1) l (not_dvd_pow_of_gt_val hv (lt_min (Nat.lt_succ_of_lt hk) hvl')),
          mirroredJointPulse_eq_zero_of_not_dvd S E p k (l + 1) (not_dvd_pow_of_gt_val hv (lt_min hk (Nat.lt_succ_of_lt hvl'))),
          mirroredJointPulse_eq_zero_of_not_dvd S E p k l (not_dvd_pow_of_gt_val hv (lt_min hk hvl'))]
      unfold mirroredTailCoeff; simp only [Nat.not_lt_of_gt hvl', Nat.ne_of_gt hvl', ↓reduceIte]; ring
/-- Branch 2: right outer block `v < l` factors as `mirroredTailCoeff p v k * Δ_l^R`. -/
theorem mirroredGram_eq_right_outer_of_gt (S : Finset ℤ) (E : ℤ) (p v k l : ℕ)
    (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) (hl : v < l) :
    mirroredGram S E p k l = mirroredTailCoeff p v k * (∑ x ∈ S, depthBand p l (E - x)) := by
  rw [mirroredGram_transpose, mirroredGram_eq_left_outer_of_gt _ E p v l k hv hl, maskedDelta_reflected, mul_comm]
/-- Branch 3: both indices strictly above `v` vanish identically. -/
theorem mirroredGram_eq_zero_of_both_gt (S : Finset ℤ) (E : ℤ) (p v k l : ℕ)
    (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) (hk : v < k) (hl : v < l) :
    mirroredGram S E p k l = 0 := by
  rw [mirroredGram_eq_left_outer_of_gt S E p v k l hv hk]; unfold mirroredTailCoeff
  simp only [Nat.not_lt_of_gt hl, Nat.ne_of_gt hl, ↓reduceIte, mul_zero]
/-- Branch 4: when `p ∤ E`, every positive-depth mirrored Gram entry vanishes. -/
theorem mirroredGram_eq_zero_of_not_dvd (S : Finset ℤ) (E : ℤ) (p k l : ℕ)
    (hnd : ¬ ((p : ℤ) ∣ E)) (hk : 1 ≤ k) (hl : 1 ≤ l) : mirroredGram S E p k l = 0 :=
  mirroredGram_eq_zero_of_both_gt S E p 0 k l
    ⟨by rw [pow_zero]; exact one_dvd E, by rw [Nat.zero_add, pow_one]; exact hnd⟩ hk hl
/-- Branch 5: exact central pivot at `k = l = v`. -/
theorem mirroredGram_central_pivot (S : Finset ℤ) (E : ℤ) (p v : ℕ)
    (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) :
    mirroredGram S E p v v = -maskedDepthCount S p v - maskedDelta S p v - ∑ x ∈ S, depthBand p v (E - x) := by
  have hband : (∑ x ∈ S, depthBand p v (E - x)) =
      (p : ℤ) * (∑ x ∈ S, depthPulse p (v + 1) (E - x)) - ∑ x ∈ S, depthPulse p v (E - x) := by
    unfold depthBand; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [mirroredGram_eq_jointPulse_expansion, hband,
      mirroredJointPulse_eq_zero_of_not_dvd S E p (v + 1) (v + 1) (not_dvd_pow_of_gt_val hv (lt_min (Nat.lt_succ_self v) (Nat.lt_succ_self v))),
      mirroredJointPulse_eq_left_of_le S E p (v + 1) v (Nat.le_succ v) hv.1,
      mirroredJointPulse_eq_right_of_lt S E p v (v + 1) (Nat.lt_succ_self v) hv.1,
      mirroredJointPulse_eq_left_of_le S E p v v le_rfl hv.1, sum_depthPulse_reflected_eq hv.1]
  unfold maskedDelta; ring
/-- Branch 6a: locked diagonal block `k < v`. -/
theorem mirroredGram_locked_diag (S : Finset ℤ) (E : ℤ) (p v k : ℕ)
    (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) (hk : k < v) :
    mirroredGram S E p k k = ((p : ℤ) - 1) * maskedDepthCount S p k + ((p : ℤ) - 2) * maskedDelta S p k := by
  have hk1v : k + 1 ≤ v := Nat.succ_le_of_lt hk; have hkv : k ≤ v := Nat.le_of_lt hk
  rw [mirroredGram_eq_jointPulse_expansion,
      mirroredJointPulse_eq_left_of_le S E p (k + 1) (k + 1) le_rfl (dvd_pow_of_le_val hv hk1v),
      mirroredJointPulse_eq_left_of_le S E p (k + 1) k (Nat.le_succ k) (dvd_pow_of_le_val hv hkv),
      mirroredJointPulse_eq_right_of_lt S E p k (k + 1) (Nat.lt_succ_self k) (dvd_pow_of_le_val hv hkv),
      mirroredJointPulse_eq_left_of_le S E p k k le_rfl (dvd_pow_of_le_val hv hkv),
      sum_depthPulse_reflected_eq (dvd_pow_of_le_val hv hk1v)]
  unfold maskedDelta; ring
/-- Branch 6b: locked off-diagonal triangles (`k < l ≤ v` and `l < k ≤ v`). -/
theorem mirroredGram_locked_offdiag (S : Finset ℤ) (E : ℤ) (p v k l : ℕ)
    (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) :
    (k < l → l ≤ v → mirroredGram S E p k l = ((p : ℤ) - 1) * ∑ x ∈ S, depthBand p l (E - x)) ∧
    (l < k → k ≤ v → mirroredGram S E p k l = ((p : ℤ) - 1) * maskedDelta S p k) := by
  have hlow : ∀ (T : Finset ℤ) (a b : ℕ), b < a → a ≤ v →
      mirroredGram T E p a b = ((p : ℤ) - 1) * maskedDelta T p a := fun T a b hba hav => by
    have hb1a : b + 1 ≤ a := Nat.succ_le_of_lt hba
    rw [mirroredGram_eq_jointPulse_expansion,
        mirroredJointPulse_eq_left_of_le T E p (a + 1) (b + 1) (Nat.le_succ_of_le hb1a) (dvd_pow_of_le_val hv (le_trans hb1a hav)),
        mirroredJointPulse_eq_left_of_le T E p (a + 1) b (Nat.le_succ_of_le (Nat.le_of_lt hba)) (dvd_pow_of_le_val hv (le_trans (Nat.le_of_lt hba) hav)),
        mirroredJointPulse_eq_left_of_le T E p a (b + 1) hb1a (dvd_pow_of_le_val hv (le_trans hb1a hav)),
        mirroredJointPulse_eq_left_of_le T E p a b (Nat.le_of_lt hba) (dvd_pow_of_le_val hv (le_trans (Nat.le_of_lt hba) hav))]
    unfold maskedDelta; ring
  exact ⟨fun hkl hlv => by rw [mirroredGram_transpose, hlow _ l k hkl hlv, maskedDelta_reflected], hlow S k l⟩

/-- Constructive rank-`≤ v + 2` row-span witness: every row of `mirroredGram` lies in the `ℤ`-span
    of rows `0..v` together with `mirroredTailCoeff p v`. -/
theorem mirroredGram_row_span_le_v_add_two (S : Finset ℤ) (E : ℤ) (p v k : ℕ)
    (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) :
    ∃ (c : ℕ → ℤ) (ct : ℤ), ∀ l : ℕ,
      mirroredGram S E p k l =
        (∑ r ∈ Finset.range (v + 1), c r * mirroredGram S E p r l) + ct * mirroredTailCoeff p v l := by
  rcases Nat.lt_or_ge v k with hvk | hkv
  · exact ⟨fun _ => 0, maskedDelta S p k, fun l => by
      simp only [zero_mul, Finset.sum_const_zero, zero_add]; exact mirroredGram_eq_left_outer_of_gt S E p v k l hv hvk⟩
  · refine ⟨fun r => if r = k then 1 else 0, 0, fun l => ?_⟩
    rw [zero_mul, add_zero, Finset.sum_eq_single k]
    · simp only [↓reduceIte, one_mul]
    · intro _ _ hne; simp only [hne, ↓reduceIte, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hkv)))

private theorem bilinear_sum_swap (S : Finset ℤ) (K : ℕ) (f g : ℕ → ℤ → ℤ) (u v : ℕ → ℤ) :
    (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (∑ x ∈ S, f k x * g l x) * u k * v l) =
      ∑ x ∈ S, (∑ k ∈ Finset.range K, u k * f k x) * (∑ l ∈ Finset.range K, v l * g l x) := by
  have hterm : ∀ x : ℤ, (∑ k ∈ Finset.range K, u k * f k x) * (∑ l ∈ Finset.range K, v l * g l x) =
      ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (f k x * g l x) * u k * v l := fun x => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  calc _ = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, ∑ x ∈ S, (f k x * g l x) * u k * v l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ k ∈ Finset.range K, ∑ x ∈ S, ∑ l ∈ Finset.range K, (f k x * g l x) * u k * v l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x ∈ S, ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (f k x * g l x) * u k * v l := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => (hterm x).symm

/-- `LS-T05`: Joint block Gram matrix `[[A, M], [Mᵀ, B]]` is an exact sum of squares, hence PSD. -/
theorem mirrored_joint_block_gram_psd (S : Finset ℤ) (E : ℤ) (p K : ℕ) (u v : ℕ → ℤ) :
    let A : ℕ → ℕ → ℤ := fun k l => ∑ x ∈ S, depthBand p k x * depthBand p l x
    let B : ℕ → ℕ → ℤ := fun k l => ∑ x ∈ S, depthBand p k (E - x) * depthBand p l (E - x)
    ((∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, A k l * u k * u l) +
      2 * (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, mirroredGram S E p k l * u k * v l) +
      (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, B k l * v k * v l) =
      ∑ x ∈ S, ((∑ k ∈ Finset.range K, u k * depthBand p k x) +
        (∑ l ∈ Finset.range K, v l * depthBand p l (E - x))) ^ 2) ∧
    0 ≤ (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, A k l * u k * u l) +
      2 * (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, mirroredGram S E p k l * u k * v l) +
      (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, B k l * v k * v l) := by
  dsimp only
  have heq : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (∑ x ∈ S, depthBand p k x * depthBand p l x) * u k * u l) +
      2 * (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, mirroredGram S E p k l * u k * v l) +
      (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (∑ x ∈ S, depthBand p k (E - x) * depthBand p l (E - x)) * v k * v l) =
      ∑ x ∈ S, ((∑ k ∈ Finset.range K, u k * depthBand p k x) +
        (∑ l ∈ Finset.range K, v l * depthBand p l (E - x))) ^ 2 := by
    unfold mirroredGram
    rw [bilinear_sum_swap S K (depthBand p) (depthBand p) u u,
        bilinear_sum_swap S K (depthBand p) (fun l x => depthBand p l (E - x)) u v,
        bilinear_sum_swap S K (fun k x => depthBand p k (E - x)) (fun l x => depthBand p l (E - x)) v v,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact ⟨heq, heq ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

/-- On reflection-closed carriers `E - S = S`, both `A + M` and `A - M` are PSD quadratic forms. -/
theorem mirrored_reflection_closed_sum_diff_psd (S : Finset ℤ) (E : ℤ) (p K : ℕ)
    (hRefl : S.image (fun x => E - x) = S) (u : ℕ → ℤ) :
    let A : ℕ → ℕ → ℤ := fun k l => ∑ x ∈ S, depthBand p k x * depthBand p l x
    0 ≤ (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (A k l + mirroredGram S E p k l) * u k * u l) ∧
    0 ≤ (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (A k l - mirroredGram S E p k l) * u k * u l) := by
  dsimp only
  have hBA : ∀ k l : ℕ, (∑ x ∈ S, depthBand p k (E - x) * depthBand p l (E - x)) =
      ∑ x ∈ S, depthBand p k x * depthBand p l x := fun k l => by
    rw [← Finset.sum_image (f := fun y : ℤ => depthBand p k y * depthBand p l y) (g := fun x : ℤ => E - x)
      (fun _ _ _ _ h => reflect_inj E h), hRefl]
  set QA := ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (∑ x ∈ S, depthBand p k x * depthBand p l x) * u k * u l
  set QM := ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, mirroredGram S E p k l * u k * u l
  have hpos := (mirrored_joint_block_gram_psd S E p K u u).2
  have hneg := (mirrored_joint_block_gram_psd S E p K u (fun l => -u l)).2; dsimp only at hpos hneg
  have hB1 : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (∑ x ∈ S, depthBand p k (E - x) * depthBand p l (E - x)) * u k * u l) = QA :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hBA k l]
  have hB2 : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (∑ x ∈ S, depthBand p k (E - x) * depthBand p l (E - x)) * (-u k) * (-u l)) = QA :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hBA k l]; ring
  have hM2 : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, mirroredGram S E p k l * u k * (-u l)) = -QM := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, ((∑ x ∈ S, depthBand p k x * depthBand p l x) + mirroredGram S E p k l) * u k * u l) = QA + QM := by
    simp_rw [show ∀ k l, ((∑ x ∈ S, depthBand p k x * depthBand p l x) + mirroredGram S E p k l) * u k * u l =
      (∑ x ∈ S, depthBand p k x * depthBand p l x) * u k * u l + mirroredGram S E p k l * u k * u l from fun _ _ => by ring, Finset.sum_add_distrib]; rfl
  have hdiff : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, ((∑ x ∈ S, depthBand p k x * depthBand p l x) - mirroredGram S E p k l) * u k * u l) = QA - QM := by
    simp_rw [show ∀ k l, ((∑ x ∈ S, depthBand p k x * depthBand p l x) - mirroredGram S E p k l) * u k * u l =
      (∑ x ∈ S, depthBand p k x * depthBand p l x) * u k * u l - mirroredGram S E p k l * u k * u l from fun _ _ => by ring, Finset.sum_sub_distrib]; rfl
  rw [hB1] at hpos; rw [hB2, hM2] at hneg
  change 0 ≤ QA + 2 * QM + QA at hpos; change 0 ≤ QA + 2 * (-QM) + QA at hneg
  rw [hsum, hdiff]
  exact ⟨le_of_mul_le_mul_left (by rw [mul_zero, show 2 * (QA + QM) = QA + 2 * QM + QA by ring]; exact hpos) (by norm_num : (0 : ℤ) < 2),
         le_of_mul_le_mul_left (by rw [mul_zero, show 2 * (QA - QM) = QA + 2 * (-QM) + QA by ring]; exact hneg) (by norm_num : (0 : ℤ) < 2)⟩

/-- `LS-G16` explicit negative controls at `E = 6, p = 2`: `mirroredGram` alone is indefinite on `{2, 4}`
    (`det = -1`) and nonsymmetric on `{2}` (`(1, 2) = 1 ≠ 0 = (2, 1)`). -/
theorem ls_g16_mirroredGram_indefinite_and_nonsymmetric_controls :
    (mirroredGram ({2, 4} : Finset ℤ) 6 2 1 1 = -2 ∧ mirroredGram ({2, 4} : Finset ℤ) 6 2 1 2 = 1 ∧
     mirroredGram ({2, 4} : Finset ℤ) 6 2 2 1 = 1 ∧ mirroredGram ({2, 4} : Finset ℤ) 6 2 2 2 = 0 ∧
     mirroredGram ({2, 4} : Finset ℤ) 6 2 1 1 * mirroredGram ({2, 4} : Finset ℤ) 6 2 2 2 -
       mirroredGram ({2, 4} : Finset ℤ) 6 2 1 2 * mirroredGram ({2, 4} : Finset ℤ) 6 2 2 1 = -1) ∧
    (mirroredGram ({2} : Finset ℤ) 6 2 1 1 = -1 ∧ mirroredGram ({2} : Finset ℤ) 6 2 1 2 = 1 ∧
     mirroredGram ({2} : Finset ℤ) 6 2 2 1 = 0 ∧ mirroredGram ({2} : Finset ℤ) 6 2 1 2 ≠ mirroredGram ({2} : Finset ℤ) 6 2 2 1) := by
  have hb12 : depthBand 2 1 2 = -1 := by unfold depthBand depthPulse; norm_num
  have hb14 : depthBand 2 1 4 = 1 := by unfold depthBand depthPulse; norm_num
  have hb22 : depthBand 2 2 2 = 0 := by unfold depthBand depthPulse; norm_num
  have hb24 : depthBand 2 2 4 = -1 := by unfold depthBand depthPulse; norm_num
  have hne : (2 : ℤ) ≠ 4 := (by norm_num)
  have h62 : (6 : ℤ) - 2 = 4 := (by norm_num)
  have h64 : (6 : ℤ) - 4 = 2 := (by norm_num)
  have h11 : mirroredGram ({2, 4} : Finset ℤ) 6 2 1 1 = -2 := by unfold mirroredGram; rw [Finset.sum_pair hne, h62, h64, hb12, hb14]; norm_num
  have h12 : mirroredGram ({2, 4} : Finset ℤ) 6 2 1 2 = 1 := by unfold mirroredGram; rw [Finset.sum_pair hne, h62, h64, hb12, hb14, hb22, hb24]; norm_num
  have h21 : mirroredGram ({2, 4} : Finset ℤ) 6 2 2 1 = 1 := by unfold mirroredGram; rw [Finset.sum_pair hne, h62, h64, hb12, hb14, hb22, hb24]; norm_num
  have h22 : mirroredGram ({2, 4} : Finset ℤ) 6 2 2 2 = 0 := by unfold mirroredGram; rw [Finset.sum_pair hne, h62, h64, hb22, hb24]; norm_num
  have hs11 : mirroredGram ({2} : Finset ℤ) 6 2 1 1 = -1 := by unfold mirroredGram; rw [Finset.sum_singleton, h62, hb12, hb14]; norm_num
  have hs12 : mirroredGram ({2} : Finset ℤ) 6 2 1 2 = 1 := by unfold mirroredGram; rw [Finset.sum_singleton, h62, hb12, hb24]; norm_num
  have hs21 : mirroredGram ({2} : Finset ℤ) 6 2 2 1 = 0 := by unfold mirroredGram; rw [Finset.sum_singleton, h62, hb22, hb14]; norm_num
  exact ⟨⟨h11, h12, h21, h22, by rw [h11, h12, h21, h22]; norm_num⟩, ⟨hs11, hs12, hs21, by rw [hs12, hs21]; norm_num⟩⟩

/-! ## Section 2: Cofactor Square-Horizon First-Owner Contraction -/
theorem cofactor_product_filter (p q u U : ℕ) (hu : q * u ≤ U) (hp : p ∣ u) (hpos : 0 < u) : p * q ≤ U := by
  calc p * q = q * p := Nat.mul_comm _ _
    _ ≤ q * u := Nat.mul_le_mul_left q (Nat.le_of_dvd hpos hp)
    _ ≤ U := hu
theorem cofactor_square_filter (p q u U : ℕ) (hu : q * u ≤ U) (hp : p * p ≤ u) : q * (p * p) ≤ U :=
  (Nat.mul_le_mul_left q hp).trans hu
/-- Constructive iff producer contracting first-owner divisibility on `q * u ≤ U` (`q ≤ u`)
    to the cofactor square horizon `p ≤ min (q - 1) (Nat.sqrt (U / q))`. -/
theorem cofactor_square_horizon_first_owner_iff {q u U : ℕ}
    (hq : q.Prime) (hqu : q ≤ u) (huU : q * u ≤ U) :
    (∃ p : ℕ, p.Prime ∧ p < q ∧ p ∣ q * u) ↔
    (∃ p : ℕ, p.Prime ∧ p ≤ min (q - 1) (Nat.sqrt (U / q)) ∧ p ∣ u) := by
  constructor
  · rintro ⟨p₀, hp₀, hp₀q, hp₀qu⟩
    have hp₀u : p₀ ∣ u := (hp₀.dvd_mul.mp hp₀qu).elim
      (fun h => False.elim (Nat.ne_of_lt hp₀q ((Nat.prime_dvd_prime_iff_eq hp₀ hq).mp h))) id
    have hu2 : 2 ≤ u := le_trans hq.two_le hqu
    have hnu : ¬ u.Prime := fun hupr => (hupr.eq_one_or_self_of_dvd p₀ hp₀u).elim hp₀.ne_one
      (fun h => Nat.ne_of_lt (lt_of_lt_of_le hp₀q hqu) h)
    set p := u.minFac
    have hp : p.Prime := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hu2))
    have hp_le_q1 : p ≤ q - 1 := Nat.le_sub_one_of_lt (lt_of_le_of_lt (Nat.minFac_le_of_dvd hp₀.two_le hp₀u) hp₀q)
    have hp_sq : p * p ≤ u := by have h := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hu2) hnu; rwa [pow_two] at h
    have hu_div : u ≤ U / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by rw [Nat.mul_comm]; exact huU)
    exact ⟨p, hp, le_min hp_le_q1 (Nat.le_sqrt.mpr (le_trans hp_sq hu_div)), Nat.minFac_dvd u⟩
  · rintro ⟨p, hp, hple, hpu⟩
    exact ⟨p, hp, Nat.lt_of_le_pred hq.pos (le_trans hple (min_le_left _ _)), dvd_mul_of_dvd_right hpu q⟩

/-! ## Section 3: 2D Asymmetric Prefix Surface, Rectangle Credit & Blueprint 3 Prefix Credit -/
def prefixSurface {α : Type} [DecidableEq α] (S0 : Finset α) (L U : ℕ → Finset α) (cL cU : ℕ) : ℕ :=
  (S0 \ (L cL ∪ U cU)).card
private theorem sdiff_union_sdiff_eq {α : Type} [DecidableEq α] (S0 La Lb Uc : Finset α) :
    (S0 \ (La ∪ Uc)) \ (S0 \ (Lb ∪ Uc)) = (S0 ∩ (Lb \ La)) \ Uc := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
  refine ⟨fun ⟨⟨hxS, hnotAU⟩, hnotR⟩ => ?_, fun ⟨⟨hxS, hxb, hxa⟩, hxc⟩ => ⟨⟨hxS, fun hu => hu.elim hxa hxc⟩, fun h => h.2 (Or.inl hxb)⟩⟩
  have hxa : x ∉ La := fun h => hnotAU (Or.inl h); have hxc : x ∉ Uc := fun h => hnotAU (Or.inr h)
  have hxb : x ∈ Lb := match (inferInstance : Decidable (x ∈ Lb)) with
    | Decidable.isTrue h => h | Decidable.isFalse h => False.elim (hnotR ⟨hxS, fun hu => hu.elim h hxc⟩)
  exact ⟨⟨hxS, hxb, hxa⟩, hxc⟩
private theorem sdiff_sdiff_eq_inter_sdiff {α : Type} [DecidableEq α] (D Uc Ud : Finset α) :
    (D \ Uc) \ (D \ Ud) = D ∩ (Ud \ Uc) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]
  refine ⟨fun ⟨⟨hxD, hxc⟩, hnotD⟩ => ?_, fun ⟨hxD, hxd, hxc⟩ => ⟨⟨hxD, hxc⟩, fun h => h.2 hxd⟩⟩
  have hxd : x ∈ Ud := match (inferInstance : Decidable (x ∈ Ud)) with
    | Decidable.isTrue h => h | Decidable.isFalse h => False.elim (hnotD ⟨hxD, h⟩)
  exact ⟨hxD, hxd, hxc⟩

/-- Exact mixed-difference rectangle credit identity and nonnegativity for `prefixSurface`. -/
theorem prefixSurface_rectangle_credit_exact {α : Type} [DecidableEq α]
    (S0 : Finset α) (L U : ℕ → Finset α) {a b c d : ℕ}
    (hL : ∀ {x y : ℕ}, x ≤ y → L x ⊆ L y) (hU : ∀ {x y : ℕ}, x ≤ y → U x ⊆ U y) (hab : a ≤ b) (hcd : c ≤ d) :
    (((S0 ∩ (L b \ L a) ∩ (U d \ U c)).card : ℤ) =
      (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) -
      (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ)) ∧
    0 ≤ (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) -
      (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ) := by
  have hRsub : ∀ j : ℕ, S0 \ (L b ∪ U j) ⊆ S0 \ (L a ∪ U j) := fun j _ hx => by
    obtain ⟨hxS, hnot⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxS, fun hu => hnot (Finset.mem_union.mpr ((Finset.mem_union.mp hu).elim (fun hl => Or.inl (hL hab hl)) Or.inr))⟩
  have h1 : (((S0 ∩ (L b \ L a)) \ U c).card + (S0 \ (L b ∪ U c)).card : ℕ) = (S0 \ (L a ∪ U c)).card := by
    rw [← sdiff_union_sdiff_eq]; exact Finset.card_sdiff_add_card_eq_card (hRsub c)
  have h2 : (((S0 ∩ (L b \ L a)) \ U d).card + (S0 \ (L b ∪ U d)).card : ℕ) = (S0 \ (L a ∪ U d)).card := by
    rw [← sdiff_union_sdiff_eq]; exact Finset.card_sdiff_add_card_eq_card (hRsub d)
  have hDsub : (S0 ∩ (L b \ L a)) \ U d ⊆ (S0 ∩ (L b \ L a)) \ U c := fun _ hx => by
    obtain ⟨hxD, hxd⟩ := Finset.mem_sdiff.mp hx; exact Finset.mem_sdiff.mpr ⟨hxD, fun hxc => hxd (hU hcd hxc)⟩
  have h3 : ((S0 ∩ (L b \ L a) ∩ (U d \ U c)).card + ((S0 ∩ (L b \ L a)) \ U d).card : ℕ) = ((S0 ∩ (L b \ L a)) \ U c).card := by
    rw [← sdiff_sdiff_eq_inter_sdiff]; exact Finset.card_sdiff_add_card_eq_card hDsub
  have h1Z : (((S0 ∩ (L b \ L a)) \ U c).card : ℤ) + (prefixSurface S0 L U b c : ℤ) = (prefixSurface S0 L U a c : ℤ) := by unfold prefixSurface; exact_mod_cast h1
  have h2Z : (((S0 ∩ (L b \ L a)) \ U d).card : ℤ) + (prefixSurface S0 L U b d : ℤ) = (prefixSurface S0 L U a d : ℤ) := by unfold prefixSurface; exact_mod_cast h2
  have h3Z : ((S0 ∩ (L b \ L a) ∩ (U d \ U c)).card : ℤ) + (((S0 ∩ (L b \ L a)) \ U d).card : ℤ) = (((S0 ∩ (L b \ L a)) \ U c).card : ℤ) := by exact_mod_cast h3
  have heq : ((S0 ∩ (L b \ L a) ∩ (U d \ U c)).card : ℤ) = (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) - (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ) := by
    rw [← h1Z, ← h2Z, ← h3Z]; ring
  exact ⟨heq, heq ▸ Nat.cast_nonneg _⟩

/-- Outward interval lower bound for the 2D mixed-difference rectangle credit. -/
theorem prefixSurface_rectangle_interval_lower_bound {α : Type} [DecidableEq α]
    (S0 : Finset α) (L U : ℕ → Finset α) {a b c d : ℕ}
    (hL : ∀ {x y : ℕ}, x ≤ y → L x ⊆ L y) (hU : ∀ {x y : ℕ}, x ≤ y → U x ⊆ U y)
    (hab : a ≤ b) (hcd : c ≤ d) (ac_lo bc_hi ad_hi bd_lo : ℤ)
    (hac : ac_lo ≤ (prefixSurface S0 L U a c : ℤ)) (hbc : (prefixSurface S0 L U b c : ℤ) ≤ bc_hi)
    (had : (prefixSurface S0 L U a d : ℤ) ≤ ad_hi) (hbd : bd_lo ≤ (prefixSurface S0 L U b d : ℤ)) :
    max 0 (ac_lo - bc_hi - ad_hi + bd_lo) ≤ ((S0 ∩ (L b \ L a) ∩ (U d \ U c)).card : ℤ) := by
  refine max_le (Nat.cast_nonneg _) ?_
  rw [(prefixSurface_rectangle_credit_exact S0 L U hL hU hab hcd).1]
  exact add_le_add (sub_le_sub (sub_le_sub hac hbc) had) hbd

/-- Complete-lower-arm exit: once `S0 ∩ (L b \ L a) = ∅`, the mixed rectangle overlap vanishes. -/
theorem prefixSurface_complete_lower_arm_zero_overlap {α : Type} [DecidableEq α]
    (S0 : Finset α) (L U : ℕ → Finset α) {a b c d : ℕ}
    (hL : ∀ {x y : ℕ}, x ≤ y → L x ⊆ L y) (hU : ∀ {x y : ℕ}, x ≤ y → U x ⊆ U y)
    (hab : a ≤ b) (hcd : c ≤ d) (hDone : S0 ∩ (L b \ L a) = ∅) :
    S0 ∩ (L b \ L a) ∩ (U d \ U c) = ∅ ∧
    (prefixSurface S0 L U a c : ℤ) - (prefixSurface S0 L U b c : ℤ) -
      (prefixSurface S0 L U a d : ℤ) + (prefixSurface S0 L U b d : ℤ) = 0 := by
  have hempty : S0 ∩ (L b \ L a) ∩ (U d \ U c) = ∅ := by rw [hDone, Finset.empty_inter]
  exact ⟨hempty, by rw [← (prefixSurface_rectangle_credit_exact S0 L U hL hU hab hcd).1, hempty, Finset.card_empty, Nat.cast_zero]⟩

theorem prefix_interval_credit (C D Sc Sd dlo shi slo : ℤ)
    (hC : C = D - Sc + Sd) (hn : 0 ≤ C) (hd : dlo ≤ D) (hs : Sc ≤ shi) (ht : slo ≤ Sd) :
    max 0 (dlo - shi + slo) ≤ C := by
  refine max_le hn ?_; rw [hC]; exact add_le_add (sub_le_sub hd hs) ht
theorem prefix_credit_two_step (C₁ C₂ cross : ℤ) (h : 0 ≤ cross) :
    C₁ + C₂ ≤ C₁ + C₂ + cross := le_add_of_nonneg_right h
theorem prefix_credit_telescope (n : ℕ) (C X : ℕ → ℤ) (h : ∀ i ∈ Finset.range n, 0 ≤ X i) :
    (∑ i ∈ Finset.range n, C i) ≤ ∑ i ∈ Finset.range n, (C i + X i) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
  | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact add_le_add (ih fun i hi => h i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
        (le_add_of_nonneg_right (h k (Finset.mem_range.mpr (Nat.lt_succ_self k))))

/-! ## Section 4: Generalized Head-Only Anchor `A*(H, B)`, K-orial Equivalence & `minKorialLength` -/
noncomputable def maxValInRange (p B : ℕ) : ℕ := (Finset.Icc 1 B).sup (vpNat p)
private theorem vpNat_pow_eq {p k : ℕ} (hp : p.Prime) : vpNat p (p ^ k) = k :=
  (vpNat_eq_iff hp.two_le (Nat.one_le_pow k p hp.pos)).mpr
    ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (Nat.one_le_pow k p hp.pos) (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k))⟩
private theorem pow_le_iff_le_maxValInRange {p B k : ℕ} (hp : p.Prime) (hB : 1 ≤ B) :
    p ^ k ≤ B ↔ k ≤ maxValInRange p B := by
  refine ⟨fun hpk => ?_, fun hk => (Nat.lt_or_ge B (p ^ k)).elim (fun hlt => False.elim ?_) id⟩
  · have hle : vpNat p (p ^ k) ≤ maxValInRange p B :=
      Finset.le_sup (f := vpNat p) (Finset.mem_Icc.mpr ⟨Nat.one_le_pow k p hp.pos, hpk⟩)
    rwa [vpNat_pow_eq hp] at hle
  · cases k with
    | zero => rw [pow_zero] at hlt; exact Nat.not_le_of_gt hlt hB
    | succ j =>
        have hsup : maxValInRange p B ≤ j := Finset.sup_le fun r hr => by
          have hr1 := (Finset.mem_Icc.mp hr).1; have hrB := (Finset.mem_Icc.mp hr).2
          have hpr_le : p ^ vpNat p r ≤ r := Nat.le_of_dvd hr1 (vpNat_spec hp.two_le hr1).1
          exact (Nat.lt_or_ge j (vpNat p r)).elim
            (fun hgt => False.elim (Nat.not_le_of_gt (lt_of_le_of_lt (le_trans hpr_le hrB) hlt)
              (Nat.pow_le_pow_right hp.pos (Nat.succ_le_of_lt hgt)))) id
        exact Nat.not_le_of_gt (Nat.lt_succ_self j) (le_trans hk hsup)
/-- Exact power-bracketing characterization of `maxValInRange p B`. -/
theorem maxValInRange_eq_iff_pow_bracket {p B m : ℕ} (hp : p.Prime) (hB : 1 ≤ B) :
    maxValInRange p B = m ↔ p ^ m ≤ B ∧ B < p ^ (m + 1) := by
  have h1 : m ≤ maxValInRange p B ↔ p ^ m ≤ B := (pow_le_iff_le_maxValInRange hp hB).symm
  have h2 : maxValInRange p B ≤ m ↔ B < p ^ (m + 1) := by
    rw [← Nat.not_lt, ← Nat.succ_le_iff, ← pow_le_iff_le_maxValInRange hp hB, Nat.not_le]
  exact ⟨fun heq => ⟨h1.mp (le_of_eq heq.symm), h2.mp (le_of_eq heq)⟩, fun ⟨hle, hlt⟩ => le_antisymm (h2.mpr hlt) (h1.mpr hle)⟩

/-- Generalized head-only valuation-lock anchor `A*(H, B) = ∏_{p ≤ H} p^(1 + maxValInRange p B)`. -/
noncomputable def headOnlyMinAnchor (H B : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p ^ (1 + maxValInRange p B)
theorem headOnlyMinAnchor_pos (H B : ℕ) : 1 ≤ headOnlyMinAnchor H B := by
  unfold headOnlyMinAnchor
  exact Nat.succ_le_of_lt (Finset.prod_pos fun q hq => pow_pos ((Finset.mem_filter.mp hq).2 : q.Prime).pos _)
private theorem le_vpNat_of_pow_dvd' {p x k : ℕ} (hp : 2 ≤ p) (hx : 1 ≤ x) (hd : p ^ k ∣ x) : k ≤ vpNat p x :=
  (Nat.lt_or_ge (vpNat p x) k).elim
    (fun hlt => False.elim ((vpNat_spec hp hx).2 (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) hd))) id
/-- Translated valuation lock for `headOnlyMinAnchor H B` across all `p ≤ H` and `1 ≤ r ≤ B`. -/
theorem headOnlyMinAnchor_valuation_lock {H B p r t : ℕ} (hp : p.Prime) (hpH : p ≤ H)
    (hr1 : 1 ≤ r) (hrB : r ≤ B) :
    vpNat p (t * headOnlyMinAnchor H B + r) = vpNat p r ∧
    (r < t * headOnlyMinAnchor H B → vpNat p (t * headOnlyMinAnchor H B - r) = vpNat p r) := by
  have hd : p ^ (1 + maxValInRange p B) ∣ headOnlyMinAnchor H B :=
    Finset.dvd_prod_of_mem (fun q => q ^ (1 + maxValInRange q B)) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpH⟩, hp⟩)
  have hleA := le_vpNat_of_pow_dvd' hp.two_le (headOnlyMinAnchor_pos H B) hd
  have hleR : vpNat p r ≤ maxValInRange p B := Finset.le_sup (f := vpNat p) (Finset.mem_Icc.mpr ⟨hr1, hrB⟩)
  exact vpNat_translated_add_and_sub hp hr1 (lt_of_lt_of_le (Nat.lt_succ_of_le hleR) (by rw [Nat.add_comm 1 _] at hleA; exact hleA))

private theorem exists_pos_mul_add_one_dvd' {p q : ℕ} (hp : p.Prime) (hnd : ¬ (p ∣ q)) :
    ∃ t : ℕ, 1 ≤ t ∧ p ∣ t * q + 1 := by
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q p + (p : ℤ) * Nat.gcdB q p := by
    have h := Nat.gcd_eq_gcd_ab q p; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h
  have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set a : ℤ := - Nat.gcdA q p; set u : ℤ := a % (p : ℤ); have hu_nn : 0 ≤ u := Int.emod_nonneg a hpZ_ne
  have hdm : (p : ℤ) * (a / (p : ℤ)) + u = a := Int.mul_ediv_add_emod a (p : ℤ)
  set t : ℕ := u.toNat + p
  refine ⟨t, le_trans hp.one_le (Nat.le_add_left p u.toNat), Int.natCast_dvd_natCast.mp ?_⟩
  have htZ : (t : ℤ) = u + (p : ℤ) := by dsimp only [t]; rw [Nat.cast_add, Int.toNat_of_nonneg hu_nn]
  refine ⟨Nat.gcdB q p + (q : ℤ) - (a / (p : ℤ)) * (q : ℤ), ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, htZ, eq_sub_of_add_eq' hdm, hbez]; dsimp only [a]; ring
private theorem coprime_primePow_prod {p e : ℕ} (hp : p.Prime) (f : ℕ → ℕ) :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ p) → Nat.Coprime (p ^ e) (∏ q ∈ S, q ^ f q) := by
  intro S; induction S using Finset.induction_on with
  | empty => intro _; rw [Finset.prod_empty]; exact Nat.coprime_one_right _
  | @insert a s ha ih =>
      intro hS; rw [Finset.prod_insert ha]; have haS := hS a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr fun hd => haS.2 ((Nat.prime_dvd_prime_iff_eq hp haS.1).mp hd).symm
      exact ((hcop.pow_left e).pow_right (f a)).mul_right (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
private theorem prod_primePow_dvd_of_forall {f : ℕ → ℕ} {A : ℕ} :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∀ q ∈ S, q ^ f q ∣ A) → (∏ q ∈ S, q ^ f q) ∣ A := by
  intro S; induction S using Finset.induction_on with
  | empty => intro _ _; rw [Finset.prod_empty]; exact one_dvd A
  | @insert a s ha ih =>
      intro hpr hd; rw [Finset.prod_insert ha]
      have hcop := coprime_primePow_prod (hpr a (Finset.mem_insert_self a s)) (e := f a) f s
        fun q hq => ⟨hpr q (Finset.mem_insert_of_mem hq), fun heq => ha (heq ▸ hq)⟩
      exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
        (ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq)) (fun q hq => hd q (Finset.mem_insert_of_mem hq)))

/-- `LS-T06` exact divisibility minimality converse for `headOnlyMinAnchor H B` with arbitrary `H, B ≥ 1`. -/
theorem headOnlyMinAnchor_dvd_of_all_translation_lock {H B A' : ℕ}
    (hB : 1 ≤ B) (hA' : 1 ≤ A')
    (hlock : ∀ p : ℕ, p.Prime → p ≤ H → ∀ r : ℕ, 1 ≤ r → r ≤ B → ∀ t : ℕ, 1 ≤ t →
      vpNat p (t * A' + r) = vpNat p r) : headOnlyMinAnchor H B ∣ A' := by
  unfold headOnlyMinAnchor
  refine prod_primePow_dvd_of_forall _ (fun q hq => (Finset.mem_filter.mp hq).2) fun p hpMem => ?_
  obtain ⟨hIcc, hp⟩ := Finset.mem_filter.mp hpMem; have hpH : p ≤ H := (Finset.mem_Icc.mp hIcc).2
  have hlt : maxValInRange p B < vpNat p A' := by
    rcases Nat.lt_or_ge (maxValInRange p B) (vpNat p A') with hlt | hge
    · exact hlt
    · exfalso; set e := vpNat p A'
      have hpe_le_B : p ^ e ≤ B := (pow_le_iff_le_maxValInRange hp hB).mpr hge
      have hspecA : p ^ e ∣ A' ∧ ¬ (p ^ (e + 1) ∣ A') := vpNat_spec hp.two_le hA'; obtain ⟨⟨q, hq⟩, hndA⟩ := hspecA
      obtain ⟨t, ht1, htq⟩ := exists_pos_mul_add_one_dvd' hp
        (fun h => hndA (by rw [hq, pow_succ]; exact mul_dvd_mul_left (p ^ e) h))
      have hr1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
      have hEq : vpNat p (t * A' + p ^ e) = e := by rw [hlock p hp hpH (p ^ e) hr1 hpe_le_B t ht1, vpNat_pow_eq hp]
      have hd_succ : p ^ (e + 1) ∣ t * A' + p ^ e := by
        rw [hq, pow_succ, show t * (p ^ e * q) + p ^ e = p ^ e * (t * q + 1) by ring]; exact mul_dvd_mul_left (p ^ e) htq
      have hle_succ := le_vpNat_of_pow_dvd' hp.two_le (le_trans hr1 (Nat.le_add_left _ _)) hd_succ
      rw [hEq] at hle_succ; exact Nat.not_le_of_gt (Nat.lt_succ_self e) hle_succ
  exact dvd_trans (pow_dvd_pow p (by rw [Nat.add_comm]; exact Nat.succ_le_of_lt hlt)) (vpNat_spec hp.two_le hA').1

/-- When `B ≤ H`, `headOnlyMinAnchor H B` coincides identically with `#167`'s `minimalLockAnchor H B`. -/
theorem headOnlyMinAnchor_eq_minimalLockAnchor_of_le {H B : ℕ} (hB : 1 ≤ B) (hBH : B ≤ H) :
    headOnlyMinAnchor H B = minimalLockAnchor H B := by
  have hminPos : 1 ≤ minimalLockAnchor H B := Nat.mul_pos
    (Nat.succ_le_of_lt (Finset.prod_pos fun q hq => ((Finset.mem_filter.mp hq).2 : q.Prime).pos))
    (by rw [(lcmRange_eq_lcmAnchorNat B).1]; exact lcmAnchorNat_pos B)
  exact Nat.dvd_antisymm
    (headOnlyMinAnchor_dvd_of_all_translation_lock hB hminPos fun _ hp hpH _ hr1 hrB _ _ => (minimalLockAnchor_valuation_lock hp hpH hr1 hrB).1)
    (minimalLockAnchor_dvd_of_all_translation_lock hB hBH (headOnlyMinAnchor_pos H B) fun _ hp hpH _ hr1 hrB _ _ => (headOnlyMinAnchor_valuation_lock hp hpH hr1 hrB).1)

private theorem korialProd_one_eq_factorial : ∀ L : ℕ, korialProd 1 L = Nat.factorial L
  | 0 => by simp [korialProd]
  | L + 1 => by
      unfold korialProd
      rw [Finset.prod_range_succ, ← korialProd, korialProd_one_eq_factorial L, Nat.factorial_succ, Nat.add_comm 1 L, Nat.mul_comm]
/-- Uniform K-orial divisibility by `headOnlyMinAnchor H B` is equivalent to divisibility of `L!`. -/
theorem headOnlyMinAnchor_dvd_all_korial_iff (H B L : ℕ) :
    (∀ a : ℕ, 1 ≤ a → headOnlyMinAnchor H B ∣ korialProd a L) ↔ headOnlyMinAnchor H B ∣ Nat.factorial L :=
  ⟨fun h => by rw [← korialProd_one_eq_factorial L]; exact h 1 le_rfl,
   fun h a _ => dvd_trans h (factorial_dvd_korialProd a L)⟩

/-- Constructive fuel-bounded search for the least `k` with `A ∣ k!`, powering `minKorialLength H B`. -/
def findMinFactDvd (A : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if A ∣ Nat.factorial k then k else findMinFactDvd A fuel (k + 1)
noncomputable def minKorialLength (H B : ℕ) : ℕ :=
  findMinFactDvd (headOnlyMinAnchor H B) (headOnlyMinAnchor H B) 0
private theorem findMinFactDvd_spec (A : ℕ) :
    ∀ fuel k : ℕ, A ∣ Nat.factorial (k + fuel) → (∀ j < k, ¬ (A ∣ Nat.factorial j)) →
      A ∣ Nat.factorial (findMinFactDvd A fuel k) ∧ ∀ j < findMinFactDvd A fuel k, ¬ (A ∣ Nat.factorial j)
  | 0, k, hbound, hprev => by simpa [findMinFactDvd] using ⟨hbound, hprev⟩
  | fuel + 1, k, hbound, hprev => by
      simp only [findMinFactDvd]
      match (inferInstance : Decidable (A ∣ Nat.factorial k)) with
      | Decidable.isTrue hd =>
          have hite : (if A ∣ Nat.factorial k then k else findMinFactDvd A fuel (k + 1)) = k := by
            simp only [hd, ↓reduceIte]
          rw [hite]; exact ⟨hd, hprev⟩
      | Decidable.isFalse hnd =>
          have hite : (if A ∣ Nat.factorial k then k else findMinFactDvd A fuel (k + 1)) = findMinFactDvd A fuel (k + 1) := by
            simp only [hnd, ↓reduceIte]
          rw [hite]
          refine findMinFactDvd_spec A fuel (k + 1) (by rw [show k + 1 + fuel = k + (fuel + 1) by ring]; exact hbound) fun j hj => ?_
          exact (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim (fun heq => heq ▸ hnd) (hprev j)
/-- Exact threshold specification for `minKorialLength H B`. -/
theorem minKorialLength_spec (H B L : ℕ) :
    (∀ a : ℕ, 1 ≤ a → headOnlyMinAnchor H B ∣ korialProd a L) ↔ minKorialLength H B ≤ L := by
  rw [headOnlyMinAnchor_dvd_all_korial_iff]
  have hbound : headOnlyMinAnchor H B ∣ Nat.factorial (0 + headOnlyMinAnchor H B) := by
    rw [Nat.zero_add]; exact Nat.dvd_factorial (headOnlyMinAnchor_pos H B) le_rfl
  obtain ⟨hd, hmin⟩ := findMinFactDvd_spec (headOnlyMinAnchor H B) (headOnlyMinAnchor H B) 0 hbound fun _ hj => False.elim (Nat.not_lt_zero _ hj)
  change headOnlyMinAnchor H B ∣ Nat.factorial L ↔ findMinFactDvd (headOnlyMinAnchor H B) (headOnlyMinAnchor H B) 0 ≤ L
  exact ⟨fun hL => (Nat.lt_or_ge L _).elim (fun hlt => False.elim (hmin L hlt hL)) id, fun hle => dvd_trans hd (Nat.factorial_dvd_factorial hle)⟩

/-- Explicit `(H, B) = (2, 3)` separation between `headOnlyMinAnchor 2 3 = 4` and `minimalLockAnchor 2 3 = 12`. -/
theorem headOnlyMinAnchor_two_three_separation :
    headOnlyMinAnchor 2 3 = 4 ∧ minimalLockAnchor 2 3 = 12 ∧ minKorialLength 2 3 = 4 ∧ ¬ (12 ∣ 4) := by
  have hfilt : (Finset.Icc 1 2).filter Nat.Prime = ({2} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, hp2⟩, hp⟩ => le_antisymm hp2 hp.two_le, fun heq => by subst heq; exact ⟨⟨by norm_num, by norm_num⟩, Nat.prime_two⟩⟩
  have hmax : maxValInRange 2 3 = 1 :=
    (maxValInRange_eq_iff_pow_bracket Nat.prime_two (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hhead : headOnlyMinAnchor 2 3 = 4 := by unfold headOnlyMinAnchor; rw [hfilt, Finset.prod_singleton, hmax]; norm_num
  have hlcm : lcmRange 3 = 6 := by
    have hIcc3 : Finset.Icc 1 3 = insert 3 (insert 2 (insert 1 (∅ : Finset ℕ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.notMem_empty, or_false]
      refine ⟨fun ⟨h1, h3⟩ => (eq_or_lt_of_le h1).elim (fun e => Or.inr (Or.inr e.symm)) fun hg1 =>
        (eq_or_lt_of_le (Nat.succ_le_of_lt hg1)).elim (fun e => Or.inr (Or.inl e.symm)) fun hg2 =>
          Or.inl (le_antisymm h3 (Nat.succ_le_of_lt hg2)), ?_⟩
      rintro (rfl | rfl | rfl) <;> exact ⟨by norm_num, by norm_num⟩
    unfold lcmRange; rw [hIcc3, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_empty]; rfl
  have hminL : minimalLockAnchor 2 3 = 12 := by unfold minimalLockAnchor primorialProd; rw [hfilt, Finset.prod_singleton, hlcm]
  have hkor : minKorialLength 2 3 = 4 := by unfold minKorialLength; rw [hhead]; rfl
  exact ⟨hhead, hminL, hkor, Nat.not_dvd_of_pos_of_lt (by norm_num) (by norm_num)⟩

end
end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
