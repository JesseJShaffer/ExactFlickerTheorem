import TwinPrimes.Research.TwinGrowthAndResonanceLocks.UnconditionalMergeSuperadditivityGrowth
import TwinPrimes.Research.OneStepCRT.OldMeanFourChannelIdentity
import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
import TwinPrimes.Research.TwinGrowthAndResonanceLocks.Ch0BulkAndCh1ThreeGapIdentity
import TwinPrimes.Research.TwinGrowthAndResonanceLocks.Lifted163Ch2Ch3ResonanceLocks
import TwinPrimes.Research.OneStepCRT.Lifted163ChannelMultiplicity
import Topologies.CoordinateGridTopology
import TwinPrimes.Research.InductiveFq.ThreeZoneAbelSplit
import TwinPrimes.Research.OneStepCRT.GammaNatOneStepAndZoneSDecay
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import TwinPrimes.Research.TwinZeroTailAndTwoMergeLocks.ZeroTailFourChannelBypass
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.TwinZeroTailAndTwoMergeLocks
noncomputable section
open Finset TwinWakeAndBitmapRuns TwinOneStepFourChannelCRT TwinGrowthAndResonanceLocks
open Topologies.CoordinateGridTopology LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

variable {X Y : GapCycle} {l β : ℚ} {p : ℕ}

variable {W : ℕ}

/-- Read the phase at the left site. The three consecutive centers
are at offsets 0, x, x+y. This avoids truncated subtraction at the seam. -/
def twoRows (p x y : ℕ) := struck 1 p x \ (struck 1 p 0 ∪ struck 1 p (x+y))
def bothRows (p x y : ℕ) := (struck 1 p 0 ∩ struck 1 p (x+y)) \ struck 1 p x
def twoMergeMult (p x y : ℕ) := (twoRows p x y).card
def ch2Mult (p x y : ℕ) := (bothRows p x y).card

theorem pair_multiplicities_le_two (hp : p.Prime) (h5 : 5 ≤ p) (x y : ℕ) :
    twoMergeMult p x y ≤ 2 ∧ ch2Mult p x y ≤ 2 := by
  have h := two_strikes hp h5 (Nat.coprime_one_left p)
  exact ⟨(card_le_card sdiff_subset).trans (h x).le,
    (card_le_card (sdiff_subset.trans inter_subset_left)).trans (h 0).le⟩

def orbitCopies (W p k : ℕ) (s : Finset ℕ) :=
  (range p).filter fun j => (k+W*j)%p ∈ s

theorem orbit_count (hp : p.Prime) (hc : W.Coprime p) (k : ℕ)
    {s : Finset ℕ} (hs : s ⊆ range p) : (orbitCopies W p k s).card = s.card := by
  let f := fun j => (k+W*j)%p
  have hi : Set.InjOn f ↑(range p) := by
    intro a ha b hb he
    have h : k+W*a ≡ k+W*b [MOD p] := he
    exact ((Nat.ModEq.add_left_cancel' k h).cancel_left_of_coprime hc.symm).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have full : (range p).image f = range p :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ => mem_range.mpr
      (Nat.mod_lt _ hp.pos)) (card_image_of_injOn hi).ge
  have inj : Set.InjOn f ↑(orbitCopies W p k s) := hi.mono (fun _ h => (mem_filter.mp h).1)
  rw [← card_image_of_injOn inj]
  change (((range p).filter fun j => f j ∈ s).image f).card = _
  rw [← filter_image (p := fun a => a ∈ s),full]
  congr 1
  ext a
  exact mem_filter.trans (and_iff_right_of_imp fun h => hs h)

/-- The one-based left site and each unwrapped displacement use the same copy. -/
theorem orbit_grid_strike (hw : 0 < W) (hp : p.Prime) (k : GridCoord W)
    {j : ℕ} (hj : j < p) (d : ℕ) :
    let t := k.r_slot + 1
    let a := t + W*j - 1
    (toGridCoord W hw a).t_wave = j ∧ a % (p*W) = k.r_slot + W*j ∧
      ((t+W*j)%p ∈ struck 1 p d ↔ j ∈ struck W p (t+d)) := by
  have hk : k.r_slot + 1 ∈ Ioc 0 W := mem_Ioc.mpr ⟨Nat.succ_pos _,k.h_slot_lt⟩
  dsimp only
  have gr := lift_grid hw hk hj
  refine ⟨gr.1,?_,?_⟩
  · rw [lifted_remainder_eq _ W p hw hp.pos]
    simpa only [lifted_remainder_eq _ W p hw hp.pos,Nat.add_sub_cancel] using gr.2.2.2
  · simp only [struck,mem_filter,mem_range,Nat.mod_lt _ hp.pos,hj,true_and,one_mul,
      Nat.add_mod_mod,show d+(k.r_slot+1+W*j) = k.r_slot+1+d+W*j by ring]

abbrev PairIndex := (_i : ℕ) × ℕ
def pairBoard (X : GapCycle) (p : ℕ) (start : ℕ → GridCoord W)
    (mask : ℕ → ℕ → ℕ → Finset ℕ) : Finset PairIndex :=
  (range X.count).sigma fun i => orbitCopies W p ((start i).r_slot+1)
    (mask p (widthAt X i) (widthAt X (i+1)))

def erased (start : ℕ → GridCoord W) (p : ℕ) (v : PairIndex) (d : ℕ) :=
  v.2 ∈ struck W p ((start v.1).r_slot+1+d)

/-- A bare partition forgets strike placement. Register the child gaps starting
at the retained left site and ending at the retained middle site, respectively.
These conditions concern incidence and lengths only, independently of tilt. -/
structure PairPlacement (M : MergePartition X Y p) (W : ℕ) where
  hw : 0 < W
  start : ℕ → GridCoord W
  left : PairIndex → ℕ
  mid : PairIndex → ℕ
  inject : Set.InjOn left ↑(pairBoard X p start (fun t _ _ => range t \ struck 1 t 0))
  walk : ∀ v ∈ pairBoard X p start (fun t _ _ => range t \ struck 1 t 0),
    left v < Y.count ∧ M.cut (left v) % X.count = v.1 ∧
    (1 < M.len (left v) ↔ erased start p v (widthAt X v.1)) ∧
    (1 < M.len (left v) → (2 < M.len (left v) ↔
      erased start p v (widthAt X v.1 + widthAt X (v.1+1))))
  center : Set.InjOn mid ↑(pairBoard X p start (fun t x _ => range t \ struck 1 t x))
  cover : (pairBoard X p start (fun t x _ => range t \ struck 1 t x)).image mid = range Y.count
  neighbors : ∀ v ∈ pairBoard X p start (fun t x _ => range t \ struck 1 t x),
    (1 < M.len (mid v % Y.count) ↔ erased start p v 0) ∧
    (1 < M.len ((mid v+1) % Y.count) ↔ erased start p v
      (widthAt X v.1 + widthAt X (v.1+1)))

theorem two_starts_live (hp : p.Prime) (s : ℕ → GridCoord W) :
    pairBoard X p s twoRows ⊆ pairBoard X p s (fun t _ _ => range t \ struck 1 t 0) := by
  intro v hv
  obtain ⟨hi,hj⟩ := mem_sigma.mp hv
  obtain ⟨hr,hs⟩ := mem_filter.mp hj
  exact mem_sigma.mpr ⟨hi,mem_filter.mpr ⟨hr,mem_sdiff.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),fun h => (mem_sdiff.mp hs).2 (mem_union_left _ h)⟩⟩⟩

theorem PairPlacement.placed {M : MergePartition X Y p} (P : PairPlacement M W)
    (hp : p.Prime) (v : PairIndex) (hv : v ∈ pairBoard X p P.start twoRows) :
    P.left v < Y.count ∧ M.cut (P.left v) % X.count = v.1 ∧ M.len (P.left v) = 2 := by
  obtain ⟨hi,hcut,h1,h2⟩ := P.walk v (two_starts_live hp _ hv)
  obtain ⟨hj,hs⟩ := mem_filter.mp (mem_sigma.mp hv).2
  obtain ⟨hit,clear⟩ := mem_sdiff.mp hs
  have shift := fun d => (orbit_grid_strike P.hw hp (P.start v.1) (mem_range.mp hj) d).2.2
  have low := h1.mpr ((shift _).mp hit)
  have high : ¬ 2 < M.len (P.left v) := fun h =>
    clear (mem_union_right _ ((shift _).mpr ((h2 low).mp h)))
  exact ⟨hi,hcut,le_antisymm (not_lt.mp high) low⟩

theorem ch2_card_eq_sum_ch2Mult (hp : p.Prime) (hc : W.Coprime p)
    (M : MergePartition X Y p) (P : PairPlacement M W) :
    (channelSet Y (mergeChannel M) 2).card =
      ∑ i ∈ range X.count, ch2Mult p (widthAt X i) (widthAt X (i+1)) := by
  let live := pairBoard X p P.start (fun t x _ => range t \ struck 1 t x)
  let both := pairBoard X p P.start bothRows
  have sub : both ⊆ live := by
    intro v hv
    obtain ⟨hi,hj⟩ := mem_sigma.mp hv
    obtain ⟨hj',hs⟩ := mem_filter.mp hj
    exact mem_sigma.mpr ⟨hi,mem_filter.mpr ⟨hj',mem_sdiff.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),(mem_sdiff.mp hs).2⟩⟩⟩
  have lock (i : ℕ) : mergeChannel M i = 2 ↔
      1 < M.len (i % Y.count) ∧ 1 < M.len ((i+1) % Y.count) := by
    generalize h : M.len (i % Y.count) = a
    generalize g : M.len ((i+1) % Y.count) = b
    rw [mergeChannel,h,g,← Nat.sub_pos_iff_lt (n := a) (m := 1),← Nat.sub_pos_iff_lt (n := b) (m := 1)]
    rcases merge_class_exact (a-1) (b-1) with ⟨e,h₁,h₂⟩|⟨e,h₁⟩|⟨e,h₁,h₂⟩|⟨e,_,h₁⟩
    · rw [e,h₁]; norm_num
    · rw [e]
      exact iff_of_false (by norm_num) (fun h => by linarith [h.1,h.2])
    · simp [e,h₁,h₂]
    · rcases h₁ with h₁|h₁ <;> rw [e,h₁] <;> norm_num
  have he : live.filter (fun v => mergeChannel M (P.mid v) = 2) = both := by
    ext v
    rw [mem_filter,lock]
    have eqv (h : v ∈ live) : (1 < M.len (P.mid v % Y.count) ∧
        1 < M.len ((P.mid v+1) % Y.count)) ↔ v ∈ both := by
      obtain ⟨hi,hj⟩ := mem_sigma.mp h
      obtain ⟨hr,hm⟩ := mem_filter.mp hj
      have shift := fun d => (orbit_grid_strike P.hw hp (P.start v.1) (mem_range.mp hr) d).2.2
      rw [(P.neighbors v h).1,(P.neighbors v h).2]
      exact ⟨fun ⟨a,b⟩ => mem_sigma.mpr ⟨hi,mem_filter.mpr ⟨hr,mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨(shift _).mpr a,(shift _).mpr b⟩,(mem_sdiff.mp hm).2⟩⟩⟩,
        fun hb => by
          have e := mem_inter.mp (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp hb).2).2).1
          exact ⟨(shift _).mp e.1,(shift _).mp e.2⟩⟩
    exact ⟨fun ⟨h,h'⟩ => (eqv h).mp h',fun h => ⟨sub h,(eqv (sub h)).mpr h⟩⟩
  unfold channelSet
  rw [← P.cover,filter_image,he,card_image_of_injOn (P.center.mono sub)]
  unfold both pairBoard
  rw [card_sigma]
  refine sum_congr rfl fun i _ => orbit_count hp hc _ ?_
  exact sdiff_subset.trans (inter_subset_left.trans (filter_subset _ _))

def pairSurplus (X : GapCycle) (l : ℚ) (i : ℕ) : ℚ :=
  widthGain X l (widthAt X i + widthAt X (i+1)) -
    widthGain X l (widthAt X i) - widthGain X l (widthAt X (i+1))

def twoMergeSurplus (X : GapCycle) (l : ℚ) (p : ℕ) :=
  (∑ i ∈ range X.count, (twoMergeMult p (widthAt X i) (widthAt X (i+1)) : ℚ) *
    pairSurplus X l i) / (((p:ℚ)-2)*X.count)

theorem block_surplus (M : MergePartition X Y p) (l : ℚ) {i : ℕ} (hi : i < Y.count) :
    gain Y l i = widthGain X l (∑ j ∈ range (M.len i), widthAt X (M.cut i+j)) := by
  rw [gain_by_index Y l hi,M.merge i hi]
  simp only [widthGain,M.same]

theorem isolated_surplus (M : MergePartition X Y p) (l : ℚ) {i : ℕ}
    (hi : i < Y.count) (ht : M.len i = 2) :
    gain Y l i - (∑ j ∈ range (M.len i), gain X l (M.cut i+j)) =
      pairSurplus X l (M.cut i % X.count) := by
  rw [block_surplus M l hi,ht]
  simp only [sum_range_succ,sum_range_zero,zero_add,add_zero,gain_by_width,pairSurplus,
    widthAt,toGridCoord,Nat.mod_mod,Nat.mod_add_mod]
  ring

theorem deltaSup_ge_twoMerge_surplus (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p)
    (M : MergePartition X Y p) (P : PairPlacement M W) (mono : Monotone (X.w l)) :
    twoMergeSurplus X l p ≤ deltaSup X Y l p := by
  let f := fun i => gain Y l i - ∑ j ∈ range (M.len i), gain X l (M.cut i+j)
  let B := pairBoard X p P.start twoRows
  have sub : B.image P.left ⊆ range Y.count :=
    image_subset_iff.mpr fun v hv => mem_range.mpr (P.placed hp v hv).1
  have charge : (∑ i ∈ B.image P.left, f i) = ∑ v ∈ B, pairSurplus X l v.1 := by
    rw [sum_image (P.inject.mono (two_starts_live hp _))]
    apply sum_congr rfl
    intro v hv
    obtain ⟨hi,he,ht⟩ := P.placed hp v hv
    exact (isolated_surplus M l hi ht).trans (congrArg (pairSurplus X l) he)
  have hh : (∑ v ∈ B, pairSurplus X l v.1) ≤ ∑ i ∈ range Y.count, f i := by
    rw [← charge]
    apply sum_le_sum_of_subset_of_nonneg sub
    intro i hi _
    unfold f
    rw [block_surplus M l (mem_range.mp hi)]
    exact sub_nonneg.mpr (gain_of_block mono _ _)
  unfold B pairBoard at hh
  rw [sum_sigma] at hh
  have hcY : (Y.count : ℚ) = ((p:ℚ)-2)*X.count := by
    rw [M.count,Nat.cast_mul,Nat.cast_sub (by linarith : 2 ≤ p),Nat.cast_ofNat]
  rw [twoMergeSurplus,← hcY,deltaSup_expansion h5 M]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro i _
  have sub₂ : twoRows p (widthAt X i) (widthAt X (i+1)) ⊆ range p :=
    sdiff_subset.trans (filter_subset _ _)
  simp only [sum_const,nsmul_eq_mul,orbit_count hp hc _ sub₂]
  rfl

theorem twoMerge_geometric (h : GeometricGain X l) (i : ℕ) :
    pairSurplus X l i = widthGain X l (widthAt X i) * widthGain X l (widthAt X (i+1)) := by
  unfold pairSurplus
  linarith only [h (widthAt X i) (widthAt X (i+1))]

theorem mean_shift_twoMerge_lower (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p)
    (hl : 0 ≤ l) (M : MergePartition X Y p) (P : PairPlacement M W)
    (mono : Monotone (X.w l)) :
    (2/(p-2:ℚ)*meanGain X l + twoMergeSurplus X l p)^2 ≤
      (meanGain Y l - meanGain X l)^2 := by
  have h : (5:ℚ) ≤ p := by exact_mod_cast h5
  have hs : 0 < (p:ℚ)-2 := by linarith
  have hg : 0 ≤ meanGain X l := by
    rw [meanGain_sum]
    exact div_nonneg (sum_nonneg fun i _ => gain_nonneg X hl i) (Nat.cast_nonneg _)
  have hd : 0 ≤ twoMergeSurplus X l p := by
    unfold twoMergeSurplus
    refine div_nonneg (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) ?_) (by positivity)
    unfold pairSurplus
    linarith only [gain_superadditive mono (widthAt X i) (widthAt X (i+1))]
  rw [mean_shift_surplus_square h5 M mono]
  have ht := deltaSup_ge_twoMerge_surplus hp h5 hc M P mono
  have hlo : 0 ≤ 2/(p-2:ℚ)*meanGain X l + twoMergeSurplus X l p := by positivity
  have le := add_le_add_right ht (2/(p-2:ℚ)*meanGain X l)
  exact (sq_le_sq₀ hlo (hlo.trans le)).mpr le

def outerPart (X : GapCycle) (l : ℚ) (x u : ℕ) :=
  (1 + widthGain X l x) * (widthGain X l u - meanGain X l)

theorem ch2_inner_outer_factorization (h : GeometricGain X l) (x y u v : ℕ) :
    (widthGain X l (u+x) - meanGain X l) * (widthGain X l (y+v) - meanGain X l) =
      moment X l ^ 2 * (widthGain X l x * widthGain X l y) +
      moment X l * (widthGain X l x * outerPart X l y v +
        widthGain X l y * outerPart X l x u) + outerPart X l x u * outerPart X l y v := by
  have leg (s t : ℕ) : widthGain X l (s+t) - meanGain X l =
      moment X l * widthGain X l s + outerPart X l s t := by
    unfold outerPart meanGain
    linarith only [h s t]
  rw [Nat.add_comm u x,leg x u,leg y v]
  ring

/-- Normalize by the moment-scaled reference. The count-only floor lacks this factor. -/
theorem ch2_inner_ratio (h5 : 5 ≤ p) (hl : 0 ≤ l) (hg : 0 < meanGain X l) (mass : ℚ) :
    (moment X l ^ 2 / (((p:ℚ)-2)*X.count) * mass) /
        (2/((p:ℚ)-2)*moment X l*meanGain X l)^2 =
      ((p:ℚ)-2)/4 * (mass / X.count) / (meanGain X l)^2 := by
  have hn : (0:ℚ) < X.count := by exact_mod_cast X.pos
  have hs : (5:ℚ) ≤ p := by exact_mod_cast h5
  have ht : (0:ℚ) < p-2 := by linarith
  have hm : 0 < moment X l := by
    unfold moment
    exact add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (sum_nonneg fun i _ => gain_nonneg X hl i) hn.le)
  field_simp
  ring

open TwinInductiveFqFloor PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- Sufficient physical stage data for the global transfer. One parent-only
certificate replaces the measured square of the child mean shift. -/
theorem rows_of_twoMerge_certificates {n₀ : ℕ} {D : ℕ → GapCycle} {μ : ℕ → ℚ}
    (H : WakeEvolution n₀ D μ β)
    (h : ∀ n, n₀ ≤ n →
      let X := D n
      let Y := D (n+1)
      let p := genPrimeAt (n+1)
      ∃ W, W ∣ genPrimorial n ∧ ∃ M : MergePartition X Y p, Nonempty (PairPlacement M W) ∧
        ∀ l : ℚ, 0 ≤ l → l * μ (n+1) ≤ 13/20 → 0 < energy Y l → Monotone (X.w l) ∧
          let ch := mergeChannel M
          oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤
            (2/(p-2:ℚ)*meanGain X l + twoMergeSurplus X l p)^2 ∧
          oldChannelCov Y X l ch 0 + oldChannelCov Y X l ch 1 ≤ gammaNat p * gapCov X l) :
    TwoObligationRows n₀ D μ β := by
  refine ⟨(by norm_num : (0:ℚ) ≤ 2/13).trans H.scale,?_⟩
  intro n hn
  obtain ⟨W,hd,M,⟨P⟩,rows⟩ := h n hn
  have hp := genPrimeAt_prime (n+1)
  have hc : W.Coprime (genPrimeAt (n+1)) := by
    apply Nat.Coprime.coprime_dvd_left hd
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd,(genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hp]
    exact not_le_of_gt (genPrimeAt_step_lt n)
  refine ⟨M,?_⟩
  intro l hl ht he
  obtain ⟨mono,hs,hc'⟩ := rows l hl ht he
  exact ⟨mono,hs.trans (mean_shift_twoMerge_lower hp (H.stage n hn) hc hl M P mono),hc'⟩

end
end ExactFlickerTheorem.Research.TwinZeroTailAndTwoMergeLocks
