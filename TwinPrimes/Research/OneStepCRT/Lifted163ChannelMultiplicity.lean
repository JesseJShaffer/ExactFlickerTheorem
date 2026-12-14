module

public import TwinPrimes.Research.OneStepCRT.OldMeanFourChannelIdentity
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import TwinPrimes.Research.TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge
public import TwinPrimes.TwinWaveFunctions
public import Topologies.CoordinateGridTopology
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinOneStepFourChannelCRT

@[expose] public section
open Finset TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
open TwinPrimes.Research.TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge
open Topologies.CoordinateGridTopology PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open TwinPrimes.TwinWaveFunctions

variable {p W k x y j : ℕ}


/-- One-based centers, including W. Their zero-based addresses use the #010 grid. -/
theorem lift_grid (hw : 0 < W) (hk : k ∈ Ioc 0 W) (hj : j < p) :
    let X := k + W*j - 1
    (toGridCoord W hw X).t_wave = j ∧ (toGridCoord W hw X).r_slot = k-1 ∧
      X / (p*W) = 0 ∧ X % (p*W) = k-1 + W*j := by
  obtain ⟨hk1,hkw⟩ := mem_Ioc.mp hk
  have ht : k-1 < W := by linarith [Nat.sub_add_cancel hk1]
  have hp : 0 < p := Nat.zero_lt_of_lt hj
  dsimp only [toGridCoord]
  rw [lifted_quotient_eq _ W p hw hp, lifted_remainder_eq _ W p hw hp,
    show k+W*j-1 = k-1+W*j by rw [add_comm, Nat.add_sub_assoc hk1, add_comm],
    Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt ht,zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ht,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
  exact ⟨rfl,rfl,rfl,rfl⟩

def struck (W p k : ℕ) := (range p).filter fun j => (k+W*j)%p ∈ twinStrikeSet p

theorem strike_on_arms (hp : p.Prime) (h5 : 5 ≤ p) (hk : 1 ≤ k) (hj : j < p) :
    j ∈ struck W p k ↔ WaveObstructsSlot p (k+W*j) := by
  rw [(twin_arc_spans_exact_laws hp h5).2.2.2.2.2.2.2.2 _ (hk.trans (Nat.le_add_right _ _))]
  simp only [struck,mem_filter,mem_range,hj,true_and,twinStrikeSet,mem_insert,mem_singleton]

theorem two_strikes (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p) (k : ℕ) :
    (struck W p k).card = 2 := by
  let f := fun j => (k+W*j)%p
  have hi : Set.InjOn f ↑(range p) := by
    intro a ha b hb he
    have h : k+W*a ≡ k+W*b [MOD p] := he
    exact ((Nat.ModEq.add_left_cancel' k h).cancel_left_of_coprime hc.symm).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have him : (range p).image f = range p := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => mem_range.mpr
      (Nat.mod_lt _ hp.pos)) ?_
    exact (card_image_of_injOn hi).ge
  obtain ⟨ha,hb,hd,_⟩ := twin_strike_residues_distinct_and_nonadj hp h5
  have hs : twinStrikeSet p ⊆ range p := by
    simp only [twinStrikeSet,insert_subset_iff,singleton_subset_iff,mem_range]
    exact ⟨ha,hb⟩
  have hl : (struck W p k).image f = twinStrikeSet p := by
    change (((range p).filter fun j => f j ∈ twinStrikeSet p).image f) = _
    rw [← filter_image (p := fun a => a ∈ twinStrikeSet p),him]
    ext v
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩
  rw [← card_image_of_injOn (hi.mono (show ↑(struck W p k) ⊆ (↑(range p) : Set ℕ)
      from fun _ h => (mem_filter.mp h).1)),hl,twinStrikeSet,card_pair hd.ne]

def liftedCenters (W p : ℕ) (S : Finset ℕ) :=
  (S.sigma fun k => range p \ struck W p k).image (fun v => v.1 + W*v.2)

theorem lifted_centers_exact (hp : p.Prime) (h5 : 5 ≤ p) (hc : W.Coprime p)
    (hw : 0 < W) {S : Finset ℕ} (hs : S ⊆ Ioc 0 W) :
    (liftedCenters W p S).card = (p-2)*S.card := by
  unfold liftedCenters
  rw [card_image_of_injOn,card_sigma]
  · have hh (a : ℕ) : (range p \ struck W p a).card = p-2 := by
      rw [card_sdiff_of_subset (show struck W p a ⊆ range p from filter_subset _ _),card_range,two_strikes hp h5 hc]
    simp only [hh,sum_const,smul_eq_mul,mul_comm]
  · rintro ⟨a,i⟩ hi ⟨b,j⟩ hj he
    obtain ⟨ha,hj1⟩ := mem_sigma.mp hi
    obtain ⟨hb,hj2⟩ := mem_sigma.mp hj
    have h1 := (lift_grid hw (hs ha) (mem_range.mp (mem_sdiff.mp hj1).1)).1
    have h2 := (lift_grid hw (hs hb) (mem_range.mp (mem_sdiff.mp hj2).1)).1
    change a + W*i = b + W*j at he
    change (toGridCoord W hw (a+W*i-1)).t_wave = i at h1
    rw [he] at h1
    have hij : i = j := h1.symm.trans h2
    subst j
    have hab := Nat.add_right_cancel he
    subst b
    rfl

def oldBoard (W p : ℕ) (S : Finset ℕ) :=
  (S ×ˢ range p).image fun v => v.1 + W*v.2

def liftChannel (W p : ℕ) (S : Finset ℕ) :=
  physicalChannel (p*W) (oldBoard W p S) (liftedCenters W p S)

theorem generated_channel_balance {S : Finset ℕ} (n : ℕ)
    (hd : W ∣ genPrimorial n) (hw : 0 < W) (hs : S ⊆ Ioc 0 W)
    (h5 : 5 ≤ genPrimeAt (n+1)) :
    let p := genPrimeAt (n+1)
    let A := fun c => ((liftedCenters W p S).filter fun i => liftChannel W p S i = c).card
    A 0 + A 1 + A 2 + A 3 = (p-2)*S.card := by
  have hp := genPrimeAt_prime (n+1)
  have hc : W.Coprime (genPrimeAt (n+1)) := by
    apply Nat.Coprime.coprime_dvd_left hd
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd,(genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hp]
    exact not_le_of_gt (genPrimeAt_step_lt n)
  exact (channels_card _ _).trans (lifted_centers_exact hp h5 hc hw hs)

def resonant (p d : ℕ) := d%p = 0 ∨ d%p = twinArcA p ∨ d%p = twinArcB p

/-- A shared strike is either the same arm or one of the two crossed arcs. -/
theorem strike_overlap (hp : p.Prime) (h5 : 5 ≤ p) (d : ℕ)
    (h0 : j ∈ struck W p k) (h1 : j ∈ struck W p (k+d)) : resonant p d := by
  obtain ⟨_,_,_,hab,hbp,_,hA,hB,_⟩ := twin_arc_spans_exact_laws hp h5
  obtain ⟨hl,hu,_⟩ := twin_strike_residues_distinct_and_nonadj hp h5
  have a := (mem_filter.mp h0).2
  have b := (mem_filter.mp h1).2
  rw [show k+d+W*j = k+W*j+d by ring,← Nat.mod_add_mod] at b
  simp only [twinStrikeSet,mem_insert,mem_singleton] at a b
  have cancel (c v : ℕ) (hv : v < p) (h : (c+d)%p = (c+v)%p) : d%p = v := by
    have hm : d ≡ v [MOD p] := Nat.ModEq.add_left_cancel' c h
    exact Eq.trans hm (Nat.mod_eq_of_lt hv)
  rcases a with ha|ha <;> rw [ha] at b <;> rcases b with hb|hb
  · exact .inl (cancel _ 0 hp.pos (by rw [add_zero,Nat.mod_eq_of_lt hl,hb]))
  · exact .inr (.inr (cancel _ _ hbp (hb.trans hB.symm)))
  · exact .inr (.inl (cancel _ _ (hab.trans hbp) (hb.trans hA.symm)))
  · exact .inl (cancel _ 0 hp.pos (by rw [add_zero,Nat.mod_eq_of_lt hu,hb]))

def tripleStrikes (W p k x y : ℕ) :=
  struck W p k ∪ struck W p (k+x) ∪ struck W p (k+x+y)

def unchanged (W p k x y : ℕ) := range p \ tripleStrikes W p k x y
def resonanceExcess (W p k x y : ℕ) := 6 - (tripleStrikes W p k x y).card

/-- Parent gaps x,y are unwrapped across the seam. All three endpoints survive. -/
theorem unchanged_iff (hp : p.Prime) (h5 : 5 ≤ p) (hk : 1 ≤ k) (hj : j < p) :
    j ∈ unchanged W p k x y ↔ ¬ WaveObstructsSlot p (k+W*j) ∧
      ¬ WaveObstructsSlot p (k+x+W*j) ∧ ¬ WaveObstructsSlot p (k+x+y+W*j) := by
  have ha := hk.trans (Nat.le_add_right k x)
  have hb := ha.trans (Nat.le_add_right _ y)
  simp only [unchanged,mem_sdiff,mem_range,hj,true_and,tripleStrikes,mem_union,
    strike_on_arms hp h5 hk hj,strike_on_arms hp h5 ha hj,strike_on_arms hp h5 hb hj,
    not_or,and_assoc]

theorem crt_lift_ch0_exact_multiplicity_and_resonance_excess
    (hp : p.Prime) (h7 : 7 ≤ p) (hc : W.Coprime p) (k x y : ℕ) :
    (unchanged W p k x y).card = p-6 + resonanceExcess W p k x y ∧
    0 ≤ resonanceExcess W p k x y ∧ resonanceExcess W p k x y ≤ 4 ∧
    (¬ resonant p x → ¬ resonant p y → ¬ resonant p (x+y) →
      resonanceExcess W p k x y = 0) := by
  have h5 : 5 ≤ p := by linarith
  have hs := two_strikes hp h5 hc
  let A := struck W p k
  let B := struck W p (k+x)
  let C := struck W p (k+x+y)
  have ha : A.card = 2 := hs _
  have hb : B.card = 2 := hs _
  have hh : C.card = 2 := hs _
  have hsub : A ∪ B ∪ C ⊆ range p :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hl := card_le_card (show A ⊆ A ∪ B ∪ C from
    (subset_union_left (s₁ := A) (s₂ := B)).trans (subset_union_left))
  have hu : (A ∪ B ∪ C).card ≤ 6 := by
    linarith [card_union_le A B,card_union_le (A ∪ B) C]
  unfold unchanged resonanceExcess tripleStrikes
  rw [card_sdiff_of_subset hsub,card_range]
  have hm := Nat.sub_add_cancel hu
  refine ⟨?_,Nat.zero_le _,?_,?_⟩
  · linarith only [hm,Nat.sub_add_cancel (hu.trans (show 6 ≤ p by linarith)),
      Nat.sub_add_cancel (show 6 ≤ p by linarith)]
  · linarith only [hm,hl,ha]
  intro hx hy hxy
  have ab : Disjoint A B := disjoint_left.mpr fun _ h1 h2 =>
    hx (strike_overlap hp h5 x h1 h2)
  have bc : Disjoint B C := disjoint_left.mpr fun _ h1 h2 =>
    hy (strike_overlap hp h5 y h1 h2)
  have ac : Disjoint A C := by
    unfold C
    rw [add_assoc]
    exact disjoint_left.mpr fun _ h1 h2 => hxy (strike_overlap hp h5 (x+y) h1 h2)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),
    card_union_of_disjoint ab,ha,hb,hh]

/-- Exact equality at a physical site, without a coprimality assumption. -/
theorem kept_iff {S : Finset ℕ} {i : ℕ} :
    i ∈ liftedCenters W p S ↔ i ∈ oldBoard W p S ∧ i%p ∉ twinStrikeSet p := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_sigma.mp hm
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hb
    exact ⟨mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hj⟩,rfl⟩,
      fun he => hn (mem_filter.mpr ⟨hj,he⟩)⟩
  · rintro ⟨h,hn⟩
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    exact mem_image.mpr ⟨⟨a,b⟩,mem_sigma.mpr ⟨ha,mem_sdiff.mpr
      ⟨hb,fun he => hn (mem_filter.mp he).2⟩⟩,rfl⟩

def site (T i : ℕ) := (i-1)%T+1

/-- For a consecutive old triple, the center survives unchanged exactly on
the copies counted by the multiplicity theorem. The endpoints may wrap. -/
theorem ch0_physical_iff {S : Finset ℕ} (hk : 1 ≤ k) (hj : j < p) :
    let f := fun a => site (p*W) (a+W*j)
    let O := oldBoard W p S
    f (k+x) ∈ O → closest O (fun i => roundStep (p*W) i (f (k+x))) (f k) →
    closest O (roundStep (p*W) (f (k+x))) (f (k+x+y)) →
    (j ∈ unchanged W p k x y ↔ f (k+x) ∈ liftedCenters W p S ∧
      liftChannel W p S (f (k+x)) = 0) := by
  intro f O hm hl hr
  have hsub : liftedCenters W p S ⊆ O := fun _ h => (kept_iff.mp h).1
  have he (a : ℕ) (ha : 1 ≤ a) : f a % p = (a+W*j)%p := by
    change ((a+W*j-1)%(p*W)+1)%p = _
    rw [← Nat.mod_add_mod, Nat.mod_mod_of_dvd _ (dvd_mul_right p W),
      Nat.mod_add_mod,Nat.sub_add_cancel (ha.trans (Nat.le_add_right _ _))]
  have ha := hk.trans (Nat.le_add_right k x)
  dsimp only [O] at hm hl hr hsub
  simp only [liftChannel,physical_zero_iff hsub hl hr,kept_iff,hm,hl.1,hr.1,he _ hk,he _ ha,
    he _ (ha.trans (Nat.le_add_right _ y)),unchanged,mem_sdiff,mem_range,hj,true_and,
    tripleStrikes,mem_union,struck,mem_filter,not_or]
  tauto

/-- Sum over one copy of each parent triple. The correction is supported
on the candidate resonance lines from the multiplicity law. -/
theorem unchanged_weighted_sum (hp : p.Prime) (h7 : 7 ≤ p) (hc : W.Coprime p)
    (I : Finset ℕ) (x y : ℕ → ℕ) (f : ℕ → ℚ) :
    let R := I.filter (fun i => resonanceExcess W p i (x i) (y i) ≠ 0)
    (∑ i ∈ I, ((unchanged W p i (x i) (y i)).card : ℚ) * f i) =
      ((p:ℚ)-6) * (∑ i ∈ I, f i) +
      ∑ i ∈ R, (resonanceExcess W p i (x i) (y i) : ℚ) * f i := by
  dsimp only
  rw [mul_sum,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [(crt_lift_ch0_exact_multiplicity_and_resonance_excess hp h7 hc i (x i) (y i)).1,
    Nat.cast_add,Nat.cast_sub (show 6 ≤ p by linarith),Nat.cast_ofNat,add_mul]
  split
  · rfl
  · rename_i h
    rw [not_ne_iff.mp h,Nat.cast_zero,zero_mul]

end
end ExactFlickerTheorem.Research.TwinOneStepFourChannelCRT
