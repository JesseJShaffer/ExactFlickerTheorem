module

public import SquarefreeLanePairs

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Topologies.ModularTopologies (unitResidueFinset)
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

@[expose] public section

/-- Two adjacent full copies. The same residue must be squarefree on both. -/
def sharedSquarefreeLanes (W t : ℕ) : Finset ℕ :=
  (unitResidueFinset W).filter fun r => Squarefree (W*t+r) ∧ Squarefree (W*(t+1)+r)

def pairLowerClocks (W L b D : ℕ) : Finset ℕ :=
  (Finset.range (D/2)).biUnion (fun i => laneMiddleHits 1 L W (2*(b+i)+1))

def pairUpperFibers (W L D : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((L+2*W)/(D+1)^2)).biUnion
    (fun d => laneQuotientFiber (L+2*W) 1 L W d)

theorem pair_lower_clocks_cap (W L b D : ℕ) (hb : 1 ≤ b) :
    ((pairLowerClocks W L b D).card : ℚ) ≤ (D : ℚ)/2 + W/(2*(b : ℚ)) := by
  let T := fun i : ℕ => (W : ℚ)/(2*(b+i))
  have localCap (i : ℕ) :
      ((laneMiddleHits 1 L W (2*(b+i)+1)).card : ℚ) ≤ 1+(T i-T (i+1)) := by
    apply (lane_middle_count 1 L W _ (by positivity)).trans
    apply add_le_add_right
    unfold T
    push_cast
    have hbp : (0 : ℚ) < b := by exact_mod_cast hb
    field_simp
    nlinarith
  have hu : (pairLowerClocks W L b D).card ≤
      ∑ i ∈ Finset.range (D/2), (laneMiddleHits 1 L W (2*(b+i)+1)).card :=
    Finset.card_biUnion_le
  have hc : ((pairLowerClocks W L b D).card : ℚ) ≤
      ∑ i ∈ Finset.range (D/2), (1+(T i-T (i+1))) := by
    apply le_trans _ (Finset.sum_le_sum fun i _ => localCap i)
    exact_mod_cast hu
  rw [Finset.sum_add_distrib, Finset.sum_range_sub', Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hc
  have h0 : T 0 = (W : ℚ)/(2*b) := by simp [T]
  have ht : 0 ≤ T (D/2) := by unfold T; positivity
  have hy : ((D/2 : ℕ) : ℚ)*2 ≤ D := by exact_mod_cast Nat.div_mul_le_self D 2
  linarith

private theorem shifted_square_strict {W L d p q : ℕ} (hw : W^2 ≤ L)
    (hd : 1 ≤ d) (h : p < q) (hp : L ≤ p^2*d) (hq : q^2*d < L+2*W) : False := by
  have hwp : W ≤ d*p := by
    by_contra! small
    have hle := Nat.le_mul_of_pos_left p hd
    have hl : p^2*d ≤ (d*p)^2 := by nlinarith [Nat.mul_le_mul_left (d*p) hle]
    nlinarith
  have hs : (p+1)^2 ≤ q^2 := by nlinarith [Nat.succ_le_of_lt h]
  nlinarith [Nat.mul_le_mul_right d hs]

theorem pair_upper_fibers_cap {W L : ℕ} (hw : W^2 ≤ L) (D : ℕ) :
    (pairUpperFibers W L D).card ≤ (L+2*W)/(D+1)^2 := by
  have hf (d : ℕ) (hd : d ∈ Finset.Icc 1 ((L+2*W)/(D+1)^2)) :
      (laneQuotientFiber (L+2*W) 1 L W d).card ≤ 1 := by
    have hpos := (Finset.mem_Icc.mp hd).1
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hq⟩ := Finset.mem_filter.mp hj
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp hp
    obtain ⟨q,_,he'⟩ := Finset.mem_image.mp hq
    have h1 := Finset.mem_range.mp hi
    have h2 := Finset.mem_range.mp hj
    rcases lt_trichotomy p q with h|h|h
    · exact False.elim (shifted_square_strict hw hpos h (by linarith) (by linarith))
    · rw [h] at he
      linarith
    · exact False.elim (shifted_square_strict hw hpos h (by linarith) (by linarith))
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum hf).trans_eq (by simp))

private theorem pair_hit_mem {W L b D p i : ℕ} (hb : 1 ≤ b) (hL : 1 ≤ L)
    (hp : p.Prime) (hq : 2*b+1 ≤ p) (hi : i < 2*W) (hd : p*p ∣ i+L) :
    i ∈ pairLowerClocks W L b D ∪ pairUpperFibers W L D := by
  rcases le_or_gt p D with h|h
  · obtain ⟨j,he⟩ := hp.odd_of_ne_two (by linarith)
    have hj : b ≤ j := by linarith
    have hj' : j-b < D/2 := by
      have hmo : D%2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt D (by norm_num : 0 < 2))
      linarith [Nat.div_add_mod D 2,Nat.sub_add_cancel hj]
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j-b,Finset.mem_range.mpr hj',?_⟩)
    have e : 2*(b+(j-b))+1 = p := by rw [Nat.add_sub_of_le hj, he]
    rw [e,laneMiddleHits,ite_eq_left (And.intro hp hp.not_dvd_one)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,by rwa [one_mul]⟩
  · obtain ⟨d,he⟩ := hd
    have hd1 : 1 ≤ d := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0,mul_zero] at he
      linarith
    have hd2 : d ≤ (L+2*W)/(D+1)^2 := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < (D+1)^2)).mpr
      have hs : (D+1)^2 ≤ p*p := by nlinarith [Nat.succ_le_of_lt h]
      nlinarith [Nat.mul_le_mul_right d hs]
    have hp' : p < L+2*W+1 := by
      have hle : p ≤ i+L := Nat.le_of_dvd (by linarith) ⟨p*d,by rw [he,mul_assoc]⟩
      linarith
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d,Finset.mem_Icc.mpr ⟨hd1,hd2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_image.mpr
        ⟨p,Finset.mem_range.mpr hp', by rw [pow_two,one_mul,he]⟩⟩⟩)

/-- All unit lanes at once. A failure on either arm is charged to a
physical index and projected back to the very same residue. -/
theorem adjacent_square_cap {W t b : ℕ} (hw : 1 ≤ W) (ht : W ≤ t) (hb : 1 ≤ b)
    (hq : ∀ p : ℕ, p.Prime → p < 2*b+1 → p ∣ W) (D : ℕ) :
    ((unitResidueFinset W).card : ℚ) ≤ ((sharedSquarefreeLanes W t).card : ℚ) +
      D/2 + W/(2*(b : ℚ)) + (((W*t+2*W)/(D+1)^2 : ℕ) : ℚ) := by
  let L := W*t
  let C := pairLowerClocks W L b D
  let E := pairUpperFibers W L D
  have hL : W^2 ≤ L := by rw [pow_two]; exact Nat.mul_le_mul_left W ht
  have hpL : 1 ≤ L := (Nat.one_le_pow 2 W hw).trans hL
  have hsub : unitResidueFinset W ⊆ sharedSquarefreeLanes W t ∪
      ((C ∪ E).image (fun i => i%W)) := by
    intro r hr
    have hrw := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hu : r.Coprime W := (Finset.mem_filter.mp hr).2
    have bad (i : ℕ) (hi : i < 2*W) (he : i%W=r) (hs : ¬ Squarefree (i+L)) :
        r ∈ (C ∪ E).image (fun j => j%W) := by
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨p,hp,hd⟩ := hs
      have hge : 2*b+1 ≤ p := by
        by_contra! hlt
        have hpd := hq p hp hlt
        have hpi : p ∣ i := (Nat.dvd_add_left (hpd.trans (dvd_mul_right W t))).mp
          ((dvd_mul_right p p).trans hd)
        have hpr : p ∣ r := he ▸ (Nat.dvd_mod_iff hpd).mpr hpi
        exact (hp.coprime_iff_not_dvd.mp (hu.coprime_dvd_left hpr)) hpd
      exact Finset.mem_image.mpr ⟨i,pair_hit_mem hb hpL hp hge hi hd,he⟩
    by_cases h1 : Squarefree (W*t+r)
    · by_cases h2 : Squarefree (W*(t+1)+r)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,h1,h2⟩)
      · apply Finset.mem_union_right
        apply bad (W+r) (by linarith)
        · rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,Nat.mod_eq_of_lt hrw]
        · rwa [show W+r+L=W*(t+1)+r by unfold L; ring]
    · apply Finset.mem_union_right
      exact bad r (by linarith) (Nat.mod_eq_of_lt hrw) (by rwa [add_comm])
  have htot : (unitResidueFinset W).card ≤
      (sharedSquarefreeLanes W t).card + (C.card + (L+2*W)/(D+1)^2) :=
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (pair_upper_fibers_cap hL D) _))) _)
  have hr : ((unitResidueFinset W).card : ℚ) ≤
      ((sharedSquarefreeLanes W t).card : ℚ) + (C.card + (((L+2*W)/(D+1)^2 : ℕ) : ℚ)) :=
    by exact_mod_cast htot
  have hm : (C.card : ℚ) ≤ (D : ℚ)/2 + W/(2*(b : ℚ)) := pair_lower_clocks_cap W L b D hb
  unfold L at hr
  linarith

private theorem eighteenth {W P b R F : ℕ} (hb : 1 ≤ b) (hP : 1 ≤ P)
    (ht : F * (P+1)^2 ≤ ((2*b+1)*W)^2)
    (hs : 9*(W*P^2+2*b*((2*b+1)*W)^2) ≤ 4*(2*b)*P^3)
    (hu : (P : ℚ) ≤ (R : ℚ) + P/2 + W/(2*(b : ℚ)) + F) :
    P ≤ 18*R := by
  have ht' : F*P^2 ≤ ((2*b+1)*W)^2 :=
    (Nat.mul_le_mul_left F (show P^2 ≤ (P+1)^2 by nlinarith)).trans ht
  have hq : 9*((W : ℚ)*P^2+2*b*(F*P^2)) ≤ 4*(2*(b : ℚ))*P^3 := by
    exact_mod_cast (show 9*(W*P^2+2*b*(F*P^2)) ≤ 4*(2*b)*P^3 from
      (Nat.mul_le_mul_left 9 (Nat.add_le_add_left (Nat.mul_le_mul_left (2*b) ht') _)).trans hs)
  have hh : (0 : ℚ) < 2*b*P^2 := by positivity
  have he : (W : ℚ)/(2*b) + F ≤ 4*(P : ℚ)/9 := by
    apply le_of_mul_le_mul_right _ hh
    have hbn : (b : ℚ) ≠ 0 := by positivity
    field_simp
    nlinarith
  have hh' : (P : ℚ) ≤ 18*(R : ℚ) := by linarith
  exact_mod_cast hh'

/-- The head size test is independent of t. The conclusion counts the
same physical unit lanes through the square of the promoted anchor. -/
theorem generated_eighteenth_at_promotion (n t : ℕ) :
    let W := (generatedStage n).primorial
    let P := (unitResidueFinset W).card
    let q := genPrimeAt (n+1)
    W ≤ t → W*t+2*W ≤ (q*W)^2 →
      9*(W*P^2+(q-1)*(q*W)^2) ≤ 4*(q-1)*P^3 →
      P ≤ 18*(sharedSquarefreeLanes W t).card := by
  intro W P q ht hu hs
  have hw : 2 ≤ W := by
    unfold W
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hP : 1 ≤ P := Finset.card_pos.mpr ⟨1,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw,Nat.coprime_one_left _⟩⟩
  have hq : 2 < q := (genPrimeAt_prime n).two_le.trans_lt (genPrimeAt_step_lt n)
  obtain ⟨b,hbe⟩ := (genPrimeAt_prime (n+1)).odd_of_ne_two hq.ne'
  change q=2*b+1 at hbe
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h => by rw [h] at hbe; linarith)
  have hc := adjacent_square_cap (W := W) (by linarith) ht hb
    (fun p hp h => native_prime_below_next_dvd_stage n p hp (by rwa [← hbe] at h)) P
  rw [hbe, Nat.add_sub_cancel] at hs
  rw [hbe] at hu
  exact eighteenth hb hP ((Nat.div_mul_le_self _ _).trans hu) hs hc

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
