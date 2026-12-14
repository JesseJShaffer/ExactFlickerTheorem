module

public import MaskStrikeBoundary
public import JointReciprocalPrimePlacement

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)

@[expose] public section

private theorem pair_terms {q r : ℕ} (hne : q ≠ r) (s : Finset ℕ) (w : ℚ) :
    (if s ⊆ {q,r} then w else 0) + (if s = ∅ then w else 0) =
    (if s ⊆ {q} then w else 0) + (if s ⊆ {r} then w else 0) +
      (if s = {q,r} then w else 0) := by
  by_cases h : s ⊆ {q,r}
  · by_cases hq : q ∈ s
    · by_cases hr : r ∈ s
      · have he := Finset.Subset.antisymm h (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,hq,hr,and_self] : ({q,r} : Finset ℕ) ⊆ s)
        subst s
        have h1 : ¬ ({q,r} : Finset ℕ) ⊆ {q} := fun h => hne.symm (Finset.mem_singleton.mp (h hr))
        have h2 : ¬ ({q,r} : Finset ℕ) ⊆ {r} := fun h => hne (Finset.mem_singleton.mp (h hq))
        rw [ite_eq_right h1,ite_eq_right h2,ite_eq_left h,ite_eq_right (Finset.insert_ne_empty _ _),ite_eq_left rfl]
        ring
      · have he : s = {q} := by
          ext i
          exact ⟨fun hi => (Finset.mem_insert.mp (h hi)).elim (fun he => Finset.mem_singleton.mpr he)
            (fun h' => False.elim (hr (Finset.mem_singleton.mp h' ▸ hi))),
            fun hi => (Finset.mem_singleton.mp hi).symm ▸ hq⟩
        subst s
        simp [hne,hne.symm,Finset.ext_iff]
    · by_cases hr : r ∈ s
      · have he : s = {r} := by
          ext i
          exact ⟨fun hi => (Finset.mem_insert.mp (h hi)).resolve_left
            (fun he => hq (he ▸ hi)),fun hi => (Finset.mem_singleton.mp hi).symm ▸ hr⟩
        subst s
        simp [hne,hne.symm,Finset.ext_iff]
      · have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
          (Finset.mem_insert.mp (h hi)).elim (fun e => hq (e ▸ hi))
            (fun e => hr (Finset.mem_singleton.mp e ▸ hi))
        subst s
        simp [Ne.symm (Finset.insert_ne_empty q ({r} : Finset ℕ))]
  · have hn : s ≠ ∅ := fun he => h (he.symm ▸ Finset.empty_subset _)
    have h1 : ¬ s ⊆ {q} := fun he => h (he.trans (by simp))
    have h2 : ¬ s ⊆ {r} := fun he => h (he.trans (by simp))
    have h3 : s ≠ {q,r} := fun he => h (le_of_eq he)
    simp [h,h1,h2,h3,hn]

/-- Both one-label faces retain their signs until after the joint insertion. -/
theorem two_strike_boundary {S : Finset (Finset ℕ)} (h0 : ∅ ∈ S)
    (hd : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hp : ∀ d ∈ S, ∀ p ∈ d, 2 ≤ p)
    (h1 : selbergOptWeight S ∅ = 1) {q r : ℕ} (hne : q ≠ r) :
    strikeAmplitude S {q,r} =
      selbergG (blockedInsertions S q) / selbergG S +
      selbergG (blockedInsertions S r) / selbergG S +
      (if ({q,r} : Finset ℕ) ∈ S then selbergOptWeight S {q,r} else 0) - 1 := by
  have he := Finset.sum_congr (s₁ := S) rfl
    (fun s _ => pair_terms hne s (selbergOptWeight S s))
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',h0,ite_true,h1] at he
  rw [← singleton_strike_boundary h0 hd hp,← singleton_strike_boundary h0 hd hp]
  simp only [strikeAmplitude,Finset.sum_filter]
  exact eq_sub_of_add_eq he

/-- No head label that lies beyond both insertion budgets can change
the physical amplitude, even in the presence of other strikes. -/
theorem strike_support_clip {P F : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (B H T : ℕ) (L : Finset ℕ) :
    strikeAmplitude (transferableMasks P F B H T) L =
      strikeAmplitude (transferableMasks P F B H T) (L.filter fun a => a ≤ max B (H*H)) := by
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext s
  rw [Finset.mem_filter, Finset.mem_filter]
  refine ⟨fun h => ⟨h.1,fun a ha => Finset.mem_filter.mpr ⟨h.2 ha,?_⟩⟩,
    fun h => ⟨h.1,fun _ ha => (Finset.mem_filter.mp (h.2 ha)).1⟩⟩
  obtain ⟨hP,_,v,hv,_,hb,hh⟩ := Finset.mem_filter.mp h.1
  have pos (p : ℕ) (h : p ∈ s) := (hp p (Finset.mem_powerset.mp hP h)).pos
  by_cases he : a ∈ v
  · exact le_max_of_le_left ((Nat.le_of_dvd (Finset.prod_pos (fun p h =>
      pos p (Finset.mem_powerset.mp hv h))) (Finset.dvd_prod_of_mem id he)).trans hb)
  · exact le_max_of_le_right ((Nat.le_of_dvd (Finset.prod_pos (fun p h =>
      pos p (Finset.mem_sdiff.mp h).1)) (Finset.dvd_prod_of_mem id
        (Finset.mem_sdiff.mpr ⟨ha,he⟩))).trans hh)

/-- If every striking cofactor label has a long product with the
selected pair, the exact quadratic value is one. -/
theorem placed_long_strikes {P F : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {B H T M N W t s : ℕ} (hb : 1 ≤ B) (hh : 1 ≤ H) (ht : 1 ≤ T)
    (hc : M*max B (H*H) ≤ N)
    (hl : ∀ p ∈ P, bPulse (M*p) (W*t) s = 1 → N < M*p) :
    strikeAmplitude (transferableMasks P F B H T)
      (P.filter fun a => bPulse (M*a) (W*t) s = 1) ^ 2 = 1 := by
  rw [strike_support_clip hp]
  have he : ((P.filter fun a => bPulse (M*a) (W*t) s = 1).filter
      fun a => a ≤ max B (H*H)) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
    obtain ⟨h,hb'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hP,hf⟩ := Finset.mem_filter.mp h
    exact (hl a hP hf).not_ge ((Nat.mul_le_mul_left _ hb').trans hc)
  let S := transferableMasks P F B H T
  have hz : ∅ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_,
      ∅,Finset.mem_powerset.mpr (Finset.empty_subset _),by simp,?_,?_⟩
    · simpa [maskProduct] using ht
    · simpa [maskProduct] using hb
    · simpa [maskProduct] using Nat.mul_le_mul hh hh
  have hem : S.filter (fun s => s ⊆ ∅) = {∅} := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_singleton,Finset.subset_empty]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hz,h⟩⟩
  rw [he]
  change (strikeAmplitude S ∅)^2 = 1
  rw [strikeAmplitude,hem,Finset.sum_singleton,(transferable_euler hp F hb hh ht).1,one_pow]

/-- The positive physical score forces the product q*a*b to be long.
The lower edge of either insertion budget then excludes all hits. -/
theorem positive_quintet_long_mask {P F : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {q r a b p W t s N M B H T : ℕ} (hrs : r ≤ a) (hab : a ≤ b) (hbp : b ≤ p)
    (hx : W*t+s = q*r*a*b*p) (hlo : N*N < W*t+s) (hhi : W*t+s < (N+1)*(N+1))
    (hpos : (0:ℤ) < (if r*p ≤ N ∧ a*b ≤ N then 1 else 0) +
      (if r*b ≤ N ∧ a*p ≤ N then 1 else 0) +
      (if r*a ≤ N ∧ b*p ≤ N then 1 else 0) - (if N < q*p then 1 else 0))
    (hM : a*b ≤ M) (hc : M*max B (H*H) ≤ N)
    (hmin : ∀ l ∈ P, bPulse (M*l) (W*t) s = 1 → q ≤ l)
    (hb : 1 ≤ B) (hh : 1 ≤ H) (ht : 1 ≤ T) :
    N < M*q ∧ strikeAmplitude (transferableMasks P F B H T)
      (P.filter fun l => bPulse (M*l) (W*t) s = 1) ^ 2 = 1 := by
  have h := joint_quintet_four_source_flags hrs hab hbp hx hlo hhi
  dsimp only at h
  rw [h] at hpos
  have hlong : N < q*a*b := by
    by_contra! hshort
    have h₂ := (Nat.mul_le_mul_right b (Nat.mul_le_mul_left q hrs)).trans hshort
    have h₃ := (Nat.mul_le_mul_left (q*r) hab).trans h₂
    rw [ite_eq_right (fun e => hshort.not_gt e.1),ite_eq_right h₂.not_gt,ite_eq_right h₃.not_gt] at hpos
    split_ifs at hpos <;> norm_num at hpos
  rw [mul_assoc, mul_comm q] at hlong
  have hmq := hlong.trans_le (Nat.mul_le_mul_right q hM)
  exact ⟨hmq,placed_long_strikes hP hb hh ht hc (fun l hl he =>
    hmq.trans_le (Nat.mul_le_mul_left M (hmin l hl he)))⟩

/-- A pair on the lower side of both simplex coordinates pays at least
three fifths when its amplitude is one and the charge is at least one. -/
theorem two_strike_pair_credit {y z g h C : ℚ}
    (hy : y ≤ 0) (hz : z ≤ 0) (hg : 0 ≤ g) (hh : 0 ≤ h) (hc : 1 ≤ C) :
    3/5 ≤ min C (3/5 * max 0 (1 - g*(y+4*z) - h*(z+4*y))) := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hg (show y+4*z ≤ 0 by linarith)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hh (show z+4*y ≤ 0 by linarith)
  exact le_min (by linarith) (by linarith [le_max_right (0:ℚ) (1-g*(y+4*z)-h*(z+4*y))])

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
