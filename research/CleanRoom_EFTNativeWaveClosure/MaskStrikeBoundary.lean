module

public import ReservedLabelMask

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

@[expose] public section

/-- B contains every active strike on the cofactor, including a strike
with higher valuation. Each distinct label participates once. -/
def strikeAmplitude (F : Finset (Finset ℕ)) (B : Finset ℕ) : ℚ :=
  ∑ d ∈ F.filter (fun d => d ⊆ B), selbergOptWeight F d

def blockedInsertions (F : Finset (Finset ℕ)) (p : ℕ) : Finset (Finset ℕ) :=
  (F.filter (fun s => p ∉ s)).filter fun s => insert p s ∉ F

private theorem phi_positive {s : Finset ℕ} (hp : ∀ p ∈ s, 2 ≤ p) :
    0 < phiProd s := by
  refine Finset.prod_pos fun p h => ?_
  exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hp p h))

private theorem G_positive {F : Finset (Finset ℕ)} (h0 : ∅ ∈ F)
    (hp : ∀ d ∈ F, ∀ p ∈ d, 2 ≤ p) : 0 < selbergG F := by
  exact Finset.sum_pos' (fun d hd => (one_div_pos.mpr (phi_positive (hp d hd))).le)
    ⟨∅,h0,by simp [phiProd]⟩

private theorem scaled_label_weight {F : Finset (Finset ℕ)} (h0 : ∅ ∈ F)
    (hp : ∀ d ∈ F, ∀ p ∈ d, 2 ≤ p) {s : Finset ℕ} (_hs : s ∈ F) :
    selbergG F * selbergOptWeight F s =
      ∑ r ∈ F.filter (fun r => s ⊆ r), (∏ p ∈ s, -(p:ℚ)) / phiProd r := by
  unfold selbergOptWeight
  rw [← mul_assoc, mul_div_cancel₀ _ (G_positive h0 hp).ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h := (Finset.mem_filter.mp hr).2
  have he : phiProd r = phiProd (r \ s) * phiProd s := (Finset.prod_sdiff h).symm
  rw [he,Finset.prod_neg]
  ring

private theorem shadow_amplitude_cell {r : Finset ℕ} {F : Finset (Finset ℕ)}
    (hd : ∀ s ∈ F, ∀ t ⊆ s, t ∈ F) (hr : r ∈ F)
    (hp : ∀ p ∈ r, 2 ≤ p) (B : Finset ℕ) :
    (∑ s ∈ (F.filter (fun s => s ⊆ B)).filter (fun s => s ⊆ r),
      (∏ p ∈ s, -(p:ℚ)) / phiProd r) =
      (-1:ℚ)^(r ∩ B).card / phiProd (r \ B) := by
  have hset : (F.filter (fun s => s ⊆ B)).filter (fun s => s ⊆ r) =
      (r ∩ B).powerset := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => Finset.subset_inter h.2 h.1.2, fun h =>
      ⟨⟨hd r hr s (h.trans Finset.inter_subset_left), h.trans Finset.inter_subset_right⟩,
        h.trans Finset.inter_subset_left⟩⟩
  have hprod : (∑ s ∈ (r ∩ B).powerset, (∏ p ∈ s, -(p:ℚ))) =
      (-1:ℚ)^(r ∩ B).card * phiProd (r ∩ B) := by
    calc
      _ = ∏ p ∈ r ∩ B, (-(p:ℚ)+1) := by
        rw [Finset.prod_add]
        simp
      _ = ∏ p ∈ r ∩ B, -((p-1:ℕ):ℚ) := by
        refine Finset.prod_congr rfl fun p h => ?_
        rw [Nat.cast_sub ((show 1 ≤ 2 by norm_num).trans (hp p (Finset.mem_inter.mp h).1))]
        push_cast
        ring
      _ = _ := by rw [Finset.prod_neg]; rfl
  have hsub : r ∩ B ⊆ r := Finset.inter_subset_left
  have hdiff : r \ (r ∩ B) = r \ B := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have he : phiProd r = phiProd (r \ B) * phiProd (r ∩ B) := by
    rw [← hdiff]
    exact (Finset.prod_sdiff hsub).symm
  rw [hset,← Finset.sum_div,hprod,he]
  exact mul_div_mul_right _ _ (phi_positive fun p h => hp p (hsub h)).ne'

/-- Sum over physical strike labels first. A shared hit contributes its
sign and erases its own Euler denominator. -/
theorem strike_amplitude_shadow {F : Finset (Finset ℕ)} (h0 : ∅ ∈ F)
    (hd : ∀ s ∈ F, ∀ t ⊆ s, t ∈ F) (hp : ∀ d ∈ F, ∀ p ∈ d, 2 ≤ p)
    (B : Finset ℕ) :
    selbergG F * strikeAmplitude F B =
      ∑ r ∈ F, (-1:ℚ)^(r ∩ B).card / phiProd (r \ B) := by
  unfold strikeAmplitude
  rw [Finset.mul_sum]
  calc
    _ = ∑ s ∈ F.filter (fun s => s ⊆ B),
        ∑ r ∈ F, if s ⊆ r then (∏ p ∈ s, -(p:ℚ)) / phiProd r else 0 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [scaled_label_weight h0 hp (Finset.mem_filter.mp hs).1,Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← shadow_amplitude_cell hd hr (hp r hr) B]
      simp only [Finset.sum_filter]

/-- A single strike cancels all paired masks. The remaining numerator
is exactly the mass of the masks whose extension was blocked. -/
theorem singleton_strike_boundary {F : Finset (Finset ℕ)} (h0 : ∅ ∈ F)
    (hd : ∀ s ∈ F, ∀ t ⊆ s, t ∈ F) (hp : ∀ d ∈ F, ∀ p ∈ d, 2 ≤ p)
    (p : ℕ) :
    strikeAmplitude F {p} = selbergG (blockedInsertions F p) / selbergG F := by
  let free := F.filter (fun s => p ∉ s)
  let paired := free.filter (fun s => insert p s ∈ F)
  have hpair : (∑ s ∈ F.filter (fun s => p ∈ s), 1 / phiProd (s \ {p})) =
      ∑ s ∈ paired, 1 / phiProd s := by
    refine Finset.sum_bij (fun s _ => s.erase p) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hF,hp'⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hd s hF _ (Finset.erase_subset _ _),Finset.notMem_erase p s⟩,by rwa [Finset.insert_erase hp']⟩
    · intro s hs t ht h
      rw [← Finset.insert_erase (Finset.mem_filter.mp hs).2, h,
          Finset.insert_erase (Finset.mem_filter.mp ht).2]
    · intro s hs
      obtain ⟨ht,hF⟩ := Finset.mem_filter.mp hs
      exact ⟨insert p s,Finset.mem_filter.mpr ⟨hF,Finset.mem_insert_self p s⟩,
        Finset.erase_insert (Finset.mem_filter.mp ht).2⟩
    · intro s _
      rw [Finset.sdiff_singleton_eq_erase]
  have hsplit := Finset.sum_filter_add_sum_filter_not free (fun s => insert p s ∈ F)
    (fun s => 1 / phiProd s)
  change (∑ s ∈ paired, 1 / phiProd s) + selbergG (blockedInsertions F p) = _ at hsplit
  rw [eq_div_iff (G_positive h0 hp).ne',mul_comm,strike_amplitude_shadow h0 hd hp,
    ← Finset.sum_filter_add_sum_filter_not F (fun s => p ∈ s)]
  have hh : ∀ s : Finset ℕ, (-1:ℚ)^(s ∩ {p}).card / phiProd (s \ {p}) =
      if p ∈ s then -(1 / phiProd (s \ {p})) else 1 / phiProd s := by
    intro s
    by_cases h : p ∈ s
    · rw [ite_eq_left h, Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr h)]
      simp [neg_div]
    · have he : s ∩ {p} = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_singleton_right.mpr h)
      rw [ite_eq_right h,he,Finset.sdiff_singleton_eq_erase,Finset.erase_eq_of_notMem h]
      simp
  simp_rw [hh]
  rw [Finset.sum_congr (s₁ := F.filter (fun s => p ∈ s)) rfl
        (fun s hs => ite_eq_left (Finset.mem_filter.mp hs).2),
      Finset.sum_congr (s₁ := F.filter (fun s => ¬ p ∈ s)) rfl
        (fun s hs => ite_eq_right (Finset.mem_filter.mp hs).2),
      Finset.sum_neg_distrib,hpair]
  exact neg_add_eq_iff_eq_add.mpr hsplit.symm

open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)

/-- One early cofactor label is identified from the physical pair pulses.
The short quotient and the preceding long label share one address. -/
theorem placed_mask_boundary {P F : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {B H T m W i r u p : ℕ} (hb : 1 ≤ B) (hh : 1 ≤ H) (ht : 1 ≤ T)
    (hm : 1 ≤ m) (hu : 1 ≤ u) (hx : W*i+r = m*u)
    (hs : P.filter (fun a => bPulse (m*a) (W*i) r = 1) = {p}) :
    let S := transferableMasks P F B H T
    let L := P.filter (fun a => a ∣ u)
    L = {p} ∧ (W*i+r)/(m*p) = u/p ∧ (W*i+r)%(m*p) = 0 ∧
      strikeAmplitude S L ^ 2 = (selbergG (blockedInsertions S p) / selbergG S)^2 := by
  intro S L
  have hl : L = {p} := by
    rw [← hs]
    refine Finset.filter_congr fun a ha => ?_
    have pos : 1 ≤ W*i+r := hx.symm ▸ Nat.mul_le_mul hm hu
    rw [bPulse_eq_one_iff_dvd (Nat.mul_pos hm (hp a ha).pos) pos,hx]
    exact (Nat.mul_dvd_mul_iff_left hm).symm
  obtain ⟨hP,hd⟩ := Finset.mem_filter.mp (show p ∈ L from hl.symm ▸ Finset.mem_singleton_self p)
  have he : W*i+r = m*p*(u/p) := by rw [mul_assoc,Nat.mul_div_cancel' hd,hx]
  have h0 : ∅ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_,
      ∅,Finset.mem_powerset.mpr (Finset.empty_subset _),by simp,?_,?_⟩
    · simpa [maskProduct] using ht
    · simpa [maskProduct] using hb
    · simpa [maskProduct] using Nat.mul_le_mul hh hh
  have ge (s : Finset ℕ) (h : s ∈ S) (a : ℕ) (ha : a ∈ s) :=
    (hp a (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1 ha)).two_le
  refine ⟨hl,?_,Nat.mod_eq_zero_of_dvd ⟨_,he⟩,?_⟩
  · rw [he,Nat.mul_div_cancel_left _ (Nat.mul_pos hm (hp p hP).pos)]
  · rw [hl,singleton_strike_boundary h0 (fun _ h _ hr => transferable_down hp h hr) ge]

/-- A label larger than both budgets can never be inserted on either
axis. Even a struck cofactor then carries the full unit weight. -/
theorem oversized_singleton_unit {P F : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {B H T p : ℕ} (hb : 1 ≤ B) (hh : 1 ≤ H) (ht : 1 ≤ T)
    (hb' : B < p) (hh' : H*H < p) :
    strikeAmplitude (transferableMasks P F B H T) {p} = 1 := by
  let S := transferableMasks P F B H T
  have hn (s : Finset ℕ) (h : s ∈ S) : p ∉ s := by
    intro hps
    obtain ⟨hP,_,v,hv,_,hB,hH⟩ := Finset.mem_filter.mp h
    have pos (a : ℕ) (ha : a ∈ s) := (hp a (Finset.mem_powerset.mp hP ha)).pos
    by_cases h : p ∈ v
    · exact hb'.not_ge ((Nat.le_of_dvd (Finset.prod_pos (fun a ha =>
        pos a (Finset.mem_powerset.mp hv ha))) (Finset.dvd_prod_of_mem id h)).trans hB)
    · exact hh'.not_ge ((Nat.le_of_dvd (Finset.prod_pos (fun a ha =>
        pos a (Finset.mem_sdiff.mp ha).1)) (Finset.dvd_prod_of_mem id
          (Finset.mem_sdiff.mpr ⟨hps,h⟩))).trans hH)
  have h0 : ∅ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_,
      ∅,Finset.mem_powerset.mpr (Finset.empty_subset _),by simp,?_,?_⟩
    · simpa [maskProduct] using ht
    · simpa [maskProduct] using hb
    · simpa [maskProduct] using Nat.mul_le_mul hh hh
  have hS : S.filter (fun s => s ⊆ {p}) = {∅} := by
    ext s
    rw [Finset.mem_filter,Finset.mem_singleton]
    refine ⟨fun h => Finset.eq_empty_iff_forall_notMem.mpr ?_,fun h => h.symm ▸ ⟨h0,Finset.empty_subset _⟩⟩
    intro a ha
    exact hn s h.1 ((Finset.mem_singleton.mp (h.2 ha)) ▸ ha)
  change strikeAmplitude S {p} = 1
  rw [strikeAmplitude,hS,Finset.sum_singleton]
  exact (transferable_euler hp F hb hh ht).1

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
