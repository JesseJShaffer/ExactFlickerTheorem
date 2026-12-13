module

public import JointTerminalProjection
public import SignedReciprocalWaveFold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Retain all labels on the physical row. Only a label within the cutoff
can occur in a short subset, regardless of its valuation. -/
theorem tier_shadow_restrict {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) (A : ℕ) :
    fullShadowLow S A = fullShadowLow (S.filter fun p => p ≤ A) A := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro t ht
    exact Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans (Finset.filter_subset _ _))
  · intro t ht hn
    have hs := Finset.mem_powerset.mp ht
    have h : ¬ (∏ p ∈ t, p) ≤ A := by
      intro he
      apply hn
      refine Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr ⟨hs hp, ?_⟩
      exact (Nat.le_of_dvd (Finset.prod_pos fun r hr => hS r (hs hr))
        (Finset.dvd_prod_of_mem id hp)).trans he
    simp [h]

/-- Erase the least source s. All remaining two-source products exceed A.
The pairs through s may occupy any number of short slots. -/
theorem tier_pivot_short_count {S : Finset ℕ} {A s : ℕ} (hs : s ∈ S)
    (hsa : s ≤ A) (hpos : ∀ p ∈ S, 0 < p)
    (hpair : ∀ p ∈ S.erase s, ∀ t ∈ S.erase s, p ≠ t → A < p*t) :
    fullShadowLow S A =
      -(((S.erase s).filter (fun p => p ≤ A ∧ A < s*p)).card : ℚ) := by
  let T := S.erase s
  let L := T.filter (fun p => p ≤ A ∧ A < s*p)
  let M := T.powerset.filter fun v => (∏ p ∈ v, p) ≤ A ∧ A < s*(∏ p ∈ v, p)
  have hM : M = L.image (fun p => ({p} : Finset ℕ)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨ht,hlo,hhi⟩ := Finset.mem_filter.mp hv
      have hsub := Finset.mem_powerset.mp ht
      have hle := vaughan_crossing_rank_one hsub
        (fun p hp => hpos _ (Finset.mem_of_mem_erase hp)) hpair hlo
      have hne : v.Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        simp [he,hsa.not_gt] at hhi
      obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (le_antisymm hle (Finset.one_le_card.mpr hne))
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
        ⟨hsub (Finset.mem_singleton_self p), by simpa using And.intro hlo hhi⟩,rfl⟩
    · intro hv
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨ht,hlo,hhi⟩ := Finset.mem_filter.mp hp
      simp [M,ht,hlo,hhi]
  have eval (v : ℕ) :
      (if v ≤ A then (1 : ℚ) else 0) - (if s*v ≤ A then 1 else 0) =
        if v ≤ A ∧ A < s*v then 1 else 0 := by
    by_cases h : s*v ≤ A
    · simp [h,(Nat.le_mul_of_pos_left v (hpos s hs)).trans h, h.not_gt]
    · simp [h,lt_of_not_ge h]
  have eq : fullShadowLow S A = ∑ v ∈ M, (-1 : ℚ)^v.card := by
    rw [fullShadowLow,shadow_divisor_weight_pivot hs]
    simp only [shadowDivisorWeight, eval, M, T, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  rw [eq,hM,Finset.sum_image (by intro a _ b _ h; simpa using h)]
  simp [L,T]

/-- The sign after subtracting the common lower prefix through D.
The residual counts one plus the isolated later labels. -/
theorem tier_interval_exact {A D s z : ℕ} (hz : 1 < z) (hd : 1 ≤ D)
    (hs : s ∈ z.primeFactors) (hsa : s ≤ A)
    (hmin : ∀ p ∈ z.primeFactors, D < p)
    (hpair : ∀ p ∈ z.primeFactors.erase s, ∀ t ∈ z.primeFactors.erase s, p ≠ t → A < p*t) :
    let L := (z.primeFactors.erase s).filter (fun p => p ≤ A ∧ A < s*p)
    markedHigh z A D = 1 + (L.card : ℚ) ∧ markedLow z A D = -(1 + (L.card : ℚ)) := by
  have hpos (p : ℕ) (hp : p ∈ z.primeFactors) : 0 < p := (Nat.mem_primeFactors.mp hp).1.pos
  have hD : vaughanLow z D = 1 := by
    change fullShadowLow z.primeFactors D = 1
    rw [tier_shadow_restrict hpos, Finset.filter_eq_empty_iff.mpr (fun p hp => (hmin p hp).not_ge)]
    simp [fullShadowLow,shadowDivisorWeight,hd]
  have h := vaughan_all_rank_transfer (show 0 < z by linarith) A
  rw [ite_eq_right hz.ne'] at h
  have hA := tier_pivot_short_count hs hsa hpos hpair
  change vaughanLow z A = _ at hA
  dsimp only [markedHigh,markedLow]
  constructor <;> linarith only [hD,h,hA]

/-- A pair within A prevents *every* earlier separated-label claim
on this mark. Its two least labels still force one residual unit. -/
theorem tier_second_label_credit {A D s t z : ℕ} (hz : 1 < z) (hd : 1 ≤ D)
    (hs : s ∈ z.primeFactors) (ht : t ∈ z.primeFactors.erase s)
    (hfit : s*t ≤ A) (hmin : ∀ p ∈ z.primeFactors, D < p)
    (hnext : ∀ p ∈ (z.primeFactors.erase s).erase t, A < t*p ∧ t ≤ p) :
    1 ≤ markedHigh z A D ∧ markedLow z A D ≤ -1 ∧
      ¬ ∃ p ∈ z.primeFactors, ∀ a ∈ (z/p).primeFactors, A < a*a ∧ A < p*a := by
  have ht' := Finset.mem_of_mem_erase ht
  have hpair : ∀ p ∈ z.primeFactors.erase s, ∀ b ∈ z.primeFactors.erase s, p ≠ b → A < p*b := by
    intro p hp b hb hn
    rcases eq_or_ne p t with h | h
    · subst p
      exact (hnext b (Finset.mem_erase.mpr ⟨hn.symm,hb⟩)).1
    · have h1 := hnext p (Finset.mem_erase.mpr ⟨h,hp⟩)
      rw [mul_comm]
      rcases eq_or_ne b t with he|he
      · rw [he]
        exact h1.1
      · exact h1.1.trans_le (Nat.mul_le_mul_right p (hnext b (Finset.mem_erase.mpr ⟨he,hb⟩)).2)
  have hsa := (Nat.le_mul_of_pos_right s (Nat.mem_primeFactors.mp ht').1.pos).trans hfit
  obtain ⟨h₁,h₂⟩ := tier_interval_exact hz hd hs hsa hmin hpair
  refine ⟨by rw [h₁]; simp, by rw [h₂]; simp, ?_⟩
  rintro ⟨p,hp,h⟩
  exact hfit.not_gt (interval_label_separation hp h s hs t ht' (Finset.mem_erase.mp ht).1.symm)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
