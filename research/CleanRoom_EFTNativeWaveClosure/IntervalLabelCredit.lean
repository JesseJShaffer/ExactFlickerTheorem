module

public import OwnerIntervalLift

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- A labelled pulse z = p*v can be tested entirely on v. This also
covers a label below the square root and repeated labels above it. -/
theorem interval_label_separation {A z p : ℕ} (hp : p ∈ z.primeFactors)
    (h : ∀ t ∈ (z/p).primeFactors, A < t*t ∧ A < p*t) :
    ∀ r ∈ z.primeFactors, ∀ s ∈ z.primeFactors, r ≠ s → A < r*s := by
  obtain ⟨hpp,hdiv,hz⟩ := Nat.mem_primeFactors.mp hp
  have hv := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdiv) hpp.pos
  have tail (r : ℕ) (hr : r ∈ z.primeFactors) (hne : r ≠ p) :
      A < r*r ∧ A < p*r := by
    obtain ⟨hrp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have htt : r ∣ p * (z/p) := by rwa [Nat.mul_div_cancel' hdiv]
    have hd' := (hrp.dvd_mul.mp htt).resolve_left (fun he =>
      hne ((Nat.prime_dvd_prime_iff_eq hrp hpp).mp he))
    exact h r (Nat.mem_primeFactors.mpr ⟨hrp,hd',hv.ne'⟩)
  intro r hr s hs hne
  rcases eq_or_ne r p with rfl | hrp
  · exact (tail s hs hne.symm).2
  rcases eq_or_ne s p with rfl | hsp
  · rw [mul_comm]
    exact (tail r hr hrp).2
  rcases le_total r s with he | he
  · exact (tail r hr hrp).1.trans_le (Nat.mul_le_mul_left r he)
  · exact (tail s hs hsp).1.trans_le (Nat.mul_le_mul_right s he)

/-- A square-root bound on the entire cofactor can be replaced by
separation of distinct labels. A first label need not be its own square. -/
theorem interval_separated_sum {A D z : ℕ} (hz : 1 < z) (hd : 1 ≤ D) (ha : D ≤ A)
    (h : ∀ r ∈ z.primeFactors, ∀ s ∈ z.primeFactors, r ≠ s → A < r*s) :
    vaughanHigh z A + vaughanLow z D =
      ((z.primeFactors.filter (fun t => D < t ∧ t ≤ A)).card : ℚ) := by
  let S := z.primeFactors
  let J := S.filter (fun t => D < t ∧ t ≤ A)
  let M := S.powerset.filter (fun t => D < (∏ p ∈ t, p) ∧ (∏ p ∈ t, p) ≤ A)
  have hM : M = J.image (fun p => ({p} : Finset ℕ)) := by
    ext t
    constructor
    · intro ht
      obtain ⟨hs,hlo,hhi⟩ := Finset.mem_filter.mp ht
      have hsub := Finset.mem_powerset.mp hs
      have hsize := vaughan_crossing_rank_one hsub
        (fun r hr => (Nat.mem_primeFactors.mp hr).1.one_lt.le) h hhi
      have htne : t.Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        rw [he,Finset.prod_empty] at hlo
        exact hd.not_gt hlo
      obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp
        (le_antisymm hsize (Finset.one_le_card.mpr htne))
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr
        ⟨hsub (by simp), by simpa using And.intro hlo hhi⟩,rfl⟩
    · intro ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
      simpa [M,J] using hp
  have hsum : shadowDivisorWeight S (fun a => if D < a ∧ a ≤ A then 1 else 0) =
      ∑ t ∈ M, (-1 : ℚ)^t.card := by
    simp [shadowDivisorWeight,M,Finset.sum_filter]
  rw [owner_interval_lift hz ha, hsum,hM,Finset.sum_image (by
    intro a _ b _ he
    simpa using he)]
  simp [J,S]

/-- Each selected distinct label gets one unit. The assertion is used
only on rows with at least one selected pulse. -/
theorem interval_label_credit {A D z : ℕ} (hz : 1 < z) (hd : 1 ≤ D) (ha : D ≤ A)
    (E : Finset ℕ) (he : E.Nonempty)
    (h : ∀ p ∈ E, p ∈ z.primeFactors ∧ D < p ∧ p ≤ A ∧
      ∀ t ∈ (z/p).primeFactors, A < t*t ∧ A < p*t) :
    (E.card : ℚ) ≤ vaughanHigh z A + vaughanLow z D := by
  obtain ⟨p,hp⟩ := he
  have hs := interval_label_separation (h p hp).1 (h p hp).2.2.2
  rw [interval_separated_sum hz hd ha hs]
  have hsub : E ⊆ z.primeFactors.filter (fun t => D < t ∧ t ≤ A) := by
    intro t ht
    obtain ⟨hc,hl,hu,_⟩ := h t ht
    exact Finset.mem_filter.mpr ⟨hc,hl,hu⟩
  exact_mod_cast Finset.card_le_card hsub

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
