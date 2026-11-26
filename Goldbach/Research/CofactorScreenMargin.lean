module

public import Goldbach.Research.PvenChannelPartition

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.CofactorScreenMargin

@[expose] public section

open OffsetTimingReciprocalWave

/-- Lower coordinates admitted by a test T whose upper mirror clears the cubic screen. -/
def screenedWindow (E z L B : ℕ) (T : ℕ → Prop) [DecidablePred T] : Finset ℕ :=
  (Finset.Icc L B).filter (fun p => T p ∧ 2 ≤ E-p ∧ z < (E-p).minFac)

/-- On the entire screened window the cofactor cap counts all timed strikes exactly. -/
theorem cofactor_card_eq_timed_card {E z L B d : ℕ} (T : ℕ → Prop) [DecidablePred T]
    (hL : L ≤ B) (hB : B ≤ E) (hcube : E < (z+1)^3) (hd : d ∈ hardMiddlePrimes E z) :
    (candidateCofactors E L B d T).card =
      (offsetTimedLowerFiber E (screenedWindow E z L B T) d).card := by
  obtain ⟨hdI, hdPr⟩ := Finset.mem_filter.mp hd
  have hzd := (Finset.mem_Icc.mp hdI).1
  apply le_antisymm
  · let C := candidateCofactors E L B d T
    have product_le {k : ℕ} (hk : k ∈ C) : d*k ≤ E-L := by
      obtain ⟨hi, _⟩ := Finset.mem_filter.mp hk
      simpa only [Nat.mul_comm k d] using
        (Nat.le_div_iff_mul_le hdPr.pos).mp (Finset.mem_Icc.mp hi).2
    apply Finset.card_le_card_of_injOn (fun k => E - d*k)
    · intro k hk
      obtain ⟨hi, hkPr, hlow, htest⟩ := Finset.mem_filter.mp hk
      have hdk := (Finset.mem_Icc.mp hi).1
      have hprod := product_le hk
      have hmirror := Nat.sub_sub_self (hprod.trans (Nat.sub_le E L))
      have hbound := Nat.sub_add_cancel (hprod.trans (Nat.sub_le E L))
      have hsubL := Nat.sub_add_cancel (hL.trans hB)
      have hsubB := Nat.sub_add_cancel hB
      have h₂ : 2 ≤ d*k := by nlinarith [hdPr.two_le, hkPr.two_le]
      have hmf := (LimitsAndBounds.GPFownershipRules.minFac_and_gpfOf_semiprime hdPr hkPr hdk).1
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, htest, ?_, ?_⟩, ?_, ?_⟩
      · rwa [hmirror]
      · simpa only [hmirror, hmf] using Nat.lt_of_succ_le hzd
      · rw [hmirror]
        exact dvd_mul_right d k
      · rw [hmirror, sq]
        exact Nat.mul_le_mul_left d hdk
    · intro a ha b hb he
      have h := congrArg (fun p => E-p) he
      change E-(E-d*a) = E-(E-d*b) at h
      rw [Nat.sub_sub_self ((product_le ha).trans (Nat.sub_le E L)),
        Nat.sub_sub_self ((product_le hb).trans (Nat.sub_le E L))] at h
      exact Nat.eq_of_mul_eq_mul_left hdPr.pos h
  · apply card_offsetTimedLowerFiber_le_cofactors _ T hdPr hB hcube
    intro p hp
    obtain ⟨hi, ht, h₂, hz⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, ht, h₂, hz⟩

/-- For the full clipped window, the difference between the prime-pair count and
the signed cofactor margin is exactly the number of surviving composite-composite slots.
A lower cutoff L of at least two ensures that every nonprime lower coordinate is composite. -/
theorem signed_margin_exact {E z L B : ℕ} (T : ℕ → Prop) [DecidablePred T]
    (hL : L ≤ B) (hB : B ≤ E) (hcube : E < (z+1)^3) :
    let W := screenedWindow E z L B T
    let P := W.filter Nat.Prime
    let C := W.filter (fun p => ¬ Nat.Prime (E-p))
    (P.card : ℤ) - (∑ d ∈ hardMiddlePrimes E z, (candidateCofactors E L B d T).card : ℕ) =
      ((P.filter (fun p => Nat.Prime (E-p))).card : ℤ) -
      ((C.filter (fun p => ¬ Nat.Prime p)).card : ℤ) := by
  let W := screenedWindow E z L B T
  let P := W.filter Nat.Prime
  let C := W.filter (fun p => ¬ Nat.Prime (E-p))
  have hi := offset_timing_lower_zero_slack_identity (E := E) W hcube (by
    intro p hp
    obtain ⟨_, _, h₂, hz⟩ := Finset.mem_filter.mp hp
    exact ⟨h₂, Nat.sub_le _ _, hz⟩)
  have hre := Finset.sum_congr (s₁ := hardMiddlePrimes E z) rfl
    (fun d hd => cofactor_card_eq_timed_card T hL hB hcube hd)
  have splitW := Finset.card_filter_add_card_filter_not (s := W) (fun p => Nat.Prime (E-p))
  have hcap : (∑ d ∈ hardMiddlePrimes E z, (candidateCofactors E L B d T).card) = C.card := by
    change _ + C.card = W.card at splitW
    linarith
  have splitP := Finset.card_filter_add_card_filter_not (s := P) (fun p => Nat.Prime (E-p))
  have splitC := Finset.card_filter_add_card_filter_not (s := C) Nat.Prime
  have common : P.filter (fun p => ¬ Nat.Prime (E-p)) = C.filter Nat.Prime := by
    ext p
    simp only [P, C, Finset.mem_filter]
    tauto
  rw [common] at splitP
  change (P.card : ℤ) - _ = _ - ((C.filter (fun p => ¬ Nat.Prime p)).card : ℤ)
  rw [hcap]
  change (P.card : ℤ) - C.card = ((P.filter (fun p => Nat.Prime (E-p))).card : ℤ) - _
  have hnat : P.card + (C.filter (fun p => ¬ Nat.Prime p)).card =
      (P.filter (fun p => Nat.Prime (E-p))).card + C.card := by linarith
  have hint : (P.card : ℤ) + ((C.filter (fun p => ¬ Nat.Prime p)).card : ℤ) =
      ((P.filter (fun p => Nat.Prime (E-p))).card : ℤ) + (C.card : ℤ) := by exact_mod_cast hnat
  linarith

/-- An owner screen through s keeps all prime seeds and all coordinates with no prime divisor at most s. -/
def passesOwnerScreen (s p : ℕ) : Prop := (p ≤ s ∧ Nat.Prime p) ∨ s < p.minFac

instance (s p : ℕ) : Decidable (passesOwnerScreen s p) := by
  unfold passesOwnerScreen
  infer_instance

theorem prime_passesOwnerScreen {p : ℕ} (hp : Nat.Prime p) (s : ℕ) : passesOwnerScreen s p := by
  unfold passesOwnerScreen
  rw [hp.minFac_eq]
  rcases le_or_gt p s with h | h
  · exact Or.inl ⟨h, hp⟩
  · exact Or.inr h

/-- On the carrier, screening through s removes precisely the slots in the composite
Pven channels through s. A prime is retained even at its own channel. -/
theorem passesOwnerScreen_iff_avoids_pven_channels {p E : ℕ} (h₂ : 2 ≤ p) (hE : p ≤ E) (s : ℕ) :
    passesOwnerScreen s p ↔
      ∀ q ≤ s, p ∉ ExactSpecies.PvenDefinitions.disjointOwnedCompositePven E q := by
  by_cases hp : Nat.Prime p
  · exact ⟨fun _ q _ => PvenChannelPartition.prime_outside_composite_owners hp E q,
      fun _ => prime_passesOwnerScreen hp s⟩
  · simp only [passesOwnerScreen, hp, and_false, false_or]
    constructor
    · intro hrough q hqs howned
      have he := ((PvenFlickerFTDMBridge.mem_owned_iff h₂ hE).mp howned).2
      exact hrough.not_ge (he.trans_le hqs)
    · intro h
      exact lt_of_not_ge (fun hle => h p.minFac hle
        ((PvenFlickerFTDMBridge.mem_owned_iff h₂ hE).mpr ⟨hp, rfl⟩))

/-- The prime sources are independent of the owner cutoff. All loss in the signed
margin comes from two composite endpoints, with the lower endpoint rough through s. -/
theorem owner_margin_exact {E z L B : ℕ} (T : ℕ → Prop) [DecidablePred T] (s : ℕ)
    (hL : L ≤ B) (hB : B ≤ E) (hcube : E < (z+1)^3) :
    let W := screenedWindow E z L B T
    let P := W.filter Nat.Prime
    (P.card : ℤ) - (∑ d ∈ hardMiddlePrimes E z,
      (candidateCofactors E L B d (fun p => T p ∧ passesOwnerScreen s p)).card : ℕ) =
      ((P.filter (fun p => Nat.Prime (E-p))).card : ℤ) -
      ((W.filter (fun p => ¬ Nat.Prime (E-p) ∧ ¬ Nat.Prime p ∧ s < p.minFac)).card : ℤ) := by
  let W := screenedWindow E z L B T
  let W' := screenedWindow E z L B (fun p => T p ∧ passesOwnerScreen s p)
  have hwin : W' = W.filter (passesOwnerScreen s) := by
    ext p
    simp only [W', W, screenedWindow, Finset.mem_filter]
    tauto
  have hprime : W'.filter Nat.Prime = W.filter Nat.Prime := by
    ext p
    simp only [hwin, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,prime_passesOwnerScreen h.2 s⟩,h.2⟩⟩
  have hcomp : (W'.filter (fun p => ¬ Nat.Prime (E-p))).filter (fun p => ¬ Nat.Prime p) =
      W.filter (fun p => ¬ Nat.Prime (E-p) ∧ ¬ Nat.Prime p ∧ s < p.minFac) := by
    ext p
    simp only [hwin, Finset.mem_filter, passesOwnerScreen]
    tauto
  have h := signed_margin_exact (fun p => T p ∧ passesOwnerScreen s p) hL hB hcube
  dsimp only at h ⊢
  rw [show screenedWindow E z L B (fun p => T p ∧ passesOwnerScreen s p) = W' from rfl,
    hprime, hcomp] at h
  exact h

/-- Lower composite cofactors that can contribute to the difference from the true pair count. -/
def lossCofactors (E B z r : ℕ) : Finset ℕ :=
  (Finset.Icc r (B/r)).filter (fun t => Nat.Prime t ∧ z < (E-r*t).minFac)

/-- After the lower cube cutoff, each lost slot has a lower prime owner in (s,sqrt B]
and a prime cofactor t whose mirror E-r*t survives the upper roughness test. -/
theorem loss_le_sum_over_lower_owners {E z L B s : ℕ} (T : ℕ → Prop) [DecidablePred T]
    (hL : 2 ≤ L) (hcube : B < (s+1)^3) :
    ((screenedWindow E z L B T).filter
      (fun p => ¬ Nat.Prime (E-p) ∧ ¬ Nat.Prime p ∧ s < p.minFac)).card ≤
      ∑ r ∈ hardMiddlePrimes B s, (lossCofactors E B z r).card := by
  let C := (screenedWindow E z L B T).filter
    (fun p => ¬ Nat.Prime (E-p) ∧ ¬ Nat.Prime p ∧ s < p.minFac)
  let F := fun r => (lossCofactors E B z r).image (fun t => r*t)
  have hsub : C ⊆ (hardMiddlePrimes B s).biUnion F := by
    intro p hp
    obtain ⟨hw, _, hnp, hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi, _, _, hz⟩ := Finset.mem_filter.mp hw
    obtain ⟨hl, hb⟩ := Finset.mem_Icc.mp hi
    obtain ⟨r,t,hr,ht,hsr,hrt,hprod,_⟩ :=
      subcubic_semiprime_factorization (hL.trans hl) hs hb hcube hnp
    have hrtB : r*t ≤ B := hprod ▸ hb
    have hrB := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left r hrt).trans hrtB)
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsr, hrB⟩, hr⟩,
      Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrt, ?_⟩,
      ht, hprod ▸ hz⟩, hprod.symm⟩⟩
    exact (Nat.le_div_iff_mul_le hr.pos).mpr ((Nat.mul_comm t r) ▸ hrtB)
  exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
    (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))

/-- No lower composite survives once the lower owners reach the square-root horizon. -/
theorem loss_empty_at_sqrt {E z L B s : ℕ} (T : ℕ → Prop) [DecidablePred T]
    (hL : 2 ≤ L) (hs : B.sqrt ≤ s) :
    (screenedWindow E z L B T).filter
      (fun p => ¬ Nat.Prime (E-p) ∧ ¬ Nat.Prime p ∧ s < p.minFac) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hw, _, hnp, hrough⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi, _⟩ := Finset.mem_filter.mp hw
  obtain ⟨hl, hb⟩ := Finset.mem_Icc.mp hi
  have hsq := (Nat.minFac_sq_le_self (by linarith : 0 < p) hnp).trans hb
  have hmin : p.minFac ≤ B.sqrt := Nat.le_sqrt.mpr (by simpa only [sq] using hsq)
  exact hrough.not_ge (hmin.trans hs)

end
end ExactFlickerTheorem.Goldbach.Research.CofactorScreenMargin
