import Goldbach.Research.PairedContinuation.PrimorialWaveSteps

/-! The physical union of the future owner rows counts obstructed positions.
Below the cube of the first future prime, every obstructed endpoint has one
proper future owner. This also applies to a bank clipped to a primorial copy. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WaveOwnerCount

open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator (smallRootSurvivorSetRQ rawFutureStrikeBudgetTQ)
open Topologies.Domains.PvenDomains (detectionZeroSupport c04_prime_iff_unit_terminal)
open Topologies.Domains.NaturalNumbers (isqrtExec_eq_sqrt)

def futureSources (Q H : ℕ) := (Finset.Icc (Q+1) H.sqrt).filter Nat.Prime

def ownerRows (S : Finset ℕ) (p : ℕ) := S.filter fun n => p*p ≤ n ∧ p ∣ n

private theorem proper_composite {p n : ℕ} (hp : p.Prime) (hs : p*p ≤ n) (hd : p ∣ n) :
    ¬n.Prime := by
  intro hn
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hn).mp hd
  nlinarith [hp.two_le]

/-- The local Pven head preserves an odd prime seed and excludes each
proper strike at the square onset of a source through Q. -/
theorem mem_head {n Q L H : ℕ} :
    n ∈ smallRootSurvivorSetRQ Q L H ↔ n ∈ Finset.Icc L H ∧ 2 ≤ n ∧ n%2 = 1 ∧
      ∀ p, 3 ≤ p → p ≤ Q → p.Prime → ¬(p*p ≤ n ∧ p ∣ n) := by
  simp only [smallRootSurvivorSetRQ, Finset.mem_filter, Bool.and_eq_true, Nat.ble_eq,
    beq_iff_eq, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hI,⟨hn,ho⟩,h⟩
    refine ⟨hI,hn,ho,fun p h3 hp hpr hit => ?_⟩
    exact h p ⟨⟨⟨h3,hp⟩,Finset.eq_empty_iff_forall_notMem.mp
      ((c04_prime_iff_unit_terminal hpr.two_le).1.mp hpr)⟩,
      hit.1,Nat.mod_eq_zero_of_dvd hit.2⟩
  · rintro ⟨hI,hn,ho,h⟩
    refine ⟨hI,⟨hn,ho⟩,fun p hit => ?_⟩
    obtain ⟨⟨⟨h3,hq⟩,hzero⟩,hs,hd⟩ := hit
    exact h p h3 hq ((c04_prime_iff_unit_terminal (Nat.le_trans (Nat.le_succ 2) h3)).1.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr hzero))
      ⟨hs,Nat.dvd_of_mod_eq_zero hd⟩

private theorem least_future {Q L H n : ℕ} (h : n ∈ smallRootSurvivorSetRQ Q L H)
    (hc : ¬n.Prime) : n.minFac ∈ futureSources Q H := by
  obtain ⟨hI,hn,ho,hh⟩ := mem_head.mp h
  have hp := Nat.minFac_prime (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_lt_two hn))
  have hd := Nat.minFac_dvd n
  have hsq := Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) hc
  have h3 : 3 ≤ n.minFac := by
    have h2 := hp.two_le
    have hne : n.minFac ≠ 2 := fun he =>
      Nat.one_ne_zero (ho.symm.trans (Nat.mod_eq_zero_of_dvd (he ▸ hd : 2 ∣ n)))
    exact Nat.succ_le_of_lt (lt_of_le_of_ne h2 (Ne.symm hne))
  have hl : Q < n.minFac := by
    by_contra! low
    exact hh _ h3 low hp ⟨by simpa only [sq] using hsq,hd⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, Nat.le_sqrt.mpr ?_⟩,hp⟩
  exact (by simpa only [sq] using hsq : n.minFac*n.minFac ≤ n).trans (Finset.mem_Icc.mp hI).2

/-- At any head cutoff, the union on any specified subset of the surviving
addresses is exactly its composites. Every later source through sqrt(H) is read. -/
theorem future_union {Q L H : ℕ} {S : Finset ℕ} (hs : S ⊆ smallRootSurvivorSetRQ Q L H) :
    (futureSources Q H).biUnion (ownerRows S) = S.filter (fun n => ¬n.Prime) := by
  ext n
  constructor
  · intro h
    obtain ⟨p,hp,hn⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hn,hon,hd⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn,proper_composite (Finset.mem_filter.mp hp).2 hon hd⟩
  · intro h
    obtain ⟨hn,hc⟩ := Finset.mem_filter.mp h
    have hh := (mem_head.mp (hs hn)).2.1
    have hsq := Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le Nat.zero_lt_two hh) hc
    exact Finset.mem_biUnion.mpr ⟨n.minFac,least_future (hs hn) hc,Finset.mem_filter.mpr
      ⟨hn,by simpa only [sq] using hsq,Nat.minFac_dvd n⟩⟩

private theorem unique_future {Q L H z p n : ℕ} (hn : n ∈ smallRootSurvivorSetRQ Q L H)
    (hz : IsNextPrimeAboveCutoff Q z) (hsize : H < z^3) (hp : p ∈ futureSources Q H)
    (hsq : p*p ≤ n) (hd : p ∣ n) : n.minFac = p := by
  have hpr := (Finset.mem_filter.mp hp).2
  have hc := proper_composite hpr hsq hd
  obtain ⟨hI,hn2,_⟩ := mem_head.mp hn
  obtain ⟨hm,hmpr⟩ := Finset.mem_filter.mp (least_future hn hc)
  have hlow := (Finset.mem_Icc.mp hm).1
  have hr : z ≤ n.minFac := le_of_not_gt fun h => hz.2.2 _ hlow h hmpr
  obtain ⟨k,hnk⟩ := hd
  have hk : p ≤ k := Nat.le_of_mul_le_mul_left (hnk ▸ hsq) hpr.pos
  have hpd : p ∣ n := ⟨k,hnk⟩
  have hzp := hr.trans (Nat.minFac_le_of_dvd hpr.two_le hpd)
  have hkpr : k.Prime := by
    by_contra hkc
    have hk2 := hpr.two_le.trans hk
    have hkm := Nat.minFac_prime (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_lt_two hk2))
    have hdkn : k.minFac ∣ n := (Nat.minFac_dvd k).trans (hnk ▸ dvd_mul_left k p)
    have hzk := hr.trans (Nat.minFac_le_of_dvd hkm.two_le hdkn)
    have hkz := (Nat.pow_le_pow_left hzk 2).trans
      (Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le Nat.zero_lt_two hk2) hkc)
    have hprod := Nat.mul_le_mul hzp hkz
    have hhi := (Finset.mem_Icc.mp hI).2
    nlinarith [hprod]
  rw [hnk]
  exact (LimitsAndBounds.GPFownershipRules.minFac_and_gpfOf_semiprime hpr hkpr hk).1

/-- On a subcubic window, the raw future hits form disjoint LPF fibers
even after selecting an arbitrary subset S of physical surviving endpoints. -/
theorem subcubic_mass {Q L H z : ℕ} {S : Finset ℕ} (hs : S ⊆ smallRootSurvivorSetRQ Q L H)
    (hz : IsNextPrimeAboveCutoff Q z) (hsize : H < z^3) :
    (S.filter Nat.Prime).card + ∑ p ∈ futureSources Q H, (ownerRows S p).card = S.card := by
  let C := S.filter fun n => ¬n.Prime
  have hm : (↑C : Set ℕ).MapsTo Nat.minFac (futureSources Q H) := by
    intro n hn
    obtain ⟨hn,hc⟩ := Finset.mem_filter.mp hn
    exact least_future (hs hn) hc
  have hcount := Finset.card_eq_sum_card_fiberwise hm
  have hf (p : ℕ) (hp : p ∈ futureSources Q H) : (C.filter fun n => n.minFac = p) = ownerRows S p := by
    ext n
    constructor
    · intro h
      obtain ⟨hn,hp'⟩ := Finset.mem_filter.mp h
      obtain ⟨hn,hc⟩ := Finset.mem_filter.mp hn
      have h2 := (mem_head.mp (hs hn)).2.1
      rw [← hp']
      have hsq := Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le Nat.zero_lt_two h2) hc
      exact Finset.mem_filter.mpr ⟨hn,by simpa only [sq] using hsq,Nat.minFac_dvd n⟩
    · intro h
      obtain ⟨hn,hon,hd⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hn,proper_composite (Finset.mem_filter.mp hp).2 hon hd⟩,
        unique_future (hs hn) hz hsize hp hon hd⟩
  rw [← Finset.sum_congr rfl (fun p hp => congrArg Finset.card (hf p hp)), ← hcount]
  exact Finset.card_filter_add_card_filter_not ..

/-- The native raw budget is an exact odd-prime count under the strict
cube bound, with its original Pven domain and the complete square-root tail. -/
theorem native_rq_tq_exact {Q L H z : ℕ} (hz : IsNextPrimeAboveCutoff Q z) (hsize : H < z^3) :
    (smallRootSurvivorSetRQ Q L H).card - rawFutureStrikeBudgetTQ Q L H =
      ((Finset.Icc L H).filter fun n => n%2 = 1 ∧ n.Prime).card := by
  let R := smallRootSurvivorSetRQ Q L H
  have heq : (R.filter Nat.Prime) = (Finset.Icc L H).filter (fun n => n%2 = 1 ∧ n.Prime) := by
    ext n
    simp only [R, Finset.mem_filter, mem_head]
    constructor
    · rintro ⟨⟨hi,_,ho,_⟩,hp⟩
      exact ⟨hi,ho,hp⟩
    · rintro ⟨hi,ho,hp⟩
      exact ⟨⟨hi,hp.two_le,ho,fun _ _ _ hpr h => proper_composite hpr h.1 h.2 hp⟩,hp⟩
  have hmass := subcubic_mass (S := R) (L := L) (H := H) (Q := Q) Finset.Subset.rfl hz hsize
  have hbudget : rawFutureStrikeBudgetTQ Q L H = ∑ p ∈ futureSources Q H, (ownerRows R p).card := by
    unfold rawFutureStrikeBudgetTQ futureSources
    rw [isqrtExec_eq_sqrt]
    apply Finset.sum_congr _ ?_
    · ext p
      simp only [Finset.mem_filter, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
      constructor
      · rintro ⟨hi,hp,hs⟩
        exact ⟨hi,(c04_prime_iff_unit_terminal hp).1.mpr hs⟩
      · rintro ⟨hi,hp⟩
        exact ⟨hi,hp.two_le,(c04_prime_iff_unit_terminal hp.two_le).1.mp hp⟩
    · intro p _
      congr 1
  rw [← heq,hbudget]
  change R.card - _ = _
  exact Nat.sub_eq_of_eq_add hmass.symm

/-- The donor is a certified prime B-d, so every remaining loss belongs
to its reflected address i+d. This counts successful donor rows with
their labels, including a donor whose complement is the larger prime. -/
theorem boundary_bank_balance {W B i Q L H z : ℕ} (hW : 0 < W) (D : Finset ℕ)
    (bank : ∀ d ∈ D, d ≤ B ∧ (B-d).Prime ∧ i+d ∈ smallRootSurvivorSetRQ Q L H)
    (hz : IsNextPrimeAboveCutoff Q z) (hsize : H < z^3) :
    (D.filter (fun d => min (B-d) (i+d) ∈ FlickerFTDMTransmission.frameWinners W (B+i))).card +
      ∑ p ∈ futureSources Q H, (D.filter (fun d => p*p ≤ i+d ∧ p ∣ i+d)).card = D.card := by
  let S := D.image (fun d => i+d)
  have inj : Function.Injective (fun d : ℕ => i+d) := fun _ _ h => Nat.add_left_cancel h
  have sub : S ⊆ smallRootSurvivorSetRQ Q L H := by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hn
    exact (bank _ hd).2.2
  have count (P : ℕ → Prop) [DecidablePred P] :
      (S.filter P).card = (D.filter fun d => P (i+d)).card := by
    have hset : S.filter P = (D.filter fun d => P (i+d)).image (fun d => i+d) := by
      ext n
      simp only [S,Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨⟨d,hd,rfl⟩,hp⟩
        exact ⟨d,⟨hd,hp⟩,rfl⟩
      · rintro ⟨d,⟨hd,hp⟩,rfl⟩
        exact ⟨⟨d,hd,rfl⟩,hp⟩
    rw [hset, Finset.card_image_of_injective _ inj]
  have hits := Finset.filter_congr (s := D) (fun d hd =>
    PrimorialWaveSteps.boundary_winner (i := i) hW (bank d hd).1 (bank d hd).2.1)
  have h := subcubic_mass sub hz hsize
  rw [count Nat.Prime, show S.card = D.card from Finset.card_image_of_injective _ inj] at h
  rw [hits]
  convert h using 2
  apply Finset.sum_congr rfl
  intro p _
  exact (count (fun n => p*p ≤ n ∧ p ∣ n)).symm

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WaveOwnerCount
