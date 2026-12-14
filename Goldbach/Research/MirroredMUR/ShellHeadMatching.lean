import Goldbach.Research.MirroredMUR.SquareTailPairBudget
import Goldbach.Research.MirroredMUR.BitmapRemainder
import Goldbach.Research.MirroredMUR.RailCofactorPrefix

/-! Match physical addresses across several allowed shifts. Each earlier
product consumes at most one matched endpoint on its own arm. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)

/-- A square-onset screen through a common upper address's square root
decodes every integer in the clip, including a prime equal to a source. -/
theorem scheduled_sqrt_clear_iff {n B : ℕ} (two : 2 ≤ n) (inside : n ≤ B) :
    scheduledHeadHits B.sqrt n = ∅ ↔ n.Prime := by
  rw [scheduled_head_empty]
  refine ⟨fun clear => ?_, fun prime => prime_clears_head prime _⟩
  by_contra composite
  have small : n.minFac*n.minFac ≤ n := by
    simpa only [sq] using Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le Nat.zero_lt_two two) composite
  exact clear _ (Nat.minFac_prime (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_lt_two two)))
    (Nat.le_sqrt.mpr (small.trans inside)) small (Nat.minFac_dvd n)

/-- Both earlier factors use one smaller square-root clock. This generates
the debit list without consulting the prime status of any shell endpoint. -/
theorem earlier_tail_from_two_clocks {width S : ℕ} (pos : 0 < width) (large : 4 ≤ S) :
    let C := shellSourceCutoff S
    let z := (2*S+1-C).sqrt
    earlierTailSources width S = (Finset.Ioc C S).filter (fun q =>
      q%2=1 ∧ scheduledHeadHits z q = ∅ ∧ scheduledHeadHits z (2*(S+1)-q) = ∅) := by
  intro C z
  have Cpos : 1 ≤ C := by
    have sq : (2*S+3).sqrt < S+1 := Nat.sqrt_lt.mpr (by nlinarith)
    dsimp [C,shellSourceCutoff]
    exact Nat.succ_le_of_lt (Nat.sub_pos_of_lt sq)
  ext q
  simp only [earlierTailSources, Finset.mem_filter, Finset.mem_Ioc,
    ForwardBitmapStepping.mem_frameWinners pos]
  change ((_ ∧ _ ∧ _) ∧ C < q ∧ q ≤ S ∧ q%2=1) ↔
    (C < q ∧ q ≤ S) ∧ q%2=1 ∧ _ ∧ _
  by_cases band : C < q ∧ q ≤ S
  · obtain ⟨lo,hi⟩ := band
    have hlo : C + 1 ≤ q := Nat.succ_le_of_lt lo
    have hsubB : 2*S+1-C+C = 2*S+1 := Nat.sub_add_cancel (by linarith)
    have hsubQ : 2*(S+1)-q+q = 2*(S+1) := Nat.sub_add_cancel (by linarith)
    have hq2 : 2 ≤ q := by linarith
    have hqhalf : q ≤ 2*(S+1)/2 := by
      rw [Nat.mul_div_right (S+1) Nat.zero_lt_two]
      exact hi.trans (Nat.le_succ S)
    have lc := scheduled_sqrt_clear_iff (n := q) (B := 2*S+1-C) hq2 (by linarith)
    have uc := scheduled_sqrt_clear_iff (n := 2*(S+1)-q) (B := 2*S+1-C) (by linarith) (by linarith)
    dsimp only [z]
    rw [lc,uc]
    exact ⟨fun h => ⟨⟨lo,hi⟩,h.2.2.2,h.1.2⟩,
      fun h => ⟨⟨⟨hq2,hqhalf⟩,h.2.2⟩,lo,hi,h.2.1⟩⟩
  · tauto

/-- On a clipped quotient row, appending the next prime to a complete
smaller-prime prefix deletes exactly the cofactors with that LPF. -/
theorem clipped_cofactor_promotion_lpf {W S A B q p r : ℕ} {D : Finset ℕ}
    (positive : 1 ≤ S) (prime : p.Prime) (smaller : ∀ ell, ell.Prime → ell < p → ell ∣ W)
    (old : r ∈ clippedCofactors D W S A B q) :
    r ∉ clippedCofactors D (W*p) S A B q ↔ r.minFac = p := by
  obtain ⟨interval,lo,hi,physical,cop⟩ := Finset.mem_filter.mp old
  have lower := (Finset.mem_Icc.mp interval).1
  have lpf := Nat.minFac_prime (Nat.ne_of_gt (by linarith : 1 < r))
  have floor : p ≤ r.minFac := by
    by_contra! before
    exact lpf.ne_one (Nat.dvd_one.mp (cop.gcd_eq_one ▸
      Nat.dvd_gcd (Nat.minFac_dvd r) (smaller _ lpf before)))
  have stays : r ∈ clippedCofactors D (W*p) S A B q ↔ ¬p ∣ r := by
    simp only [clippedCofactors, Finset.mem_filter, interval, lo, hi, physical,
      Nat.coprime_mul_iff_right, true_and]
    have fresh : r.Coprime p ↔ ¬p ∣ r := Nat.coprime_comm.trans prime.coprime_iff_not_dvd
    exact ⟨fun h => fresh.mp h.2, fun h => ⟨cop,fresh.mpr h⟩⟩
  rw [stays, not_not]
  exact ⟨fun hit => le_antisymm (Nat.minFac_le_of_dvd prime.two_le hit) floor,
    fun owner => owner ▸ Nat.minFac_dvd r⟩

/-- Every predicted deletion occurs on its scheduled physical product and
clears a false capacity charge when the appended prime is a head source. -/
theorem cofactor_lpf_deletion_on_product {W ws z S A B q p r : ℕ} {D : Finset ℕ}
    (positive : 1 ≤ S) (prime : p.Prime) (inHead : p ≤ z)
    (smaller : ∀ ell, ell.Prime → ell < p → ell ∣ W) (old : r ∈ clippedCofactors D W S A B q)
    (deleted : r ∉ clippedCofactors D (W*p) S A B q) :
    q*r ∈ D ∧ q*r ∉ LegendreClosure.LegendreSingleSquareShellCapstone.bp1RoughSurvivors ws z A B := by
  classical
  have owner := (clipped_cofactor_promotion_lpf positive prime smaller old).mp deleted
  have hit : p ∣ r := owner ▸ Nat.minFac_dvd r
  refine ⟨(Finset.mem_filter.mp old).2.2.2.1, fun live => ?_⟩
  exact (Finset.mem_filter.mp live).2.2.2 p prime inHead (dvd_mul_of_dvd_right hit q)

/-- Each arm can lose at most its own earlier source count even when the
matched sums lie on different target diagonals. -/
theorem matched_shell_head_budget {width L U : ℕ} (pos : 0 < width)
    (low : 4 ≤ L) (high : 4 ≤ U) (D : Finset ℕ) (f : ℕ → ℕ)
    (distinct : Set.InjOn f D) (lower : D ⊆ oddShellHead L)
    (upper : ∀ a ∈ D, f a ∈ oddShellHead U) :
    D.card ≤ (D.filter (fun a => a.Prime ∧ (f a).Prime)).card +
      (earlierTailSources width L).card + (earlierTailSources width U).card := by
  classical
  let wins := D.filter (fun a => a.Prime ∧ (f a).Prime)
  let lostL := D.filter (fun a => ¬a.Prime)
  let lostU := D.filter (fun a => ¬(f a).Prime)
  have cover : D ⊆ (wins ∪ lostL) ∪ lostU := by
    intro a ha
    simp only [wins,lostL,lostU, Finset.mem_union, Finset.mem_filter, ha, true_and]
    tauto
  have lbound : lostL.card ≤ (earlierTailSources width L).card := by
    rw [← earlier_tail_card, earlier_tail_addresses_eq pos low]
    exact Finset.card_le_card (fun a ha => Finset.mem_filter.mpr
      ⟨lower (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩)
  have ubound : lostU.card ≤ (earlierTailSources width U).card := by
    rw [← earlier_tail_card, earlier_tail_addresses_eq pos high]
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      exact Finset.mem_filter.mpr ⟨upper a (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
    · exact distinct.mono (Finset.filter_subset _ D)
  have a := Finset.card_le_card cover
  have b := Finset.card_union_le wins lostL
  have c := Finset.card_union_le (wins ∪ lostL) lostU
  change _ ≤ wins.card+_+_
  linarith

/-- A surplus in the strip of matched physical addresses bounds the least
even FTDM remainder at the original prescribed target. -/
theorem bitmap_slack_of_shell_matching {width L U P Q s K : ℕ} (pos : 0 < width)
    (low : 4 ≤ L) (high : 4 ≤ U) (hp : P.Prime) (h3 : 3 ≤ P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s ≤ Q+1)
    (D : Finset ℕ) (f : ℕ → ℕ) (distinct : Set.InjOn f D)
    (lower : D ⊆ oddShellHead L) (upper : ∀ a ∈ D, f a ∈ oddShellHead U)
    (strip : ∀ a ∈ D, a+f a ≤ P+3+2*s ∧ P+3+2*s ≤ a+f a+2*K)
    (room : (earlierTailSources width L).card+(earlierTailSources width U).card < D.card) :
    bitmapRemainder P s ≤ 2*K := by
  have mass := matched_shell_head_budget pos low high D f distinct lower upper
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (D.filter (fun a => a.Prime ∧ (f a).Prime)).card by linarith)
  obtain ⟨member,lp,up⟩ := Finset.mem_filter.mp ha
  obtain ⟨lo,hi⟩ := strip a member
  have oa := (Finset.mem_filter.mp (lower member)).2.1
  have ob := (Finset.mem_filter.mp (upper a member)).2.1
  have op := hp.eq_two_or_odd.resolve_left (Nat.ne_of_gt (by linarith : 2 < P))
  have hsub : P+3+2*s-(a+f a)+(a+f a) = P+3+2*s := Nat.sub_add_cancel lo
  have hab : (a+f a)%2 = 0 := by rw [Nat.add_mod, oa, ob]
  have hE : (P+3+2*s)%2 = 0 := by rw [Nat.add_mod (P+3) (2*s), Nat.add_mod P 3, op, Nat.mul_mod_right]
  have hdm : (P+3+2*s-(a+f a))%2 = 0 := by
    have h1 : (P+3+2*s-(a+f a)+(a+f a))%2 = 0 := by rw [hsub]; exact hE
    rw [Nat.add_mod, hab, Nat.add_zero, Nat.mod_mod] at h1
    exact h1
  have hdiv : 2*((P+3+2*s-(a+f a))/2) = P+3+2*s-(a+f a) := by
    have h := Nat.div_add_mod (P+3+2*s-(a+f a)) 2
    rw [hdm, Nat.add_zero] at h
    exact h
  have bound := (bitmap_remainder_optimal hp h3 next stop).2 a (f a)
    ((P+3+2*s-(a+f a))/2) lp up (by rw [hdiv, Nat.add_comm (a+f a)]; exact hsub)
  linarith

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
