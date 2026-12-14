import Goldbach.Research.MirroredMUR.QuarterWindow
import Goldbach.Research.PairedContinuation.TwoSourceReplay

/-! Source, depth and arm at each physical FTDM address. Proper-source labels
give an exact obstruction count on any finite selection of lower addresses. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open FlickerFTDMTransmission (transmit receive receive_transmit transmitted_sources
  pairedRead pairedRead_at frameWinners)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open Topologies.Domains.ExactExponentDomains_PrimeEx
  (mem_primeDivisorSupport_iff eDepthExec eDepthExec_spec)
open ForwardBitmapStepping (mem_frameWinners)

/-- The prime support and exact depths emitted at one quotient/remainder address,
including the residual prime recovered from the quotient. -/
def sourceDepths (A n : ℕ) : Finset (ℕ × ℕ) :=
  let f := transmit A (n/A) (n%A)
  let t := n/f.peeledDivisor
  (f.support t).image fun p => (p,f.depth t p)

/-- The two frames used for the profiles give the very same received species
and metadata as the ordinary paired read. -/
theorem profile_frames_at {A E a : ℕ} (hA : 0<A) (ha : a≤E) :
    (receive A (transmit A (a/A) (a%A)),
      receive A (transmit A ((E-a)/A) ((E-a)%A))) =
    pairedRead A E (readTDMBurauState A a) := by
  rw [pairedRead_at hA ha, receive_transmit, receive_transmit, Nat.div_add_mod, Nat.div_add_mod]

theorem mem_sourceDepths {A n p d : ℕ} (hn : 2≤n) :
    (p,d) ∈ sourceDepths A n ↔ p.Prime ∧ p ∣ n ∧ d=eDepthExec n p := by
  have h := transmitted_sources (A := A) (j := n/A) (b := n%A)
    (by simpa only [Nat.div_add_mod] using hn)
  simp only [Nat.div_add_mod] at h
  obtain ⟨support,depth⟩ := h
  dsimp only [sourceDepths]
  rw [support]
  have hn1 : 1 ≤ n := by linarith
  constructor
  · rintro h
    obtain ⟨q,hq,hpair⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
    exact ⟨((mem_primeDivisorSupport_iff hn1).mp hq).1,
      ((mem_primeDivisorSupport_iff hn1).mp hq).2,depth q hq⟩
  · rintro ⟨hp,hdiv,rfl⟩
    have hq := (mem_primeDivisorSupport_iff hn1).mpr ⟨hp,hdiv⟩
    exact Finset.mem_image.mpr ⟨p,hq,Prod.ext rfl (depth p hq)⟩

/-- Sum tags distinguish lower and upper incidences of the same prime. -/
def physicalStrikes (A E a : ℕ) : Finset ((ℕ × ℕ) ⊕ (ℕ × ℕ)) :=
  (sourceDepths A a).disjSum (sourceDepths A (E-a))

/-- Count or query complete strike profiles within a chosen ordered species cell. -/
theorem rowCell_profile_partition (A E : ℕ) (C : Finset ℕ) (l u) :
    let T := rowCell A E C l u
    T.card = ∑ J ∈ T.image (physicalStrikes A E),
      (T.filter (fun a => physicalStrikes A E a = J)).card := by
  intro T
  exact Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_image_of_mem _ ha)

theorem threshold_from_profile {A n p e : ℕ} (hn : 2≤n) (hp : p.Prime) (he : 0<e) :
    (∃ d, (p,d) ∈ sourceDepths A n ∧ e≤d) ↔ p^e ∣ n := by
  obtain ⟨power,maximal⟩ := eDepthExec_spec (by linarith : 1≤n) hp.two_le
  constructor
  · rintro ⟨d,hit,le⟩
    rw [(mem_sourceDepths hn |>.mp hit).2.2] at le
    exact (pow_dvd_pow p le).trans power
  · intro hit
    have le : e≤eDepthExec n p := by
      by_contra! bad
      exact maximal ((pow_dvd_pow p bad).trans hit)
    exact ⟨_,(mem_sourceDepths hn).mpr ⟨hp,(dvd_pow_self p he.ne').trans hit,rfl⟩,le⟩

theorem exact_depth_iff {A n p e : ℕ} (hn : 2≤n) (hp : p.Prime) (he : 0<e) :
    (p,e) ∈ sourceDepths A n ↔ p^e ∣ n ∧ ¬p^(e+1) ∣ n := by
  constructor
  · intro hit
    rw [((mem_sourceDepths hn).mp hit).2.2]
    exact eDepthExec_spec (by linarith) hp.two_le
  · rintro ⟨hit,last⟩
    obtain ⟨d,found,lo⟩ := (threshold_from_profile (A := A) hn hp he).mpr hit
    have hi : d≤e := by
      by_contra! above
      exact last ((threshold_from_profile hn hp (Nat.succ_pos e)).mp ⟨d,found,above⟩)
    rwa [le_antisymm hi lo] at found

open scoped Classical in
/-- Arbitrarily many requested powers, including repetitions of a base at
different depths. Each empty lcm is 1. The carrier may have holes. -/
theorem overlap_addresses {A E : ℕ} (C : Finset ℕ) (L U : Finset (ℕ × ℕ))
    (fit : ∀ a ∈ C, 2≤a ∧ 2≤E-a)
    (hl : ∀ t ∈ L, t.1.Prime ∧ 0<t.2) (hu : ∀ t ∈ U, t.1.Prime ∧ 0<t.2) :
    C.filter (fun a =>
      (∀ t ∈ L, ∃ d, (t.1,d) ∈ sourceDepths A a ∧ t.2≤d) ∧
      (∀ t ∈ U, ∃ d, (t.1,d) ∈ sourceDepths A (E-a) ∧ t.2≤d)) =
    C.filter (fun a => L.lcm (fun t => t.1^t.2) ∣ a ∧ U.lcm (fun t => t.1^t.2) ∣ E-a) := by
  classical
  apply Finset.filter_congr
  intro a ha
  simp only [Finset.lcm_dvd_iff]
  exact and_congr
    (forall_congr' fun i => forall_congr' fun hi =>
      threshold_from_profile (fit a ha).1 (hl i hi).1 (hl i hi).2)
    (forall_congr' fun i => forall_congr' fun hi =>
      threshold_from_profile (fit a ha).2 (hu i hi).1 (hu i hi).2)

def sourceBases (A n : ℕ) : Finset ℕ := (sourceDepths A n).image Prod.fst

theorem mem_sourceBases {A n p : ℕ} (hn : 2≤n) :
    p ∈ sourceBases A n ↔ p.Prime ∧ p ∣ n := by
  constructor
  · intro hit
    obtain ⟨⟨q,d⟩,hd,rfl⟩ := Finset.mem_image.mp hit
    exact ⟨((mem_sourceDepths hn).mp hd).1,((mem_sourceDepths hn).mp hd).2.1⟩
  · rintro ⟨hp,div⟩
    exact Finset.mem_image.mpr ⟨(p,eDepthExec n p),(mem_sourceDepths hn).mpr ⟨hp,div,rfl⟩,rfl⟩

def properSources (A n : ℕ) : Finset ℕ := (sourceBases A n).filter fun p => p*p≤n

theorem properSources_empty_iff {A n : ℕ} (hn : 2≤n) :
    properSources A n = ∅ ↔ n.Prime := by
  constructor
  · intro empty
    by_contra composite
    have hit : n.minFac ∈ properSources A n := Finset.mem_filter.mpr
      ⟨(mem_sourceBases hn).mpr ⟨Nat.minFac_prime (by linarith),Nat.minFac_dvd n⟩,
        by simpa only [sq] using Nat.minFac_sq_le_self (by linarith : 0<n) composite⟩
    rw [empty] at hit
    exact Finset.notMem_empty _ hit
  · intro prime
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hit
    obtain ⟨src,onset⟩ := Finset.mem_filter.mp hit
    obtain ⟨hp,div⟩ := (mem_sourceBases hn).mp src
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime).mp div
    nlinarith [hp.two_le]

def properLabels (A E a : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (properSources A a).disjSum (properSources A (E-a))

/-- Split rowwise overlap credit into repeated arm labels of the same source
and the credit among distinct sources. Each shared source is credited once. -/
theorem split_overlap_credit (A E a : ℕ) :
    let L := properSources A a
    let U := properSources A (E-a)
    (properLabels A E a).card-1 = (L ∩ U).card + ((L ∪ U).card-1) := by
  intro L U
  have eqn := Finset.card_union_add_card_inter L U
  have bound : (L ∩ U).card ≤ (L ∪ U).card :=
    Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)
  rw [properLabels,Finset.card_disjSum]
  change L.card+U.card-1 = _
  rw [← eqn]
  rcases Nat.eq_zero_or_pos (L ∪ U).card with h0 | hpos
  · have hi0 : (L ∩ U).card = 0 := by linarith
    simp [h0, hi0]
  · have h1 : 1 ≤ (L ∪ U).card := hpos
    rw [Nat.add_comm (L ∪ U).card, Nat.add_sub_assoc h1]

/-- Shared proper sources on the lower bank are precisely the target divisors
at their placed lower multiples from square onset onward. -/
theorem shared_proper_iff {A E a p : ℕ} (lo : 2≤a) (hi : a≤E/2) :
    p∈properSources A a ∩ properSources A (E-a) ↔
      p.Prime ∧ p∣E ∧ p∣a ∧ p*p≤a := by
  have haE : a ≤ E := hi.trans (Nat.div_le_self E 2)
  have h2a : a * 2 ≤ E := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hi
  have ha_le : a ≤ E - a := by linarith [Nat.sub_add_cancel haE]
  simp only [Finset.mem_inter,properSources,Finset.mem_filter,mem_sourceBases lo,
    mem_sourceBases (lo.trans ha_le)]
  constructor
  · rintro ⟨⟨⟨hp,da⟩,onset⟩,⟨⟨_,du⟩,_⟩⟩
    have sum := dvd_add du da
    rw [Nat.sub_add_cancel haE] at sum
    exact ⟨hp,sum,da,onset⟩
  · rintro ⟨hp,de,da,onset⟩
    exact ⟨⟨⟨hp,da⟩,onset⟩,⟨⟨hp,Nat.dvd_sub de da⟩,onset.trans ha_le⟩⟩

/-- Every selected prime dividing E gives explicit overlap credit at its
multiples. Several shared primes at one address can all be credited safely. -/
theorem target_divisor_credit {A E : ℕ} (C Q : Finset ℕ)
    (fit : ∀ a ∈ C, 2≤a ∧ a≤E/2) (owners : ∀ p ∈ Q, p.Prime ∧ p∣E) :
    (∑ p ∈ Q, (C.filter (fun a => p∣a ∧ p*p≤a)).card) ≤
      ∑ a ∈ C, ((properLabels A E a).card-1) := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a ha
  rw [← Finset.card_filter]
  have sub : Q.filter (fun p => p∣a ∧ p*p≤a) ⊆
      properSources A a ∩ properSources A (E-a) := by
    intro p hp
    obtain ⟨hq,da,onset⟩ := Finset.mem_filter.mp hp
    exact (shared_proper_iff (fit a ha).1 (fit a ha).2).mpr
      ⟨(owners p hq).1,(owners p hq).2,da,onset⟩
  exact (Finset.card_le_card sub).trans (by rw [split_overlap_credit]; exact Nat.le_add_right ..)

/-- Subtraction-free identity for natural cardinalities. Columns are individual
arm/source labels. A row of multiplicity m returns exactly m-1 units of credit. -/
theorem all_strike_balance {A E : ℕ} (hA : 0<A) (C : Finset ℕ)
    (fit : ∀ a ∈ C, 2≤a ∧ a≤E/2) :
    let f := properLabels A E
    (C ∩ frameWinners A E).card +
      ∑ label ∈ C.biUnion f, (C.filter (fun a => label ∈ f a)).card =
    C.card + ∑ a ∈ C, ((f a).card-1) := by
  intro f
  have wins : C ∩ frameWinners A E = C.filter (fun a => (f a).card=0) := by
    ext a
    simp only [Finset.mem_inter,Finset.mem_filter,mem_frameWinners hA,and_congr_right_iff]
    intro ha
    obtain ⟨lo,hi⟩ := fit a ha
    have haE : a ≤ E := hi.trans (Nat.div_le_self E 2)
    have h2a : a * 2 ≤ E := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hi
    have h2sub : 2 ≤ E - a := by linarith [Nat.sub_add_cancel haE]
    simp [lo,hi,f,properLabels,properSources_empty_iff lo,
      properSources_empty_iff h2sub]
  have cost : (∑ label ∈ C.biUnion f, (C.filter (fun a => label ∈ f a)).card) =
      ∑ a ∈ C, (f a).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.card_filter]
    congr 1
    ext p
    exact ⟨fun hp => (Finset.mem_filter.mp hp).2,
      fun hp => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a,ha,hp⟩,hp⟩⟩
  rw [wins,Finset.card_filter,cost,← Finset.sum_add_distrib]
  calc
    _ = ∑ a ∈ C, (1+((f a).card-1)) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h0 : (f a).card = 0
      · simp [h0]
      · have hpos : 1 ≤ (f a).card := Nat.pos_of_ne_zero h0
        simp only [h0, ↓reduceIte, Nat.zero_add]
        exact (Nat.add_sub_of_le hpos).symm
    _ = _ := by simp [Finset.sum_add_distrib]

open PairedContinuation.TwoSourceReplay (address strikes clearCopies chargedCopies mem_phases_iff)

def replaySources (A E a : ℕ) (P : Finset ℕ) : Finset ℕ :=
  P.filter fun q => q∈sourceBases A a ∨ q∈sourceBases A (E-a)

/-- Least-source charging in the historical raw-divisibility replay is a
pointwise projection of the physical profiles on the same prime list. -/
theorem charged_copy_iff_least {A E x W N j p : ℕ} (P : Finset ℕ)
    (primes : ∀ q ∈ P, q.Prime) (hp : p∈P)
    (lo : 2≤address x W j) (hi : 2≤E-address x W j) :
    let a := address x W j
    let S := replaySources A E a P
    j ∈ chargedCopies E x W N (fun q => P.filter (· < q)) p ↔
      j<N ∧ p∈S ∧ ∀ q ∈ S, p≤q := by
  intro a S
  have fire (q : ℕ) (hq : q∈P) : j ∈ strikes E x W N q ↔ j<N ∧ q∈S := by
    simp only [strikes,Finset.mem_filter,Finset.mem_range,
      mem_phases_iff (Nat.le_of_lt (Nat.lt_of_sub_pos (lt_of_lt_of_le Nat.zero_lt_two hi))),
      S,replaySources,mem_sourceBases lo,mem_sourceBases hi,hq,primes q hq,true_and,a]
  constructor
  · intro h
    obtain ⟨atRow,noEarlier⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hj,hpS⟩ := (fire p hp).mp atRow
    refine ⟨hj,hpS,?_⟩
    intro q hqS
    have hq := (Finset.mem_filter.mp hqS).1
    by_contra! lt
    exact noEarlier (Finset.mem_biUnion.mpr
      ⟨q,Finset.mem_filter.mpr ⟨hq,lt⟩,(fire q hq).mpr ⟨hj,hqS⟩⟩)
  · rintro ⟨hj,hpS,least⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(fire p hp).mpr ⟨hj,hpS⟩,?_⟩
    intro earlier
    obtain ⟨q,prior,hit⟩ := Finset.mem_biUnion.mp earlier
    obtain ⟨hq,lt⟩ := Finset.mem_filter.mp prior
    exact lt.not_ge (least q ((fire q hq).mp hit).2)

/-- The historical survivor and charged sets agree copy by copy with the empty
and least-source cells, so their cardinal projection gives exactly the old replay. -/
theorem replay_projection {A E x W N : ℕ} (P : Finset ℕ) (primes : ∀ q ∈ P, q.Prime)
    (fit : ∀ j<N, 2≤address x W j ∧ 2≤E-address x W j) :
    let S := fun j => replaySources A E (address x W j) P
    clearCopies E x W N P = (Finset.range N).filter (fun j => S j=∅) ∧
      ∀ p ∈ P, chargedCopies E x W N (fun q => P.filter (· < q)) p =
        (Finset.range N).filter (fun j => p∈S j ∧ ∀ q ∈ S j, p≤q) := by
  intro S
  have raw {j q : ℕ} (hj : j<N) (hq : q∈P) : j∈strikes E x W N q ↔ q∈S j := by
    obtain ⟨lo,hi⟩ := fit j hj
    simp only [strikes,Finset.mem_filter,Finset.mem_range,hj,
      mem_phases_iff (Nat.le_of_lt (Nat.lt_of_sub_pos (lt_of_lt_of_le Nat.zero_lt_two hi))),
      S,replaySources,mem_sourceBases lo,
      mem_sourceBases hi,hq,primes q hq,true_and]
  constructor
  · ext j
    simp only [clearCopies,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,and_congr_right_iff]
    intro hj
    constructor
    · intro clear
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q atRow
      have hq := (Finset.mem_filter.mp atRow).1
      exact clear (Finset.mem_biUnion.mpr ⟨q,hq,(raw hj hq).mpr atRow⟩)
    · rintro empty seen
      obtain ⟨q,hq,hit⟩ := Finset.mem_biUnion.mp seen
      exact Finset.notMem_empty q (empty ▸ (raw hj hq).mp hit)
  · intro p hp
    ext j
    rw [Finset.mem_filter,Finset.mem_range]
    by_cases hj : j<N
    · exact charged_copy_iff_least P primes hp (fit j hj).1 (fit j hj).2
    · exact iff_of_false (fun hit => hj (Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hit).1).1)) (fun h => hj h.1)

theorem profile_first_incidence_balance (A E x W N : ℕ) (P : Finset ℕ) :
    let S := fun j => replaySources A E (address x W j) P
    ((Finset.range N).filter (fun j => S j=∅)).card +
      ∑ p ∈ P, ((Finset.range N).filter (fun j => p∈S j ∧ ∀ q ∈ S j, p≤q)).card = N := by
  intro S
  have leastCost (j : ℕ) :
      (∑ p ∈ P, if p∈S j ∧ ∀ q ∈ S j, p≤q then 1 else 0) =
        (if S j=∅ then 0 else 1 : ℕ) := by
    by_cases empty : S j=∅
    · simp [empty]
    · have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
      let m := (S j).min' nonempty
      have hm : m∈S j := (S j).min'_mem nonempty
      have one : P.filter (fun p => p∈S j ∧ ∀ q ∈ S j, p≤q) = {m} := by
        ext p
        simp only [Finset.mem_filter,Finset.mem_singleton]
        constructor
        · rintro ⟨_,hit,least⟩
          exact le_antisymm (least m hm) ((S j).min'_le p hit)
        · rintro rfl
          exact ⟨(Finset.mem_filter.mp hm).1,hm,fun q hq => (S j).min'_le q hq⟩
      rw [← Finset.card_filter,one]
      simp [empty]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm (s := P) (t := Finset.range N),← Finset.sum_add_distrib]
  calc
    _ = ∑ _j ∈ Finset.range N, 1 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [leastCost]
      by_cases empty : S j=∅ <;> simp [empty]
    _ = N := by simp

/-- Recover the previous scalar balance from the rich profile on a physical
replay of the same raw prime list. -/
theorem first_incidence_balance_from_profiles (A : ℕ) {E x W N : ℕ} (P : Finset ℕ)
    (primes : ∀ p ∈ P, p.Prime) (fit : ∀ j<N, 2≤address x W j ∧ 2≤E-address x W j) :
    (clearCopies E x W N P).card +
      ∑ p ∈ P, (chargedCopies E x W N (fun q => P.filter (· < q)) p).card = N := by
  obtain ⟨clear,charged⟩ := replay_projection (A := A) P primes fit
  rw [clear,Finset.sum_congr rfl (fun p hp => congrArg Finset.card (charged p hp))]
  exact profile_first_incidence_balance A E x W N P

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
