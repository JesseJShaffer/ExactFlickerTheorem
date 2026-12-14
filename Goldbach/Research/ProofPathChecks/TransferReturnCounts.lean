import Goldbach.Research.ProofPathChecks.CoherentTransferStages

/-! Exact counts for a complete return through successive native P(n+1)
promotions. A physical shift moves every address by the same amount. The
source stage counts a fixed set of endpoint channels before pooling branches. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.TransferReturnCounts

open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep uniqueStruckCopyIndex)
open FlickerWaveform.PrimeFlicker_Definitions
  (clockPhaseNat_lt_period clockPeriod wavesetDepthPulse_eq_dvd_indicator)
open Goldbach.Research.ProofPathChecks.FactorTransferClocks (root root_offset)
open Goldbach.Research.FlickerFTDMTransmission (flickerBand next_coset_band)
open Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching (squareStrikes mem_squareStrikes)

abbrev Step := PnPlusOneEvolutionStep

def phases (p : ℕ) (D : Finset ℕ) := D.image (fun d => d%p)

private theorem clock_lt (s : Step) (n : ℕ) : root s n<s.p_next := by
  have hc := (s.hp_next.coprime_iff_not_dvd.mpr s.h_not_dvd).symm
  simpa [root,uniqueStruckCopyIndex,clockPeriod,hc.gcd_eq_one]
    using clockPhaseNat_lt_period (A:=s.W_n) (n:ℤ) s.hp_next.pos

private theorem clock_remainder (s : Step) (i d : ℕ) :
    root s (i+d%s.p_next)=root s (i+d) := by
  have addr : i+d%s.p_next+s.p_next*(d/s.p_next)=i+d := by
    rw [Nat.add_assoc,Nat.add_comm (d%s.p_next),Nat.div_add_mod]
  rw [← addr,root_offset]
  exact dvd_mul_right _ _

private theorem clock_inj (s : Step) (i : ℕ) {a b : ℕ} (ha : a<s.p_next) (hb : b<s.p_next)
    (he : root s (i+a)=root s (i+b)) : a=b := by
  have ordered {x y : ℕ} (hy : y<s.p_next) (h : x≤y)
      (hr : root s (i+x)=root s (i+y)) : x=y := by
    rw [show i+y=i+x+(y-x) by rw [Nat.add_assoc,Nat.add_sub_cancel' h],root_offset] at hr
    by_contra ne
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne h ne)) hr
    exact Nat.not_lt.mpr (hle.trans (Nat.sub_le y x)) hy
  rcases le_total a b with h|h
  · exact ordered hb h he
  · exact (ordered ha h he.symm).symm

def kids (s : Step) (D : Finset ℕ) (i : ℕ) :=
  Finset.range s.p_next \ D.image (fun d => root s (i+d))

theorem kids_count (s : Step) (D : Finset ℕ) (i : ℕ) :
    (kids s D i).card=s.p_next-(phases s.p_next D).card := by
  let f := fun d => root s (i+d)
  have him : (phases s.p_next D).image f = D.image f := by
    ext t
    simp only [phases,Finset.mem_image,f]
    constructor
    · rintro ⟨b,⟨d,hd,rfl⟩,rfl⟩
      exact ⟨d,hd,(clock_remainder ..).symm⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,⟨d,hd,rfl⟩,clock_remainder ..⟩
  have inj : Set.InjOn f (↑(phases s.p_next D) : Set ℕ) := by
    intro a ha c hc eq
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hc
    exact clock_inj s i (Nat.mod_lt _ s.hp_next.pos) (Nat.mod_lt _ s.hp_next.pos) eq
  have hs : D.image f ⊆ Finset.range s.p_next := by
    intro t ht
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (clock_lt ..)
  change (Finset.range s.p_next \ D.image f).card=_
  rw [Finset.card_sdiff_of_subset hs,Finset.card_range,← him,Finset.card_image_of_injOn inj]

theorem mem_kids {s : Step} {D : Finset ℕ} {i t : ℕ} :
    t∈kids s D i ↔ t<s.p_next ∧ ∀ d∈D, flickerBand s.W_n t (i+d) s.p_next 0 = -1 := by
  simp only [kids,Finset.mem_sdiff,Finset.mem_range,Finset.mem_image]
  by_cases h : t<s.p_next
  · simp only [h,true_and,next_coset_band,Nat.mod_eq_of_lt h]
    have hp : 0<(s.p_next:ℤ) := by exact_mod_cast s.hp_next.pos
    have eq (d : ℕ) : (if t=root s (i+d) then (s.p_next:ℤ)-1 else -1)=-1 ↔ root s (i+d)≠t := by
      split
      · rename_i heq
        exact ⟨fun h1 => by linarith, fun hne => False.elim (hne heq.symm)⟩
      · rename_i hne
        exact ⟨fun _ h1 => hne h1.symm, fun _ => rfl⟩
    change (¬∃ a∈D, root s (i+a)=t) ↔ ∀ d∈D, (if t=root s (i+d) then (s.p_next:ℤ)-1 else -1)=-1
    simp only [eq,not_exists,not_and]
  · simp [h]

def lift (s : Step) (D S : Finset ℕ) :=
  S.biUnion fun i => (kids s D i).image fun t => s.W_n*t+i

theorem mem_lift (s : Step) (D S : Finset ℕ) (hS : S⊆Finset.range s.W_n) (n : ℕ) :
    n∈lift s D S ↔ n%s.W_n∈S ∧ n/s.W_n∈kids s D (n%s.W_n) := by
  constructor
  · intro hn
    obtain ⟨i,hi,ht⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨t,hk,rfl⟩ := Finset.mem_image.mp ht
    have small := Finset.mem_range.mp (hS hi)
    have pos : 0<s.W_n := Nat.lt_of_lt_of_le Nat.zero_lt_two s.hW_pos
    simpa [Nat.add_comm (s.W_n*t),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
      Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt small] using And.intro hi hk
  · rintro ⟨hi,ht⟩
    exact Finset.mem_biUnion.mpr ⟨_,hi,Finset.mem_image.mpr ⟨_,ht,Nat.div_add_mod ..⟩⟩

private theorem lift_bound (s : Step) (D S : Finset ℕ) (hS : S⊆Finset.range s.W_n) :
    lift s D S ⊆ Finset.range (s.W_n*s.p_next) := by
  intro n hn
  have h := (mem_kids.mp ((mem_lift s D S hS n).mp hn).2).1
  have pos : 0<s.W_n := Nat.lt_of_lt_of_le Nat.zero_lt_two s.hW_pos
  exact Finset.mem_range.mpr (by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul pos).mp h)

theorem lift_count (s : Step) (D S : Finset ℕ) (hS : S⊆Finset.range s.W_n) :
    (lift s D S).card=S.card*(s.p_next-(phases s.p_next D).card) := by
  have pos : 0<s.W_n := Nat.lt_of_lt_of_le Nat.zero_lt_two s.hW_pos
  unfold lift
  rw [Finset.card_biUnion]
  · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel h)),
      kids_count]
    simp
  · intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hm
    have eq := congrArg (fun n => n%s.W_n) he
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (Finset.mem_range.mp (hS hi)),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (hS hj))] at eq
    exact ne eq.symm

def Chain : ℕ → List Step → Prop
  | _, [] => True
  | W, s::ss => W=s.W_n ∧ Chain (s.W_n*s.p_next) ss

def sweep (D S : Finset ℕ) (ss : List Step) := ss.foldl (fun T s => lift s D T) S

def multiplier (D : Finset ℕ) (ss : List Step) :=
  (ss.map fun s => s.p_next-(phases s.p_next D).card).prod

theorem sweep_count {W : ℕ} (D S : Finset ℕ) (ss : List Step) (chain : Chain W ss)
    (hS : S⊆Finset.range W) : (sweep D S ss).card=S.card*multiplier D ss := by
  induction ss generalizing W S with
  | nil => simp [sweep,multiplier]
  | cons s ss ih =>
    obtain ⟨rfl,ht⟩ := chain
    change (sweep D (lift s D S) ss).card=_
    rw [ih _ ht (lift_bound s D S hS),lift_count s D S hS]
    simp [multiplier,Nat.mul_assoc]

private theorem lift_inter (s : Step) (D F S T : Finset ℕ)
    (hs : S⊆Finset.range s.W_n) (ht : T⊆Finset.range s.W_n) :
    lift s D S ∩ lift s F T=lift s (D∪F) (S∩T) := by
  ext n
  simp only [Finset.mem_inter,mem_lift s D S hs,mem_lift s F T ht,
    mem_lift s (D∪F) (S∩T) (Finset.inter_subset_left.trans hs),mem_kids,Finset.mem_union]
  constructor
  · rintro ⟨⟨hS, hp, hD⟩, ⟨hT, _, hF⟩⟩
    exact ⟨⟨hS, hT⟩, hp, fun d hd => hd.elim (hD d) (hF d)⟩
  · rintro ⟨⟨hS, hT⟩, hp, hDF⟩
    exact ⟨⟨hS, hp, fun d hd => hDF d (Or.inl hd)⟩, ⟨hT, hp, fun d hd => hDF d (Or.inr hd)⟩⟩

theorem sweep_inter {W : ℕ} (D F S T : Finset ℕ) (ss : List Step) (chain : Chain W ss)
    (hs : S⊆Finset.range W) (ht : T⊆Finset.range W) :
    sweep D S ss ∩ sweep F T ss=sweep (D∪F) (S∩T) ss := by
  induction ss generalizing W S T with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨rfl,hc⟩ := chain
    change sweep D (lift s D S) ss ∩ sweep F (lift s F T) ss=_
    rw [ih _ _ hc (lift_bound s D S hs) (lift_bound s F T ht),lift_inter s D F S T hs ht]
    rfl

/-- Add the two fixed-branch supplies and credit their complete three-address
intersection once. The parent carrier may already differ between branches. -/
theorem two_branch_return {W : ℕ} (D F S T : Finset ℕ) (ss : List Step) (chain : Chain W ss)
    (hs : S⊆Finset.range W) (ht : T⊆Finset.range W) :
    (sweep D S ss ∪ sweep F T ss).card + (S∩T).card*multiplier (D∪F) ss =
    S.card*multiplier D ss + T.card*multiplier F ss := by
  have h := Finset.card_union_add_card_inter (sweep D S ss) (sweep F T ss)
  rwa [sweep_inter D F S T ss chain hs ht,sweep_count _ _ _ chain (Finset.inter_subset_left.trans hs),
    sweep_count _ _ _ chain hs,sweep_count _ _ _ chain ht] at h

def endWidth (W : ℕ) (ss : List Step) := ss.foldl (fun w s => w*s.p_next) W

private theorem physical_lift (s : Step) (D S : Finset ℕ) (hs : S⊆Finset.range s.W_n) (n : ℕ) :
    n%(s.W_n*s.p_next)∈lift s D S ↔ n%s.W_n∈S ∧ ∀ d∈D, ¬s.p_next∣n+d := by
  let K := s.W_n*s.p_next
  let v := n%K
  have pos : 0<s.W_n := Nat.lt_of_lt_of_le Nat.zero_lt_two s.hW_pos
  have hv : v<K := Nat.mod_lt _ (Nat.mul_pos pos s.hp_next.pos)
  have vt : v/s.W_n<s.p_next := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [K,Nat.mul_comm] using hv)
  have vi : v%s.W_n=n%s.W_n := Nat.mod_mod_of_dvd _ (dvd_mul_right ..)
  change v∈lift s D S ↔ _
  rw [mem_lift s D S hs,mem_kids]
  simp only [vt,true_and,vi]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro d
  apply imp_congr_right
  intro _
  have hd : s.p_next∣v+d ↔ s.p_next∣n+d :=
    ((Nat.mod_modEq n K).add_right d).dvd_iff (dvd_mul_left ..)
  rw [← hd,← vi]
  simp only [flickerBand,wavesetDepthPulse_eq_dvd_indicator s.hp_next.pos,pow_zero,
    one_dvd,ite_true,Nat.reduceAdd,pow_one,← Nat.add_assoc,Nat.div_add_mod]
  by_cases hdiv : s.p_next ∣ v + d
  · have positive : 0<(s.p_next:ℤ) := by exact_mod_cast s.hp_next.pos
    simp only [hdiv,↓reduceIte,mul_one,not_true_eq_false,iff_false]
    intro heq
    linarith
  · simp [hdiv]

/-- Absolute quotient and slot determine a complete return, even when the
queried address is several returns beyond the original segment. -/
theorem physical_sweep {W : ℕ} (D S : Finset ℕ) (ss : List Step) (chain : Chain W ss)
    (hs : S⊆Finset.range W) (n : ℕ) :
    n%(endWidth W ss)∈sweep D S ss ↔ n%W∈S ∧ ∀ s∈ss, ∀ d∈D, ¬s.p_next∣n+d := by
  induction ss generalizing W S with
  | nil => simp [sweep,endWidth]
  | cons s ss ih =>
    obtain ⟨rfl,hc⟩ := chain
    change n%(endWidth (s.W_n*s.p_next) ss)∈sweep D (lift s D S) ss ↔ _
    rw [ih _ hc (lift_bound s D S hs),physical_lift s D S hs]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨hS, hs⟩, hss⟩
      exact ⟨hS, fun s' hs' => hs'.elim (fun h => h ▸ hs) (hss s')⟩
    · rintro ⟨hS, hall⟩
      exact ⟨⟨hS, hall s (Or.inl rfl)⟩, fun s' hs' => hall s' (Or.inr hs')⟩

private theorem sweep_bound {W : ℕ} (D S : Finset ℕ) (ss : List Step) (chain : Chain W ss)
    (hs : S⊆Finset.range W) : sweep D S ss ⊆ Finset.range (endWidth W ss) := by
  induction ss generalizing W S with
  | nil => exact hs
  | cons s ss ih =>
    obtain ⟨rfl,hc⟩ := chain
    exact ih _ hc (lift_bound s D S hs)

def properReturn (W : ℕ) (D S : Finset ℕ) (ss : List Step) : Finset ℕ :=
  (Finset.range (endWidth W ss)).filter fun n => n%W∈S ∧
    ∀ s∈ss, ∀ d∈D, s.p_next∉squareStrikes (n+d)

def restorations (W : ℕ) (D S : Finset ℕ) (ss : List Step) : Finset ℕ :=
  (properReturn W D S ss).filter fun n => ∃ s∈ss,
    ∃ d∈D, s.p_next∣n+d ∧ n+d<s.p_next^2

private theorem mem_proper {W n : ℕ} {D S : Finset ℕ} {ss : List Step} :
    n∈properReturn W D S ss ↔ n<endWidth W ss ∧ n%W∈S ∧
      ∀ s∈ss, ∀ d∈D, s.p_next∉squareStrikes (n+d) := by
  simp [properReturn]

/-- The raw product counts every returned address away from onset. This
identity restores every additional physical slot once, even if several endpoint
or power gates coincide there. It includes offsets at the prime itself. -/
theorem proper_return_count {W : ℕ} (D S : Finset ℕ) (ss : List Step) (chain : Chain W ss)
    (hs : S⊆Finset.range W) :
    (properReturn W D S ss).card=S.card*multiplier D ss+(restorations W D S ss).card := by
  have raw (n : ℕ) := physical_sweep D S ss chain hs n
  have sub : sweep D S ss ⊆ properReturn W D S ss := by
    intro n hn
    have bound := Finset.mem_range.mp (sweep_bound D S ss chain hs hn)
    obtain ⟨hi,hits⟩ := (raw n).mp (by rwa [Nat.mod_eq_of_lt bound])
    exact mem_proper.mpr ⟨bound,hi,fun s h d hd hit => hits s h d hd (mem_squareStrikes.mp hit).2.2⟩
  have eq : properReturn W D S ss \ sweep D S ss = restorations W D S ss := by
    ext n
    simp only [Finset.mem_sdiff,restorations,Finset.mem_filter]
    apply and_congr_right
    intro hn
    obtain ⟨bound,hit,proper⟩ := mem_proper.mp hn
    have rd := raw n
    rw [Nat.mod_eq_of_lt bound] at rd
    simp only [rd,hit,true_and,not_forall,not_not]
    constructor
    · rintro ⟨s,h,hits⟩
      obtain ⟨d,hd,div⟩ := hits
      exact ⟨s,h,d,hd,div,lt_of_not_ge (fun late =>
        proper s h d hd (mem_squareStrikes.mpr ⟨s.hp_next,late,div⟩))⟩
    · rintro ⟨s,h,d,hd,div,_⟩
      exact ⟨s,h,d,hd,div⟩
  have sum := Finset.card_sdiff_add_card_eq_card sub
  rw [eq,sweep_count D S ss chain hs] at sum
  exact sum.symm.trans (Nat.add_comm _ _)

theorem restored_prime_seed {n p : ℕ} (hp : p.Prime) (hn : 2≤n)
    (prior : ∀ l∈squareStrikes n, p≤l) (hd : p∣n) (early : n<p^2) : n=p := by
  by_cases prime : n.Prime
  · exact ((Nat.prime_dvd_prime_iff_eq hp prime).mp hd).symm
  · have hs : n.minFac∈squareStrikes n := mem_squareStrikes.mpr
      ⟨Nat.minFac_prime (by linarith),Nat.minFac_sq_le_self (by linarith) prime,Nat.minFac_dvd _⟩
    have lower := prior _ hs
    have upper := Nat.minFac_le_of_dvd hp.two_le hd
    have eq : n.minFac=p := le_antisymm upper lower
    have bound := (mem_squareStrikes.mp hs).2.1
    rw [eq] at bound
    exact absurd early (Nat.not_lt.mpr bound)

/-- Exact two-branch count with all square-onset restorations on the original
addresses. A common restored slot is counted in the intersection as well. -/
theorem proper_two_branch_return {W : ℕ} (D F S T : Finset ℕ) (ss : List Step) (chain : Chain W ss)
    (hs : S⊆Finset.range W) (ht : T⊆Finset.range W) :
    (properReturn W D S ss ∪ properReturn W F T ss).card +
        ((S∩T).card*multiplier (D∪F) ss + (restorations W (D∪F) (S∩T) ss).card) =
    (S.card*multiplier D ss + (restorations W D S ss).card) +
        (T.card*multiplier F ss + (restorations W F T ss).card) := by
  have inter : properReturn W D S ss ∩ properReturn W F T ss=properReturn W (D∪F) (S∩T) ss := by
    ext n
    simp only [Finset.mem_inter,mem_proper,Finset.mem_union]
    constructor
    · rintro ⟨⟨hb, hS, hD⟩, ⟨_, hT, hF⟩⟩
      exact ⟨hb, ⟨hS, hT⟩, fun s hs d hd => hd.elim (hD s hs d) (hF s hs d)⟩
    · rintro ⟨hb, ⟨hS, hT⟩, hDF⟩
      exact ⟨⟨hb, hS, fun s hs d hd => hDF s hs d (Or.inl hd)⟩,
        ⟨hb, hT, fun s hs d hd => hDF s hs d (Or.inr hd)⟩⟩
  rw [← proper_return_count D S ss chain hs,← proper_return_count F T ss chain ht,
    ← proper_return_count (D∪F) (S∩T) ss chain (Finset.inter_subset_left.trans hs),← inter]
  exact Finset.card_union_add_card_inter ..

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.TransferReturnCounts
