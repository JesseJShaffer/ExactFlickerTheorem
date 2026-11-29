import Goldbach.Research.PairedContinuation.ScreenedRotorFold

/-! Bilateral source phases on successive physical copies of a prefix slot. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwoSourceReplay

open ExactSpecies.SignedPvenDefinitions
open FlickerFTDMTransmission (frameWinners)
open ForwardBitmapStepping (mem_frameWinners)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (IsNextPrimeAboveCutoff primorialUpTo prime_dvd_primorialUpTo_iff)

def address (x W j : Nat) : Nat := x + W*j

/-- Divisibility on the left and on the reflected right, in lower-address coordinates. -/
def phases (E p : Nat) : Finset Nat := {0, E%p}

theorem phase_count (E p : Nat) :
    (phases E p).card = if Dvd.dvd p E then 1 else 2 := by
  by_cases hit : Dvd.dvd p E
  . simp [phases,hit,Nat.mod_eq_zero_of_dvd hit]
  . simp only [hit,ite_false]
    exact Finset.card_pair (fun e => hit (Nat.dvd_of_mod_eq_zero e.symm))

theorem mem_phases_iff {E a p : Nat} (physical : a <= E) :
    Membership.mem (phases E p) (a%p) <-> Dvd.dvd p a \/ Dvd.dvd p (E-a) := by
  simp only [phases,Finset.mem_insert,Finset.mem_singleton]
  exact or_congr Nat.dvd_iff_mod_eq_zero.symm (Nat.modEq_iff_dvd' physical)

private theorem replay_injective {x W p j k : Nat} (cop : W.Coprime p)
    (sj : j < p) (sk : k < p) (same : Nat.ModEq p (address x W j) (address x W k)) : j=k :=
  (Nat.ModEq.cancel_left_of_coprime cop.symm.gcd_eq_one
    (Nat.ModEq.add_left_cancel' x same)).eq_of_lt_of_lt sj sk

def strikes (E x W N p : Nat) : Finset Nat :=
  (Finset.range N).filter fun j => Membership.mem (phases E p) (address x W j % p)

def clearCopies (E x W N : Nat) (P : Finset Nat) : Finset Nat :=
  SDiff.sdiff (Finset.range N) (P.biUnion (strikes E x W N))

/-- Physical strikes after removing those assigned to the selected earlier clocks. -/
def chargedCopies (E x W N : Nat) (earlier : Nat -> Finset Nat) (p : Nat) : Finset Nat :=
  SDiff.sdiff (strikes E x W N p) ((earlier p).biUnion (strikes E x W N))

/-- Each hit survives at its first source. Any subset of earlier phases may be
    credited, including a single selected intersection per new source. -/
theorem earlier_credit_bound {E x W N : Nat} (P : Finset Nat) (earlier : Nat -> Finset Nat)
    (order : forall p, Membership.mem P p -> forall r, Membership.mem (earlier p) r ->
      Membership.mem P r /\ r < p) :
    N <= (clearCopies E x W N P).card + P.sum (fun p => (chargedCopies E x W N earlier p).card) := by
  let hits := P.biUnion (strikes E x W N)
  let reduced := P.biUnion (chargedCopies E x W N earlier)
  have cover : hits <= reduced := by
    intro j hj
    let owners := P.filter (fun p => Membership.mem (strikes E x W N p) j)
    have pop : owners.Nonempty := by
      cases Finset.mem_biUnion.mp hj with
      | intro p h => exact Exists.intro p (Finset.mem_filter.mpr h)
    let p := owners.min' pop
    have owned := Finset.mem_filter.mp (Finset.min'_mem owners pop)
    refine Finset.mem_biUnion.mpr (Exists.intro p (And.intro owned.1
      (Finset.mem_sdiff.mpr (And.intro owned.2 ?_))))
    intro seen
    cases Finset.mem_biUnion.mp seen with
    | intro r h =>
      have prior := order p owned.1 r h.1
      exact prior.2.not_ge (Finset.min'_le owners r (Finset.mem_filter.mpr (And.intro prior.1 h.2)))
  have sub : hits <= Finset.range N := Finset.biUnion_subset.mpr
    (fun p _ => Finset.filter_subset _ _)
  have balance := Finset.card_sdiff_add_card_eq_card sub
  change (clearCopies E x W N P).card + hits.card = _ at balance
  rw [Finset.card_range] at balance
  exact balance.symm.le.trans (Nat.add_le_add_left
    ((Finset.card_le_card cover).trans (Finset.card_biUnion_le ..)) _)

/-- Charging a copy at its least striking clock gives the exact count of surviving copies. -/
theorem first_incidence_balance (E x W N : Nat) (P : Finset Nat) :
    let prior := fun p => P.filter (fun r => r < p)
    (clearCopies E x W N P).card + P.sum (fun p => (chargedCopies E x W N prior p).card) = N := by
  intro prior
  let hit := strikes E x W N
  let charge := chargedCopies E x W N prior
  have bound := earlier_credit_bound (E := E) (x := x) (W := W) (N := N) P prior
    (fun _ _ _ hp => Finset.mem_filter.mp hp)
  have dis : (P : Set Nat).PairwiseDisjoint charge := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro j hj hk
    have low := Finset.mem_sdiff.mp hj
    have high := Finset.mem_sdiff.mp hk
    rcases lt_or_gt_of_ne ne with less | more
    . exact high.2 (Finset.mem_biUnion.mpr
        (Exists.intro p (And.intro (Finset.mem_filter.mpr (And.intro hp less)) low.1)))
    . exact low.2 (Finset.mem_biUnion.mpr
        (Exists.intro q (And.intro (Finset.mem_filter.mpr (And.intro hq more)) high.1)))
  have sub : P.biUnion charge <= P.biUnion hit := by
    intro j hj
    cases Finset.mem_biUnion.mp hj with
    | intro p h => exact Finset.mem_biUnion.mpr (Exists.intro p (And.intro h.1 (Finset.mem_sdiff.mp h.2).1))
  have inRange : P.biUnion hit <= Finset.range N := Finset.biUnion_subset.mpr
    (fun p _ => Finset.filter_subset _ _)
  have balance := Finset.card_sdiff_add_card_eq_card inRange
  change (clearCopies E x W N P).card + (P.biUnion hit).card = _ at balance
  rw [Finset.card_range] at balance
  apply le_antisymm _ bound
  change _ + P.sum (fun p => (charge p).card) <= N
  rw [<- Finset.card_biUnion dis]
  exact (Nat.add_le_add_left (Finset.card_le_card sub) _).trans_eq balance

/-- In a clip no longer than the incoming clock, each allowed strike phase costs one copy. -/
theorem short_strikes {E x W N p : Nat} (cop : W.Coprime p) (short : N <= p) :
    (strikes E x W N p).card <= (phases E p).card := by
  apply Finset.card_le_card_of_injOn (fun j => address x W j % p)
  . intro j hj
    exact (Finset.mem_filter.mp hj).2
  . intro j hj k hk eqn
    apply replay_injective cop _ _ eqn
    . exact (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).trans_le short
    . exact (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).trans_le short

/-- Select one earlier source per shared address. This reproduces the full
    first-incidence subtraction even when many earlier sources strike the same copy. -/
private theorem exact_prior_subset (T D : Finset Nat) (hit : Nat -> Finset Nat) :
    Exists fun F : Finset Nat => F <= D /\ F.card <= T.card /\
      SDiff.sdiff T (F.biUnion hit) = SDiff.sdiff T (D.biUnion hit) := by
  classical
  let shared := T.filter (fun j => Membership.mem (D.biUnion hit) j)
  have populate (j : shared) : Exists fun r => Membership.mem D r /\ Membership.mem (hit r) j.val :=
    Finset.mem_biUnion.mp (Finset.mem_filter.mp j.property).2
  let source := fun j : shared => (populate j).choose
  let F := shared.attach.image source
  have pick (j : shared) : Membership.mem D (source j) /\ Membership.mem (hit (source j)) j.val :=
    (populate j).choose_spec
  have sub : F <= D := by
    intro r hr
    cases Finset.mem_image.mp hr with
    | intro j member => simpa only [<- member.2] using (pick j).1
  refine Exists.intro F (And.intro sub (And.intro ?_ ?_))
  . calc F.card <= shared.attach.card := Finset.card_image_le
         _ = shared.card := Finset.card_attach
         _ <= T.card := Finset.card_filter_le ..
  . ext1 j
    simp only [Finset.mem_sdiff]
    constructor
    . intro row
      refine And.intro row.1 (fun seen => ?_)
      let key : shared := Subtype.mk j (Finset.mem_filter.mpr (And.intro row.1 seen))
      exact row.2 (Finset.mem_biUnion.mpr (Exists.intro (source key)
        (And.intro (Finset.mem_image_of_mem _ (Finset.mem_attach _ key)) (pick key).2)))
    . intro row
      refine And.intro row.1 (fun seen => ?_)
      cases Finset.mem_biUnion.mp seen with
      | intro r hr => exact row.2 (Finset.mem_biUnion.mpr (Exists.intro r (And.intro (sub hr.1) hr.2)))

/-- Above the length of the clip one or two earlier clocks per prime give
    exactly the same newly charged copies as comparing against all earlier clocks. -/
theorem exact_short_prior_cover {E x W N p : Nat} (D : Finset Nat)
    (cop : W.Coprime p) (short : N <= p) :
    Exists fun F : Finset Nat => F <= D /\ F.card <= (if Dvd.dvd p E then 1 else 2) /\
      SDiff.sdiff (strikes E x W N p) (F.biUnion (strikes E x W N)) =
      SDiff.sdiff (strikes E x W N p) (D.biUnion (strikes E x W N)) := by
  cases exact_prior_subset (strikes E x W N p) D (strikes E x W N) with
  | intro F selected =>
    exact Exists.intro F (And.intro selected.1 (And.intro
      ((selected.2.1.trans (short_strikes cop short)).trans_eq (phase_count E p)) selected.2.2))

/-- A lower bound on jointly clear copies, requiring only incoming moduli and target phases. -/
theorem short_replay_bound {E x W N : Nat} (P : Finset Nat)
    (fit : forall p, Membership.mem P p -> W.Coprime p /\ N <= p) :
    N <= (clearCopies E x W N P).card + P.sum (fun p => if Dvd.dvd p E then 1 else 2) := by
  let hits := P.biUnion (strikes E x W N)
  have sub : forall {j}, Membership.mem hits j -> Membership.mem (Finset.range N) j := by
    intro j hj
    cases Finset.mem_biUnion.mp hj with
    | intro p h => exact (Finset.mem_filter.mp h.2).1
  have cap := (Finset.card_biUnion_le (s := P) (t := strikes E x W N)).trans
    (Finset.sum_le_sum (fun p hp => (short_strikes (E := E) (x := x)
      (fit p hp).1 (fit p hp).2).trans_eq (phase_count E p)))
  have parts := Finset.card_sdiff_add_card_eq_card (s := hits) (t := Finset.range N) (fun _ h => sub h)
  change (clearCopies E x W N P).card + hits.card = _ at parts
  rw [Finset.card_range] at parts
  exact parts.symm.le.trans (Nat.add_le_add_left cap _)

theorem five_replays {E x W q h : Nat} (cq : W.Coprime q) (ch : W.Coprime h)
    (qfit : 5 <= q) (hfit : 5 <= h) : (clearCopies E x W 5 {q,h}).Nonempty := by
  have fit : forall p, Membership.mem ({q,h} : Finset Nat) p -> W.Coprime p /\ 5 <= p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    . exact And.intro cq qfit
    . obtain rfl := Finset.mem_singleton.mp hp
      exact And.intro ch hfit
  have cap := short_replay_bound (E := E) (x := x) _ fit
  have cost := Finset.sum_le_sum (s := ({q,h} : Finset Nat))
    (f := fun p => if Dvd.dvd p E then 1 else 2) (g := fun _ => 2)
    (by intro p _; split <;> norm_num)
  simp only [Finset.sum_const,smul_eq_mul] at cost
  have size := Finset.card_le_two (a := q) (b := h)
  exact Finset.card_pos.mp (by linarith)

private theorem replay_head {E x W j : Nat} (under : address x W j <= E)
    (headL : x.Coprime W) (headR : (E-x).Coprime W) :
    (address x W j).Coprime W /\ (E-address x W j).Coprime W := by
  have forward : Nat.ModEq W x (address x W j) := Nat.left_modEq_add_iff.mpr (dvd_mul_right W j)
  have back := Nat.ModEq.sub_left ((Nat.le_add_right x (W*j)).trans under) under forward
  exact And.intro (forward.gcd_eq.symm.trans headL) (back.gcd_eq.symm.trans headR)

/-- A clear copy after square-root coverage is a physical paired FTDM winner. -/
theorem frame_winner_of_clear_copy {A E x W N H j : Nat} (posA : 0 < A) (P : Finset Nat)
    (start : 2 <= x) (small : address x W j <= E/2) (high : E-address x W j <= H)
    (headL : x.Coprime W) (headR : (E-x).Coprime W)
    (sources : forall p, Nat.Prime p -> p <= H.sqrt -> Dvd.dvd p W \/ Membership.mem P p)
    (copy : Membership.mem (clearCopies E x W N P) j) :
    Membership.mem (frameWinners A E) (address x W j) := by
  have inRange := (Finset.mem_sdiff.mp copy).1
  have miss := (Finset.mem_sdiff.mp copy).2
  let a := address x W j
  have xa : x <= a := Nat.le_add_right _ _
  have toE : a <= E := small.trans (Nat.div_le_self ..)
  have order : a <= E-a := by
    have dbl := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp small
    have sum := Nat.sub_add_cancel toE
    change a*2 <= E at dbl
    linarith
  have heads := replay_head toE headL headR
  have blocked {p : Nat} (pp : p.Prime) (lim : p <= H.sqrt) :
      Not (Dvd.dvd p a \/ Dvd.dvd p (E-a)) := by
    rcases sources p pp lim with hw | hp
    . rintro (left | right)
      . exact (Nat.Prime.not_coprime_iff_dvd.mpr
          (Exists.intro p (And.intro pp (And.intro left hw)))) heads.1
      . exact (Nat.Prime.not_coprime_iff_dvd.mpr
          (Exists.intro p (And.intro pp (And.intro right hw)))) heads.2
    . intro hit
      exact miss (Finset.mem_biUnion.mpr (Exists.intro p (And.intro hp (Finset.mem_filter.mpr
        (And.intro inRange ((mem_phases_iff toE).mpr hit))))))
  have prime {n : Nat} (ge : 2 <= n) (nh : n <= H)
      (arm : forall p, Dvd.dvd p n -> Dvd.dvd p a \/ Dvd.dvd p (E-a)) : n.Prime := by
    by_contra composite
    have ne : Ne n 1 := by linarith
    exact blocked (Nat.minFac_prime ne)
      (Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by linarith) composite).trans nh))
      (arm _ (Nat.minFac_dvd _))
  exact (mem_frameWinners posA).mpr (And.intro (And.intro (start.trans xa) small) (And.intro
    (prime (start.trans xa) (order.trans high) (fun _ hit => Or.inl hit))
    (prime ((start.trans xa).trans order) high (fun _ hit => Or.inr hit))))

/-- A clipped, phase-only cost smaller than the number of copies forces an actual pair. -/
theorem frame_winner_of_earlier_credit {A E x W N H : Nat} (posA : 0 < A) (P : Finset Nat)
    (earlier : Nat -> Finset Nat) (start : 2 <= x) (endpoints : forall j, j < N ->
      address x W j <= E/2 /\ E-address x W j <= H)
    (headL : x.Coprime W) (headR : (E-x).Coprime W)
    (sources : forall p, Nat.Prime p -> p <= H.sqrt -> Dvd.dvd p W \/ Membership.mem P p)
    (order : forall p, Membership.mem P p -> forall r, Membership.mem (earlier p) r ->
      Membership.mem P r /\ r < p)
    (budget : P.sum (fun p => (chargedCopies E x W N earlier p).card) < N) :
    Exists fun j => j < N /\ Membership.mem (frameWinners A E) (address x W j) := by
  have bound := earlier_credit_bound (E := E) (x := x) (W := W) (N := N) P earlier order
  have nonempty := Finset.card_pos.mp (show 0 < (clearCopies E x W N P).card by linarith)
  cases nonempty with
  | intro j hj =>
    have jr := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
    have physical := endpoints j jr
    exact Exists.intro j (And.intro jr
      (frame_winner_of_clear_copy posA P start physical.1 physical.2 headL headR sources hj))

/-- Add the nonnegative floors of disjoint prefix phases on ONE physical interval.
    Each phase chooses its own earlier comparisons. The receiving frame contains all seeds. -/
theorem all_phase_pair_floor {A E L W N H : Nat} (posA : 0<A) (posW : 0<W)
    (P B : Finset Nat) (earlier : Nat -> Nat -> Finset Nat)
    (base : forall t, Membership.mem B t -> t < W /\ 2 <= L+t /\
      (L+t).Coprime W /\ (E-(L+t)).Coprime W)
    (clip : forall t, Membership.mem B t -> forall j, j < N ->
      address (L+t) W j <= E/2 /\ E-address (L+t) W j <= H)
    (sources : forall p, Nat.Prime p -> p <= H.sqrt -> Dvd.dvd p W \/ Membership.mem P p)
    (order : forall t, Membership.mem B t -> forall p, Membership.mem P p ->
      forall r, Membership.mem (earlier t p) r -> Membership.mem P r /\ r < p) :
    B.sum (fun t => N - P.sum (fun p => (chargedCopies E (L+t) W N (earlier t) p).card)) <=
      ((Finset.Ico L (L+W*N)).filter (fun a => Membership.mem (frameWinners A E) a)).card := by
  let images := fun t => (clearCopies E (L+t) W N P).image (address (L+t) W)
  have per (t : Nat) (ht : Membership.mem B t) :
      N-P.sum (fun p => (chargedCopies E (L+t) W N (earlier t) p).card) <= (images t).card := by
    have inj : Function.Injective (address (L+t) W) :=
      fun _ _ eqn => Nat.eq_of_mul_eq_mul_left posW (Nat.add_left_cancel eqn)
    change _ <= (Finset.image _ _).card
    rw [Finset.card_image_of_injective _ inj]
    exact Nat.sub_le_of_le_add (earlier_credit_bound P (earlier t) (order t ht))
  have apart : (B : Set Nat).PairwiseDisjoint images := by
    intro t ht u hu diff
    apply Finset.disjoint_left.mpr
    intro a ha hb
    cases Finset.mem_image.mp ha with
    | intro j xj =>
      cases Finset.mem_image.mp hb with
      | intro k xk =>
        have eqn := xj.2.trans xk.2.symm
        change L+t+W*j = L+u+W*k at eqn
        have phase := congrArg (fun b => b%W) (show W*j+t=W*k+u by linarith)
        exact diff (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt (base t ht).1,
          Nat.mod_eq_of_lt (base u hu).1] using phase)
  calc _ <= B.sum (fun t => (images t).card) := Finset.sum_le_sum per
       _ = (B.biUnion images).card := (Finset.card_biUnion apart).symm
       _ <= _ := by
         apply Finset.card_le_card
         intro a ha
         cases Finset.mem_biUnion.mp ha with
         | intro t data =>
           have entry := base t data.1
           cases Finset.mem_image.mp data.2 with
           | intro j slot =>
             have jr := Finset.mem_range.mp (Finset.mem_sdiff.mp slot.1).1
             have ends := clip t data.1 j jr
             have next := Nat.mul_le_mul_left W (Nat.succ_le_of_lt jr)
             rw [Nat.mul_succ] at next
             rw [<- slot.2]
             apply Finset.mem_filter.mpr
             refine And.intro (Finset.mem_Ico.mpr ?_) (frame_winner_of_clear_copy posA P
               entry.2.1 ends.1 ends.2 entry.2.2.1 entry.2.2.2 sources slot.1)
             dsimp only [address]
             exact And.intro ((Nat.le_add_right L t).trans (Nat.le_add_right (L+t) (W*j)))
               (by linarith [entry.1])

/-- Residue pair in the two incoming clocks, with the physical phase of the base copy. -/
def tag (x W q h j : Nat) : Prod Nat Nat := (address x W j % q, address x W j % h)

abbrev doubleHit (E q h : Nat) (t : Prod Nat Nat) : Prop :=
  (t.1=0 \/ t.2=0) /\ (t.1=E%q \/ t.2=E%h)

def doubleCopies (E x W N q h : Nat) : Finset Nat :=
  (Finset.range N).filter fun j => doubleHit E q h (tag x W q h j)

private theorem joint_count {x W q h : Nat} (qp : 0<q) (hp : 0<h)
    (cw : W.Coprime (q*h)) (separate : q.Coprime h)
    (B : Prod Nat Nat -> Prop) [DecidablePred B] :
    ((Finset.range (q*h)).filter (fun j => B (tag x W q h j))).card =
      (((Finset.range q).product (Finset.range h)).filter B).card := by
  let grid := (Finset.range q).product (Finset.range h)
  let f := tag x W q h
  have maps (j : Nat) : Membership.mem grid (f j) := Finset.mem_product.mpr
    (And.intro (Finset.mem_range.mpr (Nat.mod_lt _ qp)) (Finset.mem_range.mpr (Nat.mod_lt _ hp)))
  have inj : Set.InjOn f ((Finset.range (q*h)) : Set Nat) := by
    intro j hj k hk equal
    exact replay_injective cw (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
      ((Nat.modEq_and_modEq_iff_modEq_mul separate).mp (Prod.mk.inj equal))
  have all : (Finset.range (q*h)).image f = grid := by
    apply Finset.eq_of_subset_of_card_le
    . intro t ht
      cases Finset.mem_image.mp ht with
      | intro j phase => exact Eq.subst (motive := fun t => Membership.mem grid t) phase.2 (maps j)
    . rw [Finset.card_image_of_injOn inj,Finset.card_range]
      simp [grid]
  apply Finset.card_bij (fun j _ => f j)
  . intro j hj
    exact Finset.mem_filter.mpr (And.intro (maps j) (Finset.mem_filter.mp hj).2)
  . intro j hj k hk
    exact inj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1
  . intro t ht
    have atGrid := (Finset.mem_filter.mp ht).1
    have yes := (Finset.mem_filter.mp ht).2
    change Membership.mem grid t at atGrid
    rw [<- all] at atGrid
    cases Finset.mem_image.mp atGrid with
    | intro j phase =>
      have retained : B (f j) := Eq.subst (motive := B) phase.2.symm yes
      exact Exists.intro j (Exists.intro (Finset.mem_filter.mpr (And.intro phase.1 retained)) phase.2)

/-- Both sources can synchronize, one can synchronize, or both can desynchronize. -/
def doubleCount (E q h : Nat) : Nat :=
  if Dvd.dvd q E then (if Dvd.dvd h E then h+(q-1) else h)
  else (if Dvd.dvd h E then q else 2)

theorem full_double_count {E x W q h : Nat} (qp : 0<q) (hp : 0<h)
    (cq : W.Coprime q) (ch : W.Coprime h) (separate : q.Coprime h) :
    (doubleCopies E x W (q*h) q h).card = doubleCount E q h := by
  rw [doubleCopies,joint_count (x := x) qp hp (cq.mul_right ch) separate (doubleHit E q h)]
  let X := Finset.range q
  let Y := Finset.range h
  let G := (X.product Y).filter (doubleHit E q h)
  change G.card = _
  have zx : Membership.mem X 0 := Finset.mem_range.mpr qp
  have zy : Membership.mem Y 0 := Finset.mem_range.mpr hp
  have ex : Membership.mem X (E%q) := Finset.mem_range.mpr (Nat.mod_lt _ qp)
  have ey : Membership.mem Y (E%h) := Finset.mem_range.mpr (Nat.mod_lt _ hp)
  by_cases l : Dvd.dvd q E <;> by_cases r : Dvd.dvd h E
  . let left := ({0} : Finset Nat).product Y
    let right := (X.erase 0).product {0}
    have dz := Nat.mod_eq_zero_of_dvd l
    have ez := Nat.mod_eq_zero_of_dvd r
    have dis : Disjoint left right := by
      apply Finset.disjoint_left.mpr
      intro t hl hr
      exact (Finset.mem_erase.mp (Finset.mem_product.mp hr).1).1
        (Finset.mem_singleton.mp (Finset.mem_product.mp hl).1)
    have eqn : G = left.disjUnion right dis := by
      ext ⟨i, j⟩
      constructor
      · intro hG
        have h1 := Finset.mem_filter.mp hG
        have hp := Finset.mem_product.mp h1.1
        have hd : i = 0 ∨ j = 0 := by simpa [doubleHit, dz, ez] using h1.2
        rcases hd with rfl | hj0
        · exact Finset.mem_disjUnion.mpr (Or.inl (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl, hp.2⟩))
        · by_cases hi0 : i = 0
          · exact Finset.mem_disjUnion.mpr (Or.inl (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hi0, hp.2⟩))
          · exact Finset.mem_disjUnion.mpr (Or.inr (Finset.mem_product.mpr
              ⟨Finset.mem_erase.mpr ⟨hi0, hp.1⟩, Finset.mem_singleton.mpr hj0⟩))
      · intro hU
        rcases Finset.mem_disjUnion.mp hU with hL | hR
        · have hp := Finset.mem_product.mp hL
          have hi0 := Finset.mem_singleton.mp hp.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi0 ▸ zx, hp.2⟩,
            ⟨Or.inl hi0, by rw [dz]; exact Or.inl hi0⟩⟩
        · have hp := Finset.mem_product.mp hR
          have hi := Finset.mem_erase.mp hp.1
          have hj0 := Finset.mem_singleton.mp hp.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi.2, hj0 ▸ zy⟩,
            ⟨Or.inr hj0, by rw [ez]; exact Or.inr hj0⟩⟩
    rw [eqn,Finset.card_disjUnion]
    have lc : left.card = ({0} : Finset Nat).card*Y.card := Finset.card_product _ _
    have rc : right.card = (X.erase 0).card*({0} : Finset Nat).card := Finset.card_product _ _
    rw [lc,rc,Finset.card_erase_of_mem zx]
    simp [doubleCount,l,r,X,Y]
  . have dz := Nat.mod_eq_zero_of_dvd l
    have nz : Ne (E%h) 0 := fun eqn => r (Nat.dvd_of_mod_eq_zero eqn)
    have eqn : G = ({0} : Finset Nat).product Y := by
      ext ⟨i, j⟩
      constructor
      · intro hG
        have h1 := Finset.mem_filter.mp hG
        have hp := Finset.mem_product.mp h1.1
        have hd := h1.2
        dsimp only [doubleHit] at hd
        rw [dz] at hd
        have hi0 : i = 0 := by
          rcases hd.1 with h0 | hj0
          · exact h0
          · rcases hd.2 with h0 | hjE
            · exact h0
            · exact absurd (hjE.symm.trans hj0) nz
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hi0, hp.2⟩
      · intro hP
        have hp := Finset.mem_product.mp hP
        have hi0 := Finset.mem_singleton.mp hp.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi0 ▸ zx, hp.2⟩,
          ⟨Or.inl hi0, by rw [dz]; exact Or.inl hi0⟩⟩
    rw [eqn]
    simp [doubleCount,l,r,Y]
  . have ez := Nat.mod_eq_zero_of_dvd r
    have nz : Ne (E%q) 0 := fun eqn => l (Nat.dvd_of_mod_eq_zero eqn)
    have eqn : G = X.product {0} := by
      ext ⟨i, j⟩
      constructor
      · intro hG
        have h1 := Finset.mem_filter.mp hG
        have hp := Finset.mem_product.mp h1.1
        have hd := h1.2
        dsimp only [doubleHit] at hd
        rw [ez] at hd
        have hj0 : j = 0 := by
          rcases hd.1 with hi0 | h0
          · rcases hd.2 with hiE | h0
            · exact absurd (hiE.symm.trans hi0) nz
            · exact h0
          · exact h0
        exact Finset.mem_product.mpr ⟨hp.1, Finset.mem_singleton.mpr hj0⟩
      · intro hP
        have hp := Finset.mem_product.mp hP
        have hj0 := Finset.mem_singleton.mp hp.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1, hj0 ▸ zy⟩,
          ⟨Or.inr hj0, by rw [ez]; exact Or.inr hj0⟩⟩
    rw [eqn]
    simp [doubleCount,l,r,X]
  . have nq : Ne (E%q) 0 := fun eqn => l (Nat.dvd_of_mod_eq_zero eqn)
    have nh : Ne (E%h) 0 := fun eqn => r (Nat.dvd_of_mod_eq_zero eqn)
    have eqn : G = {(0,E%h),(E%q,0)} := by
      ext ⟨i, j⟩
      constructor
      · intro hG
        have h1 := Finset.mem_filter.mp hG
        have hd := h1.2
        dsimp only [doubleHit] at hd
        rcases hd.1 with rfl | rfl
        · rcases hd.2 with h0 | rfl
          · exact absurd h0.symm nq
          · exact Finset.mem_insert.mpr (Or.inl rfl)
        · rcases hd.2 with rfl | h0
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          · exact absurd h0.symm nh
      · intro hP
        rcases Finset.mem_insert.mp hP with heq | hmem
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨zx, ey⟩, ⟨Or.inl rfl, Or.inr rfl⟩⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hmem)
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ex, zy⟩, ⟨Or.inr rfl, Or.inl rfl⟩⟩
    rw [eqn,Finset.card_pair (fun same => nq (congrArg Prod.fst same).symm)]
    simp [doubleCount,l,r]

theorem double_count_floor {E q h : Nat} (qp : 2<=q) (hp : 2<=h) : 2 <= doubleCount E q h := by
  unfold doubleCount
  split <;> split <;> linarith

/-- A complete two-clock replay inside the lower bank contributes genuine
    off-midpoint double-composite rows to the physical fold. -/
theorem placed_double_credit {M x W q h : Nat} (C : Finset Nat) (posW : 0 < W)
    (qp : q.Prime) (hp : h.Prime) (ord : q < h) (cq : W.Coprime q) (ch : W.Coprime h)
    (clip : forall j, j < q*h -> h < address x W j /\ address x W j <= M /\
      Membership.mem C (address x W j)) :
    doubleCount (2*M) q h - 1 <= ((C.erase M).filter (fun a =>
      Not a.Prime /\ Not (2*M-a).Prime)).card := by
  let D := doubleCopies (2*M) x W (q*h) q h
  let costs := D.image (address x W)
  have inj : Function.Injective (address x W) :=
    fun _ _ eqn => Nat.eq_of_mul_eq_mul_left posW (Nat.add_left_cancel eqn)
  have size : costs.card = doubleCount (2*M) q h := (Finset.card_image_of_injective D inj).trans
    (full_double_count qp.pos hp.pos cq ch ((Nat.coprime_primes qp hp).mpr ord.ne))
  have used : costs.erase M <= (C.erase M).filter (fun a => Not a.Prime /\ Not (2*M-a).Prime) := by
    intro a atRow
    have off := (Finset.mem_erase.mp atRow).1
    cases Finset.mem_image.mp (Finset.mem_erase.mp atRow).2 with
    | intro j slot =>
      have hit := Finset.mem_filter.mp slot.1
      have phys := clip j (Finset.mem_range.mp hit.1)
      have m : a<=M := by simpa only [slot.2] using phys.2.1
      have ah : h<a := by simpa only [slot.2] using phys.1
      have under : a <= 2*M := by linarith
      have bound : h < 2*M-a := by linarith [Nat.sub_add_cancel under]
      have phasesAt := hit.2
      change (address x W j%q=0 \/ address x W j%h=0) /\
        (address x W j%q=(2*M)%q \/ address x W j%h=(2*M)%h) at phasesAt
      rw [slot.2] at phasesAt
      have composite {n : Nat} (big : h<n) (dv : Dvd.dvd q n \/ Dvd.dvd h n) : Not n.Prime := by
        apply (Nat.not_prime_iff_minFac_lt (show 2<=n by linarith [hp.two_le])).mpr
        exact (dv.elim (fun d => (Nat.minFac_le_of_dvd qp.two_le d).trans ord.le)
          (Nat.minFac_le_of_dvd hp.two_le)).trans_lt big
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_erase.mpr (And.intro off
        (by simpa only [slot.2] using phys.2.2))) (And.intro
          (composite ah (phasesAt.1.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero))
          (composite bound (phasesAt.2.imp (Nat.modEq_iff_dvd' under).mp (Nat.modEq_iff_dvd' under).mp))))
  apply le_trans _ (Finset.card_le_card used)
  rw [<- size]
  by_cases mid : Membership.mem costs M
  . rw [Finset.card_erase_of_mem mid]
  . rw [Finset.erase_eq_of_notMem mid]
    exact Nat.sub_le _ _

abbrev ownedEither (q h : Nat) (v : Int) : Prop :=
  classifySignedPvenExactExec q v = .ownedPvenTailHit \/
  classifySignedPvenExactExec h v = .ownedPvenTailHit

/-- On a head-clear address above both seeds, a raw strike from one of the
    next two sources is owned by one of them on either signed ray. -/
theorem signed_owner_iff {W q h : Nat} (v : Int) (qp : q.Prime) (hp : h.Prime)
    (ord : q <= h) (proper : h < v.natAbs) (head : v.natAbs.Coprime W)
    (covered : forall p : Nat, p.Prime -> p <= h -> Dvd.dvd p W \/ p=q \/ p=h) :
    ownedEither q h v <-> Dvd.dvd q v.natAbs \/ Dvd.dvd h v.natAbs := by
  unfold ownedEither
  rw [classifySignedPvenExactExec_eq_owned_iff qp, classifySignedPvenExactExec_eq_owned_iff hp]
  constructor
  . intro owned
    rcases owned with low | high
    . exact Or.inl (by rw [<- low.2]; exact Nat.minFac_dvd _)
    . exact Or.inr (by rw [<- high.2]; exact Nat.minFac_dvd _)
  . intro hit
    have cap : v.natAbs.minFac <= h := hit.elim
      (fun dvd => (Nat.minFac_le_of_dvd qp.two_le dvd).trans ord) (Nat.minFac_le_of_dvd hp.two_le)
    have pp := Nat.minFac_prime (show Ne v.natAbs 1 by linarith [hp.two_le])
    rcases covered _ pp cap with inHead | low | high
    . exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
        (Exists.intro _ (And.intro pp (And.intro (Nat.minFac_dvd _) inHead)))) head)
    . exact Or.inl (And.intro (ord.trans_lt proper) low)
    . exact Or.inr (And.intro proper high)

/-- The closed formula counts actual signed first-owner pairs in a full
    replay of one prefix slot, with the reflected arm on the negative ray. -/
theorem full_owned_double_count {E x W q h : Nat} (qp : q.Prime) (hp : h.Prime) (ord : q < h)
    (cq : W.Coprime q) (ch : W.Coprime h) (headL : x.Coprime W) (headR : (E-x).Coprime W)
    (covered : forall p : Nat, p.Prime -> p <= h -> Dvd.dvd p W \/ p=q \/ p=h)
    (clip : forall j, j < q*h -> address x W j <= E /\
      h < address x W j /\ h < E-address x W j) :
    ((Finset.range (q*h)).filter (fun j => ownedEither q h (address x W j : Int) /\
      ownedEither q h (-((E-address x W j : Nat) : Int)))).card = doubleCount E q h := by
  rw [<- full_double_count (x := x) qp.pos hp.pos cq ch ((Nat.coprime_primes qp hp).mpr ord.ne)]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  have phys := clip j (Finset.mem_range.mp hj)
  have heads := replay_head phys.1 headL headR
  have left := signed_owner_iff (address x W j : Int) qp hp ord.le phys.2.1 heads.1 covered
  have right := signed_owner_iff (W := W) (-((E-address x W j : Nat) : Int)) qp hp ord.le
    (by simpa using phys.2.2) (by simpa using heads.2) covered
  rw [left,right]
  simp only [Int.natAbs_natCast,Int.natAbs_neg]
  exact and_congr (or_congr Nat.dvd_iff_mod_eq_zero Nat.dvd_iff_mod_eq_zero)
    (or_congr (Nat.modEq_iff_dvd' phys.1).symm (Nat.modEq_iff_dvd' phys.1).symm)

/-- Two certified P(n+1) steps discharge all missing-source and coprimality
    premises of the signed double-hit formula on the primorial clock. -/
theorem successive_primorial_owners {E x z q h : Nat} (next : IsNextPrimeAboveCutoff z q)
    (afterQ : IsNextPrimeAboveCutoff q h) (headL : x.Coprime (primorialUpTo z))
    (headR : (E-x).Coprime (primorialUpTo z))
    (clip : forall j, j < q*h -> address x (primorialUpTo z) j <= E /\
      h < address x (primorialUpTo z) j /\ h < E-address x (primorialUpTo z) j) :
    ((Finset.range (q*h)).filter (fun j =>
      let a := address x (primorialUpTo z) j
      ownedEither q h (a : Int) /\ ownedEither q h (-((E-a : Nat) : Int)))).card = doubleCount E q h := by
  have cop {p : Nat} (pp : p.Prime) (big : z < p) : (primorialUpTo z).Coprime p :=
    (pp.coprime_iff_not_dvd.mpr (fun hit => big.not_ge ((prime_dvd_primorialUpTo_iff pp).mp hit))).symm
  apply full_owned_double_count next.1 afterQ.1 afterQ.2.1 (cop next.1 next.2.1)
    (cop afterQ.1 (next.2.1.trans afterQ.2.1)) headL headR _ clip
  intro d dp lim
  by_cases old : d <= z
  . exact Or.inl ((prime_dvd_primorialUpTo_iff dp).mpr old)
  . right
    by_cases first : d=q
    . exact Or.inl first
    . have above : q < d := lt_of_le_of_ne
        (le_of_not_gt (fun below => next.2.2 d (lt_of_not_ge old) below dp)) (Ne.symm first)
      exact Or.inr (le_antisymm lim (le_of_not_gt (fun below => afterQ.2.2 d above below dp)))

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwoSourceReplay
