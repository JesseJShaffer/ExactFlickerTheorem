import Goldbach.Research.PairedContinuation.LegendreVoidRails
import Mathlib.Data.Nat.Periodic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Physical prefix phases admitting a square difference on an earlier FTDM frame. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FrameShield

open WitnessReturn
open LegendreClosure.LegendreSingleSquareShellCapstone

/-- Nonzero endpoint residues for which the discriminant can be a square, including zero. -/
noncomputable def localFramePhases (p t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range p).filter fun a => a ≠ 0 ∧ IsSquare ((t : ZMod p)^2 - a)

theorem mem_localFramePhases {a p t : ℕ} : a ∈ localFramePhases p t ↔
    a < p ∧ a ≠ 0 ∧ IsSquare ((t : ZMod p)^2-a) := by
  classical
  simp [localFramePhases]

/-- A translated square test passes exactly half the nonzero endpoint phases at an odd prime. -/
theorem local_frame_half {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (t : ℕ) :
    2*(localFramePhases p t).card = p-1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let squares := (Finset.univ : Finset (ZMod p)).filter IsSquare
  have tag (x : ZMod p) : quadraticChar (ZMod p) x =
      (if IsSquare x then (2 : ℤ) else 0) - 1 - (if x=0 then 1 else 0) := by
    by_cases hx : x=0
    · subst x
      simp
    by_cases sqr : IsSquare x
    · simp [hx,sqr,(quadraticChar_one_iff_isSquare hx).mpr sqr]
    · simp [hx,sqr,quadraticChar_neg_one_iff_not_isSquare.mpr sqr]
  have total := quadraticChar_sum_zero (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  simp_rw [tag, Finset.sum_sub_distrib] at total
  simp [Finset.sum_ite,ZMod.card] at total
  change (squares.card : ℤ)*2-(p : ℤ)-1=0 at total
  have square_total : 2*squares.card=p+1 := by
    have hZ : ((2 * squares.card : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat.inj hZ
  have center : (t : ZMod p)^2 ∈ squares :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(t : ZMod p),sq _⟩⟩
  have bij : (localFramePhases p t).card = (squares.erase ((t : ZMod p)^2)).card := by
    refine Finset.card_bij (fun a _ => (t : ZMod p)^2-a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨lt,ne,square⟩ := mem_localFramePhases.mp ha
      have anz : (a : ZMod p) ≠ 0 := by
        intro h
        have := congrArg ZMod.val h
        simp [ZMod.val_natCast,Nat.mod_eq_of_lt lt] at this
        exact ne this
      exact Finset.mem_erase.mpr ⟨by simpa using anz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,square⟩⟩
    · intro a ha b hb eqn
      have h : (a : ZMod p) = b := sub_right_inj.mp eqn
      have val := congrArg ZMod.val h
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_localFramePhases.mp ha).1,
        Nat.mod_eq_of_lt (mem_localFramePhases.mp hb).1] using val
    · intro x hx
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
      let a := (t : ZMod p)^2-x
      have az : a ≠ 0 := sub_ne_zero.mpr ne.symm
      have av : (a.val : ZMod p)=a := ZMod.natCast_zmod_val a
      have back : (t : ZMod p)^2-a.val=x := by rw [av]; dsimp [a]; ring
      refine ⟨a.val,mem_localFramePhases.mpr ⟨a.val_lt,?_,?_⟩,back⟩
      · intro h
        apply az
        simpa only [h,Nat.cast_zero] using av.symm
      · rw [back]
        exact (Finset.mem_filter.mp mem).2
  rw [bij,Finset.card_erase_of_mem center]
  have hs1 : 1 ≤ squares.card := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨(t : ZMod p)^2, center⟩)
  linarith [Nat.sub_add_cancel hs1, Nat.sub_add_cancel hp.one_le]

/-- One residue per source, clipped to a complete physical period. -/
noncomputable def phaseBank (P : Finset ℕ) (rail : ℕ) (C : ℕ → Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (12*∏ p ∈ P,p)).filter fun n =>
    n%12=rail ∧ ∀ p ∈ P, n%p ∈ C p

private theorem crt_card {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b)
    (X Y : Finset ℕ) (xb : ∀ x ∈ X, x < a) (yb : ∀ y ∈ Y, y < b) :
    ((Finset.range (a*b)).filter fun n => n%a ∈ X ∧ n%b ∈ Y).card = X.card*Y.card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun n _ => (n%a,n%b)) ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_product.mpr (Finset.mem_filter.mp hn).2
  · intro x hx y hy h
    have he := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      (show x ≡ y [MOD a] ∧ x ≡ y [MOD b] from Prod.mk.inj h)
    exact he.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    let c := Nat.chineseRemainder cop x y
    have h1 : (c.val%(a*b))%a=x := by rw [Nat.mod_mul_right_mod,c.property.1,Nat.mod_eq_of_lt (xb x hx)]
    have h2 : (c.val%(a*b))%b=y := by rw [Nat.mod_mul_left_mod,c.property.2,Nat.mod_eq_of_lt (yb y hy)]
    exact ⟨c.val%(a*b),Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha hb)),
      by rwa [h1],by rwa [h2]⟩,Prod.ext h1 h2⟩

/-- For any independent physical phase filters, cardinalities multiply on one 12-rail. -/
theorem phaseBank_card (P : Finset ℕ) {rail : ℕ} (hr : rail<12) (C : ℕ → Finset ℕ)
    (sources : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (bounds : ∀ p ∈ P, ∀ x ∈ C p, x<p) :
    (phaseBank P rail C).card = ∏ p ∈ P, (C p).card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have eqn : phaseBank ∅ rail C = {rail} := by
      ext n
      simp only [phaseBank,Finset.prod_empty,mul_one,Finset.mem_filter,Finset.mem_range,
        Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true,Finset.mem_singleton]
      constructor
      · rintro ⟨lt,h⟩
        rwa [Nat.mod_eq_of_lt lt] at h
      · rintro rfl
        exact ⟨hr,Nat.mod_eq_of_lt hr⟩
    simp [eqn]
  | @insert p S fresh ih =>
    have ps := sources p (Finset.mem_insert_self p S)
    have ss := fun d (hd : d ∈ S) => sources d (Finset.mem_insert_of_mem hd)
    have sb := fun d (hd : d ∈ S) => bounds d (Finset.mem_insert_of_mem hd)
    let W := 12*∏ d ∈ S,d
    have Wpos : 0 < W := Nat.mul_pos (by norm_num) (Finset.prod_pos fun d hd => (ss d hd).1.pos)
    have cop12 : p.Coprime 12 := by
      rw [show 12=2*(2*3) by norm_num, Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
      have hp2 : p ≠ 2 := Nat.ne_of_gt (by linarith [ps.2])
      have hp3 : p ≠ 3 := Nat.ne_of_gt (by linarith [ps.2])
      exact ⟨(Nat.coprime_primes ps.1 Nat.prime_two).mpr hp2,
        (Nat.coprime_primes ps.1 Nat.prime_two).mpr hp2,
        (Nat.coprime_primes ps.1 Nat.prime_three).mpr hp3⟩
    have cop : p.Coprime W := Nat.coprime_mul_iff_right.mpr ⟨cop12,Nat.Coprime.prod_right
      fun d hd => (Nat.coprime_primes ps.1 (ss d hd).1).mpr (fun e => fresh (e ▸ hd))⟩
    have split : phaseBank (insert p S) rail C =
        (Finset.range (p*W)).filter (fun n => n%p ∈ C p ∧ n%W ∈ phaseBank S rail C) := by
      ext n
      have twelve : 12 ∣ W := dvd_mul_right ..
      have push : ∀ d ∈ S, (n%W)%d = n%d := fun d hd =>
        Nat.mod_mod_of_dvd _ ((Finset.dvd_prod_of_mem (fun x => x) hd).trans (dvd_mul_left ..))
      simp only [phaseBank,Finset.mem_filter,Finset.mem_range,Finset.prod_insert fresh,
        Finset.forall_mem_insert,show 12*(p*∏ d ∈ S,d)=p*W by dsimp [W]; ring,
        Nat.mod_mod_of_dvd n twelve]
      constructor
      · rintro ⟨lo,rr,hp,rest⟩
        exact ⟨lo,hp,Nat.mod_lt _ Wpos,rr,fun d hd => by rw [push d hd]; exact rest d hd⟩
      · rintro ⟨lo,hp,_,rr,rest⟩
        exact ⟨lo,rr,hp,fun d hd => by rw [← push d hd]; exact rest d hd⟩
    rw [split,crt_card ps.1.pos Wpos cop (C p) (phaseBank S rail C) (bounds p (Finset.mem_insert_self p S))
      (fun n hn => Finset.mem_range.mp (Finset.mem_filter.mp hn).1),ih ss sb,Finset.prod_insert fresh]

def unitsAt (p : ℕ) : Finset ℕ := (Finset.range p).erase 0

noncomputable def shieldPhases (P : Finset ℕ) (rail s : ℕ) (frames : Finset ℕ) : Finset ℕ :=
  phaseBank P rail unitsAt \ frames.biUnion (fun m => phaseBank P rail (fun p => localFramePhases p (s+m)))

/-- Each eligible earlier frame occupies exactly 1/2^k of the prefix phase tests.
Their union may share addresses. The inequality credits all untouched phases once. -/
theorem shield_population (P : Finset ℕ) {rail : ℕ} (hr : rail<12) (s : ℕ) (frames : Finset ℕ)
    (sources : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    (∏ p ∈ P, (p-1)) ≤ (shieldPhases P rail s frames).card + frames.card*(∏ p ∈ P, ((p-1)/2)) := by
  classical
  let bank := phaseBank P rail unitsAt
  let hit := fun m => phaseBank P rail (fun p => localFramePhases p (s+m))
  have base : bank.card=∏ p ∈ P, (p-1) := by
    rw [show bank=phaseBank P rail unitsAt by rfl,phaseBank_card P hr unitsAt sources
      (fun _ _ _ h => Finset.mem_range.mp (Finset.mem_erase.mp h).2)]
    refine Finset.prod_congr rfl ?_
    intro p hp
    rw [unitsAt,Finset.card_erase_of_mem (Finset.mem_range.mpr (sources p hp).1.pos),Finset.card_range]
  have count (m : ℕ) : (hit m).card=∏ p ∈ P, ((p-1)/2) := by
    rw [show hit m=phaseBank P rail (fun p => localFramePhases p (s+m)) by rfl,
      phaseBank_card P hr _ sources (fun _ _ _ h => (mem_localFramePhases.mp h).1)]
    refine Finset.prod_congr rfl ?_
    intro p hp
    obtain ⟨prime,ge⟩ := sources p hp
    have hhalf := local_frame_half prime (Nat.ne_of_gt (by linarith)) (s+m)
    rw [← hhalf, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
  have covered := Finset.card_biUnion_le (s := frames) (t := hit)
  simp_rw [count] at covered
  rw [Finset.sum_const,smul_eq_mul] at covered
  have split := Finset.card_sdiff_add_card_inter bank (frames.biUnion hit)
  have inc := Finset.card_le_card (Finset.inter_subset_right (s₁ := bank) (s₂ := frames.biUnion hit))
  change (∏ p ∈ P, (p-1)) ≤ (bank \ frames.biUnion hit).card + _
  rw [← base, ← split]
  exact Nat.add_le_add_left (inc.trans covered) _

/-- Each independent odd prime doubles the ratio of head phases to phases passing one frame. -/
theorem head_to_frame_ratio (P : Finset ℕ) (sources : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    (∏ p ∈ P, (p-1)) = 2^P.card * (∏ p ∈ P, ((p-1)/2)) := by
  calc (∏ p ∈ P, (p-1)) = ∏ p ∈ P, (2*((p-1)/2)) := by
         refine Finset.prod_congr rfl ?_
         intro p hp
         obtain ⟨prime,ge⟩ := sources p hp
         have hp2 : p % 2 = 1 := Nat.odd_iff.mp (prime.odd_of_ne_two (Nat.ne_of_gt (by linarith)))
         have hsub : p - 1 = 2 * (p / 2) := by
           linarith [Nat.div_add_mod p 2, Nat.sub_add_cancel prime.one_le]
         rw [hsub, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
       _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]

/-- Fewer eligible frames than the doubling factor leave a nonempty physical phase bank. -/
theorem shield_nonempty (P : Finset ℕ) {rail : ℕ} (hr : rail<12) (s : ℕ) (frames : Finset ℕ)
    (sources : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (few : frames.card<2^P.card) :
    (shieldPhases P rail s frames).Nonempty := by
  classical
  have halfPos : 0 < ∏ p ∈ P, ((p-1)/2) := Finset.prod_pos fun p hp =>
    Nat.div_pos (by linarith [(sources p hp).2, Nat.sub_add_cancel (sources p hp).1.one_le]) Nat.zero_lt_two
  have total := head_to_frame_ratio P sources
  have room := shield_population P hr s frames sources
  have loss := Nat.mul_lt_mul_of_pos_right few halfPos
  exact Finset.card_pos.mp (by linarith)

/-- One complete physical wave, clipped at any starting address, contains a representative
of every retained phase. This also locates a survivor inside either half of a two-wave clip. -/
theorem lift_in_wave {a W : ℕ} (ha : a<W) (L : ℕ) : ∃ n ∈ Finset.Ico L (L+W), n%W=a := by
  have pos : 0<W := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have rem := Nat.mod_lt L pos
  have clock := Nat.div_add_mod L W
  by_cases before : L%W ≤ a
  · exact ⟨W*(L/W)+a,Finset.mem_Ico.mpr ⟨by linarith,by linarith [Nat.zero_le (L%W)]⟩,by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ha]⟩
  · exact ⟨W*(L/W+1)+a,Finset.mem_Ico.mpr ⟨by nlinarith [Nat.zero_le a],by nlinarith [Nat.le_of_not_ge before]⟩,
      by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ha]⟩

/-- Every full clock period contains each selected phase exactly once, at any starting address. -/
theorem phases_in_one_wave {W : ℕ} (C : Finset ℕ) (bounded : ∀ a ∈ C, a < W) (L : ℕ) :
    ((Finset.Ico L (L+W)).filter (fun n => n % W ∈ C)).card = C.card := by
  rw [Nat.filter_Ico_card_eq_of_periodic L W _ (fun n => by rw [Nat.add_mod_right]),
    Nat.count_eq_card_filter_range]
  congr 1
  ext n
  by_cases hn : n < W
  · simp [hn, Nat.mod_eq_of_lt hn]
  · simp [hn]
    exact fun h => hn (bounded n h)

/-- Counts on a sequence of adjacent complete waves, including the two halves of a bisection. -/
theorem phases_in_wave_blocks {W : ℕ} (C : Finset ℕ) (bounded : ∀ a ∈ C, a < W) (L k : ℕ) :
    ((Finset.Ico L (L+k*W)).filter (fun n => n % W ∈ C)).card = k*C.card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have start : L ≤ L+k*W := Nat.le_add_right ..
    have stop : L+k*W ≤ L+k*W+W := Nat.le_add_right ..
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Finset.Ico_union_Ico_eq_Ico start stop,
      Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.Ico_disjoint_Ico_consecutive L (L+k*W) (L+k*W+W))),
      ih, phases_in_one_wave C bounded, Nat.succ_mul]

/-- Each residue of a source of period d dividing W strikes exactly W/d times per half. -/
theorem source_hits_per_wave {d W a : ℕ} (ha : a < d) (sync : d ∣ W) (L : ℕ) :
    ((Finset.Ico L (L+W)).filter (fun n => n % d = a)).card = W/d := by
  obtain ⟨k,rfl⟩ := sync
  have bounded : ∀ b ∈ ({a} : Finset ℕ), b < d := by simpa using ha
  simpa [Nat.mul_comm k d, Nat.mul_div_cancel_left _ (Nat.lt_of_le_of_lt (Nat.zero_le a) ha)] using
    phases_in_wave_blocks {a} bounded L k

/-- A shielded endpoint cannot be a difference of squares centered on any of its excluded
frames. The endpoint is the full natural address, including its primorial quotient. -/
theorem no_square_difference {P : Finset ℕ} {rail s n m : ℕ} {frames : Finset ℕ}
    (onWave : n%(12*∏ p ∈ P,p) ∈ shieldPhases P rail s frames) (hm : m ∈ frames) :
    ¬∃ u : ℕ, n+u^2=(s+m)^2 := by
  classical
  rintro ⟨u,h⟩
  obtain ⟨head,miss⟩ := Finset.mem_sdiff.mp onWave
  obtain ⟨range,rr,old⟩ := Finset.mem_filter.mp head
  apply miss
  refine Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_filter.mpr ⟨range,rr,?_⟩⟩
  intro p hp
  have dv : p ∣ 12*∏ d ∈ P,d := (Finset.dvd_prod_of_mem (fun d => d) hp).trans (dvd_mul_left ..)
  have localHead := Finset.mem_erase.mp (old p hp)
  have image := congrArg (fun a : ℕ => (a : ZMod p)) h
  push_cast at image
  apply mem_localFramePhases.mpr
  refine ⟨Finset.mem_range.mp localHead.2,localHead.1,?_⟩
  rw [Nat.mod_mod_of_dvd _ dv,ZMod.natCast_mod]
  exact ⟨(u : ZMod p),by push_cast; rw [← image]; ring⟩

/-- Offsets that have the product rail required by the prime cofactor frame. -/
def railOffsets (rail s B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter fun m => cofactorProductRail (s+m)=rail

/-- Half-sum phases modulo 6 reaching a specified product rail modulo 12. -/
def frameResidues (rail : ℕ) : Finset ℕ :=
  (Finset.range 6).filter fun t => cofactorProductRail t = rail

theorem frame_residue_counts : (frameResidues 1).card = 2 ∧ (frameResidues 5).card = 1 ∧
    (frameResidues 7).card = 2 ∧ (frameResidues 11).card = 1 := ⟨rfl,rfl,rfl,rfl⟩

/-- The eligible frame count on each rail is independent of the initial shell phase over six steps. -/
theorem railOffsets_blocks (rail s k : ℕ) :
    (railOffsets rail s (k*6)).card = k*(frameResidues rail).card := by
  have phase (t : ℕ) : t % 6 ∈ frameResidues rail ↔ cofactorProductRail t = rail := by
    have reduce : cofactorProductRail (t % 6) = cofactorProductRail t := by
      unfold cofactorProductRail
      rw [Nat.mod_mod, Nat.mod_mod_of_dvd t (show 2 ∣ 6 from ⟨3,rfl⟩)]
    constructor
    · intro ht
      exact reduce.symm.trans (Finset.mem_filter.mp ht).2
    · intro ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), reduce.trans ht⟩
  have bounded : ∀ a ∈ frameResidues rail, a < 6 := fun _ ha =>
    Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  rw [← phases_in_wave_blocks (frameResidues rail) bounded (s+1) k]
  refine Finset.card_bij (fun m _ => s+m) ?_ ?_ ?_
  · intro m hm
    obtain ⟨clip,tag⟩ := Finset.mem_filter.mp hm
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp clip
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith,by linarith⟩,(phase _).mpr tag⟩
  · intro a _ b _ eqn
    linarith
  · intro n hn
    obtain ⟨clip,tag⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp clip
    have back : s+(n-s)=n := Nat.add_sub_of_le (by linarith)
    refine ⟨n-s,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith,by linarith [Nat.succ_le_of_lt hi]⟩,?_⟩,back⟩
    rw [back]
    exact (phase n).mp tag

/-- With k+2 prefix primes, the first 6·2^k frames leave half of the unit bank on
rails 1 and 7 and three quarters on rails 5 and 11, as simultaneous lower bounds. -/
theorem four_rail_floor (P : Finset ℕ) (s k : ℕ) (depth : P.card = k+2)
    (sources : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    let head := ∏ p ∈ P, (p-1)
    let protectedCount := fun r => (shieldPhases P r s (railOffsets r s (2^k*6))).card
    head ≤ 2*protectedCount 1 ∧ 3*head ≤ 4*protectedCount 5 ∧
    head ≤ 2*protectedCount 7 ∧ 3*head ≤ 4*protectedCount 11 := by
  dsimp only
  let H := ∏ p ∈ P, ((p-1)/2)
  have scale : (∏ p ∈ P, (p-1)) = 4*(2^k*H) := by
    rw [head_to_frame_ratio P sources,depth,pow_add]
    dsimp [H]
    ring
  have bound (r : ℕ) (hr : r < 12) : 4*(2^k*H) ≤
      (shieldPhases P r s (railOffsets r s (2^k*6))).card + (frameResidues r).card*(2^k*H) := by
    have pop := shield_population P hr s (railOffsets r s (2^k*6)) sources
    rw [scale,railOffsets_blocks] at pop
    simpa only [H,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using pop
  obtain ⟨c1,c5,c7,c11⟩ := frame_residue_counts
  have h1 := bound 1 (by norm_num)
  have h5 := bound 5 (by norm_num)
  have h7 := bound 7 (by norm_num)
  have h11 := bound 11 (by norm_num)
  rw [c1] at h1
  rw [c5] at h5
  rw [c7] at h7
  rw [c11] at h11
  rw [scale]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- On the shield, both factor addresses move away from the square diagonal. Every true
later FTDM owner has its first offset above B and keeps its exact GPF address. -/
theorem shield_owner_frame {P : Finset ℕ} {A s q n B rail : ℕ}
    (hA : 0<A) (qp : q.Prime) (large : 3<q) (qs : q≤s)
    (onWave : n%(12*∏ p ∈ P,p) ∈ shieldPhases P rail s (railOffsets rail s B))
    (hit : n ∈ earlierOwnerPositions A s q) :
    ∃ m, B<m ∧ n=q*(q+2*(s-q)+2*m) ∧ 2*q*(B+1) ≤ (s-q)^2+2*s ∧
      q ∈ FlickerFTDMTransmission.frameWinners A (2*(s+m)) := by
  classical
  obtain ⟨m,hm,address⟩ := Finset.mem_image.mp hit
  obtain ⟨clip,bitmap⟩ := Finset.mem_filter.mp hm
  have range := Finset.mem_Icc.mp clip
  have mpos : 0<m := (Nat.zero_lt_succ _).trans_le range.1
  have eqs : q+(s-q)=s := Nat.add_sub_of_le qs
  let r := q+2*(s-q)+2*m
  have re : 2*(s+m)-q=r := Nat.sub_eq_of_eq_add (by dsimp [r]; linarith)
  have rp := ((ForwardBitmapStepping.mem_frameWinners hA).mp bitmap).2.2
  rw [re] at rp
  have residue {d : ℕ} (prime : d.Prime) (gt : 3<d) : d%2=1 ∧ d%3≠0 := by
    refine ⟨Nat.odd_iff.mp (prime.odd_of_ne_two (Nat.ne_of_gt (by linarith))),?_⟩
    intro div
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero div)
    linarith
  have oq := residue qp large
  have orr := residue rp (by dsimp [r]; linarith)
  have prodRail := product_rail_of_even_frame oq.1 orr.1 oq.2 orr.2
    (show q+r=2*(s+m) by dsimp [r]; linarith)
  change q*r=n at address
  have rr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp onWave).1).2.1
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..)] at rr
  have after : B<m := by
    by_contra! early
    have enabled : m ∈ railOffsets rail s B := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨mpos,early⟩,by rw [← prodRail,address,rr]⟩
    apply no_square_difference onWave enabled
    refine ⟨s-q+m,?_⟩
    rw [← address,← eqs]
    dsimp [r]
    simp only [Nat.add_sub_cancel_left]
    ring
  have hi : 2*q*m ≤ (s-q)^2+2*s := by
    have := (Nat.le_div_iff_mul_le (Nat.mul_pos Nat.zero_lt_two qp.pos)).mp range.2
    simpa only [Nat.mul_comm m] using this
  exact ⟨m,after,address.symm,(Nat.mul_le_mul_left (2*q) after).trans hi,bitmap⟩

/-- Exact prime and late-owner populations on any union of shielded rough rail positions. -/
theorem frame_shield_exact_partition {A s z l h wheel B : ℕ} {P T : Finset ℕ}
    (hA : 0 < A) (hz : 3 ≤ z) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors wheel z l h)
    (phase : ∀ n ∈ T, n % (12*∏ p ∈ P, p) ∈ shieldPhases P (n%12) s (railOffsets (n%12) s B)) :
    T.card = (primesOnSubset T).card + ∑ q ∈ (bp2Primes z s).filter
      (fun q => 2*q*(B+1) ≤ (s-q)^2+2*s), (T ∩ earlierOwnerPositions A s q).card := by
  classical
  rw [subset_single_square_shell_exact_partition shell rough,
    subset_bp2_card_eq_sum_owner_fibers shell cube rough, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨qi,qp⟩ := Finset.mem_filter.mp hq
  obtain ⟨zq,qs⟩ := Finset.mem_Ioc.mp qi
  rw [native_owner_eq_earlier_positions hA shell cube rough hq
    (Nat.odd_iff.mp (qp.odd_of_ne_two (Nat.ne_of_gt (by linarith))))]
  split_ifs with cut
  · rfl
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨ht,hit⟩ := Finset.mem_inter.mp hn
    obtain ⟨_,_,_,bound,_⟩ := shield_owner_frame hA qp (Nat.lt_of_le_of_lt hz zq) qs (phase n ht) hit
    exact cut bound

/-- A strict deficit of the remaining physical LPF owners supplies a prime in the shell. -/
theorem prime_of_frame_shield {A s z l h wheel B : ℕ} {P T : Finset ℕ}
    (hA : 0 < A) (hz : 3 ≤ z) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors wheel z l h)
    (phase : ∀ n ∈ T, n % (12*∏ p ∈ P, p) ∈ shieldPhases P (n%12) s (railOffsets (n%12) s B))
    (room : (∑ q ∈ (bp2Primes z s).filter (fun q => 2*q*(B+1) ≤ (s-q)^2+2*s),
      (T ∩ earlierOwnerPositions A s q).card) < T.card) : ∃ n ∈ T, n.Prime := by
  have partition := frame_shield_exact_partition hA hz shell cube rough phase
  obtain ⟨n, hn⟩ := Finset.card_pos.mp (show 0 < (primesOnSubset T).card by linarith)
  exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩

/-- A shielded complement of a known prime summand returns a paired FTDM winner at E. -/
theorem returned_winner_of_frame_shield {A E s z l h wheel B : ℕ} {C X P : Finset ℕ}
    (hA : 0 < A) (hz : 3 ≤ z) (fit : ∀ F ∈ C, F ≤ E/2) (old : X ⊆ bank A C)
    (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : X.image (E-·) ⊆ bp1RoughSurvivors wheel z l h)
    (phase : ∀ n ∈ X.image (E-·), n % (12*∏ p ∈ P, p) ∈
      shieldPhases P (n%12) s (railOffsets (n%12) s B))
    (room : (∑ q ∈ (bp2Primes z s).filter (fun q => 2*q*(B+1) ≤ (s-q)^2+2*s),
      (X.image (E-·) ∩ earlierOwnerPositions A s q).card) < (X.image (E-·)).card) :
    ∃ x ∈ X, x ∈ FlickerFTDMTransmission.frameWinners A E := by
  obtain ⟨n,hn,hp⟩ := prime_of_frame_shield hA hz shell cube rough phase room
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
  exact ⟨x,hx,(mem_return hA fit (old hx)).mpr hp⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FrameShield
