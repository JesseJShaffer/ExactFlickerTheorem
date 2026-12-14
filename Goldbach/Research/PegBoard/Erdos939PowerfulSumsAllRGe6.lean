module

public import Goldbach.Research.Park01Legendre942.Park01SymmetricPrimeBridgeAndMod24Lock
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import Mathlib.Algebra.GCDMonoid.Finset

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoardErdos939And961
@[expose] public section
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

def NatFull (k n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n
def FinsetCoprime (S : Finset ℕ) : Prop := S.gcd id = 1
def Erdos939Sums (r : ℕ) : Set (Finset ℕ) :=
  {S : Finset ℕ | S.card = r - 2 ∧ FinsetCoprime S ∧ NatFull r (∑ s ∈ S, s) ∧ ∀ s ∈ S, 0 < s ∧ NatFull r s}

theorem full_two_agrees (n : ℕ) : NatFull 2 n ↔ Park01Legendre942.NatPowerful n := Iff.rfl

theorem full_two_doll {n : ℕ} (hn : 1 ≤ n) :
    NatFull 2 n ↔ ∃ S C : ℕ, 1 ≤ S ∧ 1 ≤ C ∧ Squarefree C ∧ n = S^2*C^3 :=
  (full_two_agrees n).trans (Park01Legendre942.powerful_iff_nestingDoll_r1 hn)

theorem full_pow (a r : ℕ) : NatFull r (a^r) := by
  intro p hp
  obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow d) r

def oddSlots (r : ℕ) := (range (r+1)).filter (fun j => j%2 = 1)
def piece (X Y r j : ℕ) := 2 * r.choose j * (X^(r-j) * Y^j)
def selected (X Y r j : ℕ) := if j%2 = 1 then piece X Y r j else 0

theorem odd_step (X Y r : ℕ) :
    (∑ j ∈ oddSlots (r+1), piece X Y (r+1) j) + Y*(∑ j ∈ oddSlots r, piece X Y r j) =
      X*(∑ j ∈ oddSlots r, piece X Y r j) + 2*Y*(X+Y)^r := by
  have shift (n : ℕ) : (∑ j ∈ oddSlots n, piece X Y n j) =
      ∑ j ∈ range n, selected X Y n (j+1) := by
    unfold oddSlots
    rw [sum_filter,sum_range_succ']
    simp [selected]
  rw [shift (r+1),shift r]
  have extra : (∑ j ∈ range r, selected X Y r (j+1)) =
      ∑ j ∈ range (r+1), selected X Y r (j+1) := by
    rw [sum_range_succ]
    simp [selected,piece]
  rw [extra,add_comm X Y,add_pow]
  conv_lhs =>
    rhs
    rw [← extra,← shift,oddSlots,sum_filter]
  simp only [mul_sum,← sum_add_distrib,Nat.cast_id]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have recu : piece X Y (r+1) (j+1) = Y*piece X Y r j + X*piece X Y r (j+1) := by
    unfold piece
    rw [Nat.choose_succ_succ,Nat.add_sub_add_right,pow_succ Y]
    rcases h.eq_or_lt with e|e
    · subst j; rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]; ring
    · have hh : r-j = r-(j+1)+1 := by
        have := Nat.sub_add_cancel (show j+1 ≤ r from e)
        have := Nat.sub_add_cancel h
        linarith
      rw [hh,pow_succ]; ring
  unfold selected
  rw [recu,Nat.add_mod j 1 2]
  rcases Nat.mod_two_eq_zero_or_one j with h0|h0 <;> rw [h0] <;> norm_num [piece] <;> ring

theorem binomial_difference (X Y r : ℕ) (h : Y ≤ X) :
    (X+Y)^r = (X-Y)^r + ∑ j ∈ oddSlots r, 2 * r.choose j * (X^(r-j) * Y^j) := by
  change _ = _ + ∑ j ∈ oddSlots r, piece X Y r j
  induction r with
  | zero => simp [oddSlots]
  | succ r ih =>
    rw [pow_succ,pow_succ]
    have e := odd_step X Y r
    have d := Nat.sub_add_cancel h
    nlinarith only [e,congrArg (fun z => z*X) ih,congrArg (fun z => z*Y) ih,
      congrArg (fun z => (X-Y)^r*z) d]

theorem odd_size (r : ℕ) : (oddSlots r).card + r/2 = r := by
  induction r with
  | zero => simp [oddSlots]
  | succ n ih =>
    unfold oddSlots at *
    rw [range_add_one,filter_insert]
    have hn : n+1 ∉ (range (n+1)).filter (fun j => j%2=1) := by simp
    have h := Nat.div_add_mod n 2
    have h' := Nat.div_add_mod (n+1) 2
    rw [Nat.add_mod n 1 2] at h' ⊢
    rcases Nat.mod_two_eq_zero_or_one n with e|e <;> rw [e] at h h' ⊢ <;>
      norm_num [card_insert_of_notMem hn] at h' ⊢ <;> linarith

variable {r B q : ℕ}

theorem split_three (hr : 6 ≤ r) : ∃ s : Finset ℕ, s.card+2 = r/2 ∧
    (∑ a ∈ s, a) = 2*r.choose 3 ∧ ∀ a ∈ s, 0 < a := by
  let t := r/2-3
  have ht : t+3 = r/2 := Nat.sub_add_cancel ((Nat.le_div_iff_mul_le (by norm_num)).mpr hr)
  have ht' : 2*t+6 ≤ r := by linarith [Nat.div_mul_le_self r 2]
  have hc : r*(r-1) = 2*r.choose 2 := by
    have h := Nat.choose_succ_right_eq r 1
    rw [Nat.choose_one_right] at h
    linarith
  have lo : r.choose 2 ≤ r.choose 3 := by
    have h := Nat.choose_succ_right_eq r 2
    nlinarith [Nat.sub_add_cancel (show 2 ≤ r by linarith)]
  let s := Icc 1 t
  have size : s.card = t := by simp [s]
  have bound : (∑ a ∈ s, a) ≤ t*t := by
    simpa [size] using sum_le_sum (s := s) (f := id) (g := fun _ => t)
      (fun a ha => (mem_Icc.mp ha).2)
  let c := 2*r.choose 3 - ∑ a ∈ s, a
  have big : (∑ a ∈ s, a)+t < 2*r.choose 3 := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ r by linarith),Nat.mul_le_mul ht'
      (show 2*t+1 ≤ r-1 by linarith [Nat.sub_add_cancel (show 1 ≤ r by linarith)])]
  have ct : t < c := Nat.lt_sub_of_add_lt (by linarith)
  have out : c ∉ s := fun he => ct.not_ge (mem_Icc.mp he).2
  refine ⟨insert c s,by rw [card_insert_of_notMem out,size]; exact ht,?_,?_⟩
  · rw [sum_insert out]; exact Nat.sub_add_cancel (by linarith)
  intro a ha
  rcases mem_insert.mp ha with e|e
  · linarith
  · exact (mem_Icc.mp e).1

def block (X Y r : ℕ) (v : ℕ × ℕ) := v.2 * (X^(r-v.1)*Y^v.1)

theorem build_index (hr : 6 ≤ r) :
    ∃ T : Finset (ℕ × ℕ), T.card+3 = r ∧
      (∀ v ∈ T, 1 ≤ v.1 ∧ v.1 ≤ r ∧ 0 < v.2 ∧ v.2 ≤ 2*2^r) ∧
      ∀ X Y : ℕ, Y ≤ X → (X-Y)^r + ∑ v ∈ T, block X Y r v = (X+Y)^r := by
  obtain ⟨s,hs,he,hp⟩ := split_three hr
  let d := (oddSlots r).erase 3
  let a (j : ℕ) := (j,2*r.choose j)
  let b (c : ℕ) := (3,c)
  have ia : Function.Injective a := fun _ _ h => congrArg Prod.fst h
  have ib : Function.Injective b := fun _ _ h => congrArg Prod.snd h
  have dis : Disjoint (d.image a) (s.image b) := by
    rw [disjoint_left]
    intro v hv hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨c,_,hc⟩ := mem_image.mp hn
    exact (mem_erase.mp hj).1 (congrArg Prod.fst hc.symm)
  have h3 : 3 ∈ oddSlots r := mem_filter.mpr ⟨mem_range.mpr (by linarith),by norm_num⟩
  refine ⟨d.image a ∪ s.image b,?_,?_,?_⟩
  · rw [card_union_of_disjoint dis,card_image_of_injective _ ia,card_image_of_injective _ ib]
    have e : d.card+1 = (oddSlots r).card := card_erase_add_one h3
    linarith [odd_size r]
  · intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨j1,j2⟩ := mem_filter.mp (mem_erase.mp hj).2
      have l := Nat.le_of_lt_succ (mem_range.mp j1)
      exact ⟨by change 1 ≤ j; linarith [Nat.mod_le j 2],l,
        Nat.mul_pos (by norm_num) (Nat.choose_pos l),Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)⟩
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    have hsum : c ≤ ∑ a ∈ s, a := single_le_sum (fun i _ => Nat.zero_le i) hc
    rw [he] at hsum
    exact ⟨by norm_num [b],by change 3 ≤ r; linarith,hp c hc,
      hsum.trans (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))⟩
  intro X Y h
  rw [sum_union dis,sum_image ia.injOn,sum_image ib.injOn,binomial_difference X Y r h]
  change _ + ((∑ j ∈ d, piece X Y r j) + ∑ c ∈ s, c * (X^(r-3)*Y^3)) = _
  rw [← sum_mul,he]
  exact congrArg ((X-Y)^r + ·) (sum_erase_add _ (piece X Y r) h3)

theorem indexed_full {j c : ℕ} (hj : 1 ≤ j) (hc : c ∣ B) :
    NatFull r (block (q^r) (B^r) r (j,c)) := by
  intro p hp
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  have db (e : p ∣ B) : p^r ∣ block (q^r) (B^r) r (j,c) := by
    have h := (pow_dvd_pow_of_dvd e r).trans (show B^r ∣ (B^r)^j from dvd_pow_self _ (by linarith))
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
  rcases pr.dvd_mul.mp d with a|a
  · exact db (a.trans hc)
  rcases pr.dvd_mul.mp a with a|a
  · unfold block
    rw [← pow_mul,mul_comm r,pow_mul] at a ⊢
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow a) r) _) _
  exact db (pr.dvd_of_dvd_pow (pr.dvd_of_dvd_pow a))

theorem block_absorbs {v : ℕ × ℕ} (X Y r : ℕ) (h : 1 ≤ v.1) : Y ∣ block X Y r v :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by linarith)) _) _

/-- Mixed terms share Y, although the full set has gcd one. -/
theorem mixed_not_coprime {v w : ℕ × ℕ} (X Y r : ℕ) (hY : 1 < Y)
    (hv : 1 ≤ v.1) (hw : 1 ≤ w.1) :
    ¬ Nat.Coprime (block X Y r v) (block X Y r w) := by
  intro h
  have d := Nat.dvd_gcd (block_absorbs X Y r hv) (block_absorbs X Y r hw)
  rw [h.gcd_eq_one] at d
  exact hY.ne' (Nat.dvd_one.mp d)

/-- Only the actual coefficients have to divide the anchor. -/
theorem build_set_at_anchor (hr : 6 ≤ r) (big : 1 < B) (T : Finset (ℕ × ℕ))
    (size : T.card+3 = r)
    (valid : ∀ v ∈ T, 1 ≤ v.1 ∧ v.1 ≤ r ∧ 0 < v.2 ∧ v.2 ∣ B)
    (eqn : ∀ X Y : ℕ, Y ≤ X → (X-Y)^r + ∑ v ∈ T, block X Y r v = (X+Y)^r)
    (pr : q.Prime) (hq : B < q) :
    ∃ s ∈ Erdos939Sums r, (∑ x ∈ s, x) = (q^r+B^r)^r := by
  have hB : 0 < B := by linarith
  let X := q^r
  let Y := B^r
  let f := block X Y r
  let z := (X-Y)^r
  have hX : 0 < X := pow_pos pr.pos _
  have hY : 0 < Y := pow_pos hB _
  have h : Y < X := Nat.pow_lt_pow_left hq (by linarith)
  have nd : ¬q ∣ B := fun e => hq.not_ge (Nat.le_of_dvd hB e)
  have cy (v) (hv : v ∈ T) : v.2 ∣ B := (valid v hv).2.2.2
  have sep (v w) (hv : v ∈ T) (hw : w ∈ T) (lt : v.1 < w.1) (he : f v = f w) : False := by
    have step : r-v.1 = r-w.1+(w.1-v.1) := by
      linarith [Nat.sub_add_cancel (valid w hw).2.1,Nat.sub_add_cancel (valid v hv).2.1,
        Nat.sub_add_cancel lt.le]
    unfold f block at he
    rw [step,pow_add] at he
    have ha : X^(w.1-v.1)*(v.2*Y^v.1) = w.2*Y^w.1 := by
      apply mul_left_cancel₀ (pow_pos hX (r-w.1)).ne'
      linear_combination he
    have dx : q ∣ X := dvd_pow_self _ (by linarith)
    have dw := dvd_mul_of_dvd_left (dx.trans (dvd_pow_self X
      (Nat.sub_pos_of_lt lt).ne')) (v.2*Y^v.1)
    rw [ha] at dw
    exact nd ((pr.dvd_mul.mp dw).elim (fun d => d.trans (cy w hw))
      (fun d => pr.dvd_of_dvd_pow (pr.dvd_of_dvd_pow d)))
  have inj : Set.InjOn f ↑T := by
    intro v hv w hw e
    rcases lt_trichotomy v.1 w.1 with l|l|l
    · exact (sep v w hv hw l e).elim
    · refine Prod.ext l ?_
      unfold f block at e
      rw [l] at e
      exact mul_right_cancel₀ (mul_pos (pow_pos hX _) (pow_pos hY _)).ne' e
    · exact (sep w v hw hv l e.symm).elim
  have safe (p : ℕ) (hp : p.Prime) (hz : p ∣ z) (v) (hv : v ∈ T) (hd : p ∣ f v) : False := by
    have d := hp.dvd_of_dvd_pow hz
    have l : p ∣ X ↔ p ∣ Y := ⟨fun a => (Nat.dvd_sub_iff_right h.le a).mp d,
      fun a => (Nat.dvd_sub_iff_left h.le a).mp d⟩
    have y : p ∣ Y := by
      rcases hp.dvd_mul.mp hd with a|a
      · exact (a.trans (cy v hv)).trans (dvd_pow_self _ (by linarith))
      exact (hp.dvd_mul.mp a).elim (fun b => l.mp (hp.dvd_of_dvd_pow b)) hp.dvd_of_dvd_pow
    have pe := (Nat.prime_dvd_prime_iff_eq hp pr).mp (hp.dvd_of_dvd_pow (l.mpr y))
    exact nd (pe ▸ hp.dvd_of_dvd_pow y)
  have out : z ∉ T.image f := by
    intro hz
    obtain ⟨v,hv,e⟩ := mem_image.mp hz
    have hj := (valid v hv).1
    have db : B ∣ f v := (dvd_pow_self B (show r ≠ 0 by linarith)).trans (block_absorbs X Y r hj)
    exact safe _ (Nat.minFac_prime (by linarith : B ≠ 1))
      ((Nat.minFac_dvd B).trans (e ▸ db)) v hv ((Nat.minFac_dvd B).trans db)
  let s := insert z (T.image f)
  have sum : ∑ x ∈ s, x = (X+Y)^r := by rw [sum_insert out,sum_image inj]; exact eqn X Y h.le
  refine ⟨s,⟨?_,?_,by rw [sum]; exact full_pow _ _,?_⟩,sum⟩
  · unfold s; rw [card_insert_of_notMem out,card_image_iff.mpr inj]
    exact Nat.eq_sub_of_add_eq size
  · by_contra ng
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd ng
    obtain ⟨v,hv⟩ := card_pos.mp (by linarith : 0 < T.card)
    exact safe p hp (dp.trans (gcd_dvd (mem_insert_self _ _))) v hv
      (dp.trans (gcd_dvd (mem_insert_of_mem (mem_image_of_mem f hv))))
  intro x hx
  rcases mem_insert.mp hx with e|e
  · subst x; exact ⟨pow_pos (Nat.sub_pos_of_lt h) _,full_pow _ _⟩
  obtain ⟨⟨j,c⟩,hv,rfl⟩ := mem_image.mp e
  exact ⟨mul_pos (valid _ hv).2.2.1 (mul_pos (pow_pos hX _) (pow_pos hY _)),
    indexed_full (valid _ hv).1 (cy _ hv)⟩

theorem build_set (hr : 6 ≤ r) (hB : 0 < B) (hc : ∀ c, 0 < c → c ≤ 2*2^r → c ∣ B)
    (pr : q.Prime) (hq : B < q) :
    ∃ s ∈ Erdos939Sums r, (∑ x ∈ s, x) = (q^r+B^r)^r := by
  obtain ⟨T,size,valid,eqn⟩ := build_index hr
  have big : 1 < B := Nat.lt_of_succ_le (Nat.le_of_dvd hB
    (hc 2 (by norm_num) (by have := Nat.two_pow_pos r; linarith)))
  refine build_set_at_anchor hr big T size ?_ eqn pr hq
  intro v hv
  obtain ⟨l,u,p,d⟩ := valid v hv
  exact ⟨l,u,p,hc _ p d⟩

theorem erdos_939_infinite_of_six_le : ∀ r ≥ 6, (Erdos939Sums r).Infinite := by
  intro r hr hf
  obtain ⟨m,hm⟩ := (hf.image (fun s => ∑ x ∈ s, x)).bddAbove
  let B := (2*2^r).factorial
  let q := genPrimeAt (B+m+1)
  have l : B+m+1 ≤ q := genPrimeAt_strictMono.id_le _
  obtain ⟨s,hs,eq⟩ := build_set hr (Nat.factorial_pos (2*2^r)) (fun _ => Nat.dvd_factorial)
    (genPrimeAt_prime (B+m+1)) (show B < q by linarith)
  have le : (∑ x ∈ s, x) ≤ m := hm ⟨s,hs,rfl⟩
  rw [eq] at le
  have h := (Nat.le_self_pow (by linarith : r ≠ 0) (q^r+B^r)).trans le
  exact (show m < q by linarith).not_ge ((Nat.le_self_pow (by linarith : r ≠ 0) q).trans
    ((Nat.le_add_right _ _).trans h))

theorem erdos_939_finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite :=
  fun h => erdos_939_infinite_of_six_le 6 le_rfl (h 6 (by norm_num))

theorem erdos_939_seven : (Erdos939Sums 7).Nonempty :=
  (erdos_939_infinite_of_six_le 7 (by norm_num)).nonempty

theorem erdos_939_eight : (Erdos939Sums 8).Nonempty :=
  (erdos_939_infinite_of_six_le 8 (by norm_num)).nonempty

theorem erdos_939_seven_and_eight : (Erdos939Sums 7).Nonempty ∧ (Erdos939Sums 8).Nonempty :=
  ⟨erdos_939_seven,erdos_939_eight⟩

end
end ExactFlickerTheorem.Research.PegBoardErdos939And961
