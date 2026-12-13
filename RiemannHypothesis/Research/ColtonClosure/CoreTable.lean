module

public import RiemannHypothesis.Research.ColtonClosure.PrimeBracketCheck
public import RiemannHypothesis.Research.ColtonClosure.RefactorableWitness

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

/-- Byte i is the exact count at i. Verified from the empty prefix, one
address at a time, using the same bounded anchor as the long prefix. -/
def piBytes : ℕ := 0xdededddddddddddddddddddddddddddddddddddddcdcdcdcdcdcdcdcdbdbdbdbdbdbdadadadadadad9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d8d8d8d8d8d8d7d7d6d6d6d6d6d6d6d6d6d6d6d6d5d5d5d5d4d4d3d3d3d3d2d2d2d2d2d2d1d1d0d0d0d0d0d0cfcfcfcfcececdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcccccccccccccccccccccbcbcbcbcbcbcbcbcbcbcbcbcacacacacacac9c9c8c8c8c8c8c8c7c7c7c7c7c7c6c6c6c6c5c5c5c5c5c5c5c5c5c5c5c5c4c4c4c4c4c4c4c4c3c3c3c3c3c3c2c2c2c2c2c2c1c1c1c1c1c1c1c1c1c1c0c0c0c0c0c0c0c0bfbfbfbfbfbfbfbfbfbfbebebdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbdbcbcbcbcbcbcbbbbbbbbbbbbbabababababababab9b9b9b9b9b9b8b8b8b8b8b8b7b7b7b7b6b6b5b5b5b5b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b3b3b3b3b3b3b2b2b1b1b1b1b1b1b1b1b1b1b0b0afafafafafafafafafafaeaeaeaeaeaeadadacacacacacacacacacacababaaaaaaaaaaaaa9a9a9a9a8a8a8a8a8a8a8a8a8a8a8a8a7a7a7a7a7a7a6a6a6a6a6a6a6a6a5a5a5a5a5a5a4a4a4a4a4a4a3a3a3a3a2a2a2a2a2a2a2a2a2a2a2a2a2a2a1a1a1a1a1a1a0a0a0a0a0a09f9f9f9f9e9e9e9e9e9e9e9e9d9d9d9d9d9d9d9d9d9d9c9c9c9c9c9c9c9c9b9b9b9b9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9999999998989797979796969696969696969696969696969595959594949393939392929292929292929292929292929191919191919191919190908f8f8f8f8e8e8d8d8d8d8d8d8d8d8d8d8c8c8b8b8b8b8b8b8b8b8b8b8b8b8a8a8a8a8a8a8a8a8a8a89898989898989898989898989898888888887878787878787878686868685858585858584848484848484848383838382828282828281818181818180808080808080807f7f7f7f7f7f7f7f7f7f7e7e7e7e7e7e7e7e7d7d7d7d7d7d7d7d7d7d7c7c7c7c7c7c7c7c7b7b7b7b7b7b7a7a7a7a7979797979797979797979797878777777777777767676767676757575757474737373737373737373737272727272727272727272727171707070706f6f6f6f6f6f6e6e6e6e6e6e6d6d6c6c6c6c6c6c6b6b6b6b6b6b6a6a6a6a6a6a6a6a6a6a69696969696968686767676767676666666666666565656565656565656564646464646463636363636363636363636363636363636362626161616161616161616161616060606060605f5f5f5f5e5e5e5e5e5e5e5e5d5d5d5d5c5c5c5c5c5c5c5c5b5b5b5b5b5b5b5b5b5b5b5b5a5a5a5a5959585858585757575757575757565656565656555555555454545454545353525252525252525252525151505050505050505050504f4f4f4f4f4f4f4f4e4e4e4e4d4d4d4d4d4d4d4d4c4c4c4c4c4c4b4b4b4b4a4a4a4a4a4a49494949494948484848484848484747474747474646464645454444444444444444444443434343434342424242424242424242424242424141414140403f3f3f3f3e3e3e3e3e3e3e3e3e3e3e3e3e3e3d3d3d3d3d3d3d3d3d3d3c3c3b3b3b3b3a3a3a3a3a3a3939383838383838373737373737363636363636353535353535353535353434333333333333323232323131303030302f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2e2e2e2e2e2e2e2e2e2d2d2c2c2c2c2b2b2a2a2a2a2a2a2a2a2a2a29292828282828282727272727272626262625252525252524242424242423232222222222222222222221212020202020201f1f1f1f1e1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1c1c1b1b1b1b1a1a1919191918181818181818181717171717171616161615151515151514141313131312121212121211111010101010100f0f0f0f0f0f0e0e0e0e0d0d0c0c0c0c0b0b0b0b0b0b0a0a0909090909090808080807070606060605050404040403030202010000

def bytePi (i : ℕ) := piBytes / (1 <<< (8*i)) % 256

theorem byte_steps : (List.range 35).all (fun a => (List.range 40).all fun b =>
    let i := b+40*a
    (bytePi i + primeBlock 0 i 1).beq (bytePi (i+1))) = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))

theorem byte_exact {i : ℕ} (hi : i ≤ 1400) : bytePi i = i.primeCounting := by
  induction i with
  | zero => rw [Nat.primeCounting_zero];rfl
  | succ i ih =>
    have e := List.all_eq_true.mp (List.all_eq_true.mp byte_steps (i/40)
      (List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by norm_num)).mpr hi))) (i%40)
      (List.mem_range.mpr (Nat.mod_lt i (by norm_num)))
    dsimp only at e
    rw [Nat.mod_add_div,Nat.beq_eq,ih (by linarith),prime_block_exact 0 _ _ (by norm_num)
      (by linarith)] at e
    exact e.symm

def capRead : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | k+1,d,c,g =>
    if c.beq 0 then d.ble g else
      let p := c%2048
      p.ble g && capRead k (d/(p^(c/2048%32))) (c/65536) g

theorem cap_sound {l d c g : ℕ} (hd : 0 < d) (h : 0 < tauRead l d c)
    (he : capRead l d c g = true) (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) : p ≤ g := by
  induction l generalizing d c with
  | zero => simp [tauRead] at h
  | succ l ih =>
    rw [tauRead] at h
    rw [capRead] at he
    dsimp only at h he
    split at he
    · exact (Nat.le_of_dvd hd hpd).trans (bleV.mp he)
    · rename_i hz
      rw [ite_eq_right hz] at h
      simp only [Bool.and_eq_true,bleV] at he
      split at h
      · rename_i hg
        simp only [Bool.and_eq_true,Nat.beq_eq] at hg
        let q := c%2048
        let e := c/2048%32
        have hq := (gate_read (show q ≤ 1054729 by
          exact (Nat.mod_lt c (by norm_num : 0 < 2048)).le.trans (by norm_num))).mp hg.1.1
        have heq := Nat.mul_div_cancel' (show q^e ∣ d from Nat.dvd_of_mod_eq_zero hg.1.2)
        have hx : p ∣ q^e * (d/q^e) := heq.symm ▸ hpd
        rcases hp.dvd_mul.mp hx with ha|ha
        · exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow ha)).le.trans he.1
        exact ih (Nat.pos_of_mul_pos_left (heq.symm ▸ hd)) (Nat.pos_of_mul_pos_left h) he.2 ha
      · contradiction

structure Entry where
  d : ℕ
  g : ℕ
  i : ℕ
  k : ℕ
  f : ℕ
  v : ℕ
  s : ℕ
  t : ℕ
  w : ℕ
  code : ℕ

def validEntry (r a b : ℕ) (e : Entry) : Bool :=
  let m := tauRead 9 e.d e.code
  (2:ℕ).ble e.d && a.ble e.d && e.d.ble b && (1:ℕ).ble m && (e.d%(r*m)).beq 0 &&
  capRead 9 e.d e.code e.g && e.g.ble 1400 && (bytePi e.g).beq e.i &&
  logRead e.d e.k e.f e.v && logRead e.g e.s e.t e.w &&
  (if r.beq 4 then (17:ℕ).ble e.g && (50001:ℕ).ble (e.d*(e.g+1)) else true)

structure GoodEntry (r : ℕ) (e : Entry) : Prop where
  size : 2 ≤ e.d
  hit : r*e.d.divisors.card ∣ e.d
  cap : gpfOf e.d ≤ e.g
  count : e.g.primeCounting = e.i
  dl : gridScale e.f ≤ log e.d
  gu : log e.g ≤ gridScale e.w
  base : r = 4 → 17 ≤ e.g ∧ 50000 < e.d*(e.g+1)

theorem entry_sound {r a b : ℕ} {e : Entry} (he : validEntry r a b e = true) :
    a ≤ e.d ∧ e.d ≤ b ∧ GoodEntry r e := by
  simp only [validEntry,Bool.and_eq_true,bleV,Nat.beq_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd,ha⟩,hb⟩,ht⟩,hh⟩,hc⟩,hg⟩,hi⟩,hl⟩,hu⟩,hx⟩ := he
  have hp : 0 < e.d := by linarith
  refine ⟨ha,hb,hd,?_,?_,(byte_exact hg).symm.trans hi,(logRead_sound hl).1,
    (logRead_sound hu).2,?_⟩
  · rw [tau_read_sound _ _ _ hp ht]
    exact Nat.dvd_of_mod_eq_zero hh
  · have h := gpfOf_prime_and_dvd hd
    exact cap_sound hp ht hc _ h.1 h.2.1
  · intro h
    subst r
    rw [ite_eq_left rfl,Bool.and_eq_true,bleV,bleV] at hx
    exact hx

inductive CoreTree where
  | leaf (e : Entry)
  | fork (m : ℕ) (l r : CoreTree)

namespace CoreTree

def ok (r : ℕ) : ℕ → ℕ → CoreTree → Bool
  | a,b,.leaf e => validEntry r a b e
  | a,b,.fork m l t => a.ble m && m.ble b && ok r a m l && ok r (m+1) b t

def keys : CoreTree → Finset ℕ
  | .leaf e => {e.d}
  | .fork _ l t => keys l ∪ keys t

def atKey (d : ℕ) : CoreTree → Entry
  | .leaf e => e
  | .fork m l t => if d ≤ m then atKey d l else atKey d t

def add (f : Entry → ℕ) : CoreTree → ℕ
  | .leaf e => f e
  | .fork _ l t => add f l + add f t

theorem read {r a b : ℕ} {t : CoreTree} (h : ok r a b t = true) (d : ℕ) (hd : d ∈ keys t) :
    a ≤ d ∧ d ≤ b ∧ (atKey d t).d = d ∧ GoodEntry r (atKey d t) := by
  induction t generalizing a b with
  | leaf e =>
    rw [keys,mem_singleton] at hd
    subst d
    have u := entry_sound h
    exact ⟨u.1,u.2.1,rfl,u.2.2⟩
  | fork m l t il it =>
    simp only [ok,Bool.and_eq_true,bleV] at h
    rw [keys,mem_union] at hd
    rw [atKey]
    rcases hd with hd|hd
    · obtain ⟨x,y,z⟩ := il h.1.2 hd
      rw [ite_eq_left y]
      exact ⟨x,y.trans h.1.1.2,z⟩
    · obtain ⟨x,y,z⟩ := it h.2 hd
      rw [ite_eq_right (show ¬d ≤ m by linarith)]
      exact ⟨by linarith [h.1.1.1],y,z⟩

theorem sum {r a b : ℕ} {t : CoreTree} (h : ok r a b t = true) (f : Entry → ℕ) :
    add f t = ∑ d ∈ keys t, f (atKey d t) := by
  induction t generalizing a b with
  | leaf e => simp [add,keys,atKey]
  | fork m l t il it =>
    simp only [ok,Bool.and_eq_true,bleV] at h
    have left (d) (hd : d ∈ keys l) := (read h.1.2 d hd).2.1
    have right (d) (hd : d ∈ keys t) := (read h.2 d hd).1
    have dis : Disjoint (keys l) (keys t) := disjoint_left.mpr fun d u v =>
      (show m < d from right d v).not_ge (left d u)
    rw [add,keys,sum_union dis,il h.1.2,it h.2]
    congr 1
    · exact sum_congr rfl fun d hd => by rw [atKey,ite_eq_left (left d hd)]
    · exact sum_congr rfl fun d hd => by rw [atKey,ite_eq_right
        (show m < d from right d hd).not_ge]

end CoreTree

end
end
end ExactFlickerTheorem.Research.PegBoard
