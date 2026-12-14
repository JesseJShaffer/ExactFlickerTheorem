module

public import LimitsAndBounds.UniversalExactSpeciesDensities
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Prime.Factorial

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoardErdos939And961
@[expose] public section
open Finset
open LimitsAndBounds.UniversalExactSpeciesDensities

variable {n b k t : ℕ}

theorem rail_cap (hn : 3 ≤ n) : 3*n.primesLE.card ≤ n+6 := by
  have sub : n.primesLE ⊆ insert 2 ((Icc 3 n).filter Nat.Prime) := by
    intro p hp
    obtain ⟨l,h⟩ := Nat.mem_primesLE.mp hp
    rcases h.two_le.eq_or_lt with e|e
    · exact mem_insert.mpr (Or.inl e.symm)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨e,l⟩,h⟩))
  have bound : n.primesLE.card ≤ piOddExec n + 1 :=
    (card_le_card sub).trans (card_insert_le _ _)
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n; simp
  have c := (odd_species_root_and_closed_sqsq_identities hn).1
  unfold wheel6OddPrimeCap at c
  linarith [Nat.div_mul_le_self (n+1) 6,Nat.div_mul_le_self (n-1) 6,Nat.sub_add_cancel h]

/-- Cross multiplication keeps the normalized binomial increasing. -/
theorem choose_scale {m : ℕ} (hm : b ≤ m) (hn : m ≤ n) :
    n^b*m.choose b ≤ m^b*n.choose b := by
  have aux (a : ℕ) (ha : a ≤ m) :
      n^a*m.descFactorial a ≤ m^a*n.descFactorial a := by
    induction a with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ,Nat.descFactorial_succ,Nat.descFactorial_succ]
      have l : i ≤ m := by linarith
      have d : n*(m-i) ≤ m*(n-i) := by
        nlinarith [Nat.sub_add_cancel l,Nat.sub_add_cancel (l.trans hn)]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul (ih l) d
  have e := aux b hm
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm, mul_left_comm (m^b)] at e
  exact Nat.le_of_mul_le_mul_left e b.factorial_pos

theorem choose_rung (b : ℕ) :
    (3*(b+1)).choose (b+1) * ((b+1)*(2*b+1)*(2*b+2)) =
    (3*b).choose b * ((3*b+1)*(3*b+2)*(3*b+3)) := by
  have h (a : ℕ) : (3*a).choose a * a.factorial * (2*a).factorial = (3*a).factorial := by
    simpa only [show 3*a-a = 2*a by rw [show 3*a = 2*a+a by ring,Nat.add_sub_cancel]] using
      Nat.choose_mul_factorial_mul_factorial (show a ≤ 3*a by linarith)
  have e := h (b+1)
  rw [show 2*(b+1) = 2*b+2 by ring,show 3*(b+1) = 3*b+3 by ring] at e
  rw [Nat.factorial_succ b,Nat.factorial_succ (2*b+1),Nat.factorial_succ (2*b),
    Nat.factorial_succ (3*b+2),Nat.factorial_succ (3*b+1),Nat.factorial_succ (3*b)] at e
  apply mul_right_cancel₀ (mul_pos b.factorial_pos (2*b).factorial_pos).ne'
  rw [show 3*(b+1) = 3*b+3 by ring]
  rw [← h b] at e
  linear_combination e

theorem six_growth (hb : 19 ≤ b) : 6^b < (3*b).choose b := by
  induction b,hb using Nat.le_induction with
  | base =>
    apply Nat.lt_of_mul_lt_mul_right (a := (19).factorial*(2*19).factorial)
    rw [← mul_assoc (Nat.choose _ _),← show 3*19-19 = 2*19 by norm_num,
      Nat.choose_mul_factorial_mul_factorial (by norm_num)]
    rw [← Nat.blt_eq]; rfl
  | succ b h ih =>
    have hrat : 6*((b+1)*(2*b+1)*(2*b+2)) ≤ (3*b+1)*(3*b+2)*(3*b+3) := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
      rw [hd]; linarith [Nat.zero_le (d^3),Nat.zero_le (d^2)]
    apply Nat.lt_of_mul_lt_mul_right (a := (b+1)*(2*b+1)*(2*b+2))
    rw [pow_succ,choose_rung,mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right ih (by positivity)).trans_le (Nat.mul_le_mul_left _ hrat)

/-- A prime at i+1 misses the first min(i,31) factorial. A one-sided
count suffices. Use 32-slot groups to keep kernel evaluation shallow. -/
def stepBit (i : ℕ) : ℕ :=
  if Nat.ble 1 i && Nat.beq ((i+1).gcd (min i 31).factorial) 1 then 1 else 0

def steps (f : ℕ → ℕ) : ℕ → ℕ := Nat.rec 0 fun i a => a + f i
def subCount (p n : ℕ) := steps (fun j => stepBit (p+j)) n
def stageTop (n : ℕ) :=
  steps (fun i => subCount (32*i) 32) (n/32) + subCount (32*(n/32)) (n%32)

theorem subCount_cap (p j : ℕ) :
    (p+j).primesLE.card ≤ p.primesLE.card + subCount p j := by
  induction j with
  | zero => simp [subCount,steps]
  | succ j ih =>
    rw [← Nat.add_assoc,Nat.primesLE_succ]
    change _ ≤ _ + (subCount p j + stepBit (p+j))
    split
    next h =>
      have c : (p+j+1).gcd (min (p+j) 31).factorial = 1 :=
        h.coprime_iff_not_dvd.mpr (fun d =>
          (Nat.not_succ_le_self _ ((h.dvd_factorial.mp d).trans (min_le_left _ _))))
      have e : stepBit (p+j) = 1 := by
        have pos : 1 ≤ p+j := by linarith [h.two_le]
        simp [stepBit,c,Nat.ble_eq,pos]
      rw [e,← Nat.add_assoc]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ih _)
    next => exact ih.trans (by linarith)

theorem stageTop_cap (n : ℕ) : n.primesLE.card ≤ stageTop n := by
  have h (j : ℕ) : (32*j).primesLE.card ≤ steps (fun i => subCount (32*i) 32) j := by
    induction j with
    | zero => simp [steps]
    | succ i ih =>
      rw [Nat.mul_succ]
      exact (subCount_cap _ _).trans (Nat.add_le_add_right ih _)
  have e := subCount_cap (32*(n/32)) (n%32)
  rw [Nat.div_add_mod] at e
  exact e.trans (Nat.add_le_add_right (h _) _)

theorem cap_rect {lo hi : ℕ} (l : lo ≤ b) (h : b ≤ hi)
    (v : Nat.blt ((3*hi)^stageTop hi) ((6^(lo/4))^4*6^(lo%4)) = true) :
    (3*b)^b.primesLE.card < 6^b := by
  rw [Nat.blt_eq,← pow_mul,← pow_add,mul_comm (lo/4),Nat.div_add_mod] at v
  have a := (card_le_card (Nat.primesLE_mono h)).trans (stageTop_cap hi)
  have pos : 0 < 3*hi := by
    rcases Nat.eq_zero_or_pos hi with e|e
    · subst hi
      have q : stageTop 0 = 0 := rfl
      rw [q,pow_zero] at v
      have hz := (l.trans h).antisymm (Nat.zero_le lo)
      rw [hz,pow_zero] at v; exact (lt_irrefl _ v).elim
    · positivity
  exact ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 h) _).trans
    (Nat.pow_le_pow_right pos a)).trans_lt (v.trans_le (Nat.pow_le_pow_right (by norm_num) l))

theorem finite_growth (l : 19 ≤ b) (h : b ≤ 1023) : (3*b)^b.primesLE.card < 6^b := by
  rcases le_or_gt b 22 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 28 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 36 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 42 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 52 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 65 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 78 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 96 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 112 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 138 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 172 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 222 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 280 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 362 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 462 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 606 with h|l
  · exact cap_rect l h rfl
  rcases le_or_gt b 808 with h|l
  · exact cap_rect l h rfl
  exact cap_rect l h rfl

theorem scale_mul {m a : ℕ} (h : m ≤ n) (c : a ≤ b) :
    m^b*n^a ≤ n^b*m^a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le c
  rw [pow_add,pow_add]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    Nat.mul_le_mul_left (m^a*n^a) (Nat.pow_le_pow_left h d)

theorem lower_at {m : ℕ} (hb : 1 ≤ b) (hm : b ≤ m) (hn : m ≤ n)
    (l : m^b.primesLE.card < m.choose b) : n^b.primesLE.card < n.choose b := by
  have sub : b.primesLE ⊆ Icc 1 b := by
    intro p h
    obtain ⟨u,v⟩ := Nat.mem_primesLE.mp h
    exact mem_Icc.mpr ⟨v.pos,u⟩
  have pc : b.primesLE.card ≤ b := by simpa using card_le_card sub
  have pos : 0 < n := (hb.trans hm).trans hn
  apply Nat.lt_of_mul_lt_mul_left (a := m^b)
  exact (scale_mul hn pc).trans_lt
    ((Nat.mul_lt_mul_of_pos_left l (pow_pos pos _)).trans_le (choose_scale hm hn))

theorem small_at {m : ℕ} (hb : 1 ≤ b) (hm : b ≤ m) (hn : m ≤ n)
    (chk : Nat.blt (m^stageTop b * (b.factorial * (m-b).factorial)) m.factorial = true) :
    n^b.primesLE.card < n.choose b := by
  rw [Nat.blt_eq,← Nat.choose_mul_factorial_mul_factorial hm, mul_assoc (m.choose b)] at chk
  exact lower_at hb hm hn ((Nat.pow_le_pow_right (hb.trans hm) (stageTop_cap b)).trans_lt
    (Nat.lt_of_mul_lt_mul_right chk))

theorem small_growth (hb : 1 ≤ b) (h18 : b ≤ 18) (h3 : 3*b ≤ n)
    (h5 : b = 5 → 16 ≤ n) (h7 : b = 7 → 24 ≤ n) :
    n^b.primesLE.card < n.choose b := by
  interval_cases b <;> first
    | exact small_at hb (by linarith) h3 rfl
    | exact small_at hb (by linarith) (h5 rfl) rfl
    | exact small_at hb (by linarith) (h7 rfl) rfl

theorem choose_big (hb : 19 ≤ b) (hn : 3*b ≤ n) :
    (2*n)^b < b^b * n.choose b := by
  apply Nat.lt_of_mul_lt_mul_left (a := 3^b)
  rw [← mul_pow,show 3*(2*n) = n*6 by ring,mul_pow,← mul_assoc,← mul_pow 3 b]
  exact (Nat.mul_lt_mul_of_pos_left (six_growth hb) (pow_pos (by linarith) _)).trans_le
    (choose_scale (by linarith) hn)

theorem far_bound (hb : 1024 ≤ b) (hfar : b*b ≤ 64*n) :
    b^b*n^b.primesLE.card ≤ (2*n)^b := by
  have c : 32*b.primesLE.card ≤ 11*b := by
    linarith [rail_cap (show 3 ≤ b by linarith)]
  have hn : 0 < n := by nlinarith
  have d : 64^21 ≤ 2^32*b^10 :=
    (show 64^21 ≤ 2^32*1024^10 by norm_num).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  have u : b^32 ≤ 2^32*n^21 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by linarith : 0 < b) 10)
    calc
      b^32*b^10 = (b*b)^21 := by rw [← pow_add,← sq,← pow_mul]
      _ ≤ (64*n)^21 := Nat.pow_le_pow_left hfar _
      _ ≤ _ := by
        rw [mul_pow,mul_right_comm (2^32)]
        exact Nat.mul_le_mul_right _ d
  apply (Nat.pow_le_pow_iff_left (by norm_num : 32 ≠ 0)).mp
  calc
    (b^b*n^b.primesLE.card)^32 = (b^32)^b*n^(32*b.primesLE.card) := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm b 32,mul_comm _ 32]
    _ ≤ (2^32*n^21)^b*n^(11*b) := Nat.mul_le_mul (Nat.pow_le_pow_left u _)
      (Nat.pow_le_pow_right hn c)
    _ = ((2*n)^b)^32 := by
      rw [mul_pow (2^32),mul_assoc,← pow_mul n,← pow_add,← add_mul,
        ← pow_mul (2*n),mul_comm b 32,mul_pow 2 n,← pow_mul]

theorem rung_ratio (ht : 8*t ≤ b) : 2*(b+1)^t ≤ 3*b^t := by
  have e (s : ℕ) : (b+1)*(b+1)^s ≤ (b+1)*b^s+s*(b+1)^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left (b+1) ih,
        Nat.mul_le_mul_left (b+1) (Nat.pow_le_pow_left (Nat.le_succ b) s)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos b)
  linarith only [e t,Nat.mul_le_mul_right ((b+1)^t)
    (show 3*t ≤ b+1 by linarith)]

theorem geometric (ht : 0 < t) (c : 8*t ≤ b) : 2^b*(3*b)^t < 3^b*t^t := by
  induction b,c using Nat.le_induction with
  | base =>
    rw [pow_mul,pow_mul,← mul_assoc 3 8 t,mul_pow,← mul_assoc,← mul_pow]
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (by norm_num) ht.ne') (pow_pos ht _)
  | succ b hb ih =>
    have v : 2*(3*(b+1))^t ≤ 3*(3*b)^t := by
      rw [mul_pow,mul_pow,mul_left_comm,mul_left_comm 3]
      exact Nat.mul_le_mul_left _ (rung_ratio hb)
    rw [pow_succ,pow_succ 3,mul_assoc,mul_right_comm (3^b)]
    exact (Nat.mul_le_mul_left _ v).trans_lt (by
      rw [← mul_assoc,mul_right_comm]
      exact Nat.mul_lt_mul_of_pos_right ih (by norm_num))

theorem near_bound (ht : 0 < t) (c : 8*t ≤ b) (h3 : 3*b ≤ n) (hs : t*t ≤ n)
    (hp : 2*t.primesLE.card ≤ t) : (2*b)^b*n^t.primesLE.card < n^b := by
  have h : 0 < b := by linarith
  have hn : 0 < n := by linarith
  have l : t^t*n^t.primesLE.card ≤ n^t := by
    apply (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp
    rw [mul_pow,← pow_mul t,mul_comm t 2,pow_mul,sq t,← pow_mul n,← pow_mul n]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs t)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hn (by linarith)
  apply Nat.lt_of_mul_lt_mul_right (a := (3*b)^t)
  calc
    (2*b)^b*n^t.primesLE.card*(3*b)^t = (2^b*(3*b)^t)*(b^b*n^t.primesLE.card) := by
      rw [mul_pow 2]; ring
    _ < (3^b*t^t)*(b^b*n^t.primesLE.card) :=
      Nat.mul_lt_mul_of_pos_right (geometric ht c) (by positivity)
    _ = (3*b)^b*(t^t*n^t.primesLE.card) := by rw [mul_pow 3]; ring
    _ ≤ (3*b)^b*n^t := Nat.mul_le_mul_left _ l
    _ ≤ n^b*(3*b)^t := scale_mul h3 (by linarith)

end
end ExactFlickerTheorem.Research.PegBoardErdos939And961
