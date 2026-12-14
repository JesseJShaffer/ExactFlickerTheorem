module

public import Goldbach.Research.Park01Legendre942.Park01SymmetricPrimeBridgeAndMod24Lock
public import ExactSpecies.RSC_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.Park01Legendre942

@[expose] public section

open Finset ExactSpecies.RSC_canonicalDefinitions

variable {n S C r a d : ℕ}

structure Shape (n S C : ℕ) : Prop where
  hs : 1 ≤ S
  hc : 1 ≤ C
  sf : Squarefree C
  eqn : n = S^2*C^3

theorem get_shape (hn : 1 ≤ n) (h : NatPowerful n) : ∃ S C, Shape n S C := by
  obtain ⟨s,c,b,e,f,g⟩ := (powerful_iff_nestingDoll_r1 hn).mp h
  exact ⟨s,c,b,e,f,g⟩

theorem Shape.isCanonical (h : Shape n S C) (hn : 1 ≤ n) :
    C = (canonicalRSCOf hn).C ∧ S = (canonicalRSCOf hn).S := by
  let D := canonicalRSCOf hn
  have e := D.h_eq
  have hp : NatPowerful n := by rw [h.eqn]; exact powerful_doll _ _
  rw [canonical_linear_eq_one hn hp D,one_mul] at e
  have g : 1 ≤ D.S := Nat.pos_of_ne_zero (by intro z; simp [z] at e; linarith)
  exact powerful_cube_core_unique h.hs g h.sf D.hC_sqf (h.eqn.symm.trans e.symm)

theorem Shape.cd (h : Shape n S C) : C ∣ n := by
  rw [h.eqn]
  exact dvd_mul_of_dvd_right (dvd_pow_self C (by norm_num : 3 ≠ 0)) _

theorem Shape.no_square (h : Shape n S C) (ne : C ≠ 1) : ∀ x : ℕ, n ≠ x^2 := by
  intro x e
  have pos := Nat.mul_le_mul (Nat.one_le_pow 2 S h.hs) (Nat.one_le_pow 3 C h.hc)
  have h1 : 1 ≤ x := Nat.pos_of_ne_zero (by
    intro t; rw [← h.eqn,e,t] at pos; norm_num at pos)
  exact ne (powerful_cube_core_unique h.hs h1 h.sf squarefree_one
    (by simpa using h.eqn.symm.trans e)).1

def UnitLock (n : ℕ) : Prop :=
  n.Coprime 6 ∧ ∃ S C, Shape n S C ∧ S.Coprime 6 ∧
    24*C^3 ∣ n-C^3 ∧ C%24 = n%24

theorem unit_lock (hn : 1 ≤ n) (hp : NatPowerful n) (hu : n.Coprime 6) :
    UnitLock n := by
  obtain ⟨s,c,g⟩ := get_shape hn hp
  have ds : s ∣ n := by
    rw [g.eqn]; exact dvd_mul_of_dvd_left (dvd_pow_self s (by norm_num : 2 ≠ 0)) _
  have hs := hu.coprime_dvd_left ds
  have hc := hu.coprime_dvd_left g.cd
  have t := park01_symmetric_prime_bridge_mod24 g.hs g.hc hs
  refine ⟨hu,s,c,g,hs,?_,?_⟩
  · rw [g.eqn]; exact t.1
  · rw [g.eqn]
    exact ((Nat.ModEq.of_dvd (dvd_mul_right 24 _) t.2.1).trans
      (unit_mod24_cube_eq_self hc)).symm

theorem unit_by_residue {m : ℕ} (hm : 6 ∣ m) (h : n % m = r) (hr : r.Coprime 6) :
    n.Coprime 6 := by
  rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,
    ← Nat.mod_mod_of_dvd n hm,h,← Nat.gcd_rec,Nat.gcd_comm]
  exact hr

def CoreLock (n r : ℕ) : Prop :=
  ∃ S C, Shape n S C ∧ S.Coprime 6 ∧ 24*C^3 ∣ n-C^3 ∧ C%24 = r ∧
    r ≤ C ∧ (r ≠ 1 → ∀ x : ℕ, n ≠ x^2)

theorem core_lock (hn : 1 ≤ n) (hp : NatPowerful n) (e : n%24 = r) (hu : r.Coprime 6) :
    CoreLock n r := by
  obtain ⟨_,s,c,g,hs,t,h⟩ := unit_lock hn hp (unit_by_residue (by norm_num) e hu)
  have u := h.trans e
  refine ⟨s,c,g,hs,t,u,u ▸ Nat.mod_le c 24,fun ne => g.no_square ?_⟩
  intro eq
  exact ne (by rw [← u,eq])

theorem erdos_936_factorial_sub_one_lock (hn : 4 ≤ n) (hp : NatPowerful (n.factorial-1)) :
    CoreLock (n.factorial-1) 23 ∧
    ∀ S C p, Shape (n.factorial-1) S C → Nat.Prime p → p ∣ C → n < p := by
  have d : 24 ∣ n.factorial := Nat.factorial_dvd_factorial hn
  have l := Nat.le_of_dvd (Nat.factorial_pos n) d
  have t : n.factorial ≡ 24 [MOD 24] := Nat.mod_eq_zero_of_dvd d
  refine ⟨core_lock (Nat.le_sub_of_add_le (by linarith)) hp (Nat.ModEq.sub_right (by linarith : 1 ≤ n.factorial)
    (by norm_num) t) (by norm_num),?_⟩
  intro S C p h prime hd
  by_contra! he
  apply prime.not_dvd_one
  apply (Nat.dvd_add_iff_right (hd.trans h.cd)).mpr
  rw [Nat.sub_add_cancel (by linarith)]
  exact Nat.dvd_factorial prime.pos he

theorem erdos_936_factorial_add_one_lock (hn : 4 ≤ n) (hp : NatPowerful (n.factorial+1)) :
    CoreLock (n.factorial+1) 1 := by
  have t : n.factorial ≡ 0 [MOD 24] :=
    Nat.mod_eq_zero_of_dvd (show 24 ∣ n.factorial from Nat.factorial_dvd_factorial hn)
  exact core_lock (Nat.succ_pos _) hp (t.add_right 1) (by norm_num)

theorem dyadic_rung (k : ℕ) : 2^(3+2*k)%24 = 8 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3+2*(k+1) = 3+2*k+2 by ring,pow_add,Nat.mul_mod,ih]
    rfl

theorem erdos_936_mersenne_and_fermat_locks :
    (∀ n : ℕ, 3 ≤ n → n%2 = 1 → NatPowerful (2^n-1) → CoreLock (2^n-1) 7) ∧
    (∀ k : ℕ, 2 ≤ k → NatPowerful (2^(2*k)+1) → CoreLock (2^(2*k)+1) 17) := by
  constructor
  · intro n hn he hp
    have t : 2^n ≡ 8 [MOD 24] := by
      have h := Nat.mod_add_div n 2
      have h1 : 1 ≤ n/2 := by linarith
      rw [show n = 3+2*(n/2-1) by linarith [Nat.sub_add_cancel h1]]
      exact dyadic_rung _
    have l : 2 ≤ 2^n := le_self_pow₀ (by norm_num) (by linarith)
    exact core_lock (Nat.le_sub_of_add_le l) hp (Nat.ModEq.sub_right (by linarith : 1 ≤ 2^n)
      (by norm_num) t) (by norm_num)
  · intro k hk hp
    have t : 2^(2*k) ≡ 16 [MOD 24] := by
      rw [show 2*k = 3+2*(k-2)+1 by linarith [Nat.sub_add_cancel hk],pow_add]
      exact (show 2^(3+2*(k-2)) ≡ 8 [MOD 24] from dyadic_rung _).mul_right 2
    exact core_lock (Nat.succ_pos _) hp (t.add_right 1) (by norm_num)

def ThreeCore (n : ℕ) : Prop :=
  ∃ S C, Shape n S C ∧ C%4 = 3 ∧ 3 ≤ C ∧ ∀ x : ℕ, n ≠ x^2

theorem three_core (hp : NatPowerful n) (he : n%4 = 3) : ThreeCore n := by
  obtain ⟨s,c,g⟩ := get_shape (by linarith [Nat.mod_le n 4]) hp
  have t : c%4 = 3 := by
    rw [g.eqn,Nat.mul_mod,Nat.pow_mod s,Nat.pow_mod c] at he
    have hl := Nat.mod_lt s (by norm_num : 0 < 4)
    have hr := Nat.mod_lt c (by norm_num : 0 < 4)
    generalize s%4 = x, c%4 = y at *
    interval_cases x <;> interval_cases y <;> norm_num at he <;> rfl
  exact ⟨s,c,g,t,t ▸ Nat.mod_le c 4,g.no_square (by intro b; rw [b] at t; norm_num at t)⟩

def APFilter (a d : ℕ) : Prop :=
  4 ∣ (a+d) ∧ ((a%4 = 3 ∧ d%4 = 1) ∨ (a%4 = 1 ∧ d%4 = 3)) ∧
    (ThreeCore a ∨ ThreeCore (a+2*d))

theorem erdos_938_odd_step_ap3_lock (_ha : 1 ≤ a) (hd : d%2 = 1)
    (h : NatPowerful a ∧ NatPowerful (a+d) ∧ NatPowerful (a+2*d)) :
    APFilter a d := by
  have ha : a%2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with t|t
    · have e := Nat.dvd_of_mod_eq_zero t
      have u : 4 ∣ a := powerful_strike h.1 Nat.prime_two e
      have v : 4 ∣ a+2*d := powerful_strike h.2.2 Nat.prime_two
        (dvd_add e (dvd_mul_right 2 _))
      have w := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2)
        (show 2*2 ∣ 2*d from (Nat.dvd_add_iff_right u).mpr v)
      exact absurd (Nat.mod_eq_zero_of_dvd w) (by rw [hd]; norm_num)
    exact t
  have h4 : 4 ∣ a+d := powerful_strike h.2.1 Nat.prime_two
    (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,ha,hd]))
  have j : (a%4 = 3 ∧ d%4 = 1) ∨ (a%4 = 1 ∧ d%4 = 3) := by
    have i := (Nat.mod_mod_of_dvd d (by norm_num : 2 ∣ 4)).trans hd
    have b := Nat.mod_eq_zero_of_dvd h4
    rw [Nat.add_mod] at b
    have l := Nat.mod_lt a (by norm_num : 0 < 4)
    have r := Nat.mod_lt d (by norm_num : 0 < 4)
    generalize a%4 = x, d%4 = y at *
    interval_cases y <;> interval_cases x <;> norm_num at b <;> norm_num at i <;> norm_num
  refine ⟨h4,j,?_⟩
  rcases j with ⟨u,_⟩|⟨u,v⟩
  · exact Or.inl (three_core h.1 u)
  exact Or.inr (three_core h.2.2 (by rw [Nat.add_mod,u,Nat.mul_mod,v]))

theorem three_classes (h4 : n%4 = 3)
    (h : NatPowerful n ∧ NatPowerful (n+1) ∧ NatPowerful (n+2)) :
    n%36 = 7 ∨ n%36 = 27 ∨ n%36 = 35 := by
  have merge (i : ℕ) := @Nat.modEq_and_modEq_iff_modEq_mul n i 4 9
  have t := Nat.mod_lt n (by norm_num : 0 < 3)
  generalize w : n%3 = x at t
  interval_cases x
  · have b : 9 ∣ n := powerful_strike h.1 Nat.prime_three (Nat.dvd_of_mod_eq_zero w)
    exact Or.inr (Or.inl ((merge 27 (by rfl : Nat.Coprime 4 9)).mp
      ⟨h4,Nat.mod_eq_zero_of_dvd b⟩))
  · have b : 9 ∣ n+2 := powerful_strike h.2.2 Nat.prime_three
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,w]))
    exact Or.inl ((merge 7 (by rfl : Nat.Coprime 4 9)).mp ⟨h4,
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2)
        (show n+2 ≡ 7+2 [MOD 9] from Nat.mod_eq_zero_of_dvd b)⟩)
  · have b : 9 ∣ n+1 := powerful_strike h.2.1 Nat.prime_three
      (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,w]))
    exact Or.inr (Or.inr ((merge 35 (by rfl : Nat.Coprime 4 9)).mp ⟨h4,
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
        (show n+1 ≡ 35+1 [MOD 9] from Nat.mod_eq_zero_of_dvd b)⟩))

def TripleFilter (n : ℕ) : Prop :=
  n%4 = 3 ∧ (n%36 = 7 ∨ n%36 = 27 ∨ n%36 = 35) ∧ ThreeCore n ∧
  (UnitLock n ∨ UnitLock (n+2)) ∧
  (n+1)^2-1 = n*(n+2) ∧ NatPowerful (n*(n+2)) ∧
  ∃ s c t f, Shape n s c ∧ Shape (n+2) t f ∧ c.Coprime f ∧
    3 ≤ c*f ∧ Shape (n*(n+2)) (s*t) (c*f)

theorem erdos_364_mod36_classes (hn : 1 ≤ n)
    (h : NatPowerful n ∧ NatPowerful (n+1) ∧ NatPowerful (n+2)) : TripleFilter n := by
  have ap := erdos_938_odd_step_ap3_lock hn (d := 1) rfl h
  have a : n%4 = 3 := ap.2.1.elim (fun x => x.1)
    (fun x => False.elim (by have w := x.2; norm_num at w))
  have b := three_classes a h
  have u : UnitLock n ∨ UnitLock (n+2) := by
    rcases b with e|e|e
    · exact Or.inl (unit_lock hn h.1 (unit_by_residue (by norm_num) e (by norm_num)))
    · have j : (n+2)%36 = 29 := (show n ≡ 27 [MOD 36] from e).add_right 2
      exact Or.inr (unit_lock (by linarith) h.2.2 (unit_by_residue (by norm_num) j (by norm_num)))
    exact Or.inl (unit_lock hn h.1 (unit_by_residue (by norm_num) e (by norm_num)))
  have a3 := three_core h.1 a
  refine ⟨a,b,a3,u,Nat.sub_eq_of_eq_add (by ring),?_⟩
  obtain ⟨s,c,g,_,lc,_⟩ := a3
  obtain ⟨t,f,k⟩ := get_shape (by linarith) h.2.2
  have co : n.Coprime (n+2) := by
    rw [Nat.coprime_self_add_right,Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,
      Nat.gcd_rec,← Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 4),a]
    rfl
  have cf := (co.coprime_dvd_left g.cd).coprime_dvd_right k.cd
  have prod : n*(n+2) = (s*t)^2*(c*f)^3 := by
    rw [k.eqn,g.eqn]; ring
  have bound := Nat.mul_le_mul lc k.hc
  exact ⟨by rw [prod]; exact powerful_doll _ _,s,c,t,f,g,k,cf,bound,
    Nat.mul_le_mul g.hs k.hs,le_trans (by norm_num : 1 ≤ 3*1) bound,
    (Nat.squarefree_mul cf).mpr ⟨g.sf,k.sf⟩,prod⟩

theorem erdos_364_936_938_nesting_doll_filters :
    (∀ n : ℕ, 1 ≤ n → NatPowerful n ∧ NatPowerful (n+1) ∧ NatPowerful (n+2) →
      TripleFilter n) ∧
    (∀ n : ℕ, 4 ≤ n → NatPowerful (n.factorial-1) →
      CoreLock (n.factorial-1) 23 ∧
      ∀ S C p, Shape (n.factorial-1) S C → Nat.Prime p → p ∣ C → n < p) ∧
    (∀ n : ℕ, 4 ≤ n → NatPowerful (n.factorial+1) → CoreLock (n.factorial+1) 1) ∧
    (∀ n : ℕ, 3 ≤ n → n%2 = 1 → NatPowerful (2^n-1) → CoreLock (2^n-1) 7) ∧
    (∀ k : ℕ, 2 ≤ k → NatPowerful (2^(2*k)+1) → CoreLock (2^(2*k)+1) 17) ∧
    (∀ a d : ℕ, 1 ≤ a → d%2 = 1 → NatPowerful a ∧ NatPowerful (a+d) ∧ NatPowerful (a+2*d) →
      APFilter a d) :=
  ⟨fun _ => erdos_364_mod36_classes,fun _ => erdos_936_factorial_sub_one_lock,
   fun _ => erdos_936_factorial_add_one_lock, erdos_936_mersenne_and_fermat_locks.1,
   erdos_936_mersenne_and_fermat_locks.2,fun _ _ => erdos_938_odd_step_ap3_lock⟩

end
end ExactFlickerTheorem.Research.Park01Legendre942
