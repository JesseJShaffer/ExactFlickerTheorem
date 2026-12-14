module

public import Goldbach.Research.CubicRSC.OperationalBlockSums
public import ExactSpecies.PrimeEX.RehydratingPrimeEx
public import ExactSpecies.RSC_canonicalDefinitions
public import LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
public import LimitsAndBounds.GPFownershipRules
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar

@[expose] public section

open ExactSpecies.PrimeEX.DehydratingPrimeEx ExactSpecies.PrimeEX.RehydratingPrimeEx
open ExactSpecies.RSC_canonicalDefinitions LimitsAndBounds.GPFownershipRules
open LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity

structure NestingDoll (R S C : ℕ) : Type where
  positive : 1 ≤ R ∧ 1 ≤ S ∧ 1 ≤ C

variable {R S C : ℕ}

def NestingDoll.doll1 (_ : NestingDoll R S C) := C ^ 3
def NestingDoll.doll2Shell (_ : NestingDoll R S C) := C ^ 3 * (S ^ 2 - 1)
def NestingDoll.doll3Shell (_ : NestingDoll R S C) := S ^ 2 * C ^ 3 * (R - 1)

inductive RSCClass8
  | unit111 | pureR | pureS | pureC | squareRadicalRS | cubeRadicalRC | powerfulSC | fullRSC
  deriving Repr, DecidableEq

def NestingDoll.activation (_ : NestingDoll R S C) : RSCClass8 :=
  if 1 < R then
    if 1 < S then (if 1 < C then .fullRSC else .squareRadicalRS)
    else if 1 < C then .cubeRadicalRC else .pureR
  else if 1 < S then (if 1 < C then .powerfulSC else .pureS)
    else if 1 < C then .pureC else .unit111

def RSCClass8.flags : RSCClass8 → ℕ × ℕ × ℕ
  | .unit111 => (0,0,0) | .pureR => (1,0,0) | .pureS => (0,1,0) | .pureC => (0,0,1)
  | .squareRadicalRS => (1,1,0) | .cubeRadicalRC => (1,0,1)
  | .powerfulSC => (0,1,1) | .fullRSC => (1,1,1)

theorem activation_exact (D : NestingDoll R S C) :
    D.activation.flags = (if 1 < R then 1 else 0, if 1 < S then 1 else 0, if 1 < C then 1 else 0) := by
  by_cases r : 1 < R <;> by_cases s : 1 < S <;> by_cases c : 1 < C <;>
    simp [NestingDoll.activation, RSCClass8.flags, r, s, c]

theorem nestingDoll_telescope (hR : 1 ≤ R) (hS : 1 ≤ S) :
    C ^ 3 + C ^ 3 * (S ^ 2 - 1) + S ^ 2 * C ^ 3 * (R - 1) = R * S ^ 2 * C ^ 3 := by
  have h := Nat.sub_add_cancel (Nat.one_le_pow 2 S hS)
  linarith [congrArg (fun n => C ^ 3 * n) h,
    congrArg (fun n => S ^ 2 * C ^ 3 * n) (Nat.sub_add_cancel hR)]

theorem nestingDoll_divisibility (R S C : ℕ) :
    C ^ 3 ∣ C ^ 3 * (S ^ 2 - 1) ∧ S ^ 2 * C ^ 3 ∣ S ^ 2 * C ^ 3 * (R - 1) :=
  ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩

theorem NestingDoll.block_read (D : NestingDoll R S C) :
    x3SumAlt0 C + x2HalfSum C + C + D.doll2Shell + D.doll3Shell = R * S ^ 2 * C ^ 3 := by
  rw [x3SumAlt0_add_x2HalfSum_add_self]
  exact nestingDoll_telescope D.positive.1 D.positive.2.1

/-- This lock is arithmetic for every coprime S, with no condition on adjacent primes. -/
theorem doll2_mod24_cube_lock (hS : Nat.Coprime S 6) :
    24 * C ^ 3 ∣ C ^ 3 * (S ^ 2 - 1) := by
  have h := Nat.mod_add_div (S * S) 24
  rw [mod24_exclusive_one_square_lock S hS] at h
  rw [sq, Nat.sub_eq_of_eq_add (h.symm.trans (add_comm _ _))]
  exact ⟨S * S / 24, by ring⟩

/-- A raw packet may contain arbitrary maps. Fidelity supplies positivity. -/
def readDoll {n : ℕ} (hn : 1 ≤ n) (D : DehydratedPrimeEx n) (hv : rehydrateValue D = n) :
    NestingDoll (rehydrateR D) (rehydrateS D) (rehydrateC D) := by
  unfold rehydrateValue at hv
  constructor
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.pos_of_ne_zero <;> intro h <;> simp [h] at hv <;> linarith

theorem rehydrate_nestingDoll_eq {n : ℕ} (hn : 1 ≤ n) (D : DehydratedPrimeEx n)
    (hv : rehydrateValue D = n) :
    let A := readDoll hn D hv
    A.doll1 + A.doll2Shell + A.doll3Shell = rehydrateValue D :=
  nestingDoll_telescope (readDoll hn D hv).positive.1 (readDoll hn D hv).positive.2.1

theorem indexed_packet_read {n : ℕ} (hn : 1 ≤ n) :
    let I : IndexedRSC5Tuple := indexedRSC5Of n
    let D := readDoll hn (dehydrateNat n) (rehydrateValue_dehydrateNat_eq hn)
    D.doll1 + D.doll2Shell + D.doll3Shell = n ∧
    I.k + I.j0 + I.ell = Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n ∧
    I.k + 2 * I.B + 3 * I.ell = Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n := by
  have h := rehydrateValue_dehydrateNat_eq hn
  obtain ⟨_, _, _, _, hs, _, hb⟩ := indexedRSC5_omega_and_bigOmega_conservation hn
  exact ⟨(rehydrate_nestingDoll_eq hn _ h).trans h, hs, hb⟩

theorem twin_center_ne_pure_square {p S : ℕ} (hp : 3 < p) (h1 : Nat.Prime p)
    (_h2 : Nat.Prime (p + 2)) : p + 1 ≠ S ^ 2 := by
  intro he
  have hs : 2 < S := by nlinarith
  have ht := Nat.sub_add_cancel (show 1 ≤ S by linarith)
  have hd : S - 1 ∣ p := ⟨S + 1, by nlinarith⟩
  rcases h1.eq_one_or_self_of_dvd _ hd with h | h <;> nlinarith

theorem twin_center_ne_pure_cube {p C : ℕ} (hp : 3 < p) (_h1 : Nat.Prime p)
    (h2 : Nat.Prime (p + 2)) : p + 1 ≠ C ^ 3 := by
  intro he
  have hc : 1 < C := by
    by_contra! h
    linarith [Nat.pow_le_pow_left h 3]
  have hd : C + 1 ∣ p + 2 := by
    refine ⟨C ^ 2 + 1 - C, ?_⟩
    have h := Nat.sub_add_cancel (show C ≤ C ^ 2 + 1 by nlinarith)
    linarith [congrArg (fun a => (C+1)*a) h]
  rcases h2.eq_one_or_self_of_dvd _ hd with h | h
  · linarith
  · nlinarith [show C ≤ C ^ 2 by nlinarith, Nat.mul_le_mul_left C (show 1 ≤ C^2 by nlinarith)]

open Finset

theorem prime_divisor_count {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simp [hp.divisors, hp.ne_one.symm]

theorem divisor_count_two_iff {x : ℕ} (hx : 2 ≤ x) : x.divisors.card = 2 ↔ x.Prime := by
  refine ⟨fun h => ?_, prime_divisor_count⟩
  by_contra hc
  obtain ⟨a, ha, hu, ht⟩ := Nat.exists_dvd_of_not_prime hx hc
  have hs : ({1,x} : Finset ℕ) ⊆ x.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, show x ≠ 0 by linarith]
  have he := eq_of_subset_of_card_le hs (by simp [h, show 1 ≠ x by linarith])
  have hm := Nat.mem_divisors.mpr ⟨ha, show x ≠ 0 by linarith⟩
  simp [← he, hu, ht] at hm

/-- The four-divisor fibre has two possible indexed species. -/
theorem divisor_count_four_iff {x : ℕ} (hx : 2 ≤ x) (hn : ∀ t, t*t ≠ x) :
    x.divisors.card = 4 ↔ IsPurePk 2 x ∨ ∃ p : ℕ, p.Prime ∧ x = p^3 := by
  rw [isPurePk_two_iff hx]
  constructor
  · intro hc
    have hnp : ¬ x.Prime := fun h => by linarith [prime_divisor_count h]
    let p := x.minFac
    let u := x / p
    have hp : p.Prime := Nat.minFac_prime (by linarith)
    have he : p*u = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    have hpu : p < u := lt_of_le_of_ne (Nat.minFac_le_div (by linarith) hnp)
      (fun h => hn p (by rw [show p*p = p*u by rw [h], he]))
    have hux : u < x := by nlinarith [hp.two_le]
    by_cases ht : u.Prime
    · exact Or.inl ⟨p,u,hp,ht,hpu,he.symm⟩
    have h0 : x ≠ 0 := by linarith
    have hs : ({1,p,u,x} : Finset ℕ) ⊆ x.divisors := by
      simp [Finset.insert_subset_iff, Nat.mem_divisors, h0, show p ∣ x from ⟨u, he.symm⟩,
        show u ∣ x from ⟨p, by rw [mul_comm, he]⟩]
    have hall := eq_of_subset_of_card_le hs (by
      simp [hc, hp.ne_one.symm, hpu.ne, hux.ne, (hpu.trans hux).ne,
        show 1 ≠ x by linarith, show 1 ≠ u by linarith [hp.two_le]])
    have onlyP (a : ℕ) (ha : a ∣ u) (hla : 1 < a) (hua : a < u) : a = p := by
      have hm := Nat.mem_divisors.mpr ⟨dvd_trans ha (show u ∣ x from ⟨p, by rw [mul_comm, he]⟩), h0⟩
      simpa [← hall, hla.ne', hua.ne, (hua.trans hux).ne] using hm
    obtain ⟨a,b,ha,hb,hab⟩ := not_not.mp ((not_and.mp (mt Nat.prime_iff_not_exists_mul_eq.mpr ht))
      (show 2 ≤ u by linarith [hp.two_le]))
    have hap := onlyP a ⟨b, hab.symm⟩ (by by_contra! h; nlinarith) ha
    have hbp := onlyP b ⟨a, by rw [mul_comm, hab]⟩ (by by_contra! h; nlinarith) hb
    exact Or.inr ⟨p,hp, by rw [← he, ← hab, hap, hbp]; ring⟩
  · rintro (⟨p,q,hp,hq,hlt,rfl⟩ | ⟨p,hp,rfl⟩)
    · rw [((Nat.coprime_primes hp hq).mpr hlt.ne).card_divisors_mul,
        prime_divisor_count hp, prime_divisor_count hq]
    · simp [Nat.divisors_prime_pow hp]

theorem triple_divisor_count {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : (p*q*r).divisors.card = 8 := by
  have h := ((Nat.coprime_primes hp hr).mpr hpr).mul_left ((Nat.coprime_primes hq hr).mpr hqr)
  rw [h.card_divisors_mul, ((Nat.coprime_primes hp hq).mpr hpq).card_divisors_mul,
    prime_divisor_count hp, prime_divisor_count hq, prime_divisor_count hr]

theorem repeated_divisor_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    (p^2*q).divisors.card = 6 := by
  rw [(((Nat.coprime_primes hp hq).mpr h).pow_left 2).card_divisors_mul, prime_divisor_count hq]
  simp [Nat.divisors_prime_pow hp]

def properSplits (x : ℕ) := x.divisorsAntidiagonal.filter fun a => 1 < a.1 ∧ a.1 < a.2

theorem mem_properSplits {x : ℕ} {a : ℕ × ℕ} :
    a ∈ properSplits x ↔ a.1 * a.2 = x ∧ 1 < a.1 ∧ a.1 < a.2 := by
  simp only [properSplits, mem_filter, Nat.mem_divisorsAntidiagonal]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, by nlinarith [h.2.1,h.2.2]⟩, h.2⟩⟩

theorem twice_properSplits {x : ℕ} (hx : 2 ≤ x) (hn : ∀ t, t*t ≠ x) :
    2 * ((properSplits x).card + 1) = x.divisors.card := by
  let A := x.divisorsAntidiagonal
  let P := fun a : ℕ × ℕ => a.1 < a.2
  have hx0 : x ≠ 0 := by linarith
  have symm : (A.filter P).card = (A.filter (fun a => ¬ P a)).card := by
    refine card_bij' (fun a _ => a.swap) (fun a _ => a.swap) ?_ ?_ ?_ ?_
    · simp only [A,P,mem_filter,Nat.mem_divisorsAntidiagonal,Prod.fst_swap,Prod.snd_swap]
      rintro ⟨a,b⟩ ⟨⟨h,h0⟩,hl⟩
      exact ⟨⟨(mul_comm _ _).trans h, h0⟩, hl.not_gt⟩
    · simp only [A,P,mem_filter,Nat.mem_divisorsAntidiagonal,Prod.fst_swap,Prod.snd_swap]
      rintro ⟨a,b⟩ ⟨⟨h,h0⟩,hl⟩
      exact ⟨⟨(mul_comm _ _).trans h, h0⟩, lt_of_le_of_ne (le_of_not_gt hl)
        (fun e => hn a (by change b = a at e; subst b; exact h))⟩
    all_goals intros; rfl
  have hi : A.filter P = insert (1,x) (properSplits x) := by
    ext ⟨a,b⟩
    simp only [A,P,mem_filter,Nat.mem_divisorsAntidiagonal,mem_insert,
      Prod.mk.injEq,mem_properSplits]
    by_cases h : a = 1
    · simp [h, hx0]; exact fun he => by linarith
    by_cases hz : a = 0
    · simp [hz, hx0.symm]
    simp [h, hx0, show 1 < a from Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hz) (Ne.symm h)]
  have ha : A.card = x.divisors.card := by rw [show A = _ from Nat.map_div_left_divisors.symm, card_map]
  have hh := card_filter_add_card_filter_not (s := A) P
  rw [← symm, hi, card_insert_of_notMem (by simp [mem_properSplits]), ha] at hh
  linarith

end

end ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
