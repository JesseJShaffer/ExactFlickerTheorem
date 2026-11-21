import Goldbach.Research.ProofPathChecks.ProgressionTargetMoments
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! The thirty even targets above a multiple of 60 form six rails of five.
The five physical complements of a shared prime differ successively by twelve. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialRailCells

open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.ProofPathChecks.PrimorialBisection (familyTarget)
open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments (centeredWidth)

def cellTarget (k : ℕ) (i : Fin 6) (j : Fin 5) := 60*k + 2*i.val + 12*j.val

theorem decompose_even {E : ℕ} (he : E%2=0) :
    ∃ i : Fin 6, ∃ j : Fin 5, cellTarget (E/60) i j = E := by
  exact ⟨⟨E%12/2, by omega⟩, ⟨E%60/12, by omega⟩, by dsimp [cellTarget]; omega⟩

theorem width_and_rail (k : ℕ) (i : Fin 6) (j : Fin 5) :
    centeredWidth 6 (cellTarget k i j) = 6*k ∧ cellTarget k i j % 12 = 2*i.val := by
  have := i.isLt
  have := j.isLt
  dsimp [cellTarget,centeredWidth]
  omega

/-- Source five occurs in exactly one of the five complements, even before clipping. -/
theorem five_divides_offset_iff (b : ℕ) (j : Fin 5) :
    5 ∣ b+12*j.val ↔ j.val = (2*b)%5 := by
  have := j.isLt
  omega

private theorem quintet : ∀ j : Fin 5, Nat.Prime (5+12*j.val) := by decide +kernel

theorem five_prime_complements_iff (b : ℕ) :
    (∀ j : Fin 5, (b+12*j.val).Prime) ↔ b=5 := by
  constructor
  · intro h
    let j : Fin 5 := ⟨(2*b)%5, Nat.mod_lt _ (by decide)⟩
    have hd := (five_divides_offset_iff b j).2 rfl
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (h j)).mp hd
    omega
  · rintro rfl
    exact quintet

def SharedSummand (B g : ℕ) : Prop := g.Prime ∧
  ∀ j : Fin 5, ∃ p : ℕ, p.Prime ∧ p+g=B+12*j.val

/-- An arbitrary common summand forces the entire complementary prime quintet. -/
theorem shared_summand_iff (B g : ℕ) : SharedSummand B g ↔ g.Prime ∧ g+5=B := by
  constructor
  · rintro ⟨hg,h⟩
    obtain ⟨p,_,hp⟩ := h 0
    change p+g=B+12*0 at hp
    have hq : ∀ j : Fin 5, (B-g+12*j.val).Prime := by
      intro j
      obtain ⟨q,hq,hs⟩ := h j
      rwa [show B-g+12*j.val=q by omega]
    have := (five_prime_complements_iff _).mp hq
    exact ⟨hg,by omega⟩
  · rintro ⟨hg,hB⟩
    exact ⟨hg,fun j => ⟨_,quintet j, by omega⟩⟩

theorem shared_summand_six_rails {k g : ℕ} (hk : 0<k) (i : Fin 6) :
    SharedSummand (60*k+2*i.val) g ↔
      g.Prime ∧ ((i.val=2 ∧ g=60*k-1) ∨ (i.val=3 ∧ g=60*k+1)) := by
  rw [shared_summand_iff]
  have := i.isLt
  constructor
  · rintro ⟨hg,hs⟩
    have hd {p : ℕ} (hp : p.Prime) (hsmall : p<g) : ¬p∣g :=
      fun hh => hsmall.ne ((Nat.prime_dvd_prime_iff_eq hp hg).mp hh)
    have h3 := hd Nat.prime_three (by omega : 3<g)
    have h5 := hd (by decide : Nat.Prime 5) (by omega : 5<g)
    refine ⟨hg,?_⟩
    fin_cases i <;> norm_num at hs ⊢ <;> omega
  · rintro ⟨hg,h⟩
    exact ⟨hg,by rcases h with h|h <;> omega⟩

def seedBase (i : Fin 6) : ℕ := ![7,19,5,5,7,17] i

def seedSlots (i : Fin 6) : Finset (Fin 5) :=
  Finset.univ.filter fun j => (seedBase i+12*j.val).Prime

private def phase (i : Fin 6) := (60+2*i.val-seedBase i)%60

private theorem seed_table : ∀ i : Fin 6, (phase i).Coprime 60 ∧ seedBase i≤19 ∧
    (phase i+seedBase i)%60=2*i.val ∧
    (seedSlots i).card = (if i.val=2 ∨ i.val=3 then 5 else 4) := by decide +kernel

private theorem lower_seed_wins {A p g E : ℕ} (hA : 0<A) (hp : p.Prime) (hg : g.Prime)
    (hpg : p≤g) (hs : p+g=E) : p ∈ frameWinners A E := by
  exact (mem_frameWinners hA).mpr ⟨⟨hp.two_le,by omega⟩,hp,by simpa only [show E-p=g by omega] using hg⟩

/-- Every rail has arbitrarily large cells with four or five specified simultaneous FTDM hits. -/
theorem unbounded_shared_seed_cells {A : ℕ} (hA : 0<A) (i : Fin 6) (H : ℕ) :
    ∃ k g, H<k ∧ g.Prime ∧
      (seedSlots i).card = (if i.val=2 ∨ i.val=3 then 5 else 4) ∧
      ∀ j ∈ seedSlots i, seedBase i+12*j.val ∈ frameWinners A (cellTarget k i j) ∧
        seedBase i+12*j.val+g=cellTarget k i j := by
  obtain ⟨hc,hb,hr,hcount⟩ := seed_table i
  obtain ⟨g,hbig,hg,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (60*H+100) (by decide : 60≠0) hc
  let k := (g+seedBase i)/60
  have hres := hmod.add_right (seedBase i)
  change (g+seedBase i)%60=(phase i+seedBase i)%60 at hres
  have he : 60*k+2*i.val=g+seedBase i := by dsimp [k]; omega
  refine ⟨k,g,by dsimp [k]; omega,hg,hcount,?_⟩
  intro j hj
  have hp := (Finset.mem_filter.mp hj).2
  have := j.isLt
  have hs : seedBase i+12*j.val+g=cellTarget k i j := by dsimp [cellTarget]; omega
  exact ⟨lower_seed_wins hA hp hg (by omega) hs,hs⟩

/-- On the existing rail-8 progression the same prime supplies the target and three neighbors. -/
theorem unbounded_four_on_residual_family {A : ℕ} (hA : 0<A) (H : ℕ) :
    ∃ t g, H<t ∧ g.Prime ∧ 31+g=familyTarget t ∧
      ∀ j : Fin 4, 7+12*j.val ∈ frameWinners A (7268+37777740*t+12*j.val) ∧
        7+12*j.val+g=7268+37777740*t+12*j.val := by
  obtain ⟨g,hbig,hg,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (37777740*(H+1))
    (by decide : 37777740 ≠ 0) (by decide : Nat.Coprime 7261 37777740)
  change g%37777740=7261%37777740 at hmod
  let t := g/37777740
  have he : g=7261+37777740*t := by dsimp [t]; omega
  have primes : ∀ j : Fin 4, Nat.Prime (7+12*j.val) := by decide +kernel
  refine ⟨t,g,by dsimp [t]; omega,hg,by unfold familyTarget; omega,?_⟩
  intro j
  have := j.isLt
  exact ⟨lower_seed_wins hA (primes j) hg (by omega) (by omega),by omega⟩

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialRailCells
