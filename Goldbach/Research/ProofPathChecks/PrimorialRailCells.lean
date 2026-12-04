import Goldbach.Research.ProofPathChecks.ProgressionTargetMoments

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

private theorem quintet : ∀ j : Fin 5, Nat.Prime (5+12*j.val) := by
  intro j; fin_cases j <;> norm_num

theorem five_prime_complements_iff (b : ℕ) :
    (∀ j : Fin 5, (b+12*j.val).Prime) ↔ b=5 := by
  constructor
  · intro h
    let j : Fin 5 := ⟨(2*b)%5, Nat.mod_lt _ (by norm_num)⟩
    have hd := (five_divides_offset_iff b j).2 rfl
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) (h j)).mp hd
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
    have h5 := hd (by norm_num : Nat.Prime 5) (by omega : 5<g)
    refine ⟨hg,?_⟩
    fin_cases i <;> norm_num at hs ⊢ <;> omega
  · rintro ⟨hg,h⟩
    exact ⟨hg,by rcases h with h|h <;> omega⟩

def seedBase (i : Fin 6) : ℕ := ![7,19,5,5,7,17] i

def seedSlots (i : Fin 6) : Finset (Fin 5) :=
  Finset.univ.filter fun j => (seedBase i+12*j.val).Prime

def phase (i : Fin 6) := (60+2*i.val-seedBase i)%60

theorem seed_table : ∀ i : Fin 6, (phase i).Coprime 60 ∧ seedBase i≤19 ∧
    (phase i+seedBase i)%60=2*i.val ∧
    (seedSlots i).card = (if i.val=2 ∨ i.val=3 then 5 else 4) := by
  intro i
  fin_cases i <;> dsimp only
  · refine ⟨by norm_num [phase, seedBase], by norm_num [seedBase], by norm_num [phase, seedBase], ?_⟩
    have hs : seedSlots 0 = Finset.univ.erase (4 : Fin 5) := by
      ext j; rw [seedSlots, Finset.mem_filter]; simp only [seedBase, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]; fin_cases j <;> norm_num
    change (seedSlots 0).card = _
    rw [hs]; simp
  · refine ⟨by norm_num [phase, seedBase], by norm_num [seedBase], by norm_num [phase, seedBase], ?_⟩
    have hs : seedSlots 1 = Finset.univ.erase (3 : Fin 5) := by
      ext j; rw [seedSlots, Finset.mem_filter]; simp only [seedBase, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]; fin_cases j <;> norm_num
    change (seedSlots 1).card = _
    rw [hs]; simp
  · refine ⟨by norm_num [phase, seedBase], by norm_num [seedBase], by norm_num [phase, seedBase], ?_⟩
    have hs : seedSlots 2 = Finset.univ := by
      ext j; rw [seedSlots, Finset.mem_filter]; simp only [seedBase, Finset.mem_univ, true_and,
        iff_true]; exact quintet j
    change (seedSlots 2).card = _
    rw [hs]; simp
  · refine ⟨by norm_num [phase, seedBase], by norm_num [seedBase], by norm_num [phase, seedBase], ?_⟩
    have hs : seedSlots 3 = Finset.univ := by
      ext j; rw [seedSlots, Finset.mem_filter]; simp only [seedBase, Finset.mem_univ, true_and,
        iff_true]; exact quintet j
    change (seedSlots 3).card = _
    rw [hs]; simp
  · refine ⟨by norm_num [phase, seedBase], by norm_num [seedBase], by norm_num [phase, seedBase], ?_⟩
    have hs : seedSlots 4 = Finset.univ.erase (4 : Fin 5) := by
      ext j; rw [seedSlots, Finset.mem_filter]; simp only [seedBase, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]; fin_cases j <;> norm_num
    change (seedSlots 4).card = _
    rw [hs]; simp
  · refine ⟨by norm_num [phase, seedBase], by norm_num [seedBase], by norm_num [phase, seedBase], ?_⟩
    have hs : seedSlots 5 = Finset.univ.erase (4 : Fin 5) := by
      ext j; rw [seedSlots, Finset.mem_filter]; simp only [seedBase, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]; fin_cases j <;> norm_num
    change (seedSlots 5).card = _
    rw [hs]; simp

theorem lower_seed_wins {A p g E : ℕ} (hA : 0<A) (hp : p.Prime) (hg : g.Prime)
    (hpg : p≤g) (hs : p+g=E) : p ∈ frameWinners A E := by
  exact (mem_frameWinners hA).mpr ⟨⟨hp.two_le,by omega⟩,hp,by simpa only [show E-p=g by omega] using hg⟩

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialRailCells
