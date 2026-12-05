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
  refine ⟨⟨E%12/2, Nat.div_lt_of_lt_mul (Nat.mod_lt E (by norm_num : 0 < 12))⟩,
    ⟨E%60/12, Nat.div_lt_of_lt_mul (Nat.mod_lt E (by norm_num : 0 < 60))⟩, ?_⟩
  dsimp [cellTarget]
  have h12 : (E % 60) % 12 = E % 12 := Nat.mod_mod_of_dvd E (by norm_num : 12 ∣ 60)
  have h2 : (E % 12) % 2 = 0 := by rw [Nat.mod_mod_of_dvd E (by norm_num : 2 ∣ 12), he]
  have hdiv2 : 2 * (E % 12 / 2) = E % 12 := by
    have h := Nat.div_add_mod (E % 12) 2
    rw [h2, Nat.add_zero] at h
    exact h
  have hdiv12 : 12 * (E % 60 / 12) + E % 12 = E % 60 := by
    rw [← h12, Nat.div_add_mod (E % 60) 12]
  rw [hdiv2, Nat.add_assoc, Nat.add_comm (E % 12), hdiv12, Nat.div_add_mod E 60]

theorem width_and_rail (k : ℕ) (i : Fin 6) (j : Fin 5) :
    centeredWidth 6 (cellTarget k i j) = 6*k ∧ cellTarget k i j % 12 = 2*i.val := by
  dsimp [cellTarget, centeredWidth]
  have hi : i.val ≤ 5 := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ 4 := Nat.le_of_lt_succ j.isLt
  constructor
  · have hrem : 2 * i.val + 12 * j.val < 60 := by linarith
    rw [Nat.add_assoc, Nat.mul_add_div (by norm_num : 0 < 60), Nat.div_eq_of_lt hrem,
      Nat.add_zero]
  · have hrem : 2 * i.val < 12 := by linarith
    have hsplit : 60 * k + 2 * i.val + 12 * j.val = 12 * (5 * k + j.val) + 2 * i.val := by ring
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]

/-- Source five occurs in exactly one of the five complements, even before clipping. -/
theorem five_divides_offset_iff (b : ℕ) (j : Fin 5) :
    5 ∣ b+12*j.val ↔ j.val = (2*b)%5 := by
  have hkey : 2 * (b + 12 * j.val) + j.val = 2 * b + 5 * (5 * j.val) := by ring
  constructor
  · rintro ⟨m, hm⟩
    have hmod := congrArg (· % 5) hkey
    rw [hm, show 2 * (5 * m) + j.val = 5 * (2 * m) + j.val by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, Nat.add_mul_mod_self_left] at hmod
    exact hmod
  · intro hj
    have hsum : 2 * (b + 12 * j.val) + j.val = 5 * (2 * b / 5 + 5 * j.val) + j.val := by
      calc 2 * (b + 12 * j.val) + j.val
          = 2 * b + 5 * (5 * j.val) := hkey
        _ = (5 * (2 * b / 5) + (2 * b) % 5) + 5 * (5 * j.val) := by rw [Nat.div_add_mod (2 * b) 5]
        _ = 5 * (2 * b / 5 + 5 * j.val) + j.val := by rw [← hj]; ring
    have hdvd : 5 ∣ 2 * (b + 12 * j.val) :=
      ⟨2 * b / 5 + 5 * j.val, Nat.add_right_cancel hsum⟩
    have hcop : Nat.Coprime 5 2 := by rw [Nat.coprime_two_right]; exact ⟨2, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left hdvd

private theorem quintet : ∀ j : Fin 5, Nat.Prime (5+12*j.val) := by
  intro j; fin_cases j <;> norm_num

theorem five_prime_complements_iff (b : ℕ) :
    (∀ j : Fin 5, (b+12*j.val).Prime) ↔ b=5 := by
  constructor
  · intro h
    let j : Fin 5 := ⟨(2*b)%5, Nat.mod_lt _ (by norm_num)⟩
    have hd := (five_divides_offset_iff b j).2 rfl
    have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) (h j)).mp hd
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · rw [hj0] at heq; linarith
    · exfalso; linarith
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
    simp only [Nat.mul_zero, Nat.add_zero] at hp
    have hgB : g ≤ B := hp ▸ Nat.le_add_left g p
    have hq : ∀ j : Fin 5, (B-g+12*j.val).Prime := by
      intro j
      obtain ⟨q,hq,hs⟩ := h j
      have heq : B - g + 12 * j.val = q := Nat.add_right_cancel (m := g) (by
        rw [Nat.add_right_comm, Nat.sub_add_cancel hgB, ← hs])
      rwa [heq]
    have h5 := (five_prime_complements_iff _).mp hq
    exact ⟨hg, by rw [← h5, Nat.add_comm, Nat.sub_add_cancel hgB]⟩
  · rintro ⟨hg,hB⟩
    exact ⟨hg, fun j => ⟨_, quintet j, by rw [← hB]; ac_rfl⟩⟩

theorem shared_summand_six_rails {k g : ℕ} (hk : 0<k) (i : Fin 6) :
    SharedSummand (60*k+2*i.val) g ↔
      g.Prime ∧ ((i.val=2 ∧ g=60*k-1) ∨ (i.val=3 ∧ g=60*k+1)) := by
  rw [shared_summand_iff]
  constructor
  · rintro ⟨hg,hs⟩
    have hd {p : ℕ} (hp : p.Prime) (hsmall : p<g) : ¬p∣g :=
      fun hh => hsmall.ne ((Nat.prime_dvd_prime_iff_eq hp hg).mp hh)
    have h3 := hd Nat.prime_three (by linarith : 3<g)
    have h5 := hd (by norm_num : Nat.Prime 5) (by linarith : 5<g)
    refine ⟨hg,?_⟩
    fin_cases i <;> norm_num at hs ⊢
    · exact h5 ((Nat.dvd_add_left (dvd_refl 5)).mp ⟨12 * k, by linarith⟩)
    · exact h3 ((Nat.dvd_add_left (dvd_refl 3)).mp (show 3 ∣ g + 3 from ⟨20 * k, by linarith⟩))
    · exact Nat.eq_sub_of_add_eq (by linarith)
    · linarith
    · exact h3 ⟨20 * k + 1, by linarith⟩
    · exact h5 ⟨12 * k + 1, by linarith⟩
  · rintro ⟨hg,h⟩
    refine ⟨hg, ?_⟩
    rcases h with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
    · rw [hi]
      have h1 : 1 ≤ 60 * k := by linarith
      have hsub := Nat.sub_add_cancel h1
      linarith
    · rw [hi]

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
  have hpE : p ≤ E / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
  have hsub : E - p = g := by rw [← hs, Nat.add_sub_cancel_left]
  exact (mem_frameWinners hA).mpr ⟨⟨hp.two_le, hpE⟩, hp, by simpa only [hsub] using hg⟩

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialRailCells
