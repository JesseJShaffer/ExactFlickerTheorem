import Goldbach.Research.ProofPathChecks.CoherentTransferStages
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Real prime-input rows on each even rail on which every source separately
leaves a transfer available, although both fixed branches have proper owners. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.AnalyticLegacy.SplitOwnerFamilies

open Goldbach.Research.ProofPathChecks.CoherentTransferStages (live mem_live)
open Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching
  (squareStrikes mem_squareStrikes prime_squareStrikes)
open Goldbach.Research.ProofPathChecks.RoughOwnerCapacity (Row)
open Goldbach.Research.ProofPathChecks.SemiprimeFactorTransfers (shared_source_spacing)
open Goldbach.Research.SquareTailCoverage (sources mem_sources)

private theorem disjoint_reflections {E q r : ℕ} (hE : 169≤E) (he : E%2=0)
    (shape : q=5 ∧ r=7 ∨ q=7 ∧ r=19 ∧ E%3=2) :
    Disjoint (squareStrikes (E-q)) (squareStrikes (E-r)) := by
  apply Finset.disjoint_left.mpr
  intro p hx hy
  obtain ⟨hp,_,hd⟩ := mem_squareStrikes.mp hx
  have hmod (k c : ℕ) (hc : c≤E) (hdiv : k∣E-c) : E%k=c%k := by
    have hm : ((E-c)%k+c%k)%k=E%k := by
      rw [← Nat.add_mod,Nat.sub_add_cancel hc]
    rw [Nat.mod_eq_zero_of_dvd hdiv,Nat.zero_add,Nat.mod_mod] at hm
    exact hm.symm
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl,h3⟩
  · have d : p∣2 := shared_source_spacing (by norm_num : 5≤7) (by linarith : 7≤E) hx hy
    have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d
    subst p
    have hm := hmod 2 5 (by linarith) hd
    rw [he] at hm
    norm_num at hm
  · have d : p∣12 := shared_source_spacing (by norm_num : 7≤19) (by linarith : 19≤E) hx hy
    have h23 : p=2 ∨ p=3 := by
      rcases hp.dvd_mul.mp (show p ∣ 2 * (2 * 3) from d) with h2 | h6
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · rcases hp.dvd_mul.mp h6 with h2 | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
    rcases h23 with rfl|rfl
    · have hm := hmod 2 7 (by linarith) hd
      rw [he] at hm
      norm_num at hm
    · have hm := hmod 3 7 (by linarith) hd
      rw [h3] at hm
      norm_num at hm

private theorem template {e q r b : ℕ} (unit : b.Coprime 1716) (small : b<1716)
    (shape : q=5 ∧ r=7 ∨ q=7 ∧ r=19 ∧ e%3=2)
    (rail : (b+q*r)%12=e) (even : e%2=0)
    (left : (b+q*r-q)%11=0) (right : (b+q*r-r)%13=0) (N : ℕ) :
    ∃ E a : ℕ, N<E ∧ E%12=e ∧ Row E 5 a q r ∧
      11∈squareStrikes (E-q) ∧ 13∈squareStrikes (E-r) ∧
      Disjoint (squareStrikes (E-q)) (squareStrikes (E-r)) := by
  obtain ⟨a,hbig,ha,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (N+200+q*r)
    (by norm_num : 1716≠0) unit
  change a%1716=b%1716 at hmod
  rw [Nat.mod_eq_of_lt small] at hmod
  have hq : q.Prime ∧ 5≤q ∧ 0<q := by
    rcases shape with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hr : r.Prime ∧ q<r := by
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩ <;> exact ⟨by norm_num, by norm_num⟩
  have qr : r≤q*r := by simpa using Nat.mul_le_mul_right r hq.2.2
  have hq_le : q≤q*r := Nat.le_trans (Nat.le_of_lt hr.2) qr
  have pos := Nat.mul_pos hq.2.2 hr.1.pos
  have lift := Nat.div_add_mod a 1716
  rw [hmod] at lift
  have hmod_step (d k x : ℕ) (hd : 1716=d*k) : (a+x)%d=(b+x)%d := by
    have heq : a+x=(b+x)+d*(k*(a/1716)) := calc
      a+x = (1716*(a/1716)+b)+x := by rw [lift]
      _ = d*(k*(a/1716))+(b+x) := by rw [hd,Nat.mul_assoc,Nat.add_assoc]
      _ = (b+x)+d*(k*(a/1716)) := Nat.add_comm _ _
    rw [heq,Nat.add_mul_mod_self_left]
  have rail' : (a+q*r)%12=e := (hmod_step 12 143 (q*r) (by norm_num)).trans rail
  have hu : ¬a∣a+q*r := by
    rw [Nat.dvd_add_right (dvd_refl a)]
    intro hd
    have := Nat.le_of_dvd pos hd
    linarith
  have h169 : 169≤a := by linarith
  have h11sq : 11^2≤a+q*r-q := by
    norm_num
    rw [Nat.add_sub_assoc hq_le]
    exact (Nat.le_trans (by norm_num : 121≤169) h169).trans (Nat.le_add_right a _)
  have h13sq : 13^2≤a+q*r-r := by
    norm_num
    rw [Nat.add_sub_assoc qr]
    exact h169.trans (Nat.le_add_right a _)
  refine ⟨a+q*r,a,by linarith,rail',⟨ha,hu,hq.1,hr.1,hq.2.1,hr.2,rfl⟩,
    mem_squareStrikes.mpr ⟨by norm_num,h11sq,?_⟩,
    mem_squareStrikes.mpr ⟨by norm_num,h13sq,?_⟩,?_⟩
  · apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_sub_assoc hq_le,hmod_step 11 156 (q*r-q) (by norm_num),← Nat.add_sub_assoc hq_le]
    exact left
  · apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_sub_assoc qr,hmod_step 13 132 (q*r-r) (by norm_num),← Nat.add_sub_assoc qr]
    exact right
  · apply disjoint_reflections (h169.trans (Nat.le_add_right a (q*r)))
      (by rw [← Nat.mod_mod_of_dvd (a+q*r) (⟨6,rfl⟩ : 2∣12),rail']; exact even)
    rcases shape with H|⟨rfl,rfl,h⟩
    · exact Or.inl H
    · exact Or.inr ⟨rfl,rfl,
        by rw [← Nat.mod_mod_of_dvd (a+7*19) (⟨4,rfl⟩ : 3∣12),rail']; exact h⟩

/-- Each named rail contains arbitrarily large genuine rows with disjoint
square-strike sets on their two transfers and a specified strike on each. -/
theorem split_rows_all_six (e N : ℕ) (he : e∈({0,2,4,6,8,10} : Finset ℕ)) :
    ∃ E a q r : ℕ, N<E ∧ E%12=e ∧ Row E 5 a q r ∧
      11∈squareStrikes (E-q) ∧ 13∈squareStrikes (E-r) ∧
      Disjoint (squareStrikes (E-q)) (squareStrikes (E-r)) := by
  have assign {q r b : ℕ} (hb : b.Coprime 1716) (hsmall : b<1716)
      (hs : q=5 ∧ r=7 ∨ q=7 ∧ r=19 ∧ e%3=2) (ht : (b+q*r)%12=e) (hev : e%2=0)
      (hl : (b+q*r-q)%11=0) (hr : (b+q*r-r)%13=0) :
      ∃ E a u v : ℕ, N<E ∧ E%12=e ∧ Row E 5 a u v ∧
        11∈squareStrikes (E-u) ∧ 13∈squareStrikes (E-v) ∧
        Disjoint (squareStrikes (E-u)) (squareStrikes (E-v)) := by
    obtain ⟨E,a,hits⟩ := template hb hsmall hs ht hev hl hr N
    exact Exists.intro E (Exists.intro a (Exists.intro q (Exists.intro r hits)))
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  · apply assign (q:=5) (r:=7) (b:=817) <;> norm_num
  · apply assign (q:=7) (r:=19) (b:=1381) <;> norm_num
  · apply assign (q:=5) (r:=7) (b:=245) <;> norm_num
  · apply assign (q:=5) (r:=7) (b:=1675) <;> norm_num
  · apply assign (q:=7) (r:=19) (b:=523) <;> norm_num
  · apply assign (q:=5) (r:=7) (b:=1103) <;> norm_num

/-- Quantifying the factor separately at each source disagrees with retaining
one factor through the square-root frontier, on every rail without a size ceiling. -/
theorem split_at_full_receiver (e N : ℕ) (he : e∈({0,2,4,6,8,10} : Finset ℕ)) :
    ∃ E a q r : ℕ, N<E ∧ E%12=e ∧ Row E 5 a q r ∧
      (∀ p : ℕ, (live E q r {p}).Nonempty) ∧ live E q r (sources E.sqrt).toFinset=∅ := by
  obtain ⟨E,a,q,r,hN,hrail,h,hl,hr,hd⟩ := split_rows_all_six e N he
  have ha : squareStrikes (E-q*r)=∅ := by
    rw [show E-q*r=a by rw [← h.target,Nat.add_sub_cancel],prime_squareStrikes h.input]
  refine ⟨E,a,q,r,hN,hrail,h,?_,?_⟩
  · intro p
    by_cases hit : p∈squareStrikes (E-q)
    · exact ⟨r,mem_live.mpr ⟨Or.inr rfl,by simpa [ha] using Finset.disjoint_left.mp hd hit⟩⟩
    · exact ⟨q,mem_live.mpr ⟨Or.inl rfl,by simpa [ha] using hit⟩⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨choice,clear⟩ := mem_live.mp hx
    have source {p t : ℕ} (hs : p∈squareStrikes (E-t)) : p∈(sources E.sqrt).toFinset := by
      obtain ⟨hp,hp2,_⟩ := mem_squareStrikes.mp hs
      exact List.mem_toFinset.mpr (mem_sources.mpr
        ⟨Nat.le_sqrt.mpr (by rw [← sq]; exact hp2.trans (Nat.sub_le E t)),hp⟩)
    rcases choice with rfl|rfl
    · exact (clear 11 (source hl)).2 hl
    · exact (clear 13 (source hr)).2 hr

end ExactFlickerTheorem.Goldbach.AnalyticLegacy.SplitOwnerFamilies
