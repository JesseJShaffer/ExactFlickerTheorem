import Goldbach.Research.ProofPathChecks.RoughOwnerCapacity
import Goldbach.Research.OffsetTimingReciprocalWave

/-! Reflect each factor of one received semiprime at the original target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SemiprimeFactorTransfers

open Goldbach.Research.ProofPathChecks.RoughOwnerCapacity (Row)
open Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching
  (squareStrikes mem_squareStrikes prime_squareStrikes)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

private theorem bounds {E Z a q r x : ℕ} (h : Row E Z a q r) (hx : x=q ∨ x=r) :
    x.Prime ∧ x≤E/2 ∧ 2≤E-x ∧ ¬x∣E := by
  have he := h.target
  have hq := h.least.two_le
  have hr := h.greatest.two_le
  have ha := h.input.two_le
  have div : x∣q*r := hx.elim (fun h => h ▸ dvd_mul_right q r) (fun h => h ▸ dvd_mul_left r q)
  have hp := hx.elim (fun e => e ▸ h.least) (fun e => e ▸ h.greatest)
  have h2 : 2*x≤q*r := by
    rcases hx with heq|heq
    · rw [heq,Nat.mul_comm 2 q]
      exact Nat.mul_le_mul_left q hr
    · rw [heq]
      exact Nat.mul_le_mul_right r hq
  refine ⟨hp, (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by linarith),
    Nat.le_sub_of_add_le (by linarith), ?_⟩
  intro hd
  rw [← he,Nat.dvd_add_left div] at hd
  have hxa := (Nat.prime_dvd_prime_iff_eq hp h.input).mp hd
  exact hx.elim (fun h' => h.input_distinct.1 (hxa.symm.trans h'))
    (fun h' => h.input_distinct.2 (hxa.symm.trans h'))

/-- The second receipt is taken at the same target and clock. Its prime bit is
equivalent to clearance of every proper square-onset source of the new complement. -/
theorem transfer_iff {A E Z a q r x : ℕ} (hA : 0<A) (h : Row E Z a q r) (hx : x=q ∨ x=r) :
    x ∈ frameWinners A E ↔ squareStrikes (E-x)=∅ := by
  obtain ⟨hp,hle,h2,_⟩ := bounds h hx
  rw [mem_frameWinners hA]
  constructor
  · exact fun hw => prime_squareStrikes hw.2.2
  · intro hs
    refine ⟨⟨hp.two_le,hle⟩,hp,?_⟩
    by_contra hc
    let g := E-x
    have hh : g.minFac ∈ squareStrikes g := mem_squareStrikes.mpr
      ⟨Nat.minFac_prime (by dsimp [g]; linarith), Nat.minFac_sq_le_self (by dsimp [g]; linarith) hc,
        Nat.minFac_dvd g⟩
    rw [show squareStrikes g=∅ from hs] at hh
    exact Finset.notMem_empty _ hh

/-- For a failed transfer its actual least square source also clears the target
itself, so in particular it cannot be the transferred factor. -/
theorem failed_transfer_owner {A E Z a q r x : ℕ} (hA : 0<A) (h : Row E Z a q r)
    (hx : x=q ∨ x=r) (miss : x∉frameWinners A E) :
    let p := (E-x).minFac
    p ∈ squareStrikes (E-x) ∧ ¬p∣E ∧ p≠x := by
  obtain ⟨hp,hle,h2,hxE⟩ := bounds h hx
  have hc : ¬(E-x).Prime := fun hg => miss ((mem_frameWinners hA).mpr ⟨⟨hp.two_le,hle⟩,hp,hg⟩)
  let p := (E-x).minFac
  have pp : p.Prime := Nat.minFac_prime (by linarith)
  have pd : p∣E-x := Nat.minFac_dvd _
  have hh : p∈squareStrikes (E-x) := mem_squareStrikes.mpr
    ⟨pp, Nat.minFac_sq_le_self (by linarith) hc, pd⟩
  have hxle : x ≤ E := hle.trans (Nat.div_le_self E 2)
  have hne : p≠x := by
    intro he
    apply hxE
    rw [he] at pd
    simpa [Nat.sub_add_cancel hxle] using dvd_add pd (dvd_refl x)
  refine ⟨hh,?_,hne⟩
  intro hE
  have hd : p∣x := by simpa [Nat.sub_sub_self hxle] using Nat.dvd_sub hE pd
  exact hne ((Nat.prime_dvd_prime_iff_eq pp hp).mp hd)

/-- A source shared by two failed transfers is restricted to one physical
residue. The difference formula applies to any two actual square strikes. -/
theorem shared_source_spacing {E p x y : ℕ} (hle : x≤y) (hE : y≤E)
    (hx : p∈squareStrikes (E-x)) (hy : p∈squareStrikes (E-y)) :
    p∣y-x := by
  have hd := Nat.dvd_sub (mem_squareStrikes.mp hx).2.2 (mem_squareStrikes.mp hy).2.2
  have hdiff : E - x - (E - y) = y - x :=
    Nat.sub_eq_of_eq_add (by
      linarith [Nat.sub_add_cancel hle, Nat.sub_add_cancel (hle.trans hE), Nat.sub_add_cancel hE])
  rwa [hdiff] at hd

private theorem nonzero_mod_three {p : ℕ} (hp : p.Prime) (h : 3<p) :
    p%3=1 ∨ p%3=2 := by
  have h0 : ¬3∣p := fun hd => (Nat.ne_of_lt h) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd)
  rw [Nat.dvd_iff_mod_eq_zero] at h0
  have hlt := Nat.mod_lt p (by norm_num : 0 < 3)
  generalize hr : p % 3 = r at h0 hlt
  interval_cases r <;> simp_all

def clearsThree (E x : ℕ) : ℕ := if 3∣E-x then 0 else 1

/-- The six families have three different source-3 outcomes on the two new
inputs. Primes at the source itself stay in the full receiver's separate seed case. -/
theorem six_rail_transfers {E Z a q r : ℕ} (h : Row E Z a q r) (ha : 3<a) (hq : 3<q) :
    let count := clearsThree E q + clearsThree E r
    ((E%12=0 ∨ E%12=6) → count=2) ∧
    ((E%12=4 ∨ E%12=10) → count=1) ∧
    ((E%12=2 ∨ E%12=8) → count=if q%3=1 then 2 else 0) := by
  have hr := h.distinct
  obtain ⟨_,hlq,_,_⟩ := bounds h (Or.inl rfl)
  obtain ⟨_,hlr,_,_⟩ := bounds h (Or.inr rfl)
  have eq3 : E%3=(a%3+(q%3*(r%3))%3)%3 := by rw [← h.target,Nat.add_mod,Nat.mul_mod]
  have mod3_of_mod12 : E % 3 = (E % 12) % 3 := (Nat.mod_mod_of_dvd E (⟨4, rfl⟩ : 3 ∣ 12)).symm
  have clear (x : ℕ) (hx : x≤E) : clearsThree E x = if E%3=x%3 then 0 else 1 := by
    have equiv : 3∣E-x ↔ E%3=x%3 := by
      have hsub := Nat.sub_add_cancel hx
      rw [Nat.dvd_iff_mod_eq_zero]
      constructor
      · intro h0
        have hm : ((E - x) % 3 + x % 3) % 3 = E % 3 := by rw [← Nat.add_mod, hsub]
        rw [h0, Nat.zero_add, Nat.mod_mod] at hm
        exact hm.symm
      · intro he
        have hm : ((E - x) % 3 + x % 3) % 3 = x % 3 := by rw [← Nat.add_mod, hsub, he]
        have hlt1 := Nat.mod_lt (E - x) (by norm_num : 0 < 3)
        have hlt2 := Nat.mod_lt x (by norm_num : 0 < 3)
        generalize hu : (E - x) % 3 = u at hlt1 hm
        generalize hv : x % 3 = v at hlt2 hm
        interval_cases u <;> interval_cases v <;> (first | (norm_num at hm; done) | rfl)
    simp only [clearsThree,equiv]
  dsimp only
  rw [clear q (hlq.trans (Nat.div_le_self E 2)), clear r (hlr.trans (Nat.div_le_self E 2))]
  rcases nonzero_mod_three h.input ha with hac|hac <;>
    rcases nonzero_mod_three h.least hq with hqc|hqc <;>
    rcases nonzero_mod_three h.greatest (hq.trans hr) with hrc|hrc
  all_goals
    rw [hac] at eq3
    rw [hqc, hrc] at eq3 ⊢
    norm_num at eq3
    rw [eq3] at mod3_of_mod12 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> intro h12 <;> rcases h12 with h12 | h12 <;> rw [h12] at mod3_of_mod12 <;> (first | (norm_num at mod3_of_mod12; done) | simp)

/-- Modulo four the two even midpoint classes preserve the input sign under
reflection at E=2 mod 4 and reverse it at E=0 mod 4. -/
theorem reflection_mod_four {E x : ℕ} (hx : x≤E) (odd : x%2=1) :
    (E%4=2 → (E-x)%4=x%4) ∧ (E%4=0 → (E-x)%4=4-x%4) := by
  have hsub := Nat.sub_add_cancel hx
  have hm : ((E - x) % 4 + x % 4) % 4 = E % 4 := by rw [← Nat.add_mod, hsub]
  have hx2 : (x % 4) % 2 = 1 := by rw [Nat.mod_mod_of_dvd x (⟨2, rfl⟩ : 2 ∣ 4)]; exact odd
  have hlt1 := Nat.mod_lt (E - x) (by norm_num : 0 < 4)
  have hlt2 := Nat.mod_lt x (by norm_num : 0 < 4)
  generalize hu : (E - x) % 4 = u at hlt1 hm
  generalize hv : x % 4 = v at hlt2 hx2 hm
  constructor <;> intro hE <;> rw [hE] at hm <;> interval_cases u <;> interval_cases v <;> (first | (norm_num at hx2; done) | (norm_num at hm; done) | norm_num)

/-- A capacity test on distinct transferred prime inputs in one target.
Each proposed source budget can use its exact phase-restricted subset. -/
theorem goldbach_of_transfer_budget {E A : ℕ} (hA : 0<A) (X P : Finset ℕ)
    (can : ℕ → Finset ℕ)
    (seed : ∀ x∈X, ∃ Z a q r : ℕ, Row E Z a q r ∧ (x=q ∨ x=r))
    (budget : ∑ p ∈ P, (can p).card < X.card)
    (receipts : ∀ x∈X, (E-x).minFac∈squareStrikes (E-x) →
      (E-x).minFac∈P ∧ x∈can ((E-x).minFac)) :
    Nonempty (GoldbachPrimePair E) := by
  apply (frameWinners_nonempty_iff_goldbach hA E).mp
  by_contra miss
  have hs : X ⊆ P.biUnion can := by
    intro x hx
    obtain ⟨Z,a,q,r,hrow,hx'⟩ := seed x hx
    have hw : x∉frameWinners A E := fun h => miss ⟨x,h⟩
    obtain ⟨hp,hc⟩ := receipts x hx (failed_transfer_owner hA hrow hx' hw).1
    exact Finset.mem_biUnion.mpr ⟨_,hp,hc⟩
  exact budget.not_ge ((Finset.card_le_card hs).trans Finset.card_biUnion_le)

open Goldbach.Research.OffsetTimingReciprocalWave
  (hardMiddlePrimes offsetTimedLowerFiber offset_timing_lower_zero_slack_identity)

/-- On the transferred lower inputs, the existing offset-timed square-root
tail has zero slack after the cube screen. The displayed size guard keeps
every prime complement above the cutoff, including the diagonal. -/
theorem received_cube_square_count {A E z : ℕ} (hA : 0<A) (X : Finset ℕ)
    (hcube : E<(z+1)^3) (hfront : 2*z<E)
    (seed : ∀ x∈X, ∃ Z a q r : ℕ, Row E Z a q r ∧ (x=q ∨ x=r)) :
    let R := X.filter fun x => z<(E-x).minFac
    (X ∩ frameWinners A E).card + ∑ p ∈ hardMiddlePrimes E z, (offsetTimedLowerFiber E R p).card
      = R.card := by
  intro R
  have valid (x : ℕ) (hx : x∈X) : x.Prime ∧ x≤E/2 ∧ 2≤E-x := by
    obtain ⟨_,_,_,_,row,h⟩ := seed x hx
    obtain ⟨hp,hle,h2,_⟩ := bounds row h
    exact ⟨hp,hle,h2⟩
  have hg : R.filter (fun x => (E-x).Prime) = X ∩ frameWinners A E := by
    ext x
    simp only [R,Finset.mem_filter,Finset.mem_inter,mem_frameWinners hA]
    constructor
    · rintro ⟨⟨hx,_⟩,hp⟩
      obtain ⟨hpr,hle,_⟩ := valid x hx
      exact ⟨hx,⟨hpr.two_le,hle⟩,hpr,hp⟩
    · rintro ⟨hx,⟨_,hle⟩,_,hp⟩
      exact ⟨⟨hx, by rw [hp.minFac_eq]; exact Nat.lt_sub_iff_add_lt.mpr (by linarith [Nat.mul_div_le E 2])⟩, hp⟩
  rw [←hg]
  apply offset_timing_lower_zero_slack_identity R hcube
  intro x hx
  obtain ⟨hX,hr⟩ := Finset.mem_filter.mp hx
  exact ⟨(valid x hX).2.2,Nat.sub_le _ _,hr⟩

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SemiprimeFactorTransfers
