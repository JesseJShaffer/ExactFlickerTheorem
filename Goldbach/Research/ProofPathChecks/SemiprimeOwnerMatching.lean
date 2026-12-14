import Goldbach.Research.ProofPathChecks.SquareSourceReturns
import LimitsAndBounds.GPFownershipRules

/-! Square sources on a prime or semiprime complement and disjoint pairs of
semiprime owners in one physical window. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching

open Goldbach.Research.SquareTailCoverage (sources mem_sources)
open Goldbach.Research.FlickerFTDMTransmission (pairedRead pairedRead_at)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open FlickerWaveform.ExactFlicker (gpfMaxPrime)
open LimitsAndBounds.GPFownershipRules (minFac_and_gpfOf_semiprime gpfOf_eq_gpfMaxPrime)
open LimitsAndBounds.GPFownershipRules (bigOmega_mul_prime_gpf bigOmega_prime_eq_one)
open Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)

def squareStrikes (g : ℕ) := (sources g.sqrt).toFinset.filter fun p => p∣g

theorem mem_squareStrikes {p g : ℕ} :
    p ∈ squareStrikes g ↔ p.Prime ∧ p^2≤g ∧ p∣g := by
  simp only [squareStrikes,Finset.mem_filter,List.mem_toFinset,mem_sources,Nat.le_sqrt,sq]
  tauto

theorem prime_squareStrikes {g : ℕ} (hg : g.Prime) : squareStrikes g=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨hp,hs,hd⟩ := mem_squareStrikes.mp h
  have := (Nat.prime_dvd_prime_iff_eq hp hg).mp hd
  nlinarith [hp.two_le]

private theorem factor_choice {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd : p∣q*r) : p=q ∨ p=r :=
  (hp.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.prime_dvd_prime_iff_eq hp hr).mp

/-- A semiprime has just one active square source, also when its factors coincide. -/
theorem product_squareStrikes {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hle : q≤r) :
    squareStrikes (q*r)={q} := by
  ext p
  rw [mem_squareStrikes,Finset.mem_singleton]
  constructor
  · rintro ⟨hp,hs,hd⟩
    rcases factor_choice hp hq hr hd with h|h
    · exact h
    · rw [h,sq] at hs
      have := Nat.le_of_mul_le_mul_right hs hr.pos
      exact h.trans (Nat.le_antisymm this hle)
  · rintro rfl
    exact ⟨hq,by simpa [sq] using Nat.mul_le_mul_left p hle,dvd_mul_right p r⟩

/-- The two native received divisors and cofactors retain both ends of a
square-free semiprime edge, as well as the diagonal when q=r. -/
theorem received_semiprime {A E a q r : ℕ} (hA : 0<A) (ha : a≤E)
    (hg : E-a=q*r) (hq : q.Prime) (hr : r.Prime) (hle : q≤r) :
    let s := (pairedRead A E (readTDMBurauState A a)).2
    s.lpfDivisor=q ∧ s.lpfCofactor=r ∧ s.gpfDivisor=r ∧ s.gpfCofactor=q := by
  rw [pairedRead_at hA ha,hg]
  have h2 : 2≤q*r := by nlinarith [hq.two_le,hr.two_le]
  obtain ⟨hlpf,hgpf⟩ := minFac_and_gpfOf_semiprime hq hr hle
  rw [gpfOf_eq_gpfMaxPrime] at hgpf
  obtain ⟨hy,hz,_⟩ := Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div h2
  change Topologies.Domains.PvenDomains.unitYV4 (q*r)=q ∧ Topologies.Domains.PvenDomains.unitZV4 (q*r)=r ∧
    gpfMaxPrime (q*r)=r ∧ q*r/gpfMaxPrime (q*r)=q
  rw [hy,hz,hlpf,hgpf,Nat.mul_div_cancel_left _ hq.pos,Nat.mul_div_cancel _ hr.pos]
  exact ⟨rfl,rfl,rfl,rfl⟩

def ends (v : ℕ × ℕ) : Finset ℕ := {v.1,v.2}

/-- Avoiding any list of at most twice the requested number of factors supplies
that many rows with mutually disjoint LPF/GPF pairs. -/
theorem disjoint_pairs_of_avoidance (admitted : ℕ × ℕ → Prop) (m : ℕ)
    (avoid : ∀ T : Finset ℕ, T.card≤2*m →
      ∃ v, admitted v ∧ Disjoint (ends v) T) :
    ∃ S : Finset (ℕ × ℕ), S.card=m ∧ (∀ v∈S, admitted v) ∧
      ∀ v∈S, ∀ w∈S, v≠w → Disjoint (ends v) (ends w) := by
  classical
  induction m with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨S,hn,hs,hdis⟩ := ih (fun T ht => avoid T (ht.trans (Nat.mul_le_mul_left 2 (Nat.le_succ m))))
    let U := S.biUnion ends
    have hc : U.card≤2*m := calc
      U.card ≤ ∑ v ∈ S, (ends v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
      _ = 2*m := by simp [hn,Nat.mul_comm]
    obtain ⟨v,hv,hd⟩ := avoid U (hc.trans (Nat.mul_le_mul_left 2 (Nat.le_succ m)))
    have hsub (w : ℕ × ℕ) (hw : w∈S) : ends w ⊆ U := Finset.subset_biUnion_of_mem ends hw
    have fresh : v∉S := by
      intro h
      have hmem : v.1 ∈ ends v := by simp [ends]
      exact Finset.disjoint_left.mp hd hmem (hsub v h hmem)
    refine ⟨insert v S,by simp [fresh,hn],?_,?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl|h
      · exact hv
      · exact hs _ h
    · intro u hu w hw hnq
      rcases Finset.mem_insert.mp hu with huv|huS
      · subst u
        rcases Finset.mem_insert.mp hw with hwv|hwS
        · exact (hnq hwv.symm).elim
        · exact hd.mono_right (hsub w hwS)
      · rcases Finset.mem_insert.mp hw with hwv|hwS
        · subst w
          exact (hd.mono_right (hsub u huS)).symm
        · exact hdis u huS w hwS hnq

/-- The procession product at a prime input has order two at a prime partner
and order three at a semiprime partner, including repeated factors. -/
theorem procession_orders {a : ℕ} (ha : a.Prime) :
    (∀ g : ℕ, g.Prime → bigOmega (a*g)=2) ∧
    (∀ q r : ℕ, q.Prime → r.Prime → bigOmega (a*(q*r))=3) := by
  constructor
  · intro g hg
    rw [bigOmega_mul_prime_gpf ha hg.pos,bigOmega_prime_eq_one hg]
  · intro q r hq hr
    rw [bigOmega_mul_prime_gpf ha (Nat.mul_pos hq.pos hr.pos),
      bigOmega_mul_prime_gpf hq hr.pos,bigOmega_prime_eq_one hr]

/-- A source cover for the proper semiprime products in an actual window,
together with a prime-or-semiprime row avoiding the cover, gives its Goldbach pair. -/
theorem goldbach_of_semiprime_cover {E : ℕ} (S T : Finset ℕ)
    (hrow : ∃ a∈S, a≤E ∧ a.Prime ∧
      ((E-a).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q<r ∧ E-a=q*r) ∧
      ∀ p∈T, ¬p∣E-a)
    (hcover : ∀ a∈S, ∀ q r : ℕ, q.Prime → r.Prime → q<r → E-a=q*r → q∈T ∨ r∈T) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  obtain ⟨a,ha,hle,hp,hg,hsafe⟩ := hrow
  rcases hg with hg|⟨q,r,hq,hr,hqr,hprod⟩
  · by_cases h : a≤E-a
    · exact ⟨⟨a,E-a,hp,hg,h,Nat.add_sub_of_le hle⟩⟩
    · exact ⟨⟨E-a,a,hg,hp,Nat.le_of_not_ge h,Nat.sub_add_cancel hle⟩⟩
  · rcases hcover a ha q r hq hr hqr hprod with h|h
    · exact (hsafe q h (hprod ▸ dvd_mul_right q r)).elim
    · exact (hsafe r h (hprod ▸ dvd_mul_left r q)).elim

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SemiprimeOwnerMatching
