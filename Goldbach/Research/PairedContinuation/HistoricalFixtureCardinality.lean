import Goldbach.Research.PairedContinuation.HistoricalResidualSupport
import Mathlib.Tactic.Eval

/-! A finite certificate for all B116 placements in the three unpaid fibers.
Each admissible multiplier has one proposed factorization of its complement.
The kernel verifies every factor, product and multiplier before counting. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HistoricalPlacementWeights

open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

private def multipliers (E z H q : ℕ) : List ℕ :=
  (List.range' (q+1) (H-q)).filter fun r => decide (z < q ∧ r%2=1 ∧ q*r<E)

private theorem mem_multipliers {E z H q r : ℕ} :
    r ∈ multipliers E z H q ↔ q<r ∧ r≤H ∧ z<q ∧ r%2=1 ∧ q*r<E := by
  simp only [multipliers, List.mem_filter, List.mem_range', one_mul, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,hi,he⟩,h⟩
    exact ⟨by omega, by omega, h⟩
  · rintro ⟨hr,hrH,h⟩
    exact ⟨⟨r-(q+1),by omega,by omega⟩,h⟩

private abbrev Table := List (ℕ × List ℕ)

private def validTable (E z H q : ℕ) (T : Table) : Bool :=
  T.map Prod.fst == multipliers E z H q &&
    T.all fun (r,fs) => (fs.prod == E-q*r) && fs.all isPrimeSqrtExec

private def fromTable (E z H q : ℕ) (T : Table) : Finset (ℕ × ℕ) :=
  (T.flatMap fun (r,fs) => (fs.filter fun s =>
    decide (z<s ∧ s≤H ∧ ¬s ∣ E ∧ H<(E-q*r)/s)).map (fun s => (r,s))).toFinset

private theorem mem_fromTable {E z H q r s : ℕ} {T : Table} :
    (r,s) ∈ fromTable E z H q T ↔ ∃ fs, (r,fs) ∈ T ∧ s ∈ fs ∧
      z<s ∧ s≤H ∧ ¬s ∣ E ∧ H<(E-q*r)/s := by
  simp only [fromTable, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,fs⟩,hrow,u,⟨hmem,hcond⟩,rfl,rfl⟩
    exact ⟨fs,hrow,hmem,hcond⟩
  · rintro ⟨fs,hrow,hmem,hcond⟩
    exact ⟨(r,fs),hrow,s,⟨hmem,hcond⟩,rfl,rfl⟩

private theorem prime_in_product {p : ℕ} (hp : p.Prime) (fs : List ℕ)
    (hpr : ∀ a ∈ fs, a.Prime) (hd : p ∣ fs.prod) : p ∈ fs := by
  induction fs with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons a as ih =>
    rcases hp.dvd_mul.mp (show p ∣ a*as.prod from hd) with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hpr a (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun v hv => hpr v (List.mem_cons_of_mem a hv)) h))

private theorem table_exact {E z H q : ℕ} {T : Table} (ok : validTable E z H q T = true) :
    placements E z H q = fromTable E z H q T := by
  simp only [validTable,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨keys,hproof⟩ := ok
  have certified {r : ℕ} {fs : List ℕ} (h : (r,fs) ∈ T) :
      fs.prod = E-q*r ∧ ∀ p ∈ fs, p.Prime := by
    obtain ⟨hm,hp⟩ := hproof (r,fs) h
    exact ⟨hm, fun p hmem => (isPrimeSqrtExec_eq_true_iff_prime p).mp (hp p hmem)⟩
  ext ⟨r,s⟩
  rw [mem_placements,mem_fromTable]
  constructor
  · rintro ⟨⟨hr,hrH⟩,⟨hs,hsH⟩,hq,hodd,hsp,hres,hd,hk⟩
    have := Nat.div_le_self (E-q*r) s
    have hmem : r ∈ multipliers E z H q := mem_multipliers.mpr ⟨hr,hrH,hq,hodd,by omega⟩
    rw [← keys,List.mem_map] at hmem
    obtain ⟨⟨_,fs⟩,hrow,rfl⟩ := hmem
    obtain ⟨hv,hall⟩ := certified hrow
    exact ⟨fs,hrow,prime_in_product hsp fs hall (hv ▸ hd),hs,hsH,hres,hk⟩
  · rintro ⟨fs,hrow,hmem,hs,hsH,hres,hk⟩
    have hkey : r ∈ T.map Prod.fst := List.mem_map.mpr ⟨(r,fs),hrow,rfl⟩
    rw [keys,mem_multipliers] at hkey
    obtain ⟨hr,hrH,hq,hodd,_⟩ := hkey
    obtain ⟨hv,hall⟩ := certified hrow
    exact ⟨⟨hr,hrH⟩,⟨hs,hsH⟩,hq,hodd,hall s hmem,hres,hv ▸ List.dvd_prod hmem,hk⟩

private def propose (q : ℕ) : Table :=
  (multipliers 56000002 383 7483 q).map fun r => (r,(56000002-q*r).primeFactorsList)

private def table6557 : Table := eval% propose 6557
private def table6859 : Table := eval% propose 6859
private def table7031 : Table := eval% propose 7031

section
set_option maxRecDepth 90000
set_option maxHeartbeats 80000000

private theorem checked6557 : validTable 56000002 383 7483 6557 table6557 = true := by decide +kernel
private theorem checked6859 : validTable 56000002 383 7483 6859 table6859 = true := by decide +kernel
private theorem checked7031 : validTable 56000002 383 7483 7031 table7031 = true := by decide +kernel

/-- Exact B116 weights at every unpaid coordinate of the E10 fixture. -/
theorem unpaid_weights_56000002 :
    weight 56000002 383 7483 6557 = 93 ∧ weight 56000002 383 7483 6859 = 43 ∧
      weight 56000002 383 7483 7031 = 14 := by
  simp only [weight,table_exact checked6557,table_exact checked6859,table_exact checked7031]
  decide +kernel

/-- Physical unordered endpoint pairs occupied by the complete unpaid support. -/
theorem distinct_folded_56000002 :
    (foldedCredit 56000002 383 7483 {6557,6859,7031} (Finset.Icc 2 28000001)).card = 135 := by
  rw [folded_full_tile (by decide : 1 ≤ 383)]
  simp only [Finset.biUnion_insert,Finset.singleton_biUnion,
    table_exact checked6557,table_exact checked6859,table_exact checked7031]
  decide +kernel

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HistoricalPlacementWeights
