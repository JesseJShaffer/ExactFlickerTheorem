import Goldbach.Research.ProofPathChecks.ProgressionTargetMoments

/-! Consecutive witnesses in the two centered prime windows of the rail-8 family.
Each offset is measured in odd slots from the first borrowed lower address. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.CenteredFamilyWitnesses

open Goldbach.Research.ProofPathChecks.PrimorialBisection (familyTarget)
open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments
  (centeredWidth centeredMargin centered_margin_iff_window_pair mem_primeWindow goldbach_of_centered_margin)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

def witnessWidth (t : ℕ) : ℕ := if t≤2 then 30030 else 510510

private def offsets : Array ℕ := #[
  50, 20, 350, 20, 50, 113, 23, 194, 89, 83, 14, 35, 29, 218, 98, 50,
  245, 29, 23, 125, 29, 23, 89, 50, 134, 98, 14, 14, 14, 14, 218, 23,
  350, 14, 593, 83, 113, 14, 134, 215, 20, 14, 278, 173, 554, 20, 89, 50,
  350, 224, 485, 98, 29, 230, 89, 50, 20, 14, 20, 239, 23, 50, 98, 20,
  89, 239, 29, 245, 350, 14, 35, 329, 464, 20, 23, 98, 173, 23, 29, 50,
  125, 20, 83, 98, 224, 89, 35, 14, 194, 113, 443, 20, 215, 98, 194, 23,
  35, 20, 329, 233, 218, 230, 98, 14, 230, 548, 89, 359, 134, 98, 128, 98,
  20, 413, 239, 23, 113, 350, 50, 125, 29, 23, 98, 23, 83, 134, 230, 35]

private def lowerAddress (t : ℕ) : ℕ :=
  let E := familyTarget t
  let X := centeredWidth (witnessWidth t) E
  X+(E-10*X)+1+2*offsets[t-1]?.getD 0

private def checkAt (i : ℕ) : Bool :=
  let t := i+1
  let E := familyTarget t
  let W := witnessWidth t
  let X := centeredWidth W E
  let a := lowerAddress t
  let g := E-a
  decide (0<W ∧ 200*W≤E ∧ X≤a ∧ a<2*X ∧ 8*X≤g ∧ g<9*X ∧ a+g=E ∧
    2≤a ∧ 2≤g ∧ a<70001^2 ∧ g<70001^2)

set_option maxRecDepth 8192 in
private theorem check_all : (List.range 128).all checkAt = true := by decide +kernel

private def pairProduct (i : ℕ) :=
  let t := i+1
  lowerAddress t * (familyTarget t - lowerAddress t)

private def endpointProduct := ((List.range 128).map pairProduct).prod

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem batch_coprime : Nat.Coprime (Nat.factorialBinarySplitting 70000) endpointProduct := by
  decide +kernel

/-- A single verified gcd permits the square-root least-factor test on every divisor in a batch. -/
theorem prime_of_batch_square_cut {n B N : ℕ} (hn : 2≤n) (hs : n<(B+1)^2)
    (hd : n ∣ N) (hc : Nat.Coprime (Nat.factorial B) N) : n.Prime := by
  by_contra h
  have hp := Nat.minFac_prime (by omega : n≠1)
  have hsq : n.minFac^2≤n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) h
  have hb : n.minFac≤B := by
    by_contra! hlarge
    have := Nat.pow_le_pow_left (show B+1≤n.minFac by omega) 2
    omega
  have hh := Nat.dvd_gcd (Nat.dvd_factorial hp.pos hb) ((Nat.minFac_dvd n).trans hd)
  rw [hc.gcd_eq_one] at hh
  exact hp.ne_one (Nat.dvd_one.mp hh)

/-- The strict one-sided moment certificate and a prime pair both hold on each of these indices. -/
theorem first_128_centered_margins {t : ℕ} (hlo : 1≤t) (hhi : t≤128) :
    centeredMargin (witnessWidth t) (familyTarget t) ∧ Nonempty (GoldbachPrimePair (familyTarget t)) := by
  have h := List.all_eq_true.mp check_all (t-1) (List.mem_range.mpr (by omega))
  simp only [checkAt, show t-1+1=t by omega, decide_eq_true_eq] at h
  obtain ⟨hW,hE,hal,hah,hgl,hgh,hs,ha2,hg2,haB,hgB⟩ := h
  have hd : pairProduct (t-1) ∣ endpointProduct :=
    List.dvd_prod (List.mem_map.mpr ⟨t-1,List.mem_range.mpr (by omega),rfl⟩)
  simp only [pairProduct,show t-1+1=t by omega] at hd
  have hbatch : Nat.Coprime (Nat.factorial 70000) endpointProduct := by
    rw [Nat.factorial_eq_factorialBinarySplitting]
    exact batch_coprime
  have hp := prime_of_batch_square_cut (B := 70000) ha2 haB ((dvd_mul_right _ _).trans hd) hbatch
  have hq := prime_of_batch_square_cut (B := 70000) hg2 hgB ((dvd_mul_left _ _).trans hd) hbatch
  have hm := (centered_margin_iff_window_pair hW hE).mpr
    ⟨(lowerAddress t, familyTarget t-lowerAddress t), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨mem_primeWindow.mpr ⟨hal,hah,hp⟩,
        mem_primeWindow.mpr ⟨hgl,hgh,hq⟩⟩,hs⟩⟩
  exact ⟨hm, goldbach_of_centered_margin hW hE hm⟩

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.CenteredFamilyWitnesses
