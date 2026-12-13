module

public import GpfTwoAxisSign
public import NewtonFactorialShell
public import Goldbach.Research.PairedContinuation.PhaseSixUniversalOmegaIndexAndWallisLiftBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open LimitsAndBounds.GPFownershipRules (gpfOf gpfOf_prime_and_dvd)
open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec)
open Goldbach.Research.PairedContinuation.PhaseSixUniversalOmegaIndexAndWallisLiftBridge
  (phaseSix_eDepthExec_eq_factorization)

@[expose] public section

/-- One upper radix tick at arbitrary precision k. -/
def exteriorTick (k p : ℕ) : ℕ := Nat.log 2 (p^k) + 1

def exteriorFullCharge (k x : ℕ) : ℕ :=
  ∑ p ∈ x.primeFactors, x.factorization p * exteriorTick k p

/-- The physical read retains every proper source with all its pulses. -/
def exteriorProperCharge (N k x : ℕ) : ℕ :=
  ∑ p ∈ sharpFrontierSources N x, eDepthExec x p * exteriorTick k p

theorem exterior_charge_covers {N k x : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ N) (hl : N*N < x) :
    exteriorTick k (N*N) ≤ exteriorFullCharge k x := by
  have hx := Nat.zero_lt_of_lt hl
  have h : x^k ≤ 2 ^ exteriorFullCharge k x := by
    unfold exteriorFullCharge
    rw [← Finset.prod_pow_eq_pow_sum]
    calc
      _ = (∏ p ∈ x.primeFactors, p ^ x.factorization p)^k :=
        congrArg (· ^ k) (Nat.prod_primeFactors_pow_factorization hx.ne')
      _ ≤ _ := by
        rw [← Finset.prod_pow]
        apply Finset.prod_le_prod
        intro p _
        rw [← pow_mul, mul_comm (x.factorization p) k, pow_mul,
          mul_comm (x.factorization p) (exteriorTick k p), pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two (p^k)).le _
  exact Nat.log_lt_of_lt_pow (by positivity : (N*N)^k ≠ 0)
    ((Nat.pow_lt_pow_left hl (Nat.ne_of_gt hk)).trans_le h)

theorem exterior_proper_support {N k x : ℕ} (hl : N*N < x) :
    exteriorProperCharge N k x =
      ∑ p ∈ x.primeFactors.filter (fun p => p ≤ N), x.factorization p * exteriorTick k p := by
  have hx := Nat.zero_lt_of_lt hl
  rw [exteriorProperCharge,sharpFrontierSources,← full_fold_proper_support hx hl.le]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [phaseSix_eDepthExec_eq_factorization hx
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]

theorem exterior_saturated_charge {N k x : ℕ} (hl : N*N < x) (hg : gpfOf x ≤ N)
    (hx : 2 ≤ x) :
    exteriorProperCharge N k x = exteriorFullCharge k x := by
  rw [exterior_proper_support hl,exteriorFullCharge,Finset.filter_true_of_mem]
  intro p hp
  obtain ⟨ha,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact (LimitsAndBounds.GPFownershipRules.mem_primeSupport_le_gpfOf
    ((LimitsAndBounds.GPFownershipRules.mem_primeSupportFinset_iff
      (by linarith : 1 ≤ x)).mpr ⟨ha,hd⟩)).trans hg

theorem exterior_product_switch {N u b : ℕ}
    (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N) : u ≤ N ↔ N < b := by
  constructor
  · intro h
    exact lt_of_not_ge fun he => hl.not_ge (Nat.mul_le_mul h he)
  · intro hb
    by_contra! hu
    nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt hu) (Nat.succ_le_of_lt hb)]

/-- The exact cofactor product supplies all proper valuations, even on
addresses with many repeated factors. -/
theorem exterior_transfer_charge {N k u b : ℕ} (hl : N*N < u*b)
    (hu : 2 ≤ u) (hN : u ≤ N) (hb : b.Prime) :
    exteriorProperCharge N k (u*b) = exteriorFullCharge k u := by
  have hu0 : 0 < u := by linarith
  have hlarge : N < b := lt_of_not_ge fun he => hl.not_ge (Nat.mul_le_mul hN he)
  have he : (u*b).primeFactors.filter (fun p => p ≤ N) = u.primeFactors := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,hd,_⟩,h⟩
      exact ⟨hp,(hp.dvd_mul.mp hd).resolve_right fun hpb =>
        (h.trans_lt hlarge).ne ((Nat.prime_dvd_prime_iff_eq hp hb).mp hpb),hu0.ne'⟩
    · rintro ⟨hp,hd,_⟩
      exact ⟨⟨hp,hd.trans (dvd_mul_right u b),mul_ne_zero hu0.ne' hb.ne_zero⟩,
        (Nat.le_of_dvd hu0 hd).trans hN⟩
  rw [exterior_proper_support hl,he,exteriorFullCharge]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
  have hnd : ¬ p ∣ b := fun h => ((Nat.le_of_dvd hu0 h2).trans hN |>.trans_lt hlarge).ne
    ((Nat.prime_dvd_prime_iff_eq h1 hb).mp h)
  rw [Nat.factorization_mul hu0.ne' hb.ne_zero,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
