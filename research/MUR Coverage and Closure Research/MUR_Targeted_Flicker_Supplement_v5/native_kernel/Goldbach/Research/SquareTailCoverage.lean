module

public import Goldbach.Research.FlickerFTDMTransmission

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.SquareTailCoverage

@[expose] public section

open OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime primorialUpTo prime_dvd_primorialUpTo_iff)

/-- A finite train of 2^k pulses at positions 0, d, 2d, ... . Each doubling appends
the same train at its full physical offset. -/
def pulseTrain (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let t := pulseTrain d k
    t ||| (t <<< (d*2^k))

theorem pulseTrain_bit {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (pulseTrain d k).testBit n = true ↔ d ∣ n ∧ n < d*2^k := by
  induction k generalizing n with
  | zero =>
    change (2^0 : ℕ).testBit n = true ↔ _
    rw [Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero _,hd⟩
    · rintro ⟨h,hn⟩
      by_contra he
      exact hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ne.symm he)) h)
  | succ k ih =>
    let w := d*2^k
    have hw : d ∣ w := dvd_mul_right _ _
    rw [pulseTrain, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih, ih]
    rw [show d*2^(k+1) = w+w by dsimp [w]; ring]
    change (d ∣ n ∧ n < w) ∨ (w ≤ n ∧ d ∣ n-w ∧ n-w < w) ↔ _
    by_cases h : w ≤ n
    · have he := Nat.sub_add_cancel h
      have hdif : d ∣ n-w ↔ d ∣ n := by
        conv_rhs => rw [← he]
        exact (Nat.dvd_add_left hw).symm
      rw [hdif]
      omega
    · omega

/-- Strike the d-ray only from d² onward so its seed survives. The quotient H/d
bounds the number of pulse positions needed on this interval. -/
def squareRay (H d : ℕ) : ℕ := pulseTrain d ((H/d).log2+1) <<< (d*d)

theorem squareRay_bit {H d n : ℕ} (hd : 0 < d) (hn : n ≤ H) :
    (squareRay H d).testBit n = true ↔ d*d ≤ n ∧ d ∣ n := by
  have hr : H < d * 2^((H/d).log2+1) := by
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_log2_self (n := H/d))
  simp only [squareRay,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,pulseTrain_bit hd]
  constructor
  · rintro ⟨h,hsub,_⟩
    exact ⟨h,Nat.sub_add_cancel h ▸ dvd_add hsub (dvd_mul_right d d)⟩
  · rintro ⟨h,hdiv⟩
    exact ⟨h,Nat.dvd_sub hdiv (dvd_mul_right d d),(Nat.sub_le _ _).trans_lt (hn.trans_lt hr)⟩

/-- Source enumeration uses the project's certified square-root evaluator. -/
def sources (H : ℕ) : List ℕ := (List.range (H+1)).filter isPrimeSqrtExec

theorem mem_sources {H p : ℕ} : p ∈ sources H ↔ p ≤ H ∧ p.Prime := by
  simp only [sources,List.mem_filter,List.mem_range,Nat.lt_succ_iff,isPrimeSqrtExec_eq_true_iff_prime]
  rfl

theorem sources_eq_generators (H : ℕ) : (sources H).toFinset = derivedGeneratorFinset H := by
  ext p
  simp only [List.mem_toFinset,mem_sources,mem_derivedGeneratorFinset_iff_prime]

/-- Union of the physical pulse masks for the given sources. -/
def joinRays (keys : List ℕ) (ray : ℕ → ℕ) : ℕ :=
  keys.foldr (fun p mask => ray p ||| mask) 0

theorem joinRays_bit (keys : List ℕ) (ray : ℕ → ℕ) (n : ℕ) :
    (joinRays keys ray).testBit n = true ↔ ∃ p ∈ keys, (ray p).testBit n = true := by
  induction keys with
  | nil => simp [joinRays]
  | cons p ps ih =>
    change (ray p ||| joinRays ps ray).testBit n = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

/-- Prime survivor mask on [0,H]. The two low bits mark zero and the unit before
all proper generated square-onset pulses are removed. -/
def primeMask (H : ℕ) : ℕ :=
  let window := 2^(H+1)-1
  let blocked := 3 ||| joinRays (sources H.sqrt) (squareRay H)
  window &&& (window ^^^ blocked)

theorem primeMask_bit (H n : ℕ) :
    (primeMask H).testBit n = true ↔ n ≤ H ∧ n.Prime := by
  have low : (3 : ℕ).testBit n = decide (n < 2) := Nat.testBit_two_pow_sub_one 2 n
  simp only [primeMask,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,low]
  by_cases hb : n ≤ H
  · have hw : n < H+1 := by omega
    by_cases h₂ : 2 ≤ n
    · have h₀ : ¬ n < 2 := by omega
      simp only [hw,h₀,hb,decide_true,decide_false,Bool.false_or,Bool.true_and,true_and]
      have hhit : (joinRays (sources H.sqrt) (squareRay H)).testBit n = true ↔ ¬ n.Prime := by
        rw [joinRays_bit]
        constructor
        · rintro ⟨p,hp,hit⟩ hprime
          obtain ⟨_,hpr⟩ := mem_sources.mp hp
          obtain ⟨hs,hd⟩ := (squareRay_bit hpr.pos hb).mp hit
          have he := (hprime.eq_one_or_self_of_dvd p hd).resolve_left hpr.ne_one
          nlinarith [hpr.two_le]
        · intro hc
          have hsq : n.minFac*n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hc
          have hp := Nat.minFac_prime (by omega : n ≠ 1)
          exact ⟨_,mem_sources.mpr ⟨Nat.le_sqrt.mpr (hsq.trans hb),hp⟩,
            (squareRay_bit hp.pos hb).mpr ⟨hsq,Nat.minFac_dvd n⟩⟩
      cases h : (joinRays (sources H.sqrt) (squareRay H)).testBit n <;> simp_all
    · have hn : ¬ n.Prime := fun hp => h₂ hp.two_le
      simp [hw,show n < 2 by omega,hn]
  · simp [hb,show ¬ n < H+1 by omega]

/-- Reading a bit of the square-tail mask agrees with reading the divisor peeled
from the signed FTDM transmission at the same physical coordinate. -/
theorem primeMask_bit_iff_unit_peeled {A j b H : ℕ} (hn : 2 ≤ A*j+b) (hH : A*j+b ≤ H) :
    (primeMask H).testBit (A*j+b) = true ↔ (FlickerFTDMTransmission.transmit A j b).peeledDivisor = 1 := by
  rw [primeMask_bit, and_iff_right hH, FlickerFTDMTransmission.unit_peeled_iff_prime hn]

open CofactorScreenMargin (screenedWindow passesOwnerScreen owner_margin_exact loss_empty_at_sqrt)
open OffsetTimingReciprocalWave (candidateCofactors hardMiddlePrimes)

/-- On the cube-screened mirrors, taking the lower Pven owners through sqrt(B)
makes the signed cofactor margin equal the actual prime-pair count. -/
theorem square_tail_margin_eq_pairs {E z L B : ℕ} (T : ℕ → Prop) [DecidablePred T]
    (h₂ : 2 ≤ L) (hL : L ≤ B) (hB : B ≤ E) (hcube : E < (z+1)^3) :
    let P := (screenedWindow E z L B T).filter Nat.Prime
    (P.card : ℤ) - (∑ d ∈ hardMiddlePrimes E z,
      (candidateCofactors E L B d (fun p => T p ∧ passesOwnerScreen B.sqrt p)).card : ℕ) =
      ((P.filter (fun p => Nat.Prime (E-p))).card : ℤ) := by
  simpa only [loss_empty_at_sqrt T h₂ (le_refl B.sqrt), Finset.card_empty, Nat.cast_zero, sub_zero]
    using owner_margin_exact T B.sqrt hL hB hcube

/-- At each prime source p ≤ K translate the prime square-tail mask by p.
A set bit is an actual sum. Multiple sources for the same target coalesce. -/
def pairMask (H K : ℕ) : ℕ :=
  let primes := primeMask H
  joinRays (sources K) (fun p => primes <<< p)

theorem pairMask_bit (H K E : ℕ) :
    (pairMask H K).testBit E = true ↔
      ∃ p q : ℕ, p ≤ K ∧ q ≤ H ∧ p.Prime ∧ q.Prime ∧ p+q=E := by
  rw [pairMask,joinRays_bit]
  simp only [mem_sources,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,primeMask_bit]
  constructor
  · rintro ⟨p,⟨hp, hpr⟩,he,hq,hqr⟩
    exact ⟨p,E-p,hp,hq,hpr,hqr,Nat.add_sub_of_le he⟩
  · rintro ⟨p,q,hp,hq,hpr,hqr,rfl⟩
    exact ⟨p,⟨hp,hpr⟩,by omega,by simpa using hq,by simpa using hqr⟩

/-- No fixed source cap can cover every target. At a multiple of its primorial
above twice the cap, every eligible source divides its own complement. -/
theorem pairMask_false_of_primorial_dvd {E H K : ℕ}
    (hprim : primorialUpTo K ∣ E) (hE : 2*K < E) : (pairMask H K).testBit E = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p,q,hp,_,hpPrime,hqPrime,rfl⟩ := (pairMask_bit H K E).mp h
  have hsum := dvd_trans ((prime_dvd_primorialUpTo_iff hpPrime).mpr hp) hprim
  have hpq := (Nat.dvd_add_right (dvd_refl p)).mp hsum
  have heq := (Nat.prime_dvd_prime_iff_eq hpPrime hqPrime).mp hpq
  omega

/-- Bit positions of precisely the even targets from 4 through H. -/
def requiredEvens (H : ℕ) : ℕ := (2^(H+1)-1) &&& (pulseTrain 2 ((H/2).log2+1) <<< 4)

theorem requiredEvens_bit (H E : ℕ) :
    (requiredEvens H).testBit E = true ↔ 4 ≤ E ∧ E ≤ H ∧ E % 2 = 0 := by
  simp only [requiredEvens,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,pulseTrain_bit (by decide : 0 < 2),Nat.dvd_iff_mod_eq_zero]
  have hcap := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp (Nat.lt_log2_self (n := H/2))
  omega

def coversThrough (H K : ℕ) : Bool :=
  let required := requiredEvens H
  (pairMask H K &&& required) == required

theorem witnesses_of_coverage {H K E : ℕ} (hc : coversThrough H K = true)
    (h₄ : 4 ≤ E) (hH : E ≤ H) (he : E % 2 = 0) :
    ∃ p q : ℕ, p ≤ K ∧ q ≤ H ∧ p.Prime ∧ q.Prime ∧ p+q=E := by
  have hm : pairMask H K &&& requiredEvens H = requiredEvens H := beq_iff_eq.mp hc
  have hb := congrArg (fun m : ℕ => m.testBit E) hm
  simp only [Nat.testBit_and,(requiredEvens_bit H E).mpr ⟨h₄,hH,he⟩,Bool.and_true] at hb
  exact (pairMask_bit H K E).mp hb

theorem goldbach_of_coverage {H K E : ℕ} (hc : coversThrough H K = true)
    (h₄ : 4 ≤ E) (hH : E ≤ H) (he : E % 2 = 0) : Nonempty (GoldbachPrimePair E) := by
  obtain ⟨p,q,_,_,hp,hq,hs⟩ := witnesses_of_coverage hc h₄ hH he
  rcases le_total p q with h | h
  · exact ⟨⟨p,q,hp,hq,h,hs⟩⟩
  · exact ⟨⟨q,p,hq,hp,h,(Nat.add_comm _ _).trans hs⟩⟩

theorem frameWinners_of_coverage {A H K E : ℕ} (hA : 0 < A) (hc : coversThrough H K = true)
    (h₄ : 4 ≤ E) (hH : E ≤ H) (he : E % 2 = 0) : (frameWinners A E).Nonempty :=
  (frameWinners_nonempty_iff_goldbach hA E).mpr (goldbach_of_coverage hc h₄ hH he)

section

set_option exponentiation.threshold 5000000
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Every even target in [4, 2^22] is covered using a prime summand at most 751. -/
theorem square_coverage_through_4194304 : coversThrough 4194304 751 = true := by
  decide +kernel

/-- The same source cap reduced by one misses this target in the certified range. -/
private theorem cap_750_misses : (pairMask 3807404 750).testBit 3807404 = false := by
  decide +kernel

end

theorem source_floor_at_3807404 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : p+q=3807404) :
    751 ≤ p := by
  by_contra! h
  have hit := (pairMask_bit 3807404 750 3807404).mpr
    ⟨p,q,by omega,by omega,hp,hq,hs⟩
  rw [cap_750_misses] at hit
  contradiction

theorem goldbach_through_4194304 {E : ℕ} (h₄ : 4 ≤ E) (hH : E ≤ 4194304)
    (he : E % 2 = 0) : Nonempty (GoldbachPrimePair E) :=
  goldbach_of_coverage square_coverage_through_4194304 h₄ hH he

open ExactFlickerGeneralizedGoldbachBinary

/-- The larger prefix plugs directly into the existing wave-activation capstone. -/
theorem binary_goldbach_from_activation_above_2097152 (h : MidpointWaveActivationAbove 2097152) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_from_wave_activation_and_ftdm_selector (A := 1) (W := 1) le_rfl Nat.one_pos _ h
  intro M h₂ hM
  exact goldbach_through_4194304 (by omega) (by omega) (by omega)

end
end ExactFlickerTheorem.Goldbach.Research.SquareTailCoverage
