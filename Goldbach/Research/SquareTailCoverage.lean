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
      constructor
      · rintro (⟨_, hn⟩ | ⟨_, hd, _⟩)
        · exact absurd h hn.not_ge
        · refine ⟨hd, ?_⟩
          have hlt : n - w < w := by assumption
          have : n < w + w := by
            have := Nat.add_lt_add_left hlt w
            rwa [Nat.add_comm w (n - w), he] at this
          exact this
      · rintro ⟨hd, hn⟩
        exact Or.inr ⟨h, hd, by
          have := Nat.add_lt_add_right hn 0
          calc n - w < w + w - w := Nat.sub_lt_sub_right h hn
            _ = w := Nat.add_sub_cancel_left w w⟩
    · have hlt : n < w := lt_of_not_ge h
      constructor
      · rintro (⟨hd, _⟩ | ⟨hle, _⟩)
        · exact ⟨hd, lt_of_lt_of_le hlt (Nat.le_add_right w w)⟩
        · exact absurd hle h
      · rintro ⟨hd, _⟩
        exact Or.inl ⟨hd, hlt⟩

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
  have low := Nat.testBit_two_pow_sub_one 2 n; rw [show 2 ^ 2 - 1 = 3 by norm_num] at low
  simp only [primeMask,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,low]
  by_cases hb : n ≤ H
  · have hw : n < H+1 := Nat.lt_succ_of_le hb
    by_cases h₂ : 2 ≤ n
    · have h₀ : ¬ n < 2 := Nat.not_lt.mpr h₂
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
          have hn0 : 0 < n := Nat.lt_of_lt_of_le (by norm_num) h₂
          have hn1 : n ≠ 1 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by norm_num) h₂)
          have hsq : n.minFac*n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self hn0 hc
          have hp := Nat.minFac_prime hn1
          exact ⟨_,mem_sources.mpr ⟨Nat.le_sqrt.mpr (hsq.trans hb),hp⟩,
            (squareRay_bit hp.pos hb).mpr ⟨hsq,Nat.minFac_dvd n⟩⟩
      cases h : (joinRays (sources H.sqrt) (squareRay H)).testBit n <;> simp_all
    · have hn : ¬ n.Prime := fun hp => h₂ hp.two_le
      simp [hw, lt_of_not_ge h₂, hn]
  · simp [hb, show ¬ n < H+1 from Nat.not_lt.mpr (Nat.succ_le_of_lt (lt_of_not_ge hb))]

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
    exact ⟨p,⟨hp,hpr⟩,Nat.le_add_right p q,by simpa using hq,by simpa using hqr⟩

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
  linarith

/-- Bit positions of precisely the even targets from 4 through H. -/
def requiredEvens (H : ℕ) : ℕ := (2^(H+1)-1) &&& (pulseTrain 2 ((H/2).log2+1) <<< 4)

theorem requiredEvens_bit (H E : ℕ) :
    (requiredEvens H).testBit E = true ↔ 4 ≤ E ∧ E ≤ H ∧ E % 2 = 0 := by
  simp only [requiredEvens,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,pulseTrain_bit (by norm_num : 0 < 2),Nat.dvd_iff_mod_eq_zero]
  have hcap := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mp (Nat.lt_log2_self (n := H/2))
  constructor
  · rintro ⟨hlt, h4, hmod, _⟩
    have hE : E ≤ H := Nat.lt_succ_iff.mp hlt
    have hmodE : E % 2 = 0 := by
      have hm := Nat.sub_add_cancel h4
      have := Nat.add_mod (E - 4) 4 2
      rw [hm, hmod] at this
      norm_num at this
      exact this
    exact ⟨h4, hE, hmodE⟩
  · rintro ⟨h4, hE, hmodE⟩
    have hmod : (E - 4) % 2 = 0 := by
      have hm := Nat.sub_add_cancel h4
      have := Nat.add_mod (E - 4) 4 2
      rw [hm, hmodE] at this
      norm_num at this
      exact this.symm
    have hcap' : H < 2 * 2 ^ ((H / 2).log2 + 1) := by linarith [hcap]
    exact ⟨Nat.lt_succ_of_le hE, h4, hmod, Nat.lt_of_le_of_lt (Nat.sub_le E 4) (lt_of_le_of_lt hE hcap')⟩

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

private def joinList (ray : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => ray p ||| joinList ray ps

private theorem joinList_bit (ray : ℕ → ℕ) (ks : List ℕ) (n : ℕ) :
    (joinList ray ks).testBit n = true ↔ ∃ p ∈ ks, (ray p).testBit n = true := by
  induction ks with
  | nil => simp [joinList]
  | cons p ps ih =>
    simp only [joinList, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]

private def joinChunks (ray : ℕ → ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | c :: cs => joinList ray c ||| joinChunks ray cs

private theorem joinChunks_bit (ray : ℕ → ℕ) (cs : List (List ℕ)) (n : ℕ) :
    (joinChunks ray cs).testBit n = true ↔ ∃ c ∈ cs, ∃ p ∈ c, (ray p).testBit n = true := by
  induction cs with
  | nil => simp [joinChunks]
  | cons c cs ih =>
    simp only [joinChunks, Nat.testBit_or, Bool.or_eq_true, joinList_bit, ih, List.mem_cons,
      exists_eq_or_imp]

private def allTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | d + 1, s => allTree f d s && allTree f d (s + 2 ^ d)

private theorem allTree_sound (f : ℕ → Bool) :
    ∀ d s i : ℕ, allTree f d s = true → s ≤ i → i < s + 2 ^ d → f i = true
  | 0, s, i, h, hlo, hhi => by
    have : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rwa [this]
  | d + 1, s, i, h, hlo, hhi => by
    simp only [allTree, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with hlt | hge
    · exact allTree_sound f d s i h.1 hlo hlt
    · exact allTree_sound f d (s + 2 ^ d) i h.2 hge (by rw [pow_succ] at hhi; linarith)

private def pb2 : List ℕ := [2]
private def pb1 : List ℕ := [97, 193, 257, 353, 449, 577, 641, 673, 769, 929, 1153, 1217, 1249, 1409, 1601, 1697, 1889, 2017]
private def pb3 : List ℕ := [3, 67, 131, 163, 227, 419, 547, 643, 739, 1091, 1123, 1187, 1283, 1571, 1667, 1699, 1987]
private def pb5 : List ℕ := [5, 37, 101, 197, 229, 293, 389, 421, 613, 677, 709, 773, 997, 1061, 1093, 1381, 1637, 1669, 1733, 1861]
private def pb7 : List ℕ := [7, 71, 103, 167, 199, 263, 359, 487, 647, 743, 839, 967, 1031, 1063, 1223, 1319, 1447, 1511, 1543, 1607, 1831]
private def pb9 : List ℕ := [41, 73, 137, 233, 457, 521, 617, 809, 937, 1033, 1097, 1129, 1193, 1289, 1321, 1481, 1609, 1801, 1993]
private def pb11 : List ℕ := [11, 43, 107, 139, 331, 491, 523, 587, 619, 683, 811, 907, 971, 1163, 1259, 1291, 1451, 1483, 1579, 1867, 1931, 2027]
private def pb13 : List ℕ := [13, 109, 173, 269, 397, 461, 557, 653, 877, 941, 1069, 1229, 1453, 1549, 1613, 1709, 1741, 1901, 1933, 1997, 2029]
private def pb15 : List ℕ := [47, 79, 239, 271, 367, 431, 463, 719, 751, 911, 1039, 1103, 1231, 1327, 1423, 1487, 1583, 1871, 1999]
private def pb17 : List ℕ := [17, 113, 241, 337, 401, 433, 593, 881, 977, 1009, 1201, 1297, 1361, 1489, 1553, 1777, 1873]
private def pb19 : List ℕ := [19, 83, 179, 211, 307, 467, 499, 563, 659, 691, 787, 883, 947, 1171, 1427, 1459, 1523, 1619, 1747, 1811, 1907, 2003]
private def pb21 : List ℕ := [53, 149, 181, 277, 373, 661, 757, 821, 853, 1013, 1109, 1237, 1301, 1429, 1493, 1621, 1877, 1973]
private def pb23 : List ℕ := [23, 151, 311, 439, 503, 599, 631, 727, 823, 887, 919, 983, 1303, 1367, 1399, 1559, 1783, 1847, 1879, 2039]
private def pb25 : List ℕ := [89, 281, 313, 409, 569, 601, 761, 857, 953, 1049, 1433, 1657, 1721, 1753, 1913]
private def pb27 : List ℕ := [59, 251, 283, 347, 379, 443, 571, 827, 859, 1019, 1051, 1307, 1499, 1531, 1627, 1723, 1787, 1979, 2011]
private def pb29 : List ℕ := [29, 61, 157, 317, 349, 509, 541, 701, 733, 797, 829, 1021, 1117, 1181, 1213, 1277, 1373, 1597, 1693, 1789, 1949]
private def pb31 : List ℕ := [31, 127, 191, 223, 383, 479, 607, 863, 991, 1087, 1151, 1279, 1439, 1471, 1567, 1663, 1759, 1823, 1951]

private def bucket32 (p : ℕ) : List ℕ :=
  match p % 32 with
  | 2 => pb2 | 1 => pb1 | 3 => pb3 | 5 => pb5 | 7 => pb7 | 9 => pb9
  | 11 => pb11 | 13 => pb13 | 15 => pb15 | 17 => pb17 | 19 => pb19 | 21 => pb21
  | 23 => pb23 | 25 => pb25 | 27 => pb27 | 29 => pb29 | 31 => pb31
  | _ => []

private def allBuckets32 : List (List ℕ) :=
  [pb2, pb1, pb3, pb5, pb7, pb9, pb11, pb13, pb15, pb17, pb19, pb21, pb23, pb25, pb27, pb29, pb31]

private theorem bucket32_mem_allBuckets (p : ℕ) {q : ℕ} (hq : q ∈ bucket32 p) :
    ∃ c ∈ allBuckets32, q ∈ c := by
  unfold bucket32 at hq
  split at hq
  · exact ⟨pb2, by simp [allBuckets32], hq⟩
  · exact ⟨pb1, by simp [allBuckets32], hq⟩
  · exact ⟨pb3, by simp [allBuckets32], hq⟩
  · exact ⟨pb5, by simp [allBuckets32], hq⟩
  · exact ⟨pb7, by simp [allBuckets32], hq⟩
  · exact ⟨pb9, by simp [allBuckets32], hq⟩
  · exact ⟨pb11, by simp [allBuckets32], hq⟩
  · exact ⟨pb13, by simp [allBuckets32], hq⟩
  · exact ⟨pb15, by simp [allBuckets32], hq⟩
  · exact ⟨pb17, by simp [allBuckets32], hq⟩
  · exact ⟨pb19, by simp [allBuckets32], hq⟩
  · exact ⟨pb21, by simp [allBuckets32], hq⟩
  · exact ⟨pb23, by simp [allBuckets32], hq⟩
  · exact ⟨pb25, by simp [allBuckets32], hq⟩
  · exact ⟨pb27, by simp [allBuckets32], hq⟩
  · exact ⟨pb29, by simp [allBuckets32], hq⟩
  · exact ⟨pb31, by simp [allBuckets32], hq⟩
  · simp at hq

private theorem allBuckets32_prime_chk :
    allBuckets32.all (fun c => c.all isPrimeSqrtExec) = true := rfl

private theorem allBuckets32_prime : ∀ c ∈ allBuckets32, ∀ p ∈ c, p.Prime := by
  intro c hc p hp
  have h1 := List.all_eq_true.mp allBuckets32_prime_chk c hc
  exact (isPrimeSqrtExec_eq_true_iff_prime p).mp (List.all_eq_true.mp h1 p hp)

private def chkP2048 (i : ℕ) : Bool :=
  !Nat.blt i 2049 || !isPrimeSqrtExec i || (bucket32 i).contains i

private theorem cp2048_0 : allTree chkP2048 8 0 = true := rfl
private theorem cp2048_1 : allTree chkP2048 8 256 = true := rfl
private theorem cp2048_2 : allTree chkP2048 8 512 = true := rfl
private theorem cp2048_3 : allTree chkP2048 8 768 = true := rfl
private theorem cp2048_4 : allTree chkP2048 8 1024 = true := rfl
private theorem cp2048_5 : allTree chkP2048 8 1280 = true := rfl
private theorem cp2048_6 : allTree chkP2048 8 1536 = true := rfl
private theorem cp2048_7 : allTree chkP2048 8 1792 = true := rfl

private theorem primes2048_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 2048) :
    ∃ c ∈ allBuckets32, p ∈ c := by
  have hc : chkP2048 p = true := by
    rcases lt_or_ge p 1024 with hlt4 | hge4
    · rcases lt_or_ge p 512 with hlt2 | hge2
      · rcases lt_or_ge p 256 with hlt1 | hge1
        · exact allTree_sound chkP2048 8 0 p cp2048_0 (Nat.zero_le p) hlt1
        · exact allTree_sound chkP2048 8 256 p cp2048_1 hge1 hlt2
      · rcases lt_or_ge p 768 with hlt3 | hge3
        · exact allTree_sound chkP2048 8 512 p cp2048_2 hge2 hlt3
        · exact allTree_sound chkP2048 8 768 p cp2048_3 hge3 hlt4
    · rcases lt_or_ge p 1536 with hlt6 | hge6
      · rcases lt_or_ge p 1280 with hlt5 | hge5
        · exact allTree_sound chkP2048 8 1024 p cp2048_4 hge4 hlt5
        · exact allTree_sound chkP2048 8 1280 p cp2048_5 hge5 hlt6
      · rcases lt_or_ge p 1792 with hlt7 | hge7
        · exact allTree_sound chkP2048 8 1536 p cp2048_6 hge6 hlt7
        · have hne : p ≠ 2048 := fun he => by subst he; norm_num at hp
          exact allTree_sound chkP2048 8 1792 p cp2048_7 hge7 (lt_of_le_of_ne hle hne)
  simp only [chkP2048, Bool.or_eq_true, Bool.not_eq_true'] at hc
  have hblt : Nat.blt p 2049 = true := Nat.blt_eq.mpr (Nat.lt_succ_of_le hle)
  have his : isPrimeSqrtExec p = true := (isPrimeSqrtExec_eq_true_iff_prime p).mpr hp
  rcases hc with (hc | hc) | hc
  · rw [hblt] at hc; exact Bool.noConfusion hc
  · rw [his] at hc; exact Bool.noConfusion hc
  · exact bucket32_mem_allBuckets p (List.contains_iff_mem.mp hc)

private def segRay (lo width d : ℕ) : ℕ :=
  let m := max lo (d * d)
  if m < lo + width then
    pulseTrain d ((width / d).log2 + 1) <<< (m - lo + (d - m % d) % d)
  else 0

private theorem segRay_phase_first {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (d - m % d) % d < d ∧ d ∣ m + (d - m % d) % d := by
  have hr := Nat.mod_lt m hd
  refine ⟨Nat.mod_lt _ hd, ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases hz : m % d = 0
  · simp [hz]
  · have hh : d - m % d < d := Nat.sub_lt hd (Nat.pos_of_ne_zero hz)
    simp [Nat.mod_eq_of_lt hh, Nat.add_sub_of_le hr.le]

private theorem segRay_phase_repeat {d : ℕ} (hd : 0 < d) (m i : ℕ) :
    (d - m % d) % d ≤ i ∧ d ∣ i - (d - m % d) % d ↔ d ∣ m + i := by
  obtain ⟨_, hfirst⟩ := segRay_phase_first hd m
  let ph := (d - m % d) % d
  constructor
  · rintro ⟨h, hh⟩
    have heq : m + ph + (i - ph) = m + i := by
      rw [Nat.add_assoc, Nat.add_sub_cancel' h]
    exact heq ▸ dvd_add hfirst hh
  · intro h
    have hle : ph ≤ i := by
      by_contra! hbad
      have hh := Nat.dvd_sub hfirst h
      rw [Nat.add_sub_add_left] at hh
      have hpos : 0 < ph - i := Nat.sub_pos_of_lt hbad
      have hle_d := Nat.le_of_dvd hpos hh
      have hlt_d := (segRay_phase_first hd m).1
      have hsub_le : ph - i ≤ ph := Nat.sub_le ph i
      have : d < d := lt_of_le_of_lt (le_trans hle_d hsub_le) hlt_d
      exact lt_irrefl d this
    exact ⟨hle, by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h hfirst⟩

private theorem segRay_bit {lo width d i : ℕ} (hd : 0 < d) (hi : i < width) :
    (segRay lo width d).testBit i = true ↔ d * d ≤ lo + i ∧ d ∣ lo + i := by
  let m := max lo (d * d)
  by_cases hlt : m < lo + width
  · change (if m < lo + width then
      pulseTrain d ((width / d).log2 + 1) <<< (m - lo + (d - m % d) % d) else 0).testBit i = true ↔ _
    simp only [hlt, ↓reduceIte]
    have hm : lo ≤ m := le_max_left _ _
    have hs : d * d ≤ m := le_max_right _ _
    have hbound : width < d * 2 ^ ((width / d).log2 + 1) := by
      simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_log2_self (n := width / d))
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, pulseTrain_bit hd]
    change (m - lo + (d - m % d) % d ≤ i ∧ d ∣ i - (m - lo + (d - m % d) % d) ∧ _) ↔ _
    constructor
    · rintro ⟨hstart, hdiv, _⟩
      have hmlo : m - lo ≤ i := le_trans (Nat.le_add_right _ _) hstart
      have hg : m + (i - (m - lo)) = lo + i := by
        calc m + (i - (m - lo)) = (lo + (m - lo)) + (i - (m - lo)) := by rw [Nat.add_sub_cancel' hm]
          _ = lo + ((m - lo) + (i - (m - lo))) := Nat.add_assoc _ _ _
          _ = lo + i := by rw [Nat.add_sub_cancel' hmlo]
      rw [← hg]
      have hle1 : d * d ≤ m + (i - (m - lo)) := le_trans hs (Nat.le_add_right _ _)
      have hph : (d - m % d) % d ≤ i - (m - lo) := Nat.le_sub_of_add_le' hstart
      have hdvd : d ∣ (i - (m - lo)) - (d - m % d) % d := by
        rwa [Nat.sub_sub]
      exact ⟨hle1, (segRay_phase_repeat hd m (i - (m - lo))).mp ⟨hph, hdvd⟩⟩
    · rintro ⟨hlo, hdiv⟩
      have hmle : m ≤ lo + i := max_le (Nat.le_add_right lo i) hlo
      have hmlo : m - lo ≤ i := Nat.sub_le_of_le_add ((Nat.add_comm lo i) ▸ hmle)
      have he : m + (i - (m - lo)) = lo + i := by
        calc m + (i - (m - lo)) = (lo + (m - lo)) + (i - (m - lo)) := by rw [Nat.add_sub_cancel' hm]
          _ = lo + ((m - lo) + (i - (m - lo))) := Nat.add_assoc _ _ _
          _ = lo + i := by rw [Nat.add_sub_cancel' hmlo]
      rw [← he] at hdiv
      obtain ⟨hph, hh⟩ := (segRay_phase_repeat hd m (i - (m - lo))).mpr hdiv
      have hstart : m - lo + (d - m % d) % d ≤ i :=
        Nat.add_comm (m - lo) ((d - m % d) % d) ▸ Nat.add_le_of_le_sub hmlo hph
      refine ⟨hstart, ?_, ?_⟩
      · rwa [Nat.sub_sub] at hh
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans hi hbound)
  · change (if m < lo + width then
      pulseTrain d ((width / d).log2 + 1) <<< (m - lo + (d - m % d) % d) else 0).testBit i = true ↔ _
    simp only [hlt, ↓reduceIte, Nat.zero_testBit]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hdd
    have hge : lo + width ≤ m := le_of_not_gt hlt
    dsimp [m] at hge
    rcases max_choice lo (d * d) with hm | hm
    · rw [hm] at hge
      have : lo + width ≤ lo + i := le_trans hge (Nat.le_add_right lo i)
      exact absurd (Nat.add_lt_add_left hi lo) (not_lt_of_ge this)
    · rw [hm] at hge
      have h1 : lo + width ≤ d * d := hge
      have h2 : lo + i < lo + width := Nat.add_lt_add_left hi lo
      exact absurd hdd (not_le_of_gt (lt_of_lt_of_le h2 h1))

private def segPrimeFast (lo width : ℕ) : ℕ :=
  let window := (1 <<< width) - 1
  let hits := (3 >>> lo) ||| joinChunks (segRay lo width) allBuckets32
  window &&& (window ^^^ hits)

private theorem segPrimeFast_bit {lo width i : ℕ} (hbound : lo + width - 1 < 2049 ^ 2) :
    (segPrimeFast lo width).testBit i = true ↔ i < width ∧ (lo + i).Prime := by
  have hpow : (1 : ℕ) <<< width = 2 ^ width := Nat.one_shiftLeft width
  rw [segPrimeFast, hpow, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one 2, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < width
  · by_cases hn : 2 ≤ lo + i
    · have hproper : (joinChunks (segRay lo width) allBuckets32).testBit i = true ↔
          ¬(lo + i).Prime := by
        rw [joinChunks_bit]
        constructor
        · rintro ⟨c, hc, p, hp, hh⟩ hpr
          have pp := allBuckets32_prime c hc p hp
          obtain ⟨hs, hd⟩ := (segRay_bit pp.pos hi).mp hh
          have he := (Nat.prime_dvd_prime_iff_eq pp hpr).mp hd
          have hlt : p < p * p := by nlinarith [pp.two_le]
          linarith
        · intro hc
          let n := lo + i
          have hn2 : n ≠ 1 := by dsimp [n]; linarith
          let p := n.minFac
          have hp : p.Prime := Nat.minFac_prime hn2
          have hn0 : 0 < n := by dsimp [n]; linarith
          have hs : p * p ≤ n := by simpa only [p, sq] using Nat.minFac_sq_le_self hn0 hc
          have hn_le : n ≤ lo + width - 1 := by
            have h1 : lo + i + 1 ≤ lo + width := Nat.add_le_add_left hi lo
            exact Nat.le_sub_of_add_le h1
          have hsq_lt : p * p < 2049 ^ 2 := lt_of_le_of_lt (le_trans hs hn_le) hbound
          have hp_lt : p < 2049 := by
            by_contra hge
            have h2049 : 2049 ≤ p := le_of_not_gt hge
            have hmul := Nat.mul_le_mul h2049 h2049
            linarith [show 2049 ^ 2 = 2049 * 2049 from by ring]
          obtain ⟨c, hcB, hpc⟩ := primes2048_complete hp (Nat.lt_succ_iff.mp hp_lt)
          exact ⟨c, hcB, p, hpc, (segRay_bit hp.pos hi).mpr ⟨hs, Nat.minFac_dvd n⟩⟩
      have hnotlt : ¬lo + i < 2 := by linarith
      simp [hi, hnotlt, Bool.eq_false_iff, hproper]
    · have hp : ¬(lo + i).Prime := fun h => hn h.two_le
      have hlt2 : lo + i < 2 := lt_of_not_ge hn
      simp [hi, hlt2, hp]
  · simp [hi]

private def primes751 : List (List ℕ) :=
  [[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131],
   [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311],
   [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503],
   [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719],
   [727, 733, 739, 743, 751]]

private theorem primes751_chk :
    primes751.all (fun c => c.all (fun p => Nat.ble p 751 && isPrimeSqrtExec p)) = true := rfl

private def evenBitsFast (width : ℕ) : ℕ :=
  ((1 <<< width) - 1) &&& pulseTrain 2 (width.log2 + 1)

private theorem evenBitsFast_bit {width i : ℕ} (hi : i < width) (he : 2 ∣ i) :
    (evenBitsFast width).testBit i = true := by
  have hpow : (1 : ℕ) <<< width = 2 ^ width := Nat.one_shiftLeft width
  rw [evenBitsFast, hpow, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    pulseTrain_bit (by norm_num : 0 < 2)]
  have hh := Nat.lt_log2_self (n := width)
  exact ⟨decide_eq_true hi, he, lt_trans hi (lt_of_lt_of_le hh (Nat.le_mul_of_pos_left _ (by norm_num)))⟩

private def evenBits0 (w : ℕ) : ℕ :=
  ((1 <<< w) - 1) &&& (pulseTrain 2 18 <<< 4)

private theorem evenBits0_bit (w : ℕ) {E : ℕ} (h4 : 4 ≤ E) (hhi : E < w) (he : E % 2 = 0)
    (hw : w ≤ 524292) : (evenBits0 w).testBit E = true := by
  have hpow : (1 : ℕ) <<< w = 2 ^ w := Nat.one_shiftLeft w
  rw [evenBits0, hpow, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    pulseTrain_bit (by norm_num : 0 < 2), Nat.dvd_iff_mod_eq_zero]
  have hm := Nat.sub_add_cancel h4
  have hmod : (E - 4) % 2 = 0 := by
    have := Nat.add_mod (E - 4) 4 2
    rw [hm, he] at this; norm_num at this; exact this.symm
  refine ⟨hhi, h4, hmod, ?_⟩
  have h218 : 2 * 2 ^ 18 = 524288 := by norm_num
  have hlt : E - 4 < 524288 := by linarith
  linarith

private def pairChunk0 : ℕ :=
  let raw := segPrimeFast 0 262144
  joinChunks (fun p => raw <<< p) primes751

private def pairChunk (lo width : ℕ) : ℕ :=
  let raw := segPrimeFast (lo - 752) (width + 752)
  joinChunks (fun p => raw >>> (752 - p)) primes751

private theorem chunk0_sound {E : ℕ} (h4 : 4 ≤ E) (hhi : E < 262144) (he : E % 2 = 0)
    (hchk : ((pairChunk0 &&& evenBits0 262144) == evenBits0 262144) = true) :
    ∃ p q : ℕ, p ≤ 751 ∧ q ≤ 4194304 ∧ p.Prime ∧ q.Prime ∧ p + q = E := by
  have eq := congrArg (fun u : ℕ => u.testBit E) (beq_iff_eq.mp hchk)
  change (pairChunk0 &&& evenBits0 262144).testBit E = (evenBits0 262144).testBit E at eq
  rw [Nat.testBit_and, evenBits0_bit 262144 h4 hhi he (by norm_num), Bool.and_true] at eq
  rw [pairChunk0, joinChunks_bit] at eq
  obtain ⟨c, hc, p, hp, hit⟩ := eq
  have hcp := List.all_eq_true.mp (List.all_eq_true.mp primes751_chk c hc) p hp
  simp only [Bool.and_eq_true, Nat.ble_eq, isPrimeSqrtExec_eq_true_iff_prime] at hcp
  obtain ⟨hp751, hpr⟩ := hcp
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    segPrimeFast_bit (by norm_num)] at hit
  obtain ⟨hpE, _, hqr⟩ := hit
  rw [Nat.zero_add] at hqr
  exact ⟨p, E - p, hp751, le_trans (Nat.sub_le E p) (by linarith), hpr, hqr, Nat.add_sub_cancel' hpE⟩

private theorem chunk_sound {lo w E : ℕ} (h752 : 752 ≤ lo) (hlo_even : lo % 2 = 0)
    (hbound : (lo - 752) + (w + 752) - 1 < 2049 ^ 2)
    (hlo : lo ≤ E) (hhi : E < lo + w) (he : E % 2 = 0) (hE4 : E ≤ 4194304)
    (hchk : ((pairChunk lo w &&& evenBitsFast w) == evenBitsFast w) = true) :
    ∃ p q : ℕ, p ≤ 751 ∧ q ≤ 4194304 ∧ p.Prime ∧ q.Prime ∧ p + q = E := by
  let i := E - lo
  have hE : lo + i = E := Nat.add_sub_cancel' hlo
  have hi : i < w := Nat.sub_lt_left_of_lt_add hlo hhi
  have hei : 2 ∣ i := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hm := Nat.add_mod lo i 2
    rw [hE, he, hlo_even] at hm
    norm_num at hm
    exact hm.symm
  have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp hchk)
  change (pairChunk lo w &&& evenBitsFast w).testBit i = (evenBitsFast w).testBit i at eq
  rw [Nat.testBit_and, evenBitsFast_bit hi hei, Bool.and_true] at eq
  rw [pairChunk, joinChunks_bit] at eq
  obtain ⟨c, hc, p, hp, hit⟩ := eq
  have hcp := List.all_eq_true.mp (List.all_eq_true.mp primes751_chk c hc) p hp
  simp only [Bool.and_eq_true, Nat.ble_eq, isPrimeSqrtExec_eq_true_iff_prime] at hcp
  obtain ⟨hp751, hpr⟩ := hcp
  rw [Nat.testBit_shiftRight, segPrimeFast_bit hbound] at hit
  obtain ⟨_, hqr⟩ := hit
  have hp752 : p ≤ 752 := le_trans hp751 (by norm_num)
  have hp_le_lo : p ≤ lo := le_trans hp752 h752
  have hp_le_E : p ≤ E := le_trans hp_le_lo hlo
  have hsub : lo - 752 + (752 - p + i) = E - p := by
    calc lo - 752 + (752 - p + i)
        = (lo - 752 + (752 - p)) + i := (Nat.add_assoc _ _ _).symm
      _ = (lo - 752 + 752 - p) + i := by
          rw [Nat.add_sub_assoc hp752 (lo - 752)]
      _ = (lo - p) + i := by rw [Nat.sub_add_cancel h752]
      _ = (lo + i) - p := (Nat.sub_add_comm hp_le_lo).symm
      _ = E - p := by rw [hE]
  rw [hsub] at hqr
  exact ⟨p, E - p, hp751, le_trans (Nat.sub_le E p) hE4, hpr, hqr, Nat.add_sub_cancel' hp_le_E⟩

private theorem chk_0 : ((pairChunk0 &&& evenBits0 262144) == evenBits0 262144) = true := rfl
private theorem chk_1 : ((pairChunk 262144 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_2 : ((pairChunk 524288 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_3 : ((pairChunk 786432 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_4 : ((pairChunk 1048576 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_5 : ((pairChunk 1310720 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_6 : ((pairChunk 1572864 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_7 : ((pairChunk 1835008 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_8 : ((pairChunk 2097152 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_9 : ((pairChunk 2359296 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_10 : ((pairChunk 2621440 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_11 : ((pairChunk 2883584 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_12 : ((pairChunk 3145728 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_13 : ((pairChunk 3407872 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_14 : ((pairChunk 3670016 262144 &&& evenBitsFast 262144) == evenBitsFast 262144) = true := rfl
private theorem chk_15 : ((pairChunk 3932160 262146 &&& evenBitsFast 262146) == evenBitsFast 262146) = true := rfl

private theorem covered_through_4194304 {E : ℕ} (h4 : 4 ≤ E) (hH : E ≤ 4194304) (he : E % 2 = 0) :
    ∃ p q : ℕ, p ≤ 751 ∧ q ≤ 4194304 ∧ p.Prime ∧ q.Prime ∧ p + q = E := by
  rcases lt_or_ge E 2097152 with hlt8 | hge8
  · rcases lt_or_ge E 1048576 with hlt4 | hge4
    · rcases lt_or_ge E 524288 with hlt2 | hge2
      · rcases lt_or_ge E 262144 with hlt1 | hge1
        · exact chunk0_sound h4 hlt1 he chk_0
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge1 hlt2 he hH chk_1
      · rcases lt_or_ge E 786432 with hlt3 | hge3
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge2 hlt3 he hH chk_2
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge3 hlt4 he hH chk_3
    · rcases lt_or_ge E 1572864 with hlt6 | hge6
      · rcases lt_or_ge E 1310720 with hlt5 | hge5
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge4 hlt5 he hH chk_4
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge5 hlt6 he hH chk_5
      · rcases lt_or_ge E 1835008 with hlt7 | hge7
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge6 hlt7 he hH chk_6
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge7 hlt8 he hH chk_7
  · rcases lt_or_ge E 3145728 with hlt12 | hge12
    · rcases lt_or_ge E 2621440 with hlt10 | hge10
      · rcases lt_or_ge E 2359296 with hlt9 | hge9
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge8 hlt9 he hH chk_8
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge9 hlt10 he hH chk_9
      · rcases lt_or_ge E 2883584 with hlt11 | hge11
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge10 hlt11 he hH chk_10
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge11 hlt12 he hH chk_11
    · rcases lt_or_ge E 3670016 with hlt14 | hge14
      · rcases lt_or_ge E 3407872 with hlt13 | hge13
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge12 hlt13 he hH chk_12
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge13 hlt14 he hH chk_13
      · rcases lt_or_ge E 3932160 with hlt15 | hge15
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge14 hlt15 he hH chk_14
        · exact chunk_sound (by norm_num) (by norm_num) (by norm_num) hge15 (lt_of_le_of_lt hH (by norm_num)) he hH chk_15

/-- Every even target in [4, 2^22] is covered using a prime summand at most 751. -/
theorem square_coverage_through_4194304 : coversThrough 4194304 751 = true := by
  unfold coversThrough
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro E
  rw [Nat.testBit_and]
  cases hreq : (requiredEvens 4194304).testBit E
  · simp
  · rw [Bool.and_true]
    obtain ⟨h4, hH, he⟩ := (requiredEvens_bit 4194304 E).mp hreq
    exact (pairMask_bit 4194304 751 E).mpr (covered_through_4194304 h4 hH he)

private def mb2 : List (ℕ × ℕ) := [(2, 2)]
private def mb1 : List (ℕ × ℕ) := [(97, 7), (193, 59), (257, 3), (353, 3), (449, 3), (577, 17), (641, 3), (673, 73)]
private def mb3 : List (ℕ × ℕ) := [(3, 13), (67, 17), (131, 3), (163, 349), (227, 3), (419, 3), (547, 59), (643, 7), (739, 5)]
private def mb5 : List (ℕ × ℕ) := [(5, 3), (37, 137), (101, 3), (197, 3), (229, 5), (293, 3), (389, 3), (421, 23), (613, 101), (677, 3), (709, 5)]
private def mb7 : List (ℕ × ℕ) := [(7, 11), (71, 3), (103, 41), (167, 3), (199, 5), (263, 3), (359, 3), (487, 29), (647, 3), (743, 3)]
private def mb9 : List (ℕ × ℕ) := [(41, 3), (73, 11), (137, 3), (233, 3), (457, 521), (521, 3), (617, 3)]
private def mb11 : List (ℕ × ℕ) := [(11, 3), (43, 53), (107, 3), (139, 5), (331, 211), (491, 3), (523, 13), (587, 3), (619, 5), (683, 3)]
private def mb13 : List (ℕ × ℕ) := [(13, 7), (109, 5), (173, 3), (269, 3), (397, 67), (461, 3), (557, 3), (653, 3)]
private def mb15 : List (ℕ × ℕ) := [(47, 3), (79, 5), (239, 3), (271, 11), (367, 13), (431, 3), (463, 257), (719, 3)]
private def mb17 : List (ℕ × ℕ) := [(17, 3), (113, 3), (241, 19), (337, 11), (401, 3), (433, 7), (593, 3)]
private def mb19 : List (ℕ × ℕ) := [(19, 5), (83, 3), (179, 3), (211, 13), (307, 7), (467, 3), (499, 5), (563, 3), (659, 3), (691, 1747)]
private def mb21 : List (ℕ × ℕ) := [(53, 3), (149, 3), (181, 7), (277, 83), (373, 17), (661, 29)]
private def mb23 : List (ℕ × ℕ) := [(23, 3), (151, 131), (311, 3), (439, 5), (503, 3), (599, 3), (631, 79), (727, 7)]
private def mb25 : List (ℕ × ℕ) := [(89, 3), (281, 3), (313, 29), (409, 5), (569, 3), (601, 7)]
private def mb27 : List (ℕ × ℕ) := [(59, 3), (251, 3), (283, 23), (347, 3), (379, 5), (443, 3), (571, 43)]
private def mb29 : List (ℕ × ℕ) := [(29, 3), (61, 613), (157, 79), (317, 3), (349, 5), (509, 3), (541, 1193), (701, 3), (733, 11)]
private def mb31 : List (ℕ × ℕ) := [(31, 1489), (127, 19), (191, 3), (223, 7), (383, 3), (479, 3), (607, 89)]

private def missBucket (p : ℕ) : List (ℕ × ℕ) :=
  match p % 32 with
  | 2 => mb2 | 1 => mb1 | 3 => mb3 | 5 => mb5 | 7 => mb7 | 9 => mb9
  | 11 => mb11 | 13 => mb13 | 15 => mb15 | 17 => mb17 | 19 => mb19 | 21 => mb21
  | 23 => mb23 | 25 => mb25 | 27 => mb27 | 29 => mb29 | 31 => mb31
  | _ => []

private def allMissBuckets : List (List (ℕ × ℕ)) :=
  [mb2, mb1, mb3, mb5, mb7, mb9, mb11, mb13, mb15, mb17, mb19, mb21, mb23, mb25, mb27, mb29, mb31]

private theorem allMissBuckets_chk :
    allMissBuckets.all (fun c => c.all (fun pd =>
      Nat.ble 2 pd.2 && Nat.blt pd.2 (3807404 - pd.1) && ((3807404 - pd.1) % pd.2 == 0))) = true := rfl

private theorem missBucket_mem_all (p : ℕ) {pd : ℕ × ℕ} (hpd : pd ∈ missBucket p) :
    ∃ c ∈ allMissBuckets, pd ∈ c := by
  unfold missBucket at hpd
  split at hpd
  · exact ⟨mb2, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb1, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb3, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb5, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb7, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb9, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb11, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb13, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb15, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb17, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb19, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb21, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb23, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb25, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb27, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb29, by simp [allMissBuckets], hpd⟩
  · exact ⟨mb31, by simp [allMissBuckets], hpd⟩
  · simp at hpd

private def chkMiss750 (i : ℕ) : Bool :=
  !Nat.blt i 751 || !isPrimeSqrtExec i || (missBucket i).any (fun pd => pd.1 == i)

private theorem cm750_0 : allTree chkMiss750 8 0 = true := rfl
private theorem cm750_1 : allTree chkMiss750 8 256 = true := rfl
private theorem cm750_2 : allTree chkMiss750 8 512 = true := rfl

/-- The same source cap reduced by one misses this target in the certified range. -/
private theorem cap_750_misses : (pairMask 3807404 750).testBit 3807404 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p, q, hp750, _, hp, hq, hsum⟩ := (pairMask_bit 3807404 750 3807404).mp h
  have hc : chkMiss750 p = true := by
    rcases lt_or_ge p 256 with hlt1 | hge1
    · exact allTree_sound chkMiss750 8 0 p cm750_0 (Nat.zero_le p) hlt1
    · rcases lt_or_ge p 512 with hlt2 | hge2
      · exact allTree_sound chkMiss750 8 256 p cm750_1 hge1 hlt2
      · exact allTree_sound chkMiss750 8 512 p cm750_2 hge2 (lt_of_le_of_lt hp750 (by norm_num))
  simp only [chkMiss750, Bool.or_eq_true, Bool.not_eq_true'] at hc
  have hblt : Nat.blt p 751 = true := Nat.blt_eq.mpr (Nat.lt_succ_of_le hp750)
  have his : isPrimeSqrtExec p = true := (isPrimeSqrtExec_eq_true_iff_prime p).mpr hp
  rcases hc with (hc | hc) | hc
  · rw [hblt] at hc; exact Bool.noConfusion hc
  · rw [his] at hc; exact Bool.noConfusion hc
  · obtain ⟨pd, hpd, heq⟩ := List.any_eq_true.mp hc
    have hp_eq : pd.1 = p := beq_iff_eq.mp heq
    obtain ⟨c, hcB, hpd_c⟩ := missBucket_mem_all p hpd
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp allMissBuckets_chk c hcB) pd hpd_c
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hchk
    obtain ⟨⟨h2d, hdlt⟩, hdvd⟩ := hchk
    rw [hp_eq] at hdlt hdvd
    have hq_eq : q = 3807404 - p := Nat.eq_sub_of_add_eq' hsum
    rw [← hq_eq] at hdlt hdvd
    have hd_dvd : pd.2 ∣ q := Nat.dvd_of_mod_eq_zero hdvd
    rcases hq.eq_one_or_self_of_dvd pd.2 hd_dvd with h1 | hself
    · rw [h1] at h2d; norm_num at h2d
    · rw [hself] at hdlt; exact lt_irrefl _ hdlt

theorem source_floor_at_3807404 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : p+q=3807404) :
    751 ≤ p := by
  by_contra! h
  have hit := (pairMask_bit 3807404 750 3807404).mpr
    ⟨p, q, Nat.lt_succ_iff.mp h, by linarith, hp, hq, hs⟩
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
  have he : (2 * M) % 2 = 0 := Nat.mul_mod_right 2 M
  exact goldbach_through_4194304 (by linarith) (by linarith) he

end
end ExactFlickerTheorem.Goldbach.Research.SquareTailCoverage
