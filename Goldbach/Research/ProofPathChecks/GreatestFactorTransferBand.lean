import Goldbach.Research.ProofPathChecks.PrimorialFactorTransferBand
import Goldbach.Research.ProofPathChecks.CoherentTransferStages

/-! A contiguous primorial band in which the very same GPF above the target's
square root yields a full two-prime receipt. The first and second reads use a
single physical target and their own correctly reflected addresses. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.GreatestFactorTransferBand

open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)
open Goldbach.Research.SquareTailCoverage (sources mem_sources joinRays joinRays_bit pulseTrain pulseTrain_bit)
open Goldbach.Research.ProofPathChecks.SegmentedRailCoverage (segmentPrime segmentPrime_bit segmentRay segmentRay_bit)
open Goldbach.Research.ProofPathChecks.RoughOwnerCapacity (Row)
open Goldbach.Research.ProofPathChecks.CoherentTransferStages (live full_transfer)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

private def slice (lo hi : ℕ) := (sources hi).filter fun p => lo≤p

private theorem mem_slice {p lo hi : ℕ} : p∈slice lo hi ↔ (p≤hi ∧ p.Prime) ∧ lo≤p := by
  simp [slice,mem_sources]

def factorBand (lo width qlo qhi rlo rhi : ℕ) : ℕ :=
  let pad := rhi*qhi
  let raw := segmentPrime (lo-pad) (width+pad)
  joinRays (slice rlo rhi) fun r =>
    (raw >>> (pad-r)) &&& joinRays (slice qlo qhi) (fun q => raw >>> (pad-r*q))

theorem factorBand_bit {lo width qlo qhi rlo rhi i : ℕ} (hpad : rhi*qhi≤lo) (hq : 0<qhi)
    (bit : (factorBand lo width qlo qhi rlo rhi).testBit i=true) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ qlo≤q ∧ q≤qhi ∧ rlo≤r ∧ r≤rhi ∧
      (lo+i-r).Prime ∧ (lo+i-r*q).Prime := by
  obtain ⟨r,hr,hit⟩ := (joinRays_bit ..).mp bit
  obtain ⟨⟨hrB,hrp⟩,hrL⟩ := mem_slice.mp hr
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,segmentPrime_bit] at hit
  obtain ⟨⟨_,hb⟩,hqs⟩ := hit
  obtain ⟨q,hq',ha⟩ := (joinRays_bit ..).mp hqs
  obtain ⟨⟨hqB,hqp⟩,hqL⟩ := mem_slice.mp hq'
  obtain ⟨_,ha'⟩ := (segmentPrime_bit ..).mp (by rwa [Nat.testBit_shiftRight] at ha)
  have hprod := Nat.mul_le_mul hrB hqB
  have hrpad : r≤rhi*qhi := hrB.trans (by simpa using Nat.mul_le_mul_left rhi hq)
  have hr_lo : r ≤ lo := le_trans hrpad hpad
  have hr_sum : r ≤ lo + i := le_trans hr_lo (Nat.le_add_right lo i)
  have hp_lo : r * q ≤ lo := le_trans hprod hpad
  have hp_sum : r * q ≤ lo + i := le_trans hp_lo (Nat.le_add_right lo i)
  refine ⟨q,r,hqp,hrp,hqL,hqB,hrL,hrB,?_,?_⟩
  · convert hb using 1
    zify [hpad, hrpad, hr_sum]; linarith
  · convert ha' using 1
    zify [hpad, hprod, hp_sum]; linarith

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
private def pb1 : List ℕ := [97, 193, 257, 353, 449, 577, 641, 673, 769, 929, 1153, 1217, 1249, 1409, 1601, 1697, 1889, 2017, 2081, 2113, 2273, 2593, 2657, 2689, 2753, 3041, 3137, 3169, 3329, 3361, 3457, 3617]
private def pb3 : List ℕ := [3, 67, 131, 163, 227, 419, 547, 643, 739, 1091, 1123, 1187, 1283, 1571, 1667, 1699, 1987, 2083, 2179, 2243, 2339, 2371, 2467, 2531, 2659, 2819, 2851, 3011, 3203, 3299, 3331, 3491]
private def pb5 : List ℕ := [5, 37, 101, 197, 229, 293, 389, 421, 613, 677, 709, 773, 997, 1061, 1093, 1381, 1637, 1669, 1733, 1861, 2053, 2213, 2309, 2341, 2437, 2693, 2789, 2917, 3109, 3301, 3461, 3557]
private def pb7 : List ℕ := [7, 71, 103, 167, 199, 263, 359, 487, 647, 743, 839, 967, 1031, 1063, 1223, 1319, 1447, 1511, 1543, 1607, 1831, 2087, 2311, 2503, 2663, 2791, 2887, 3079, 3271, 3463, 3527, 3559, 3623]
private def pb9 : List ℕ := [41, 73, 137, 233, 457, 521, 617, 809, 937, 1033, 1097, 1129, 1193, 1289, 1321, 1481, 1609, 1801, 1993, 2089, 2153, 2281, 2377, 2441, 2473, 2633, 2729, 2857, 2953, 3049, 3209, 3433, 3529, 3593]
private def pb11 : List ℕ := [11, 43, 107, 139, 331, 491, 523, 587, 619, 683, 811, 907, 971, 1163, 1259, 1291, 1451, 1483, 1579, 1867, 1931, 2027, 2251, 2347, 2411, 2539, 2699, 2731, 3019, 3083, 3307, 3371, 3467, 3499]
private def pb13 : List ℕ := [13, 109, 173, 269, 397, 461, 557, 653, 877, 941, 1069, 1229, 1453, 1549, 1613, 1709, 1741, 1901, 1933, 1997, 2029, 2221, 2381, 2477, 2797, 2861, 2957, 3181, 3373, 3469, 3533]
private def pb15 : List ℕ := [47, 79, 239, 271, 367, 431, 463, 719, 751, 911, 1039, 1103, 1231, 1327, 1423, 1487, 1583, 1871, 1999, 2063, 2287, 2351, 2383, 2447, 2543, 2671, 2767, 2927, 3023, 3119, 3343, 3407, 3631]
private def pb17 : List ℕ := [17, 113, 241, 337, 401, 433, 593, 881, 977, 1009, 1201, 1297, 1361, 1489, 1553, 1777, 1873, 2129, 2161, 2417, 2609, 2801, 2833, 2897, 3089, 3121, 3217, 3313]
private def pb19 : List ℕ := [19, 83, 179, 211, 307, 467, 499, 563, 659, 691, 787, 883, 947, 1171, 1427, 1459, 1523, 1619, 1747, 1811, 1907, 2003, 2099, 2131, 2579, 2707, 2803, 2963, 3187, 3251, 3347, 3539, 3571]
private def pb21 : List ℕ := [53, 149, 181, 277, 373, 661, 757, 821, 853, 1013, 1109, 1237, 1301, 1429, 1493, 1621, 1877, 1973, 2069, 2293, 2357, 2389, 2549, 2677, 2741, 2837, 3061, 3221, 3253, 3413, 3541, 3637]
private def pb23 : List ℕ := [23, 151, 311, 439, 503, 599, 631, 727, 823, 887, 919, 983, 1303, 1367, 1399, 1559, 1783, 1847, 1879, 2039, 2423, 2551, 2647, 2711, 2903, 2999, 3191, 3319, 3511, 3607]
private def pb25 : List ℕ := [89, 281, 313, 409, 569, 601, 761, 857, 953, 1049, 1433, 1657, 1721, 1753, 1913, 2137, 2297, 2393, 2521, 2617, 2713, 2777, 2969, 3001, 3257, 3449]
private def pb27 : List ℕ := [59, 251, 283, 347, 379, 443, 571, 827, 859, 1019, 1051, 1307, 1499, 1531, 1627, 1723, 1787, 1979, 2011, 2203, 2267, 2459, 2683, 2843, 2939, 2971, 3067, 3163, 3259, 3323, 3547, 3643]
private def pb29 : List ℕ := [29, 61, 157, 317, 349, 509, 541, 701, 733, 797, 829, 1021, 1117, 1181, 1213, 1277, 1373, 1597, 1693, 1789, 1949, 2141, 2237, 2269, 2333, 2557, 2621, 2749, 2909, 3037, 3229, 3389, 3517, 3581, 3613]
private def pb31 : List ℕ := [31, 127, 191, 223, 383, 479, 607, 863, 991, 1087, 1151, 1279, 1439, 1471, 1567, 1663, 1759, 1823, 1951, 2111, 2143, 2207, 2239, 2399, 2591, 2687, 2719, 2879, 3167, 3359, 3391, 3583]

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

private def chkP3643 (i : ℕ) : Bool :=
  !Nat.blt i 3644 || !isPrimeSqrtExec i || (bucket32 i).contains i
private theorem cp3643_0 : allTree chkP3643 8 0 = true := rfl
private theorem cp3643_1 : allTree chkP3643 8 256 = true := rfl
private theorem cp3643_2 : allTree chkP3643 8 512 = true := rfl
private theorem cp3643_3 : allTree chkP3643 8 768 = true := rfl
private theorem cp3643_4 : allTree chkP3643 8 1024 = true := rfl
private theorem cp3643_5 : allTree chkP3643 8 1280 = true := rfl
private theorem cp3643_6 : allTree chkP3643 8 1536 = true := rfl
private theorem cp3643_7 : allTree chkP3643 8 1792 = true := rfl
private theorem cp3643_8 : allTree chkP3643 8 2048 = true := rfl
private theorem cp3643_9 : allTree chkP3643 8 2304 = true := rfl
private theorem cp3643_10 : allTree chkP3643 8 2560 = true := rfl
private theorem cp3643_11 : allTree chkP3643 8 2816 = true := rfl
private theorem cp3643_12 : allTree chkP3643 8 3072 = true := rfl
private theorem cp3643_13 : allTree chkP3643 8 3328 = true := rfl
private theorem cp3643_14 : allTree chkP3643 8 3584 = true := rfl

private theorem primes3643_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 3643) :
    ∃ c ∈ allBuckets32, p ∈ c := by
  have hlt : p < 3840 := lt_of_le_of_lt hle (by norm_num)
  have hc : chkP3643 p = true := by
    rcases lt_or_ge p 256 with h | h
    · exact allTree_sound chkP3643 8 0 p cp3643_0 (Nat.zero_le p) h
    · rcases lt_or_ge p 512 with h1 | h1
      · exact allTree_sound chkP3643 8 256 p cp3643_1 h h1
      · rcases lt_or_ge p 768 with h2 | h2
        · exact allTree_sound chkP3643 8 512 p cp3643_2 h1 h2
        · rcases lt_or_ge p 1024 with h3 | h3
          · exact allTree_sound chkP3643 8 768 p cp3643_3 h2 h3
          · rcases lt_or_ge p 1280 with h4 | h4
            · exact allTree_sound chkP3643 8 1024 p cp3643_4 h3 h4
            · rcases lt_or_ge p 1536 with h5 | h5
              · exact allTree_sound chkP3643 8 1280 p cp3643_5 h4 h5
              · rcases lt_or_ge p 1792 with h6 | h6
                · exact allTree_sound chkP3643 8 1536 p cp3643_6 h5 h6
                · rcases lt_or_ge p 2048 with h7 | h7
                  · exact allTree_sound chkP3643 8 1792 p cp3643_7 h6 h7
                  · rcases lt_or_ge p 2304 with h8 | h8
                    · exact allTree_sound chkP3643 8 2048 p cp3643_8 h7 h8
                    · rcases lt_or_ge p 2560 with h9 | h9
                      · exact allTree_sound chkP3643 8 2304 p cp3643_9 h8 h9
                      · rcases lt_or_ge p 2816 with h10 | h10
                        · exact allTree_sound chkP3643 8 2560 p cp3643_10 h9 h10
                        · rcases lt_or_ge p 3072 with h11 | h11
                          · exact allTree_sound chkP3643 8 2816 p cp3643_11 h10 h11
                          · rcases lt_or_ge p 3328 with h12 | h12
                            · exact allTree_sound chkP3643 8 3072 p cp3643_12 h11 h12
                            · rcases lt_or_ge p 3584 with h13 | h13
                              · exact allTree_sound chkP3643 8 3328 p cp3643_13 h12 h13
                              · exact allTree_sound chkP3643 8 3584 p cp3643_14 h13 hlt
  simp only [chkP3643, Bool.or_eq_true, Bool.not_eq_true'] at hc
  have hblt : Nat.blt p 3644 = true := Nat.blt_eq.mpr (Nat.lt_succ_of_le hle)
  have his : isPrimeSqrtExec p = true := (isPrimeSqrtExec_eq_true_iff_prime p).mpr hp
  rcases hc with (hc | hc) | hc
  · rw [hblt] at hc; exact Bool.noConfusion hc
  · rw [his] at hc; exact Bool.noConfusion hc
  · exact bucket32_mem_allBuckets p (List.contains_iff_mem.mp hc)

private def segmentPrimeFast (lo width : ℕ) : ℕ :=
  let window := (1 <<< width) - 1
  let hits := (3 >>> lo) ||| joinChunks (segmentRay lo width) allBuckets32
  window &&& (window ^^^ hits)

private theorem segmentPrimeFast_bit {lo width i : ℕ} (hbound : lo + width - 1 < 3644 ^ 2) :
    (segmentPrimeFast lo width).testBit i = true ↔ i < width ∧ (lo + i).Prime := by
  have hpow : (1 : ℕ) <<< width = 2 ^ width := Nat.one_shiftLeft width
  rw [segmentPrimeFast, hpow, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one 2, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < width
  · by_cases hn : 2 ≤ lo + i
    · have hproper : (joinChunks (segmentRay lo width) allBuckets32).testBit i = true ↔
          ¬(lo + i).Prime := by
        rw [joinChunks_bit]
        constructor
        · rintro ⟨c, hc, p, hp, hh⟩ hpr
          have pp := allBuckets32_prime c hc p hp
          obtain ⟨hs, hd⟩ := (segmentRay_bit pp.pos hi).mp hh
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
          have hsq_lt : p * p < 3644 ^ 2 := lt_of_le_of_lt (le_trans hs hn_le) hbound
          have hp_lt : p < 3644 := by
            by_contra hge
            have h3644 : 3644 ≤ p := le_of_not_gt hge
            have hmul := Nat.mul_le_mul h3644 h3644
            linarith [show 3644 ^ 2 = 3644 * 3644 from by ring]
          obtain ⟨c, hcB, hpc⟩ := primes3643_complete hp (Nat.lt_succ_iff.mp hp_lt)
          exact ⟨c, hcB, p, hpc, (segmentRay_bit hp.pos hi).mpr ⟨hs, Nat.minFac_dvd n⟩⟩
      have hnotlt : ¬lo + i < 2 := by linarith
      simp [hi, hnotlt, Bool.eq_false_iff, hproper]
    · have hp : ¬(lo + i).Prime := fun h => hn h.two_le
      have hlt2 : lo + i < 2 := lt_of_not_ge hn
      simp [hi, hlt2, hp]
  · simp [hi]

private def seedR : List (List ℕ) := [
  [3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853],
  [3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057],
  [4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261],
  [4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493],
  [4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703],
  [4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937],
  [4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077]]
private def seedQ67 : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private theorem seedR_prime_chk : seedR.all (fun c => c.all (fun p => Nat.ble 3644 p && Nat.ble p 5077 && isPrimeSqrtExec p)) = true := rfl
private theorem seedQ67_prime_chk : seedQ67.all (fun p => Nat.ble 11 p && Nat.ble p 67 && isPrimeSqrtExec p) = true := rfl

private def factorBandFast (lo width : ℕ) : ℕ :=
  let pad := 5077 * 67
  let raw := segmentPrimeFast (lo - pad) (width + pad)
  joinChunks (fun r =>
    (raw >>> (pad - r)) &&& joinList (fun q => raw >>> (pad - r * q)) seedQ67) seedR

private theorem factorBandFast_bit {lo width i : ℕ} (hpad : 5077 * 67 ≤ lo)
    (hbound : (lo - 5077 * 67) + (width + 5077 * 67) - 1 < 3644 ^ 2)
    (bit : (factorBandFast lo width).testBit i = true) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 11 ≤ q ∧ q ≤ 67 ∧ 3644 ≤ r ∧ r ≤ 5077 ∧
      (lo + i - r).Prime ∧ (lo + i - r * q).Prime := by
  rw [factorBandFast, joinChunks_bit] at bit
  obtain ⟨c, hc, r, hr, hit⟩ := bit
  have hcr := List.all_eq_true.mp (List.all_eq_true.mp seedR_prime_chk c hc) r hr
  simp only [Bool.and_eq_true, Nat.ble_eq, isPrimeSqrtExec_eq_true_iff_prime] at hcr
  obtain ⟨⟨hrL, hrB⟩, hrp⟩ := hcr
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, segmentPrimeFast_bit hbound] at hit
  obtain ⟨⟨_, hb⟩, hqs⟩ := hit
  rw [joinList_bit] at hqs
  obtain ⟨q, hq', ha⟩ := hqs
  have hcq := List.all_eq_true.mp seedQ67_prime_chk q hq'
  simp only [Bool.and_eq_true, Nat.ble_eq, isPrimeSqrtExec_eq_true_iff_prime] at hcq
  obtain ⟨⟨hqL, hqB⟩, hqp⟩ := hcq
  rw [Nat.testBit_shiftRight, segmentPrimeFast_bit hbound] at ha
  obtain ⟨_, ha'⟩ := ha
  have hprod : r * q ≤ 5077 * 67 := Nat.mul_le_mul hrB hqB
  have hrpad : r ≤ 5077 * 67 := le_trans hrB (by norm_num)
  have hr_lo : r ≤ lo := le_trans hrpad hpad
  have hr_sum : r ≤ lo + i := le_trans hr_lo (Nat.le_add_right lo i)
  have hp_lo : r * q ≤ lo := le_trans hprod hpad
  have hp_sum : r * q ≤ lo + i := le_trans hp_lo (Nat.le_add_right lo i)
  have hsub1 : lo - 5077 * 67 + (5077 * 67 - r + i) = lo + i - r := by
    zify [hpad, hrpad, hr_sum]; linarith
  have hsub2 : lo - 5077 * 67 + (5077 * 67 - r * q + i) = lo + i - r * q := by
    zify [hpad, hprod, hp_sum]; linarith
  rw [hsub1] at hb
  rw [hsub2] at ha'
  exact ⟨q, r, hqp, hrp, hqL, hqB, hrL, hrB, hb, ha'⟩

private def evenBitsFast (width : ℕ) : ℕ :=
  ((1 <<< width) - 1) &&& pulseTrain 2 (width.log2 + 1)

private theorem evenBitsFast_bit {width i : ℕ} (hi : i < width) (he : 2 ∣ i) :
    (evenBitsFast width).testBit i = true := by
  have hpow : (1 : ℕ) <<< width = 2 ^ width := Nat.one_shiftLeft width
  rw [evenBitsFast, hpow, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    pulseTrain_bit (by norm_num : 0 < 2)]
  have hh := Nat.lt_log2_self (n := width)
  exact ⟨decide_eq_true hi, he, lt_trans hi (lt_of_lt_of_le hh (Nat.le_mul_of_pos_left _ (by norm_num)))⟩
private theorem band_chk_0 : ((factorBandFast 12612600 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_1 : ((factorBandFast 12645368 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_2 : ((factorBandFast 12678136 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_3 : ((factorBandFast 12710904 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_4 : ((factorBandFast 12743672 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_5 : ((factorBandFast 12776440 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_6 : ((factorBandFast 12809208 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_7 : ((factorBandFast 12841976 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_8 : ((factorBandFast 12874744 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_9 : ((factorBandFast 12907512 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_10 : ((factorBandFast 12940280 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_11 : ((factorBandFast 12973048 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_12 : ((factorBandFast 13005816 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_13 : ((factorBandFast 13038584 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_14 : ((factorBandFast 13071352 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_15 : ((factorBandFast 13104120 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_16 : ((factorBandFast 13136888 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_17 : ((factorBandFast 13169656 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_18 : ((factorBandFast 13202424 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_19 : ((factorBandFast 13235192 32768 &&& evenBitsFast 32768) == evenBitsFast 32768) = true := rfl
private theorem band_chk_20 : ((factorBandFast 13267960 5300 &&& evenBitsFast 5300) == evenBitsFast 5300) = true := rfl

private theorem greatest_band_covered {E : ℕ} (lo : 420 * 30030 ≤ E) (hi : E < 26 * 510510)
    (even : E % 2 = 0) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 11 ≤ q ∧ q ≤ 67 ∧ 3644 ≤ r ∧ r ≤ 5077 ∧
      (E - r).Prime ∧ (E - r * q).Prime := by
  rcases lt_or_ge E 12940280 with hlt_10 | hge_10
  · rcases lt_or_ge E 12776440 with hlt_5 | hge_5
    · rcases lt_or_ge E 12678136 with hlt_2 | hge_2
      · rcases lt_or_ge E 12645368 with hlt_1 | hge_1
        · let i := E - 12612600
          have hle : 12612600 ≤ E := by linarith
          have hE : 12612600 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12612600 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_0)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
        · let i := E - 12645368
          have hle : 12645368 ≤ E := by linarith
          have hE : 12645368 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12645368 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_1)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
      · rcases lt_or_ge E 12710904 with hlt_3 | hge_3
        · let i := E - 12678136
          have hle : 12678136 ≤ E := by linarith
          have hE : 12678136 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12678136 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_2)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
        · rcases lt_or_ge E 12743672 with hlt_4 | hge_4
          · let i := E - 12710904
            have hle : 12710904 ≤ E := by linarith
            have hE : 12710904 + i = E := Nat.add_sub_cancel' hle
            have hi' : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12710904 i 2
              rw [hE, even] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_3)
            change (_ &&& evenBitsFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
            obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
            rw [hE] at hg ha
            exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
          · let i := E - 12743672
            have hle : 12743672 ≤ E := by linarith
            have hE : 12743672 + i = E := Nat.add_sub_cancel' hle
            have hi' : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12743672 i 2
              rw [hE, even] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_4)
            change (_ &&& evenBitsFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
            obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
            rw [hE] at hg ha
            exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
    · rcases lt_or_ge E 12841976 with hlt_7 | hge_7
      · rcases lt_or_ge E 12809208 with hlt_6 | hge_6
        · let i := E - 12776440
          have hle : 12776440 ≤ E := by linarith
          have hE : 12776440 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12776440 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_5)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
        · let i := E - 12809208
          have hle : 12809208 ≤ E := by linarith
          have hE : 12809208 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12809208 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_6)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
      · rcases lt_or_ge E 12874744 with hlt_8 | hge_8
        · let i := E - 12841976
          have hle : 12841976 ≤ E := by linarith
          have hE : 12841976 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12841976 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_7)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
        · rcases lt_or_ge E 12907512 with hlt_9 | hge_9
          · let i := E - 12874744
            have hle : 12874744 ≤ E := by linarith
            have hE : 12874744 + i = E := Nat.add_sub_cancel' hle
            have hi' : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12874744 i 2
              rw [hE, even] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_8)
            change (_ &&& evenBitsFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
            obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
            rw [hE] at hg ha
            exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
          · let i := E - 12907512
            have hle : 12907512 ≤ E := by linarith
            have hE : 12907512 + i = E := Nat.add_sub_cancel' hle
            have hi' : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12907512 i 2
              rw [hE, even] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_9)
            change (_ &&& evenBitsFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
            obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
            rw [hE] at hg ha
            exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
  · rcases lt_or_ge E 13104120 with hlt_15 | hge_15
    · rcases lt_or_ge E 13005816 with hlt_12 | hge_12
      · rcases lt_or_ge E 12973048 with hlt_11 | hge_11
        · let i := E - 12940280
          have hle : 12940280 ≤ E := by linarith
          have hE : 12940280 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12940280 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_10)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
        · let i := E - 12973048
          have hle : 12973048 ≤ E := by linarith
          have hE : 12973048 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12973048 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_11)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
      · rcases lt_or_ge E 13038584 with hlt_13 | hge_13
        · let i := E - 13005816
          have hle : 13005816 ≤ E := by linarith
          have hE : 13005816 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 13005816 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_12)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
        · rcases lt_or_ge E 13071352 with hlt_14 | hge_14
          · let i := E - 13038584
            have hle : 13038584 ≤ E := by linarith
            have hE : 13038584 + i = E := Nat.add_sub_cancel' hle
            have hi' : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 13038584 i 2
              rw [hE, even] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_13)
            change (_ &&& evenBitsFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
            obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
            rw [hE] at hg ha
            exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
          · let i := E - 13071352
            have hle : 13071352 ≤ E := by linarith
            have hE : 13071352 + i = E := Nat.add_sub_cancel' hle
            have hi' : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 13071352 i 2
              rw [hE, even] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_14)
            change (_ &&& evenBitsFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
            obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
            rw [hE] at hg ha
            exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
    · rcases lt_or_ge E 13202424 with hlt_18 | hge_18
      · rcases lt_or_ge E 13136888 with hlt_16 | hge_16
        · let i := E - 13104120
          have hle : 13104120 ≤ E := by linarith
          have hE : 13104120 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 13104120 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_15)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
        · rcases lt_or_ge E 13169656 with hlt_17 | hge_17
          · let i := E - 13136888
            have hle : 13136888 ≤ E := by linarith
            have hE : 13136888 + i = E := Nat.add_sub_cancel' hle
            have hi' : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 13136888 i 2
              rw [hE, even] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_16)
            change (_ &&& evenBitsFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
            obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
            rw [hE] at hg ha
            exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
          · let i := E - 13169656
            have hle : 13169656 ≤ E := by linarith
            have hE : 13169656 + i = E := Nat.add_sub_cancel' hle
            have hi' : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 13169656 i 2
              rw [hE, even] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_17)
            change (_ &&& evenBitsFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
            obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
            rw [hE] at hg ha
            exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
      · rcases lt_or_ge E 13235192 with hlt_19 | hge_19
        · let i := E - 13202424
          have hle : 13202424 ≤ E := by linarith
          have hE : 13202424 + i = E := Nat.add_sub_cancel' hle
          have hi' : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 13202424 i 2
            rw [hE, even] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_18)
          change (_ &&& evenBitsFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
          obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
          rw [hE] at hg ha
          exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
        · rcases lt_or_ge E 13267960 with hlt_20 | hge_20
          · let i := E - 13235192
            have hle : 13235192 ≤ E := by linarith
            have hE : 13235192 + i = E := Nat.add_sub_cancel' hle
            have hi' : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 13235192 i 2
              rw [hE, even] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_19)
            change (_ &&& evenBitsFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
            obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
            rw [hE] at hg ha
            exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩
          · let i := E - 13267960
            have hle : 13267960 ≤ E := by linarith
            have hE : 13267960 + i = E := Nat.add_sub_cancel' hle
            have hi' : i < 5300 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 13267960 i 2
              rw [hE, even] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_20)
            change (_ &&& evenBitsFast 5300).testBit i = _ at eq
            rw [Nat.testBit_and, evenBitsFast_bit hi' hei, Bool.and_true] at eq
            obtain ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩ := factorBandFast_bit (by norm_num) (by norm_num) eq
            rw [hE] at hg ha
            exact ⟨q, r, hq, hr, hqL, hqU, hrL, hrU, hg, ha⟩

theorem greatest_factor_band {A E : ℕ} (hA : 0<A) (lo : 420*30030≤E) (hi : E<26*510510)
    (even : E%2=0) :
    ∃ a q r : ℕ, Row E 11 a q r ∧ q≤67 ∧ 3644≤r ∧ r≤5077 ∧ E<r^2 ∧
      r∈live E q r (sources E.sqrt).toFinset ∧ r∈frameWinners A E := by
  obtain ⟨q,r,hq,hr,hqL,hqU,hrL,hrU,hg,ha⟩ := greatest_band_covered lo hi even
  have prodB : r*q≤5077*67 := Nat.mul_le_mul hrU hqU
  have hrq_le : r*q ≤ E := by linarith
  let a := E-r*q
  have sum : a+r*q=E := Nat.sub_add_cancel hrq_le
  have unit : ¬a∣E := by
    rw [← sum,Nat.dvd_add_right (dvd_refl a)]
    intro hd
    have hle := Nat.le_of_dvd (Nat.mul_pos hr.pos hq.pos) hd
    have ha_gt : r*q < a := by dsimp [a]; linarith
    linarith
  have hqr_lt : q < r := by linarith
  have row : Row E 11 a q r := ⟨ha,unit,hq,hr,hqL,hqr_lt,by rwa [Nat.mul_comm]⟩
  have hr_half : r ≤ E / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
  have wins : r∈frameWinners A E := (mem_frameWinners hA).mpr ⟨⟨hr.two_le,hr_half⟩,hr,hg⟩
  have square := Nat.pow_le_pow_left hrL 2
  have hE_sq : E < r^2 := by linarith
  exact ⟨a,q,r,row,hqU,hrL,hrU,hE_sq,(full_transfer hA row (Or.inr rfl)).mpr wins,wins⟩

theorem goldbach_below_13273260 {E : ℕ} (lo : 4≤E) (hi : E<13273260) (even : E%2=0) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases old : E<12612600
  · exact PrimorialFactorTransferBand.goldbach_below_12612600 lo old even
  · have hge : 420*30030 ≤ E := le_trans (by norm_num) (le_of_not_gt old)
    obtain ⟨_,_,r,_,_,_,_,_,_,win⟩ := greatest_factor_band (A:=30030) (by norm_num) hge hi even
    exact (frameWinners_nonempty_iff_goldbach (by norm_num : 0<30030) E).mp ⟨r,win⟩

open ExactFlickerGeneralizedGoldbachBinary

theorem binary_goldbach_from_activation_above_6636629 (h : MidpointWaveActivationAbove 6636629) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_from_wave_activation_and_ftdm_selector (A:=1) (W:=1) le_rfl Nat.one_pos _ h
  intro M h2 hM
  have h1 : 4 ≤ 2 * M := by linarith
  have h2' : 2 * M < 13273260 := by linarith
  exact goldbach_below_13273260 h1 h2' (Nat.mul_mod_right 2 M)

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.GreatestFactorTransferBand
