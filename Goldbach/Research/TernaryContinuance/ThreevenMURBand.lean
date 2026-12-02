import Goldbach.Research.TernaryContinuance.ThirdPrimeRails

/-! A primorial-aligned Peano comparison. The same prime lower address
wins six units apart. First bound that address on the two Threeven rails,
then cover all six rails in the same band with a larger lower-prime bank. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

open SquareTailCoverage (sources mem_sources joinRays joinRays_bit pulseTrain pulseTrain_bit)
open ProofPathChecks.SegmentedRailCoverage (segmentPrime segmentPrime_bit segmentRay segmentRay_bit)
open ProofPathChecks.GreatestFactorTransferBand (goldbach_below_13273260)
open PairedFTDMWave (pulsePrimePairs pulsePrimePairs_iff_goldbach)
open ForwardBitmapStepping (mem_frameWinners shiftedOverlapHits oddSlot)
open FlickerFTDMTransmission (frameWinners frameWinners_eq_pulsePrimePairs)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open TernaryCrossover (IsThreeUnifiedPrimeSum)
open OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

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
private def pb11 : List ℕ := [11, 43, 107, 139, 331, 491, 523, 587, 619, 683, 811, 907, 971, 1163, 1259, 1291, 1451, 1483, 1579, 1867, 1931, 2027, 2251, 2347, 2411, 2539, 2699, 2731, 3019, 3083, 3307, 3371, 3467, 3499, 3659, 3691]
private def pb13 : List ℕ := [13, 109, 173, 269, 397, 461, 557, 653, 877, 941, 1069, 1229, 1453, 1549, 1613, 1709, 1741, 1901, 1933, 1997, 2029, 2221, 2381, 2477, 2797, 2861, 2957, 3181, 3373, 3469, 3533]
private def pb15 : List ℕ := [47, 79, 239, 271, 367, 431, 463, 719, 751, 911, 1039, 1103, 1231, 1327, 1423, 1487, 1583, 1871, 1999, 2063, 2287, 2351, 2383, 2447, 2543, 2671, 2767, 2927, 3023, 3119, 3343, 3407, 3631]
private def pb17 : List ℕ := [17, 113, 241, 337, 401, 433, 593, 881, 977, 1009, 1201, 1297, 1361, 1489, 1553, 1777, 1873, 2129, 2161, 2417, 2609, 2801, 2833, 2897, 3089, 3121, 3217, 3313, 3697]
private def pb19 : List ℕ := [19, 83, 179, 211, 307, 467, 499, 563, 659, 691, 787, 883, 947, 1171, 1427, 1459, 1523, 1619, 1747, 1811, 1907, 2003, 2099, 2131, 2579, 2707, 2803, 2963, 3187, 3251, 3347, 3539, 3571]
private def pb21 : List ℕ := [53, 149, 181, 277, 373, 661, 757, 821, 853, 1013, 1109, 1237, 1301, 1429, 1493, 1621, 1877, 1973, 2069, 2293, 2357, 2389, 2549, 2677, 2741, 2837, 3061, 3221, 3253, 3413, 3541, 3637, 3701]
private def pb23 : List ℕ := [23, 151, 311, 439, 503, 599, 631, 727, 823, 887, 919, 983, 1303, 1367, 1399, 1559, 1783, 1847, 1879, 2039, 2423, 2551, 2647, 2711, 2903, 2999, 3191, 3319, 3511, 3607, 3671]
private def pb25 : List ℕ := [89, 281, 313, 409, 569, 601, 761, 857, 953, 1049, 1433, 1657, 1721, 1753, 1913, 2137, 2297, 2393, 2521, 2617, 2713, 2777, 2969, 3001, 3257, 3449, 3673]
private def pb27 : List ℕ := [59, 251, 283, 347, 379, 443, 571, 827, 859, 1019, 1051, 1307, 1499, 1531, 1627, 1723, 1787, 1979, 2011, 2203, 2267, 2459, 2683, 2843, 2939, 2971, 3067, 3163, 3259, 3323, 3547, 3643]
private def pb29 : List ℕ := [29, 61, 157, 317, 349, 509, 541, 701, 733, 797, 829, 1021, 1117, 1181, 1213, 1277, 1373, 1597, 1693, 1789, 1949, 2141, 2237, 2269, 2333, 2557, 2621, 2749, 2909, 3037, 3229, 3389, 3517, 3581, 3613, 3677, 3709]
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

private def chkP3712 (i : ℕ) : Bool :=
  !Nat.blt i 3713 || !isPrimeSqrtExec i || (bucket32 i).contains i

private theorem cp3712_0 : allTree chkP3712 8 0 = true := rfl
private theorem cp3712_1 : allTree chkP3712 8 256 = true := rfl
private theorem cp3712_2 : allTree chkP3712 8 512 = true := rfl
private theorem cp3712_3 : allTree chkP3712 8 768 = true := rfl
private theorem cp3712_4 : allTree chkP3712 8 1024 = true := rfl
private theorem cp3712_5 : allTree chkP3712 8 1280 = true := rfl
private theorem cp3712_6 : allTree chkP3712 8 1536 = true := rfl
private theorem cp3712_7 : allTree chkP3712 8 1792 = true := rfl
private theorem cp3712_8 : allTree chkP3712 8 2048 = true := rfl
private theorem cp3712_9 : allTree chkP3712 8 2304 = true := rfl
private theorem cp3712_10 : allTree chkP3712 8 2560 = true := rfl
private theorem cp3712_11 : allTree chkP3712 8 2816 = true := rfl
private theorem cp3712_12 : allTree chkP3712 8 3072 = true := rfl
private theorem cp3712_13 : allTree chkP3712 8 3328 = true := rfl
private theorem cp3712_14 : allTree chkP3712 8 3584 = true := rfl

private theorem primes3712_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 3712) :
    ∃ c ∈ allBuckets32, p ∈ c := by
  have hlt : p < 3840 := lt_of_le_of_lt hle (by norm_num)
  have hc : chkP3712 p = true := by
    rcases lt_or_ge p 256 with h | h
    · exact allTree_sound chkP3712 8 0 p cp3712_0 (Nat.zero_le p) h
    · rcases lt_or_ge p 512 with h1 | h1
      · exact allTree_sound chkP3712 8 256 p cp3712_1 h h1
      · rcases lt_or_ge p 768 with h2 | h2
        · exact allTree_sound chkP3712 8 512 p cp3712_2 h1 h2
        · rcases lt_or_ge p 1024 with h3 | h3
          · exact allTree_sound chkP3712 8 768 p cp3712_3 h2 h3
          · rcases lt_or_ge p 1280 with h4 | h4
            · exact allTree_sound chkP3712 8 1024 p cp3712_4 h3 h4
            · rcases lt_or_ge p 1536 with h5 | h5
              · exact allTree_sound chkP3712 8 1280 p cp3712_5 h4 h5
              · rcases lt_or_ge p 1792 with h6 | h6
                · exact allTree_sound chkP3712 8 1536 p cp3712_6 h5 h6
                · rcases lt_or_ge p 2048 with h7 | h7
                  · exact allTree_sound chkP3712 8 1792 p cp3712_7 h6 h7
                  · rcases lt_or_ge p 2304 with h8 | h8
                    · exact allTree_sound chkP3712 8 2048 p cp3712_8 h7 h8
                    · rcases lt_or_ge p 2560 with h9 | h9
                      · exact allTree_sound chkP3712 8 2304 p cp3712_9 h8 h9
                      · rcases lt_or_ge p 2816 with h10 | h10
                        · exact allTree_sound chkP3712 8 2560 p cp3712_10 h9 h10
                        · rcases lt_or_ge p 3072 with h11 | h11
                          · exact allTree_sound chkP3712 8 2816 p cp3712_11 h10 h11
                          · rcases lt_or_ge p 3328 with h12 | h12
                            · exact allTree_sound chkP3712 8 3072 p cp3712_12 h11 h12
                            · rcases lt_or_ge p 3584 with h13 | h13
                              · exact allTree_sound chkP3712 8 3328 p cp3712_13 h12 h13
                              · exact allTree_sound chkP3712 8 3584 p cp3712_14 h13 hlt
  simp only [chkP3712, Bool.or_eq_true, Bool.not_eq_true'] at hc
  have hblt : Nat.blt p 3713 = true := Nat.blt_eq.mpr (Nat.lt_succ_of_le hle)
  have his : isPrimeSqrtExec p = true := (isPrimeSqrtExec_eq_true_iff_prime p).mpr hp
  rcases hc with (hc | hc) | hc
  · rw [hblt] at hc; exact Bool.noConfusion hc
  · rw [his] at hc; exact Bool.noConfusion hc
  · exact bucket32_mem_allBuckets p (List.contains_iff_mem.mp hc)

private def segmentPrimeFast (lo width : ℕ) : ℕ :=
  let window := (1 <<< width) - 1
  let hits := (3 >>> lo) ||| joinChunks (segmentRay lo width) allBuckets32
  window &&& (window ^^^ hits)

private theorem segmentPrimeFast_bit {lo width i : ℕ} (hbound : lo + width - 1 < 3713 ^ 2) :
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
          have hn_le : n ≤ lo + width - 1 := Nat.le_sub_of_add_le (Nat.add_le_add_left hi lo)
          have hsq_lt : p * p < 3713 ^ 2 := lt_of_le_of_lt (le_trans hs hn_le) hbound
          have hp_lt : p < 3713 := by
            by_contra hge
            have h3713 : 3713 ≤ p := le_of_not_gt hge
            have hmul := Nat.mul_le_mul h3713 h3713
            linarith [show 3713 ^ 2 = 3713 * 3713 from by ring]
          obtain ⟨c, hcB, hpc⟩ := primes3712_complete hp (Nat.lt_succ_iff.mp hp_lt)
          exact ⟨c, hcB, p, hpc, (segmentRay_bit hp.pos hi).mpr ⟨hs, Nat.minFac_dvd n⟩⟩
      have hnotlt : ¬lo + i < 2 := by linarith
      simp [hi, hnotlt, Bool.eq_false_iff, hproper]
    · have hp : ¬(lo + i).Prime := fun h => hn h.two_le
      have hlt2 : lo + i < 2 := lt_of_not_ge hn
      simp [hi, hlt2, hp]
  · simp [hi]

private def seed3011 : List (List ℕ) := [
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131],
  [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 211, 229, 239, 241, 251, 257, 263, 269, 271, 277, 283, 293, 307, 317, 331, 349, 373],
  [379, 389, 401, 409, 431, 439, 449, 457, 461, 463, 479, 487, 491, 509, 521, 523, 541, 569, 577, 593, 601, 617, 631, 641, 643, 647, 653, 659, 661, 673],
  [683, 691, 701, 709, 719, 727, 739, 751, 757, 769, 797, 809, 811, 827, 829, 839, 853, 857, 863, 877, 881, 887, 907, 911, 919, 929, 937, 941, 947, 971],
  [983, 991, 1009, 1013, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1091, 1109, 1117, 1151, 1153, 1163, 1193, 1201, 1229, 1249, 1259, 1277, 1289, 1291, 1301, 1303, 1307, 1319, 1361],
  [1373, 1399, 1409, 1423, 1427, 1429, 1439, 1451, 1471, 1481, 1489, 1493, 1499, 1511, 1523, 1571, 1579, 1597, 1621, 1669, 1693, 1699, 1709, 1721, 1733, 1741, 1777, 1789, 1801, 1811],
  [1823, 1861, 1879, 1889, 1901, 1907, 1931, 1949, 1951, 1979, 1993, 1997, 1999, 2011, 2029, 2069, 2083, 2087, 2089, 2099, 2113, 2129, 2131, 2153, 2179, 2207, 2213, 2239, 2267, 2269],
  [2281, 2293, 2311, 2341, 2351, 2371, 2377, 2383, 2393, 2437, 2459, 2473, 2539, 2549, 2551, 2591, 2593, 2659, 2663, 2687, 2689, 2711, 2713, 2729, 2731, 2749, 2753, 2789, 2791, 2801],
  [2819, 2837, 2999, 3011]]

private def seed8597 : List (List ℕ) := [
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127],
  [131, 137, 139, 149, 151, 157, 163, 167, 173, 181, 191, 199, 211, 223, 229, 239, 241, 263, 269, 271, 281, 283, 293, 311, 313, 337, 347, 353, 359, 367],
  [379, 383, 397, 409, 419, 421, 433, 443, 449, 457, 461, 463, 491, 499, 509, 521, 523, 541, 569, 577, 587, 613, 617, 619, 631, 641, 659, 661, 673, 683],
  [691, 701, 709, 719, 733, 739, 743, 757, 761, 769, 773, 797, 809, 811, 821, 829, 839, 857, 859, 883, 887, 907, 911, 919, 941, 947, 953, 967, 977, 1009],
  [1021, 1031, 1033, 1039, 1051, 1063, 1091, 1109, 1117, 1123, 1129, 1151, 1153, 1171, 1193, 1201, 1229, 1237, 1289, 1297, 1301, 1319, 1361, 1367, 1373, 1381, 1409, 1427, 1429, 1433],
  [1447, 1453, 1471, 1481, 1499, 1511, 1523, 1553, 1579, 1583, 1597, 1609, 1613, 1619, 1621, 1637, 1667, 1697, 1699, 1709, 1721, 1741, 1759, 1777, 1787, 1801, 1823, 1831, 1847, 1861],
  [1871, 1877, 1889, 1901, 1931, 1949, 1973, 1987, 1999, 2011, 2027, 2029, 2039, 2069, 2089, 2099, 2111, 2129, 2131, 2137, 2141, 2153, 2207, 2269, 2281, 2293, 2309, 2311, 2351, 2371],
  [2393, 2399, 2411, 2423, 2437, 2459, 2467, 2473, 2477, 2503, 2539, 2579, 2591, 2617, 2659, 2663, 2671, 2689, 2711, 2731, 2741, 2767, 2797, 2833, 2837, 2909, 2927, 2939, 3023, 3041],
  [3109, 3119, 3121, 3137, 3167, 3169, 3181, 3187, 3191, 3209, 3217, 3221, 3251, 3253, 3299, 3307, 3319, 3359, 3361, 3389, 3391, 3449, 3461, 3467, 3469, 3491, 3499, 3511, 3527, 3529],
  [3539, 3547, 3559, 3571, 3581, 3617, 3623, 3631, 3691, 3709, 3733, 3793, 3823, 3853, 3863, 3911, 3923, 3967, 4003, 4049, 4051, 4099, 4129, 4133, 4139, 4159, 4219, 4241, 4243, 4261],
  [4273, 4289, 4363, 4373, 4409, 4421, 4423, 4441, 4451, 4457, 4481, 4483, 4507, 4517, 4547, 4549, 4561, 4621, 4639, 4649, 4651, 4673, 4691, 4721, 4799, 4817, 4871, 4877, 4909, 4933],
  [4951, 4969, 4987, 4999, 5009, 5011, 5021, 5051, 5087, 5113, 5119, 5153, 5179, 5209, 5233, 5297, 5347, 5351, 5381, 5417, 5419, 5431, 5471, 5501, 5519, 5527, 5563, 5573, 5639, 5657],
  [5669, 5741, 5827, 5849, 5851, 5879, 5881, 5923, 5987, 6043, 6067, 6079, 6089, 6091, 6143, 6199, 6203, 6217, 6257, 6263, 6299, 6317, 6373, 6379, 6397, 6451, 6469, 6473, 6521, 6551],
  [6571, 6607, 6619, 6691, 6701, 6709, 6763, 6781, 6791, 6833, 6869, 6871, 6883, 6899, 6959, 6961, 6971, 7001, 7019, 7039, 7057, 7069, 7079, 7109, 7151, 7177, 7187, 7297, 7307, 7333],
  [7349, 7393, 7457, 7489, 7507, 7541, 7549, 7559, 7561, 7589, 7591, 7621, 7649, 7669, 7673, 7687, 7691, 7699, 7741, 7757, 7759, 7793, 7919, 7949, 7951, 7993, 8009, 8017, 8081, 8161],
  [8191, 8219, 8231, 8273, 8297, 8311, 8317, 8329, 8363, 8369, 8387, 8389, 8429, 8431, 8443, 8501, 8521, 8537, 8543, 8573, 8581, 8597]]

private theorem seed3011_chk :
    seed3011.all (fun c => c.all (fun a => Nat.ble a 3011 && isPrimeSqrtExec a)) = true := rfl

private theorem seed8597_chk :
    seed8597.all (fun c => c.all (fun a => Nat.ble a 8597 && isPrimeSqrtExec a)) = true := rfl

private def retainedMaskFast (lo width pad : ℕ) (buckets : List (List ℕ)) : ℕ :=
  let upper := segmentPrimeFast (lo - pad) (width + pad)
  joinChunks (fun a => (upper >>> (pad - a - 6)) &&& (upper >>> (pad - a))) buckets

private def laneBitsFast (d width : ℕ) : ℕ :=
  ((1 <<< width) - 1) &&& pulseTrain d (width.log2 + 1)

private theorem laneBitsFast_bit {d width i : ℕ} (hd : 0 < d) (hi : i < width) (hdiv : d ∣ i) :
    (laneBitsFast d width).testBit i = true := by
  have hpow : (1 : ℕ) <<< width = 2 ^ width := Nat.one_shiftLeft width
  rw [laneBitsFast, hpow, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    pulseTrain_bit hd]
  have hh := Nat.lt_log2_self (n := width)
  have grow : 2 ^ (width.log2 + 1) ≤ d * 2 ^ (width.log2 + 1) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ (width.log2 + 1)) (Nat.succ_le_of_lt hd)
  exact ⟨decide_eq_true hi, hdiv, lt_of_lt_of_le (lt_trans hi hh) grow⟩

private theorem retained_chunk_sound {A lo width cutoff pad d : ℕ}
    {buckets : List (List ℕ)}
    (hA : 0 < A) (hd : 0 < d)
    (hpad : pad ≤ lo)
    (hbound : (lo - pad) + (width + pad) - 1 < 3713 ^ 2)
    (hcap : 2 * cutoff + 6 ≤ lo)
    (hprimes : ∀ c ∈ buckets, ∀ a ∈ c, a ≤ cutoff ∧ a.Prime)
    (hpad_cut : cutoff + 6 ≤ pad)
    (hchk : ((retainedMaskFast lo width pad buckets &&& laneBitsFast d width) ==
      laneBitsFast d width) = true)
    {E : ℕ} (hlo : lo ≤ E) (hhi : E < lo + width) (hdiv : d ∣ E - lo) :
    ∃ a ≤ cutoff, a ∈ frameWinners A (E - 6) ∩ frameWinners A E := by
  let i := E - lo
  have hi : i < width := Nat.sub_lt_left_of_lt_add hlo hhi
  have hE : lo + i = E := Nat.add_sub_cancel' hlo
  have hbit := congrArg (fun m : ℕ => m.testBit i) (beq_iff_eq.mp hchk)
  change (_ &&& laneBitsFast d width).testBit i = _ at hbit
  rw [Nat.testBit_and, laneBitsFast_bit hd hi hdiv, Bool.and_true] at hbit
  rw [retainedMaskFast, joinChunks_bit] at hbit
  obtain ⟨c, hc, a, ha, hit⟩ := hbit
  obtain ⟨hale, hap⟩ := hprimes c hc a ha
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    segmentPrimeFast_bit hbound, segmentPrimeFast_bit hbound] at hit
  have ha6 : a + 6 ≤ pad := Nat.le_trans (Nat.add_le_add_right hale 6) hpad_cut
  have hle_pad : a ≤ pad := by linarith
  have hle_pad6 : 6 ≤ pad - a := Nat.le_sub_of_add_le (by linarith)
  have h6E : 6 ≤ E := by linarith
  have hE6_a : a ≤ E - 6 := Nat.le_sub_of_add_le (by linarith)
  have haE : a ≤ E := by linarith
  have hsub1 : lo - pad + (pad - a - 6 + i) = E - 6 - a := by
    zify [hpad, hle_pad, hle_pad6, h6E, hE6_a, hE]
    linarith
  have hsub2 : lo - pad + (pad - a + i) = E - a := by
    zify [hpad, hle_pad, haE, hE]
    linarith
  have old : (E - 6 - a).Prime := hsub1 ▸ hit.1.2
  have now : (E - a).Prime := hsub2 ▸ hit.2.2
  have h2a6 : 2 * a ≤ E - 6 := by
    zify [h6E]
    linarith
  have hmid1 : a ≤ (E - 6) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have hmid2 : a ≤ E / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  exact ⟨a, hale, Finset.mem_inter.mpr
    ⟨(mem_frameWinners hA).mpr ⟨⟨hap.two_le, hmid1⟩, hap, old⟩,
     (mem_frameWinners hA).mpr ⟨⟨hap.two_le, hmid2⟩, hap, now⟩⟩⟩

private theorem t3_0 : ((retainedMaskFast 13273260 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_1 : ((retainedMaskFast 13306020 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_2 : ((retainedMaskFast 13338780 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_3 : ((retainedMaskFast 13371540 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_4 : ((retainedMaskFast 13404300 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_5 : ((retainedMaskFast 13437060 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_6 : ((retainedMaskFast 13469820 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_7 : ((retainedMaskFast 13502580 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_8 : ((retainedMaskFast 13535340 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_9 : ((retainedMaskFast 13568100 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_10 : ((retainedMaskFast 13600860 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_11 : ((retainedMaskFast 13633620 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_12 : ((retainedMaskFast 13666380 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_13 : ((retainedMaskFast 13699140 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_14 : ((retainedMaskFast 13731900 32760 3017 seed3011 &&& laneBitsFast 6 32760) == laneBitsFast 6 32760) = true := rfl
private theorem t3_15 : ((retainedMaskFast 13764660 19110 3017 seed3011 &&& laneBitsFast 6 19110) == laneBitsFast 6 19110) = true := rfl

private theorem e2_0 : ((retainedMaskFast 13273260 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_1 : ((retainedMaskFast 13306020 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_2 : ((retainedMaskFast 13338780 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_3 : ((retainedMaskFast 13371540 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_4 : ((retainedMaskFast 13404300 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_5 : ((retainedMaskFast 13437060 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_6 : ((retainedMaskFast 13469820 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_7 : ((retainedMaskFast 13502580 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_8 : ((retainedMaskFast 13535340 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_9 : ((retainedMaskFast 13568100 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_10 : ((retainedMaskFast 13600860 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_11 : ((retainedMaskFast 13633620 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_12 : ((retainedMaskFast 13666380 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_13 : ((retainedMaskFast 13699140 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_14 : ((retainedMaskFast 13731900 32760 8603 seed8597 &&& laneBitsFast 2 32760) == laneBitsFast 2 32760) = true := rfl
private theorem e2_15 : ((retainedMaskFast 13764660 19110 8603 seed8597 &&& laneBitsFast 2 19110) == laneBitsFast 2 19110) = true := rfl

private theorem seed3011_primes : ∀ c ∈ seed3011, ∀ a ∈ c, a ≤ 3011 ∧ a.Prime := by
  intro c hc a ha
  have h := List.all_eq_true.mp (List.all_eq_true.mp seed3011_chk c hc) a ha
  simp only [Bool.and_eq_true, Nat.ble_eq, isPrimeSqrtExec_eq_true_iff_prime] at h
  exact h

private theorem seed8597_primes : ∀ c ∈ seed8597, ∀ a ∈ c, a ≤ 8597 ∧ a.Prime := by
  intro c hc a ha
  have h := List.all_eq_true.mp (List.all_eq_true.mp seed8597_chk c hc) a ha
  simp only [Bool.and_eq_true, Nat.ble_eq, isPrimeSqrtExec_eq_true_iff_prime] at h
  exact h

private theorem mod_sub_dvd {E lo d : ℕ} (hlo : lo ≤ E) (hE : E % d = 0)
    (hlo_div : lo % d = 0) : d ∣ E - lo := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hsub := Nat.add_sub_cancel' hlo
  have hm := Nat.add_mod lo (E - lo) d
  rw [hsub, hE, hlo_div, Nat.zero_add, Nat.mod_mod] at hm
  exact hm.symm

/-- Every one of the 85,085 Threevens in this primorial band shares an
actual lower FTDM winner with E−6, using a lower prime at most 3,011. -/
theorem threeven_band_retained {A E : ℕ} (hA : 0 < A)
    (hlo : 13273260 ≤ E) (hhi : E < 13783770) (h6 : E%6 = 0) :
    ∃ a ≤ 3011, a ∈ frameWinners A (E-6) ∩ frameWinners A E := by
  have go {lo width : ℕ} (hle : 13273260 ≤ lo) (hl : lo ≤ E) (hu : E < lo + width)
      (hbound : (lo - 3017) + (width + 3017) - 1 < 3713 ^ 2) (hlo6 : lo % 6 = 0)
      (hchk : ((retainedMaskFast lo width 3017 seed3011 &&& laneBitsFast 6 width) ==
        laneBitsFast 6 width) = true) :=
    retained_chunk_sound hA (by norm_num) (by linarith) hbound (by linarith) seed3011_primes
      (by norm_num) hchk hl hu (mod_sub_dvd hl h6 hlo6)
  rcases lt_or_ge E 13535340 with h8 | h8
  · rcases lt_or_ge E 13404300 with h4 | h4
    · rcases lt_or_ge E 13338780 with h2 | h2
      · rcases lt_or_ge E 13306020 with h1 | h1
        · exact go (by norm_num) hlo h1 (by norm_num) (by norm_num) t3_0
        · exact go (by norm_num) h1 h2 (by norm_num) (by norm_num) t3_1
      · rcases lt_or_ge E 13371540 with h3 | h3
        · exact go (by norm_num) h2 h3 (by norm_num) (by norm_num) t3_2
        · exact go (by norm_num) h3 h4 (by norm_num) (by norm_num) t3_3
    · rcases lt_or_ge E 13469820 with h6' | h6'
      · rcases lt_or_ge E 13437060 with h5 | h5
        · exact go (by norm_num) h4 h5 (by norm_num) (by norm_num) t3_4
        · exact go (by norm_num) h5 h6' (by norm_num) (by norm_num) t3_5
      · rcases lt_or_ge E 13502580 with h7 | h7
        · exact go (by norm_num) h6' h7 (by norm_num) (by norm_num) t3_6
        · exact go (by norm_num) h7 h8 (by norm_num) (by norm_num) t3_7
  · rcases lt_or_ge E 13666380 with h12 | h12
    · rcases lt_or_ge E 13600860 with h10 | h10
      · rcases lt_or_ge E 13568100 with h9 | h9
        · exact go (by norm_num) h8 h9 (by norm_num) (by norm_num) t3_8
        · exact go (by norm_num) h9 h10 (by norm_num) (by norm_num) t3_9
      · rcases lt_or_ge E 13633620 with h11 | h11
        · exact go (by norm_num) h10 h11 (by norm_num) (by norm_num) t3_10
        · exact go (by norm_num) h11 h12 (by norm_num) (by norm_num) t3_11
    · rcases lt_or_ge E 13731900 with h14 | h14
      · rcases lt_or_ge E 13699140 with h13 | h13
        · exact go (by norm_num) h12 h13 (by norm_num) (by norm_num) t3_12
        · exact go (by norm_num) h13 h14 (by norm_num) (by norm_num) t3_13
      · rcases lt_or_ge E 13764660 with h15 | h15
        · exact go (by norm_num) h14 h15 (by norm_num) (by norm_num) t3_14
        · exact go (by norm_num) h15 hhi (by norm_num) (by norm_num) t3_15

/-- Every even target in the same primorial band has a retained prime
lower address. The bank through 8,597 covers the other four rails as well. -/
theorem six_rail_band_retained {A E : ℕ} (hA : 0 < A)
    (hlo : 13273260 ≤ E) (hhi : E < 13783770) (he : E%2 = 0) :
    ∃ a ≤ 8597, a ∈ frameWinners A (E-6) ∩ frameWinners A E := by
  have go {lo width : ℕ} (hle : 13273260 ≤ lo) (hl : lo ≤ E) (hu : E < lo + width)
      (hbound : (lo - 8603) + (width + 8603) - 1 < 3713 ^ 2) (hlo2 : lo % 2 = 0)
      (hchk : ((retainedMaskFast lo width 8603 seed8597 &&& laneBitsFast 2 width) ==
        laneBitsFast 2 width) = true) :=
    retained_chunk_sound hA (by norm_num) (by linarith) hbound (by linarith) seed8597_primes
      (by norm_num) hchk hl hu (mod_sub_dvd hl he hlo2)
  rcases lt_or_ge E 13535340 with h8 | h8
  · rcases lt_or_ge E 13404300 with h4 | h4
    · rcases lt_or_ge E 13338780 with h2 | h2
      · rcases lt_or_ge E 13306020 with h1 | h1
        · exact go (by norm_num) hlo h1 (by norm_num) (by norm_num) e2_0
        · exact go (by norm_num) h1 h2 (by norm_num) (by norm_num) e2_1
      · rcases lt_or_ge E 13371540 with h3 | h3
        · exact go (by norm_num) h2 h3 (by norm_num) (by norm_num) e2_2
        · exact go (by norm_num) h3 h4 (by norm_num) (by norm_num) e2_3
    · rcases lt_or_ge E 13469820 with h6' | h6'
      · rcases lt_or_ge E 13437060 with h5 | h5
        · exact go (by norm_num) h4 h5 (by norm_num) (by norm_num) e2_4
        · exact go (by norm_num) h5 h6' (by norm_num) (by norm_num) e2_5
      · rcases lt_or_ge E 13502580 with h7 | h7
        · exact go (by norm_num) h6' h7 (by norm_num) (by norm_num) e2_6
        · exact go (by norm_num) h7 h8 (by norm_num) (by norm_num) e2_7
  · rcases lt_or_ge E 13666380 with h12 | h12
    · rcases lt_or_ge E 13600860 with h10 | h10
      · rcases lt_or_ge E 13568100 with h9 | h9
        · exact go (by norm_num) h8 h9 (by norm_num) (by norm_num) e2_8
        · exact go (by norm_num) h9 h10 (by norm_num) (by norm_num) e2_9
      · rcases lt_or_ge E 13633620 with h11 | h11
        · exact go (by norm_num) h10 h11 (by norm_num) (by norm_num) e2_10
        · exact go (by norm_num) h11 h12 (by norm_num) (by norm_num) e2_11
    · rcases lt_or_ge E 13731900 with h14 | h14
      · rcases lt_or_ge E 13699140 with h13 | h13
        · exact go (by norm_num) h12 h13 (by norm_num) (by norm_num) e2_12
        · exact go (by norm_num) h13 h14 (by norm_num) (by norm_num) e2_13
      · rcases lt_or_ge E 13764660 with h15 | h15
        · exact go (by norm_num) h14 h15 (by norm_num) (by norm_num) e2_14
        · exact go (by norm_num) h15 hhi (by norm_num) (by norm_num) e2_15

theorem goldbach_through_13783768 {E : ℕ} (hE : 4 ≤ E) (hi : E ≤ 13783768) (he : E%2 = 0) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  by_cases old : E < 13273260
  · exact goldbach_below_13273260 hE old he
  · obtain ⟨a, _, ha⟩ := six_rail_band_retained Nat.one_pos (le_of_not_gt old) (by linarith) he
    exact (FlickerFTDMTransmission.frameWinners_nonempty_iff_goldbach Nat.one_pos E).mp
      ⟨a, (Finset.mem_inter.mp ha).2⟩

theorem binary_from_activation_above_6891884
    (h : ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove 6891884) :
    ∀ E : ℕ, 4 ≤ E → E%2 = 0 →
      Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  apply ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_wave_activation_and_ftdm_selector
    (A := 1) (W := 1) le_rfl Nat.one_pos _ h
  intro M hlo hhi
  exact goldbach_through_13783768 (by linarith) (by linarith) (Nat.mul_mod_right 2 M)

theorem threeven_through_13783764 {A B E : ℕ} (hE : 6 ≤ E) (high : E < 13783770) (h6 : E%6 = 0) :
    (pulsePrimePairs A B E).Nonempty := by
  have hE2 : E % 2 = 0 := by rw [← Nat.mod_mod_of_dvd E (⟨3, rfl⟩ : 2 ∣ 6), h6]
  by_cases small : E < 13273260
  · exact (pulsePrimePairs_iff_goldbach ..).mpr (goldbach_below_13273260 (by linarith) small hE2)
  · obtain ⟨a, _, ha⟩ := threeven_band_retained Nat.one_pos (le_of_not_gt small) high h6
    have hit := (Finset.mem_inter.mp ha).2
    rw [frameWinners_eq_pulsePrimePairs Nat.one_pos] at hit
    exact (pulsePrimePairs_iff_goldbach ..).mpr ((pulsePrimePairs_iff_goldbach ..).mp ⟨a, hit⟩)

/-- The prescribed small-prime router succeeds throughout this range.
The longer nine-prime theorem permits a different third-prime set. -/
theorem three_small_primes_through_13783771 {A B N : ℕ} (hlo : 7 ≤ N) (hi : N ≤ 13783771)
    (ho : N%2 = 1) : ∃ c ∈ ({3,5,7} : Finset ℕ), ThirdAt A B N c := by
  by_cases h : N=7
  · subst N
    exact ⟨3, by simp, Nat.prime_three, le_rfl,
      (pulsePrimePairs_iff_goldbach ..).mpr ValidGoldbachEvenRules.goldbach_four⟩
  have hne8 : N ≠ 8 := by intro h8; rw [h8] at ho; norm_num at ho
  have h9 : 9 ≤ N := by
    rcases lt_or_ge N 9 with hlt | hge
    · exfalso
      have hle8 : N ≤ 8 := Nat.lt_succ_iff.mp hlt
      rcases lt_or_ge N 8 with hlt8 | hge8
      · exact h (le_antisymm (Nat.lt_succ_iff.mp hlt8) hlo)
      · exact hne8 (le_antisymm hle8 hge8)
    · exact hge
  obtain ⟨hs, hp, he, hm⟩ := threeven_selector h9 ho
  have hcle : threevenTernaryPrime N ≤ 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h3 | h5 | h7 <;> linarith
  have sz : 3 ≤ threevenTernaryPrime N := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h3 | h5 | h7 <;> linarith
  have hNc_le : threevenTernaryPrime N ≤ N := by linarith
  have hNc6 : 6 ≤ N - threevenTernaryPrime N := by zify [hNc_le]; linarith
  have hNc_hi : N - threevenTernaryPrime N < 13783770 := by zify [hNc_le]; linarith
  exact ⟨_, hs, hp, by linarith, threeven_through_13783764 hNc6 hNc_hi hm⟩

/-- Every even in this larger interval has a binary representation with
an explicit even offset at most four. The target and both primes are retained. -/
theorem even_offset_through_13783768 {E : ℕ} (hE : 4 ≤ E) (hi : E ≤ 13783768) (he : E%2 = 0) :
    ∃ a b X : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ X%2 = 0 ∧ X ≤ 4 ∧ a+b+X = E := by
  have h2div : 2 * (E / 2) = E := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)
  have hNlo : 7 ≤ 2 * (E / 2) + 3 := by linarith
  have hNhi : 2 * (E / 2) + 3 ≤ 13783771 := by linarith
  have hNodd : (2 * (E / 2) + 3) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_right]
  have choices := three_small_primes_through_13783771 (A := 1) (B := 1) (N := 2*(E/2)+3)
    hNlo hNhi hNodd
  obtain ⟨t, ht, hit⟩ := (three_choices_iff_short_offset 1 1 (E/2)).mp choices
  obtain ⟨a, b, pa, pb, hab, sum⟩ := (offset_iff_pair ..).mp hit
  rw [h2div] at sum
  exact ⟨a, b, 2*t, pa, pb, hab, Nat.mul_mod_right 2 t, by linarith, sum⟩

/-- Extend the final interval of the existing nine-prime cover with the
new binary prefix. -/
theorem ternary_through_109783779 {N : ℕ} (hn : 7 ≤ N) (hi : N ≤ 109783779) (ho : N%2 = 1) :
    IsThreeUnifiedPrimeSum N := by
  by_cases old : N ≤ 109273269
  · exact ternary_through_109273269 hn old ho
  · have hge : 109273270 ≤ N := Nat.lt_of_not_ge old
    have hsub := Nat.sub_add_cancel (by linarith : 96000011 ≤ N)
    have hNeven : (N - 96000011) % 2 = 0 := by
      have hm : ((N - 96000011) % 2 + 96000011 % 2) % 2 = N % 2 := by rw [← Nat.add_mod, hsub]
      rw [ho] at hm
      have hlt := Nat.mod_lt (N - 96000011) Nat.zero_lt_two
      generalize hx : (N - 96000011) % 2 = x at hlt hm
      interval_cases x <;> simp_all
    obtain ⟨w⟩ := goldbach_through_13783768 (E := N-96000011) (by linarith) (by linarith) hNeven
    exact ⟨96000011, w.p₁, w.p₂, by change Nat.Prime 96000011; norm_num, w.hp₁, w.hp₂,
      by linarith [w.h_sum]⟩

/-- Only one shift class modulo three is active at each prime anchor. -/
def ThreevenMURCoverageFrom (cutoff : ℕ) : Prop :=
  ∀ P Q s : ℕ, P.Prime → 3 ≤ P → IsNextPrimeAboveCutoff P Q →
    let E := P+3+2*s
    cutoff ≤ E → E ≤ Q+1 → s%3 = P%3 → ¬ (oddSlot s).Prime →
    ¬ (E-5).Prime → ¬ (E-7).Prime → (shiftedOverlapHits P s).Nonempty

theorem threeven_pair_of_MUR_shifts {A B E cutoff : ℕ} (cover : ThreevenMURCoverageFrom cutoff)
    (h14 : 14 ≤ E) (large : cutoff ≤ E) (he : E%6 = 0) : (pulsePrimePairs A B E).Nonempty := by
  have pair_of_small (c : ℕ) (hc : c.Prime) (hl : 2*c ≤ E) (hg : (E-c).Prime) :
      (pulsePrimePairs A B E).Nonempty :=
    (pulsePrimePairs_iff_goldbach ..).mpr ⟨⟨c, E-c, hc, hg,
      (Nat.le_sub_iff_add_le (by linarith)).mpr (by linarith),
      Nat.add_sub_cancel' (by linarith)⟩⟩
  by_cases h5 : (E-5).Prime
  · exact pair_of_small 5 Nat.prime_five (by linarith) h5
  by_cases h7 : (E-7).Prime
  · exact pair_of_small 7 (by norm_num) (by linarith) h7
  have hE2 : E % 2 = 0 := by rw [← Nat.mod_mod_of_dvd E (⟨3, rfl⟩ : 2 ∣ 6), he]
  obtain ⟨P, ⟨hp, h₃, Q, s, hq, rfl, stop⟩, _⟩ :=
    ForwardBitmapStepping.unique_step (by linarith : 6 ≤ E) hE2
  apply (pulsePrimePairs_iff_goldbach ..).mpr
  have hPodd := hp.eq_two_or_odd.resolve_left (by linarith)
  apply ForwardBitmapStepping.goldbach_of_shifted_hit hPodd h₃
  by_cases primeOffset : (oddSlot s).Prime
  · exact ⟨0, ForwardBitmapStepping.prime_offset_hits hp h₃ hq stop primeOffset⟩
  · have hmod3 : (P + 3 + 2 * s) % 3 = 0 := by
      rw [← Nat.mod_mod_of_dvd (P + 3 + 2 * s) (⟨2, rfl⟩ : 3 ∣ 6), he]
    have hsP : s % 3 = P % 3 := by
      have hm : (P % 3 + 0 + 2 * (s % 3)) % 3 = 0 := by
        simpa [Nat.add_mod, Nat.mul_mod] using hmod3
      have hp3 := Nat.mod_lt P (by norm_num : 0 < 3)
      have hs3 := Nat.mod_lt s (by norm_num : 0 < 3)
      generalize ha : P % 3 = a at hp3 hm
      generalize hb : s % 3 = b at hs3 hm
      interval_cases a <;> interval_cases b <;> first | rfl | exact absurd hm (by norm_num)
    exact cover P Q s hp h₃ hq large stop hsP primeOffset h5 h7

/-- To prescribe the small third prime for every odd N, the first
uncovered binary Threeven is 13,783,770. -/
theorem three_small_primes_of_MUR_shifts {A B N : ℕ} (cover : ThreevenMURCoverageFrom 13783770)
    (hn : 7 ≤ N) (ho : N%2 = 1) : ∃ c ∈ ({3,5,7} : Finset ℕ), ThirdAt A B N c := by
  apply ternary_from_threeven_tail _ hn ho
  intro E hE he
  by_cases hi : E < 13783770
  · exact threeven_through_13783764 (by linarith) hi he
  · have hEge : 13783770 ≤ E := le_of_not_gt hi
    exact threeven_pair_of_MUR_shifts cover (by linarith) hEge he

/-- For unrestricted ternary existence the nine-prime prefix supplies the
longer handoff. At N=109,783,781 the router selects 5 and E=109,783,776. -/
theorem ternary_of_threeven_MUR_shifts {N : ℕ} (cover : ThreevenMURCoverageFrom 109783776)
    (hn : 7 ≤ N) (ho : N%2 = 1) : IsThreeUnifiedPrimeSum N := by
  by_cases hi : N ≤ 109783779
  · exact ternary_through_109783779 hn hi ho
  have hge : 109783780 ≤ N := Nat.lt_of_not_ge hi
  obtain ⟨hs, pc, hlo, hm⟩ := threeven_selector (by linarith : 9 ≤ N) ho
  have hcle : threevenTernaryPrime N ≤ 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h3 | h5 | h7 <;> linarith
  have big : 109783776 ≤ N-threevenTernaryPrime N := by
    rcases lt_or_ge N 109783783 with hlt | hge3
    · have hne0 : N ≠ 109783780 := by intro h0; rw [h0] at ho; norm_num at ho
      have hne2 : N ≠ 109783782 := by intro h2; rw [h2] at ho; norm_num at ho
      have hN : N = 109783781 := by
        rcases lt_or_ge N 109783781 with hlt1 | hge1
        · exact absurd (le_antisymm (Nat.lt_succ_iff.mp hlt1) hge) hne0
        · rcases lt_or_ge N 109783782 with hlt2 | hge2
          · exact le_antisymm (Nat.lt_succ_iff.mp hlt2) hge1
          · exact absurd (le_antisymm (Nat.lt_succ_iff.mp hlt) hge2) hne2
      subst hN
      norm_num [threevenTernaryPrime]
    · have hsub := Nat.sub_add_cancel (by linarith : threevenTernaryPrime N ≤ N)
      linarith
  exact ternary_of_third (A := 1) (B := 1) (c := threevenTernaryPrime N)
    ⟨pc, by linarith, threeven_pair_of_MUR_shifts cover (by linarith) big hm⟩

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
