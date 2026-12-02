import Goldbach.Research.PairedContinuation.PeanoOwnerWindow
import Goldbach.Research.TernaryContinuance.ThreevenMURBand

/-! A full primorial band using earlier upper pulses and the Peano owner
spacing theorem. The ten remaining upper source masks are never consulted
in the band calculation. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open Goldbach.Research.SquareTailCoverage (sources mem_sources joinRays joinRays_bit
  pulseTrain pulseTrain_bit)
open Goldbach.Research.ProofPathChecks.SegmentedRailCoverage (segmentRay segmentRay_bit)
open Goldbach.Research.PairedFTDMWave (firstPulseOwner_eq)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open Goldbach.Research.TernaryContinuance (goldbach_through_13783768)
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

/-- Square-onset pulse mask on a translated segment, stopped before z.
Both low exceptional bits are handled explicitly. -/
def parentSegment (lo width z : ℕ) : ℕ :=
  let window := 2^width-1
  let hits := (3 >>> lo) ||| joinRays (sources (z-1)) (segmentRay lo width)
  window &&& (window ^^^ hits)

theorem parentSegment_bit (A lo width z i : ℕ) :
    (parentSegment lo width z).testBit i = true ↔
      i < width ∧ 2 ≤ lo+i ∧ earlierOwnersClear A z (lo+i) := by
  have low := Nat.testBit_two_pow_sub_one 2 (lo+i)
  change (3 : ℕ).testBit (lo+i) = decide (lo+i < 2) at low
  rw [parentSegment, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_shiftRight, low, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < width
  · by_cases hn : 2 ≤ lo+i
    · have blocked : (joinRays (sources (z-1)) (segmentRay lo width)).testBit i = true ↔
          ¬ earlierOwnersClear A z (lo+i) := by
        rw [joinRays_bit, earlierOwnersClear, firstPulseOwner_eq hn]
        constructor
        · rintro ⟨p, hp, shot⟩ (he | hrough)
          · obtain ⟨hs, hd⟩ := (segmentRay_bit (mem_sources.mp hp).2.pos hi).mp shot
            have hprime := Nat.prime_def_minFac.mpr ⟨hn, he⟩
            have hpn := (Nat.prime_dvd_prime_iff_eq (mem_sources.mp hp).2 hprime).mp hd
            have hlt : p < p*p := by nlinarith [(mem_sources.mp hp).2.two_le]
            linarith
          · obtain ⟨hpz, hpr⟩ := mem_sources.mp hp
            have hd := ((segmentRay_bit hpr.pos hi).mp shot).2
            have hmin := Nat.minFac_le_of_dvd hpr.two_le hd
            have h1 := hpr.two_le
            have hz1 : 1 ≤ z := by
              by_contra h0
              have hz0 : z = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
              rw [hz0] at hpz
              norm_num at hpz
              linarith
            have hz : p ≤ z - 1 := hpz
            zify [hz1] at hz
            linarith
        · intro h
          obtain ⟨hne, hlt⟩ := not_or.mp h
          let n := lo+i
          have hn1 : n ≠ 1 := by dsimp [n]; linarith
          have hp : n.minFac.Prime := Nat.minFac_prime hn1
          have hc : ¬ n.Prime := fun hpr => hne hpr.minFac_eq
          have hsq := Nat.minFac_sq_le_self (by dsimp [n]; linarith : 0 < n) hc
          have hltz : n.minFac < z := lt_of_not_ge hlt
          have hz1 : 1 ≤ z := lt_of_le_of_lt (Nat.zero_le _) hltz
          have hle_z1 : n.minFac ≤ z - 1 := Nat.le_sub_of_add_le hltz
          exact ⟨n.minFac, mem_sources.mpr ⟨hle_z1, hp⟩,
            (segmentRay_bit hp.pos hi).mpr ⟨by simpa only [sq] using hsq, Nat.minFac_dvd n⟩⟩
      have hnotlt : ¬lo + i < 2 := by linarith
      simp [hi, hn, hnotlt, Bool.eq_false_iff, blocked]
    · have hlt2 : lo + i < 2 := lt_of_not_ge hn
      simp [hi, hn, hlt2]
  · simp [hi]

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
private def pb21 : List ℕ := [53, 149, 181, 277, 373, 661, 757, 821, 853, 1013, 1109, 1237, 1301, 1429, 1493, 1621, 1877, 1973, 2069, 2293, 2357, 2389, 2549, 2677, 2741, 2837, 3061, 3221, 3253, 3413, 3541, 3637]
private def pb23 : List ℕ := [23, 151, 311, 439, 503, 599, 631, 727, 823, 887, 919, 983, 1303, 1367, 1399, 1559, 1783, 1847, 1879, 2039, 2423, 2551, 2647, 2711, 2903, 2999, 3191, 3319, 3511, 3607, 3671]
private def pb25 : List ℕ := [89, 281, 313, 409, 569, 601, 761, 857, 953, 1049, 1433, 1657, 1721, 1753, 1913, 2137, 2297, 2393, 2521, 2617, 2713, 2777, 2969, 3001, 3257, 3449, 3673]
private def pb27 : List ℕ := [59, 251, 283, 347, 379, 443, 571, 827, 859, 1019, 1051, 1307, 1499, 1531, 1627, 1723, 1787, 1979, 2011, 2203, 2267, 2459, 2683, 2843, 2939, 2971, 3067, 3163, 3259, 3323, 3547, 3643]
private def pb29 : List ℕ := [29, 61, 157, 317, 349, 509, 541, 701, 733, 797, 829, 1021, 1117, 1181, 1213, 1277, 1373, 1597, 1693, 1789, 1949, 2141, 2237, 2269, 2333, 2557, 2621, 2749, 2909, 3037, 3229, 3389, 3517, 3581, 3613, 3677]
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

private def chkP3700 (i : ℕ) : Bool :=
  !Nat.blt i 3701 || !isPrimeSqrtExec i || (bucket32 i).contains i

private theorem cp3700_0 : allTree chkP3700 8 0 = true := rfl
private theorem cp3700_1 : allTree chkP3700 8 256 = true := rfl
private theorem cp3700_2 : allTree chkP3700 8 512 = true := rfl
private theorem cp3700_3 : allTree chkP3700 8 768 = true := rfl
private theorem cp3700_4 : allTree chkP3700 8 1024 = true := rfl
private theorem cp3700_5 : allTree chkP3700 8 1280 = true := rfl
private theorem cp3700_6 : allTree chkP3700 8 1536 = true := rfl
private theorem cp3700_7 : allTree chkP3700 8 1792 = true := rfl
private theorem cp3700_8 : allTree chkP3700 8 2048 = true := rfl
private theorem cp3700_9 : allTree chkP3700 8 2304 = true := rfl
private theorem cp3700_10 : allTree chkP3700 8 2560 = true := rfl
private theorem cp3700_11 : allTree chkP3700 8 2816 = true := rfl
private theorem cp3700_12 : allTree chkP3700 8 3072 = true := rfl
private theorem cp3700_13 : allTree chkP3700 8 3328 = true := rfl
private theorem cp3700_14 : allTree chkP3700 8 3584 = true := rfl

private theorem primes3700_complete {p : ℕ} (hp : p.Prime) (hle : p < 3701) :
    ∃ c ∈ allBuckets32, p ∈ c := by
  have hlt : p < 3840 := lt_trans hle (by norm_num)
  have hc : chkP3700 p = true := by
    rcases lt_or_ge p 256 with h | h
    · exact allTree_sound chkP3700 8 0 p cp3700_0 (Nat.zero_le p) h
    · rcases lt_or_ge p 512 with h1 | h1
      · exact allTree_sound chkP3700 8 256 p cp3700_1 h h1
      · rcases lt_or_ge p 768 with h2 | h2
        · exact allTree_sound chkP3700 8 512 p cp3700_2 h1 h2
        · rcases lt_or_ge p 1024 with h3 | h3
          · exact allTree_sound chkP3700 8 768 p cp3700_3 h2 h3
          · rcases lt_or_ge p 1280 with h4 | h4
            · exact allTree_sound chkP3700 8 1024 p cp3700_4 h3 h4
            · rcases lt_or_ge p 1536 with h5 | h5
              · exact allTree_sound chkP3700 8 1280 p cp3700_5 h4 h5
              · rcases lt_or_ge p 1792 with h6 | h6
                · exact allTree_sound chkP3700 8 1536 p cp3700_6 h5 h6
                · rcases lt_or_ge p 2048 with h7 | h7
                  · exact allTree_sound chkP3700 8 1792 p cp3700_7 h6 h7
                  · rcases lt_or_ge p 2304 with h8 | h8
                    · exact allTree_sound chkP3700 8 2048 p cp3700_8 h7 h8
                    · rcases lt_or_ge p 2560 with h9 | h9
                      · exact allTree_sound chkP3700 8 2304 p cp3700_9 h8 h9
                      · rcases lt_or_ge p 2816 with h10 | h10
                        · exact allTree_sound chkP3700 8 2560 p cp3700_10 h9 h10
                        · rcases lt_or_ge p 3072 with h11 | h11
                          · exact allTree_sound chkP3700 8 2816 p cp3700_11 h10 h11
                          · rcases lt_or_ge p 3328 with h12 | h12
                            · exact allTree_sound chkP3700 8 3072 p cp3700_12 h11 h12
                            · rcases lt_or_ge p 3584 with h13 | h13
                              · exact allTree_sound chkP3700 8 3328 p cp3700_13 h12 h13
                              · exact allTree_sound chkP3700 8 3584 p cp3700_14 h13 hlt
  simp only [chkP3700, Bool.or_eq_true, Bool.not_eq_true'] at hc
  have hblt : Nat.blt p 3701 = true := Nat.blt_eq.mpr hle
  have his : isPrimeSqrtExec p = true := (isPrimeSqrtExec_eq_true_iff_prime p).mpr hp
  rcases hc with (hc | hc) | hc
  · rw [hblt] at hc; exact Bool.noConfusion hc
  · rw [his] at hc; exact Bool.noConfusion hc
  · exact bucket32_mem_allBuckets p (List.contains_iff_mem.mp hc)

private def parentSegmentFast (lo width : ℕ) : ℕ :=
  let window := (1 <<< width) - 1
  let hits := (3 >>> lo) ||| joinChunks (segmentRay lo width) allBuckets32
  window &&& (window ^^^ hits)

private theorem parentSegmentFast_sound {A lo width i : ℕ}
    (h : (parentSegmentFast lo width).testBit i = true) :
    i < width ∧ 2 ≤ lo + i ∧ earlierOwnersClear A 3701 (lo + i) := by
  have hpow : (1 : ℕ) <<< width = 2 ^ width := Nat.one_shiftLeft width
  have low := Nat.testBit_two_pow_sub_one 2 (lo + i)
  change (3 : ℕ).testBit (lo + i) = decide (lo + i < 2) at low
  rw [parentSegmentFast, hpow, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_shiftRight, low, Nat.testBit_two_pow_sub_one] at h
  have hi : i < width := by
    by_contra hni
    simp [hni] at h
  have hn : 2 ≤ lo + i := by
    by_contra hn2
    have hlt2 : lo + i < 2 := lt_of_not_ge hn2
    simp [hi, hlt2] at h
  have hnotlt : ¬lo + i < 2 := by linarith
  simp only [hi, hnotlt, decide_true, Bool.true_and, decide_false, Bool.false_or] at h
  have hzero : (joinChunks (segmentRay lo width) allBuckets32).testBit i = false := by
    cases hb : (joinChunks (segmentRay lo width) allBuckets32).testBit i
    · rfl
    · rw [hb] at h; exact Bool.noConfusion h
  refine ⟨hi, hn, ?_⟩
  rw [earlierOwnersClear, firstPulseOwner_eq hn]
  by_contra hbad
  obtain ⟨hne, hlt⟩ := not_or.mp hbad
  let n := lo + i
  have hn1 : n ≠ 1 := by dsimp [n]; linarith
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  have hc : ¬ n.Prime := fun hpr => hne hpr.minFac_eq
  have hsq := Nat.minFac_sq_le_self (by dsimp [n]; linarith : 0 < n) hc
  obtain ⟨c, hcB, hpc⟩ := primes3700_complete hp (lt_of_not_ge hlt)
  have hbit : (joinChunks (segmentRay lo width) allBuckets32).testBit i = true := by
    rw [joinChunks_bit]
    exact ⟨c, hcB, n.minFac, hpc, (segmentRay_bit hp.pos hi).mpr ⟨by simpa only [sq] using hsq, Nat.minFac_dvd n⟩⟩
  rw [hbit] at hzero
  exact Bool.noConfusion hzero

private def grp673 : List (List ℕ) := [
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 127, 137, 139, 151, 157, 163, 167, 173, 191, 193, 197, 227, 239, 251, 257, 263, 271, 277, 293, 337, 347, 349, 353, 359, 367, 379, 383, 389, 397, 401, 409, 419, 439, 443, 449, 457, 463, 467, 479, 521, 523, 541, 547, 571, 577, 587, 593, 601, 631, 641, 643, 661],
  [673, 677, 691, 701, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 991, 997, 1009, 1013, 1019, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1301, 1303, 1319, 1321, 1327],
  [1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1861, 1867, 1871, 1877, 1879, 1889, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017],
  [2027, 2029, 2039, 2053, 2063, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689],
  [2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361],
  [3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027],
  [4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703],
  [4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381],
  [5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053],
  [6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719],
  [6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393]]

private def grp313 : List (List ℕ) := [
  [3, 5, 7, 17, 19, 41, 61, 71, 73, 79, 83, 101, 103, 113, 163, 193, 197, 277, 3457, 3541, 3623, 3727, 3739, 6967, 6971, 6977, 7069],
  [313, 317, 331, 349, 353, 373, 383, 389, 409, 433, 439, 443, 449, 461, 487, 499, 521, 547, 563, 569, 571, 587, 607, 3797, 3931, 3947, 4001, 4003, 7211],
  [631, 641, 647, 701, 709, 719, 727, 739, 751, 787, 797, 829, 839, 877, 883, 887, 907, 911, 919, 4091, 4093, 4133, 4139, 4157, 4201, 4211, 4217, 4219, 4243, 4289, 4349],
  [941, 967, 977, 983, 991, 997, 1009, 1019, 1021, 1031, 1033, 1049, 1061, 1093, 1129, 1151, 1171, 1201, 1229, 1231, 1237, 4397, 4451, 4493, 4507, 4513, 4517, 4519, 4597, 4637, 4643, 4673],
  [1277, 1279, 1291, 1297, 1301, 1303, 1319, 1321, 1327, 1361, 1373, 1381, 1399, 1423, 1427, 1433, 1451, 1453, 1459, 1471, 1481, 1487, 1493, 1499, 1531, 1543, 4703, 4721, 4723, 4751, 4793, 4831, 4999],
  [1579, 1607, 1609, 1613, 1619, 1621, 1627, 1663, 1667, 1693, 1697, 1699, 1721, 1723, 1741, 1753, 1783, 1787, 1789, 1801, 1847, 1877, 5021, 5039, 5051, 5077, 5087, 5101, 5197, 5233, 5237, 5279, 5297, 5303],
  [1901, 1907, 1931, 1933, 1951, 1973, 1979, 1987, 1999, 2011, 2029, 2069, 2081, 2087, 2099, 2143, 2153, 2179, 5323, 5333, 5387, 5399, 5413, 5437, 5449, 5521, 5527, 5531, 5557, 5569, 5581, 5623],
  [2207, 2213, 2237, 2251, 2273, 2287, 2297, 2311, 2347, 2381, 2383, 2389, 2399, 2411, 2437, 2447, 2473, 2477, 5647, 5653, 5669, 5683, 5693, 5711, 5737, 5779, 5791, 5807, 5857, 5869, 5939],
  [2521, 2539, 2579, 2591, 2593, 2617, 2633, 2647, 2671, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2719, 2729, 2731, 2753, 2767, 2777, 2789, 5981, 5987, 6011, 6029, 6067, 6113, 6133, 6151, 6163, 6173, 6199, 6217],
  [2833, 2837, 2861, 2879, 2887, 2897, 2903, 2917, 2927, 2939, 2953, 2971, 3019, 3023, 3037, 3041, 3049, 6263, 6269, 6301, 6323, 6343, 6379, 6421, 6427, 6449, 6469, 6473, 6521, 6529, 6553, 6571],
  [3163, 3167, 3187, 3191, 3203, 3209, 3217, 3251, 3257, 3319, 3323, 3329, 3331, 3343, 3361, 3371, 3373, 3389, 3391, 3407, 3433, 6577, 6607, 6619, 6679, 6709, 6719, 6737, 6803, 6827, 6829, 6857]]

private def grp149 : List (List ℕ) := [
  [13, 17, 41, 53, 107], [199, 227, 251, 1913], [353, 2053, 3719, 5273],
  [521, 2113, 3803, 5441], [599, 619, 641, 719, 2243, 7283], [797, 821, 881, 2447, 2473],
  [983, 1019, 1021, 2543, 4229, 5861], [1091, 1109, 2719, 4397, 4409],
  [1217, 1277, 2971, 6131], [1361, 1367, 1373, 1451, 3061, 4751],
  [1493, 1511, 1523, 1553, 6469]]

private def checkBlockGroups (block : ℕ) (grps : List (List ℕ)) : Bool :=
  (grps.length == 11) &&
  ((List.range 11).all fun g =>
    (grps[g]!).all fun a =>
      Nat.ble a 7401 && (a % 2 == 1) && isPrimeSqrtExec a && ((a / block) % 11 == g))

private theorem grp673_chk : checkBlockGroups 673 grp673 = true := rfl
private theorem grp313_chk : checkBlockGroups 313 grp313 = true := rfl
private theorem grp149_chk : checkBlockGroups 149 grp149 = true := rfl

private theorem checkBlockGroups_sound {block : ℕ} {grps : List (List ℕ)}
    (hchk : checkBlockGroups block grps = true) (g : Fin 11) {a : ℕ} (ha : a ∈ grps[g.val]!) :
    a ≤ 7401 ∧ a % 2 = 1 ∧ a.Prime ∧ (a / block) % 11 = g.val := by
  rw [checkBlockGroups, Bool.and_eq_true, List.all_eq_true] at hchk
  have hg := List.all_eq_true.mp (hchk.2 g.val (List.mem_range.mpr g.isLt)) a ha
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, isPrimeSqrtExec_eq_true_iff_prime] at hg
  exact ⟨hg.1.1.1, hg.1.1.2, hg.1.2, hg.2⟩

private def requireGroupLists (window upper : ℕ) : List (List ℕ) → ℕ
  | [] => window
  | grp :: grps =>
      joinList (fun a => upper >>> (7401 - a)) grp &&& requireGroupLists window upper grps

private theorem requireGroupLists_sound {window upper i : ℕ} :
    ∀ (grps : List (List ℕ)) (g : ℕ), g < grps.length →
      (requireGroupLists window upper grps).testBit i = true →
      (joinList (fun a => upper >>> (7401 - a)) grps[g]!).testBit i = true
  | [], _, hg, _ => absurd hg (Nat.not_lt_zero _)
  | grp :: grps, 0, _, hit => by
    rw [requireGroupLists, Nat.testBit_and, Bool.and_eq_true] at hit
    exact hit.1
  | grp :: grps, g + 1, hg, hit => by
    rw [requireGroupLists, Nat.testBit_and, Bool.and_eq_true] at hit
    exact requireGroupLists_sound grps g (Nat.lt_of_succ_lt_succ hg) hit.2

private def groupCoverageFast (lo width : ℕ) : ℕ :=
  let upper := parentSegmentFast (lo - 7401) (width + 7401)
  let win := (1 <<< width) - 1
  requireGroupLists win upper grp673 |||
  requireGroupLists win upper grp313 |||
  requireGroupLists win upper grp149

private def evenBitsFast (width : ℕ) : ℕ :=
  ((1 <<< width) - 1) &&& pulseTrain 2 (width.log2 + 1)

private theorem evenBitsFast_bit {width i : ℕ} (hi : i < width) (he : 2 ∣ i) :
    (evenBitsFast width).testBit i = true := by
  have hpow : (1 : ℕ) <<< width = 2 ^ width := Nat.one_shiftLeft width
  rw [evenBitsFast, hpow, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    pulseTrain_bit (by norm_num : 0 < 2)]
  have hh := Nat.lt_log2_self (n := width)
  exact ⟨decide_eq_true hi, he, lt_trans hi (lt_of_lt_of_le hh (Nat.le_mul_of_pos_left _ (by norm_num)))⟩

private theorem pc_0 : ((groupCoverageFast 13783770 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_1 : ((groupCoverageFast 13816530 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_2 : ((groupCoverageFast 13849290 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_3 : ((groupCoverageFast 13882050 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_4 : ((groupCoverageFast 13914810 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_5 : ((groupCoverageFast 13947570 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_6 : ((groupCoverageFast 13980330 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_7 : ((groupCoverageFast 14013090 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_8 : ((groupCoverageFast 14045850 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_9 : ((groupCoverageFast 14078610 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_10 : ((groupCoverageFast 14111370 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_11 : ((groupCoverageFast 14144130 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_12 : ((groupCoverageFast 14176890 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_13 : ((groupCoverageFast 14209650 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_14 : ((groupCoverageFast 14242410 32760 &&& evenBitsFast 32760) == evenBitsFast 32760) = true := rfl
private theorem pc_15 : ((groupCoverageFast 14275170 19110 &&& evenBitsFast 19110) == evenBitsFast 19110) = true := rfl

private theorem parent_chunk_sound {A lo width E : ℕ}
    (hlo_lo : 7401 ≤ lo) (hlo_E : lo ≤ E) (hhi_E : E < lo + width) (he : E % 2 = 0)
    (hlo2 : lo % 2 = 0)
    (hchk : ((groupCoverageFast lo width &&& evenBitsFast width) == evenBitsFast width) = true) :
    ∃ block ∈ [673, 313, 149], ∀ g : Fin 11, ∃ a : ℕ, a ≤ 7401 ∧ a % 2 = 1 ∧
      a.Prime ∧ (a / block) % 11 = g.val ∧ earlierOwnersClear A 3701 (E - a) := by
  let i := E - lo
  have hi : i < width := Nat.sub_lt_left_of_lt_add hlo_E hhi_E
  have hdiv : 2 ∣ i := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hsub := Nat.add_sub_cancel' hlo_E
    have hm := Nat.add_mod lo i 2
    rw [hsub, he, hlo2, Nat.zero_add, Nat.mod_mod] at hm
    exact hm.symm
  have hbit := congrArg (fun m : ℕ => m.testBit i) (beq_iff_eq.mp hchk)
  change (_ &&& evenBitsFast width).testBit i = _ at hbit
  rw [Nat.testBit_and, evenBitsFast_bit hi hdiv, Bool.and_true] at hbit
  rw [groupCoverageFast, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hbit
  have extract (block : ℕ) (grps : List (List ℕ)) (hgrps : checkBlockGroups block grps = true)
      (hhit : (requireGroupLists ((1 <<< width) - 1)
        (parentSegmentFast (lo - 7401) (width + 7401)) grps).testBit i = true) :
      ∀ g : Fin 11, ∃ a : ℕ, a ≤ 7401 ∧ a % 2 = 1 ∧ a.Prime ∧
        (a / block) % 11 = g.val ∧ earlierOwnersClear A 3701 (E - a) := by
    have hlen : grps.length = 11 := by
      rw [checkBlockGroups, Bool.and_eq_true, beq_iff_eq] at hgrps
      exact hgrps.1
    intro g
    have hg_len : g.val < grps.length := by rw [hlen]; exact g.isLt
    have hm := requireGroupLists_sound grps g.val hg_len hhit
    rw [joinList_bit] at hm
    obtain ⟨a, ha, hup⟩ := hm
    obtain ⟨ha_le, ha_odd, ha_pr, ha_grp⟩ := checkBlockGroups_sound hgrps g ha
    rw [Nat.testBit_shiftRight] at hup
    have hclr := (parentSegmentFast_sound (A := A) hup).2.2
    have hE : lo + i = E := Nat.add_sub_cancel' hlo_E
    have addr : lo - 7401 + (7401 - a + i) = E - a := by
      zify [hlo_lo, ha_le, show a ≤ E by linarith, hE]
      linarith
    rw [addr] at hclr
    exact ⟨a, ha_le, ha_odd, ha_pr, ha_grp, hclr⟩
  rcases hbit with (h673 | h313) | h149
  · exact ⟨673, by simp, extract 673 grp673 grp673_chk h673⟩
  · exact ⟨313, by simp, extract 313 grp313 grp313_chk h313⟩
  · exact ⟨149, by simp, extract 149 grp149 grp149_chk h149⟩

/-- For every prescribed even in the band, one partition has eleven
occupied groups. Only primes below 3701 were tested on the upper side. -/
theorem eleven_parent_groups {A E : ℕ} (hlo : 13783770 ≤ E) (hhi : E < 14294280)
    (he : E%2 = 0) :
    ∃ block ∈ [673,313,149], ∀ g : Fin 11, ∃ a : ℕ, a ≤ 7401 ∧ a%2 = 1 ∧
      a.Prime ∧ (a/block)%11 = g.val ∧ earlierOwnersClear A 3701 (E-a) := by
  rcases lt_or_ge E 14045850 with h8 | h8
  · rcases lt_or_ge E 13914810 with h4 | h4
    · rcases lt_or_ge E 13849290 with h2 | h2
      · rcases lt_or_ge E 13816530 with h1 | h1
        · exact parent_chunk_sound (by norm_num) hlo h1 he (by norm_num) pc_0
        · exact parent_chunk_sound (by norm_num) h1 h2 he (by norm_num) pc_1
      · rcases lt_or_ge E 13882050 with h3 | h3
        · exact parent_chunk_sound (by norm_num) h2 h3 he (by norm_num) pc_2
        · exact parent_chunk_sound (by norm_num) h3 h4 he (by norm_num) pc_3
    · rcases lt_or_ge E 13980330 with h6 | h6
      · rcases lt_or_ge E 13947570 with h5 | h5
        · exact parent_chunk_sound (by norm_num) h4 h5 he (by norm_num) pc_4
        · exact parent_chunk_sound (by norm_num) h5 h6 he (by norm_num) pc_5
      · rcases lt_or_ge E 14013090 with h7 | h7
        · exact parent_chunk_sound (by norm_num) h6 h7 he (by norm_num) pc_6
        · exact parent_chunk_sound (by norm_num) h7 h8 he (by norm_num) pc_7
  · rcases lt_or_ge E 14176890 with h12 | h12
    · rcases lt_or_ge E 14111370 with h10 | h10
      · rcases lt_or_ge E 14078610 with h9 | h9
        · exact parent_chunk_sound (by norm_num) h8 h9 he (by norm_num) pc_8
        · exact parent_chunk_sound (by norm_num) h9 h10 he (by norm_num) pc_9
      · rcases lt_or_ge E 14144130 with h11 | h11
        · exact parent_chunk_sound (by norm_num) h10 h11 he (by norm_num) pc_10
        · exact parent_chunk_sound (by norm_num) h11 h12 he (by norm_num) pc_11
    · rcases lt_or_ge E 14242410 with h14 | h14
      · rcases lt_or_ge E 14209650 with h13 | h13
        · exact parent_chunk_sound (by norm_num) h12 h13 he (by norm_num) pc_12
        · exact parent_chunk_sound (by norm_num) h13 h14 he (by norm_num) pc_13
      · rcases lt_or_ge E 14275170 with h15 | h15
        · exact parent_chunk_sound (by norm_num) h14 h15 he (by norm_num) pc_14
        · exact parent_chunk_sound (by norm_num) h15 hhi he (by norm_num) pc_15

private def countTree (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, s => if f s then 1 else 0
  | d + 1, s => countTree f d s + countTree f d (s + 2 ^ d)

private theorem countTree_eq_sum (f : ℕ → Bool) :
    ∀ d s : ℕ, countTree f d s = ∑ i ∈ Finset.Ico s (s + 2 ^ d), if f i then 1 else 0
  | 0, s => by simp only [countTree, pow_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
  | d + 1, s => by
    simp only [countTree]
    rw [countTree_eq_sum f d s, countTree_eq_sum f d (s + 2 ^ d)]
    have hsplit : Finset.Ico s (s + 2 ^ (d + 1)) =
        Finset.Ico s (s + 2 ^ d) ∪ Finset.Ico (s + 2 ^ d) (s + 2 ^ d + 2 ^ d) := by
      have hpow : s + 2 ^ (d + 1) = s + 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [hpow]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right s (2 ^ d))
        (Nat.le_add_right (s + 2 ^ d) (2 ^ d))).symm
    have hdisj : Disjoint (Finset.Ico s (s + 2 ^ d))
        (Finset.Ico (s + 2 ^ d) (s + 2 ^ d + 2 ^ d)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Ico.mp hx1).2
      have h2 := (Finset.mem_Ico.mp hx2).1
      linarith
    rw [hsplit, Finset.sum_union hdisj]

private def chkRem (i : ℕ) : Bool := Nat.ble i 3780 && isPrimeSqrtExec i

private theorem rem_cnt_chk : countTree chkRem 7 3701 = 10 := rfl

private theorem ten_remaining : (windowSources 3701 14294279).card = 10 := by
  have root : Nat.sqrt 14294279 = 3780 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  have eqn : windowSources 3701 14294279 =
      (Finset.Ico 3701 (3701 + 2 ^ 7)).filter (fun p => chkRem p = true) := by
    ext p
    rw [windowSources, root, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico,
      chkRem, Bool.and_eq_true, Nat.ble_eq, isPrimeSqrtExec_eq_true_iff_prime]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨h1, lt_of_le_of_lt h2 (by norm_num)⟩, h2, hp⟩
    · rintro ⟨⟨h1, _⟩, h2, hp⟩
      exact ⟨⟨h1, h2⟩, hp⟩
  rw [eqn, Finset.card_filter, ← countTree_eq_sum chkRem 7 3701, rem_cnt_chk]

private def clear3701Bool (n : ℕ) : Bool :=
  isPrimeSqrtExec n || Nat.ble 3701 n.minFac

private theorem clear3701Bool_iff {A n : ℕ} (hn : 2 ≤ n) :
    clear3701Bool n = true ↔ earlierOwnersClear A 3701 n := by
  rw [clear3701Bool, Bool.or_eq_true, isPrimeSqrtExec_eq_true_iff_prime, Nat.ble_eq,
    earlierOwnersClear, firstPulseOwner_eq hn]
  constructor
  · rintro (hp | hge)
    · exact Or.inl hp.minFac_eq
    · exact Or.inr hge
  · rintro (heq | hge)
    · exact Or.inl (Nat.prime_def_minFac.mpr ⟨hn, heq⟩)
    · exact Or.inr hge

private def ownerPred (E block g x : ℕ) : Bool :=
  (x % 2 == 1) && isPrimeSqrtExec x && ((x / block) % 11 == g) && clear3701Bool (E - x)

private def pickGroupOwner (E block g : ℕ) : ℕ :=
  ((List.range 7402).find? (ownerPred E block g)).getD 0

private theorem pickGroupOwner_spec {A E block g : ℕ} (hE : 7403 ≤ E)
    (hex : ∃ a : ℕ, a ≤ 7401 ∧ a % 2 = 1 ∧ a.Prime ∧ (a / block) % 11 = g ∧
      earlierOwnersClear A 3701 (E - a)) :
    let a := pickGroupOwner E block g
    a ≤ 7401 ∧ a % 2 = 1 ∧ a.Prime ∧ (a / block) % 11 = g ∧ earlierOwnersClear A 3701 (E - a) := by
  obtain ⟨a₀, ha0_le, ha0_odd, ha0_pr, ha0_grp, ha0_clr⟩ := hex
  have h2_0 : 2 ≤ E - a₀ := by zify [show a₀ ≤ E by linarith]; linarith
  have hpred0 : ownerPred E block g a₀ = true := by
    simp only [ownerPred, Bool.and_eq_true, beq_iff_eq, isPrimeSqrtExec_eq_true_iff_prime]
    exact ⟨⟨⟨ha0_odd, ha0_pr⟩, ha0_grp⟩, (clear3701Bool_iff h2_0).mpr ha0_clr⟩
  have hsome : ((List.range 7402).find? (ownerPred E block g)).isSome = true :=
    List.find?_isSome.mpr ⟨a₀, List.mem_range.mpr (Nat.lt_succ_of_le ha0_le), hpred0⟩
  obtain ⟨a, ha_find⟩ := Option.isSome_iff_exists.mp hsome
  have ha_mem := List.mem_of_find?_eq_some ha_find
  have ha_pred := List.find?_some ha_find
  have ha_eq : pickGroupOwner E block g = a := by simp [pickGroupOwner, ha_find]
  rw [ha_eq]
  have ha_le : a ≤ 7401 := Nat.lt_succ_iff.mp (List.mem_range.mp ha_mem)
  have h2_a : 2 ≤ E - a := by zify [show a ≤ E by linarith]; linarith
  simp only [ownerPred, Bool.and_eq_true, beq_iff_eq, isPrimeSqrtExec_eq_true_iff_prime] at ha_pred
  exact ⟨ha_le, ha_pred.1.1.1, ha_pred.1.1.2, ha_pred.1.2, (clear3701Bool_iff h2_a).mp ha_pred.2⟩

/-- At most ten distinct upper rows of this bank can have a remaining
owner. The eleven distinct parents therefore supply a full FTDM winner. -/
theorem peano_owner_band {A E : ℕ} (hA : 0 < A) (hlo : 13783770 ≤ E)
    (hhi : E < 14294280) (he : E%2 = 0) : (frameWinners A E).Nonempty := by
  obtain ⟨block, _, hgroups⟩ := eleven_parent_groups (A := A) hlo hhi he
  let a := fun g : Fin 11 => pickGroupOwner E block g.val
  have ha (g : Fin 11) : a g ≤ 7401 ∧ a g % 2 = 1 ∧ (a g).Prime ∧
      (a g / block) % 11 = g.val ∧ earlierOwnersClear A 3701 (E - a g) :=
    pickGroupOwner_spec (by linarith) (hgroups g)
  let shift := fun g : Fin 11 => (7401-a g)/2
  have location (g : Fin 11) : 7401 = a g+2*shift g := by
    dsimp only [shift]
    obtain ⟨hb, hodd, _⟩ := ha g
    have hdiv := Nat.div_add_mod (7401 - a g) 2
    have hsub : a g + (7401 - a g) = 7401 := Nat.add_sub_cancel' hb
    have hm : (7401 - a g) % 2 = 0 := by
      have hm1 := Nat.add_mod (a g) (7401 - a g) 2
      rw [hsub, hodd] at hm1
      have hlt := Nat.mod_lt (7401 - a g) Nat.zero_lt_two
      generalize hx : (7401 - a g) % 2 = x at hlt hm1
      interval_cases x <;> simp_all
    rw [hm, Nat.add_zero] at hdiv
    linarith
  have inj : Function.Injective shift := by
    intro g k eqn
    have same : a g = a k := by
      have lg := location g
      have lk := location k
      rw [eqn] at lg
      linarith
    exact Fin.ext (by rw [← (ha g).2.2.2.1, same, (ha k).2.2.2.1])
  let J := Finset.univ.image shift
  have count : J.card = 11 := (Finset.card_image_of_injective _ inj).trans (Finset.card_fin 11)
  let u := E-7401
  have bank (j : ℕ) (hj : j ∈ J) : let n := u+2*j
      j < 3701 ∧ 2 ≤ E-n ∧ E-n ≤ E/2 ∧ n ≤ E ∧ n ≤ 14294279 ∧
      (E-n).Prime ∧ earlierOwnersClear A 3701 n := by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hab, _, hap, _, hclear⟩ := ha g
    have h7401E : 7401 ≤ E := by linarith
    have haE : a g ≤ E := by linarith
    have h2shift : 2 * shift g ≤ 7401 := by linarith [location g]
    have addr : u+2*shift g = E-a g := by
      dsimp [u]
      zify [h7401E, haE]
      linarith [location g]
    dsimp only
    rw [addr, Nat.sub_sub_self haE]
    have hlt3701 : shift g < 3701 := by linarith [location g, hap.two_le]
    have hhalf : a g ≤ E / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have hle14 : E - a g ≤ 14294279 := by zify [haE]; linarith
    exact ⟨hlt3701, hap.two_le, hhalf, Nat.sub_le .., hle14, hap, hclear⟩
  have budget := prescribed_target_owner_budget (A := A) (E := E) (u := u) J
    hA (by norm_num : 3 ≤ 3701) le_rfl bank
  rw [count, ten_remaining] at budget
  have hpos : 0 < (J.filter fun j => E-(u+2*j) ∈ frameWinners A E).card := by linarith
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  exact ⟨_, (Finset.mem_filter.mp hj).2⟩

theorem goldbach_through_14294278 {E : ℕ} (h4 : 4 ≤ E) (hi : E ≤ 14294278) (he : E%2 = 0) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases old : E ≤ 13783768
  · exact goldbach_through_13783768 h4 old he
  · have hge : 13783770 ≤ E := by
      have hgt : 13783768 < E := lt_of_not_ge old
      have hne : E ≠ 13783769 := by intro h9; rw [h9] at he; norm_num at he
      rcases lt_or_ge E 13783770 with hlt | hge'
      · exact absurd (le_antisymm (Nat.lt_succ_iff.mp hlt) hgt) hne
      · exact hge'
    exact (frameWinners_nonempty_iff_goldbach (A := 30) (by norm_num) E).mp
      (peano_owner_band (by norm_num) hge (by linarith) he)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
