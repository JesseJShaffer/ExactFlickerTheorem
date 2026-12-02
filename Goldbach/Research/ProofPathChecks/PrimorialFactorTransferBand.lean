import Goldbach.Research.ProofPathChecks.SemiprimeFactorTransfers
import Mathlib.Tactic.Primality

/-! A contiguous certificate from the 399th to the 420th multiple of 13#.
Each set bit witnesses both an original prime/semiprime row and a prime pair
obtained by reflecting a factor of that very semiprime at the same target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialFactorTransferBand

open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)
open Goldbach.Research.SquareTailCoverage (pulseTrain pulseTrain_bit)
open Goldbach.Research.ProofPathChecks.SegmentedRailCoverage (segmentRay segmentRay_bit goldbach_below_twelve_million)
open Goldbach.Research.ProofPathChecks.RoughOwnerCapacity (Row)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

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
private def pb1 : List ℕ := [97, 193, 257, 353, 449, 577, 641, 673, 769, 929, 1153, 1217, 1249, 1409, 1601, 1697, 1889, 2017, 2081, 2113, 2273, 2593, 2657, 2689, 2753, 3041, 3137, 3169, 3329, 3361, 3457]
private def pb3 : List ℕ := [3, 67, 131, 163, 227, 419, 547, 643, 739, 1091, 1123, 1187, 1283, 1571, 1667, 1699, 1987, 2083, 2179, 2243, 2339, 2371, 2467, 2531, 2659, 2819, 2851, 3011, 3203, 3299, 3331, 3491]
private def pb5 : List ℕ := [5, 37, 101, 197, 229, 293, 389, 421, 613, 677, 709, 773, 997, 1061, 1093, 1381, 1637, 1669, 1733, 1861, 2053, 2213, 2309, 2341, 2437, 2693, 2789, 2917, 3109, 3301, 3461]
private def pb7 : List ℕ := [7, 71, 103, 167, 199, 263, 359, 487, 647, 743, 839, 967, 1031, 1063, 1223, 1319, 1447, 1511, 1543, 1607, 1831, 2087, 2311, 2503, 2663, 2791, 2887, 3079, 3271, 3463, 3527]
private def pb9 : List ℕ := [41, 73, 137, 233, 457, 521, 617, 809, 937, 1033, 1097, 1129, 1193, 1289, 1321, 1481, 1609, 1801, 1993, 2089, 2153, 2281, 2377, 2441, 2473, 2633, 2729, 2857, 2953, 3049, 3209, 3433, 3529]
private def pb11 : List ℕ := [11, 43, 107, 139, 331, 491, 523, 587, 619, 683, 811, 907, 971, 1163, 1259, 1291, 1451, 1483, 1579, 1867, 1931, 2027, 2251, 2347, 2411, 2539, 2699, 2731, 3019, 3083, 3307, 3371, 3467, 3499]
private def pb13 : List ℕ := [13, 109, 173, 269, 397, 461, 557, 653, 877, 941, 1069, 1229, 1453, 1549, 1613, 1709, 1741, 1901, 1933, 1997, 2029, 2221, 2381, 2477, 2797, 2861, 2957, 3181, 3373, 3469, 3533]
private def pb15 : List ℕ := [47, 79, 239, 271, 367, 431, 463, 719, 751, 911, 1039, 1103, 1231, 1327, 1423, 1487, 1583, 1871, 1999, 2063, 2287, 2351, 2383, 2447, 2543, 2671, 2767, 2927, 3023, 3119, 3343, 3407]
private def pb17 : List ℕ := [17, 113, 241, 337, 401, 433, 593, 881, 977, 1009, 1201, 1297, 1361, 1489, 1553, 1777, 1873, 2129, 2161, 2417, 2609, 2801, 2833, 2897, 3089, 3121, 3217, 3313]
private def pb19 : List ℕ := [19, 83, 179, 211, 307, 467, 499, 563, 659, 691, 787, 883, 947, 1171, 1427, 1459, 1523, 1619, 1747, 1811, 1907, 2003, 2099, 2131, 2579, 2707, 2803, 2963, 3187, 3251, 3347, 3539]
private def pb21 : List ℕ := [53, 149, 181, 277, 373, 661, 757, 821, 853, 1013, 1109, 1237, 1301, 1429, 1493, 1621, 1877, 1973, 2069, 2293, 2357, 2389, 2549, 2677, 2741, 2837, 3061, 3221, 3253, 3413, 3541]
private def pb23 : List ℕ := [23, 151, 311, 439, 503, 599, 631, 727, 823, 887, 919, 983, 1303, 1367, 1399, 1559, 1783, 1847, 1879, 2039, 2423, 2551, 2647, 2711, 2903, 2999, 3191, 3319, 3511]
private def pb25 : List ℕ := [89, 281, 313, 409, 569, 601, 761, 857, 953, 1049, 1433, 1657, 1721, 1753, 1913, 2137, 2297, 2393, 2521, 2617, 2713, 2777, 2969, 3001, 3257, 3449]
private def pb27 : List ℕ := [59, 251, 283, 347, 379, 443, 571, 827, 859, 1019, 1051, 1307, 1499, 1531, 1627, 1723, 1787, 1979, 2011, 2203, 2267, 2459, 2683, 2843, 2939, 2971, 3067, 3163, 3259, 3323, 3547]
private def pb29 : List ℕ := [29, 61, 157, 317, 349, 509, 541, 701, 733, 797, 829, 1021, 1117, 1181, 1213, 1277, 1373, 1597, 1693, 1789, 1949, 2141, 2237, 2269, 2333, 2557, 2621, 2749, 2909, 3037, 3229, 3389, 3517]
private def pb31 : List ℕ := [31, 127, 191, 223, 383, 479, 607, 863, 991, 1087, 1151, 1279, 1439, 1471, 1567, 1663, 1759, 1823, 1951, 2111, 2143, 2207, 2239, 2399, 2591, 2687, 2719, 2879, 3167, 3359, 3391]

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

private def chkP3551 (i : ℕ) : Bool :=
  !Nat.blt i 3552 || !isPrimeSqrtExec i || (bucket32 i).contains i
private theorem cp3551_0 : allTree chkP3551 8 0 = true := rfl
private theorem cp3551_1 : allTree chkP3551 8 256 = true := rfl
private theorem cp3551_2 : allTree chkP3551 8 512 = true := rfl
private theorem cp3551_3 : allTree chkP3551 8 768 = true := rfl
private theorem cp3551_4 : allTree chkP3551 8 1024 = true := rfl
private theorem cp3551_5 : allTree chkP3551 8 1280 = true := rfl
private theorem cp3551_6 : allTree chkP3551 8 1536 = true := rfl
private theorem cp3551_7 : allTree chkP3551 8 1792 = true := rfl
private theorem cp3551_8 : allTree chkP3551 8 2048 = true := rfl
private theorem cp3551_9 : allTree chkP3551 8 2304 = true := rfl
private theorem cp3551_10 : allTree chkP3551 8 2560 = true := rfl
private theorem cp3551_11 : allTree chkP3551 8 2816 = true := rfl
private theorem cp3551_12 : allTree chkP3551 8 3072 = true := rfl
private theorem cp3551_13 : allTree chkP3551 8 3328 = true := rfl

private theorem primes3551_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 3551) :
    ∃ c ∈ allBuckets32, p ∈ c := by
  have hlt : p < 3584 := lt_of_le_of_lt hle (by norm_num)
  have hc : chkP3551 p = true := by
    rcases lt_or_ge p 256 with h | h
    · exact allTree_sound chkP3551 8 0 p cp3551_0 (Nat.zero_le p) h
    · rcases lt_or_ge p 512 with h1 | h1
      · exact allTree_sound chkP3551 8 256 p cp3551_1 h h1
      · rcases lt_or_ge p 768 with h2 | h2
        · exact allTree_sound chkP3551 8 512 p cp3551_2 h1 h2
        · rcases lt_or_ge p 1024 with h3 | h3
          · exact allTree_sound chkP3551 8 768 p cp3551_3 h2 h3
          · rcases lt_or_ge p 1280 with h4 | h4
            · exact allTree_sound chkP3551 8 1024 p cp3551_4 h3 h4
            · rcases lt_or_ge p 1536 with h5 | h5
              · exact allTree_sound chkP3551 8 1280 p cp3551_5 h4 h5
              · rcases lt_or_ge p 1792 with h6 | h6
                · exact allTree_sound chkP3551 8 1536 p cp3551_6 h5 h6
                · rcases lt_or_ge p 2048 with h7 | h7
                  · exact allTree_sound chkP3551 8 1792 p cp3551_7 h6 h7
                  · rcases lt_or_ge p 2304 with h8 | h8
                    · exact allTree_sound chkP3551 8 2048 p cp3551_8 h7 h8
                    · rcases lt_or_ge p 2560 with h9 | h9
                      · exact allTree_sound chkP3551 8 2304 p cp3551_9 h8 h9
                      · rcases lt_or_ge p 2816 with h10 | h10
                        · exact allTree_sound chkP3551 8 2560 p cp3551_10 h9 h10
                        · rcases lt_or_ge p 3072 with h11 | h11
                          · exact allTree_sound chkP3551 8 2816 p cp3551_11 h10 h11
                          · rcases lt_or_ge p 3328 with h12 | h12
                            · exact allTree_sound chkP3551 8 3072 p cp3551_12 h11 h12
                            · exact allTree_sound chkP3551 8 3328 p cp3551_13 h12 hlt
  simp only [chkP3551, Bool.or_eq_true, Bool.not_eq_true'] at hc
  have hblt : Nat.blt p 3552 = true := Nat.blt_eq.mpr (Nat.lt_succ_of_le hle)
  have his : isPrimeSqrtExec p = true := (isPrimeSqrtExec_eq_true_iff_prime p).mpr hp
  rcases hc with (hc | hc) | hc
  · rw [hblt] at hc; exact Bool.noConfusion hc
  · rw [his] at hc; exact Bool.noConfusion hc
  · exact bucket32_mem_allBuckets p (List.contains_iff_mem.mp hc)

private def segmentPrimeFast (lo width : ℕ) : ℕ :=
  let window := (1 <<< width) - 1
  let hits := (3 >>> lo) ||| joinChunks (segmentRay lo width) allBuckets32
  window &&& (window ^^^ hits)

private theorem segmentPrimeFast_bit {lo width i : ℕ} (hbound : lo + width - 1 < 3552 ^ 2) :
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
          have hsq_lt : p * p < 3552 ^ 2 := lt_of_le_of_lt (le_trans hs hn_le) hbound
          have hp_lt : p < 3552 := by
            by_contra hge
            have h3552 : 3552 ≤ p := le_of_not_gt hge
            have hmul := Nat.mul_le_mul h3552 h3552
            linarith [show 3552 ^ 2 = 3552 * 3552 from by ring]
          obtain ⟨c, hcB, hpc⟩ := primes3551_complete hp (Nat.lt_succ_iff.mp hp_lt)
          exact ⟨c, hcB, p, hpc, (segmentRay_bit hp.pos hi).mpr ⟨hs, Nat.minFac_dvd n⟩⟩
      have hnotlt : ¬lo + i < 2 := by linarith
      simp [hi, hnotlt, Bool.eq_false_iff, hproper]
    · have hp : ¬(lo + i).Prime := fun h => hn h.two_le
      have hlt2 : lo + i < 2 := lt_of_not_ge hn
      simp [hi, hlt2, hp]
  · simp [hi]

private def seedX907 : List (List ℕ) := [
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109],
  [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251],
  [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401],
  [409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569],
  [571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727],
  [733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887],
  [907]]
private def seedB67 : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private theorem seedX907_prime_chk : seedX907.all (fun c => c.all (fun p => Nat.ble 11 p && Nat.ble p 907 && isPrimeSqrtExec p)) = true := rfl
private theorem seedB67_prime_chk : seedB67.all (fun p => Nat.ble 11 p && Nat.ble p 67 && isPrimeSqrtExec p) = true := rfl

private def transferMaskFast (lo width : ℕ) : ℕ :=
  let pad := 907 * 67
  let primes := segmentPrimeFast (lo - pad) (width + pad)
  joinChunks (fun x =>
    (primes >>> (pad - x)) &&&
      joinList (fun b => if b == x then 0 else primes >>> (pad - x * b)) seedB67) seedX907

private theorem mask_receipt_fast {lo width i : ℕ} (hl : 2 * (907 * 67) < lo)
    (hbound : (lo - 907 * 67) + (width + 907 * 67) - 1 < 3552 ^ 2)
    (hbit : (transferMaskFast lo width).testBit i = true) :
    ∃ x b : ℕ, x.Prime ∧ b.Prime ∧ 11 ≤ x ∧ 11 ≤ b ∧ x ≠ b ∧ x ≤ 907 ∧ b ≤ 67 ∧
      (lo + i - x).Prime ∧ (lo + i - x * b).Prime := by
  rw [transferMaskFast, joinChunks_bit] at hbit
  obtain ⟨c, hc, x, hx, hxb⟩ := hbit
  have hcx := List.all_eq_true.mp (List.all_eq_true.mp seedX907_prime_chk c hc) x hx
  simp only [Bool.and_eq_true, Nat.ble_eq, isPrimeSqrtExec_eq_true_iff_prime] at hcx
  obtain ⟨⟨hlx, hxB⟩, hpx⟩ := hcx
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, segmentPrimeFast_bit hbound] at hxb
  obtain ⟨⟨_, hpx'⟩, hb'⟩ := hxb
  rw [joinList_bit] at hb'
  obtain ⟨b, hb, hpb'⟩ := hb'
  have hcb := List.all_eq_true.mp seedB67_prime_chk b hb
  simp only [Bool.and_eq_true, Nat.ble_eq, isPrimeSqrtExec_eq_true_iff_prime] at hcb
  obtain ⟨⟨hlb, hbB⟩, hpb⟩ := hcb
  by_cases heq : b = x
  · simp [heq] at hpb'
  · simp only [beq_iff_eq, heq, ↓reduceIte, Nat.testBit_shiftRight,
      segmentPrimeFast_bit hbound] at hpb'
    obtain ⟨_, hp⟩ := hpb'
    have hd : x * b ≤ 907 * 67 := Nat.mul_le_mul hxB hbB
    have hx_le : x ≤ 907 * 67 := le_trans hxB (by norm_num)
    have hlo_sub : lo - 907 * 67 + (907 * 67 - x + i) = lo + i - x := by
      have h1 : 907 * 67 ≤ lo := by linarith
      have h2 : x ≤ lo + i := by linarith
      zify [h2, h1, hx_le, le_trans hx_le h1]; linarith
    have hlo_sub2 : lo - 907 * 67 + (907 * 67 - x * b + i) = lo + i - x * b := by
      have h1 : 907 * 67 ≤ lo := by linarith
      have h2 : x * b ≤ lo + i := by linarith
      zify [h2, h1, hd, le_trans hd h1]; linarith
    rw [hlo_sub] at hpx'
    rw [hlo_sub2] at hp
    exact ⟨x, b, hpx, hpb, hlx, hlb, Ne.symm heq, hxB, hbB, hpx', hp⟩

private def evenMaskFast (width : ℕ) : ℕ :=
  ((1 <<< width) - 1) &&& pulseTrain 2 (width.log2 + 1)

private theorem even_bit_fast {width i : ℕ} (hi : i < width) (he : 2 ∣ i) :
    (evenMaskFast width).testBit i = true := by
  have hpow : (1 : ℕ) <<< width = 2 ^ width := Nat.one_shiftLeft width
  rw [evenMaskFast, hpow, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    pulseTrain_bit (by norm_num : 0 < 2)]
  have hh := Nat.lt_log2_self (n := width)
  exact ⟨decide_eq_true hi, he, lt_trans hi (lt_of_lt_of_le hh (Nat.le_mul_of_pos_left _ (by norm_num)))⟩

private theorem band_chk_0 : ((transferMaskFast 11981970 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_1 : ((transferMaskFast 12014738 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_2 : ((transferMaskFast 12047506 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_3 : ((transferMaskFast 12080274 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_4 : ((transferMaskFast 12113042 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_5 : ((transferMaskFast 12145810 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_6 : ((transferMaskFast 12178578 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_7 : ((transferMaskFast 12211346 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_8 : ((transferMaskFast 12244114 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_9 : ((transferMaskFast 12276882 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_10 : ((transferMaskFast 12309650 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_11 : ((transferMaskFast 12342418 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_12 : ((transferMaskFast 12375186 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_13 : ((transferMaskFast 12407954 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_14 : ((transferMaskFast 12440722 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_15 : ((transferMaskFast 12473490 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_16 : ((transferMaskFast 12506258 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_17 : ((transferMaskFast 12539026 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_18 : ((transferMaskFast 12571794 32768 &&& evenMaskFast 32768) == evenMaskFast 32768) = true := rfl
private theorem band_chk_19 : ((transferMaskFast 12604562 8038 &&& evenMaskFast 8038) == evenMaskFast 8038) = true := rfl

private theorem transfer_band_covered {E : ℕ} (hl : 399 * 30030 ≤ E) (hh : E < 420 * 30030)
    (he : E % 2 = 0) :
    ∃ x b : ℕ, x.Prime ∧ b.Prime ∧ 11 ≤ x ∧ 11 ≤ b ∧ x ≠ b ∧ x ≤ 907 ∧ b ≤ 67 ∧
      (E - x).Prime ∧ (E - x * b).Prime := by
  rcases lt_or_ge E 12309650 with hlt_10 | hge_10
  · rcases lt_or_ge E 12145810 with hlt_5 | hge_5
    · rcases lt_or_ge E 12047506 with hlt_2 | hge_2
      · rcases lt_or_ge E 12014738 with hlt_1 | hge_1
        · let i := E - 11981970
          have hle : 11981970 ≤ E := by linarith
          have hE : 11981970 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 11981970 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_0)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
        · let i := E - 12014738
          have hle : 12014738 ≤ E := by linarith
          have hE : 12014738 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12014738 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_1)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
      · rcases lt_or_ge E 12080274 with hlt_3 | hge_3
        · let i := E - 12047506
          have hle : 12047506 ≤ E := by linarith
          have hE : 12047506 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12047506 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_2)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
        · rcases lt_or_ge E 12113042 with hlt_4 | hge_4
          · let i := E - 12080274
            have hle : 12080274 ≤ E := by linarith
            have hE : 12080274 + i = E := Nat.add_sub_cancel' hle
            have hi : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12080274 i 2
              rw [hE, he] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_3)
            change (_ &&& evenMaskFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
            obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
            rw [hE] at hxp hap
            exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
          · let i := E - 12113042
            have hle : 12113042 ≤ E := by linarith
            have hE : 12113042 + i = E := Nat.add_sub_cancel' hle
            have hi : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12113042 i 2
              rw [hE, he] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_4)
            change (_ &&& evenMaskFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
            obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
            rw [hE] at hxp hap
            exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
    · rcases lt_or_ge E 12211346 with hlt_7 | hge_7
      · rcases lt_or_ge E 12178578 with hlt_6 | hge_6
        · let i := E - 12145810
          have hle : 12145810 ≤ E := by linarith
          have hE : 12145810 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12145810 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_5)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
        · let i := E - 12178578
          have hle : 12178578 ≤ E := by linarith
          have hE : 12178578 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12178578 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_6)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
      · rcases lt_or_ge E 12244114 with hlt_8 | hge_8
        · let i := E - 12211346
          have hle : 12211346 ≤ E := by linarith
          have hE : 12211346 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12211346 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_7)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
        · rcases lt_or_ge E 12276882 with hlt_9 | hge_9
          · let i := E - 12244114
            have hle : 12244114 ≤ E := by linarith
            have hE : 12244114 + i = E := Nat.add_sub_cancel' hle
            have hi : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12244114 i 2
              rw [hE, he] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_8)
            change (_ &&& evenMaskFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
            obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
            rw [hE] at hxp hap
            exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
          · let i := E - 12276882
            have hle : 12276882 ≤ E := by linarith
            have hE : 12276882 + i = E := Nat.add_sub_cancel' hle
            have hi : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12276882 i 2
              rw [hE, he] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_9)
            change (_ &&& evenMaskFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
            obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
            rw [hE] at hxp hap
            exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
  · rcases lt_or_ge E 12473490 with hlt_15 | hge_15
    · rcases lt_or_ge E 12375186 with hlt_12 | hge_12
      · rcases lt_or_ge E 12342418 with hlt_11 | hge_11
        · let i := E - 12309650
          have hle : 12309650 ≤ E := by linarith
          have hE : 12309650 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12309650 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_10)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
        · let i := E - 12342418
          have hle : 12342418 ≤ E := by linarith
          have hE : 12342418 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12342418 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_11)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
      · rcases lt_or_ge E 12407954 with hlt_13 | hge_13
        · let i := E - 12375186
          have hle : 12375186 ≤ E := by linarith
          have hE : 12375186 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12375186 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_12)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
        · rcases lt_or_ge E 12440722 with hlt_14 | hge_14
          · let i := E - 12407954
            have hle : 12407954 ≤ E := by linarith
            have hE : 12407954 + i = E := Nat.add_sub_cancel' hle
            have hi : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12407954 i 2
              rw [hE, he] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_13)
            change (_ &&& evenMaskFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
            obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
            rw [hE] at hxp hap
            exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
          · let i := E - 12440722
            have hle : 12440722 ≤ E := by linarith
            have hE : 12440722 + i = E := Nat.add_sub_cancel' hle
            have hi : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12440722 i 2
              rw [hE, he] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_14)
            change (_ &&& evenMaskFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
            obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
            rw [hE] at hxp hap
            exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
    · rcases lt_or_ge E 12539026 with hlt_17 | hge_17
      · rcases lt_or_ge E 12506258 with hlt_16 | hge_16
        · let i := E - 12473490
          have hle : 12473490 ≤ E := by linarith
          have hE : 12473490 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12473490 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_15)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
        · let i := E - 12506258
          have hle : 12506258 ≤ E := by linarith
          have hE : 12506258 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12506258 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_16)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
      · rcases lt_or_ge E 12571794 with hlt_18 | hge_18
        · let i := E - 12539026
          have hle : 12539026 ≤ E := by linarith
          have hE : 12539026 + i = E := Nat.add_sub_cancel' hle
          have hi : i < 32768 := by linarith
          have hei : 2 ∣ i := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have hm := Nat.add_mod 12539026 i 2
            rw [hE, he] at hm; norm_num at hm; exact hm.symm
          have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_17)
          change (_ &&& evenMaskFast 32768).testBit i = _ at eq
          rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
          obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
          rw [hE] at hxp hap
          exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
        · rcases lt_or_ge E 12604562 with hlt_19 | hge_19
          · let i := E - 12571794
            have hle : 12571794 ≤ E := by linarith
            have hE : 12571794 + i = E := Nat.add_sub_cancel' hle
            have hi : i < 32768 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12571794 i 2
              rw [hE, he] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_18)
            change (_ &&& evenMaskFast 32768).testBit i = _ at eq
            rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
            obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
            rw [hE] at hxp hap
            exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩
          · let i := E - 12604562
            have hle : 12604562 ≤ E := by linarith
            have hE : 12604562 + i = E := Nat.add_sub_cancel' hle
            have hi : i < 8038 := by linarith
            have hei : 2 ∣ i := by
              rw [Nat.dvd_iff_mod_eq_zero]
              have hm := Nat.add_mod 12604562 i 2
              rw [hE, he] at hm; norm_num at hm; exact hm.symm
            have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp band_chk_19)
            change (_ &&& evenMaskFast 8038).testBit i = _ at eq
            rw [Nat.testBit_and, even_bit_fast hi hei, Bool.and_true] at eq
            obtain ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩ := mask_receipt_fast (by norm_num) (by norm_num) eq
            rw [hE] at hxp hap
            exact ⟨x, b, hx, hb, hlx, hlb, hne, hxB, hbB, hxp, hap⟩

theorem transfer_band {A E : ℕ} (hA : 0<A) (hl : 399*30030≤E) (hh : E<420*30030) (he : E%2=0) :
    ∃ a q r x : ℕ, Row E 11 a q r ∧ (x=q ∨ x=r) ∧ x≤907 ∧ x∈frameWinners A E := by
  obtain ⟨x,b,hx,hb,hlx,hlb,hne,hxB,hbB,hxp,hap⟩ := transfer_band_covered hl hh he
  have hd : x*b≤907*67 := Nat.mul_le_mul hxB hbB
  have hE : 2*(907*67) < E := by linarith
  have hxb_le : x*b ≤ E := by linarith
  have hx_le : x ≤ E / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
  have hpos := Nat.mul_pos hx.pos hb.pos
  let a := E-x*b
  have hsum : a+x*b=E := Nat.sub_add_cancel hxb_le
  have hunit : ¬a∣E := by
    rw [← hsum,Nat.dvd_add_right (dvd_refl a)]
    intro h
    have hle := Nat.le_of_dvd hpos h
    have ha_gt : x*b < a := by dsimp [a]; linarith
    linarith
  have winner : x∈frameWinners A E :=
    (mem_frameWinners hA).mpr ⟨⟨hx.two_le,hx_le⟩,hx,hxp⟩
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact ⟨a,x,b,x,⟨hap,hunit,hx,hb,hlx,hlt,hsum⟩,Or.inl rfl,hxB,winner⟩
  · exact ⟨a,b,x,x,⟨hap,hunit,hb,hx,hlb,hgt,by simpa [Nat.mul_comm] using hsum⟩,Or.inr rfl,hxB,winner⟩

theorem goldbach_below_12612600 {E : ℕ} (hl : 4≤E) (hh : E<12612600) (he : E%2=0) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases h : E<12000000
  · exact goldbach_below_twelve_million hl he h
  · have hge : 399*30030 ≤ E := le_trans (by norm_num) (le_of_not_gt h)
    obtain ⟨_,_,_,x,_,_,_,hw⟩ := transfer_band (A := 30030) (by norm_num) hge hh he
    exact (frameWinners_nonempty_iff_goldbach (by norm_num : 0<30030) E).mp ⟨x,hw⟩

open ExactFlickerGeneralizedGoldbachBinary

theorem binary_goldbach_from_activation_above_6306299 (h : MidpointWaveActivationAbove 6306299) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_from_wave_activation_and_ftdm_selector (A := 1) (W := 1) le_rfl Nat.one_pos _ h
  intro M h2 hM
  have h1 : 4 ≤ 2 * M := by linarith
  have h2' : 2 * M < 12612600 := by linarith
  exact goldbach_below_12612600 h1 h2' (Nat.mul_mod_right 2 M)

private def nthOr (d : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthOr d xs n
private def gap13Divs : List ℕ := [2, 3, 2, 281, 2, 131, 2, 3, 2, 13, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 71, 2, 107, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3, 2, 109, 2, 23, 2, 3, 2, 61, 2, 5, 2, 3, 2, 941, 2, 17, 2, 3, 2, 5, 2, 313, 2, 3, 2, 37, 2, 1801, 2, 3, 2, 3203, 2, 7, 2, 3, 2, 31, 2, 5, 2]
private def gap5Divs : List ℕ := [2, 3, 2, 5, 2, 643, 2, 3, 2, 43, 2, 229, 2, 3, 2, 7, 2, 23, 2, 3, 2, 67, 2, 5, 2, 3, 2, 97, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 19, 2, 103, 2, 3, 2, 53, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 1319, 2, 3, 2, 827, 2, 7, 2, 3, 2, 37, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3, 2, 1237, 2, 313, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 59, 2, 3, 2, 131, 2, 1999, 2, 3, 2, 13, 2, 5, 2]

private def gapCheck (lo len : ℕ) (divs : List ℕ) (i : ℕ) : Bool :=
  !Nat.blt i len ||
    let d := nthOr 0 divs i
    Nat.ble 2 d && Nat.blt d (lo + i) && ((lo + i) % d == 0)

private theorem gap13_0 : allTree (gapCheck (12072060 - 22) 79 gap13Divs) 6 0 = true := rfl
private theorem gap13_1 : allTree (gapCheck (12072060 - 22) 79 gap13Divs) 4 64 = true := rfl
private theorem gap5_0 : allTree (gapCheck (12415740 - 58) 115 gap5Divs) 6 0 = true := rfl
private theorem gap5_1 : allTree (gapCheck (12415740 - 58) 115 gap5Divs) 6 64 = true := rfl

private theorem gap13_not_prime {i : ℕ} (hi : i < 79) : ¬(12072060 - 22 + i).Prime := by
  have hc : gapCheck (12072060 - 22) 79 gap13Divs i = true := by
    rcases lt_or_ge i 64 with h1 | h1
    · exact allTree_sound _ 6 0 i gap13_0 (Nat.zero_le i) h1
    · exact allTree_sound _ 4 64 i gap13_1 h1 (by linarith)
  simp only [gapCheck, Nat.blt_eq.mpr hi, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hc
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hc.2) hc.1.1 hc.1.2

private theorem gap5_not_prime {i : ℕ} (hi : i < 115) : ¬(12415740 - 58 + i).Prime := by
  have hc : gapCheck (12415740 - 58) 115 gap5Divs i = true := by
    rcases lt_or_ge i 64 with h1 | h1
    · exact allTree_sound _ 6 0 i gap5_0 (Nat.zero_le i) h1
    · exact allTree_sound _ 6 64 i gap5_1 h1 (by linarith)
  simp only [gapCheck, Nat.blt_eq.mpr hi, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hc
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hc.2) hc.1.1 hc.1.2

/-- All thirty even offsets in each of these primorial-anchored cells have a
factor-transfer witness. Every possible small summand through H misses there. -/
theorem two_clipped_cells {A base H E : ℕ} (hA : 0<A)
    (cell : (base=402*30030 ∧ H=22) ∨ (base=413858*30 ∧ H=58))
    (hl : base≤E) (hu : E≤base+58) (he : E%2=0) :
    (∀ x≤H, x∉frameWinners A E) ∧
      ∃ a q r x : ℕ, Row E 11 a q r ∧ (x=q ∨ x=r) ∧ H<x ∧ x≤907 ∧ x∈frameWinners A E := by
  have miss : ∀ x≤H, x∉frameWinners A E := by
    intro x hx hit
    obtain ⟨⟨hx2, _⟩, _, hp⟩ := (mem_frameWinners hA).mp hit
    rcases cell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let i := E - x - (402 * 30030 - 22)
      have heq : 12072060 - 22 + i = E - x := by
        dsimp [i]
        have h1 : 402 * 30030 - 22 ≤ E - x := by
          have h22 : 22 ≤ 402 * 30030 := by norm_num
          have hxe : x ≤ E := by linarith
          zify [hxe, h22]; linarith
        calc 12072060 - 22 + (E - x - (402 * 30030 - 22))
            = (402 * 30030 - 22) + (E - x - (402 * 30030 - 22)) := rfl
          _ = E - x := Nat.add_sub_cancel' h1
      have hi : i < 79 := by
        dsimp [i]
        have hxe : x ≤ E := by linarith
        have h1 : 12072060 - 22 ≤ E - x := by zify [hxe]; linarith
        zify [h1, hxe]; linarith
      rw [← heq] at hp
      exact gap13_not_prime hi hp
    · let i := E - x - (413858 * 30 - 58)
      have heq : 12415740 - 58 + i = E - x := by
        dsimp [i]
        have h1 : 413858 * 30 - 58 ≤ E - x := by
          have h58 : 58 ≤ 413858 * 30 := by norm_num
          have hxe : x ≤ E := by linarith
          zify [hxe, h58]; linarith
        calc 12415740 - 58 + (E - x - (413858 * 30 - 58))
            = (413858 * 30 - 58) + (E - x - (413858 * 30 - 58)) := rfl
          _ = E - x := Nat.add_sub_cancel' h1
      have hi : i < 115 := by
        dsimp [i]
        have hxe : x ≤ E := by linarith
        have h1 : 12415740 - 58 ≤ E - x := by zify [hxe]; linarith
        zify [h1, hxe]; linarith
      rw [← heq] at hp
      exact gap5_not_prime hi hp
  have hl' : 399 * 30030 ≤ E := by rcases cell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hh' : E < 420 * 30030 := by rcases cell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  obtain ⟨a,q,r,x,row,hx,h907,win⟩ := transfer_band hA hl' hh' he
  have hgt : H < x := by
    by_contra! hle
    exact miss x hle win
  exact ⟨miss,a,q,r,x,row,hx,hgt,h907,win⟩

/-- The left side of the 2310-cut at 18,893,490 supplies this rail-8 row.
Both factors clear source 3. Only the LPF transfer survives the square tail. -/
theorem rail_eight_factor_receipt {A : ℕ} (hA : 0<A) :
    Row 37787012 9 18891559 103 183451 ∧
    103 ∈ frameWinners A 37787012 ∧ 183451 ∉ frameWinners A 37787012 := by
  have p103 : Nat.Prime 103 := by norm_num
  have p183451 : Nat.Prime 183451 := by
    primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2, 13, 47]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 1223]}])
  have p18891559 : Nat.Prime 18891559 := by
    primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 3, 223]},
      .lucas {root := 2, primeFactors := [2, 2677]},
      .lucas {root := 2, primeFactors := [2, 10709]},
      .lucas {root := 3, primeFactors := [2, 3, 7, 21419]}])
  have p37786909 : Nat.Prime (37787012 - 103) := by
    change Nat.Prime 37786909
    primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 5, 29, 61]},
      .lucas {root := 2, primeFactors := [2, 3, 89, 35381]}])
  have hndvd : ¬18891559 ∣ 37787012 := by norm_num
  refine ⟨⟨p18891559, hndvd, p103, p183451, by norm_num, by norm_num, by norm_num⟩,
    (mem_frameWinners hA).mpr ⟨⟨by norm_num, by norm_num⟩, p103, p37786909⟩, ?_⟩
  intro hw
  have hp := ((mem_frameWinners hA).mp hw).2.2
  have hd : 2161 ∣ 37787012 - 183451 := by norm_num
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num at h

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.PrimorialFactorTransferBand
