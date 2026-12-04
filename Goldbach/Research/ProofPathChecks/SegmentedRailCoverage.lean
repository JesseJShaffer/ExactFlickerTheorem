import Goldbach.Research.ProofPathChecks.RailCellMoments
import Goldbach.Research.ProofPathChecks.CenteredCompetingCap

/-! Square-onset pulses on translated physical intervals. The short lower prime set
is shared by all thirty offsets in each cell and all cells in its scale band. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SegmentedRailCoverage

open Goldbach.Research.SquareTailCoverage
  (pulseTrain pulseTrain_bit sources mem_sources joinRays joinRays_bit goldbach_through_4194304)
open Goldbach.Research.ProofPathChecks.RailCellMoments (placedRows mem_placed centered_margin_of_placed)
open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments (centeredMargin goldbach_of_centered_margin)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

private def phase (m d : ℕ) := (d-m%d)%d

private theorem first_phase {d : ℕ} (hd : 0<d) (m : ℕ) :
    phase m d < d ∧ d ∣ m+phase m d := by
  have hr := Nat.mod_lt m hd
  refine ⟨Nat.mod_lt _ hd,?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases hz : m%d=0
  · simp [phase,hz]
  · have hpos : 0 < m % d := Nat.pos_of_ne_zero hz
    have hh : d-m%d<d := Nat.sub_lt hd hpos
    simp [phase, Nat.mod_eq_of_lt hh, Nat.add_sub_of_le hr.le]

private theorem phase_repeat {d : ℕ} (hd : 0<d) (m i : ℕ) :
    phase m d ≤ i ∧ d ∣ i - phase m d ↔ d ∣ m+i := by
  obtain ⟨hsmall,hfirst⟩ := first_phase hd m
  constructor
  · rintro ⟨h,hh⟩
    have heq : m + phase m d + (i - phase m d) = m + i := by
      rw [Nat.add_assoc, Nat.add_sub_cancel' h]
    exact heq ▸ dvd_add hfirst hh
  · intro h
    have hle : phase m d ≤ i := by
      by_contra! hbad
      have hh := Nat.dvd_sub hfirst h
      rw [Nat.add_sub_add_left] at hh
      have hpos : 0 < phase m d - i := Nat.sub_pos_of_lt hbad
      have hle_d := Nat.le_of_dvd hpos hh
      have hsub_le : phase m d - i ≤ phase m d := Nat.sub_le _ _
      exact absurd (lt_of_le_of_lt (le_trans hle_d hsub_le) hsmall) (lt_irrefl d)
    exact ⟨hle,by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h hfirst⟩

def segmentRay (lo width d : ℕ) : ℕ :=
  let m := max lo (d*d)
  pulseTrain d ((width/d).log2+1) <<< (m-lo+phase m d)

theorem segmentRay_bit {lo width d i : ℕ} (hd : 0<d) (hi : i<width) :
    (segmentRay lo width d).testBit i=true ↔ d*d≤lo+i ∧ d∣lo+i := by
  let m := max lo (d*d)
  have hm : lo≤m := le_max_left _ _
  have hs : d*d≤m := le_max_right _ _
  have hbound : width < d * 2^((width/d).log2+1) := by
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_log2_self (n := width/d))
  rw [segmentRay, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, pulseTrain_bit hd]
  change (m-lo+phase m d ≤ i ∧ d ∣ i-(m-lo+phase m d) ∧ _) ↔ _
  constructor
  · rintro ⟨hstart,hdiv,_⟩
    have hmlo : m - lo ≤ i := le_trans (Nat.le_add_right _ _) hstart
    have hg : m + (i - (m - lo)) = lo + i := by
      calc m + (i - (m - lo)) = (lo + (m - lo)) + (i - (m - lo)) := by rw [Nat.add_sub_cancel' hm]
        _ = lo + ((m - lo) + (i - (m - lo))) := Nat.add_assoc _ _ _
        _ = lo + i := by rw [Nat.add_sub_cancel' hmlo]
    rw [← hg]
    have hph : phase m d ≤ i - (m - lo) := Nat.le_sub_of_add_le' hstart
    have hdvd : d ∣ (i - (m - lo)) - phase m d := by rwa [Nat.sub_sub]
    exact ⟨le_trans hs (Nat.le_add_right _ _), (phase_repeat hd m _).mp ⟨hph, hdvd⟩⟩
  · rintro ⟨hlo,hdiv⟩
    have hmle : m ≤ lo + i := max_le (Nat.le_add_right lo i) hlo
    have hmlo : m - lo ≤ i := Nat.sub_le_of_le_add ((Nat.add_comm lo i) ▸ hmle)
    have he : m + (i - (m - lo)) = lo + i := by
      calc m + (i - (m - lo)) = (lo + (m - lo)) + (i - (m - lo)) := by rw [Nat.add_sub_cancel' hm]
        _ = lo + ((m - lo) + (i - (m - lo))) := Nat.add_assoc _ _ _
        _ = lo + i := by rw [Nat.add_sub_cancel' hmlo]
    rw [← he] at hdiv
    obtain ⟨hph,hh⟩ := (phase_repeat hd _ _).mpr hdiv
    have hstart : m - lo + phase m d ≤ i :=
      Nat.add_comm (m - lo) (phase m d) ▸ Nat.add_le_of_le_sub hmlo hph
    refine ⟨hstart, ?_, ?_⟩
    · rwa [Nat.sub_sub] at hh
    · exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans hi hbound)

def segmentPrime (lo width : ℕ) : ℕ :=
  let window := 2^width-1
  let hits := (3 >>> lo) ||| joinRays (sources (lo+width-1).sqrt) (segmentRay lo width)
  window &&& (window ^^^ hits)

/-- Every address, including zero, one and the prime source itself, has its usual prime bit. -/
theorem segmentPrime_bit (lo width i : ℕ) :
    (segmentPrime lo width).testBit i=true ↔ i<width ∧ (lo+i).Prime := by
  have low := Nat.testBit_two_pow_sub_one 2 (lo + i); rw [show 2 ^ 2 - 1 = 3 by norm_num] at low
  rw [segmentPrime, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    low, Nat.testBit_two_pow_sub_one]
  by_cases hi : i<width
  · by_cases hn : 2≤lo+i
    · have hproper : (joinRays (sources (lo+width-1).sqrt) (segmentRay lo width)).testBit i=true ↔
          ¬(lo+i).Prime := by
        rw [joinRays_bit]
        constructor
        · rintro ⟨p,hp,hh⟩ hpr
          have pp := (mem_sources.mp hp).2
          obtain ⟨hs,hd⟩ := (segmentRay_bit pp.pos hi).mp hh
          have he := (Nat.prime_dvd_prime_iff_eq pp hpr).mp hd
          have hlt : p<p*p := by nlinarith [pp.two_le]
          linarith
        · intro hc
          let n := lo+i
          have hn2 : n ≠ 1 := by dsimp [n]; linarith
          let p := n.minFac
          have hp : p.Prime := Nat.minFac_prime hn2
          have hn0 : 0<n := by dsimp [n]; linarith
          have hnc : ¬n.Prime := hc
          have hs : p*p≤n := by simpa only [p,sq] using Nat.minFac_sq_le_self hn0 hnc
          have hn_le : n ≤ lo+width-1 := by
            have h1 : lo+i+1 ≤ lo+width := Nat.add_le_add_left hi lo
            exact Nat.le_sub_of_add_le h1
          have hb : p≤(lo+width-1).sqrt := Nat.le_sqrt.mpr (le_trans hs hn_le)
          exact ⟨p,mem_sources.mpr ⟨hb,hp⟩,(segmentRay_bit hp.pos hi).mpr ⟨hs,Nat.minFac_dvd n⟩⟩
      have hnotlt : ¬ lo + i < 2 := Nat.not_lt.mpr hn
      simp [hi, hnotlt, Bool.eq_false_iff, hproper]
    · have hp : ¬(lo+i).Prime := fun h => hn h.two_le
      simp [hi, lt_of_not_ge hn, hp]
  · simp [hi]

def segmentPairs (L U lowerWidth upperWidth : ℕ) : ℕ :=
  let lower := segmentPrime L lowerWidth
  let upper := segmentPrime U upperWidth
  joinRays ((List.range lowerWidth).filter (fun a => lower.testBit a)) (fun a => upper <<< a)

theorem segmentPairs_bit (L U l u n : ℕ) :
    (segmentPairs L U l u).testBit n=true ↔ ∃ i, i<l ∧ (L+i).Prime ∧
      i≤n ∧ n-i<u ∧ (U+(n-i)).Prime := by
  simp only [segmentPairs,joinRays_bit,List.mem_filter,List.mem_range,segmentPrime_bit,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi,_,hp⟩,hn,hg,hq⟩
    exact ⟨i,hi,hp,hn,hg,hq⟩
  · rintro ⟨i,hi,hp,hn,hg,hq⟩
    exact ⟨i,⟨hi,hi,hp⟩,hn,hg,hq⟩

private def targetBits (skip count : ℕ) :=
  ((2^(2*count)-1) &&& pulseTrain 2 (count.log2+1)) <<< skip

private theorem target_bit {j count : ℕ} (hj : j<count) (s : ℕ) :
    (targetBits s count).testBit (s+2*j)=true := by
  have hl := Nat.lt_log2_self (n := count)
  have hlt : j < 2 ^ (count.log2 + 1) := lt_trans hj hl
  simp [targetBits, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    pulseTrain_bit (by norm_num : 0<2), hj, hlt]

def coversCells (Y Z : ℕ) : Bool :=
  let count := 30*(Z-Y)
  let mask := segmentPairs (9*Y) (51*Y-4096) 4096 (4096+2*count)
  let required := targetBits 4096 count
  (mask &&& required) == required

theorem placed_of_coverage {Y Z E A : ℕ} (hA : 0<A) (hy : 4096≤Y)
    (hk : 60*Y≤E) (hk' : E<60*Z) (he : E%2=0) (hc : coversCells Y Z=true) :
    (placedRows A Y (E/60) (E%60)).Nonempty := by
  let j := (E-60*Y)/2
  have hE_even : (E - 60 * Y) % 2 = 0 := by
    have h60 : (60 * Y) % 2 = 0 := by
      rw [show 60 * Y = 2 * (30 * Y) by ring, Nat.mul_mod_right]
    have hm := Nat.add_mod (60 * Y) (E - 60 * Y) 2
    rw [Nat.add_sub_cancel' hk, he, h60] at hm
    norm_num at hm; exact hm.symm
  have h2j : 2 * j = E - 60 * Y := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hE_even)
  have hj : j<30*(Z-Y) := by
    have hlt : 2 * j < 2 * (30 * (Z - Y)) := by
      rw [h2j, show 2 * (30 * (Z - Y)) = 60 * (Z - Y) by ring, Nat.mul_sub_left_distrib]
      exact Nat.sub_lt_sub_right hk hk'
    linarith
  have hw := target_bit hj 4096
  have hh := congrArg (fun m : ℕ => m.testBit (4096+2*j)) (beq_iff_eq.mp hc)
  change (_ &&& targetBits 4096 (30*(Z-Y))).testBit _ = _ at hh
  rw [Nat.testBit_and,hw,Bool.and_true] at hh
  obtain ⟨i,hi,hp,hij,_,hq⟩ := (segmentPairs_bit ..).mp hh
  have hdiv : Y ≤ E / 60 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
  have hrem : 60 * (E / 60) + E % 60 = E := Nat.div_add_mod E 60
  have heq : 60*(E/60)+E%60-(9*Y+i) = 51*Y-4096+(4096+2*j-i) := by
    rw [hrem]
    have hle1 : 9*Y+i ≤ E := by linarith
    have hle2 : 4096 ≤ 51*Y := by linarith
    have hle3 : i ≤ 4096 + 2*j := hij
    have h2j' : 2 * j + 60 * Y = E := by rw [h2j, Nat.sub_add_cancel hk]
    zify [hle1, hle2, hle3]
    linarith [h2j']
  refine ⟨9*Y+i,(mem_placed hA hdiv).mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,by linarith⟩,hp,?_⟩⟩
  change Nat.Prime (51*Y-4096+(4096+2*j-i)) at hq
  rwa [heq]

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
private def pb1 : List ℕ := [97, 193, 257, 353, 449, 577, 641, 673, 769, 929, 1153, 1217, 1249, 1409, 1601, 1697, 1889, 2017, 2081, 2113, 2273, 2593, 2657, 2689, 2753, 3041, 3137, 3169]
private def pb3 : List ℕ := [3, 67, 131, 163, 227, 419, 547, 643, 739, 1091, 1123, 1187, 1283, 1571, 1667, 1699, 1987, 2083, 2179, 2243, 2339, 2371, 2467, 2531, 2659, 2819, 2851, 3011, 3203]
private def pb5 : List ℕ := [5, 37, 101, 197, 229, 293, 389, 421, 613, 677, 709, 773, 997, 1061, 1093, 1381, 1637, 1669, 1733, 1861, 2053, 2213, 2309, 2341, 2437, 2693, 2789, 2917, 3109]
private def pb7 : List ℕ := [7, 71, 103, 167, 199, 263, 359, 487, 647, 743, 839, 967, 1031, 1063, 1223, 1319, 1447, 1511, 1543, 1607, 1831, 2087, 2311, 2503, 2663, 2791, 2887, 3079, 3271]
private def pb9 : List ℕ := [41, 73, 137, 233, 457, 521, 617, 809, 937, 1033, 1097, 1129, 1193, 1289, 1321, 1481, 1609, 1801, 1993, 2089, 2153, 2281, 2377, 2441, 2473, 2633, 2729, 2857, 2953, 3049, 3209]
private def pb11 : List ℕ := [11, 43, 107, 139, 331, 491, 523, 587, 619, 683, 811, 907, 971, 1163, 1259, 1291, 1451, 1483, 1579, 1867, 1931, 2027, 2251, 2347, 2411, 2539, 2699, 2731, 3019, 3083]
private def pb13 : List ℕ := [13, 109, 173, 269, 397, 461, 557, 653, 877, 941, 1069, 1229, 1453, 1549, 1613, 1709, 1741, 1901, 1933, 1997, 2029, 2221, 2381, 2477, 2797, 2861, 2957, 3181]
private def pb15 : List ℕ := [47, 79, 239, 271, 367, 431, 463, 719, 751, 911, 1039, 1103, 1231, 1327, 1423, 1487, 1583, 1871, 1999, 2063, 2287, 2351, 2383, 2447, 2543, 2671, 2767, 2927, 3023, 3119]
private def pb17 : List ℕ := [17, 113, 241, 337, 401, 433, 593, 881, 977, 1009, 1201, 1297, 1361, 1489, 1553, 1777, 1873, 2129, 2161, 2417, 2609, 2801, 2833, 2897, 3089, 3121, 3217]
private def pb19 : List ℕ := [19, 83, 179, 211, 307, 467, 499, 563, 659, 691, 787, 883, 947, 1171, 1427, 1459, 1523, 1619, 1747, 1811, 1907, 2003, 2099, 2131, 2579, 2707, 2803, 2963, 3187, 3251]
private def pb21 : List ℕ := [53, 149, 181, 277, 373, 661, 757, 821, 853, 1013, 1109, 1237, 1301, 1429, 1493, 1621, 1877, 1973, 2069, 2293, 2357, 2389, 2549, 2677, 2741, 2837, 3061, 3221, 3253]
private def pb23 : List ℕ := [23, 151, 311, 439, 503, 599, 631, 727, 823, 887, 919, 983, 1303, 1367, 1399, 1559, 1783, 1847, 1879, 2039, 2423, 2551, 2647, 2711, 2903, 2999, 3191]
private def pb25 : List ℕ := [89, 281, 313, 409, 569, 601, 761, 857, 953, 1049, 1433, 1657, 1721, 1753, 1913, 2137, 2297, 2393, 2521, 2617, 2713, 2777, 2969, 3001, 3257]
private def pb27 : List ℕ := [59, 251, 283, 347, 379, 443, 571, 827, 859, 1019, 1051, 1307, 1499, 1531, 1627, 1723, 1787, 1979, 2011, 2203, 2267, 2459, 2683, 2843, 2939, 2971, 3067, 3163, 3259]
private def pb29 : List ℕ := [29, 61, 157, 317, 349, 509, 541, 701, 733, 797, 829, 1021, 1117, 1181, 1213, 1277, 1373, 1597, 1693, 1789, 1949, 2141, 2237, 2269, 2333, 2557, 2621, 2749, 2909, 3037, 3229]
private def pb31 : List ℕ := [31, 127, 191, 223, 383, 479, 607, 863, 991, 1087, 1151, 1279, 1439, 1471, 1567, 1663, 1759, 1823, 1951, 2111, 2143, 2207, 2239, 2399, 2591, 2687, 2719, 2879, 3167]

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
    allBuckets32.all (fun c => c.all OtherLocalLawsAndLimits.isPrimeSqrtExec) = true := rfl

private theorem allBuckets32_prime : ∀ c ∈ allBuckets32, ∀ p ∈ c, p.Prime := by
  intro c hc p hp
  have h1 := List.all_eq_true.mp allBuckets32_prime_chk c hc
  exact (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime p).mp
    (List.all_eq_true.mp h1 p hp)

private def chkP3271 (i : ℕ) : Bool :=
  !Nat.blt i 3272 || !OtherLocalLawsAndLimits.isPrimeSqrtExec i || (bucket32 i).contains i

private theorem cp3271_0 : allTree chkP3271 8 0 = true := rfl
private theorem cp3271_1 : allTree chkP3271 8 256 = true := rfl
private theorem cp3271_2 : allTree chkP3271 8 512 = true := rfl
private theorem cp3271_3 : allTree chkP3271 8 768 = true := rfl
private theorem cp3271_4 : allTree chkP3271 8 1024 = true := rfl
private theorem cp3271_5 : allTree chkP3271 8 1280 = true := rfl
private theorem cp3271_6 : allTree chkP3271 8 1536 = true := rfl
private theorem cp3271_7 : allTree chkP3271 8 1792 = true := rfl
private theorem cp3271_8 : allTree chkP3271 8 2048 = true := rfl
private theorem cp3271_9 : allTree chkP3271 8 2304 = true := rfl
private theorem cp3271_10 : allTree chkP3271 8 2560 = true := rfl
private theorem cp3271_11 : allTree chkP3271 8 2816 = true := rfl
private theorem cp3271_12 : allTree chkP3271 8 3072 = true := rfl

private theorem primes3271_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 3271) :
    ∃ c ∈ allBuckets32, p ∈ c := by
  have hc : chkP3271 p = true := by
    rcases lt_or_ge p 2048 with hlt8 | hge8
    · rcases lt_or_ge p 1024 with hlt4 | hge4
      · rcases lt_or_ge p 512 with hlt2 | hge2
        · rcases lt_or_ge p 256 with hlt1 | hge1
          · exact allTree_sound chkP3271 8 0 p cp3271_0 (Nat.zero_le p) hlt1
          · exact allTree_sound chkP3271 8 256 p cp3271_1 hge1 hlt2
        · rcases lt_or_ge p 768 with hlt3 | hge3
          · exact allTree_sound chkP3271 8 512 p cp3271_2 hge2 hlt3
          · exact allTree_sound chkP3271 8 768 p cp3271_3 hge3 hlt4
      · rcases lt_or_ge p 1536 with hlt6 | hge6
        · rcases lt_or_ge p 1280 with hlt5 | hge5
          · exact allTree_sound chkP3271 8 1024 p cp3271_4 hge4 hlt5
          · exact allTree_sound chkP3271 8 1280 p cp3271_5 hge5 hlt6
        · rcases lt_or_ge p 1792 with hlt7 | hge7
          · exact allTree_sound chkP3271 8 1536 p cp3271_6 hge6 hlt7
          · exact allTree_sound chkP3271 8 1792 p cp3271_7 hge7 hlt8
    · rcases lt_or_ge p 2560 with hlt10 | hge10
      · rcases lt_or_ge p 2304 with hlt9 | hge9
        · exact allTree_sound chkP3271 8 2048 p cp3271_8 hge8 hlt9
        · exact allTree_sound chkP3271 8 2304 p cp3271_9 hge9 hlt10
      · rcases lt_or_ge p 3072 with hlt12 | hge12
        · rcases lt_or_ge p 2816 with hlt11 | hge11
          · exact allTree_sound chkP3271 8 2560 p cp3271_10 hge10 hlt11
          · exact allTree_sound chkP3271 8 2816 p cp3271_11 hge11 hlt12
        · exact allTree_sound chkP3271 8 3072 p cp3271_12 hge12 (lt_of_le_of_lt hle (by norm_num))
  simp only [chkP3271, Bool.or_eq_true, Bool.not_eq_true'] at hc
  have hblt : Nat.blt p 3272 = true := Nat.blt_eq.mpr (Nat.lt_succ_of_le hle)
  have his : OtherLocalLawsAndLimits.isPrimeSqrtExec p = true :=
    (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime p).mpr hp
  rcases hc with (hc | hc) | hc
  · rw [hblt] at hc; exact Bool.noConfusion hc
  · rw [his] at hc; exact Bool.noConfusion hc
  · exact bucket32_mem_allBuckets p (List.contains_iff_mem.mp hc)

private def segRayBounded (lo width d : ℕ) : ℕ :=
  if d * d < lo + width then segmentRay lo width d else 0

private theorem segRayBounded_bit {lo width d i : ℕ} (hd : 0 < d) (hi : i < width) :
    (segRayBounded lo width d).testBit i = true ↔ d * d ≤ lo + i ∧ d ∣ lo + i := by
  by_cases h : d * d < lo + width
  · change (if d * d < lo + width then segmentRay lo width d else 0).testBit i = true ↔ _
    simp only [h, ↓reduceIte]
    exact segmentRay_bit hd hi
  · change (if d * d < lo + width then segmentRay lo width d else 0).testBit i = true ↔ _
    simp only [h, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    intro hdd
    have hge : lo + width ≤ d * d := le_of_not_gt h
    have hlt : lo + i < lo + width := Nat.add_lt_add_left hi lo
    exact absurd hdd (not_le_of_gt (lt_of_lt_of_le hlt hge))

private def segPrimeFast (lo width : ℕ) : ℕ :=
  let window := (1 <<< width) - 1
  let hits := (3 >>> lo) ||| joinChunks (segRayBounded lo width) allBuckets32
  window &&& (window ^^^ hits)

private theorem segPrimeFast_bit {lo width i : ℕ} (hbound : lo + width - 1 < 3272 ^ 2) :
    (segPrimeFast lo width).testBit i = true ↔ i < width ∧ (lo + i).Prime := by
  have hpow : (1 : ℕ) <<< width = 2 ^ width := Nat.one_shiftLeft width
  rw [segPrimeFast, hpow, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one 2, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < width
  · by_cases hn : 2 ≤ lo + i
    · have hproper : (joinChunks (segRayBounded lo width) allBuckets32).testBit i = true ↔
          ¬(lo + i).Prime := by
        rw [joinChunks_bit]
        constructor
        · rintro ⟨c, hc, p, hp, hh⟩ hpr
          have pp := allBuckets32_prime c hc p hp
          obtain ⟨hs, hd⟩ := (segRayBounded_bit pp.pos hi).mp hh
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
          have hsq_lt : p * p < 3272 ^ 2 := lt_of_le_of_lt (le_trans hs hn_le) hbound
          have hp_lt : p < 3272 := by
            by_contra hge
            have h3272 : 3272 ≤ p := le_of_not_gt hge
            have hmul := Nat.mul_le_mul h3272 h3272
            linarith [show 3272 ^ 2 = 3272 * 3272 from by ring]
          obtain ⟨c, hcB, hpc⟩ := primes3271_complete hp (Nat.lt_succ_iff.mp hp_lt)
          exact ⟨c, hcB, p, hpc, (segRayBounded_bit hp.pos hi).mpr ⟨hs, Nat.minFac_dvd n⟩⟩
      have hnotlt : ¬lo + i < 2 := by linarith
      simp [hi, hnotlt, Bool.eq_false_iff, hproper]
    · have hp : ¬(lo + i).Prime := fun h => hn h.two_le
      simp [hi, lt_of_not_ge hn, hp]
  · simp [hi]

private def lows1 : List (List ℕ) :=
  [[629143, 629171, 629243, 629281, 629371, 629381, 629449, 629467, 629491, 629537, 629723, 629737, 629767, 629843, 629891, 629897, 629899, 629929, 629987, 630029, 630163, 630167],
   [630299, 630353, 630481, 630523, 630587, 630607, 630689, 630901, 630907, 630919, 630941, 631061, 631121, 631151, 631223, 631229, 631247, 631259, 631271, 631273, 631307, 631339],
   [631391, 631399, 631429, 631483, 631507, 631513, 631573, 631577, 631619, 631739, 631751, 631861, 631987, 632101, 632123, 632141, 632189, 632209, 632227, 632251, 632299, 632323],
   [632329, 632393, 632459, 632669, 632677, 632747, 632773, 632843, 632923, 632971, 632977, 632987, 632993, 633013]]
private def lows2 : List (List ℕ) :=
  [[810013, 810071, 810091, 810109, 810137, 810193, 810269, 810281, 810343, 810377, 810389, 810419, 810427, 810437, 810493, 810503, 810517, 810539, 810541, 810547, 810571, 810581],
   [810643, 810697, 810737, 810763, 810871, 810881, 810893, 810913, 810923, 810949, 810961, 810967, 810989, 811099, 811123, 811163, 811171, 811193, 811277, 811289, 811337, 811429],
   [811441, 811501, 811523, 811619, 811637, 811861, 811931, 811997, 812179, 812221, 812299, 812347, 812351, 812363, 812381, 812393, 812401, 812443, 812473, 812491, 812501, 812503],
   [812597, 812599, 812633, 812671, 812681, 812711, 812857, 812869, 813083, 813097, 813299, 813311, 813529, 813559, 813583, 813677, 813797, 813833, 813847, 814049]]
private def lows3 : List (List ℕ) :=
  [[1080007, 1080073, 1080083, 1080097, 1080119, 1080143, 1080259, 1080269, 1080271, 1080329, 1080347, 1080481, 1080553, 1080589, 1080613, 1080763, 1080773, 1080857, 1080907, 1080913, 1080941, 1080943],
   [1081051, 1081097, 1081127, 1081231, 1081279, 1081291, 1081303, 1081307, 1081337, 1081351, 1081477, 1081699, 1081721, 1081771, 1081901, 1081919, 1081939, 1082089, 1082129, 1082143, 1082153, 1082171],
   [1082177, 1082209, 1082233, 1082273, 1082351, 1082377, 1082383, 1082387, 1082399, 1082429, 1082467, 1082531, 1082573, 1082603, 1082629, 1082647, 1082681, 1082707, 1082801, 1083007, 1083079, 1083107],
   [1083113, 1083151, 1083349, 1083473, 1083541, 1083559, 1083583, 1083601, 1083721, 1083743, 1083749, 1083809, 1083827, 1083839, 1083851, 1083899, 1083911, 1083947, 1084001, 1084051]]
private def lows4 : List (List ℕ) :=
  [[1350047, 1350101, 1350119, 1350187, 1350229, 1350247, 1350257, 1350313, 1350319, 1350341, 1350343, 1350373, 1350383, 1350449, 1350473, 1350511, 1350521, 1350533, 1350623, 1350773, 1350847, 1350857],
   [1350883, 1351027, 1351039, 1351061, 1351069, 1351079, 1351087, 1351093, 1351099, 1351111, 1351117, 1351123, 1351183, 1351199, 1351243, 1351247, 1351291, 1351373, 1351387, 1351397, 1351421, 1351423],
   [1351523, 1351541, 1351543, 1351547, 1351711, 1351781, 1351829, 1351837, 1351913, 1351949, 1351957, 1352149, 1352227, 1352269, 1352369, 1352371, 1352389, 1352419, 1352447, 1352489, 1352521, 1352557],
   [1352641, 1352749, 1352753, 1352783, 1352881, 1352921, 1352969, 1352987, 1353043, 1353241, 1353257, 1353259, 1353269, 1353293, 1353311, 1353329, 1353449, 1353629, 1353689, 1353791, 1353901, 1353967],
   [1354013, 1354037, 1354057, 1354069]]

private def lowBits (Y : ℕ) (lows : List (List ℕ)) : ℕ :=
  joinChunks (fun a => 1 <<< (a - 9 * Y)) lows

private def lowsBounds (Y : ℕ) (lows : List (List ℕ)) : Bool :=
  lows.all (fun c => c.all (fun a => Nat.ble (9 * Y) a && Nat.blt a (9 * Y + 4096)))

private def lowsMask (Y : ℕ) (lows : List (List ℕ)) : Bool :=
  lowsBounds Y lows &&
    ((lowBits Y lows &&& segPrimeFast (9 * Y) 4096) == lowBits Y lows)

private theorem lows1_chk : lowsMask 69900 lows1 = true := rfl
private theorem lows2_chk : lowsMask 90000 lows2 = true := rfl
private theorem lows3_chk : lowsMask 120000 lows3 = true := rfl
private theorem lows4_chk : lowsMask 150000 lows4 = true := rfl

private def pairBand (lo width Y : ℕ) (lows : List (List ℕ)) : ℕ :=
  let raw := segPrimeFast (lo - (9 * Y + 4096)) (width + 4096)
  joinChunks (fun a => raw >>> (9 * Y + 4096 - a)) lows

private def evenBitsFast (width : ℕ) : ℕ :=
  ((1 <<< width) - 1) &&& pulseTrain 2 (width.log2 + 1)

private theorem evenBitsFast_bit {width i : ℕ} (hi : i < width) (he : 2 ∣ i) :
    (evenBitsFast width).testBit i = true := by
  have hpow : (1 : ℕ) <<< width = 2 ^ width := Nat.one_shiftLeft width
  rw [evenBitsFast, hpow, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    pulseTrain_bit (by norm_num : 0 < 2)]
  have hh := Nat.lt_log2_self (n := width)
  exact ⟨decide_eq_true hi, he, lt_trans hi (lt_of_lt_of_le hh (Nat.le_mul_of_pos_left _ (by norm_num)))⟩

private theorem band_chunk_sound {lo w Y : ℕ} {lows : List (List ℕ)}
    (hpad : 9 * Y + 4096 ≤ lo) (hlo_even : lo % 2 = 0)
    (hbound : lo - (9 * Y + 4096) + (w + 4096) - 1 < 3272 ^ 2)
    (hbound_low : 9 * Y + 4096 - 1 < 3272 ^ 2)
    (hY : 4096 ≤ Y)
    (hlows : lowsMask Y lows = true)
    (hchk : ((pairBand lo w Y lows &&& evenBitsFast w) == evenBitsFast w) = true)
    {E : ℕ} (hlo : lo ≤ E) (hhi : E < lo + w) (he : E % 2 = 0) :
    ∃ a, a ∈ Finset.Ico (9 * Y) (10 * Y) ∧ a.Prime ∧ (E - a).Prime := by
  let i := E - lo
  have hE : lo + i = E := Nat.add_sub_cancel' hlo
  have hi : i < w := Nat.sub_lt_left_of_lt_add hlo hhi
  have hei : 2 ∣ i := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hm := Nat.add_mod lo i 2
    rw [hE, he, hlo_even] at hm; norm_num at hm; exact hm.symm
  have eq := congrArg (fun u : ℕ => u.testBit i) (beq_iff_eq.mp hchk)
  change (pairBand lo w Y lows &&& evenBitsFast w).testBit i = (evenBitsFast w).testBit i at eq
  rw [Nat.testBit_and, evenBitsFast_bit hi hei, Bool.and_true] at eq
  rw [pairBand, joinChunks_bit] at eq
  obtain ⟨c, hc, a, ha, hit⟩ := eq
  simp only [lowsMask, Bool.and_eq_true, beq_iff_eq] at hlows
  have hca := List.all_eq_true.mp (List.all_eq_true.mp hlows.1 c hc) a ha
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hca
  obtain ⟨ha_lo, ha_hi⟩ := hca
  have hbit_low : (lowBits Y lows).testBit (a - 9 * Y) = true := by
    rw [lowBits, joinChunks_bit]
    refine ⟨c, hc, a, ha, ?_⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp
  have heq_low := congrArg (fun u : ℕ => u.testBit (a - 9 * Y)) hlows.2
  rw [Nat.testBit_and, hbit_low, Bool.true_and, segPrimeFast_bit hbound_low] at heq_low
  have hap_raw := heq_low.2
  have hap : a.Prime := by rwa [Nat.add_sub_cancel' ha_lo] at hap_raw
  rw [Nat.testBit_shiftRight, segPrimeFast_bit hbound] at hit
  obtain ⟨_, hqr⟩ := hit
  have ha_hi_le : a ≤ 9 * Y + 4096 := Nat.le_of_lt ha_hi
  have hsub : lo - (9 * Y + 4096) + (9 * Y + 4096 - a + i) = E - a := by
    zify [hpad, ha_hi_le, le_trans ha_hi_le (le_trans hpad hlo), hlo]
    linarith [hE]
  rw [hsub] at hqr
  exact ⟨a, Finset.mem_Ico.mpr ⟨ha_lo, by linarith⟩, hap, hqr⟩

private theorem c_0 : ((pairBand 4194000 241200 69900 lows1 &&& evenBitsFast 241200) == evenBitsFast 241200) = true := rfl
private theorem c_1 : ((pairBand 4435200 241200 69900 lows1 &&& evenBitsFast 241200) == evenBitsFast 241200) = true := rfl
private theorem c_2 : ((pairBand 4676400 241200 69900 lows1 &&& evenBitsFast 241200) == evenBitsFast 241200) = true := rfl
private theorem c_3 : ((pairBand 4917600 241200 69900 lows1 &&& evenBitsFast 241200) == evenBitsFast 241200) = true := rfl
private theorem c_4 : ((pairBand 5158800 241200 69900 lows1 &&& evenBitsFast 241200) == evenBitsFast 241200) = true := rfl
private theorem c_5 : ((pairBand 5400000 225000 90000 lows2 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_6 : ((pairBand 5625000 225000 90000 lows2 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_7 : ((pairBand 5850000 225000 90000 lows2 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_8 : ((pairBand 6075000 225000 90000 lows2 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_9 : ((pairBand 6300000 225000 90000 lows2 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_10 : ((pairBand 6525000 225000 90000 lows2 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_11 : ((pairBand 6750000 225000 90000 lows2 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_12 : ((pairBand 6975000 225000 90000 lows2 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_13 : ((pairBand 7200000 225000 120000 lows3 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_14 : ((pairBand 7425000 225000 120000 lows3 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_15 : ((pairBand 7650000 225000 120000 lows3 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_16 : ((pairBand 7875000 225000 120000 lows3 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_17 : ((pairBand 8100000 225000 120000 lows3 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_18 : ((pairBand 8325000 225000 120000 lows3 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_19 : ((pairBand 8550000 225000 120000 lows3 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_20 : ((pairBand 8775000 225000 120000 lows3 &&& evenBitsFast 225000) == evenBitsFast 225000) = true := rfl
private theorem c_21 : ((pairBand 9000000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_22 : ((pairBand 9250000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_23 : ((pairBand 9500000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_24 : ((pairBand 9750000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_25 : ((pairBand 10000000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_26 : ((pairBand 10250000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_27 : ((pairBand 10500000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_28 : ((pairBand 10750000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_29 : ((pairBand 11000000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_30 : ((pairBand 11250000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_31 : ((pairBand 11500000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl
private theorem c_32 : ((pairBand 11750000 250000 150000 lows4 &&& evenBitsFast 250000) == evenBitsFast 250000) = true := rfl

private theorem band1_cov {E : ℕ} (hlo : 4194000 ≤ E) (hhi : E < 5400000) (he : E % 2 = 0) :
    ∃ a, a ∈ Finset.Ico (9 * 69900) (10 * 69900) ∧ a.Prime ∧ (E - a).Prime := by
  rcases lt_or_ge E 4676400 with h2 | h2
  · rcases lt_or_ge E 4435200 with h1 | h1
    · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows1_chk c_0 hlo h1 he
    · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows1_chk c_1 h1 h2 he
  · rcases lt_or_ge E 4917600 with h3 | h3
    · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows1_chk c_2 h2 h3 he
    · rcases lt_or_ge E 5158800 with h4 | h4
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows1_chk c_3 h3 h4 he
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows1_chk c_4 h4 hhi he

private theorem band2_cov {E : ℕ} (hlo : 5400000 ≤ E) (hhi : E < 7200000) (he : E % 2 = 0) :
    ∃ a, a ∈ Finset.Ico (9 * 90000) (10 * 90000) ∧ a.Prime ∧ (E - a).Prime := by
  rcases lt_or_ge E 6300000 with h4 | h4
  · rcases lt_or_ge E 5850000 with h2 | h2
    · rcases lt_or_ge E 5625000 with h1 | h1
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows2_chk c_5 hlo h1 he
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows2_chk c_6 h1 h2 he
    · rcases lt_or_ge E 6075000 with h3 | h3
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows2_chk c_7 h2 h3 he
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows2_chk c_8 h3 h4 he
  · rcases lt_or_ge E 6750000 with h6 | h6
    · rcases lt_or_ge E 6525000 with h5 | h5
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows2_chk c_9 h4 h5 he
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows2_chk c_10 h5 h6 he
    · rcases lt_or_ge E 6975000 with h7 | h7
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows2_chk c_11 h6 h7 he
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows2_chk c_12 h7 hhi he

private theorem band3_cov {E : ℕ} (hlo : 7200000 ≤ E) (hhi : E < 9000000) (he : E % 2 = 0) :
    ∃ a, a ∈ Finset.Ico (9 * 120000) (10 * 120000) ∧ a.Prime ∧ (E - a).Prime := by
  rcases lt_or_ge E 8100000 with h4 | h4
  · rcases lt_or_ge E 7650000 with h2 | h2
    · rcases lt_or_ge E 7425000 with h1 | h1
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows3_chk c_13 hlo h1 he
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows3_chk c_14 h1 h2 he
    · rcases lt_or_ge E 7875000 with h3 | h3
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows3_chk c_15 h2 h3 he
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows3_chk c_16 h3 h4 he
  · rcases lt_or_ge E 8550000 with h6 | h6
    · rcases lt_or_ge E 8325000 with h5 | h5
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows3_chk c_17 h4 h5 he
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows3_chk c_18 h5 h6 he
    · rcases lt_or_ge E 8775000 with h7 | h7
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows3_chk c_19 h6 h7 he
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows3_chk c_20 h7 hhi he

private theorem band4_cov {E : ℕ} (hlo : 9000000 ≤ E) (hhi : E < 12000000) (he : E % 2 = 0) :
    ∃ a, a ∈ Finset.Ico (9 * 150000) (10 * 150000) ∧ a.Prime ∧ (E - a).Prime := by
  rcases lt_or_ge E 10500000 with h6 | h6
  · rcases lt_or_ge E 9750000 with h3 | h3
    · rcases lt_or_ge E 9250000 with h1 | h1
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_21 hlo h1 he
      · rcases lt_or_ge E 9500000 with h2 | h2
        · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_22 h1 h2 he
        · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_23 h2 h3 he
    · rcases lt_or_ge E 10000000 with h4 | h4
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_24 h3 h4 he
      · rcases lt_or_ge E 10250000 with h5 | h5
        · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_25 h4 h5 he
        · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_26 h5 h6 he
  · rcases lt_or_ge E 11250000 with h9 | h9
    · rcases lt_or_ge E 10750000 with h7 | h7
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_27 h6 h7 he
      · rcases lt_or_ge E 11000000 with h8 | h8
        · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_28 h7 h8 he
        · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_29 h8 h9 he
    · rcases lt_or_ge E 11500000 with h10 | h10
      · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_30 h9 h10 he
      · rcases lt_or_ge E 11750000 with h11 | h11
        · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_31 h10 h11 he
        · exact band_chunk_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lows4_chk c_32 h11 hhi he

theorem centered_through_11999998 {E : ℕ} (hlo : 4194000≤E) (hhi : E<12000000)
    (he : E%2=0) : centeredMargin 6 E := by
  have lift (Y Z : ℕ) (hY : 60 ≤ Y)
      (hcov : ∃ a, a ∈ Finset.Ico (9 * Y) (10 * Y) ∧ a.Prime ∧ (E - a).Prime)
      (hl : 60*Y≤E) (hh : E<60*Z) (hr : 3 * Z ≤ 4 * Y) : centeredMargin 6 E := by
    have hdiv : Y ≤ E / 60 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
    have hdiv_lt : E / 60 < Z := Nat.div_lt_iff_lt_mul (by norm_num) |>.mpr (by linarith)
    have hrem : 60 * (E / 60) + E % 60 = E := Nat.div_add_mod E 60
    obtain ⟨a, haI, hap, hqp⟩ := hcov
    have hne : (placedRows 30 Y (E / 60) (E % 60)).Nonempty :=
      ⟨a, (mem_placed (by norm_num : 0 < 30) hdiv).mpr ⟨haI, hap, by rwa [hrem]⟩⟩
    have h := centered_margin_of_placed (A := 30) (by norm_num) hY
      hdiv (by linarith) (Nat.mod_lt E (by norm_num : 0<60)) hne
    rwa [hrem] at h
  by_cases h1 : E<5400000
  · exact lift 69900 90000 (by norm_num) (band1_cov hlo h1 he) (by linarith) h1 (by norm_num)
  by_cases h2 : E<7200000
  · exact lift 90000 120000 (by norm_num) (band2_cov (le_of_not_gt h1) h2 he)
      (by linarith [le_of_not_gt h1]) h2 (by norm_num)
  by_cases h3 : E<9000000
  · exact lift 120000 150000 (by norm_num) (band3_cov (le_of_not_gt h2) h3 he)
      (by linarith [le_of_not_gt h2]) h3 (by norm_num)
  exact lift 150000 200000 (by norm_num) (band4_cov (le_of_not_gt h3) hhi he)
    (by linarith [le_of_not_gt h3]) hhi (by norm_num)

theorem goldbach_below_twelve_million {E : ℕ} (h4 : 4≤E) (he : E%2=0) (hhi : E<12000000) :
    Nonempty (GoldbachPrimePair E) := by
  by_cases h : E≤4194304
  · exact goldbach_through_4194304 h4 h he
  · have hgt : 4194304 < E := lt_of_not_ge h
    exact goldbach_of_centered_margin (by norm_num) (by linarith : 200*6≤E)
      (centered_through_11999998 (by linarith) hhi he)

open ExactFlickerGeneralizedGoldbachBinary

theorem binary_goldbach_from_activation_above_5999999 (h : MidpointWaveActivationAbove 5999999) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_from_wave_activation_and_ftdm_selector (A := 1) (W := 1) le_rfl Nat.one_pos _ h
  intro M h2 hM
  exact goldbach_below_twelve_million (by linarith) (Nat.mul_mod_right 2 M) (by linarith)

open Goldbach.Research.ProofPathChecks.CenteredCompetingCap
  (railCap6 centeredMass centered_six_rail_cap centered_margin_of_unit_cap)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

theorem binary_goldbach_of_remaining_six_rail_mass
    (h : ∀ M, 6000000≤M → ResidualMidpoint M → railCap6 (2*M)<centeredMass 6 (2*M)) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_goldbach_from_activation_above_5999999
  intro M hM hr
  have hM' : 6000000 ≤ M := Nat.succ_le_of_lt hM
  have hmass := (centered_six_rail_cap (E := 2*M) (Nat.mul_mod_right 2 M)).trans_lt (h M hM' hr)
  have hsize : 200*6≤2*M := by linarith
  exact (Goldbach.Research.WaveActivation.midpointWaveActivation_iff_goldbachPrimePair
    (by linarith)).mpr (goldbach_of_centered_margin (by norm_num) hsize
      (centered_margin_of_unit_cap (by norm_num) hsize hmass))

open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open Goldbach.Research.ForwardBitmapStepping
  (oddSlot shiftedOverlapHits forward_eq_frameWinners binary_goldbach_of_composite_step_hits)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners_nonempty_iff_goldbach)

theorem all_legal_shifts_below_twelve_million {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (hn : IsNextPrimeAboveCutoff P Q) (hs : P+3+2*s≤Q+1) (hhi : P+3+2*s<12000000) :
    (shiftedOverlapHits P s).Nonempty := by
  have hodd := hp.eq_two_or_odd.resolve_left (by linarith : P≠2)
  have he : (P + 3 + 2 * s) % 2 = 0 := by
    have h1 : (P + 3 + 2 * s) = (P + 1) + 2 * (s + 1) := by ring
    have h2 : (P + 1) % 2 = 0 := by
      have hm := Nat.add_mod P 1 2
      rw [hodd] at hm; norm_num at hm; exact hm
    rw [h1, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, h2]
  have h := (frameWinners_nonempty_iff_goldbach (by norm_num : 0<30) (P+3+2*s)).mpr
    (goldbach_below_twelve_million (by linarith) he hhi)
  rw [←forward_eq_frameWinners (by norm_num : 0<30) hp h3 hn hs] at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨j,hj,_⟩ := Finset.mem_image.mp ha
  exact ⟨j,(Finset.mem_filter.mp hj).1⟩

theorem binary_goldbach_of_remaining_composite_steps
    (hh : ∀ P Q s, P.Prime → 3≤P → IsNextPrimeAboveCutoff P Q →
      12000000≤P+3+2*s → P+3+2*s≤Q+1 → ¬(oddSlot s).Prime → (shiftedOverlapHits P s).Nonempty) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  intro E h4 he
  apply binary_goldbach_of_composite_step_hits _ h4 he
  intro P Q s hp h3 hn _ hs hc
  by_cases hhi : P+3+2*s<12000000
  · exact all_legal_shifts_below_twelve_million hp h3 hn hs hhi
  · exact hh P Q s hp h3 hn (le_of_not_gt hhi) hs hc

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.SegmentedRailCoverage
