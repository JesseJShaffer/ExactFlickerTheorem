import Goldbach.Research.PairedContinuation.TargetEnvelopeBisection
import Goldbach.Research.PairedContinuation.PeanoOwnerBand

/-! The prime cofactor and primorial bisection sharpen the ten-owner
bound on the band to five physical products per prescribed target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.PairedFTDMWave (pulsePrimePairs_iff_goldbach firstPulseOwner_eq)
open Goldbach.Research.TernaryContinuance (ThirdAt ternary_through_109783779)
open Goldbach.TernaryCrossover (IsThreeUnifiedPrimeSum)
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

private def grids := [510510,30030,2310,210,30,6,2]
private def owners10 : List ℕ := [3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779]
private def primes19 : List ℕ :=
  [3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779,
   3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853]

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

private def chkOwners (i : ℕ) : Bool :=
  !Nat.ble i 3780 || (isPrimeSqrtExec i == owners10.contains i)

private def chkPrimes19 (i : ℕ) : Bool :=
  !Nat.ble i 3862 || (isPrimeSqrtExec i == primes19.contains i)

private theorem owners_tree_chk : allTree chkOwners 7 3701 = true := rfl
private theorem primes19_tree_chk : allTree chkPrimes19 8 3701 = true := rfl

private theorem owners10_chk :
    owners10.all (fun q => Nat.ble 3701 q && Nat.ble q 3780 && isPrimeSqrtExec q &&
      Nat.ble (14294279 / q) 3862) = true := rfl

private theorem primes19_chk :
    primes19.all (fun r => Nat.ble 3701 r && Nat.ble r 3862 && isPrimeSqrtExec r) = true := rfl

private theorem owners_eq :
    (Finset.Icc 3701 (14294279 : ℕ).sqrt).filter (fun q => isPrimeSqrtExec q = true) = owners10.toFinset := by
  have root : Nat.sqrt 14294279 = 3780 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  rw [root]
  ext q
  rw [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hpr⟩
    have hc := allTree_sound chkOwners 7 3701 q owners_tree_chk hlo (lt_of_le_of_lt hhi (by norm_num))
    simp only [chkOwners, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    rcases hc with hble | heq
    · have : Nat.ble q 3780 = true := Nat.ble_eq.mpr hhi
      rw [this] at hble; exact Bool.noConfusion hble
    · exact List.contains_iff_mem.mp (heq.symm.trans hpr)
  · intro hq
    have h := List.all_eq_true.mp owners10_chk q hq
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2⟩

private theorem primes19_eq :
    (Finset.Icc 3701 3862).filter (fun r => isPrimeSqrtExec r = true) = primes19.toFinset := by
  ext r
  rw [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hpr⟩
    have hc := allTree_sound chkPrimes19 8 3701 r primes19_tree_chk hlo (lt_of_le_of_lt hhi (by norm_num))
    simp only [chkPrimes19, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    rcases hc with hble | heq
    · have : Nat.ble r 3862 = true := Nat.ble_eq.mpr hhi
      rw [this] at hble; exact Bool.noConfusion hble
    · exact List.contains_iff_mem.mp (heq.symm.trans hpr)
  · intro hr
    have h := List.all_eq_true.mp primes19_chk r hr
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩

private def bandProductsList : List ℕ :=
  [13793627, 13793771, 13815833, 13823443, 13830961, 13838039, 13845697, 13860713, 13867951, 13883027,
   13890529, 13905341, 13912891, 13919461, 13935253, 13935289, 13941667, 13949069, 13949549, 13957687,
   13971803, 13979221, 13980121, 13986079, 13987159, 14009473, 14016311, 14016911, 14017247, 14037893,
   14039609, 14039813, 14047063, 14052697, 14054101, 14062211, 14062379, 14068237, 14069677, 14074903,
   14083073, 14084333, 14084813, 14092291, 14105327, 14106167, 14107007, 14121043, 14129681, 14136511,
   14141521, 14143357, 14145121, 14148923, 14151419, 14159269, 14167687, 14172089, 14173781, 14174201,
   14175209, 14179507, 14182027, 14185933, 14190289, 14196599, 14196983, 14197823, 14205361, 14210299,
   14212819, 14216597, 14217737, 14219417, 14235493, 14237747, 14240867, 14243051, 14248321, 14252551,
   14254927, 14259953, 14263793, 14265473, 14268523, 14271259, 14280517, 14280841, 14283359, 14285591,
   14286719, 14288231, 14290777, 14294197]

private def pairs94 : List (ℕ × ℕ) := [
  (3701, 3727), (3709, 3719), (3701, 3733), (3709, 3727), (3719, 3719), (3701, 3739), (3709, 3733), (3719, 3727),
  (3709, 3739), (3719, 3733), (3727, 3727), (3719, 3739), (3727, 3733), (3701, 3761), (3727, 3739), (3733, 3733),
  (3701, 3767), (3701, 3769), (3709, 3761), (3733, 3739), (3709, 3767), (3709, 3769), (3739, 3739), (3701, 3779),
  (3719, 3761), (3719, 3767), (3709, 3779), (3719, 3769), (3727, 3761), (3701, 3793), (3727, 3767), (3733, 3761),
  (3727, 3769), (3701, 3797), (3719, 3779), (3733, 3767), (3739, 3761), (3709, 3793), (3733, 3769), (3701, 3803),
  (3709, 3797), (3727, 3779), (3739, 3767), (3739, 3769), (3709, 3803), (3719, 3793), (3733, 3779), (3719, 3797),
  (3739, 3779), (3727, 3793), (3701, 3821), (3719, 3803), (3761, 3761), (3701, 3823), (3727, 3797), (3733, 3793),
  (3761, 3767), (3709, 3821), (3727, 3803), (3733, 3797), (3761, 3769), (3709, 3823), (3739, 3793), (3701, 3833),
  (3767, 3767), (3733, 3803), (3739, 3797), (3767, 3769), (3769, 3769), (3719, 3821), (3761, 3779), (3709, 3833),
  (3719, 3823), (3739, 3803), (3767, 3779), (3701, 3847), (3727, 3821), (3769, 3779), (3727, 3823), (3701, 3851),
  (3719, 3833), (3701, 3853), (3733, 3821), (3761, 3793), (3709, 3847), (3733, 3823), (3761, 3797), (3779, 3779),
  (3709, 3851), (3727, 3833), (3739, 3821), (3767, 3793), (3709, 3853), (3739, 3823)]

private theorem pairs94_prod_eq : pairs94.map (fun p => p.1 * p.2) = bandProductsList := rfl

private theorem pairs94_fwd :
    pairs94.all (fun p => Nat.ble p.1 p.2 && Nat.ble p.2 (14294279 / p.1) &&
      Nat.ble (13783770 - 7401) (p.1 * p.2) && owners10.contains p.1 && primes19.contains p.2) = true := rfl

private theorem pairs94_bwd :
    owners10.all (fun q => primes19.all (fun r =>
      !(Nat.ble q r && Nat.ble r (14294279 / q) && Nat.ble (13783770 - 7401) (q * r)) ||
        pairs94.contains (q, r))) = true := rfl

private theorem upperProducts_eq :
    upperProducts 3701 (13783770 - 7401) 14294279 = bandProductsList.toFinset := by
  rw [upperProducts, owners_eq, ← pairs94_prod_eq]
  ext n
  rw [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨q, hq, hn⟩
    rw [List.mem_toFinset] at hq
    have hq_info := List.all_eq_true.mp owners10_chk q hq
    simp only [Bool.and_eq_true, Nat.ble_eq] at hq_info
    rw [Finset.mem_image] at hn
    obtain ⟨r, hr, hqr_eq⟩ := hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    have hr_in : r ∈ (Finset.Icc 3701 3862).filter (fun r => isPrimeSqrtExec r = true) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_trans hq_info.1.1.1 hr.1.1, le_trans hr.1.2 hq_info.2⟩, hr.2.1⟩
    rw [primes19_eq, List.mem_toFinset] at hr_in
    have hb := List.all_eq_true.mp (List.all_eq_true.mp pairs94_bwd q hq) r hr_in
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hb
    rcases hb with hcond | hmem
    · exfalso
      have h1 : Nat.ble q r = true := Nat.ble_eq.mpr hr.1.1
      have h2 : Nat.ble r (14294279 / q) = true := Nat.ble_eq.mpr hr.1.2
      have h3 : Nat.ble (13783770 - 7401) (q * r) = true := Nat.ble_eq.mpr hr.2.2
      simp [h1, h2, h3] at hcond
    · exact ⟨(q, r), List.contains_iff_mem.mp hmem, hqr_eq⟩
  · rintro ⟨⟨q, r⟩, hp, hqr_eq⟩
    have hchk := List.all_eq_true.mp pairs94_fwd (q, r) hp
    simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
    have hq_mem : q ∈ owners10 := List.contains_iff_mem.mp hchk.1.2
    have hr_mem : r ∈ primes19 := List.contains_iff_mem.mp hchk.2
    have hr_chk := List.all_eq_true.mp primes19_chk r hr_mem
    simp only [Bool.and_eq_true, Nat.ble_eq] at hr_chk
    refine ⟨q, List.mem_toFinset.mpr hq_mem, Finset.mem_image.mpr ⟨r, ?_, hqr_eq⟩⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hchk.1.1.1.1, hchk.1.1.1.2⟩, hr_chk.2, hchk.1.1.2⟩

private def isStrictAsc : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => Nat.blt x y && isStrictAsc (y :: xs)

private theorem pairwise_lt_of_isStrictAsc : ∀ xs : List ℕ, isStrictAsc xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: xs, h => by
    simp only [isStrictAsc, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := pairwise_lt_of_isStrictAsc (y :: xs) h.2
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 z hz')

private theorem bandProductsList_nodup : bandProductsList.Nodup :=
  (pairwise_lt_of_isStrictAsc bandProductsList rfl).nodup

private def envCount (K l h : ℕ) : ℕ :=
  (bandProductsList.filter fun n => Nat.ble (l - K) n && Nat.ble n (h - 4)).length

private def bisectList (K k : ℕ) (grids : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, h => Nat.ble (envCount K l h) k
  | fuel + 1, l, h =>
    if Nat.ble (envCount K l h) k then true else
      let m := gridCut l h grids
      bisectList K k grids fuel l m && bisectList K k grids fuel m h

private theorem env_card_le_countP (K l h : ℕ) :
    (productEnvelope bandProductsList.toFinset K l h).card ≤ envCount K l h := by
  have hsub : productEnvelope bandProductsList.toFinset K l h ⊆
      (bandProductsList.filter fun n => Nat.ble (l - K) n && Nat.ble n (h - 4)).toFinset := by
    intro n hn
    rw [productEnvelope, Finset.mem_filter, List.mem_toFinset] at hn
    rw [List.mem_toFinset, List.mem_filter]
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact hn
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

private theorem bisectList_sound {K k l h E : ℕ} {grids : List ℕ} {fuel : ℕ}
    (hl : l ≤ E) (hh : E < h) (ok : bisectList K k grids fuel l h = true) :
    (productEnvelope bandProductsList.toFinset K E (E + 1)).card ≤ k := by
  have mono := Finset.card_le_card
    (productEnvelope_mono bandProductsList.toFinset K hl (Nat.succ_le_of_lt hh))
  induction fuel generalizing l h with
  | zero => exact mono.trans ((env_card_le_countP K l h).trans (Nat.le_of_ble_eq_true ok))
  | succ f ih =>
    rw [bisectList] at ok
    cases hle : Nat.ble (envCount K l h) k with
    | true => exact mono.trans ((env_card_le_countP K l h).trans (Nat.le_of_ble_eq_true hle))
    | false =>
      rw [hle] at ok
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ok
      obtain ⟨left, right⟩ := ok
      by_cases old : E < gridCut l h grids
      · exact ih hl old left (Finset.card_le_card (productEnvelope_mono bandProductsList.toFinset K hl old))
      · exact ih (le_of_not_gt old) hh right
          (Finset.card_le_card (productEnvelope_mono bandProductsList.toFinset K (le_of_not_gt old) hh))

private theorem checked_bisectList :
    bisectList 7401 5 grids 12 13783770 14294280 = true := rfl

/-- At most five placements of the last owners can fit opposite the
entire lower bank at one target. Squares enter once at their exact location. -/
theorem five_products_per_target {E : ℕ} (hlo : 13783770 ≤ E) (hhi : E < 14294280) :
    (productEnvelope (upperProducts 3701 (13783770-7401) 14294279) 7401 E (E+1)).card ≤ 5 := by
  rw [upperProducts_eq]
  exact bisectList_sound hlo hhi checked_bisectList

private theorem prime_mul_sqrt_sq_iff {q r : ℕ} (hq : q.Prime) (hr : r.Prime) :
    (q * r).sqrt ^ 2 = q * r ↔ q = r := by
  constructor
  · intro hsq
    have hd : q ∣ (q * r).sqrt * (q * r).sqrt := by
      rw [← sq, hsq]
      exact dvd_mul_right q r
    have hqm : q ∣ (q * r).sqrt := (hq.dvd_mul.mp hd).elim id id
    obtain ⟨k, hk⟩ := hqm
    have hqq : q * q * (k * k) = q * r := by
      have : (q * r).sqrt ^ 2 = q * q * (k * k) := by rw [sq, hk]; ring
      rw [← this, hsq]
    have hqr_eq : q * (k * k) = r := Nat.eq_of_mul_eq_mul_left hq.pos (by linarith)
    have hqdvd : q ∣ r := ⟨k * k, hqr_eq.symm⟩
    exact ((Nat.dvd_prime hr).mp hqdvd).resolve_left hq.ne_one
  · rintro rfl
    rw [Nat.sqrt_eq, sq]

/-- Exact global product and square counts from the small prime factor lists. -/
theorem band_product_and_square_counts :
    (upperProducts 3701 (13783770-7401) 14294279).card = 94 ∧
    ((upperProducts 3701 (13783770-7401) 14294279).filter fun n => n.sqrt^2 = n).card = 8 := by
  rw [upperProducts_eq]
  have h1 : bandProductsList.toFinset.card = 94 := by
    rw [List.toFinset_card_of_nodup bandProductsList_nodup]
    rfl
  have hsq_set : bandProductsList.toFinset.filter (fun n => n.sqrt ^ 2 = n) =
      ((pairs94.filter fun p => p.1 == p.2).map fun p => p.1 * p.2).toFinset := by
    rw [← pairs94_prod_eq]
    ext n
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_toFinset, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨⟨⟨q, r⟩, hp, rfl⟩, hsq⟩
      have hchk := List.all_eq_true.mp pairs94_fwd (q, r) hp
      simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
      have hq_info := List.all_eq_true.mp owners10_chk q (List.contains_iff_mem.mp hchk.1.2)
      have hr_info := List.all_eq_true.mp primes19_chk r (List.contains_iff_mem.mp hchk.2)
      simp only [Bool.and_eq_true, isPrimeSqrtExec_eq_true_iff_prime] at hq_info hr_info
      have heq := (prime_mul_sqrt_sq_iff hq_info.1.2 hr_info.2).mp hsq
      exact ⟨(q, r), List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr heq⟩, rfl⟩
    · rintro ⟨⟨q, r⟩, hp, rfl⟩
      rw [List.mem_filter, beq_iff_eq] at hp
      dsimp only at hp
      refine ⟨⟨(q, r), hp.1, rfl⟩, ?_⟩
      change ((q * r).sqrt) ^ 2 = q * r
      rw [hp.2, Nat.sqrt_eq, sq]
  have hnodup_sq : ((pairs94.filter fun p => p.1 == p.2).map fun p => p.1 * p.2).Nodup := by
    refine List.Nodup.sublist ?_ (pairs94_prod_eq.symm ▸ bandProductsList_nodup)
    exact List.filter_sublist.map _
  have h2 : (bandProductsList.toFinset.filter fun n => n.sqrt ^ 2 = n).card = 8 := by
    rw [hsq_set, List.toFinset_card_of_nodup hnodup_sq]
    rfl
  exact ⟨h1, h2⟩

private theorem row5_chk :
    (bandProductsList.filter fun n => Nat.ble (14286828 - 7401) n && Nat.ble n (14286829 - 4)) =
      [14280517, 14280841, 14283359, 14285591, 14286719] := rfl

/-- At this target five different products face five certified lower
primes. One is 3779 squared. All five are genuine losses in the full bank. -/
theorem five_occupied_product_rows :
    let P := productEnvelope (upperProducts 3701 (13783770-7401) 14294279) 7401 14286828 14286829
    P = {14280517, 14280841, 14283359, 14285591, 14286719} ∧
    P.card = 5 ∧ ∀ n ∈ P, (14286828-n).Prime := by
  dsimp only
  rw [upperProducts_eq]
  have hP : productEnvelope bandProductsList.toFinset 7401 14286828 14286829 =
      {14280517, 14280841, 14283359, 14285591, 14286719} := by
    have hf : productEnvelope bandProductsList.toFinset 7401 14286828 14286829 =
        (bandProductsList.filter fun n => Nat.ble (14286828 - 7401) n && Nat.ble n (14286829 - 4)).toFinset := by
      ext n
      rw [productEnvelope, Finset.mem_filter, List.mem_toFinset, List.mem_toFinset, List.mem_filter]
      simp only [Bool.and_eq_true, Nat.ble_eq]
    rw [hf, row5_chk]
    ext n
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
  have hcard : ({14280517, 14280841, 14283359, 14285591, 14286719} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  refine ⟨hP, hP ▸ hcard, ?_⟩
  rw [hP]
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- No choice of cuts or additional depth can lower the band cap to four. -/
theorem cap_four_fails (gs : List ℕ) (depth : ℕ) :
    bisectProductCap (upperProducts 3701 (13783770-7401) 14294279)
      7401 4 gs depth 13783770 14294280 = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have bad := bisectProductCap_sound (E := 14286828) (by norm_num) (by norm_num) ok
  change (productEnvelope (upperProducts 3701 (13783770-7401) 14294279) 7401 14286828 14286829).card ≤ 4 at bad
  rw [five_occupied_product_rows.2.1] at bad
  linarith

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

/-- Six distinct winning lower addresses up to 7401 on every even target
of this band. The product cap was certified before testing the final upper pulses. -/
theorem six_winners_per_target {A E : ℕ} (hA : 0 < A) (hlo : 13783770 ≤ E)
    (hhi : E < 14294280) (he : E%2 = 0) :
    6 ≤ ((frameWinners A E).filter fun a => a ≤ 7401).card := by
  obtain ⟨block, _, hg⟩ := eleven_parent_groups (A := A) hlo hhi he
  let a := fun g : Fin 11 => pickGroupOwner E block g.val
  have ha (g : Fin 11) : a g ≤ 7401 ∧ a g % 2 = 1 ∧ (a g).Prime ∧
      (a g / block) % 11 = g.val ∧ earlierOwnersClear A 3701 (E - a g) :=
    pickGroupOwner_spec (by linarith) (hg g)
  have inj : Function.Injective a := by
    intro g k eqn
    exact Fin.ext (by rw [← (ha g).2.2.2.1, eqn, (ha k).2.2.2.1])
  let C := Finset.univ.image a
  have count : C.card = 11 := (Finset.card_image_of_injective _ inj).trans (Finset.card_fin 11)
  have mem {p : ℕ} (hp : p ∈ C) : 3 ≤ p ∧ p ≤ 7401 ∧
      p.Prime ∧ earlierOwnersClear A 3701 (E-p) := by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hb, ho, hpr, _, hc⟩ := ha g
    have hne2 : a g ≠ 2 := fun h2 => by rw [h2] at ho; norm_num at ho
    have h3 : 3 ≤ a g := by
      rcases lt_or_ge (a g) 3 with hlt | hge
      · exact absurd (le_antisymm (Nat.lt_succ_iff.mp hlt) hpr.two_le) hne2
      · exact hge
    exact ⟨h3, hb, hpr, hc⟩
  have hE1 : E - 7401 ≤ E + 1 - 4 := by
    have : 7401 ≤ E := by linarith
    zify [this, show 4 ≤ E + 1 by linarith]
    linarith
  have b := frame_product_budget (A := A) (E := E) (z := 3701) (L := 13783770 - 7401)
    (H := 14294279) (l := E - 7401) (u := E + 1 - 4) C hA (by norm_num) (by norm_num)
    (fun p hp => by
      obtain ⟨h₃, hb, hpr, hc⟩ := mem hp
      have hpE : p ≤ E := by linarith
      have hhalf : p ≤ E / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      have hL : 13783770 - 7401 ≤ E - p := by
        zify [show 7401 ≤ 13783770 by norm_num, hpE]; linarith
      have hH : E - p ≤ 14294279 := by zify [hpE]; linarith
      have hl : E - 7401 ≤ E - p := Nat.sub_le_sub_left hb E
      have hu : E - p ≤ E + 1 - 4 := by
        have h4E : 4 ≤ E + 1 := by linarith
        zify [hpE, h4E]; linarith
      exact ⟨hpr, hhalf, hL, hH, hl, hu, hc⟩)
  have hsub : (C.filter fun p => p ∈ frameWinners A E) ⊆
      (frameWinners A E).filter fun p => p ≤ 7401 := by
    intro p hp
    obtain ⟨hC, hhit⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hhit, (mem hC).2.1⟩
  have hcap := five_products_per_target hlo hhi
  have hcap' : ((upperProducts 3701 (13783770 - 7401) 14294279).filter
      fun m => E - 7401 ≤ m ∧ m ≤ E + 1 - 4).card ≤ 5 := by
    simpa only [productEnvelope, Nat.add_sub_cancel] using hcap
  have hle := b.trans (Nat.add_le_add (Finset.card_le_card hsub) hcap')
  linarith

theorem binary_from_activation_above_7147139
    (h : ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove 7147139) :
    ∀ E : ℕ, 4 ≤ E → E%2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_wave_activation_and_ftdm_selector
    (A := 1) (W := 1) le_rfl Nat.one_pos _ h
  intro M hlo hhi
  exact goldbach_through_14294278 (by linarith) (by linarith) (Nat.mul_mod_right 2 M)

/-- For all odd targets beyond the small seeds in this range the third
prime can in fact be 7, since the verified binary interval covers N-7. -/
theorem three_small_primes_through_14294285 {A B N : ℕ} (hn : 7 ≤ N) (hi : N ≤ 14294285)
    (ho : N%2 = 1) : ∃ c ∈ ({3,5,7} : Finset ℕ), ThirdAt A B N c := by
  by_cases small : N < 11
  · exact TernaryContinuance.three_small_primes_through_13783771 hn (by linarith) ho
  · have hge11 : 11 ≤ N := le_of_not_gt small
    have h7N : 7 ≤ N := by linarith
    have hN7_even : (N - 7) % 2 = 0 := by
      have hsub := Nat.sub_add_cancel h7N
      have hm : ((N - 7) % 2 + 7 % 2) % 2 = N % 2 := by rw [← Nat.add_mod, hsub]
      rw [ho] at hm
      have hlt := Nat.mod_lt (N - 7) Nat.zero_lt_two
      generalize hx : (N - 7) % 2 = x at hlt hm
      interval_cases x <;> simp_all
    have hN7_lo : 4 ≤ N - 7 := by zify [h7N]; linarith
    have hN7_hi : N - 7 ≤ 14294278 := by zify [h7N]; linarith
    exact ⟨7, by simp, by norm_num, by linarith, (pulsePrimePairs_iff_goldbach ..).mpr
      (goldbach_through_14294278 hN7_lo hN7_hi hN7_even)⟩

theorem ternary_through_110294289 {N : ℕ} (hn : 7 ≤ N) (hi : N ≤ 110294289)
    (ho : N%2 = 1) : IsThreeUnifiedPrimeSum N := by
  by_cases old : N ≤ 109783779
  · exact ternary_through_109783779 hn old ho
  · have hge : 109783780 ≤ N := Nat.lt_of_not_ge old
    have h96_le : 96000011 ≤ N := by linarith
    have hN_even : (N - 96000011) % 2 = 0 := by
      have hsub := Nat.sub_add_cancel h96_le
      have hm : ((N - 96000011) % 2 + 96000011 % 2) % 2 = N % 2 := by rw [← Nat.add_mod, hsub]
      rw [ho] at hm
      have hlt := Nat.mod_lt (N - 96000011) Nat.zero_lt_two
      generalize hx : (N - 96000011) % 2 = x at hlt hm
      interval_cases x <;> simp_all
    have hlo4 : 4 ≤ N - 96000011 := by zify [h96_le]; linarith
    have hhi14 : N - 96000011 ≤ 14294278 := by zify [h96_le]; linarith
    obtain ⟨w⟩ := goldbach_through_14294278 (E := N-96000011) hlo4 hhi14 hN_even
    have hsum := w.h_sum
    have hsub := Nat.sub_add_cancel h96_le
    exact ⟨96000011, w.p₁, w.p₂, by change Nat.Prime 96000011; norm_num, w.hp₁, w.hp₂,
      by linarith⟩

/-- The larger binary band advances the existing unrestricted Threeven handoff. -/
theorem ternary_from_remaining_threeven {N : ℕ}
    (cover : TernaryContinuance.ThreevenMURCoverageFrom 110294286)
    (hn : 7 ≤ N) (ho : N%2 = 1) : IsThreeUnifiedPrimeSum N := by
  by_cases hi : N ≤ 110294289
  · exact ternary_through_110294289 hn hi ho
  have hge : 110294290 ≤ N := Nat.lt_of_not_ge hi
  obtain ⟨hs, hp, hlo, hm⟩ := TernaryContinuance.threeven_selector (by linarith : 9 ≤ N) ho
  have hcle : TernaryContinuance.threevenTernaryPrime N ≤ 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h3 | h5 | h7 <;> linarith
  have hcN : TernaryContinuance.threevenTernaryPrime N ≤ N := by linarith
  have big : 110294286 ≤ N-TernaryContinuance.threevenTernaryPrime N := by
    rcases lt_or_ge N 110294293 with hlt | hge3
    · have hne0 : N ≠ 110294290 := by intro h0; rw [h0] at ho; norm_num at ho
      have hne2 : N ≠ 110294292 := by intro h2; rw [h2] at ho; norm_num at ho
      have hN : N = 110294291 := by
        rcases lt_or_ge N 110294291 with hlt1 | hge1
        · exact absurd (le_antisymm (Nat.lt_succ_iff.mp hlt1) hge) hne0
        · rcases lt_or_ge N 110294292 with hlt2 | hge2
          · exact le_antisymm (Nat.lt_succ_iff.mp hlt2) hge1
          · exact absurd (le_antisymm (Nat.lt_succ_iff.mp hlt) hge2) hne2
      subst hN
      norm_num [TernaryContinuance.threevenTernaryPrime]
    · zify [hcN]; linarith
  have hE14 : 14 ≤ N - TernaryContinuance.threevenTernaryPrime N := by linarith
  exact TernaryContinuance.ternary_of_third (A := 1) (B := 1)
    (c := TernaryContinuance.threevenTernaryPrime N)
    ⟨hp, by linarith, TernaryContinuance.threeven_pair_of_MUR_shifts cover hE14 big hm⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
