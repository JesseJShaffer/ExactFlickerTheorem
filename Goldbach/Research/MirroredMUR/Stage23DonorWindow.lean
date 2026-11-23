import Goldbach.Research.MirroredMUR.MovingDonorWindow
import Goldbach.Research.PairedContinuation.PrimorialWaveStage19
import Mathlib.Tactic.Primality

/-! Two distinct physical donor rows for every even boundary offset through
420 at 23#. The lower signal is tested only below 29². Distinct residues
give a surviving distance on each incoming 29-phase. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open PrimePulseGenerator.FactorialPrimorialGeneratorSource (primorialUpTo IsNextPrimeAboveCutoff)
open FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open PairedContinuation.PrimorialWaveSteps (boundary_winner)
open PairedContinuation.PrimorialWaveStage19
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open TernaryCrossover (IsThreeUnifiedPrimeSum)

def stage23DonorDistances : List ℕ :=
  [43,101,97,197,293,61,389,199,239,127,401,181,269,113,439,509]

private theorem wavelength : primorialUpTo 23=223092870 := by rfl

private theorem nextSource : IsNextPrimeAboveCutoff 23 29 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro p lo hi prime
  interval_cases p <;> norm_num at prime

private def lowerClear (c d : ℕ) : Prop :=
  2≤c+d ∧ c+d<29^2 ∧ (c+d).Coprime 223092870

private instance (c d : ℕ) : Decidable (lowerClear c d) := by unfold lowerClear; infer_instance

private def lowerClearBool (c d : ℕ) : Bool :=
  Nat.ble 2 (c + d) && Nat.blt (c + d) 841 && (Nat.gcd (c + d) 223092870 == 1)

private theorem lowerClearBool_iff (c d : ℕ) :
    lowerClearBool c d = true ↔ lowerClear c d := by
  simp only [lowerClearBool, lowerClear, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    Nat.Coprime, show (29 : ℕ) ^ 2 = 841 from rfl, and_assoc]

private def twoClasses : List ℕ → Bool
  | [] => false
  | d::ds => ds.any (fun e => !(d % 29 == e % 29))

private theorem twoClasses_sound {ds : List ℕ} (h : twoClasses ds=true) :
    ∃ d∈ds, ∃ e∈ds, d%29≠e%29 := by
  cases ds with
  | nil => simp [twoClasses] at h
  | cons d ds =>
    obtain ⟨e,mem,ne⟩ := List.any_eq_true.mp h
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at ne
    exact ⟨d,by simp,e,List.mem_cons_of_mem _ mem,ne⟩

private def phaseCheckAt (i : ℕ) : Bool :=
  if Nat.ble i 210 then
    twoClasses (stage23DonorDistances.filter (fun d => lowerClearBool (2 * i) d))
  else true

private def phaseTree : ℕ → ℕ → Bool
  | 0, s => phaseCheckAt s
  | d + 1, s => phaseTree d s && phaseTree d (s + 2 ^ d)

private theorem phaseTree_sound :
    ∀ d s i : ℕ, phaseTree d s = true → s ≤ i → i < s + 2 ^ d → phaseCheckAt i = true
  | 0, s, i, h, hlo, hhi => by
    have : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rwa [this]
  | d + 1, s, i, h, hlo, hhi => by
    simp only [phaseTree, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with hlt | hge
    · exact phaseTree_sound d s i h.1 hlo hlt
    · exact phaseTree_sound d (s + 2 ^ d) i h.2 hge (by rw [pow_succ] at hhi; lia)

private theorem phaseTree_c0 : phaseTree 6 0 = true := rfl
private theorem phaseTree_c1 : phaseTree 6 64 = true := rfl
private theorem phaseTree_c2 : phaseTree 6 128 = true := rfl
private theorem phaseTree_c3 : phaseTree 5 192 = true := rfl

private theorem phaseTable_at {i : ℕ} (hi : i < 211) :
    twoClasses (stage23DonorDistances.filter (fun d => lowerClearBool (2 * i) d)) = true := by
  have hc : phaseCheckAt i = true := by
    rcases lt_or_ge i 64 with h1 | h1
    · exact phaseTree_sound 6 0 i phaseTree_c0 (Nat.zero_le i) h1
    · rcases lt_or_ge i 128 with h2 | h2
      · exact phaseTree_sound 6 64 i phaseTree_c1 h1 h2
      · rcases lt_or_ge i 192 with h3 | h3
        · exact phaseTree_sound 6 128 i phaseTree_c2 h2 h3
        · exact phaseTree_sound 5 192 i phaseTree_c3 h3 (by lia)
  have hble : Nat.ble i 210 = true := Nat.ble_eq_true_of_le (by lia)
  simpa only [phaseCheckAt, hble, ↓reduceIte] using hc

private theorem limitsTable : stage23DonorDistances.all
    (fun d => Nat.ble 2 d && Nat.ble d 509 && (Nat.gcd d 223092870 == 1))=true := by rfl

private theorem distance_limits_full {d : ℕ} (member : d∈stage23DonorDistances) :
    2 ≤ d ∧ d≤509 ∧ d.Coprime 223092870 := by
  have h := List.all_eq_true.mp limitsTable d member
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem distance_limits {d : ℕ} (member : d∈stage23DonorDistances) :
    d≤509 ∧ d.Coprime 223092870 :=
  (distance_limits_full member).2

private theorem old_prime {d : ℕ} (member : d∈stage23DonorDistances) : (223092870-d).Prime := by
  simp only [stage23DonorDistances,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2,11,10140583]},
      .lucas {root := 5, primeFactors := [2,3,1690097]},
      .lucas {root := 3, primeFactors := [2,73,1447]},
      .lucas {root := 3, primeFactors := [2,3,241]},
      .lucas {root := 7, primeFactors := [2,3,5]},
      .lucas {root := 23, primeFactors := [2,3,17,223,613]},
      .lucas {root := 3, primeFactors := [2,3,37]},
      .lucas {root := 2, primeFactors := [2,3,17]},
      .lucas {root := 2, primeFactors := [2,7,43,127,1459]},
      .lucas {root := 3, primeFactors := [2,3,7]},
      .lucas {root := 3, primeFactors := [2,3]},
      .lucas {root := 7, primeFactors := [2,3,11,73,1447]},
      .lucas {root := 10, primeFactors := [2,3,7,36887]},
      .lucas {root := 5, primeFactors := [2,18443]},
      .lucas {root := 2, primeFactors := [2,9221]},
      .lucas {root := 2, primeFactors := [2,5,461]},
      .lucas {root := 2, primeFactors := [2,5,23]},
      .lucas {root := 3, primeFactors := [2,41,680161]},
      .lucas {root := 19, primeFactors := [2,3,5,13,109]},
      .lucas {root := 6, primeFactors := [2,3]},
      .lucas {root := 7, primeFactors := [2,3,5,13,41,109]},
      .lucas {root := 7, primeFactors := [2,5,1979,11273]},
      .lucas {root := 2, primeFactors := [2,23,43]},
      .lucas {root := 3, primeFactors := [2,1409]},
      .lucas {root := 3, primeFactors := [2,11]},
      .lucas {root := 6, primeFactors := [2,3,5,275423]},
      .lucas {root := 5, primeFactors := [2,7,103,191]},
      .lucas {root := 5, primeFactors := [2,3,17]},
      .lucas {root := 19, primeFactors := [2,5,19]},
      .lucas {root := 5, primeFactors := [2,8933,12487]},
      .lucas {root := 2, primeFactors := [2,7,11,29]},
      .lucas {root := 3, primeFactors := [2,3,2081]},
      .lucas {root := 3, primeFactors := [2,5,13]},
      .lucas {root := 7, primeFactors := [2,3,229519]},
      .lucas {root := 3, primeFactors := [2,3,41,311]},
      .lucas {root := 17, primeFactors := [2,5,31]},
      .lucas {root := 3, primeFactors := [2,7,13,53,59]},
      .lucas {root := 11, primeFactors := [2,3,5,43,8647]},
      .lucas {root := 3, primeFactors := [2,3,11,131]},
      .lucas {root := 2, primeFactors := [2,5,13]},
      .lucas {root := 2, primeFactors := [2,3,19,326159]},
      .lucas {root := 7, primeFactors := [2,7,23297]},
      .lucas {root := 3, primeFactors := [2,7,13]},
      .lucas {root := 7, primeFactors := [2,5,11,31,65423]},
      .lucas {root := 5, primeFactors := [2,7,4673]},
      .lucas {root := 3, primeFactors := [2,73]},
      .lucas {root := 11, primeFactors := [2,3,5,17,29,419]},
      .lucas {root := 2, primeFactors := [2,11,19]}])

private theorem lower_prime {c d : ℕ} (h : lowerClear c d) : (c+d).Prime := by
  obtain ⟨two,small,unit⟩ := h
  exact (companion_before_next_square nextSource two small).mpr (Or.inr (wavelength ▸ unit))

private theorem two_distances {c : ℕ} (even : c%2=0) (hi : c≤420) :
    ∃ d∈stage23DonorDistances, ∃ e∈stage23DonorDistances,
      (c+d).Prime ∧ (c+e).Prime ∧ d%29≠e%29 := by
  have hdiv := Nat.div_add_mod c 2
  rw [even, Nat.add_zero] at hdiv
  have bit := phaseTable_at (i := c / 2) (by lia)
  rw [hdiv] at bit
  obtain ⟨d,hd,e,he,diff⟩ := twoClasses_sound bit
  obtain ⟨ld,cd⟩ := List.mem_filter.mp hd
  obtain ⟨le,ce⟩ := List.mem_filter.mp he
  exact ⟨d,ld,e,le,lower_prime ((lowerClearBool_iff c d).mp cd),
    lower_prime ((lowerClearBool_iff c e).mp ce),diff⟩

/-- Both distinct lower addresses are actual FTDM winners at the original boundary. -/
theorem stage23_two_winners {A c : ℕ} (hA : 0<A) (even : c%2=0) (hi : c≤420) :
    2≤(frameWinners A (223092870+c)).card := by
  obtain ⟨d,hd,e,he,pd,pe,diff⟩ := two_distances even hi
  have win (t : ℕ) (ht : t∈stage23DonorDistances) (low : (c+t).Prime) :
      c+t∈frameWinners A (223092870+c) := by
    have size := (distance_limits ht).1
    have hit := (boundary_winner hA (by lia : t≤223092870) (old_prime ht)).mpr low
    rwa [min_eq_right (by lia)] at hit
  apply Finset.one_lt_card.mpr
  exact ⟨c+d,win _ hd pd,c+e,win _ he pe,fun eq => diff (by rw [Nat.add_left_cancel eq])⟩

/-- Each prescribed offset recurs with a member of the original donor bank,
at arbitrarily large boundary copies of every incoming multiplier class. -/
theorem stage23_each_incoming_phase {c : ℕ} (even : c%2=0) (hi : c≤420) (j limit : ℕ) :
    ∃ k>limit, k%29=j%29 ∧ ∃ t∈stage23DonorDistances, t≤223092870*k ∧ (223092870*k-t).Prime ∧
      ∀ A, 0<A → min (223092870*k-t) (c+t)∈frameWinners A (223092870*k+c) := by
  obtain ⟨d,hd,e,he,pd,pe,diff⟩ := two_distances even hi
  obtain ⟨dl,ud⟩ := distance_limits hd
  obtain ⟨el,ue⟩ := distance_limits he
  obtain ⟨k,big,index,t,mem,phys,prime,hit⟩ := two_distance_continuance (by norm_num)
    nextSource.1 (by lia) (by lia) ud ue pd pe diff j limit
  refine ⟨k,big,index,t,?_,phys,prime,hit⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact hd
  · exact he

private def supportedIndices (d : ℕ) : Finset ℕ :=
  (Finset.range 211).filter (fun i => lowerClear (2*i) d)

private def countTree (d : ℕ) : ℕ → ℕ → ℕ
  | 0, s => if Nat.ble s 210 && lowerClearBool (2 * s) d then 1 else 0
  | dep + 1, s => countTree d dep s + countTree d dep (s + 2 ^ dep)

private theorem countTree_eq_sum (d : ℕ) :
    ∀ dep s : ℕ, countTree d dep s =
      ∑ i ∈ Finset.Ico s (s + 2 ^ dep),
        if Nat.ble i 210 && lowerClearBool (2 * i) d then 1 else 0
  | 0, s => by simp only [countTree, pow_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
  | dep + 1, s => by
    simp only [countTree]
    rw [countTree_eq_sum d dep s, countTree_eq_sum d dep (s + 2 ^ dep)]
    have hsplit : Finset.Ico s (s + 2 ^ (dep + 1)) =
        Finset.Ico s (s + 2 ^ dep) ∪ Finset.Ico (s + 2 ^ dep) (s + 2 ^ dep + 2 ^ dep) := by
      have hpow : s + 2 ^ (dep + 1) = s + 2 ^ dep + 2 ^ dep := by rw [pow_succ]; ring
      rw [hpow]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right s (2 ^ dep))
        (Nat.le_add_right (s + 2 ^ dep) (2 ^ dep))).symm
    have hdisj : Disjoint (Finset.Ico s (s + 2 ^ dep))
        (Finset.Ico (s + 2 ^ dep) (s + 2 ^ dep + 2 ^ dep)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Ico.mp hx1).2
      have h2 := (Finset.mem_Ico.mp hx2).1
      lia
    rw [hsplit, Finset.sum_union hdisj]

private theorem supportedIndices_card_eq_countTree (d : ℕ) :
    (supportedIndices d).card = countTree d 8 0 := by
  rw [countTree_eq_sum d 8 0, Nat.zero_add, Nat.Ico_zero_eq_range]
  have hsub : Finset.range 211 ⊆ Finset.range (2 ^ 8) := Finset.range_mono (by norm_num)
  rw [← Finset.sum_subset hsub]
  · simp only [supportedIndices, Finset.card_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hble : Nat.ble i 210 = true := Nat.ble_eq_true_of_le (by have := Finset.mem_range.mp hi; lia)
    simp only [hble, Bool.true_and]
    by_cases h : lowerClear (2 * i) d
    · have hb := (lowerClearBool_iff (2 * i) d).mpr h
      simp [h, hb]
    · have hb : lowerClearBool (2 * i) d = false := by
        cases hval : lowerClearBool (2 * i) d
        · rfl
        · exact absurd ((lowerClearBool_iff (2 * i) d).mp hval) h
      simp [h, hb]
  · intro i _ hi
    have hgt : 210 < i := by
      have : ¬ i < 211 := fun h => hi (Finset.mem_range.mpr h)
      lia
    have hble : Nat.ble i 210 = false := by
      cases h : Nat.ble i 210
      · rfl
      · have := Nat.ble_eq.mp h; lia
    simp [hble]

private theorem cnt43_0 : countTree 43 6 0 = 26 := rfl
private theorem cnt43_1 : countTree 43 6 64 = 23 := rfl
private theorem cnt43_2 : countTree 43 6 128 = 20 := rfl
private theorem cnt43_3 : countTree 43 6 192 = 8 := rfl

private theorem cnt61_0 : countTree 61 6 0 = 25 := rfl
private theorem cnt61_1 : countTree 61 6 64 = 23 := rfl
private theorem cnt61_2 : countTree 61 6 128 = 21 := rfl
private theorem cnt61_3 : countTree 61 6 192 = 6 := rfl

private theorem shared_counts : (supportedIndices 43).card=77 ∧ (supportedIndices 61).card=75 := by
  rw [supportedIndices_card_eq_countTree 43, supportedIndices_card_eq_countTree 61]
  have hfold (d : ℕ) :
      countTree d 8 0 = (countTree d 6 0 + countTree d 6 64) + (countTree d 6 128 + countTree d 6 192) := rfl
  rw [hfold 43, hfold 61, cnt43_0, cnt43_1, cnt43_2, cnt43_3, cnt61_0, cnt61_1, cnt61_2, cnt61_3]
  exact ⟨rfl, rfl⟩

/-- A single new physical copy and a single donor serve at least 75 offsets
simultaneously, arbitrarily far out on any specified multiplier phase. -/
theorem stage23_simultaneous_offsets (j limit : ℕ) :
    ∃ k>limit, k%29=j%29 ∧ ∃ d∈({43,61} : Finset ℕ), (223092870*k-d).Prime ∧
      ∃ S ⊆ Finset.range 211, 75≤S.card ∧ ∀ i∈S, ∀ A, 0<A →
        min (223092870*k-d) (2*i+d)∈frameWinners A (223092870*k+2*i) := by
  let base := 223092870*(j+29)
  have atLeast : 223092870≤base := by dsimp [base]; lia
  have live : ∃ d∈({43,61} : Finset ℕ), ¬29∣base-d := by
    by_cases strike : 29∣base-43
    · refine ⟨61,by simp,fun other => ?_⟩
      have clash := ((Nat.modEq_iff_dvd' (by lia : 43≤base)).mpr strike).trans
        ((Nat.modEq_iff_dvd' (by lia : 61≤base)).mpr other).symm
      have different : ¬Nat.ModEq 29 43 61 := by change 43%29≠61%29; norm_num
      exact different clash
    · exact ⟨43,by simp,strike⟩
  obtain ⟨d,member,clear⟩ := live
  have options : d=43 ∨ d=61 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using member
  have bank : d∈stage23DonorDistances := by rcases options with rfl | rfl <;> simp [stage23DonorDistances]
  have size : 75≤(supportedIndices d).card := by rcases options with rfl | rfl <;> have := shared_counts <;> lia
  obtain ⟨dl,unit⟩ := distance_limits bank
  obtain ⟨k,big,index,_,upper,hits⟩ := donor_recurrence (by norm_num) nextSource.1 (by lia) unit clear limit
  exact ⟨k,big,index,d,member,upper,supportedIndices d,Finset.filter_subset ..,size,
    fun i hi A pos => hits A pos (2*i) (lower_prime (Finset.mem_filter.mp hi).2)⟩

/-- Every multiplier class also has unbounded copies where all sixteen old
distances have a proper divisor at once, regardless of the lower offset. -/
theorem stage23_blocked_copies (j limit : ℕ) :
    ∃ k>limit, k%29=j%29 ∧ ∀ d∈stage23DonorDistances, ¬(223092870*k-d).Prime := by
  let M := stage23DonorDistances.prod
  let k := M*19*(j+29*(limit+1))
  have unit : Nat.ModEq 29 (M*19) 1 := by
    norm_num [Nat.ModEq,M,stage23DonorDistances,List.prod_cons]
  have pos : 1≤M*19 := by
    have rem : (M*19)%29=1 := unit
    by_contra hlt
    have h0 : M * 19 = 0 := by lia
    rw [h0] at rem; norm_num at rem
  have bound := Nat.mul_le_mul_right (j+29*(limit+1)) pos
  rw [Nat.one_mul] at bound
  have big : limit<k := by dsimp [k]; lia
  have same : Nat.ModEq 29 (j+29*(limit+1)) j := by simp [Nat.ModEq,Nat.add_mul_mod_self_left]
  have index : Nat.ModEq 29 k j := by simpa only [k,Nat.one_mul] using unit.mul same
  refine ⟨k,big,index,?_⟩
  intro d hd
  obtain ⟨two,small,_⟩ := distance_limits_full hd
  have multiple : d∣M := List.dvd_prod hd
  apply donor_blocked_on_multiple two (by lia)
  exact (multiple.trans (dvd_mul_right M 19)).trans (dvd_mul_right (M*19) _)

/-- The last miss of the 31² replay has a two-residue certificate in the
31² to 37² band. Only the two older upper primes require primality witnesses. -/
theorem copy15_promoted_crossing {A : ℕ} (hA : 0<A) :
    1151∈frameWinners A 3346393318 ∨ 1259∈frameWinners A 3346393318 := by
  have s31 : IsNextPrimeAboveCutoff 29 31 := by
    refine ⟨by norm_num,by norm_num,?_⟩
    intro p lo hi pp
    interval_cases p
    norm_num at pp
  have s37 : IsNextPrimeAboveCutoff 31 37 := by
    refine ⟨by norm_num,by norm_num,?_⟩
    intro p lo hi pp
    interval_cases p <;> norm_num at pp
  have period : primorialUpTo 29=6469693230 := by rfl
  apply promoted_two_distance_hit (B := 3346393050) (c := 268) (d := 883) (e := 991) hA
    s31 s37 (by norm_num) (by norm_num [period,Nat.Coprime]) (by norm_num [period,Nat.Coprime])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num)
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2,211,1427,5557]},
      .lucas {root := 2, primeFactors := [2,3,5,7]},
      .lucas {root := 2, primeFactors := [2,23,31]},
      .lucas {root := 2, primeFactors := [2,3,463]},
      .lucas {root := 3, primeFactors := [2,3,7,11]},
      .lucas {root := 5, primeFactors := [2,13,17,7571023]},
      .lucas {root := 3, primeFactors := [2,3,1261837]},
      .lucas {root := 5, primeFactors := [2,3,35051]},
      .lucas {root := 2, primeFactors := [2,5,701]},
      .lucas {root := 2, primeFactors := [2,5,7]}])

/-- Join the new physical seam to the previously certified contiguous prefix. -/
theorem goldbach_through_223093290 {E : ℕ} (hl : 4≤E) (hi : E≤223093290)
    (he : E%2=0) : Nonempty (GoldbachPrimePair E) := by
  by_cases old : E≤223092868
  · exact goldbach_through_223092868 hl old he
  · have hge : 223092870 ≤ E := by
      have hne : E ≠ 223092869 := by intro h9; rw [h9] at he; norm_num at he
      lia
    have hceven : (E - 223092870) % 2 = 0 := by
      have hsub := Nat.sub_add_cancel hge
      have hm : ((E - 223092870) % 2 + 223092870 % 2) % 2 = E % 2 := by rw [← Nat.add_mod, hsub]
      rw [he] at hm; norm_num at hm; exact hm
    have h := stage23_two_winners (c := E-223092870) Nat.one_pos hceven (by lia)
    rw [show 223092870+(E-223092870)=E by lia] at h
    exact (frameWinners_nonempty_iff_goldbach Nat.one_pos _).mp (Finset.card_pos.mp (by lia))

theorem stage23_previous_bitmap {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) (hi : P+3+2*s≤223093290) :
    (ForwardBitmapStepping.shiftedOverlapHits P s).Nonempty ∧ bitmapRemainder P s=0 := by
  have odd := hp.eq_two_or_odd.resolve_left (by lia : P≠2)
  have heven : (P + 3 + 2 * s) % 2 = 0 := by
    rw [Nat.add_mod (P + 3) (2 * s), Nat.add_mod P 3, odd, Nat.mul_mod_right]
  have hit := (legal_bitmap_iff_pair hp h3 next stop).mpr (goldbach_through_223093290 (by lia) hi heven)
  exact ⟨hit,(bitmap_remainder_zero_iff hp h3 next stop).mpr hit⟩

theorem binary_from_residual_integer_slack
    (tail : ∀ P Q s, P.Prime → 3≤P → IsNextPrimeAboveCutoff P Q → 223093290<P+3+2*s →
      P+3+2*s≤Q+1 → ¬(ForwardBitmapStepping.oddSlot s).Prime → bitmapRemainder P s<2)
    {E : ℕ} (lo : 4≤E) (even : E%2=0) : Nonempty (GoldbachPrimePair E) := by
  apply ForwardBitmapStepping.binary_goldbach_of_composite_step_hits _ lo even
  intro P Q s hp h3 next _ stop composite
  by_cases old : P+3+2*s≤223093290
  · exact (stage23_previous_bitmap hp h3 next stop old).1
  · exact (bitmap_remainder_zero_iff hp h3 next stop).mp
      (below_first_even_slot.mp (tail P Q s hp h3 next (by lia) stop composite))

theorem binary_from_activation_above_111546645
    (active : ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove 111546645) :
    ∀ E : ℕ, 4≤E → E%2=0 → Nonempty (GoldbachPrimePair E) := by
  apply ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_wave_activation_and_ftdm_selector
    (A := 1) (W := 1) le_rfl Nat.one_pos _ active
  intro M hlo hhi
  exact goldbach_through_223093290 (by lia) (by lia) (Nat.mul_mod_right 2 M)

theorem three_small_primes_through_223093297 {A B N : ℕ} (hn : 7≤N) (hi : N≤223093297)
    (ho : N%2=1) : ∃ t∈({3,5,7} : Finset ℕ), TernaryContinuance.ThirdAt A B N t := by
  by_cases old : N≤223092875
  · exact three_small_primes_through_223092875 hn old ho
  · have hN7_even : (N - 7) % 2 = 0 := by
      have hsub := Nat.sub_add_cancel (by lia : 7 ≤ N)
      have hm : ((N - 7) % 2 + 7 % 2) % 2 = N % 2 := by rw [← Nat.add_mod, hsub]
      rw [ho] at hm
      have hlt := Nat.mod_lt (N - 7) Nat.zero_lt_two
      generalize hx : (N - 7) % 2 = x at hlt hm
      interval_cases x <;> simp_all
    exact ⟨7,by simp,by norm_num,by lia,(PairedFTDMWave.pulsePrimePairs_iff_goldbach ..).mpr
      (goldbach_through_223093290 (by lia) (by lia) hN7_even)⟩

theorem ternary_through_319093301 {N : ℕ} (hn : 7≤N) (hi : N≤319093301)
    (ho : N%2=1) : IsThreeUnifiedPrimeSum N := by
  by_cases old : N≤319092879
  · exact ternary_through_319092879 hn old ho
  · have hNeven : (N - 96000011) % 2 = 0 := by
      have hsub := Nat.sub_add_cancel (by lia : 96000011 ≤ N)
      have hm : ((N - 96000011) % 2 + 96000011 % 2) % 2 = N % 2 := by rw [← Nat.add_mod, hsub]
      rw [ho] at hm
      have hlt := Nat.mod_lt (N - 96000011) Nat.zero_lt_two
      generalize hx : (N - 96000011) % 2 = x at hlt hm
      interval_cases x <;> simp_all
    obtain ⟨w⟩ := goldbach_through_223093290 (E := N-96000011) (by lia) (by lia) hNeven
    exact ⟨96000011,w.p₁,w.p₂,by change Nat.Prime 96000011; norm_num,w.hp₁,w.hp₂,
      by have := w.h_sum; lia⟩

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
