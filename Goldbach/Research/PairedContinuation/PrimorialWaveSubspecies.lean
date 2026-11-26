import Goldbach.Research.PairedContinuation.PrimorialWaveStage19
import Goldbach.Research.PairedContinuation.WaveOwnerCount

/-! Read the five prime subfamilies from physical FTDM samples. On a gap the
second address is forward. On a Goldbach target it is reflected with borrow. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialWaveSubspecies

open ExactSpecies.FourRailPrimeSpecies
open Goldbach.Research.FlickerFTDMTransmission (pairedRead pairedRead_at frameWinners)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.PairedContinuation.PrimorialWaveBank (covered covered_iff)
open Goldbach.Research.ProofPathChecks.SegmentedRailCoverage (segmentPrime)
open Goldbach.Research.ProofPathChecks.SixRailWaveSync (rail_from_wave_address)
open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

def activeFamily : Mod12PrimeRail → PrimeSubfamily
  | .R1 => .P_R1 | .R5 => .P_R5 | .R7 => .P_R7 | .R11 => .P_R11

theorem active_family {p : ℕ} (hp : 7 ≤ p) {r : Mod12PrimeRail}
    (hr : mod12PrimeRailOf p = some r) : primeSubfamilyOf p = some (activeFamily r) := by
  have h2 : (p == 2) = false := beq_false_of_ne (by omega)
  have h3 : (p == 3) = false := beq_false_of_ne (by omega)
  have h5 : (p == 5) = false := beq_false_of_ne (by omega)
  cases r <;> simp [primeSubfamilyOf, h2, h3, h5, hr, activeFamily]

theorem lower_iff (n : ℕ) :
    primeSubfamilyOf n = some .P_Lower ↔ n = 2 ∨ n = 3 ∨ n = 5 := by
  by_cases h2 : n = 2
  · subst n; decide
  by_cases h3 : n = 3
  · subst n; decide
  by_cases h5 : n = 5
  · subst n; decide
  cases h : mod12PrimeRailOf n with
  | none => simp [primeSubfamilyOf, h2, h3, h5, h]
  | some r => cases r <;> simp [primeSubfamilyOf, h2, h3, h5, h]

private theorem family_exists {p : ℕ} (hp : p.Prime) :
    ∃ f, primeSubfamilyOf p = some f := by
  have hc := (primeMinusOne_fourBuckets_klein_semiprime_and_chiral_parity
    (p := p) (a := 1) (b := 1) (z := 1) (ra := .R1) (rb := .R1) hp (by decide) (by decide)).1
  rcases hc with ⟨_, _, hf⟩ | ⟨h7, r, hr, _⟩
  · exact ⟨_, hf⟩
  · exact ⟨_, active_family h7 hr⟩

/-- An address is assigned endpoint labels only after it is an exact FTDM
winner. The receiver at the reflected coordinate preserves the ordered pair. -/
def familyWinners (W E : ℕ) (f g : PrimeSubfamily) :=
  (frameWinners W E).filter fun a =>
    primeSubfamilyOf a = some f ∧ primeSubfamilyOf (E-a) = some g

theorem winner_partition {W E a : ℕ} (hW : 0 < W) :
    a ∈ frameWinners W E ↔ ∃! fg : PrimeSubfamily × PrimeSubfamily,
      a ∈ familyWinners W E fg.1 fg.2 := by
  constructor
  · intro ha
    obtain ⟨_, hpa, hpb⟩ := (mem_frameWinners hW).mp ha
    obtain ⟨f, hf⟩ := family_exists hpa
    obtain ⟨g, hg⟩ := family_exists hpb
    refine ⟨(f,g), Finset.mem_filter.mpr ⟨ha,hf,hg⟩, ?_⟩
    rintro ⟨i,j⟩ hj
    obtain ⟨_, hi, hj'⟩ := Finset.mem_filter.mp hj
    exact Prod.ext (Option.some.inj (hi.symm.trans hf)) (Option.some.inj (hj'.symm.trans hg))
  · rintro ⟨_, h, _⟩
    exact (Finset.mem_filter.mp h).1

theorem read_family_winner {W E a : ℕ} (hW : 0 < W) {f g : PrimeSubfamily}
    (h : a ∈ familyWinners W E f g) :
    let s := pairedRead W E (readTDMBurauState W a)
    s.1.primeSubfamily = some f ∧ s.2.primeSubfamily = some g := by
  obtain ⟨hw,hf,hg⟩ := Finset.mem_filter.mp h
  obtain ⟨⟨_,ha⟩,_,_⟩ := (mem_frameWinners hW).mp hw
  dsimp only
  rw [pairedRead_at hW (by omega)]
  exact ⟨hf,hg⟩

/-- The right endpoint of a gap advances by its width on the same physical
sheet. The quotient parity is required even when both phases are wheel units. -/
theorem gap_sheet {W : ℕ} (hW : W%12 = 6) (j a g : ℕ) :
    (W*j+a)%12 = (6*(j%2)+a)%12 ∧
    (W*j+a+g)%12 = (6*(j%2)+a+g)%12 := by
  refine ⟨rail_from_wave_address hW j a, ?_⟩
  simpa only [Nat.add_assoc] using rail_from_wave_address hW j (a+g)

private theorem coprime_reflect {W B n : ℕ} (hW : W ∣ B) (hn : n ≤ B) :
    n.Coprime W ↔ (B-n).Coprime W := by
  have reflect (d : ℕ) (hd : d ∣ W) : d ∣ n ↔ d ∣ B-n := by
    constructor
    · exact Nat.dvd_sub (hd.trans hW)
    · intro h
      simpa only [show B-(B-n) = n by omega] using Nat.dvd_sub (hd.trans hW) h
  have h₁ := Nat.gcd_dvd_right n W
  have h₂ := Nat.gcd_dvd_right (B-n) W
  have same := Nat.dvd_antisymm
    (Nat.dvd_gcd ((reflect _ h₁).1 (Nat.gcd_dvd_left ..)) h₁)
    (Nat.dvd_gcd ((reflect _ h₂).2 (Nat.gcd_dvd_left ..)) h₂)
  change n.gcd W = 1 ↔ (B-n).gcd W = 1
  rw [same]

def openHead (W a g : ℕ) := (Finset.Ioo 0 g).filter fun t => (a+t).Coprime W

/-- Reflection in a multiple of W reverses the open offsets bijectively.
For gaps divisible by three it interchanges the two unit classes modulo three. -/
theorem gap_head_reflection {W B a g : ℕ} (hW : W ∣ B) (h : a+g ≤ B) :
    (openHead W a g).card = (openHead W (B-a-g) g).card := by
  have flip (t : ℕ) (ht : t ≤ g) :
      (a+t).Coprime W ↔ (B-a-g+(g-t)).Coprime W := by
    rw [show B-a-g+(g-t) = B-(a+t) by omega]
    exact coprime_reflect hW (by omega)
  have reflect : (openHead W a g).image (fun t => g-t) = openHead W (B-a-g) g := by
    ext u
    simp only [openHead, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨t,⟨⟨ht,hg⟩,hc⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,(flip t hg.le).1 hc⟩
    · rintro ⟨⟨hu,hg⟩,hc⟩
      have eqn : g-(g-u) = u := by omega
      have hc' := (flip (g-u) (by omega)).2 (by rwa [eqn])
      exact ⟨g-u, ⟨⟨by omega,by omega⟩,hc'⟩, eqn⟩
  rw [← reflect, Finset.card_image_of_injOn]
  intro t ht u hu he
  have h₁ := (Finset.mem_Ioo.mp (Finset.mem_filter.mp ht).1).2
  have h₂ := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2
  change g-t = g-u at he
  omega

open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator (smallRootSurvivorSetRQ)
open Goldbach.Research.PairedContinuation.WaveOwnerCount (futureSources boundary_bank_balance)

/-- Select the actual donor family and geometric complement channel before
reading the future owners. The prime survivors carry the named partner family. -/
theorem family_bank_balance {W B i Q L H z : ℕ} (hW : 0 < W) (bank : Finset ℕ)
    (hb : ∀ d ∈ bank, d ≤ B ∧ (B-d).Prime ∧ i+d ∈ smallRootSurvivorSetRQ Q L H)
    (hz : IsNextPrimeAboveCutoff Q z) (hc : H < z^3) (f g : PrimeSubfamily) :
    let D := bank.filter fun d => primeSubfamilyOf (B-d) = some f ∧ primeSubfamilyOf (i+d) = some g
    (D.filter (fun d => min (B-d) (i+d) ∈ frameWinners W (B+i))).card +
      ∑ p ∈ futureSources Q H, (D.filter (fun d => p*p ≤ i+d ∧ p ∣ i+d)).card = D.card :=
  boundary_bank_balance hW _ (fun d hd => hb d (Finset.mem_filter.mp hd).1) hz hc

private theorem no_bank_of_bit {B t D : ℕ} (hD : D ≤ B)
    (h : (covered (segmentPrime t (1+D)) B D).testBit 0 = false) :
    ¬∃ d, 0 < d ∧ d ≤ D ∧ (B-d).Prime ∧ (t+d).Prime := by
  intro he
  have hit := (covered_iff (t := t) (i := 0) (w := 1) hD (by decide)).2 (by simpa using he)
  simp [h] at hit

set_option maxRecDepth 70000 in
set_option maxHeartbeats 50000000 in
set_option exponentiation.threshold 500000000 in
/-- Two actual targets on the first 23# copy have no donor at depth 4003.
The entire translated bank is exhausted at each individual phase. -/
theorem held_out_bank_misses :
    (¬∃ d, 0 < d ∧ d ≤ 4003 ∧ (223092870-d).Prime ∧ (94302322+d).Prime) ∧
    (¬∃ d, 0 < d ∧ d ≤ 4003 ∧ (223092870-d).Prime ∧ (138404542+d).Prime) := by
  constructor <;> apply no_bank_of_bit (by decide) <;> decide +kernel

set_option maxRecDepth 70000 in
/-- On E4 both orientations actually occur when returning to the preceding
primes of the moving anchor. The numerical smaller endpoint is named first. -/
theorem held_out_family_winners :
    113 ∈ familyWinners 223092870 317395192 .P_R5 .P_R11 ∧
    83 ∈ familyWinners 223092870 361497412 .P_R11 .P_R5 := by
  constructor <;> apply Finset.mem_filter.mpr <;>
    refine ⟨(mem_frameWinners (by decide)).mpr ⟨by decide, ?_, ?_⟩, by decide, by decide⟩ <;>
    exact (isPrimeSqrtExec_eq_true_iff_prime _).mp (by decide +kernel)

/-- Interpolate proposed distances, then check each prime and bound independently. -/
private def edgeDistances : List (List ℕ) := eval%
  (List.range 22).map fun b => (List.range 3).map fun s =>
    ((List.range 278).find? fun d =>
      7 ≤ d && isPrimeSqrtExec (2*s+d) && isPrimeSqrtExec ((b+1)*9699690-d)).getD 0

private def edgeDistance (b s : ℕ) : ℕ := (edgeDistances[b]!)[s]!

set_option maxRecDepth 70000 in
set_option maxHeartbeats 50000000 in
set_option exponentiation.threshold 500000000 in
private theorem boundary_seeds (j : Fin 22) (s : Fin 3) :
    let d := edgeDistance j.val s.val
    (7 ≤ d ∧ d ≤ 277) ∧ (isPrimeSqrtExec ((j.val+1)*9699690-d) = true ∧
      isPrimeSqrtExec (2*s.val+d) = true) := by
  fin_cases j <;> fin_cases s <;> decide +kernel

/-- Every even in all 22 physical copies also has a pair entirely on the four
active prime rails. For phases 0, 2 and 4 the checked bank starts at distance 7. -/
theorem stage_active_winner {E : ℕ} (hl : 9699690 ≤ E) (hu : E < 223092870) (he : E%2 = 0) :
    ∃ a ∈ frameWinners 9699690 E, 7 ≤ a := by
  by_cases h : 6 ≤ E%9699690
  · obtain ⟨d,hd,hm,_,hit⟩ := PrimorialWaveStage19.stage_boundary_winner hl hu he
    exact ⟨_,hit,le_min (by omega) (by omega)⟩
  · let j : Fin 22 := ⟨E/9699690-1,by omega⟩
    let s : Fin 3 := ⟨E%9699690/2,by omega⟩
    have hB : (j.val+1)*9699690 = E/9699690*9699690 := by dsimp [j]; omega
    have hi : 2*s.val = E%9699690 := by dsimp [s]; omega
    obtain ⟨⟨hd,hm⟩,hp,hc⟩ := boundary_seeds j s
    rw [hB] at hp
    rw [hi] at hc
    have hit := (PrimorialWaveSteps.boundary_winner (W := 9699690) (by decide) (by omega)
      ((isPrimeSqrtExec_eq_true_iff_prime _).mp hp)).2 ((isPrimeSqrtExec_eq_true_iff_prime _).mp hc)
    rw [show E/9699690*9699690+E%9699690 = E by omega] at hit
    exact ⟨_,hit,le_min (by omega) (by omega)⟩

theorem stage_active_families {E : ℕ} (hl : 9699690 ≤ E) (hu : E < 223092870) (he : E%2 = 0) :
    ∃ a f g, a ∈ familyWinners 9699690 E f g ∧ f ≠ .P_Lower ∧ g ≠ .P_Lower := by
  obtain ⟨a,hw,ha⟩ := stage_active_winner hl hu he
  obtain ⟨⟨f,g⟩,hfg,_⟩ := (winner_partition (by decide)).mp hw
  obtain ⟨_, hf, hg⟩ := Finset.mem_filter.mp hfg
  have hs := ((mem_frameWinners (by decide)).mp hw).1.2
  refine ⟨a,f,g,hfg,?_,?_⟩
  · rintro rfl
    rcases (lower_iff a).1 hf with h|h|h <;> omega
  · rintro rfl
    rcases (lower_iff (E-a)).1 hg with h|h|h <;> omega

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialWaveSubspecies
