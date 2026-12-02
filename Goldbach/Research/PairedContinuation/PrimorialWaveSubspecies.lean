import Goldbach.Research.PairedContinuation.PrimorialWaveStage19
import Goldbach.Research.PairedContinuation.WaveOwnerCount
import Mathlib.Tactic.Primality

/-! Read the five prime subfamilies from physical FTDM samples. On a gap the
second address is forward. On a Goldbach target it is reflected with borrow. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialWaveSubspecies

open ExactSpecies.FourRailPrimeSpecies
open Goldbach.Research.FlickerFTDMTransmission (pairedRead pairedRead_at frameWinners)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.ProofPathChecks.SixRailWaveSync (rail_from_wave_address)
open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

def activeFamily : Mod12PrimeRail → PrimeSubfamily
  | .R1 => .P_R1 | .R5 => .P_R5 | .R7 => .P_R7 | .R11 => .P_R11

theorem active_family {p : ℕ} (hp : 7 ≤ p) {r : Mod12PrimeRail}
    (hr : mod12PrimeRailOf p = some r) : primeSubfamilyOf p = some (activeFamily r) := by
  have h2 : (p == 2) = false := beq_false_of_ne (by linarith)
  have h3 : (p == 3) = false := beq_false_of_ne (by linarith)
  have h5 : (p == 5) = false := beq_false_of_ne (by linarith)
  cases r <;> simp [primeSubfamilyOf, h2, h3, h5, hr, activeFamily]

theorem lower_iff (n : ℕ) :
    primeSubfamilyOf n = some .P_Lower ↔ n = 2 ∨ n = 3 ∨ n = 5 := by
  by_cases h2 : n = 2
  · subst n; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  by_cases h3 : n = 3
  · subst n; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
  by_cases h5 : n = 5
  · subst n; exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => rfl⟩
  cases h : mod12PrimeRailOf n with
  | none => simp [primeSubfamilyOf, h2, h3, h5, h]
  | some r => cases r <;> simp [primeSubfamilyOf, h2, h3, h5, h]

private theorem family_exists {p : ℕ} (hp : p.Prime) :
    ∃ f, primeSubfamilyOf p = some f := by
  have hc := (primeMinusOne_fourBuckets_klein_semiprime_and_chiral_parity
    (p := p) (a := 1) (b := 1) (z := 1) (ra := .R1) (rb := .R1) hp le_rfl rfl).1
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
  have hmul : 2 * a ≤ E := by
    have := Nat.mul_le_mul_left 2 ha
    exact this.trans (Nat.mul_div_le E 2)
  dsimp only
  rw [pairedRead_at hW (by linarith)]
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
      simpa only [Nat.sub_sub_self hn] using Nat.dvd_sub (hd.trans hW) h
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
    have hsub1 : B - a - g + (g - t) = B - (a + t) := by
      zify [h, show a ≤ B by linarith, show a + g ≤ B from h, show g ≤ B - a from Nat.le_sub_of_add_le' h,
        ht, show a + t ≤ B by linarith]
      linarith
    rw [hsub1]
    exact coprime_reflect hW (by linarith)
  have reflect : (openHead W a g).image (fun t => g-t) = openHead W (B-a-g) g := by
    ext u
    simp only [openHead, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨t,⟨⟨ht,hg⟩,hc⟩,rfl⟩
      have hgt : 0 < g - t := Nat.sub_pos_of_lt hg
      have hsublt : g - t < g := by zify [hg.le]; linarith
      exact ⟨⟨hgt, hsublt⟩, (flip t hg.le).1 hc⟩
    · rintro ⟨⟨hu,hg⟩,hc⟩
      have eqn : g-(g-u) = u := Nat.sub_sub_self hg.le
      have hgu : 0 < g - u := Nat.sub_pos_of_lt hg
      have hgult : g - u < g := by zify [hg.le]; linarith
      have hc' := (flip (g-u) (Nat.sub_le g u)).2 (by rwa [eqn])
      exact ⟨g-u, ⟨⟨hgu, hgult⟩, hc'⟩, eqn⟩
  rw [← reflect, Finset.card_image_of_injOn]
  intro t ht u hu he
  have h₁ := (Finset.mem_Ioo.mp (Finset.mem_filter.mp ht).1).2
  have h₂ := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2
  change g-t = g-u at he
  zify [h₁.le, h₂.le] at he
  linarith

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

private def missesChunks : List (List (ℕ × ℕ × ℕ)) := [
  [(37,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (11,0,0), (13,0,0), (3,0,0), (17,0,0), (19,0,0), (3,0,0), (23,0,0), (5,0,0), (3,0,0), (2819,0,0), (13619,0,0), (3,0,0), (5,0,0), (31,0,0), (3,0,0), (89,0,0), (0,5,5), (3,0,0), (353,0,0), (7,0,0), (3,0,0), (181,0,0), (5,0,0), (3,0,0), (751,0,0), (0,7,79), (3,0,0)],
  [(5,0,0), (3989,0,0), (3,0,0), (61,0,0), (6359,0,0), (3,0,0), (7,0,0), (0,61,587), (3,0,0), (2221,0,0), (5,0,0), (3,0,0), (67,0,0), (7,0,0), (3,0,0), (5,0,0), (0,41,23), (3,0,0), (0,3,3), (41,0,0), (3,0,0), (5573,0,0), (79,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (7,0,0), (11,0,0), (3,0,0), (5,0,0), (0,2243,13)],
  [(3,0,0), (101,0,0), (7,0,0), (3,0,0), (0,3,3), (199,0,0), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (37,0,0), (3581,0,0), (3,0,0), (5,0,0), (3119,0,0), (3,0,0), (7,0,0), (4751,0,0), (3,0,0), (2713,0,0), (13,0,0), (3,0,0), (4243,0,0), (5,0,0), (3,0,0), (47,0,0), (0,2341,4259), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (29,0,0)],
  [(61,0,0), (3,0,0), (0,3,3), (0,157,83), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (11,0,0), (2731,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (13,0,0), (31,0,0), (3,0,0), (43,0,0), (3709,0,0), (3,0,0), (139,0,0), (5,0,0), (3,0,0), (0,3,3), (59,0,0), (3,0,0), (5,0,0), (13,0,0), (3,0,0), (1087,0,0), (11,0,0), (3,0,0)],
  [(1627,0,0), (7,0,0), (3,0,0), (131,0,0), (5,0,0), (3,0,0), (0,3,3), (73,0,0), (3,0,0), (5,0,0), (11579,0,0), (3,0,0), (109,0,0), (0,5,5), (3,0,0), (7,0,0), (17,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (13,0,0), (7,0,0), (3,0,0), (5,0,0), (29,0,0), (3,0,0), (0,3,3), (43,0,0), (3,0,0), (3853,0,0), (11,0,0)],
  [(3,0,0), (17,0,0), (5,0,0), (3,0,0), (7,0,0), (107,0,0), (3,0,0), (5,0,0), (179,0,0), (3,0,0), (11,0,0), (7,0,0), (3,0,0), (31,0,0), (41,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (59,0,0), (19,0,0), (3,0,0), (5,0,0), (47,0,0), (3,0,0), (7,0,0), (0,5,5), (3,0,0), (13,0,0), (10753,0,0), (3,0,0), (229,0,0)],
  [(5,0,0), (3,0,0), (0,3,3), (17,0,0), (3,0,0), (5,0,0), (89,0,0), (3,0,0), (0,3,3), (13,0,0), (3,0,0), (11,0,0), (31,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (3511,0,0), (523,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (41,0,0), (71,0,0), (3,0,0), (19,0,0), (0,7,11), (3,0,0), (1871,0,0), (5,0,0), (3,0,0)],
  [(499,0,0), (11,0,0), (3,0,0), (5,0,0), (12457,0,0), (3,0,0), (47,0,0), (2357,0,0), (3,0,0), (1489,0,0), (7,0,0), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (127,0,0), (13,0,0), (3,0,0), (5,0,0), (151,0,0), (3,0,0), (67,0,0), (17,0,0), (3,0,0), (7,0,0), (109,0,0), (3,0,0), (193,0,0), (5,0,0), (3,0,0), (0,3,3), (7,0,0)],
  [(3,0,0), (5,0,0), (11,0,0), (3,0,0), (271,0,0), (827,0,0), (3,0,0), (17,0,0), (23,0,0), (3,0,0), (13,0,0), (5,0,0), (3,0,0), (7,0,0), (9811,0,0), (3,0,0), (5,0,0), (173,0,0), (3,0,0), (19,0,0), (7,0,0), (3,0,0), (811,0,0), (13,0,0), (3,0,0), (73,0,0), (5,0,0), (3,0,0), (0,3,3), (43,0,0), (3,0,0), (5,0,0)],
  [(359,0,0), (3,0,0), (7,0,0), (11,0,0), (3,0,0), (769,0,0), (19,0,0), (3,0,0), (37,0,0), (5,0,0), (3,0,0), (3631,0,0), (0,11,17), (3,0,0), (5,0,0), (0,7,2381), (3,0,0), (13,0,0), (0,5,5), (3,0,0), (5323,0,0), (293,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (17,0,0), (0,53,31), (3,0,0), (5,0,0), (7,0,0), (3,0,0)],
  [(9151,0,0), (0,5,5), (3,0,0), (1567,0,0), (11,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (53,0,0), (0,29,677), (3,0,0), (5,0,0), (23,0,0), (3,0,0), (11,0,0), (2861,0,0), (3,0,0), (41,0,0), (7,0,0), (3,0,0), (149,0,0), (5,0,0), (3,0,0), (13,0,0), (3967,0,0), (3,0,0), (5,0,0), (17,0,0), (3,0,0), (0,3,3), (19,0,0)],
  [(3,0,0), (7,0,0), (73,0,0), (3,0,0), (23,0,0), (5,0,0), (3,0,0), (31,0,0), (7,0,0), (3,0,0), (5,0,0), (97,0,0), (3,0,0), (17,0,0), (127,0,0), (3,0,0), (11,0,0), (83,0,0), (3,0,0), (43,0,0), (5,0,0), (3,0,0), (7,0,0), (0,419,13), (3,0,0), (5,0,0), (3863,0,0), (3,0,0), (0,3,3), (7,0,0), (3,0,0), (13,0,0)],
  [(0,8221,11), (3,0,0), (673,0,0), (5,0,0), (3,0,0), (19,0,0), (11,0,0), (3,0,0), (5,0,0), (131,0,0), (3,0,0), (7,0,0), (13,0,0), (3,0,0), (0,3,3), (17,0,0), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (0,3,3), (197,0,0), (3,0,0), (5,0,0), (19,0,0), (3,0,0), (0,3,3), (0,5,5), (3,0,0), (0,3,3), (29,0,0), (3,0,0)],
  [(7,0,0), (5,0,0), (3,0,0), (887,0,0), (41,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (23,0,0), (0,5,5), (3,0,0), (241,0,0), (71,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (11,0,0), (13,0,0), (3,0,0), (5,0,0), (4507,0,0), (3,0,0), (0,3,3), (2389,0,0), (3,0,0), (29,0,0), (7,0,0), (3,0,0), (19,0,0), (5,0,0)],
  [(3,0,0), (79,0,0), (17,0,0), (3,0,0), (5,0,0), (0,4051,7), (3,0,0), (0,3,3), (11,0,0), (3,0,0), (7,0,0), (4217,0,0), (3,0,0), (13,0,0), (5,0,0), (3,0,0), (419,0,0), (7,0,0), (3,0,0), (5,0,0), (619,0,0), (3,0,0), (659,0,0), (23,0,0), (3,0,0), (103,0,0), (13,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (7,0,0)],
  [(4663,0,0), (3,0,0), (5,0,0), (31,0,0), (3,0,0), (7591,0,0), (7,0,0), (3,0,0), (53,0,0), (11,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (23,0,0), (1049,0,0), (3,0,0), (5,0,0), (0,11,229), (3,0,0), (7,0,0), (17,0,0), (3,0,0), (19,0,0), (0,29,17), (3,0,0), (577,0,0), (5,0,0), (3,0,0), (6841,0,0), (12541,0,0), (3,0,0)],
  [(5,0,0), (13,0,0), (3,0,0), (8563,0,0), (0,5,5), (3,0,0), (17,0,0), (5387,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (131,0,0), (157,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (29,0,0), (271,0,0), (3,0,0), (11,0,0), (281,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (13,0,0), (23,0,0), (3,0,0), (5,0,0), (41,0,0)],
  [(3,0,0), (31,0,0), (211,0,0), (3,0,0), (4027,0,0), (7,0,0), (3,0,0), (1229,0,0), (5,0,0), (3,0,0), (89,0,0), (11,0,0), (3,0,0), (5,0,0), (0,5333,7), (3,0,0), (19,0,0), (0,5,5), (3,0,0), (7,0,0), (227,0,0), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (17,0,0), (7,0,0), (3,0,0), (5,0,0), (73,0,0), (3,0,0), (113,0,0)],
  [(31,0,0), (3,0,0), (13,0,0), (19,0,0), (3,0,0), (2153,0,0), (5,0,0), (3,0,0), (7,0,0), (443,0,0), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (313,0,0), (7,0,0), (3,0,0), (107,0,0), (53,0,0), (3,0,0), (257,0,0), (5,0,0), (3,0,0), (11,0,0), (857,0,0), (3,0,0), (5,0,0), (17,0,0), (3,0,0), (7,0,0), (47,0,0), (3,0,0)],
  [(223,0,0), (23,0,0), (3,0,0), (5039,0,0), (5,0,0), (3,0,0), (337,0,0), (0,2153,11), (3,0,0), (5,0,0), (83,0,0), (3,0,0), (17,0,0), (11,0,0), (3,0,0), (0,3,3), (0,401,41), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (37,0,0), (13,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (0,3,3), (19,0,0), (3,0,0), (31,0,0), (149,0,0)],
  [(3,0,0), (0,3,3), (5,0,0), (3,0,0), (0,3,3), (61,0,0), (3,0,0), (5,0,0), (653,0,0), (3,0,0), (1543,0,0), (59,0,0), (3,0,0), (47,0,0), (7,0,0), (3,0,0), (13,0,0), (5,0,0), (3,0,0), (0,3,3), (0,7,37), (3,0,0), (5,0,0), (0,11,7), (3,0,0), (11,0,0), (37,0,0), (3,0,0), (7,0,0), (13,0,0), (3,0,0), (17,0,0)],
  [(5,0,0), (3,0,0), (19,0,0), (7,0,0), (3,0,0), (5,0,0), (23,0,0), (3,0,0), (1721,0,0), (4643,0,0), (3,0,0), (0,3,3), (0,71,7), (3,0,0), (79,0,0), (5,0,0), (3,0,0), (7,0,0), (11597,0,0), (3,0,0), (5,0,0), (19,0,0), (3,0,0), (13,0,0), (7,0,0), (3,0,0), (11,0,0), (4357,0,0), (3,0,0), (23,0,0), (5,0,0), (3,0,0)],
  [(29,0,0), (17,0,0), (3,0,0), (5,0,0), (13,0,0), (3,0,0), (7,0,0), (283,0,0), (3,0,0), (71,0,0), (67,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (73,0,0), (11,0,0), (3,0,0), (5,0,0), (499,0,0), (3,0,0), (947,0,0), (163,0,0), (3,0,0), (571,0,0), (353,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (13,0,0), (2617,0,0)],
  [(3,0,0), (5,0,0), (7,0,0), (3,0,0), (37,0,0), (0,5,5), (3,0,0), (2083,0,0), (0,7,137), (3,0,0), (3847,0,0), (5,0,0), (3,0,0), (397,0,0), (19,0,0), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (0,3,3), (17,0,0), (3,0,0), (43,0,0), (7,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (11,0,0), (79,0,0), (3,0,0), (5,0,0)],
  [(0,13,7), (3,0,0), (23,0,0), (0,5,5), (3,0,0), (7,0,0), (1213,0,0), (3,0,0), (607,0,0), (5,0,0), (3,0,0), (557,0,0), (7,0,0), (3,0,0), (5,0,0), (0,59,1049), (3,0,0), (0,3,3), (11,0,0), (3,0,0), (19,0,0), (41,0,0), (3,0,0), (29,0,0), (5,0,0), (3,0,0), (7,0,0), (0,11,61), (3,0,0), (5,0,0), (9739,0,0), (3,0,0)],
  [(461,0,0), (7,0,0), (3,0,0), (0,3,3), (9127,0,0), (3,0,0), (53,0,0), (5,0,0), (3,0,0), (491,0,0), (7477,0,0), (3,0,0), (5,0,0), (2699,0,0), (3,0,0), (7,0,0), (23,0,0), (3,0,0), (10781,0,0), (11,0,0), (3,0,0), (89,0,0), (5,0,0), (3,0,0), (17,0,0), (13,0,0), (3,0,0), (5,0,0), (59,0,0), (3,0,0), (11,0,0), (223,0,0)],
  [(3,0,0), (431,0,0), (2203,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (23,0,0), (0,101,797), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (19,0,0), (0,5,5), (3,0,0), (67,0,0), (29,0,0), (3,0,0), (13,0,0), (5,0,0), (3,0,0), (0,3,3), (31,0,0), (3,0,0), (5,0,0), (17,0,0), (3,0,0), (379,0,0), (701,0,0), (3,0,0), (11,0,0)],
  [(7,0,0), (3,0,0), (401,0,0), (5,0,0), (3,0,0), (0,3,3), (4513,0,0), (3,0,0), (5,0,0), (101,0,0), (3,0,0), (17,0,0), (0,5,5), (3,0,0), (7,0,0), (389,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (179,0,0), (7,0,0), (3,0,0), (5,0,0), (37,0,0), (3,0,0), (13,0,0), (6029,0,0), (3,0,0), (3571,0,0), (6763,0,0), (3,0,0)],
  [(11,0,0), (5,0,0), (3,0,0), (7,0,0), (7457,0,0), (3,0,0), (5,0,0), (13,0,0), (3,0,0), (251,0,0), (7,0,0), (3,0,0), (23,0,0), (17,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (107,0,0), (67,0,0), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (7,0,0), (19,0,0), (3,0,0), (79,0,0), (331,0,0), (3,0,0), (17,0,0), (5,0,0)],
  [(3,0,0), (11,0,0), (43,0,0), (3,0,0), (5,0,0), (0,7,313), (3,0,0), (47,0,0), (29,0,0), (3,0,0), (73,0,0), (4409,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (0,3,3), (97,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (61,0,0), (11,0,0), (3,0,0), (41,0,0), (23,0,0), (3,0,0), (6719,0,0), (5,0,0), (3,0,0), (19,0,0)],
  [(17,0,0), (3,0,0), (5,0,0), (4337,0,0), (3,0,0), (29,0,0), (137,0,0), (3,0,0), (13,0,0), (7,0,0), (3,0,0), (373,0,0), (5,0,0), (3,0,0), (101,0,0), (0,7,47), (3,0,0), (5,0,0), (19,0,0), (3,0,0), (1009,0,0), (13,0,0), (3,0,0), (7,0,0), (11,0,0), (3,0,0), (479,0,0), (5,0,0), (3,0,0), (0,3,3), (7,0,0), (3,0,0)],
  [(5,0,0), (1381,0,0), (3,0,0), (11,0,0), (157,0,0), (3,0,0), (151,0,0), (37,0,0), (3,0,0), (127,0,0), (5,0,0), (3,0,0), (7,0,0), (59,0,0), (3,0,0), (5,0,0), (2521,0,0), (3,0,0), (31,0,0), (7,0,0), (3,0,0), (0,3,3), (0,83,17), (3,0,0), (19,0,0), (5,0,0), (3,0,0), (2879,0,0), (13,0,0), (3,0,0), (5,0,0), (23,0,0)],
  [(3,0,0), (7,0,0), (0,5,5), (3,0,0), (11,0,0), (47,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (3041,0,0), (19,0,0), (3,0,0), (5,0,0), (0,7,13), (3,0,0), (0,3,3), (31,0,0), (3,0,0), (0,3,3), (0,131,11), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (67,0,0), (11,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (0,3,3)],
  [(2063,0,0), (3,0,0), (7717,0,0), (13,0,0), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (59,0,0), (0,37,17), (3,0,0), (5,0,0), (71,0,0), (3,0,0), (0,3,3), (53,0,0), (3,0,0), (19,0,0), (7,0,0), (3,0,0), (41,0,0), (5,0,0), (3,0,0), (17,0,0), (0,7,7591), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (13,0,0), (149,0,0), (3,0,0)],
  [(7,0,0), (139,0,0), (3,0,0), (103,0,0), (5,0,0), (3,0,0), (11,0,0), (7,0,0), (3,0,0), (5,0,0), (13,0,0), (3,0,0), (3089,0,0), (0,5,5), (3,0,0), (31,0,0), (797,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (7,0,0), (29,0,0), (3,0,0), (5,0,0), (17,0,0), (3,0,0), (23,0,0), (7,0,0), (3,0,0), (0,3,3), (0,13,719)],
  [(3,0,0), (109,0,0), (5,0,0), (3,0,0), (13,0,0), (6151,0,0), (3,0,0), (5,0,0), (107,0,0), (3,0,0), (7,0,0), (1583,0,0), (3,0,0), (61,0,0), (31,0,0), (3,0,0), (14563,0,0), (5,0,0), (3,0,0), (29,0,0), (113,0,0), (3,0,0), (5,0,0), (11447,0,0), (3,0,0), (43,0,0), (269,0,0), (3,0,0), (8863,0,0), (11,0,0), (3,0,0), (7,0,0)],
  [(5,0,0), (3,0,0), (0,3,3), (0,41,13), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (11,0,0), (23,0,0), (3,0,0), (13,0,0), (17,0,0), (3,0,0), (277,0,0), (5,0,0), (3,0,0), (463,0,0), (47,0,0), (3,0,0), (5,0,0), (1307,0,0), (3,0,0), (0,3,3), (13,0,0), (3,0,0), (3067,0,0), (7,0,0), (3,0,0), (17,0,0), (5,0,0), (3,0,0)],
  [(23,0,0), (3391,0,0), (3,0,0), (5,0,0), (43,0,0), (3,0,0), (7607,0,0), (239,0,0), (3,0,0), (7,0,0), (61,0,0), (3,0,0), (31,0,0), (5,0,0), (3,0,0), (41,0,0), (7,0,0), (3,0,0), (5,0,0), (4591,0,0), (3,0,0), (0,3,3), (19,0,0), (3,0,0), (307,0,0), (0,967,7), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (7,0,0), (11,0,0)],
  [(3,0,0), (5,0,0), (0,31,17), (3,0,0), (4073,0,0), (7,0,0), (3,0,0), (0,3,3), (0,11,6781), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (0,3,3), (23,0,0), (3,0,0), (5,0,0), (0,757,13), (3,0,0), (7,0,0), (97,0,0), (3,0,0), (0,3,3), (79,0,0), (3,0,0), (13,0,0), (5,0,0), (3,0,0), (19,0,0), (227,0,0), (3,0,0), (5,0,0)],
  [(11,0,0), (3,0,0), (67,0,0), (0,5,5), (3,0,0), (23,0,0), (13,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (11,0,0), (2269,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (683,0,0), (17,0,0), (3,0,0), (389,0,0), (0,7,17), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (43,0,0), (0,13,11), (3,0,0), (5,0,0), (2441,0,0), (3,0,0)],
  [(13,0,0), (11,0,0), (3,0,0), (17,0,0), (7,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (31,0,0), (8039,0,0), (3,0,0), (5,0,0), (13,0,0), (3,0,0), (37,0,0), (233,0,0), (3,0,0), (7,0,0), (23,0,0), (3,0,0), (19,0,0), (5,0,0), (3,0,0), (0,3,3), (7,0,0), (3,0,0), (5,0,0), (14783,0,0), (3,0,0), (131,0,0), (47,0,0)],
  [(3,0,0), (29,0,0), (11,0,0), (3,0,0), (61,0,0), (5,0,0), (3,0,0), (7,0,0), (19,0,0), (3,0,0), (5,0,0), (349,0,0), (3,0,0), (11,0,0), (7,0,0), (3,0,0), (0,3,3), (7793,0,0), (3,0,0), (2399,0,0), (5,0,0), (3,0,0), (17,0,0), (0,127,7), (3,0,0), (5,0,0), (0,19,31), (3,0,0), (7,0,0), (0,5,5), (3,0,0), (0,3,3)],
  [(271,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (757,0,0), (0,89,13), (3,0,0), (5,0,0), (971,0,0), (3,0,0), (89,0,0), (0,5,5), (3,0,0), (11,0,0), (59,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (0,3,3), (83,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (647,0,0), (13,0,0), (3,0,0), (167,0,0), (547,0,0), (3,0,0)],
  [(73,0,0), (5,0,0), (3,0,0), (6779,0,0), (11,0,0), (3,0,0), (5,0,0), (467,0,0), (3,0,0), (17,0,0), (0,5,5), (3,0,0), (9733,0,0), (7,0,0), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (0,3,3), (0,7,59), (3,0,0), (5,0,0), (0,37,7), (3,0,0), (29,0,0), (9323,0,0), (3,0,0), (7,0,0), (41,0,0), (3,0,0), (37,0,0), (5,0,0)],
  [(3,0,0), (193,0,0), (7,0,0), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (19,0,0), (0,5,5), (3,0,0), (59,0,0), (17,0,0), (3,0,0), (179,0,0), (5,0,0), (3,0,0), (7,0,0), (0,1277,281), (3,0,0), (5,0,0), (263,0,0), (3,0,0), (97,0,0), (7,0,0), (3,0,0), (1553,0,0), (19,0,0), (3,0,0), (13,0,0), (5,0,0), (3,0,0), (0,3,3)],
  [(2287,0,0), (3,0,0), (5,0,0), (37,0,0), (3,0,0), (7,0,0), (11,0,0), (3,0,0), (83,0,0), (13,0,0), (3,0,0), (67,0,0), (5,0,0), (3,0,0), (0,3,3), (4889,0,0), (3,0,0), (5,0,0), (29,0,0), (3,0,0), (23,0,0), (0,5,5), (3,0,0), (3637,0,0), (311,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (6521,0,0), (17,0,0), (3,0,0)],
  [(5,0,0), (7,0,0), (3,0,0), (13,0,0), (79,0,0), (3,0,0), (0,3,3), (11,0,0), (3,0,0), (293,0,0), (5,0,0), (3,0,0), (173,0,0), (12941,0,0), (3,0,0), (5,0,0), (13,0,0), (3,0,0), (11,0,0), (19,0,0), (3,0,0), (0,3,3), (7,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (47,0,0), (223,0,0), (3,0,0), (5,0,0), (103,0,0)],
  [(3,0,0), (0,3,3), (23,0,0), (3,0,0), (7,0,0), (127,0,0), (3,0,0), (14461,0,0), (5,0,0), (3,0,0), (13,0,0), (7,0,0), (3,0,0), (5,0,0), (67,0,0), (3,0,0), (11399,0,0), (17,0,0), (3,0,0), (11,0,0), (7489,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (7,0,0), (6569,0,0), (3,0,0), (5,0,0), (89,0,0), (3,0,0), (1451,0,0)],
  [(7,0,0), (3,0,0), (17,0,0), (0,167,11), (3,0,0), (163,0,0), (5,0,0), (3,0,0), (1049,0,0), (11,0,0), (3,0,0), (5,0,0), (19,0,0), (3,0,0), (7,0,0), (1109,0,0), (3,0,0), (13,0,0), (37,0,0), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (0,3,3), (61,0,0), (3,0,0), (5,0,0), (13217,0,0), (3,0,0), (71,0,0), (13,0,0), (3,0,0)],
  [(31,0,0), (0,103,5689), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (29,0,0), (23,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (101,0,0), (11083,0,0), (3,0,0), (439,0,0), (317,0,0), (3,0,0), (19,0,0), (5,0,0), (3,0,0), (11,0,0), (0,31,19), (3,0,0), (5,0,0), (47,0,0), (3,0,0), (59,0,0), (0,5,5), (3,0,0), (23,0,0), (7,0,0)],
  [(3,0,0), (53,0,0), (5,0,0), (3,0,0), (7331,0,0), (13,0,0), (3,0,0), (5,0,0), (6343,0,0), (3,0,0), (0,3,3), (11,0,0), (3,0,0), (7,0,0), (83,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (0,3,3), (7,0,0), (3,0,0), (5,0,0), (17,0,0), (3,0,0), (337,0,0), (0,5,5), (3,0,0), (37,0,0), (7577,0,0), (3,0,0), (13,0,0)],
  [(5,0,0), (3,0,0), (7,0,0), (0,29,23), (3,0,0), (5,0,0), (2027,0,0), (3,0,0), (17,0,0), (7,0,0), (3,0,0), (19,0,0), (11,0,0), (3,0,0), (457,0,0), (5,0,0), (3,0,0), (0,3,3), (41,0,0), (3,0,0), (5,0,0), (0,11,223), (3,0,0), (7,0,0), (12659,0,0), (3,0,0), (251,0,0), (0,47,37), (3,0,0), (29,0,0), (5,0,0), (3,0,0)],
  [(0,3,3), (37,0,0), (3,0,0), (5,0,0), (73,0,0), (3,0,0), (13,0,0), (0,5,5), (3,0,0), (0,3,3), (17,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (0,3,3), (821,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (0,3,3), (0,5,5), (3,0,0), (11,0,0), (0,7,79), (3,0,0), (17,0,0), (5,0,0), (3,0,0), (6637,0,0), (431,0,0)],
  [(3,0,0), (5,0,0), (4519,0,0), (3,0,0), (19,0,0), (0,5,5), (3,0,0), (131,0,0), (7,0,0), (3,0,0), (383,0,0), (5,0,0), (3,0,0), (13,0,0), (11,0,0), (3,0,0), (5,0,0), (23,0,0), (3,0,0), (0,3,3), (0,5,5), (3,0,0), (7,0,0), (19,0,0), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (359,0,0), (7,0,0), (3,0,0), (5,0,0)],
  [(0,1409,17), (3,0,0), (3371,0,0), (5897,0,0), (3,0,0), (0,3,3), (47,0,0), (3,0,0), (23,0,0), (5,0,0), (3,0,0), (7,0,0), (8443,0,0), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (0,3,3), (7,0,0), (3,0,0), (13,0,0), (0,71,59), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (11,0,0), (1627,0,0), (3,0,0), (5,0,0), (1201,0,0), (3,0,0)],
  [(7,0,0), (13,0,0), (3,0,0), (127,0,0), (0,17,857), (3,0,0), (191,0,0), (5,0,0), (3,0,0), (0,3,3), (107,0,0), (3,0,0), (5,0,0), (41,0,0), (3,0,0), (109,0,0), (11,0,0), (3,0,0), (71,0,0), (179,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (139,0,0), (31,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (43,0,0), (491,0,0)],
  [(3,0,0), (17,0,0), (229,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (1129,0,0), (13,0,0), (3,0,0), (5,0,0), (0,3203,11), (3,0,0), (23,0,0), (29,0,0), (3,0,0), (0,3,3), (7,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (19,0,0), (1237,0,0), (3,0,0), (5,0,0), (97,0,0), (3,0,0), (11,0,0), (0,5,5), (3,0,0), (7,0,0)],
  [(0,179,5387), (3,0,0), (13,0,0), (5,0,0), (3,0,0), (1097,0,0), (7,0,0), (3,0,0), (5,0,0), (19,0,0), (3,0,0), (29,0,0), (181,0,0), (3,0,0), (6907,0,0), (13,0,0), (3,0,0), (5431,0,0), (5,0,0), (3,0,0), (7,0,0), (6491,0,0), (3,0,0), (5,0,0), (1483,0,0), (3,0,0), (37,0,0), (7,0,0), (3,0,0), (11,0,0), (0,223,41), (3,0,0)],
  [(977,0,0), (5,0,0), (3,0,0), (0,3,3), (199,0,0), (3,0,0), (5,0,0), (83,0,0), (3,0,0), (7,0,0), (53,0,0), (3,0,0), (0,3,3), (929,0,0), (3,0,0), (19,0,0), (5,0,0), (3,0,0), (23,0,0), (11,0,0), (3,0,0), (5,0,0), (13,0,0), (3,0,0), (0,3,3), (257,0,0), (3,0,0), (101,0,0), (109,0,0), (3,0,0), (7,0,0), (5,0,0)],
  [(3,0,0), (89,0,0), (19,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (17,0,0), (41,0,0), (3,0,0), (0,3,3), (0,7,191), (3,0,0), (317,0,0), (5,0,0), (3,0,0), (13,0,0), (8017,0,0), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (0,3,3), (0,5,5), (3,0,0), (1061,0,0), (7,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (11,0,0)],
  [(23,0,0), (3,0,0), (5,0,0), (139,0,0), (3,0,0), (137,0,0), (61,0,0), (3,0,0), (7,0,0), (17,0,0), (3,0,0), (113,0,0), (5,0,0), (3,0,0), (0,3,3), (7,0,0), (3,0,0), (5,0,0), (157,0,0), (3,0,0), (31,0,0), (11,0,0), (3,0,0), (13,0,0), (479,0,0), (3,0,0), (17,0,0), (5,0,0), (3,0,0), (7,0,0), (79,0,0), (3,0,0)],
  [(5,0,0), (269,0,0), (3,0,0), (9883,0,0), (7,0,0), (3,0,0), (179,0,0), (1093,0,0), (3,0,0), (37,0,0), (5,0,0), (3,0,0), (9337,0,0), (131,0,0), (3,0,0), (5,0,0), (0,17,11), (3,0,0), (7,0,0), (31,0,0), (3,0,0), (0,3,3), (11,0,0), (3,0,0), (0,3,3), (5,0,0), (3,0,0), (0,3,3), (17,0,0), (3,0,0), (5,0,0), (0,7,17)],
  [(3,0,0), (11,0,0), (0,5,5), (3,0,0), (193,0,0), (23,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (0,3,3), (13,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (0,3,3), (0,5,5), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)]]

private def chkMiss (k : ℕ) : Bool :=
  if Nat.blt k 2002 then
    let d := 2 * k + 1
    let t := (missesChunks[k / 32]!)[k % 32]!
    let qu := t.1
    if Nat.blt 0 qu then
      Nat.ble 2 qu && Nat.blt qu (223092870 - d) && ((223092870 - d) % qu == 0)
    else
      let qa := t.2.1
      let qb := t.2.2
      Nat.ble 2 qa && Nat.blt qa (94302322 + d) && ((94302322 + d) % qa == 0) &&
      Nat.ble 2 qb && Nat.blt qb (138404542 + d) && ((138404542 + d) % qb == 0)
  else true

private theorem miss_0 : allTree chkMiss 8 0 = true := rfl
private theorem miss_1 : allTree chkMiss 8 256 = true := rfl
private theorem miss_2 : allTree chkMiss 8 512 = true := rfl
private theorem miss_3 : allTree chkMiss 8 768 = true := rfl
private theorem miss_4 : allTree chkMiss 8 1024 = true := rfl
private theorem miss_5 : allTree chkMiss 8 1280 = true := rfl
private theorem miss_6 : allTree chkMiss 8 1536 = true := rfl
private theorem miss_7 : allTree chkMiss 8 1792 = true := rfl

private theorem chkMiss_at {k : ℕ} (hk : k < 2002) : chkMiss k = true := by
  have hlt : k < 2048 := lt_trans hk (by norm_num)
  rcases lt_or_ge k 1024 with h4 | h4
  · rcases lt_or_ge k 512 with h2 | h2
    · rcases lt_or_ge k 256 with h1 | h1
      · exact allTree_sound chkMiss 8 0 k miss_0 (Nat.zero_le k) h1
      · exact allTree_sound chkMiss 8 256 k miss_1 h1 h2
    · rcases lt_or_ge k 768 with h3 | h3
      · exact allTree_sound chkMiss 8 512 k miss_2 h2 h3
      · exact allTree_sound chkMiss 8 768 k miss_3 h3 h4
  · rcases lt_or_ge k 1536 with h6 | h6
    · rcases lt_or_ge k 1280 with h5 | h5
      · exact allTree_sound chkMiss 8 1024 k miss_4 h4 h5
      · exact allTree_sound chkMiss 8 1280 k miss_5 h5 h6
    · rcases lt_or_ge k 1792 with h7 | h7
      · exact allTree_sound chkMiss 8 1536 k miss_6 h6 h7
      · exact allTree_sound chkMiss 8 1792 k miss_7 h7 hlt

private theorem not_prime_of_mod_zero {n q : ℕ} (hq2 : 2 ≤ q) (hql : q < n) (hm : n % q = 0) :
    ¬n.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hq2 hql

/-- Two actual targets on the first 23# copy have no donor at depth 4003.
The entire translated bank is exhausted at each individual phase. -/
theorem held_out_bank_misses :
    (¬∃ d, 0 < d ∧ d ≤ 4003 ∧ (223092870-d).Prime ∧ (94302322+d).Prime) ∧
    (¬∃ d, 0 < d ∧ d ≤ 4003 ∧ (223092870-d).Prime ∧ (138404542+d).Prime) := by
  have miss_target (t : ℕ) (ht : t = 94302322 ∨ t = 138404542) :
      ¬∃ d, 0 < d ∧ d ≤ 4003 ∧ (223092870-d).Prime ∧ (t+d).Prime := by
    rintro ⟨d, hd0, hdle, hpu, hpl⟩
    by_cases heven : d % 2 = 0
    · have h2dvd : 2 ∣ 223092870 - d := by
        obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m := ⟨d / 2, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)).symm⟩
        have hm : m ≤ 2001 := by linarith
        refine ⟨111546435 - m, ?_⟩
        zify [hm, show 2 * m ≤ 223092870 by linarith, show m ≤ 111546435 by linarith]
        linarith
      exact Nat.not_prime_of_dvd_of_lt h2dvd (le_refl 2) (by zify [show d ≤ 223092870 by linarith]; linarith) hpu
    · have hodd : d % 2 = 1 := by
        have hlt := Nat.mod_lt d Nat.zero_lt_two
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
        · exact absurd h0 heven
        · exact h1
      let k := d / 2
      have hd_eq : 2 * k + 1 = d := by
        have hdiv := Nat.div_add_mod d 2
        rw [hodd] at hdiv; exact hdiv
      have hk : k < 2002 := by linarith
      have hc := chkMiss_at hk
      have hk_blt : Nat.blt k 2002 = true := Nat.blt_eq.mpr hk
      simp only [chkMiss, hk_blt, ↓reduceIte, hd_eq] at hc
      split_ifs at hc with hpos
      · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hc
        exact not_prime_of_mod_zero hc.1.1 hc.1.2 hc.2 hpu
      · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hc
        rcases ht with rfl | rfl
        · exact not_prime_of_mod_zero hc.1.1.1.1.1 hc.1.1.1.1.2 hc.1.1.1.2 hpl
        · exact not_prime_of_mod_zero hc.1.1.2 hc.1.2 hc.2 hpl
  exact ⟨miss_target 94302322 (Or.inl rfl), miss_target 138404542 (Or.inr rfl)⟩

/-- On E4 both orientations actually occur when returning to the preceding
primes of the moving anchor. The numerical smaller endpoint is named first. -/
theorem held_out_family_winners :
    113 ∈ familyWinners 223092870 317395192 .P_R5 .P_R11 ∧
    83 ∈ familyWinners 223092870 361497412 .P_R11 .P_R5 := by
  constructor <;> apply Finset.mem_filter.mpr <;>
    refine ⟨(mem_frameWinners (by norm_num)).mpr ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, rfl, rfl⟩
  · exact (isPrimeSqrtExec_eq_true_iff_prime 113).mp rfl
  · rw [show 317395192 - 113 = 317395079 from rfl]
    primality (cert := .witnesses [
      .lucas {root := 11, primeFactors := [2, 7, 11, 13, 23, 61, 113]}])
  · exact (isPrimeSqrtExec_eq_true_iff_prime 83).mp rfl
  · rw [show 361497412 - 83 = 361497329 from rfl]
    primality (cert := .witnesses [
      .lucas {root := 3, primeFactors := [2, 41, 551063]}, .lucas {root := 5, primeFactors := [2, 275531]}, .lucas {root := 2, primeFactors := [2, 5, 59, 467]}])

private def edgeTriple : ℕ → ℕ × ℕ × ℕ
  | 0 => (23, 41, 37)
  | 1 => (29, 29, 37)
  | 2 => (43, 59, 43)
  | 3 => (31, 41, 67)
  | 4 => (47, 101, 103)
  | 5 => (43, 71, 43)
  | 6 => (23, 29, 37)
  | 7 => (79, 137, 79)
  | 8 => (41, 41, 103)
  | 9 => (23, 239, 67)
  | 10 => (37, 71, 37)
  | 11 => (23, 41, 79)
  | 12 => (37, 59, 37)
  | 13 => (31, 41, 37)
  | 14 => (31, 191, 109)
  | 15 => (41, 41, 277)
  | 16 => (31, 59, 97)
  | 17 => (23, 179, 97)
  | 18 => (29, 29, 229)
  | 19 => (29, 29, 37)
  | 20 => (31, 59, 43)
  | 21 => (23, 41, 43)
  | _ => (0, 0, 0)

private def edgeDistance (b s : ℕ) : ℕ :=
  let t := edgeTriple b
  if s = 0 then t.1 else if s = 1 then t.2.1 else t.2.2

private theorem edgeDist_small_chk :
    (List.range 22).all (fun j => (List.range 3).all fun s =>
      let d := edgeDistance j s
      Nat.ble 7 d && Nat.ble d 277 && isPrimeSqrtExec (2 * s + d)) = true := rfl

private theorem bu_0 {j : ℕ} (hj : j < 6) (s : Fin 3) :
    ((j + 1) * 9699690 - edgeDistance j s.val).Prime := by
  interval_cases j <;> fin_cases s <;> (dsimp [edgeDistance, edgeTriple]; norm_num only)

private theorem bu_1 {j : ℕ} (hj1 : 6 ≤ j) (hj2 : j < 12) (s : Fin 3) :
    ((j + 1) * 9699690 - edgeDistance j s.val).Prime := by
  interval_cases j <;> fin_cases s <;> (dsimp [edgeDistance, edgeTriple]; norm_num only)

private theorem bu_2 {j : ℕ} (hj1 : 12 ≤ j) (hj2 : j < 17) (s : Fin 3) :
    ((j + 1) * 9699690 - edgeDistance j s.val).Prime := by
  interval_cases j <;> fin_cases s <;> (dsimp [edgeDistance, edgeTriple]; norm_num only)

private theorem bu_3 {j : ℕ} (hj1 : 17 ≤ j) (hj2 : j < 22) (s : Fin 3) :
    ((j + 1) * 9699690 - edgeDistance j s.val).Prime := by
  interval_cases j <;> fin_cases s <;> (dsimp [edgeDistance, edgeTriple]; norm_num only)

private theorem boundary_upper_prime (j : Fin 22) (s : Fin 3) :
    ((j.val + 1) * 9699690 - edgeDistance j.val s.val).Prime := by
  rcases lt_or_ge j.val 12 with h12 | h12
  · rcases lt_or_ge j.val 6 with h6 | h6
    · exact bu_0 h6 s
    · exact bu_1 h6 h12 s
  · rcases lt_or_ge j.val 17 with h17 | h17
    · exact bu_2 h12 h17 s
    · exact bu_3 h17 j.isLt s

private theorem boundary_seeds (j : Fin 22) (s : Fin 3) :
    let d := edgeDistance j.val s.val
    (7 ≤ d ∧ d ≤ 277) ∧ (isPrimeSqrtExec ((j.val+1)*9699690-d) = true ∧
      isPrimeSqrtExec (2*s.val+d) = true) := by
  have h1 := List.all_eq_true.mp edgeDist_small_chk j.val (List.mem_range.mpr j.isLt)
  have h2 := List.all_eq_true.mp h1 s.val (List.mem_range.mpr s.isLt)
  simp only [Bool.and_eq_true, Nat.ble_eq] at h2
  exact ⟨⟨h2.1.1, h2.1.2⟩, (isPrimeSqrtExec_eq_true_iff_prime _).mpr (boundary_upper_prime j s), h2.2⟩

/-- Every even in all 22 physical copies also has a pair entirely on the four
active prime rails. For phases 0, 2 and 4 the checked bank starts at distance 7. -/
theorem stage_active_winner {E : ℕ} (hl : 9699690 ≤ E) (hu : E < 223092870) (he : E%2 = 0) :
    ∃ a ∈ frameWinners 9699690 E, 7 ≤ a := by
  by_cases h : 6 ≤ E%9699690
  · obtain ⟨d,hd,hm,_,hit⟩ := PrimorialWaveStage19.stage_boundary_winner hl hu he
    have hE6 : 6 ≤ E := by linarith
    have hd_le : d ≤ (E / 9699690) * 9699690 := by
      have h1 : 1 ≤ E / 9699690 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      nlinarith
    have hdivW := Nat.div_add_mod E 9699690
    have hB_ge : 9699690 ≤ (E / 9699690) * 9699690 := by
      have h1 : 1 ≤ E / 9699690 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      nlinarith
    have h1 : 7 ≤ (E / 9699690) * 9699690 - d := by zify [hd_le]; linarith
    have h2 : 7 ≤ E % 9699690 + d := by linarith
    exact ⟨_, hit, le_min h1 h2⟩
  · have h1q : 1 ≤ E / 9699690 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have hq23 : E / 9699690 < 23 := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by linarith)
    let j : Fin 22 := ⟨E/9699690-1, by zify [h1q]; linarith⟩
    have hrem_lt : E % 9699690 < 6 := lt_of_not_ge h
    let s : Fin 3 := ⟨E%9699690/2, (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by linarith)⟩
    have hB : (j.val+1)*9699690 = E/9699690*9699690 := by dsimp [j]; rw [Nat.sub_add_cancel h1q]
    have hrem2 : (E % 9699690) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd E (⟨4849845, rfl⟩ : 2 ∣ 9699690), he]
    have hi : 2*s.val = E%9699690 := by
      dsimp [s]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrem2)
    obtain ⟨⟨hd,hm⟩,hp,hc⟩ := boundary_seeds j s
    rw [hB] at hp
    rw [hi] at hc
    have hD : edgeDistance j.val s.val ≤ (E / 9699690) * 9699690 := by
      have hB_ge : 9699690 ≤ (E / 9699690) * 9699690 := by nlinarith
      linarith
    have hit := (PrimorialWaveSteps.boundary_winner (W := 9699690) (by norm_num) hD
      ((isPrimeSqrtExec_eq_true_iff_prime _).mp hp)).2 ((isPrimeSqrtExec_eq_true_iff_prime _).mp hc)
    have hsum : E / 9699690 * 9699690 + E % 9699690 = E := by rw [Nat.mul_comm, Nat.div_add_mod]
    rw [hsum] at hit
    have hB_ge : 9699690 ≤ (E / 9699690) * 9699690 := by nlinarith
    have h1 : 7 ≤ (E / 9699690) * 9699690 - edgeDistance j.val s.val := by zify [hD]; linarith
    have h2 : 7 ≤ E % 9699690 + edgeDistance j.val s.val := by linarith
    exact ⟨_, hit, le_min h1 h2⟩

theorem stage_active_families {E : ℕ} (hl : 9699690 ≤ E) (hu : E < 223092870) (he : E%2 = 0) :
    ∃ a f g, a ∈ familyWinners 9699690 E f g ∧ f ≠ .P_Lower ∧ g ≠ .P_Lower := by
  obtain ⟨a,hw,ha⟩ := stage_active_winner hl hu he
  obtain ⟨⟨f,g⟩,hfg,_⟩ := (winner_partition (by norm_num)).mp hw
  obtain ⟨_, hf, hg⟩ := Finset.mem_filter.mp hfg
  have hs := ((mem_frameWinners (by norm_num)).mp hw).1.2
  have haE : a ≤ E := hs.trans (Nat.div_le_self E 2)
  have h2a : 2 * a ≤ E := by
    have := Nat.mul_le_mul_left 2 hs
    exact this.trans (Nat.mul_div_le E 2)
  have hEa : 7 ≤ E - a := by zify [haE]; linarith
  refine ⟨a,f,g,hfg,?_,?_⟩
  · rintro rfl
    rcases (lower_iff a).1 hf with h|h|h <;> linarith
  · rintro rfl
    rcases (lower_iff (E-a)).1 hg with h|h|h <;> linarith

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialWaveSubspecies
