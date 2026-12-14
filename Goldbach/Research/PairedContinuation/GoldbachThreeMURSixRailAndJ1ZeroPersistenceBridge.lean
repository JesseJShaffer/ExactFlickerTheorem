module

public import ExactSpecies.FourRailPrimeSpecies
public import ExactSpecies.SixRail_EvenSpecies
public import PrimePulseGenerator.FactorialPrimorialGeneratorSource
public import Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachThreeMURSixRailAndJ1ZeroPersistenceBridge

open scoped BigOperators
open ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies
  (Mod12PrimeRail mod12RailResidue mod12PrimeRailOf rough_purePk_mod12_rail_determined_by_factors)
open ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies
  (EvenRailMod12 evenRailOf admissibleUnorderedRailPairs evenRail_routing_sound_and_complete
   closedFormChordCountGe7 closedFormChordCountGe7_pos_and_threeven_doubling)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset primorialUpTo IsNextPrimeAboveCutoff mem_derivedGeneratorFinset_iff_prime)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge
  (goldbachDonors phase_of_shift primorial_aligned_donor_coprime_preservation)

@[expose] public section

/-!
# Goldbach 3 Shared MUR Step Arrangements, `5/6`-Rail Square Immunity, `P_5# = 2,310` & `J1` Zero-Persistence Bridge
Pure discrete `ℕ / ZMod 12` opt-in research bridge (pure discrete arithmetic only, zero nonconstructive choice,
zero forbidden tokens):
1. **Section 1:** Exact collapse of the 6 high-scale even rails (`#031`) × 4 prime rails (`#030`) into
   the 3 shared MUR step arrangements (`A1` Threeven `E_R0/E_R6`, `A2` Homo-Rail `E_R2/E_R10`,
   `A3` Locked Cross-Rail `E_R4/E_R8`), proved in pure `ℕ` and `ZMod 12`.
2. **Section 2:** One-line `#030` `5/6`-rail square immunity (`x % 6 ∈ {1, 5} ⇒ x^2 % 12 = 1`, `R1`-only),
   proving 5 of 6 even rails carry a 100% square-free sub-channel while `E_R8 = (R1, R7)` is the sole rail
   touching `R1` squares (with exact bilateral prime-square cap `≤ #{p prime : C_3 < p ≤ √E}`).
3. **Section 3:** Exact `P_5# = 2,310` terminal self-clearing primorial certificate on `U_5 = (3*(2310/2))/2 = 1732`
   (`11^3 < 1732 < 13^3`, `12^3 ≤ 1732 < 13^3`, `primorialUpTo 12 = 2310`), contrasted against `P_4# = 210` and `P_6# = 30,030`.
4. **Section 4:** Same-rail `J1` `E ↦ E + 12` all-pairs zero-persistence (`K ≤ C_3`, zero late-prime co-blocks),
   exact `K`-step Fubini progression identity, `#069` K-orial zero-discrepancy period elimination (`35 ∣ K`, `385 ∣ K`),
   and an auxiliary `SemiprimeWitnessReturn` AM-GM and `J1` donor-shift hook.
-/

/-! ## Section 1: 6 Even (`#031`) × 4 Prime (`#030`) → 3 Shared MUR Step Arrangements -/

/-- The 3 shared MUR step arrangements grouping the 6 high-scale mod-12 even rails (`#031`). -/
inductive MURStepArrangement where
  | A1_Threeven        -- E_R0, E_R6: 2x double cross-rail channels
  | A2_HomoRail        -- E_R2, E_R10: 1x self-paired homo-rail channels
  | A3_LockedCrossRail -- E_R4, E_R8: 1x locked single cross-rail channel
  deriving DecidableEq, Repr

def murArrangementOfEvenRail : EvenRailMod12 → Option MURStepArrangement
  | .E_Lower => none | .E_R0 | .E_R6 => some .A1_Threeven
  | .E_R2 | .E_R10 => some .A2_HomoRail | .E_R4 | .E_R8 => some .A3_LockedCrossRail

def murArrangementOfEven (E : ℕ) : Option MURStepArrangement :=
  match evenRailOf E with | some c => murArrangementOfEvenRail c | none => none

def evenRailResidueMod12 : EvenRailMod12 → Option ℕ
  | .E_Lower => none | .E_R0 => some 0 | .E_R2 => some 2 | .E_R4 => some 4
  | .E_R6 => some 6 | .E_R8 => some 8 | .E_R10 => some 10

def isR1FreeRailPair (p : Mod12PrimeRail × Mod12PrimeRail) : Prop := p.1 ≠ .R1 ∧ p.2 ≠ .R1

private theorem nat_lt_twelve_even_cases {r : ℕ} (hr : r < 12) (he : r % 2 = 0) :
    r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := by
  have hlt6 : r / 2 < 6 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr (by linarith)
  have h2q : 2 * (r / 2) = r := by linarith [Nat.div_add_mod r 2]
  set q := r / 2
  rcases eq_or_lt_of_le (Nat.zero_le q) with h | h; · left; linarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · right; left; linarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · right; right; left; linarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · right; right; right; left; linarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · right; right; right; right; left; linarith
  have hq5 : q = 5 := le_antisymm (Nat.lt_succ_iff.mp hlt6) (Nat.succ_le_of_lt h)
  right; right; right; right; right; linarith

private theorem zmod12_cast_eq_of_mod {x k : ℕ} (hk : k < 12) (h : x % 12 = k) :
    (x : ZMod 12) = (k : ZMod 12) :=
  (ZMod.natCast_eq_natCast_iff' x k 12).mpr (by rw [h, Nat.mod_eq_of_lt hk])

/-- Exact 6-class mod-12 partition of every even integer in both pure `ℕ` and `ZMod 12`. -/
theorem even_mod12_six_rail_partition {E : ℕ} (hEven : E % 2 = 0) :
    (E % 12 = 0 ∨ E % 12 = 2 ∨ E % 12 = 4 ∨ E % 12 = 6 ∨ E % 12 = 8 ∨ E % 12 = 10) ∧
    ((E : ZMod 12) = 0 ∨ (E : ZMod 12) = 2 ∨ (E : ZMod 12) = 4 ∨
     (E : ZMod 12) = 6 ∨ (E : ZMod 12) = 8 ∨ (E : ZMod 12) = 10) := by
  have hmod2 : (E % 12) % 2 = 0 := by rw [Nat.mod_mod_of_dvd E (show 2 ∣ 12 from ⟨6, rfl⟩), hEven]
  have hnat := nat_lt_twelve_even_cases (Nat.mod_lt E (by norm_num : 0 < 12)) hmod2
  refine ⟨hnat, ?_⟩
  rcases hnat with h | h | h | h | h | h
  · left; simpa only [Nat.cast_zero] using zmod12_cast_eq_of_mod (by norm_num) h
  · right; left; simpa only [Nat.cast_ofNat] using zmod12_cast_eq_of_mod (by norm_num) h
  · right; right; left; simpa only [Nat.cast_ofNat] using zmod12_cast_eq_of_mod (by norm_num) h
  · right; right; right; left; simpa only [Nat.cast_ofNat] using zmod12_cast_eq_of_mod (by norm_num) h
  · right; right; right; right; left; simpa only [Nat.cast_ofNat] using zmod12_cast_eq_of_mod (by norm_num) h
  · right; right; right; right; right; simpa only [Nat.cast_ofNat] using zmod12_cast_eq_of_mod (by norm_num) h

/-- Every integer coprime to `6` lies on one of the 4 unit prime rails `{1, 5, 7, 11}` in `ZMod 12`. -/
theorem coprime6_zmod12_unit_rails {x : ℕ} (hx : Nat.Coprime x 6) :
    (x % 12 = 1 ∨ x % 12 = 5 ∨ x % 12 = 7 ∨ x % 12 = 11) ∧
    ((x : ZMod 12) = 1 ∨ (x : ZMod 12) = 5 ∨ (x : ZMod 12) = 7 ∨ (x : ZMod 12) = 11) := by
  have hmem := rough_purePk_mod12_rail_determined_by_factors hx
  unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  refine ⟨hmem, ?_⟩
  rcases hmem with h | h | h | h
  · left; simpa only [Nat.cast_one] using zmod12_cast_eq_of_mod (by norm_num) h
  · right; left; simpa only [Nat.cast_ofNat] using zmod12_cast_eq_of_mod (by norm_num) h
  · right; right; left; simpa only [Nat.cast_ofNat] using zmod12_cast_eq_of_mod (by norm_num) h
  · right; right; right; simpa only [Nat.cast_ofNat] using zmod12_cast_eq_of_mod (by norm_num) h

/-- Exact 6 × 4 → 3 shared MUR step arrangement partition table in `ℕ` and `ZMod 12`. -/
theorem three_mur_arrangements_partition_six_even_rails :
    (murArrangementOfEvenRail .E_R0 = some .A1_Threeven ∧ murArrangementOfEvenRail .E_R6 = some .A1_Threeven ∧
     admissibleUnorderedRailPairs .E_R0 = [(.R1, .R11), (.R5, .R7)] ∧
     admissibleUnorderedRailPairs .E_R6 = [(.R1, .R5), (.R7, .R11)]) ∧
    (murArrangementOfEvenRail .E_R2 = some .A2_HomoRail ∧ murArrangementOfEvenRail .E_R10 = some .A2_HomoRail ∧
     admissibleUnorderedRailPairs .E_R2 = [(.R1, .R1), (.R7, .R7)] ∧
     admissibleUnorderedRailPairs .E_R10 = [(.R5, .R5), (.R11, .R11)]) ∧
    (murArrangementOfEvenRail .E_R4 = some .A3_LockedCrossRail ∧ murArrangementOfEvenRail .E_R8 = some .A3_LockedCrossRail ∧
     admissibleUnorderedRailPairs .E_R4 = [(.R5, .R11)] ∧ admissibleUnorderedRailPairs .E_R8 = [(.R1, .R7)]) ∧
    (∀ c : EvenRailMod12, ∀ r : ℕ, evenRailResidueMod12 c = some r →
      ∀ p ∈ admissibleUnorderedRailPairs c,
        ((mod12RailResidue p.1 : ZMod 12) + (mod12RailResidue p.2 : ZMod 12)) = (r : ZMod 12)) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro c r hr p hp
  cases c <;> cases hr <;>
    simp only [admissibleUnorderedRailPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  all_goals first
    | (rw [hp, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']; dsimp only; norm_num [mod12RailResidue])
    | (rcases hp with rfl | rfl <;>
        { rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']; dsimp only; norm_num [mod12RailResidue] })

/-- High-scale even routing directly into the 3 MUR arrangements with `ZMod 12` conservation & Threeven `2×` doubling. -/
theorem even_high_scale_routes_to_mur_arrangement {E x y k : ℕ}
    (hEven : E % 2 = 0) (hE6 : 6 ≤ E) (hsum : x + y = E)
    (hx7 : 7 ≤ x) (hy7 : 7 ≤ y) (hx6 : Nat.Coprime x 6) (hy6 : Nat.Coprime y 6) (hk2 : 2 ≤ k) :
    (∃ c : EvenRailMod12, ∃ arr : MURStepArrangement,
      evenRailOf E = some c ∧ murArrangementOfEven E = some arr ∧
      ∃ ra rb : Mod12PrimeRail, mod12PrimeRailOf x = some ra ∧ mod12PrimeRailOf y = some rb ∧
        ((ra, rb) ∈ admissibleUnorderedRailPairs c ∨ (rb, ra) ∈ admissibleUnorderedRailPairs c) ∧
        ((x : ZMod 12) + (y : ZMod 12) = (E : ZMod 12))) ∧
    (closedFormChordCountGe7 (12 * k) = 2 * closedFormChordCountGe7 (12 * k + 4) ∧
     closedFormChordCountGe7 (12 * k + 6) + 1 = 2 * closedFormChordCountGe7 (12 * k + 8)) := by
  obtain ⟨c, hc, ra, rb, hra, hrb, hpair⟩ :=
    evenRail_routing_sound_and_complete hEven hE6 hsum hx7 hy7 hx6 hy6
  have hne_lo : c ≠ .E_Lower := by
    intro hlo; rw [hlo] at hc; unfold evenRailOf at hc
    have hnot_lt6 : ¬ (E < 6) := by linarith
    have hne0 : (E == 0) = false := beq_false_of_ne (by linarith)
    have hmod2 : (E % 2 != 0) = false := by simp [hEven]
    simp only [hmod2, hne0, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hnot_lt6] at hc
    split_ifs at hc <;> cases hc
  have harr : ∃ arr, murArrangementOfEvenRail c = some arr := by
    cases c with
    | E_Lower => exact False.elim (hne_lo rfl)
    | E_R0 | E_R6 => exact ⟨.A1_Threeven, rfl⟩
    | E_R2 | E_R10 => exact ⟨.A2_HomoRail, rfl⟩
    | E_R4 | E_R8 => exact ⟨.A3_LockedCrossRail, rfl⟩
  obtain ⟨arr, harr_eq⟩ := harr
  have hdbl := closedFormChordCountGe7_pos_and_threeven_doubling (E := 28) (k := k) (by norm_num) (by norm_num) hk2
  refine ⟨⟨c, arr, hc, ?_, ra, rb, hra, hrb, hpair, by rw [← Nat.cast_add, hsum]⟩, hdbl.2⟩
  unfold murArrangementOfEven; rw [hc]; exact harr_eq

/-! ## Section 2: One-Line `#030` `5/6`-Rail Square Immunity & `E_R8` Prime-Square Cap -/

/-- One-line `#030` square collapse: every integer coprime to `6` (`x % 6 = 1 ∨ x % 6 = 5`)
satisfies `x^2 % 12 = 1`, placing all coprime-6 squares exclusively on rail `R1`. -/
theorem coprime6_sq_mod12_eq_one {x : ℕ} (hx : x % 6 = 1 ∨ x % 6 = 5) :
    x ^ 2 % 12 = 1 ∧ (x : ZMod 12) ^ 2 = 1 ∧ mod12PrimeRailOf (x ^ 2) = some .R1 := by
  have hmod1 : x ^ 2 % 12 = 1 := by
    set k := x / 6; have hdm : 6 * k + x % 6 = x := Nat.div_add_mod x 6
    rcases hx with h1 | h5
    · have hsq : x ^ 2 = 1 + (3 * k ^ 2 + k) * 12 := by rw [show x = 6 * k + 1 by linarith]; ring
      rw [hsq, Nat.add_mul_mod_self_right]
    · have hsq : x ^ 2 = 1 + (3 * k ^ 2 + 5 * k + 2) * 12 := by rw [show x = 6 * k + 5 by linarith]; ring
      rw [hsq, Nat.add_mul_mod_self_right]
  have hz : (x : ZMod 12) ^ 2 = 1 := by
    rw [← Nat.cast_pow]; simpa only [Nat.cast_one] using zmod12_cast_eq_of_mod (by norm_num) hmod1
  exact ⟨hmod1, hz, by unfold mod12PrimeRailOf; rw [hmod1]; rfl⟩

private theorem mod6_of_coprime6 {x : ℕ} (hx : Nat.Coprime x 6) : x % 6 = 1 ∨ x % 6 = 5 := by
  have h12 := (coprime6_zmod12_unit_rails hx).1
  rw [← Nat.mod_mod_of_dvd x (show 6 ∣ 12 from ⟨2, rfl⟩)]
  rcases h12 with h | h | h | h <;> rw [h] <;> norm_num

/-- Coprime-6 form of the `#030` `R1`-only square law. -/
theorem coprime6_nat_coprime_sq_mod12_eq_one {x : ℕ} (hx : Nat.Coprime x 6) :
    x ^ 2 % 12 = 1 ∧ (x : ZMod 12) ^ 2 = 1 ∧ mod12PrimeRailOf (x ^ 2) = some .R1 :=
  coprime6_sq_mod12_eq_one (mod6_of_coprime6 hx)

/-- No integer square `t^2` coprime to `6` can inhabit prime rails `R5`, `R7`, or `R11`. -/
theorem non_R1_rail_square_immune {x : ℕ} {r : Mod12PrimeRail}
    (hx6 : Nat.Coprime x 6) (hr : mod12PrimeRailOf x = some r) (hnotR1 : r ≠ .R1) :
    ∀ t : ℕ, x ≠ t ^ 2 := by
  intro t hsq
  have ht6 : Nat.Coprime t 6 := by rw [hsq, pow_two] at hx6; exact (Nat.coprime_mul_iff_left.mp hx6).1
  have hR1 : mod12PrimeRailOf x = some .R1 := by rw [hsq]; exact (coprime6_nat_coprime_sq_mod12_eq_one ht6).2.2
  rw [hR1] at hr; exact hnotR1 (Option.some.inj hr).symm

/-- **`5 / 6`-Rail Square Immunity & Sole `E_R8` Exception:**
All five rails `{E_R0, E_R6, E_R2, E_R10, E_R4}` possess a 100% square-free admissible sub-channel
(zero integer squares on either arm), while `E_R8 = [(R1, R7)]` is the sole rail touching `R1`. -/
theorem five_of_six_even_rails_have_squarefree_subchannel :
    (∀ c : EvenRailMod12,
      (c = .E_R0 ∨ c = .E_R6 ∨ c = .E_R2 ∨ c = .E_R10 ∨ c = .E_R4) →
      ∃ p ∈ admissibleUnorderedRailPairs c, isR1FreeRailPair p) ∧
    (∀ p ∈ admissibleUnorderedRailPairs .E_R8, ¬ isR1FreeRailPair p) ∧
    (∀ {x y : ℕ} {ra rb : Mod12PrimeRail},
      Nat.Coprime x 6 → Nat.Coprime y 6 →
      mod12PrimeRailOf x = some ra → mod12PrimeRailOf y = some rb →
      isR1FreeRailPair (ra, rb) → ∀ t : ℕ, x ≠ t ^ 2 ∧ y ≠ t ^ 2) := by
  refine ⟨?_, ?_, fun hx6 hy6 hra hrb hfree t =>
    ⟨non_R1_rail_square_immune hx6 hra hfree.1 t, non_R1_rail_square_immune hy6 hrb hfree.2 t⟩⟩
  · intro c hc; rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(.R5, .R7), by simp [admissibleUnorderedRailPairs], ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
    · exact ⟨(.R7, .R11), by simp [admissibleUnorderedRailPairs], ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
    · exact ⟨(.R7, .R7), by simp [admissibleUnorderedRailPairs], ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
    · exact ⟨(.R5, .R5), by simp [admissibleUnorderedRailPairs], ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
    · exact ⟨(.R5, .R11), by simp [admissibleUnorderedRailPairs], ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  · intro p hp hfree
    simp only [admissibleUnorderedRailPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hp] at hfree; exact hfree.1 rfl

private theorem er8_pair_mod12_split {E x : ℕ}
    (hE8 : E % 12 = 8) (hxE : x ≤ E) (hx6 : Nat.Coprime x 6) (hy6 : Nat.Coprime (E - x) 6) :
    (x % 12 = 1 ∧ (E - x) % 12 = 7) ∨ (x % 12 = 7 ∧ (E - x) % 12 = 1) := by
  have hx12 := (coprime6_zmod12_unit_rails hx6).1
  have hy12 := (coprime6_zmod12_unit_rails hy6).1
  have hsum12 : (x % 12 + (E - x) % 12) % 12 = 8 := by rw [← Nat.add_mod, Nat.add_sub_of_le hxE, hE8]
  rcases hx12 with hx | hx | hx | hx <;> rcases hy12 with hy | hy | hy | hy <;> rw [hx, hy] at hsum12
  all_goals first | exact Or.inl ⟨hx, hy⟩ | exact Or.inr ⟨hx, hy⟩ | norm_num at hsum12

/-- Exact `E_R8` bilateral prime-square ceiling: on any half-range coprime-6 carrier `S ⊆ [0, E/2]`
with `E % 12 = 8`, the total number of chords touching a tail prime square `p^2` (`C_3 < p ≤ √E`)
is strictly bounded by `#{p prime : C_3 < p ≤ √E}`. -/
theorem er8_bilateral_prime_square_count_le_tail_primes
    (E C₃ : ℕ) (hE8 : E % 12 = 8) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x ≤ E / 2 ∧ Nat.Coprime x 6 ∧ Nat.Coprime (E - x) 6) :
    let T := (Finset.Ioc C₃ (Nat.sqrt E)).filter Nat.Prime
    (S.filter (fun x => ∃ p ∈ T, x = p ^ 2 ∨ E - x = p ^ 2)).card ≤ T.card := by
  intro T
  have hE_eq : E = 12 * (E / 12) + 8 := by linarith [Nat.div_add_mod E 12]
  have hhalf_eq : E / 2 = 6 * (E / 12) + 4 := by
    conv_lhs => rw [show E = (6 * (E / 12) + 4) * 2 by linarith]
    exact Nat.mul_div_left _ (by norm_num : 0 < 2)
  have h2half : 2 * (E / 2) = E := by linarith
  have hhalf_even : (E / 2) % 2 = 0 := by
    rw [show E / 2 = (3 * (E / 12) + 2) * 2 by linarith, Nat.mul_mod_left]
  set f : ℕ → ℕ := fun x => if x % 12 = 1 then Nat.sqrt x else Nat.sqrt (E - x)
  have hdecode : ∀ x ∈ S.filter (fun x => ∃ p ∈ T, x = p ^ 2 ∨ E - x = p ^ 2),
      f x ∈ T ∧
      ((x % 12 = 1 ∧ x = (f x) ^ 2 ∧ (f x) ^ 2 < E / 2) ∨
       (x % 12 = 7 ∧ E - x = (f x) ^ 2 ∧ E / 2 < (f x) ^ 2)) := by
    intro x hx
    obtain ⟨hxS, p, hpT, hsq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxhalf, hx6, hy6⟩ := hS x hxS
    have hxE : x ≤ E := le_trans hxhalf (Nat.div_le_self E 2)
    have hsplit := er8_pair_mod12_split hE8 hxE hx6 hy6
    rcases hsq with hlo | hhi
    · have hp6 : Nat.Coprime p 6 := by rw [hlo, pow_two] at hx6; exact (Nat.coprime_mul_iff_left.mp hx6).1
      have hx1 : x % 12 = 1 := by rw [hlo]; exact (coprime6_nat_coprime_sq_mod12_eq_one hp6).1
      have hfx : f x = p := by dsimp only [f]; simp only [hx1, ↓reduceIte]; rw [hlo, Nat.sqrt_eq']
      have hx_odd : x % 2 = 1 := by rw [← Nat.mod_mod_of_dvd x (show 2 ∣ 12 from ⟨6, rfl⟩), hx1]
      have hlt_half : x < E / 2 := lt_of_le_of_ne hxhalf fun h => by rw [h, hhalf_even] at hx_odd; norm_num at hx_odd
      exact ⟨hfx.symm ▸ hpT, Or.inl ⟨hx1, by rw [hfx, hlo], by rw [hfx, ← hlo]; exact hlt_half⟩⟩
    · have hp6 : Nat.Coprime p 6 := by rw [hhi, pow_two] at hy6; exact (Nat.coprime_mul_iff_left.mp hy6).1
      have hy1 : (E - x) % 12 = 1 := by rw [hhi]; exact (coprime6_nat_coprime_sq_mod12_eq_one hp6).1
      have hx7 : x % 12 = 7 := hsplit.elim (fun ⟨_, hy7⟩ => by rw [hy1] at hy7; norm_num at hy7) And.left
      have hfx : f x = p := by dsimp only [f]; simp only [hx7, OfNat.ofNat_ne_one, ↓reduceIte]; rw [hhi, Nat.sqrt_eq']
      have hy_odd : (E - x) % 2 = 1 := by rw [← Nat.mod_mod_of_dvd (E - x) (show 2 ∣ 12 from ⟨6, rfl⟩), hy1]
      have hgt_half : E / 2 < E - x := lt_of_le_of_ne (by linarith [Nat.sub_add_cancel hxE])
        fun h => by rw [← h, hhalf_even] at hy_odd; norm_num at hy_odd
      exact ⟨hfx.symm ▸ hpT, Or.inr ⟨hx7, by rw [hfx, hhi], by rw [hfx, ← hhi]; exact hgt_half⟩⟩
  refine Finset.card_le_card_of_injOn f (fun x hx => (hdecode x hx).1) fun x₁ hx₁ x₂ hx₂ heq => ?_
  have h1 := (hdecode x₁ hx₁).2; have h2 := (hdecode x₂ hx₂).2
  have hx1E : x₁ ≤ E := le_trans (hS x₁ (Finset.mem_filter.mp hx₁).1).1 (Nat.div_le_self E 2)
  have hx2E : x₂ ≤ E := le_trans (hS x₂ (Finset.mem_filter.mp hx₂).1).1 (Nat.div_le_self E 2)
  rcases h1 with ⟨_, hx1_eq, hlt1⟩ | ⟨_, hy1_eq, hgt1⟩ <;>
    rcases h2 with ⟨_, hx2_eq, hlt2⟩ | ⟨_, hy2_eq, hgt2⟩
  · rw [hx1_eq, hx2_eq, heq]
  · rw [heq] at hlt1; linarith
  · rw [heq] at hgt1; linarith
  · have hsub_eq : E - x₁ = E - x₂ := by rw [hy1_eq, hy2_eq, heq]
    linarith [Nat.sub_add_cancel hx1E, Nat.sub_add_cancel hx2E]

/-! ## Section 3: `P_5# = 2,310` Exact Terminal Self-Clearing Primorial (`v3.24`) -/

private theorem primorialUpTo_zero_eq : primorialUpTo 0 = 1 := by
  unfold primorialUpTo
  have h0 : derivedGeneratorFinset 0 = ∅ := by
    ext d; rw [mem_derivedGeneratorFinset_iff_prime]; simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hd0, hdp⟩; linarith [hdp.two_le]
  rw [h0, Finset.prod_empty]

private theorem primorialUpTo_succ_eq (N : ℕ) :
    primorialUpTo (N + 1) = if Nat.Prime (N + 1) then (N + 1) * primorialUpTo N else primorialUpTo N := by
  unfold primorialUpTo
  have hset : derivedGeneratorFinset (N + 1) =
      if Nat.Prime (N + 1) then insert (N + 1) (derivedGeneratorFinset N) else derivedGeneratorFinset N := by
    ext d; by_cases hp : Nat.Prime (N + 1)
    · simp only [hp, ↓reduceIte, Finset.mem_insert, mem_derivedGeneratorFinset_iff_prime]
      exact ⟨fun ⟨hdle, hdpr⟩ => (eq_or_lt_of_le hdle).elim Or.inl (fun h => Or.inr ⟨Nat.lt_succ_iff.mp h, hdpr⟩),
        fun h => h.elim (fun e => by rw [e]; exact ⟨le_rfl, hp⟩) (fun ⟨hdle, hdpr⟩ => ⟨Nat.le_succ_of_le hdle, hdpr⟩)⟩
    · simp only [hp, ↓reduceIte, mem_derivedGeneratorFinset_iff_prime]
      exact ⟨fun ⟨hdle, hdpr⟩ => (eq_or_lt_of_le hdle).elim (fun h => False.elim (hp (h ▸ hdpr)))
        (fun h => ⟨Nat.lt_succ_iff.mp h, hdpr⟩), fun ⟨hdle, hdpr⟩ => ⟨Nat.le_succ_of_le hdle, hdpr⟩⟩
  rw [hset]; by_cases hp : Nat.Prime (N + 1)
  · simp only [hp, ↓reduceIte]
    exact Finset.prod_insert fun h => by linarith [(mem_derivedGeneratorFinset_iff_prime.mp h).1]
  · simp only [hp, ↓reduceIte]

/-- **`P_5# = 2,310` Exact Terminal Self-Clearing Primorial Certificate (`v3.24`):**
On `U_5 = (3 * (2310 / 2)) / 2 = 1732`, `11^3 < U_5 < 13^3` and `12^3 ≤ U_5 < 13^3`, so `C_3(U_5) = 12`
and `primorialUpTo 12 = P_5# = 2310` identically, whereas `P_4# = 210` over-clears (`30 < 210`)
and `P_6# = 30,030` misses `17 ≤ 28`. -/
theorem primorial5_exact_self_clearing_certificate :
    2 * 3 * 5 * 7 * 11 = 2310 ∧ primorialUpTo 11 = 2310 ∧ primorialUpTo 12 = 2310 ∧
    (let U₅ := (3 * (2310 / 2)) / 2
     U₅ = 1732 ∧ 11 ^ 3 < U₅ ∧ 12 ^ 3 ≤ U₅ ∧ U₅ < 13 ^ 3 ∧ IsNextPrimeAboveCutoff 12 13) ∧
    (let U₄ := (3 * (210 / 2)) / 2
     primorialUpTo 5 = 30 ∧ primorialUpTo 7 = 210 ∧ 5 ^ 3 ≤ U₄ ∧ U₄ < 6 ^ 3 ∧ primorialUpTo 5 < primorialUpTo 7) ∧
    (let U₆ := (3 * (30030 / 2)) / 2
     2310 * 13 = 30030 ∧ 28 ^ 3 ≤ U₆ ∧ U₆ < 29 ^ 3 ∧ Nat.Prime 17 ∧ 17 ≤ 28 ∧ ¬ (17 ∣ 30030)) := by
  have h1 : primorialUpTo 1 = 1 := by rw [show (1 : ℕ) = 0 + 1 from rfl, primorialUpTo_succ_eq 0, primorialUpTo_zero_eq]; norm_num
  have h2 : primorialUpTo 2 = 2 := by rw [show (2 : ℕ) = 1 + 1 from rfl, primorialUpTo_succ_eq 1, h1]; norm_num
  have h3 : primorialUpTo 3 = 6 := by rw [show (3 : ℕ) = 2 + 1 from rfl, primorialUpTo_succ_eq 2, h2]; norm_num
  have h4 : primorialUpTo 4 = 6 := by rw [show (4 : ℕ) = 3 + 1 from rfl, primorialUpTo_succ_eq 3, h3]; norm_num
  have h5 : primorialUpTo 5 = 30 := by rw [show (5 : ℕ) = 4 + 1 from rfl, primorialUpTo_succ_eq 4, h4]; norm_num
  have h6 : primorialUpTo 6 = 30 := by rw [show (6 : ℕ) = 5 + 1 from rfl, primorialUpTo_succ_eq 5, h5]; norm_num
  have h7 : primorialUpTo 7 = 210 := by rw [show (7 : ℕ) = 6 + 1 from rfl, primorialUpTo_succ_eq 6, h6]; norm_num
  have h8 : primorialUpTo 8 = 210 := by rw [show (8 : ℕ) = 7 + 1 from rfl, primorialUpTo_succ_eq 7, h7]; norm_num
  have h9 : primorialUpTo 9 = 210 := by rw [show (9 : ℕ) = 8 + 1 from rfl, primorialUpTo_succ_eq 8, h8]; norm_num
  have h10 : primorialUpTo 10 = 210 := by rw [show (10 : ℕ) = 9 + 1 from rfl, primorialUpTo_succ_eq 9, h9]; norm_num
  have h11 : primorialUpTo 11 = 2310 := by rw [show (11 : ℕ) = 10 + 1 from rfl, primorialUpTo_succ_eq 10, h10]; norm_num
  have h12 : primorialUpTo 12 = 2310 := by rw [show (12 : ℕ) = 11 + 1 from rfl, primorialUpTo_succ_eq 11, h11]; norm_num
  have hnext13 : IsNextPrimeAboveCutoff 12 13 := ⟨by norm_num, by norm_num, fun _ h12' h13' _ => by linarith⟩
  refine ⟨by norm_num, h11, h12, ⟨by norm_num, by norm_num, by norm_num, by norm_num, hnext13⟩,
    ⟨h5, h7, by norm_num, by norm_num, by rw [h5, h7]; norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ## Section 4: Same-Rail `J1` `E ↦ E + 12` All-Pairs Zero-Persistence, `#069` K-orial Fubini & Witness Return Hook -/

/-- Same-rail preservation under `E ↦ E + 12 * j`: mod-12 residue, even rail, and MUR arrangement stay locked. -/
theorem j1_step12_same_rail_lock {E j : ℕ} (hEven : E % 2 = 0) (hE6 : 6 ≤ E) :
    (E + 12 * j) % 12 = E % 12 ∧ evenRailOf (E + 12 * j) = evenRailOf E ∧
    murArrangementOfEven (E + 12 * j) = murArrangementOfEven E := by
  have hm12 : (E + 12 * j) % 12 = E % 12 := Nat.add_mul_mod_self_left E 12 j
  have hm2 : (E + 12 * j) % 2 = 0 := by
    rw [show E + 12 * j = E + (6 * j) * 2 by ring, Nat.add_mul_mod_self_right, hEven]
  have hrail : evenRailOf (E + 12 * j) = evenRailOf E := by
    unfold evenRailOf
    have h1 : (E % 2 != 0) = false := by simp [hEven]
    have h2 : ((E + 12 * j) % 2 != 0) = false := by simp [hm2]
    have h3 : (E == 0) = false := beq_false_of_ne (by linarith)
    have h4 : (E + 12 * j == 0) = false := beq_false_of_ne (by linarith)
    have hn1 : ¬ (E < 6) := by linarith
    have hn2 : ¬ (E + 12 * j < 6) := by linarith
    simp only [h1, h2, h3, h4, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hn1, hn2, hm12]
  exact ⟨hm12, hrail, by unfold murArrangementOfEven; rw [hrail]⟩

/-- Single-step `J1` `E ↦ E + 12` gcd lock: `gcd(E - x, E + 12 - x) ∣ 12`. -/
theorem j1_step12_gcd_dvd_twelve {E x : ℕ} (hx : x ≤ E) : Nat.gcd (E - x) (E + 12 - x) ∣ 12 := by
  have h12 : (E - x) + 12 = E + 12 - x := Nat.eq_sub_of_add_eq (by linarith [Nat.sub_add_cancel hx])
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left (E - x) (E + 12 - x))).mp
    (h12.symm ▸ Nat.gcd_dvd_right (E - x) (E + 12 - x))

private theorem not_prime_ge5_dvd_twelve {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) : ¬ (q ∣ 12) := by
  intro hd
  rcases hq.dvd_mul.mp (show q ∣ 2 * (2 * 3) from hd) with h2 | h23
  · exact Nat.not_le_of_gt (by linarith : 2 < q) (Nat.le_of_dvd (by norm_num) h2)
  · rcases hq.dvd_mul.mp h23 with h2 | h3
    · exact Nat.not_le_of_gt (by linarith : 2 < q) (Nat.le_of_dvd (by norm_num) h2)
    · exact Nat.not_le_of_gt (by linarith : 3 < q) (Nat.le_of_dvd (by norm_num) h3)

/-- No prime `q ≥ 5` can divide both `E - x` and `E + 12 - x`. -/
theorem j1_step12_no_prime_ge5_coblock {E x q : ℕ} (hx : x ≤ E) (hq : Nat.Prime q) (hq5 : 5 ≤ q) :
    ¬ (q ∣ E - x ∧ q ∣ E + 12 - x) := fun ⟨h1, h2⟩ =>
  not_prime_ge5_dvd_twelve hq hq5 (dvd_trans (Nat.dvd_gcd h1 h2) (j1_step12_gcd_dvd_twelve hx))

/-- General shift `12 * j` gcd lock: `gcd(E - x, E + 12 * j - x) ∣ 12 * j`. -/
theorem j1_shift_twelve_mul_gcd_dvd {E x j : ℕ} (hx : x ≤ E) : Nat.gcd (E - x) (E + 12 * j - x) ∣ 12 * j := by
  have hsh : (E - x) + 12 * j = E + 12 * j - x := Nat.eq_sub_of_add_eq (by linarith [Nat.sub_add_cancel hx])
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left (E - x) (E + 12 * j - x))).mp
    (hsh.symm ▸ Nat.gcd_dvd_right (E - x) (E + 12 * j - x))

/-- **All-Pairs `J1` Zero-Persistence (`K ≤ C_3`):** zero late primes `q > C_3` (`q ≥ 5`) co-block any pair `j₁ < j₂ < K`. -/
theorem j1_all_pairs_zero_persistence {E₀ x C₃ K j₁ j₂ q : ℕ}
    (hx : x ≤ E₀) (hK : K ≤ C₃) (hj : j₁ < j₂) (hj₂ : j₂ < K)
    (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqC : C₃ < q) :
    ¬ (q ∣ (E₀ + 12 * j₁ - x) ∧ q ∣ (E₀ + 12 * j₂ - x)) := by
  rintro ⟨h1, h2⟩; set d := j₂ - j₁
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hj
  have hd_lt_q : d < q := lt_of_le_of_lt (le_trans (Nat.sub_le j₂ j₁) (le_of_lt hj₂)) (lt_of_le_of_lt hK hqC)
  rw [show E₀ + 12 * j₂ = (E₀ + 12 * j₁) + 12 * d by linarith [Nat.sub_add_cancel (le_of_lt hj)]] at h2
  have hgd := dvd_trans (Nat.dvd_gcd h1 h2)
    (j1_shift_twelve_mul_gcd_dvd (E := E₀ + 12 * j₁) (x := x) (j := d) (le_trans hx (Nat.le_add_right E₀ _)))
  rcases hq.dvd_mul.mp hgd with h12 | hdd
  · exact not_prime_ge5_dvd_twelve hq hq5 h12
  · exact Nat.not_le_of_gt hd_lt_q (Nat.le_of_dvd hd_pos hdd)

/-- Finset corollary: zero late-prime co-blocks across any carrier `S ⊆ [0, E₀]` on all distinct chain step pairs. -/
theorem j1_all_pairs_coblock_finset_empty {E₀ C₃ K j₁ j₂ q : ℕ} (S : Finset ℕ)
    (hS : ∀ x ∈ S, x ≤ E₀) (hK : K ≤ C₃) (hj : j₁ < j₂) (hj₂ : j₂ < K)
    (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqC : C₃ < q) :
    S.filter (fun x => q ∣ (E₀ + 12 * j₁ - x) ∧ q ∣ (E₀ + 12 * j₂ - x)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx; obtain ⟨hxS, h1, h2⟩ := Finset.mem_filter.mp hx
  exact j1_all_pairs_zero_persistence (hS x hxS) hK hj hj₂ hq hq5 hqC ⟨h1, h2⟩

/-- Step-12 arithmetic progression count `C_12(y₀; K) = #{j < K : P (y₀ + 12 * j)}`. -/
def progressionCount12 (P : ℕ → Prop) [DecidablePred P] (y₀ K : ℕ) : ℕ :=
  ((Finset.range K).filter (fun j => P (y₀ + 12 * j))).card

/-- Exact `K`-step `J1` Fubini progression identity with explicit core/boundary split (`0` error). -/
theorem j1_fubini_progression_identity
    (P : ℕ → Prop) [DecidablePred P] (E₀ K : ℕ) (S : Finset ℕ) (B : ℕ → Finset ℕ)
    (hS : ∀ x ∈ S, x ≤ E₀) (hdisj : ∀ j ∈ Finset.range K, Disjoint S (B j)) :
    (∑ j ∈ Finset.range K, ((S ∪ B j).filter (fun x => P (E₀ + 12 * j - x))).card) =
      (∑ x ∈ S, progressionCount12 P (E₀ - x) K) +
      (∑ j ∈ Finset.range K, ((B j).filter (fun x => P (E₀ + 12 * j - x))).card) := by
  have hsplit : ∀ j ∈ Finset.range K,
      ((S ∪ B j).filter (fun x => P (E₀ + 12 * j - x))).card =
        (S.filter (fun x => P (E₀ + 12 * j - x))).card +
        ((B j).filter (fun x => P (E₀ + 12 * j - x))).card := fun j hj => by
    rw [Finset.filter_union]
    exact Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hdisj j hj)))
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  unfold progressionCount12; rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : E₀ + 12 * j - x = (E₀ - x) + 12 * j :=
    (Nat.eq_sub_of_add_eq (by linarith [Nat.sub_add_cancel (hS x hx)])).symm
  rw [hsub]

private theorem dvd_sub_of_mod_eq_local {a b d : ℕ} (hab : a ≤ b) (hmod : a % d = b % d) : d ∣ b - a := by
  refine ⟨b / d - a / d, ?_⟩
  have h1 := Nat.div_add_mod a d; have h2 := Nat.div_add_mod b d
  rw [Nat.mul_sub_left_distrib]; apply Nat.sub_eq_of_eq_add
  have h3 := Nat.sub_add_cancel (Nat.mul_le_mul_left d (@Nat.div_le_div_right a b d hab))
  rw [hmod] at h1; linarith

/-- **`#069` K-orial Fubini Periodic Zero-Discrepancy Theorem:**
For `D ≥ 1`, `Nat.Coprime 12 D`, `D ∣ K`, and `D`-periodic `P`, `C_12(y₀; K) = (K / D) * #{r < D : P r}` identically. -/
theorem korial_fubini_periodic_zero_discrepancy
    {D K y₀ : ℕ} (hD : 1 ≤ D) (hcop : Nat.Coprime 12 D) (hDK : D ∣ K)
    (P : ℕ → Prop) [DecidablePred P] (hper : ∀ a b : ℕ, a % D = b % D → (P a ↔ P b)) :
    progressionCount12 P y₀ K = (K / D) * ((Finset.range D).filter P).card := by
  set f : ℕ → ℕ := fun j => (y₀ + 12 * j) % D
  have hinj_full : Set.InjOn f (↑(Finset.range D)) := fun j₁ hj₁ j₂ hj₂ heq => by
    change (y₀ + 12 * j₁) % D = (y₀ + 12 * j₂) % D at heq
    have h1 : j₁ < D := Finset.mem_range.mp (Finset.mem_coe.mp hj₁)
    have h2 : j₂ < D := Finset.mem_range.mp (Finset.mem_coe.mp hj₂)
    rcases le_total j₁ j₂ with hle | hge
    · have hsub : (y₀ + 12 * j₂) - (y₀ + 12 * j₁) = 12 * (j₂ - j₁) :=
        Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hle])
      have hdvd := hcop.symm.dvd_of_dvd_mul_left (hsub ▸ dvd_sub_of_mod_eq_local (by linarith) heq)
      exact le_antisymm hle (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) h2)))
    · have hsub : (y₀ + 12 * j₁) - (y₀ + 12 * j₂) = 12 * (j₁ - j₂) :=
        Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hge])
      have hdvd := hcop.symm.dvd_of_dvd_mul_left (hsub ▸ dvd_sub_of_mod_eq_local (by linarith) heq.symm)
      exact le_antisymm (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) h1))) hge
  have him_eq : (Finset.range D).image f = Finset.range D :=
    Finset.eq_of_subset_of_card_le (fun _ hr => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_range.mpr (Nat.mod_lt _ hD))
      (Finset.card_image_of_injOn hinj_full).ge
  have hperiod : progressionCount12 P y₀ D = ((Finset.range D).filter P).card := by
    unfold progressionCount12
    refine Finset.card_bij (fun j _ => f j) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ heq =>
      hinj_full (Finset.mem_coe.mpr (Finset.mem_filter.mp hj₁).1) (Finset.mem_coe.mpr (Finset.mem_filter.mp hj₂).1) heq)
      (fun r hr => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD),
        (hper ((y₀ + 12 * j) % D) (y₀ + 12 * j) (Nat.mod_mod _ D)).mpr (Finset.mem_filter.mp hj).2⟩
    · obtain ⟨hr_rng, hPr⟩ := Finset.mem_filter.mp hr
      obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp (him_eq.symm ▸ hr_rng)
      have hfj' : (y₀ + 12 * j) % D = r := hfj
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, (hper _ _ (by rw [hfj', Nat.mod_eq_of_lt (Finset.mem_range.mp hr_rng)])).mpr hPr⟩, hfj⟩
  have hmul : ∀ m : ℕ, progressionCount12 P y₀ (m * D) = m * ((Finset.range D).filter P).card := fun m => by
    induction m with
    | zero => simp [progressionCount12]
    | succ k ih =>
      unfold progressionCount12; rw [Finset.card_filter, Nat.succ_mul, Finset.sum_range_add]
      have h1 : (∑ j ∈ Finset.range (k * D), if P (y₀ + 12 * j) then 1 else 0) = k * ((Finset.range D).filter P).card := by
        rw [← Finset.card_filter]; exact ih
      have h2 : (∑ j ∈ Finset.range D, if P (y₀ + 12 * (k * D + j)) then 1 else 0) = ((Finset.range D).filter P).card := by
        rw [← hperiod]; unfold progressionCount12; rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmod : (y₀ + 12 * (k * D + j)) % D = (y₀ + 12 * j) % D := by
          rw [show y₀ + 12 * (k * D + j) = (y₀ + 12 * j) + (12 * k) * D by ring, Nat.add_mul_mod_self_right]
        simp only [hper _ _ hmod]
      rw [h1, h2, Nat.succ_mul]
  conv_lhs => rw [← Nat.div_mul_cancel hDK]
  exact hmul (K / D)

/-- **`#069` K-orial Zero-Discrepancy Corollaries (`35 ∣ K` and `385 ∣ K`):**
Exact divisor and totient period elimination for `D` coprime to `12` with `D ∣ K`, instantiated at `35` and `385`. -/
theorem korial_fubini_divisor_and_coprime_exact_35_385 {D K y₀ : ℕ}
    (hD : 1 ≤ D) (hcop : Nat.Coprime 12 D) (hDK : D ∣ K) :
    (D * progressionCount12 (fun n => D ∣ n) y₀ K = K ∧
     progressionCount12 (fun n => Nat.Coprime n D) y₀ K = (K / D) * Nat.totient D) ∧
    (35 ∣ K → 35 * progressionCount12 (fun n => 35 ∣ n) y₀ K = K ∧
      35 * progressionCount12 (fun n => Nat.Coprime n 35) y₀ K = 24 * K) ∧
    (385 ∣ K → 385 * progressionCount12 (fun n => 385 ∣ n) y₀ K = K ∧
      385 * progressionCount12 (fun n => Nat.Coprime n 385) y₀ K = 240 * K) := by
  have hgen : ∀ {M : ℕ}, 1 ≤ M → Nat.Coprime 12 M → M ∣ K →
      M * progressionCount12 (fun n => M ∣ n) y₀ K = K ∧
      progressionCount12 (fun n => Nat.Coprime n M) y₀ K = (K / M) * Nat.totient M := fun {M} hM hMc hMK => by
    have hdvd_eq : progressionCount12 (fun n => M ∣ n) y₀ K = K / M := by
      rw [korial_fubini_periodic_zero_discrepancy hM hMc hMK (fun n => M ∣ n)
        (fun a b h => by rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h])]
      have hsing : (Finset.range M).filter (fun r => M ∣ r) = {0} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun ⟨hrM, hMr⟩ => Nat.eq_zero_of_dvd_of_lt hMr hrM, fun h0 => h0.symm ▸ ⟨hM, dvd_zero M⟩⟩
      rw [hsing, Finset.card_singleton, mul_one]
    have hcop_eq : progressionCount12 (fun n => Nat.Coprime n M) y₀ K = (K / M) * Nat.totient M := by
      rw [korial_fubini_periodic_zero_discrepancy hM hMc hMK (fun n => Nat.Coprime n M)
        (fun a b h => by rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm a M, Nat.gcd_rec M a, Nat.gcd_comm b M, Nat.gcd_rec M b, h]),
        Nat.totient_eq_card_coprime M]
      congr 1; congr 1; ext r; simp only [Finset.mem_filter]; exact and_congr_right fun _ => Nat.coprime_comm
    exact ⟨by rw [hdvd_eq, Nat.mul_div_cancel' hMK], hcop_eq⟩
  have ht35 : Nat.totient 35 = 24 := by
    rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  have ht385 : Nat.totient 385 = 240 := by
    rw [show (385 : ℕ) = 35 * 11 by norm_num, Nat.totient_mul (by norm_num), ht35, Nat.totient_prime (by norm_num)]
  refine ⟨hgen hD hcop hDK, fun h35 => ?_, fun h385 => ?_⟩
  · obtain ⟨hd, hc⟩ := hgen (by norm_num : 1 ≤ 35) (by norm_num : Nat.Coprime 12 35) h35
    exact ⟨hd, by rw [hc, ht35, show 35 * (K / 35 * 24) = 24 * (35 * (K / 35)) by ring, Nat.mul_div_cancel' h35]⟩
  · obtain ⟨hd, hc⟩ := hgen (by norm_num : 1 ≤ 385) (by norm_num : Nat.Coprime 12 385) h385
    exact ⟨hd, by rw [hc, ht385, show 385 * (K / 385 * 240) = 240 * (385 * (K / 385)) by ring, Nat.mul_div_cancel' h385]⟩

/-- **Auxiliary `SemiprimeWitnessReturn` AM-GM Floor & `J1` `+12` Donor-Shift Hook:**
For `E = p + u * v` (`3 ≤ p, u, v`), `F = u + v` obeys `3*F ≤ E + 6`, `2*F ≤ E`, `4*u*v ≤ F^2`
(`2*√(E/2) ≤ F` when `E/2 ≤ u*v`), and any donor `x ∈ goldbachDonors F` preserves `mod 12` & `m`-clearance
along `J1` shifts `E ↦ E + 12 * j`. -/
theorem semiprime_witness_return_amgm_and_j1_shift_hook
    {E F p u v x m j : ℕ} (hp : 3 ≤ p) (hu : 3 ≤ u) (hv : 3 ≤ v) (hE : E = p + u * v)
    (hx : x ∈ goldbachDonors F) (hFE : F ≤ E) (h12 : 12 ∣ E - F) (hmE : m ∣ E - F) (hmj : m ∣ 12 * j) :
    (3 * (u + v) ≤ E + 6 ∧ 2 * (u + v) ≤ E ∧ 4 * (u * v) ≤ (u + v) ^ 2 ∧
     (E / 2 ≤ u * v → 2 * Nat.sqrt (E / 2) ≤ u + v)) ∧
    (Nat.Coprime (F - x) 12 → Nat.Coprime (E + 12 * j - x) 12) ∧
    (Nat.Coprime (F - x) m → Nat.Coprime (E + 12 * j - x) m) ∧
    (∀ q : ℕ, q ∣ 12 → (q ∣ E + 12 * j - x ↔ q ∣ F - x)) := by
  have h1 : 3 * (u + v) ≤ E + 6 ∧ 2 * (u + v) ≤ E := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp; obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hv; rw [hE]; constructor <;> nlinarith [Nat.zero_le (a * b)]
  have hamgm : 4 * (u * v) ≤ (u + v) ^ 2 :=
    (Nat.cast_le (α := ℤ)).mp (by push_cast; nlinarith [sq_nonneg ((u : ℤ) - (v : ℤ))])
  have hsqrt : E / 2 ≤ u * v → 2 * Nat.sqrt (E / 2) ≤ u + v := fun hle => by
    have hsq_le : (2 * Nat.sqrt (E / 2)) ^ 2 ≤ (u + v) ^ 2 := by have hns := Nat.sqrt_le (E / 2); nlinarith
    by_contra hgt; have hlt := Nat.lt_of_not_ge hgt; nlinarith
  have hxF : x ≤ F := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  have hFEj : F ≤ E + 12 * j := le_trans hFE (Nat.le_add_right E _)
  have hsub_j : E + 12 * j - F = (E - F) + 12 * j := (Nat.eq_sub_of_add_eq (by linarith [Nat.sub_add_cancel hFE])).symm
  have h12_j : 12 ∣ E + 12 * j - F := hsub_j.symm ▸ dvd_add h12 (dvd_mul_right 12 j)
  have hm_j : m ∣ E + 12 * j - F := hsub_j.symm ▸ dvd_add hmE hmj
  exact ⟨⟨h1.1, h1.2, hamgm, hsqrt⟩,
    fun hcop => primorial_aligned_donor_coprime_preservation hxF hFEj h12_j hcop,
    fun hcop => primorial_aligned_donor_coprime_preservation hxF hFEj hm_j hcop,
    fun q hq12 => phase_of_shift hxF hFEj (dvd_trans hq12 h12_j)⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachThreeMURSixRailAndJ1ZeroPersistenceBridge
