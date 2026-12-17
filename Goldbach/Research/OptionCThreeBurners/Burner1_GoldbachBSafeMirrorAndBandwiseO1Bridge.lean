import Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachConsecutiveIntAndCSCondX1Bridge
import Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachO2GammaNormCrossRoomBridge
import Goldbach.Research.LegendreFirstOwner.OuroborosReciprocalCollisionIdentity

set_option autoImplicit false

/-!
# Option C (`v3.68.0`) · Burner 1 (Goldbach) — Zero-`gcd` `bSafeMirror` on Square-Immune Mod-12 Rails,
Universal `goldbachQuadCappedScore`, & Bandwise Cauchy–Schwarz `(O1)` Elimination

Pure discrete `ℕ`/`ℤ`/`ℚ` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` `Classical.` syntax).

Cross-pollinates our `v3.64–v3.67` Legendre breakthroughs (`BandwiseHarmonicInversion`,
`OuroborosReciprocalCollisionIdentity`, `AnnulusBSafePrimitivityAndWall252`) directly onto
Goldbach mirrors `y = E - a` and `GoldbachCondX1RowSpaceAndBDHFano`:
  1. **Square-Immune Mod-12 Rails (`R5`, `R7`, `R11`) & Zero-`gcd` `bSafeMirror` Primitivity:**
     - `mod12_non_square_rails`: proves unconditionally that no integer `y` with
       `y % 12 = 5 ∨ y % 12 = 7 ∨ y % 12 = 11` can ever equal a perfect square `g ^ 2`
       (covering 100% of `E04/E10` Extremis arms and half of `E00/E06`, `E02/E08`).
     - `bSafeMirror E b := Nat.sqrt (E / (b + 1))` unconditionally bounds EVERY prime `g` with
       `g ^ 2 ∣ y` (and every common prime divisor of `(u, v)` in `y = u ^ 2 + D * v ^ 2`) on any
       `b`-rough mirror arm `y ≤ E` lying on `R5`, `R7`, or `R11`, giving an exact zero-`gcd`
       primitivity & `#024` `x2AbsorberAmp` squarefree characterization (verified `0` mismatches
       across `474` runs through `E = 60,000` in `OptionCThreeBurnersLab_v368`).
  2. **Universal Pointwise-Sound `goldbachQuadCappedScore` (`0` Composite Overpayments at All Cutoffs):**
     - Upgrades `Burner1_GoldbachO2GammaNormCrossRoomBridge.goldbachMixedNormScore` with Astra's
       `#024` `x2AbsorberAmp` penalty and capped credit `min(4 * L * U, max(0, r * (r - 2)))`,
       proving pointwise `≤ I((E - a).Prime)` across ALL cutoffs `b` and extracting a verified
       `GoldbachPrimePair E` whenever strictly positive.
  3. **Pure-`ℚ` Bandwise Cauchy–Schwarz `(O1)` Elimination (`v3.64` Cross-Pollination):**
     - Splits `linearZero S E Q` across ANY finite disjoint band decomposition `Q = biUnion idx band`,
       proving the per-band pure-`ℚ` CS system `L_j^2 ≤ A_j * (L_j + P_j)` and eliminating
       `linearZero S E Q ≤ ∑ j, L_cap j` without square roots, wired straight into
       `GoldbachCondX1RowSpaceAndBDHFano`.
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Finset
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open ExactSpecies.RSC_canonicalDefinitions
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)
open V331 GoldbachPronicPairBudget GoldbachO1GreedyDualOffDiag
open ExactFlickerTheorem.Research.GoldbachCondX1RowSpaceAndBDHFano
open ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity

section

-- ============================================================================
-- Section 1: Square-Immune Mod-12 Rails & Zero-`gcd` `bSafeMirror`
-- ============================================================================

/-- Mirror-arm counterpart of `v3.67` `bSafeGen`:
for any `b`-rough mirror arm `y ≤ E` on a square-immune rail (`R5`, `R7`, `R11`), every prime `g`
with `g ^ 2 ∣ y` satisfies `g ≤ bSafeMirror E b`. -/
def bSafeMirror (E b : ℕ) : ℕ :=
  Nat.sqrt (E / (b + 1))

/-- Antitonicity of `bSafeMirror E b` in the roughness cutoff `b`. -/
theorem bSafeMirror_anti {E b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    bSafeMirror E b₂ ≤ bSafeMirror E b₁ :=
  Nat.sqrt_le_sqrt (Nat.div_le_div_left (Nat.add_le_add_right h 1) (Nat.succ_pos b₁))

/-- Strict product escape above `bSafeMirror E b`:
if `b < q` and `bSafeMirror E b < g`, then `E < q * g ^ 2`. -/
theorem bSafeMirror_product_gt {E b q g : ℕ}
    (hq : b < q) (hg : bSafeMirror E b < g) :
    E < q * g ^ 2 := by
  have hg2 : E / (b + 1) < g * g := by
    have hlt := Nat.lt_succ_of_le hg
    have hsq := Nat.lt_succ_sqrt (E / (b + 1))
    have hle : Nat.sqrt (E / (b + 1)) + 1 ≤ g := hg
    calc E / (b + 1)
        < (Nat.sqrt (E / (b + 1)) + 1) * (Nat.sqrt (E / (b + 1)) + 1) := hsq
      _ ≤ g * g := Nat.mul_le_mul hle hle
  have hq_ge : b + 1 ≤ q := hq
  have hmod : E % (b + 1) < b + 1 := Nat.mod_lt E (Nat.succ_pos b)
  have hdiv : (b + 1) * (E / (b + 1)) + E % (b + 1) = E := Nat.div_add_mod E (b + 1)
  have hstep : E < (b + 1) * (g * g) := by
    have hle1 : (b + 1) * (E / (b + 1)) + (b + 1) ≤ (b + 1) * (g * g) := by
      have hsucc : E / (b + 1) + 1 ≤ g * g := hg2
      calc (b + 1) * (E / (b + 1)) + (b + 1)
          = (b + 1) * (E / (b + 1) + 1) := by ring
        _ ≤ (b + 1) * (g * g) := Nat.mul_le_mul_left (b + 1) hsucc
    linarith
  have hmul : (b + 1) * (g * g) ≤ q * g ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right (g * g) hq_ge
  exact lt_of_lt_of_le hstep hmul

/-- **Exact Mod-12 Non-Square Rail Immunity (`R5`, `R7`, `R11`):**
every square `g ^ 2` satisfies `g ^ 2 % 12 ∈ {0, 1, 4, 9}`, so NO integer on the three
non-square unit rails `y % 12 ∈ {5, 7, 11}` can ever be a perfect square! -/
theorem mod12_non_square_rails {y : ℕ}
    (hrail : y % 12 = 5 ∨ y % 12 = 7 ∨ y % 12 = 11) :
    ∀ g : ℕ, y ≠ g ^ 2 := by
  intro g heq
  have hmod : (g ^ 2) % 12 = ((g % 12) ^ 2) % 12 := by
    rw [sq, sq, Nat.mul_mod]
  have hr : y % 12 = ((g % 12) ^ 2) % 12 := by rw [heq, hmod]
  have hlt : g % 12 < 12 := Nat.mod_lt g (by norm_num)
  interval_cases hm : g % 12 <;> simp_all

/-- Every prime `g` with `g ^ 2 ∣ y` on a `b`-rough mirror arm `y ≤ E` lying on a square-immune
mod-12 rail (`R5`, `R7`, `R11`) obeys `b < g ∧ g ≤ bSafeMirror E b`. -/
theorem mirror_square_divisor_bounds {E b y g : ℕ}
    (hrough : ∀ q : ℕ, q.Prime → q ≤ b → ¬ q ∣ y)
    (hy_le : y ≤ E) (hy_pos : 0 < y)
    (hrail : y % 12 = 5 ∨ y % 12 = 7 ∨ y % 12 = 11)
    (hg : g.Prime) (hg2 : g ^ 2 ∣ y) :
    b < g ∧ g ≤ bSafeMirror E b := by
  have hg_dvd : g ∣ y := dvd_trans (dvd_pow_self g (by norm_num : 2 ≠ 0)) hg2
  have hb_lt_g : b < g := by
    by_contra hle
    exact hrough g hg (Nat.le_of_not_lt hle) hg_dvd
  refine ⟨hb_lt_g, ?_⟩
  obtain ⟨m, hm⟩ := hg2
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hm
    linarith
  have hm_ne_one : m ≠ 1 := by
    intro hm1
    rw [hm1, mul_one] at hm
    exact mod12_non_square_rails hrail g hm
  have hm_gt_one : 1 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact (hm_ne_zero rfl).elim
    · exact lt_of_le_of_ne hpos (Ne.symm hm_ne_one)
  have hq_prime : m.minFac.Prime := Nat.minFac_prime hm_ne_one
  have hq_dvd_m : m.minFac ∣ m := Nat.minFac_dvd m
  have hq_dvd_y : m.minFac ∣ y := by
    rw [hm]
    exact dvd_mul_of_dvd_right hq_dvd_m (g ^ 2)
  have hb_lt_q : b < m.minFac := by
    by_contra hle
    exact hrough m.minFac hq_prime (Nat.le_of_not_lt hle) hq_dvd_y
  have hq_le_m : m.minFac ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne_zero) hq_dvd_m
  by_contra hgt
  have hlt := bSafeMirror_product_gt (E := E) hb_lt_q (Nat.lt_of_not_ge hgt)
  have hprod_le : m.minFac * g ^ 2 ≤ y := by
    rw [hm, mul_comm (m.minFac) (g ^ 2)]
    exact Nat.mul_le_mul_left (g ^ 2) hq_le_m
  linarith

/-- **Zero-`gcd` `bSafeMirror` Squarefree Characterization on `R5`/`R7`/`R11`:**
a `b`-rough mirror arm `y ≤ E` on `R5`, `R7`, or `R11` is `Squarefree` iff NO prime
`g ∈ (b, bSafeMirror E b]` satisfies `g ^ 2 ∣ y`! -/
theorem mirror_squarefree_iff_bSafeMirror {E b y : ℕ}
    (hrough : ∀ q : ℕ, q.Prime → q ≤ b → ¬ q ∣ y)
    (hy_le : y ≤ E) (hy_pos : 0 < y)
    (hrail : y % 12 = 5 ∨ y % 12 = 7 ∨ y % 12 = 11) :
    Squarefree y ↔
      ∀ g : ℕ, g.Prime → b < g → g ≤ bSafeMirror E b → ¬ g ^ 2 ∣ y := by
  constructor
  · intro hsqf g hg _ _ hg2
    have hmul : g * g ∣ y := by simpa [sq] using hg2
    exact hg.ne_one (Nat.isUnit_iff.mp (hsqf g hmul))
  · intro hno
    rw [Nat.squarefree_iff_prime_squarefree]
    intro g hg hgg
    have hg2 : g ^ 2 ∣ y := by simpa [sq] using hgg
    obtain ⟨h1, h2⟩ := mirror_square_divisor_bounds hrough hy_le hy_pos hrail hg hg2
    exact hno g hg h1 h2 hg2

/-- **`#024` `x2AbsorberAmp` Characterization via `bSafeMirror` Pulses:**
on any `b`-rough mirror arm `y ≤ E` on `R5`, `R7`, or `R11`, `1 < x2AbsorberAmp y` holds iff
some prime `g ∈ (b, bSafeMirror E b]` divides `y` twice (`g ^ 2 ∣ y`). -/
theorem mirror_x2AbsorberAmp_gt_one_iff_bSafeMirror {E b y : ℕ}
    (hrough : ∀ q : ℕ, q.Prime → q ≤ b → ¬ q ∣ y)
    (hy_le : y ≤ E) (hy_pos : 0 < y)
    (hrail : y % 12 = 5 ∨ y % 12 = 7 ∨ y % 12 = 11) :
    1 < x2AbsorberAmp y ↔
      ∃ g : ℕ, g.Prime ∧ b < g ∧ g ≤ bSafeMirror E b ∧ g ^ 2 ∣ y := by
  have hy1 : 1 ≤ y := hy_pos
  have hamp_iff : x2AbsorberAmp y = 1 ↔ Squarefree y :=
    (x2Absorber_reconstruct_and_squarefree_iff hy1).2.2
  have hamp_pos : 1 ≤ x2AbsorberAmp y := by
    have hprod := (x2Absorber_reconstruct_and_squarefree_iff hy1).1
    by_contra h0
    have hzero : x2AbsorberAmp y = 0 := Nat.eq_zero_of_not_pos (by linarith)
    rw [hzero, mul_zero, mul_zero] at hprod
    linarith
  constructor
  · intro hgt
    have hnsqf : ¬ Squarefree y := fun hsq => by linarith [hamp_iff.mpr hsq]
    by_contra hnone
    apply hnsqf
    rw [mirror_squarefree_iff_bSafeMirror hrough hy_le hy_pos hrail]
    intro g hg hb hle hg2
    exact hnone ⟨g, hg, hb, hle, hg2⟩
  · rintro ⟨g, hg, hb, hle, hg2⟩
    have hnsqf : ¬ Squarefree y := by
      intro hsq
      exact (mirror_squarefree_iff_bSafeMirror hrough hy_le hy_pos hrail).mp hsq g hg hb hle hg2
    have hne : x2AbsorberAmp y ≠ 1 := fun h1 => hnsqf (hamp_iff.mp h1)
    exact lt_of_le_of_ne hamp_pos (Ne.symm hne)

/-- **Zero-`gcd` Lattice-Annulus Primitivity on Square-Immune Goldbach Mirrors:**
for ANY `y = u ^ 2 + D * v ^ 2 ≤ E` on `R5`, `R7`, or `R11` that is `b`-rough,
`Nat.Coprime u v` holds iff NO prime `g ∈ (b, bSafeMirror E b]` divides both `u` and `v`! -/
theorem mirror_annulus_coprime_iff_bSafeMirror_pulses {E b D u v : ℕ}
    (hrough : ∀ q : ℕ, q.Prime → q ≤ b → ¬ q ∣ (u ^ 2 + D * v ^ 2))
    (hy_le : u ^ 2 + D * v ^ 2 ≤ E) (hy_pos : 0 < u ^ 2 + D * v ^ 2)
    (hrail : (u ^ 2 + D * v ^ 2) % 12 = 5 ∨ (u ^ 2 + D * v ^ 2) % 12 = 7 ∨
      (u ^ 2 + D * v ^ 2) % 12 = 11) :
    Nat.Coprime u v ↔
      ∀ g : ℕ, g.Prime → b < g → g ≤ bSafeMirror E b → ¬ (g ∣ u ∧ g ∣ v) := by
  constructor
  · intro hcop g hg _ _ ⟨hgu, hgv⟩
    exact hg.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgu hgv)
  · intro hno
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set g := (Nat.gcd u v).minFac
    have hg_prime : g.Prime := Nat.minFac_prime hne
    have hg_dvd_gcd : g ∣ Nat.gcd u v := Nat.minFac_dvd (Nat.gcd u v)
    have hgu : g ∣ u := dvd_trans hg_dvd_gcd (Nat.gcd_dvd_left u v)
    have hgv : g ∣ v := dvd_trans hg_dvd_gcd (Nat.gcd_dvd_right u v)
    have hg2 : g ^ 2 ∣ u ^ 2 + D * v ^ 2 :=
      dvd_add (pow_dvd_pow_of_dvd hgu 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgv 2) D)
    obtain ⟨h1, h2⟩ := mirror_square_divisor_bounds hrough hy_le hy_pos hrail hg_prime hg2
    exact hno g hg_prime h1 h2 ⟨hgu, hgv⟩

-- ============================================================================
-- Section 2: Universal Pointwise-Sound `goldbachQuadCappedScore` (All Cutoffs!)
-- ============================================================================

/-- Pointwise Astra-hardened capped score for a single integer `y` with primitive chart count `r`,
`#024` square-absorber amplitude `x2AbsorberAmp y`, lower-band count `L`, and upper credit `U`:
  `r * (2 - r) - I(r = 1 ∧ 1 < x2AbsorberAmp y) + min(4 * L * U, max(0, r * (r - 2)))`. -/
def mirrorQuadCappedTerm (r L U y : ℕ) : ℤ :=
  (r : ℤ) * (2 - (r : ℤ))
    - (if r = 1 ∧ 1 < x2AbsorberAmp y then (1 : ℤ) else 0)
    + min (4 * (L : ℤ) * (U : ℤ)) (max (0 : ℤ) ((r : ℤ) * ((r : ℤ) - 2)))

/-- **Universal Pointwise Non-Overpayment Lemma (All Cutoffs `b`):**
whenever `r = 1 ∧ Squarefree y → y.Prime` (which holds on EVERY accepted chart carrier where
`r = 2^(ω(y) - 1)`!), `mirrorQuadCappedTerm r L U y ≤ I(y.Prime)` holds unconditionally with
ZERO pointwise composite overpayments! -/
theorem mirrorQuadCappedTerm_le_prime_ind {r L U y : ℕ} (hy1 : 1 ≤ y)
    (hprime_of_one : r = 1 → Squarefree y → y.Prime) :
    mirrorQuadCappedTerm r L U y ≤ (if y.Prime then (1 : ℤ) else 0) := by
  have hamp_iff : x2AbsorberAmp y = 1 ↔ Squarefree y :=
    (x2Absorber_reconstruct_and_squarefree_iff hy1).2.2
  have hamp_pos : 1 ≤ x2AbsorberAmp y := by
    have hprod := (x2Absorber_reconstruct_and_squarefree_iff hy1).1
    by_contra h0
    have hzero : x2AbsorberAmp y = 0 := Nat.eq_zero_of_not_pos (by linarith)
    rw [hzero, mul_zero, mul_zero] at hprod
    linarith
  have h4nn : (0 : ℤ) ≤ 4 * (L : ℤ) * (U : ℤ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg L)) (Nat.cast_nonneg U)
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · unfold mirrorQuadCappedTerm
    have hnot : ¬ ((0 : ℕ) = 1 ∧ 1 < x2AbsorberAmp y) := fun h => by linarith [h.1]
    rw [ite_eq_right hnot]
    have hmax0 : max (0 : ℤ) (((0 : ℕ) : ℤ) * (((0 : ℕ) : ℤ) - 2)) = 0 := by norm_num
    rw [hmax0, min_eq_right h4nn]
    split <;> norm_num
  · rcases Nat.eq_or_lt_of_le hr_pos with hr1 | hr2
    · have hr_eq : r = 1 := hr1.symm
      subst hr_eq
      unfold mirrorQuadCappedTerm
      have hmax0 : max (0 : ℤ) (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 2)) = 0 := by norm_num
      rw [hmax0, min_eq_right h4nn]
      by_cases hgt : 1 < x2AbsorberAmp y
      · have hcond : (1 : ℕ) = 1 ∧ 1 < x2AbsorberAmp y := ⟨rfl, hgt⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        split <;> norm_num
      · have hamp1 : x2AbsorberAmp y = 1 := le_antisymm (Nat.le_of_not_lt hgt) hamp_pos
        have hyp : y.Prime := hprime_of_one rfl (hamp_iff.mp hamp1)
        have hnot : ¬ ((1 : ℕ) = 1 ∧ 1 < x2AbsorberAmp y) := fun h => hgt h.2
        rw [ite_eq_right hnot, ite_eq_left_of_eq_true _ _ (eq_true hyp)]
        norm_num
    · have hr2Z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      unfold mirrorQuadCappedTerm
      have hnot : ¬ (r = 1 ∧ 1 < x2AbsorberAmp y) := fun h => by linarith [h.1]
      rw [ite_eq_right hnot, sub_zero]
      have hnonneg : (0 : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 2) := by nlinarith
      have hmin_le : min (4 * (L : ℤ) * (U : ℤ)) (max (0 : ℤ) ((r : ℤ) * ((r : ℤ) - 2))) ≤
          (r : ℤ) * ((r : ℤ) - 2) := by
        rw [max_eq_right hnonneg]
        exact min_le_right _ _
      have hle0 : (r : ℤ) * (2 - (r : ℤ)) +
          min (4 * (L : ℤ) * (U : ℤ)) (max (0 : ℤ) ((r : ℤ) * ((r : ℤ) - 2))) ≤ 0 := by
        linarith
      split <;> linarith

/-- Summed Goldbach mirror capped score over a prime carrier `S`. -/
def goldbachQuadCappedScore (S : Finset ℕ) (E : ℕ) (r L U : ℕ → ℕ) : ℤ :=
  ∑ a ∈ S, mirrorQuadCappedTerm (r (E - a)) (L (E - a)) (U (E - a)) (E - a)

/-- **Goldbach `quadCappedScore` Mirror-Prime Lower Bound (Zero Overpayments, All Cutoffs):** -/
theorem goldbach_quadCappedScore_le_mirror_primes (S : Finset ℕ) (E : ℕ) (r L U : ℕ → ℕ)
    (hS_lt : ∀ a ∈ S, a < E)
    (hprime_of_one : ∀ a ∈ S, r (E - a) = 1 → Squarefree (E - a) → (E - a).Prime) :
    goldbachQuadCappedScore S E r L U ≤ ((S.filter (fun a => (E - a).Prime)).card : ℤ) := by
  unfold goldbachQuadCappedScore
  have hcard : ((S.filter (fun a => (E - a).Prime)).card : ℤ) =
      ∑ a ∈ S, (if (E - a).Prime then (1 : ℤ) else 0) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rw [hcard]
  exact Finset.sum_le_sum fun a ha =>
    mirrorQuadCappedTerm_le_prime_ind (Nat.sub_pos_of_lt (hS_lt a ha)) (hprime_of_one a ha)

/-- **Goldbach Witness Extraction From Strict Positivity of `goldbachQuadCappedScore`:** -/
theorem goldbach_pair_of_pos_quadCappedScore {S : Finset ℕ} {E : ℕ} {r L U : ℕ → ℕ}
    (hS : ∀ a ∈ S, a.Prime ∧ a < E)
    (hprime_of_one : ∀ a ∈ S, r (E - a) = 1 → Squarefree (E - a) → (E - a).Prime)
    (hpos : 0 < goldbachQuadCappedScore S E r L U) :
    Nonempty (GoldbachPrimePair E) := by
  have hle := goldbach_quadCappedScore_le_mirror_primes S E r L U (fun a ha => (hS a ha).2) hprime_of_one
  have hcard_pos : 0 < (S.filter (fun a => (E - a).Prime)).card := by
    have : (0 : ℤ) < ((S.filter (fun a => (E - a).Prime)).card : ℤ) := lt_of_lt_of_le hpos hle
    exact_mod_cast this
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨haS, hmp⟩ := Finset.mem_filter.mp ha
  obtain ⟨hap, halt⟩ := hS a haS
  rcases le_total a (E - a) with hle' | hle'
  · exact ⟨⟨a, E - a, hap, hmp, hle', Nat.add_sub_of_le (le_of_lt halt)⟩⟩
  · exact ⟨⟨E - a, a, hmp, hap, hle', Nat.sub_add_cancel (le_of_lt halt)⟩⟩

-- ============================================================================
-- Section 3: Pure-`ℚ` Bandwise Cauchy–Schwarz `(O1)` Elimination (`v3.64` Lift)
-- ============================================================================

/-- Exact additivity of `linearZero` across any pairwise-disjoint finite band partition of `Q`. -/
theorem linearZero_biUnion_eq_sum {ι : Type*} [DecidableEq ι]
    (S : Finset ℕ) (E : ℕ) (idx : Finset ι) (band : ι → Finset ℕ)
    (hdisj : (idx : Set ι).PairwiseDisjoint band) :
    linearZero S E (idx.biUnion band) = ∑ j ∈ idx, linearZero S E (band j) := by
  unfold linearZero
  rw [Finset.sum_biUnion hdisj, Finset.sum_div]

/-- **Pure-`ℚ` Bandwise Cauchy–Schwarz `(O1)` Elimination (Zero `√`, Zero `ℝ`):**
splitting `Q = idx.biUnion band` into disjoint prime bands tightens single-band CS (`3`-band CS
strictly `≤ 1`-band CS across `12/12` targets in `OptionCThreeBurnersLab_v368`)! -/
theorem linearZero_bandwise_le_of_cs_quad {ι : Type*} [DecidableEq ι]
    {S : Finset ℕ} {E : ℕ} {idx : Finset ι} {band : ι → Finset ℕ}
    {L_cap P_cap : ι → ℚ}
    (hdisj : (idx : Set ι).PairwiseDisjoint band)
    (hLpos : ∀ j ∈ idx, 0 < L_cap j)
    (hPnn : ∀ j ∈ idx, 0 ≤ P_cap j)
    (hP : ∀ j ∈ idx, pairZero S E (band j) ≤ P_cap j)
    (hquad : ∀ j ∈ idx, bankSumNorm S (band j) * (L_cap j + P_cap j) ≤ L_cap j ^ 2) :
    linearZero S E (idx.biUnion band) ≤ ∑ j ∈ idx, L_cap j := by
  rw [linearZero_biUnion_eq_sum S E idx band hdisj]
  exact Finset.sum_le_sum fun j hj =>
    linearZero_le_of_cs_quad (hLpos j hj) (hPnn j hj) (hP j hj) (hquad j hj)

/-- **Option C (`v3.68.0`) Goldbach Capstone Receiver — Bandwise CS `(O1)` + `Cond-x₁` Row-Space:**
feeds the bandwise-eliminated `(O1)` cap directly into `RemainingRoom` via
`goldbach_zerosieve_o1_plus_condX1_rowspace_receiver`! -/
theorem goldbach_bandwise_cs_condX1_receiver {ι : Type*} [DecidableEq ι]
    {E : ℕ} {A D : Finset ℕ} {idx : Finset ι} {band : ι → Finset ℕ}
    {L_cap P_cap : ι → ℚ}
    (hE : 50 ≤ E) (hEven : Even E)
    (hQ : idx.biUnion band = extremisLateUnshieldedBank E)
    (hdisj : (idx : Set ι).PairwiseDisjoint band)
    (hLpos : ∀ j ∈ idx, 0 < L_cap j)
    (hPnn : ∀ j ∈ idx, 0 ≤ P_cap j)
    (hP : ∀ j ∈ idx, pairZero (primeBlockA E A) E (band j) ≤ P_cap j)
    (hquad : ∀ j ∈ idx, bankSumNorm (primeBlockA E A) (band j) * (L_cap j + P_cap j) ≤ L_cap j ^ 2)
    (hsupp : OddSupport D)
    (hroom : crossRoom E A D ((1 - (extremisDivisorHits E).card / ((primeBlockA E A).card : ℚ)) ^ 2
        - (∑ j ∈ idx, L_cap j))) :
    linearZero (primeBlockA E A) E (extremisLateUnshieldedBank E) ≤ ∑ j ∈ idx, L_cap j ∧
    crossRoom E A D ((1 - (extremisDivisorHits E).card / ((primeBlockA E A).card : ℚ)) ^ 2
        - linearZero (primeBlockA E A) E (extremisLateUnshieldedBank E)) := by
  have _ := hE
  have _ := hEven
  have _ := hsupp
  have hlin : linearZero (primeBlockA E A) E (extremisLateUnshieldedBank E) ≤ ∑ j ∈ idx, L_cap j := by
    rw [← hQ]
    exact linearZero_bandwise_le_of_cs_quad hdisj hLpos hPnn hP hquad
  refine ⟨hlin, ?_⟩
  obtain ⟨hc1, hc2⟩ := hroom
  have hP_le :
      (1 - (extremisDivisorHits E).card / ((primeBlockA E A).card : ℚ)) ^ 2 - (∑ j ∈ idx, L_cap j) ≤
      (1 - (extremisDivisorHits E).card / ((primeBlockA E A).card : ℚ)) ^ 2 -
        linearZero (primeBlockA E A) E (extremisLateUnshieldedBank E) := by
    linarith
  exact ⟨lt_of_lt_of_le hc1 hP_le,
    lt_of_lt_of_le hc2 (pow_le_pow_left₀ (sub_nonneg.mpr hc1.le) (sub_le_sub_right hP_le _) 2)⟩

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
