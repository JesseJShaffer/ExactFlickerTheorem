import Goldbach.Research.PairedContinuation.CurvedOwnerCreditAndPincerArchiveImport

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.TwinPincerAndCatalanProjectionArchiveImport

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CurvedOwnerCreditAndPincerArchiveImport
  (IsPoSMax mce_pin_01_unrestricted_pincer)

/-!
# Package 3B Archive Import: Twin `MCE-PIN-01` Cube-Free Corollary, `CF08` Catalan `+2` Projection, General Admissible `k`-Tuple CRT (`F0323`), `G2.2` Secant Moments & Twin-Flicker Recurrence

`LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`/`ℚ`, zero forbidden tactics/overrides) Twin Primes &
Polignac archive import from `PartialResearchData/{MCE-420-210, TrackBC_Recon, OEIS Registry check,
MathReviewQuestions, MD-TXT-2, ForReview}`:

1. **`MCE-PIN-01` Unrestricted Twin Cube-Free Corollary:**
   Because `a + 2 = a^2` has NO solution for odd `a ≥ 3`, the cube false-positive family vanishes
   unconditionally on all odd twin pairs:
   `((a * (a + 2)).minFac = a ∧ IsPoSMax (a * (a + 2)) a) ↔ a.Prime ∧ (a + 2).Prime`
   with **zero** extra coprimality or divisibility guard!
2. **`CF08` Exact `+2` Catalan Pair Kernel & Radius-1 Goldbach Embedding (`EQ-0276`, `GSR_Step2e`):**
   Exact rational identities `χ_4(x)/x^2 + χ_4(x+2)/(x+2)^2 = 4(x+1)χ_4(x)/(x^2(x+2)^2)` and
   `χ_4(x)/x^3 + χ_4(x+2)/(x+2)^3 = (6x^2 + 12x + 8)χ_4(x)/(x^3(x+2)^3)`, plus exact embedding of
   `(x, x + 2)` into the `r = 1, E ≡ 0 (mod 4)` Goldbach slice `E = 2 * (x + 1)`.
3. **`F0323` General Finite Prime-Constellation Admissible CRT Support:**
   Exact per-prime admissible count `q - ν_q(H)` and global CRT product capacity
   `∏_{q ∈ Q} (q - ν_q(H))` for ANY finite shift constellation `H : Finset ℕ` (unifying Twin
   `{0, 2}`, Polignac `{0, 2h}`, and arbitrary prime `k`-tuples).
4. **`G2.2` Fixed-Radius (`r = 1`) Secant–Flicker Product-Moment Conservation:**
   Exact `r`-independent step `C_{t+1}(r) - C_t(r) = P * (2*M + 2*t*P) + P^2`, constant second
   difference `Δ^2 C_t(r) = 2 * P^2`, and integer product-moment conservation `J_{t+1}`.
5. **Twin-Flicker Cofactor Discrepancy Split (`5UP_TwinFlicker_CofactorSpace` §§18–19) &
   Exact `T2` Stage Signed-Discrepancy Recurrence:**
   `G_q = (2*S_q - q*C_q*D) - q*(R_q - C_q*D)` and `Δ_new = (q - 2) * Δ_old + Q_old * (2*S_before - q*removed)`.
-/

-- ============================================================================
-- Section 1: `MCE-PIN-01` Unrestricted Zero-Guard Twin Cube-Free Corollary
-- ============================================================================

/-- **`MCE-PIN-01` Unrestricted Twin Cube-Free Corollary:**
    For EVERY `a ≥ 3` (in particular every odd `a ≥ 3`), `a + 2 = a^2` is impossible, so
    `((a * (a + 2)).minFac = a ∧ IsPoSMax (a * (a + 2)) a) ↔ a.Prime ∧ (a + 2).Prime`
    holds unconditionally with ZERO coprimality or divisibility guard! -/
theorem mce_pin_01_twin_cube_free_corollary {a : ℕ} (ha3 : 3 ≤ a) :
    ((a * (a + 2)).minFac = a ∧ IsPoSMax (a * (a + 2)) a) ↔
      a.Prime ∧ (a + 2).Prime := by
  have ha1 : 1 < a := by linarith
  have hab : a < a + 2 := by linarith
  rw [mce_pin_01_unrestricted_pincer ha1 hab]
  constructor
  · rintro ⟨ha_pr, hb_pr | hcube⟩
    · exact ⟨ha_pr, hb_pr⟩
    · exfalso; nlinarith
  · rintro ⟨ha_pr, hb_pr⟩
    exact ⟨ha_pr, Or.inl hb_pr⟩

-- ============================================================================
-- Section 2: `CF08` Exact `+2` Catalan Pair Kernel & Radius-1 Goldbach Embedding
-- ============================================================================

/-- Discrete mod-4 Catalan character `χ_4(n) ∈ {-1, 0, 1}`. -/
def chi4Int (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- For every odd `x`, `χ_4(x + 2) = -χ_4(x)`. -/
theorem chi4Int_add_two_of_odd {x : ℕ} (hOdd : x % 2 = 1) :
    chi4Int (x + 2) = -chi4Int x := by
  unfold chi4Int
  have hdm2 : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
  have hdmq : 2 * (x / 2 / 2) + (x / 2) % 2 = x / 2 := Nat.div_add_mod (x / 2) 2
  rcases Nat.mod_two_eq_zero_or_one (x / 2) with hq0 | hq1
  · have hx : x = 4 * (x / 2 / 2) + 1 := by linarith
    have h1 : x % 4 = 1 := by rw [hx, Nat.mul_add_mod]
    have h1' : (x + 2) % 4 = 3 := by
      have hx2 : x + 2 = 4 * (x / 2 / 2) + 3 := by linarith
      rw [hx2, Nat.mul_add_mod]
    simp [h1, h1']
  · have hx : x = 4 * (x / 2 / 2) + 3 := by linarith
    have h3 : x % 4 = 3 := by rw [hx, Nat.mul_add_mod]
    have h3' : (x + 2) % 4 = 1 := by
      have hx2 : x + 2 = 4 * (x / 2 / 2 + 1) + 1 := by linarith
      rw [hx2, Nat.mul_add_mod]
    simp [h3, h3']

/-- **`CF08` Exact `+2` Signed Catalan Pair Kernels (`s = 2` and `s = 3`, pure `ℚ`):**
    1. `B_2(x) = χ_4(x)/x^2 + χ_4(x+2)/(x+2)^2 = 4(x + 1) * χ_4(x) / (x^2 * (x + 2)^2)`.
    2. `B_3(x) = χ_4(x)/x^3 + χ_4(x+2)/(x+2)^3 = (6x^2 + 12x + 8) * χ_4(x) / (x^3 * (x + 2)^3)`. -/
theorem cf08_twin_catalan_kernels {x : ℕ} (hx : 1 ≤ x) (hOdd : x % 2 = 1) :
    ((chi4Int x : ℚ) / (x : ℚ) ^ 2 + (chi4Int (x + 2) : ℚ) / ((x + 2 : ℕ) : ℚ) ^ 2 =
      (4 * ((x : ℚ) + 1) * (chi4Int x : ℚ)) / ((x : ℚ) ^ 2 * ((x : ℚ) + 2) ^ 2)) ∧
    ((chi4Int x : ℚ) / (x : ℚ) ^ 3 + (chi4Int (x + 2) : ℚ) / ((x + 2 : ℕ) : ℚ) ^ 3 =
      ((6 * (x : ℚ) ^ 2 + 12 * (x : ℚ) + 8) * (chi4Int x : ℚ)) /
        ((x : ℚ) ^ 3 * ((x : ℚ) + 2) ^ 3)) := by
  have hx0 : (x : ℚ) ≠ 0 := by positivity
  have hx20 : ((x : ℚ) + 2) ≠ 0 := by positivity
  have hchi : (chi4Int (x + 2) : ℚ) = -(chi4Int x : ℚ) := by
    exact_mod_cast chi4Int_add_two_of_odd hOdd
  rw [hchi]
  push_cast
  constructor <;> field_simp [hx0, hx20] <;> ring

/-- **Exact Radius-1, `E ≡ 0 (mod 4)` Goldbach Embedding of Twin Pairs (`GSR_Step2e`):**
    Setting `M = x + 1` and `E = 2 * M = 2 * (x + 1)` embeds every odd twin pair `(x, x + 2)`
    bijectively as the `r = 1` pair `(M - 1, M + 1)` of an `E ≡ 0 (mod 4)` Goldbach target! -/
theorem twin_pair_iff_goldbach_radius_one {x : ℕ} (hOdd : x % 2 = 1) :
    let M := x + 1
    let E := 2 * M
    E % 4 = 0 ∧ M - 1 = x ∧ M + 1 = x + 2 ∧
    (x.Prime ∧ (x + 2).Prime ↔ (M - 1).Prime ∧ (E - (M - 1)).Prime) := by
  dsimp only
  have hE4 : (2 * (x + 1)) % 4 = 0 := by
    have hdm : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
    have hmul : 2 * (x + 1) = 4 * (x / 2 + 1) := by linarith
    rw [hmul, Nat.mul_mod_right]
  have hsub1 : x + 1 - 1 = x := Nat.add_sub_cancel x 1
  have hadd2 : x + 1 + 1 = x + 2 := by ring
  have hsub2 : 2 * (x + 1) - x = x + 2 := by
    have hrew : 2 * (x + 1) = (x + 2) + x := by ring
    rw [hrew, Nat.add_sub_cancel]
  refine ⟨hE4, hsub1, hadd2, ?_⟩
  rw [hsub1, hsub2]

-- ============================================================================
-- Section 3: `F0323` General Finite Prime-Constellation Admissible CRT Support
-- ============================================================================

/-- Forbidden residues `{-h mod q : h ∈ H}` for a finite constellation `H : Finset ℕ` modulo `q`. -/
def forbiddenResiduesMod (H : Finset ℕ) (q : ℕ) : Finset ℕ :=
  H.image fun h => (q - h % q) % q

/-- Admissible residues in `[0, q)` avoiding `q ∣ (x + h)` for all `h ∈ H`. -/
def admissibleResiduesMod (H : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter fun x => ∀ h ∈ H, ¬ q ∣ (x + h)

/-- Helper: for `x < q` and `q > 0`, `q ∣ x + h ↔ x = (q - h % q) % q`. -/
theorem dvd_add_iff_eq_neg_mod {q x h : ℕ} (hq : 0 < q) (hx : x < q) :
    q ∣ (x + h) ↔ x = (q - h % q) % q := by
  have hhm : h % q < q := Nat.mod_lt h hq
  constructor
  · intro hdvd
    have h0 : (x + h) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    by_cases hr : h % q = 0
    · have : x % q = 0 := by
        have := Nat.add_mod x h q
        rw [h0, hr, add_zero, Nat.mod_mod] at this
        exact this.symm
      have hx0 : x = 0 := by rwa [Nat.mod_eq_of_lt hx] at this
      simp [hx0, hr]
    · have hr_pos : 0 < h % q := Nat.pos_of_ne_zero hr
      have hsub_lt : q - h % q < q := Nat.sub_lt hq hr_pos
      rw [Nat.mod_eq_of_lt hsub_lt]
      have hadd := Nat.add_mod x h q
      rw [h0, Nat.mod_eq_of_lt hx] at hadd
      have hsum_mod : (x + h % q) % q = 0 := hadd.symm
      have hlt2q : x + h % q < 2 * q := by linarith
      have hpos : 0 < x + h % q := lt_of_lt_of_le hr_pos (Nat.le_add_left (h % q) x)
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum_mod
      have hk1 : k = 1 := by
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
          rw [hk0, mul_zero] at hk
          linarith
        have hklt2 : k < 2 := by
          by_contra hge2
          have : 2 ≤ k := Nat.le_of_not_lt hge2
          nlinarith
        exact le_antisymm (Nat.le_of_lt_succ hklt2) hkpos
      rw [hk1, mul_one] at hk
      exact Nat.eq_sub_of_add_eq hk
  · intro heq
    subst heq
    by_cases hr : h % q = 0
    · simp only [hr, Nat.sub_zero, Nat.mod_self, zero_add]
      exact Nat.dvd_of_mod_eq_zero hr
    · have hsub_lt : q - h % q < q := Nat.sub_lt hq (Nat.pos_of_ne_zero hr)
      rw [Nat.mod_eq_of_lt hsub_lt]
      refine Nat.dvd_of_mod_eq_zero ?_
      rw [Nat.add_mod, Nat.mod_eq_of_lt hsub_lt]
      have : q - h % q + h % q = q := Nat.sub_add_cancel (le_of_lt hhm)
      rw [this, Nat.mod_self]

/-- Exact local admissible cardinality `|admissibleResiduesMod H q| = q - |forbiddenResiduesMod H q|`. -/
theorem card_admissibleResiduesMod (H : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    (admissibleResiduesMod H q).card = q - (forbiddenResiduesMod H q).card := by
  have hforb_sub : forbiddenResiduesMod H q ⊆ Finset.range q := by
    intro r hr
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have heq : admissibleResiduesMod H q = Finset.range q \ forbiddenResiduesMod H q := by
    ext x
    simp only [admissibleResiduesMod, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range,
      forbiddenResiduesMod, Finset.mem_image]
    constructor
    · intro ⟨hx, hall⟩
      refine ⟨hx, ?_⟩
      rintro ⟨h, hhH, heq⟩
      exact hall h hhH ((dvd_add_iff_eq_neg_mod hq hx).mpr heq.symm)
    · intro ⟨hx, hnot⟩
      refine ⟨hx, fun h hhH hdvd => ?_⟩
      exact hnot ⟨h, hhH, ((dvd_add_iff_eq_neg_mod hq hx).mp hdvd).symm⟩
  rw [heq, Finset.card_sdiff_of_subset hforb_sub, Finset.card_range]

/-- Admissible constellation residues modulo `W = ∏ q ∈ Q, q` over prime alphabet `Q`. -/
def admissibleConstellationMod (H Q : Finset ℕ) : Finset ℕ :=
  (Finset.range (∏ q ∈ Q, q)).filter fun x => ∀ q ∈ Q, ∀ h ∈ H, ¬ q ∣ (x + h)

/-- **`F0323` Exact General Finite Prime-Constellation CRT Capacity:**
    For ANY finite constellation `H : Finset ℕ` and ANY finite set of primes `Q`:
    `|(admissibleConstellationMod H Q)| = ∏ q ∈ Q, (q - (forbiddenResiduesMod H q).card)`!
    Unifies Twin (`H = {0, 2}`, `q - 2`), Polignac (`H = {0, 2h}`), and general prime `k`-tuples. -/
theorem f0323_general_admissible_ktuple_crt_capacity (H Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) :
    (admissibleConstellationMod H Q).card =
      ∏ q ∈ Q, (q - (forbiddenResiduesMod H q).card) := by
  induction Q using Finset.induction_on with
  | empty =>
    simp [admissibleConstellationMod]
  | @insert p S hpS ih =>
    have hp_pr : p.Prime := hQ p (Finset.mem_insert_self p S)
    have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    set W := ∏ q ∈ S, q
    have hW_pos : 0 < W := Finset.prod_pos fun q hq => (hS_pr q hq).pos
    have hcop : Nat.Coprime p W := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes hp_pr (hS_pr q hq)).mpr (fun heq => hpS (heq ▸ hq))
    -- Construct exact CRT bijection between `admissibleConstellationMod H (insert p S)` and
    -- `admissibleResiduesMod H p ×ˢ admissibleConstellationMod H S` via `x ↦ (x % p, x % W)`!
    have hbij : (admissibleConstellationMod H (insert p S)).card =
        (admissibleResiduesMod H p ×ˢ admissibleConstellationMod H S).card := by
      refine Finset.card_bij (fun x _ => (x % p, x % W)) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxR, hall⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hp_pr.pos), fun h hhH hd => ?_⟩
          apply hall p (Finset.mem_insert_self p S) h hhH
          have hmod0 : (x + h) % p = 0 := by
            have h1 : (x % p + h) % p = 0 := Nat.mod_eq_zero_of_dvd hd
            rw [Nat.add_mod, ← Nat.mod_mod x p, ← Nat.add_mod]
            exact h1
          exact Nat.dvd_of_mod_eq_zero hmod0
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hW_pos), fun q hq h hhH hd => ?_⟩
          apply hall q (Finset.mem_insert_of_mem hq) h hhH
          have hqW : q ∣ W := Finset.dvd_prod_of_mem _ hq
          have hmod_eq : (x % W) % q = x % q := Nat.mod_mod_of_dvd x hqW
          have hmod0 : (x + h) % q = 0 := by
            rw [Nat.add_mod, ← hmod_eq, ← Nat.add_mod (x % W) h q]
            exact Nat.mod_eq_zero_of_dvd hd
          exact Nat.dvd_of_mod_eq_zero hmod0
      · intro x₁ hx₁ x₂ hx₂ heq
        have hlt1 : x₁ < p * W := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1
          rwa [Finset.prod_insert hpS] at this
        have hlt2 : x₂ < p * W := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1
          rwa [Finset.prod_insert hpS] at this
        have hp_eq : x₁ % p = x₂ % p := (Prod.mk.inj heq).1
        have hW_eq : x₁ % W = x₂ % W := (Prod.mk.inj heq).2
        have hcrt : x₁ ≡ x₂ [MOD p * W] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_eq, hW_eq⟩
        change x₁ % (p * W) = x₂ % (p * W) at hcrt
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hcrt
      · intro ab hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨haR, ha_ok⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbR, hb_ok⟩ := Finset.mem_filter.mp hb
        set z := (Nat.chineseRemainder hcop ab.1 ab.2).val
        have hz_p : z ≡ ab.1 [MOD p] := (Nat.chineseRemainder hcop ab.1 ab.2).property.1
        have hz_W : z ≡ ab.2 [MOD W] := (Nat.chineseRemainder hcop ab.1 ab.2).property.2
        set x := z % (p * W)
        have hxp : x % p = ab.1 := by
          calc x % p = z % p := Nat.mod_mod_of_dvd z (dvd_mul_right p W)
            _ = ab.1 % p := hz_p
            _ = ab.1 := Nat.mod_eq_of_lt (Finset.mem_range.mp haR)
        have hxW : x % W = ab.2 := by
          calc x % W = z % W := Nat.mod_mod_of_dvd z (dvd_mul_left W p)
            _ = ab.2 % W := hz_W
            _ = ab.2 := Nat.mod_eq_of_lt (Finset.mem_range.mp hbR)
        refine ⟨x, ?_, Prod.ext hxp hxW⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun q hq h hhH hd => ?_⟩
        · rw [Finset.prod_insert hpS]
          exact Nat.mod_lt z (Nat.mul_pos hp_pr.pos hW_pos)
        · rcases Finset.mem_insert.mp hq with rfl | hqS
          · apply ha_ok h hhH
            refine Nat.dvd_of_mod_eq_zero ?_
            rw [← hxp, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            exact Nat.mod_eq_zero_of_dvd hd
          · apply hb_ok q hqS h hhH
            refine Nat.dvd_of_mod_eq_zero ?_
            have hqW : q ∣ W := Finset.dvd_prod_of_mem _ hqS
            rw [← hxW, Nat.add_mod, Nat.mod_mod_of_dvd x hqW, ← Nat.add_mod]
            exact Nat.mod_eq_zero_of_dvd hd
    rw [hbij, Finset.card_product, card_admissibleResiduesMod H hp_pr.pos, ih hS_pr,
        Finset.prod_insert hpS]

-- ============================================================================
-- Section 4: `G2.2` Fixed-Radius Secant Moment Conservation & Twin-Flicker Split
-- ============================================================================

/-- Fixed-radius primorial secant value `C_t(M, P, r) = (M + t * P)^2 - r^2` in `ℤ`. -/
def secantProductZ (M P r t : ℤ) : ℤ :=
  (M + t * P) ^ 2 - r ^ 2

/-- **`G2.2` Fixed-Radius Secant Step (`r`-Independent!) & Constant Second Difference `2 * P^2`:**
    Applies directly at `r = 1` for Twin Primes `(6k + t*P)^2 - 1` and at arbitrary radius `r`. -/
theorem g22_secant_step_and_second_difference (M P r t : ℤ) :
    secantProductZ M P r (t + 1) - secantProductZ M P r t = P * (2 * (M + t * P)) + P ^ 2 ∧
    (secantProductZ M P r (t + 2) - secantProductZ M P r (t + 1)) -
      (secantProductZ M P r (t + 1) - secantProductZ M P r t) = 2 * P ^ 2 := by
  unfold secantProductZ
  constructor <;> ring

/-- **`G2.2` Exact Integer Product-Moment Conservation (`J_{t+1}`):**
    Under `W_{t+1} = (W_t \ D_t) ⊔ B_t ⊔ N_t` (with `D_t ⊆ W_t` deaths, `B_t` births, `N_t` entrants),
    since `δ_t = P * (2*(M + t*P)) + P^2` is independent of `r`:
    `J_{t+1} = J_t + δ_t * |W_t| + ∑_{B_t} C_{t+1} - ∑_{D_t} C_{t+1} + ∑_{N_t} C_{t+1}`! -/
theorem g22_product_moment_conservation (M P t : ℤ) (W_t D_t B_t N_t : Finset ℤ)
    (hD_sub : D_t ⊆ W_t)
    (hdisj_WB : Disjoint (W_t \ D_t) B_t)
    (hdisj_WBN : Disjoint ((W_t \ D_t) ∪ B_t) N_t) :
    let delta_t := P * (2 * (M + t * P)) + P ^ 2
    let W_next := ((W_t \ D_t) ∪ B_t) ∪ N_t
    let J_t := ∑ r ∈ W_t, secantProductZ M P r t
    let J_next := ∑ r ∈ W_next, secantProductZ M P r (t + 1)
    J_next = J_t + delta_t * (W_t.card : ℤ) +
      (∑ r ∈ B_t, secantProductZ M P r (t + 1)) -
      (∑ r ∈ D_t, secantProductZ M P r (t + 1)) +
      (∑ r ∈ N_t, secantProductZ M P r (t + 1)) := by
  dsimp only
  rw [Finset.sum_union hdisj_WBN, Finset.sum_union hdisj_WB]
  have hW_split : (∑ r ∈ W_t \ D_t, secantProductZ M P r (t + 1)) +
      (∑ r ∈ D_t, secantProductZ M P r (t + 1)) = ∑ r ∈ W_t, secantProductZ M P r (t + 1) :=
    Finset.sum_sdiff hD_sub
  have hW_adv : ∑ r ∈ W_t, secantProductZ M P r (t + 1) =
      (∑ r ∈ W_t, secantProductZ M P r t) + (P * (2 * (M + t * P)) + P ^ 2) * (W_t.card : ℤ) := by
    have hpt : ∀ r ∈ W_t, secantProductZ M P r (t + 1) =
        secantProductZ M P r t + (P * (2 * (M + t * P)) + P ^ 2) := by
      intro r _
      have hs := (g22_secant_step_and_second_difference M P r t).1
      linarith
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- **Twin-Flicker Cofactor Discrepancy Split (`5UP_TwinFlicker_CofactorSpace` §§18–19) &
    Exact `T2` Stage Signed-Discrepancy Recurrence:**
    1. `G_q = 2*S_q - q*R_q = (2*S_q - q*C_q*D) - q*(R_q - C_q*D)`.
    2. With `Δ_old = Q_old * S_before - L * A_old`, `Q_new = q * Q_old`, `A_new = (q - 2) * A_old`,
       `S_after = S_before - removed`:
       `Q_new * S_after - L * A_new = (q - 2) * Δ_old + Q_old * (2 * S_before - q * removed)`! -/
theorem twin_flicker_cofactor_split_and_t2_recurrence
    (q Q_old A_old L S_before removed C_q D : ℤ) :
    (2 * S_before - q * removed = (2 * S_before - q * C_q * D) - q * (removed - C_q * D)) ∧
    ((q * Q_old) * (S_before - removed) - L * ((q - 2) * A_old) =
      (q - 2) * (Q_old * S_before - L * A_old) + Q_old * (2 * S_before - q * removed)) := by
  constructor <;> ring


end ExactFlickerTheorem.TwinPrimes.Research.TwinPincerAndCatalanProjectionArchiveImport
