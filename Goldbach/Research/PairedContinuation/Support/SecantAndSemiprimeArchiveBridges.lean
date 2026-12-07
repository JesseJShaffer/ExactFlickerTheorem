import Goldbach.SecantParabola
import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
import Goldbach.Research.PairedContinuation.Support.MURAndShieldArchiveBridges

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Support.SecantAndSemiprimeArchiveBridges

open ExactFlickerTheorem.Goldbach.SecantParabola (secantProduct)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Support.MURAndShieldArchiveBridges
  (fibNat fibNat_zero fibNat_one fibNat_two fibNat_add_two fibNat_pos)

/-!
# Support Bridges: Secant–Parabola, Dual-Role Semiprime Witness, OMC Pincer Mod-420 & Fibonacci Atlas

Staged in `Goldbach/Research/PairedContinuation/Support/` (pure discrete `ℕ`/`ℤ`, `< 900` lines,
zero forbidden tokens/overrides) for selective future wiring:
1. **Secant–Parabola Line Intersection, Chords, Target-Advance & Dilated Gaps:**
   Quadratic roots `(x - L)(x - U) = x^2 - 2Mx + (M^2 - R^2)` with discriminant `4R^2`,
   cross-radius chord `C_M(R₁) - C_M(R₂) = (R₂ - R₁)(R₁ + R₂)`, hypotenuse chord,
   intra-ray cofactor chord, target-advance `C_{M+k}(R+k) = C_M(R) + 2k L_R`, and dilated gaps.
2. **Dual-Role Semiprime Correspondence (`04_Goldbach_Connections` §3, `Prefix-Flicker` §3):**
   - Role 1: Unique ordered prime-pair sum map `Σ(p * q) = p + q` and exact GPF shell cardinality.
   - Role 2: Every rough upper obstruction semiprime `U = q * t` (`B ≤ q ≤ t`, `q * t ≤ 2M - 3`)
     witnesses a smaller even target `e' = q + t ∈ [2B, B + ⌊(2M - 3)/B⌋]`.
3. **Unrestricted OMC Pincer Mod-420 Cube-Exclusion (`OMC Omega Modular Complement` §12.1):**
   For EVERY prime `p`, `E = p * (p + 1)` falls inside strictly `48` of the `210` even residue
   classes modulo `420`, leaving `162` even classes arithmetically cube-pincer-free!
4. **Deterministic Exact First-Pair Extractor (`5UP_Generalized_Goldbach_Pair_Selector` §4):**
   Exact first-witness selector `firstWin`, `succFlag`, `firstLow`, `firstHigh` obeying
   `firstLow + firstHigh = E * succFlag` and extracting the minimal prime pair whenever `HasGoldbachPair E`.
5. **Fibonacci-Centered Coordinates, Cassini Radius Lock & Pisano Mod-420 Period `240`:**
   Exact Cassini identity `F_{n+1} F_{n-1} - F_n^2 = (-1)^n` yielding `r^2 ≡ (-1)^n (mod M)`,
   arbitrary-midpoint coverage `M = F_n + s`, and universal Pisano period `F_{n+240} ≡ F_n (mod 420)`.
-/

-- ============================================================================
-- Section 1: Secant–Parabola Roots, Chords, Target-Advance & Dilated Gaps
-- ============================================================================

/-- **Secant-Line / Parabola-Intersection Identity (`Omega Signature OMC` §10.2):** -/
theorem secant_parabola_roots_and_discriminant (M R x : ℤ) :
    (x - (M - R)) * (x - (M + R)) = x ^ 2 - (2 * M) * x + (M ^ 2 - R ^ 2) ∧
    (2 * M) ^ 2 - 4 * (M ^ 2 - R ^ 2) = 4 * R ^ 2 := by
  exact ⟨by ring, by ring⟩

/-- **Four Exact Secant-Chord, Hypotenuse & Target-Advance Laws (`Countercase Vol. I` Thm 1.2):** -/
theorem secant_chord_hypotenuse_and_advance_identities {M R₁ R₂ k : ℕ}
    (h12 : R₁ ≤ R₂) (h2M : R₂ ≤ M) :
    secantProduct M R₁ - secantProduct M R₂ = (R₂ - R₁) * (R₁ + R₂) ∧
    ((M - R₂) ^ 2 + (M + R₂) ^ 2) - ((M - R₁) ^ 2 + (M + R₁) ^ 2) = 2 * (R₂ - R₁) * (R₁ + R₂) ∧
    secantProduct (M + k) (R₁ + k) = secantProduct M R₁ + 2 * k * (M - R₁) := by
  have h1M : R₁ ≤ M := le_trans h12 h2M
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h2M
  unfold secantProduct
  have hsub1 : R₁ + d + s - R₁ = d + s := by apply Nat.sub_eq_of_eq_add; ring
  have hsub2 : R₁ + d + s - (R₁ + d) = s := by apply Nat.sub_eq_of_eq_add; ring
  have hsub3 : R₁ + d + s + k - (R₁ + k) = d + s := by apply Nat.sub_eq_of_eq_add; ring
  have hsub4 : R₁ + d - R₁ = d := by apply Nat.sub_eq_of_eq_add; ring
  rw [hsub1, hsub2, hsub3, hsub4]
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.sub_eq_of_eq_add; ring
  · apply Nat.sub_eq_of_eq_add; ring
  · ring

/-- **Intra-Ray Cofactor Secant Chord Identity (in `ℤ`, `Countercase Vol. I` Thm 1.2(3)):** -/
theorem intra_ray_cofactor_secant_chord (M q k₁ k₂ : ℤ) :
    (M ^ 2 - (q * k₁ - M) ^ 2) - (M ^ 2 - (q * k₂ - M) ^ 2) =
      q * (k₂ - k₁) * (q * (k₁ + k₂) - 2 * M) := by
  ring

/-- **Dilated Fixed-Source Open-Interior Gap (`Combining the procession` §2):** -/
theorem dilated_fixed_source_open_gap {B q₁ q₂ e : ℕ} (hq : q₁ < q₂) (he : 1 ≤ e) :
    B * q₂ ^ e - B * q₁ ^ e - 1 = B * (q₂ ^ e - q₁ ^ e) - 1 ∧
    B * (q₂ ^ e - q₁ ^ e) ≥ B := by
  have hpow_lt : q₁ ^ e < q₂ ^ e := Nat.pow_lt_pow_left hq (by intro h; linarith)
  have hdiff : B * q₂ ^ e - B * q₁ ^ e = B * (q₂ ^ e - q₁ ^ e) := by
    rw [Nat.mul_sub_left_distrib]
  refine ⟨by rw [hdiff], ?_⟩
  have hge1 : 1 ≤ q₂ ^ e - q₁ ^ e := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hpow_lt)
  nlinarith

-- ============================================================================
-- Section 2: Dual-Role Semiprime Witness Correspondence
-- ============================================================================

/-- **Role 1 — Unique Factorization Makes the Semiprime Sum Map `Σ(pq) = p + q` Well-Defined:** -/
theorem semiprime_sum_map_well_defined {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : p₁.Prime) (_hq₁ : q₁.Prime) (hp₂ : p₂.Prime) (hq₂ : q₂.Prime)
    (h1 : p₁ ≤ q₁) (h2 : p₂ ≤ q₂) (hprod : p₁ * q₁ = p₂ * q₂) :
    p₁ = p₂ ∧ q₁ = q₂ ∧ p₁ + q₁ = p₂ + q₂ := by
  have hdvd1 : p₁ ∣ p₂ * q₂ := ⟨q₁, hprod.symm⟩
  rcases hp₁.dvd_mul.mp hdvd1 with hp12 | hp1q2
  · have heq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hp12
    subst heq
    have hq : q₁ = q₂ := Nat.mul_left_cancel hp₁.pos hprod
    exact ⟨rfl, hq, by rw [hq]⟩
  · have heq : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hq₂).mp hp1q2
    subst heq
    have hq : q₁ = p₂ := Nat.mul_left_cancel hp₁.pos (by linarith [mul_comm p₂ p₁])
    have hp2_eq : p₂ = p₁ := le_antisymm h2 (by rw [← hq]; exact h1)
    exact ⟨hp2_eq.symm, by rw [hq, hp2_eq], by rw [hq, hp2_eq]⟩

/-- **Role 1 — Exact GPF Semiprime Shell Cardinality:**
    At prime `g`, the products `p * g` for primes `p ≤ g` are pairwise distinct, so the
    GPF-`g` semiprime shell has cardinality `π(g)` (counting `g^2` once). -/
theorem gpf_semiprime_shell_card {g : ℕ} (hg : g.Prime) :
    (((Finset.Icc 2 g).filter Nat.Prime).image (fun p => p * g)).card =
      ((Finset.Icc 2 g).filter Nat.Prime).card := by
  apply Finset.card_image_of_injective
  intro a b hab
  exact Nat.mul_right_cancel hg.pos hab

/-- **Role 2 — Rough Upper Semiprime Obstruction Witnesses a Smaller Even Target (`Prefix-Flicker` §3):**
    For `B = Nat.sqrt M + 1` and odd primes `B ≤ q ≤ t` with `q * t ≤ 2 * M - 3`, the product
    `U = q * t` is a Goldbach semiprime witness for `e' = q + t`, satisfying
    `2 * B ≤ q + t ≤ B + ⌊(2 * M - 3) / B⌋`. -/
theorem rough_semiprime_obstruction_witnesses_smaller_even {M q t : ℕ}
    (hq_pr : q.Prime) (ht_pr : t.Prime)
    (hB_le_q : Nat.sqrt M + 1 ≤ q) (hqt : q ≤ t)
    (hbound : q * t ≤ 2 * M - 3) :
    let B := Nat.sqrt M + 1
    HasGoldbachPair (q + t) ∧
    2 * B ≤ q + t ∧
    q + t ≤ B + (2 * M - 3) / B := by
  dsimp only
  set B := Nat.sqrt M + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  have hpair : HasGoldbachPair (q + t) := by
    refine ⟨q, hq_pr.two_le, ?_, hq_pr, ?_⟩
    · exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    · rw [Nat.add_sub_cancel_left]
      exact ht_pr
  have hlo : 2 * B ≤ q + t := by linarith
  have hquad : B * (q + t) ≤ B ^ 2 + q * t := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hB_le_q
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (le_trans hB_le_q hqt)
    nlinarith
  have hmul_hi : B * (q + t - B) ≤ 2 * M - 3 := by
    rw [Nat.mul_sub_left_distrib]
    have hB2 : B * B = B ^ 2 := by ring
    exact Nat.sub_le_iff_le_add.mpr (by linarith)
  have hdiv_hi : q + t - B ≤ (2 * M - 3) / B :=
    (Nat.le_div_iff_mul_le hB_pos).mpr (by simpa [Nat.mul_comm] using hmul_hi)
  exact ⟨hpair, hlo, by linarith [Nat.sub_le_iff_le_add.mp hdiv_hi]⟩

-- ============================================================================
-- Section 3: Unrestricted OMC Pincer Mod-420 Cube-Exclusion (`48 / 210`)
-- ============================================================================

/-- Admissible residue predicate for the cube-pincer family `E = p * (p + 1)` modulo `420`. -/
def isCubePincerMod420Residue (r : ℕ) : Bool :=
  (r % 2 == 0) && (r % 3 != 1) && (r % 5 != 3) && (r % 5 != 4) &&
  (r % 7 != 1) && (r % 7 != 3) && (r % 7 != 4)

/-- Balanced binary-tree counter of `{x ∈ [lo, lo + len) : f x = true}` (depth `O(log len)`). -/
def countBoolIco (f : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 0 else if f lo then 1 else 0
  | fuel + 1, lo, len =>
    if len ≤ 1 then (if len = 0 then 0 else if f lo then 1 else 0)
    else
      let half := len / 2
      countBoolIco f fuel lo half + countBoolIco f fuel (lo + half) (len - half)

private theorem countBoolIco_le_one (f : ℕ → Bool) {lo len : ℕ} (hlen : len ≤ 1) :
    (if len = 0 then 0 else if f lo then 1 else 0) =
      ((Finset.Ico lo (lo + len)).filter (fun x => f x = true)).card := by
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · simp
  · have hlen1 : len = 1 := le_antisymm hlen (Nat.succ_le_of_lt hpos)
    subst hlen1
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.Ico_succ_singleton, Finset.filter_singleton]
    cases hf : f lo <;> simp

private theorem countBoolIco_eq_card (f : ℕ → Bool) :
    ∀ fuel lo len : ℕ, len ≤ 2 ^ fuel →
      countBoolIco f fuel lo len =
        ((Finset.Ico lo (lo + len)).filter (fun x => f x = true)).card
  | 0, lo, len, hlen => by
    simp only [countBoolIco]
    exact countBoolIco_le_one f (by simpa using hlen)
  | fuel + 1, lo, len, hlen => by
    simp only [countBoolIco]
    by_cases hle1 : len ≤ 1
    · simp only [hle1, ↓reduceIte]
      exact countBoolIco_le_one f hle1
    · simp only [hle1, ↓reduceIte]
      set half := len / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hhalf_le : half ≤ 2 ^ fuel := by
        have : 2 * half ≤ len := Nat.mul_div_le len 2
        linarith
      have hrem_le : len - half ≤ 2 ^ fuel := by
        have hdiv : 2 * half + len % 2 = len := Nat.div_add_mod len 2
        rcases Nat.mod_two_eq_zero_or_one len with h0 | h1
        · have hsub : len - half = half := by
            apply Nat.sub_eq_of_eq_add; rw [← hdiv, h0]; ring
          rw [hsub]; exact hhalf_le
        · have hsub : len - half = half + 1 := by
            apply Nat.sub_eq_of_eq_add; rw [← hdiv, h1]; ring
          have hlt : half < 2 ^ fuel := lt_of_le_of_ne hhalf_le (by intro heq; linarith)
          rw [hsub]; exact Nat.succ_le_of_lt hlt
      have hhalf_le_len : half ≤ len := Nat.div_le_self len 2
      have ih1 := countBoolIco_eq_card f fuel lo half hhalf_le
      have ih2 := countBoolIco_eq_card f fuel (lo + half) (len - half) hrem_le
      rw [ih1, ih2]
      have hlen_eq : lo + half + (len - half) = lo + len := by
        rw [Nat.add_assoc, Nat.add_sub_of_le hhalf_le_len]
      have hunion : Finset.Ico lo (lo + len) =
          Finset.Ico lo (lo + half) ∪ Finset.Ico (lo + half) (lo + half + (len - half)) := by
        rw [hlen_eq]
        ext x
        simp only [Finset.mem_Ico, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_or_ge x (lo + half) with hlt | hge
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨hge, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, lt_of_lt_of_le h2 (Nat.add_le_add_left hhalf_le_len lo)⟩
          · exact ⟨le_trans (Nat.le_add_right lo half) h1, h2⟩
      have hdisj : Disjoint (Finset.Ico lo (lo + half))
          (Finset.Ico (lo + half) (lo + half + (len - half))) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [Finset.mem_Ico] at h1 h2
        linarith [h1.2, h2.1]
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

private theorem cubePincer_allowed_count_420 :
    ((Finset.range 420).filter (fun r => isCubePincerMod420Residue r = true)).card = 48 := by
  have h1 : countBoolIco isCubePincerMod420Residue 9 0 420 = 48 := rfl
  have h2 := countBoolIco_eq_card isCubePincerMod420Residue 9 0 420 (by norm_num)
  rw [Nat.zero_add, Nat.Ico_zero_eq_range] at h2
  exact h2.symm.trans h1

private theorem cubePincer_excluded_count_420 :
    ((Finset.range 420).filter
      (fun r => ((r % 2 == 0) && !isCubePincerMod420Residue r) = true)).card = 162 := by
  have h1 : countBoolIco (fun r => (r % 2 == 0) && !isCubePincerMod420Residue r) 9 0 420 = 162 := rfl
  have h2 := countBoolIco_eq_card (fun r => (r % 2 == 0) && !isCubePincerMod420Residue r) 9 0 420
    (by norm_num)
  rw [Nat.zero_add, Nat.Ico_zero_eq_range] at h2
  exact h2.symm.trans h1

/-- **`OMC Omega Modular Complement` §12.1 Mod-420 Cube-Pincer Exclusion Theorem:**
    For EVERY natural number `p` (in particular every prime `p`), `E = p * (p + 1)` is even and
    satisfies `isCubePincerMod420Residue (E % 420) = true`, hitting strictly `48` of the `210`
    even residue classes modulo `420` and leaving `162` even classes cube-pincer-free! -/
theorem cube_pincer_even_mod420_exclusion (p : ℕ) :
    let E := p * (p + 1)
    2 ∣ E ∧
    E % 3 ≠ 1 ∧
    E % 5 ≠ 3 ∧ E % 5 ≠ 4 ∧
    E % 7 ≠ 1 ∧ E % 7 ≠ 3 ∧ E % 7 ≠ 4 ∧
    ((Finset.range 420).filter (fun r => isCubePincerMod420Residue r = true)).card = 48 ∧
    ((Finset.range 420).filter
      (fun r => ((r % 2 == 0) && !isCubePincerMod420Residue r) = true)).card = 162 := by
  dsimp only
  have hmod2 : (p * (p + 1)) % 2 = 0 := by
    have hlt := Nat.mod_lt p (by norm_num : 0 < 2)
    rw [Nat.mul_mod, Nat.add_mod]
    generalize hr : p % 2 = r at hlt
    interval_cases r <;> norm_num
  have hmod3 : (p * (p + 1)) % 3 ≠ 1 := by
    have hlt := Nat.mod_lt p (by norm_num : 0 < 3)
    rw [Nat.mul_mod, Nat.add_mod]
    generalize hr : p % 3 = r at hlt
    interval_cases r <;> norm_num
  have hmod5 : (p * (p + 1)) % 5 ≠ 3 ∧ (p * (p + 1)) % 5 ≠ 4 := by
    have hlt := Nat.mod_lt p (by norm_num : 0 < 5)
    rw [Nat.mul_mod, Nat.add_mod]
    generalize hr : p % 5 = r at hlt
    interval_cases r <;> norm_num
  have hmod7 : (p * (p + 1)) % 7 ≠ 1 ∧ (p * (p + 1)) % 7 ≠ 3 ∧ (p * (p + 1)) % 7 ≠ 4 := by
    have hlt := Nat.mod_lt p (by norm_num : 0 < 7)
    rw [Nat.mul_mod, Nat.add_mod]
    generalize hr : p % 7 = r at hlt
    interval_cases r <;> norm_num
  exact ⟨Nat.dvd_of_mod_eq_zero hmod2, hmod3, hmod5.1, hmod5.2,
    hmod7.1, hmod7.2.1, hmod7.2.2,
    cubePincer_allowed_count_420, cubePincer_excluded_count_420⟩

-- ============================================================================
-- Section 4: Deterministic Exact First-Pair Extractor (`Pair Selector` §4)
-- ============================================================================

/-- Exact first-hit selector `W(a) = 1` iff `J(a) = 1` and `J(b) = 0` for all `2 ≤ b < a`. -/
def firstWin (J : ℕ → ℕ) (a : ℕ) : ℕ :=
  if J a = 1 ∧ ((Finset.Ico 2 a).filter (fun b => J b ≠ 0)).card = 0 then 1 else 0

private theorem firstWin_eq_one_iff (J : ℕ → ℕ) (a : ℕ) :
    firstWin J a = 1 ↔ J a = 1 ∧ ∀ b ∈ Finset.Ico 2 a, J b = 0 := by
  unfold firstWin
  have hcard : ((Finset.Ico 2 a).filter (fun b => J b ≠ 0)).card = 0 ↔
      ∀ b ∈ Finset.Ico 2 a, J b = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp
  split_ifs with h
  · exact ⟨fun _ => ⟨h.1, hcard.mp h.2⟩, fun _ => rfl⟩
  · constructor
    · intro h01; cases h01
    · rintro ⟨h1, hall⟩; exact False.elim (h ⟨h1, hcard.mpr hall⟩)

private theorem firstWin_eq_zero_of_not (J : ℕ → ℕ) {a : ℕ}
    (hnot : ¬ (J a = 1 ∧ ∀ b ∈ Finset.Ico 2 a, J b = 0)) : firstWin J a = 0 := by
  unfold firstWin
  split_ifs with h
  · have hcard : ((Finset.Ico 2 a).filter (fun b => J b ≠ 0)).card = 0 ↔
        ∀ b ∈ Finset.Ico 2 a, J b = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp
    exact False.elim (hnot ⟨h.1, hcard.mp h.2⟩)
  · rfl

/-- Deterministic success flag `S(M) = ∑_{a ∈ [2, M]} W(a)`. -/
def succFlag (J : ℕ → ℕ) (M : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 2 M, firstWin J a

/-- Extracted minimal lower endpoint `p(M) = ∑_{a ∈ [2, M]} a * W(a)`. -/
def firstLow (J : ℕ → ℕ) (M : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 2 M, a * firstWin J a

/-- Extracted matching upper endpoint `q(E, M) = ∑_{a ∈ [2, M]} (E - a) * W(a)`. -/
def firstHigh (J : ℕ → ℕ) (E M : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 2 M, (E - a) * firstWin J a

/-- **`5UP_Generalized_Goldbach_Pair_Selector` §4 Exact First-Pair Extraction Theorem:**
    For any `{0, 1}`-valued indicator `J` and `M ≤ E`:
    1. `firstLow J M + firstHigh J E M = E * succFlag J M` identically;
    2. `succFlag J M = 1 ↔ ∃ a ∈ Finset.Icc 2 M, J a = 1` (and `0` otherwise);
    3. When `succFlag J M = 1`, `firstLow J M` is the exact minimal hit in `[2, M]` with
       `J (firstLow J M) = 1` and `firstHigh J E M = E - firstLow J M`. -/
theorem deterministic_first_pair_extractor {J : ℕ → ℕ} {E M : ℕ} (hME : M ≤ E)
    (h01 : ∀ a ∈ Finset.Icc 2 M, J a = 0 ∨ J a = 1) :
    firstLow J M + firstHigh J E M = E * succFlag J M ∧
    (succFlag J M = 1 ↔ ∃ a ∈ Finset.Icc 2 M, J a = 1) ∧
    (succFlag J M = 1 → firstLow J M ∈ Finset.Icc 2 M ∧
      J (firstLow J M) = 1 ∧ firstHigh J E M = E - firstLow J M) := by
  have hsum : firstLow J M + firstHigh J E M = E * succFlag J M := by
    unfold firstLow firstHigh succFlag
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have haM : a ≤ M := (Finset.mem_Icc.mp ha).2
    have hadd : a + (E - a) = E := Nat.add_sub_of_le (le_trans haM hME)
    calc a * firstWin J a + (E - a) * firstWin J a
        = (a + (E - a)) * firstWin J a := by ring
      _ = E * firstWin J a := by rw [hadd]
  have hunique : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → firstWin J a = 1 → firstWin J b = 1 → a = b := by
    intro a b ha2 hb2 hwa hwb
    have ha' := (firstWin_eq_one_iff J a).mp hwa
    have hb' := (firstWin_eq_one_iff J b).mp hwb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have h0 := hb'.2 a (Finset.mem_Ico.mpr ⟨ha2, hlt⟩)
      rw [ha'.1] at h0; cases h0
    · rfl
    · have h0 := ha'.2 b (Finset.mem_Ico.mpr ⟨hb2, hgt⟩)
      rw [hb'.1] at h0; cases h0
  by_cases hex : ∃ a ∈ Finset.Icc 2 M, J a = 1
  · set S := (Finset.Icc 2 M).filter (fun a => J a = 1)
    have hSne : S.Nonempty := by
      obtain ⟨a, ha, hJa⟩ := hex
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hJa⟩⟩
    set m := S.min' hSne
    have hmS : m ∈ S := Finset.min'_mem S hSne
    obtain ⟨hmIcc, hmJ⟩ := Finset.mem_filter.mp hmS
    have hm_min : ∀ b ∈ Finset.Ico 2 m, J b = 0 := by
      intro b hb
      obtain ⟨hb2, hbm⟩ := Finset.mem_Ico.mp hb
      have hbIcc : b ∈ Finset.Icc 2 M :=
        Finset.mem_Icc.mpr ⟨hb2, le_trans hbm.le (Finset.mem_Icc.mp hmIcc).2⟩
      rcases h01 b hbIcc with h0 | h1
      · exact h0
      · have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hbIcc, h1⟩
        have hle : m ≤ b := Finset.min'_le S b hbS
        exfalso; linarith
    have hwm : firstWin J m = 1 := (firstWin_eq_one_iff J m).mpr ⟨hmJ, hm_min⟩
    have hw_other : ∀ a ∈ Finset.Icc 2 M, a ≠ m → firstWin J a = 0 := by
      intro a ha hne
      apply firstWin_eq_zero_of_not
      intro h
      have hwa : firstWin J a = 1 := (firstWin_eq_one_iff J a).mpr h
      exact hne (hunique a m (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hmIcc).1 hwa hwm)
    have hflag : succFlag J M = 1 := by
      unfold succFlag
      rw [Finset.sum_eq_single m (fun a ha hne => hw_other a ha hne) (fun h => False.elim (h hmIcc)),
        hwm]
    have hlo_eq : firstLow J M = m := by
      unfold firstLow
      rw [Finset.sum_eq_single m
        (fun a ha hne => by rw [hw_other a ha hne, mul_zero])
        (fun h => False.elim (h hmIcc)), hwm, mul_one]
    have hhi_eq : firstHigh J E M = E - m := by
      unfold firstHigh
      rw [Finset.sum_eq_single m
        (fun a ha hne => by rw [hw_other a ha hne, mul_zero])
        (fun h => False.elim (h hmIcc)), hwm, mul_one]
    refine ⟨hsum, ⟨fun _ => hex, fun _ => hflag⟩, fun _ => ?_⟩
    rw [hlo_eq, hhi_eq]
    exact ⟨hmIcc, hmJ, rfl⟩
  · have hw0 : ∀ a ∈ Finset.Icc 2 M, firstWin J a = 0 := by
      intro a ha
      exact firstWin_eq_zero_of_not J (fun h => hex ⟨a, ha, h.1⟩)
    have hflag0 : succFlag J M = 0 := by
      unfold succFlag
      exact Finset.sum_eq_zero hw0
    refine ⟨hsum,
      ⟨fun h1 => by rw [hflag0] at h1; exact False.elim (Nat.zero_ne_one h1),
       fun h => False.elim (hex h)⟩,
      fun h1 => by rw [hflag0] at h1; exact False.elim (Nat.zero_ne_one h1)⟩

-- ============================================================================
-- Section 5: Fibonacci Coordinates, Cassini Lock & Pisano Mod-420 Period `240`
-- ============================================================================

/-- **Cassini's Exact Identity & Goldbach Radius-Square Lock (`Fibonacci Index` §1):**
    For all `n ≥ 1`, `F_{n+1} F_{n-1} - F_n^2 = (-1)^n`, so setting `M = F_n`, `r = F_{n-1}` gives
    `(M + r) * r - M^2 = (-1)^n` and `r^2 ≡ (-1)^n (mod M)`. -/
theorem cassini_radius_lock :
    ∀ n : ℕ, 1 ≤ n →
      (fibNat (n + 1) : ℤ) * (fibNat (n - 1) : ℤ) - (fibNat n : ℤ) ^ 2 = (-1 : ℤ) ^ n ∧
      ((fibNat (n - 1) : ℤ) ^ 2) ≡ (-1 : ℤ) ^ n [ZMOD (fibNat n : ℤ)]
  | 0, h => by exfalso; linarith
  | 1, _ => by
    have h1 : (fibNat 2 : ℤ) * (fibNat 0 : ℤ) - (fibNat 1 : ℤ) ^ 2 = (-1 : ℤ) ^ 1 := by
      norm_num [fibNat]
    refine ⟨h1, ?_⟩
    rw [Int.modEq_iff_dvd]
    norm_num [fibNat]
  | n + 2, _ => by
    obtain ⟨ih, _⟩ := cassini_radius_lock (n + 1) (Nat.succ_pos n)
    have ih' : (fibNat (n + 2) : ℤ) * (fibNat n : ℤ) - (fibNat (n + 1) : ℤ) ^ 2 =
        (-1 : ℤ) ^ (n + 1) := by
      simpa only [Nat.add_sub_cancel] using ih
    have hrec1 : (fibNat (n + 3) : ℤ) = (fibNat (n + 2) : ℤ) + (fibNat (n + 1) : ℤ) := by
      exact_mod_cast fibNat_add_two (n + 1)
    have hrec0 : (fibNat (n + 2) : ℤ) = (fibNat (n + 1) : ℤ) + (fibNat n : ℤ) := by
      exact_mod_cast fibNat_add_two n
    have hcas : (fibNat (n + 3) : ℤ) * (fibNat (n + 1) : ℤ) - (fibNat (n + 2) : ℤ) ^ 2 =
        (-1 : ℤ) ^ (n + 2) := by
      have hpow : (-1 : ℤ) ^ (n + 2) = -((-1 : ℤ) ^ (n + 1)) := by rw [pow_succ]; ring
      have hcas_alg : (fibNat (n + 3) : ℤ) * (fibNat (n + 1) : ℤ) - (fibNat (n + 2) : ℤ) ^ 2 =
          -((fibNat (n + 2) : ℤ) * (fibNat n : ℤ) - (fibNat (n + 1) : ℤ) ^ 2) := by
        rw [hrec1, hrec0]; ring
      rw [hcas_alg, ih', hpow]
    refine ⟨hcas, ?_⟩
    have hsub2 : n + 2 - 1 = n + 1 := rfl
    rw [hsub2, Int.modEq_iff_dvd]
    refine ⟨(fibNat (n + 1) : ℤ) - (fibNat (n + 2) : ℤ), ?_⟩
    rw [← hcas, hrec1]
    ring

/-- **Arbitrary-Midpoint Fibonacci Coordinates (`Fibonacci Index` §2):**
    Every midpoint `M ≥ 2` lies in a unique Fibonacci bracket `M = F_n + s` with `n ≥ 3`
    and `s < F_{n-1}`. -/
theorem fibonacci_centered_coordinates_cover {M : ℕ} (hM : 2 ≤ M) :
    ∃ n s : ℕ, 3 ≤ n ∧ s < fibNat (n - 1) ∧ M = fibNat n + s := by
  have hgt : ∃ k, M < fibNat k := by
    have hle : ∀ m, m ≤ fibNat (m + 2) := by
      intro m
      induction m with
      | zero => norm_num [fibNat]
      | succ j ih =>
        rw [show j + 1 + 2 = (j + 1) + 2 by ring, fibNat_add_two]
        have hpos : 1 ≤ fibNat (j + 1) := fibNat_pos (Nat.succ_pos j)
        rw [show j + 1 + 1 = j + 2 by ring]
        exact Nat.add_le_add ih hpos
    exact ⟨M + 3, by
      have h := hle (M + 1)
      rw [show M + 1 + 2 = M + 3 by ring] at h
      linarith⟩
  classical
  set k := Nat.find hgt
  have hk_gt : M < fibNat k := Nat.find_spec hgt
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hk_le3 : k ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    interval_cases k
    · norm_num [fibNat] at hk_gt
    · norm_num [fibNat] at hk_gt; linarith
    · norm_num [fibNat] at hk_gt; linarith
    · have hf3 : fibNat 3 = 2 := by norm_num [fibNat]
      rw [hf3] at hk_gt; linarith
  set n := k - 1
  have hkn : k = n + 1 := (Nat.sub_add_cancel (by linarith : 1 ≤ k)).symm
  have hn3 : 3 ≤ n := by linarith
  have hle_M : fibNat n ≤ M := Nat.le_of_not_lt (Nat.find_min hgt (by change n < k; linarith))
  have hrec : fibNat (n + 1) = fibNat n + fibNat (n - 1) := by
    have h2 : n = (n - 1) + 1 := (Nat.sub_add_cancel (by linarith : 1 ≤ n)).symm
    have h1 : n + 1 = (n - 1) + 2 := by
      conv_lhs => rw [h2]
    conv_lhs => rw [h1, fibNat_add_two]
    rw [← h2]
  refine ⟨n, M - fibNat n, hn3, ?_, (Nat.add_sub_of_le hle_M).symm⟩
  rw [hkn, hrec] at hk_gt
  linarith [Nat.sub_add_cancel hle_M]

/-- `2 × 2` modular matrix multiplication `(a, b, c, d) * (e, f, g, h) mod m`. -/
def fibMatMulMod (m : ℕ) (A B : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a, b, c, d) := A
  let (e, f, g, h) := B
  ((a * e + b * g) % m, (a * f + b * h) % m, (c * e + d * g) % m, (c * f + d * h) % m)

/-- `2 × 2` modular matrix action on a state pair `(x, y)`. -/
def fibMatApplyMod (m : ℕ) (A : ℕ × ℕ × ℕ × ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  let (a, b, c, d) := A
  let (x, y) := v
  ((a * x + b * y) % m, (c * x + d * y) % m)

/-- Repeated squaring of the Fibonacci step matrix `Q = (0, 1, 1, 1)` (`Q ^ (2 ^ k) mod m`). -/
def fibMatPow2 (m : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 1, 1, 1)
  | k + 1 => fibMatMulMod m (fibMatPow2 m k) (fibMatPow2 m k)

private theorem fibMatApplyMod_mul (m : ℕ) (A B : ℕ × ℕ × ℕ × ℕ) (v : ℕ × ℕ) :
    fibMatApplyMod m A (fibMatApplyMod m B v) = fibMatApplyMod m (fibMatMulMod m A B) v := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  rcases v with ⟨x, y⟩
  simp only [fibMatApplyMod, fibMatMulMod]
  have hcomp : ∀ u w : ℕ,
      (u * ((e * x + f * y) % m) + w * ((g * x + h * y) % m)) % m =
      (((u * e + w * g) % m) * x + ((u * f + w * h) % m) * y) % m := by
    intro u w
    have hL : u * ((e * x + f * y) % m) + w * ((g * x + h * y) % m) ≡
        (u * e + w * g) * x + (u * f + w * h) * y [MOD m] := by
      have h1 := (Nat.mod_modEq (e * x + f * y) m).mul_left u
      have h2 := (Nat.mod_modEq (g * x + h * y) m).mul_left w
      have h3 := h1.add h2
      have hring : u * (e * x + f * y) + w * (g * x + h * y) =
          (u * e + w * g) * x + (u * f + w * h) * y := by ring
      rwa [hring] at h3
    have hR : ((u * e + w * g) % m) * x + ((u * f + w * h) % m) * y ≡
        (u * e + w * g) * x + (u * f + w * h) * y [MOD m] :=
      ((Nat.mod_modEq (u * e + w * g) m).mul_right x).add
        ((Nat.mod_modEq (u * f + w * h) m).mul_right y)
    exact hL.trans hR.symm
  exact Prod.ext (hcomp a b) (hcomp c d)

private theorem fibMatPow2_apply (m : ℕ) :
    ∀ k n : ℕ,
      fibMatApplyMod m (fibMatPow2 m k) (fibNat n % m, fibNat (n + 1) % m) =
        (fibNat (n + 2 ^ k) % m, fibNat (n + 2 ^ k + 1) % m)
  | 0, n => by
    simp only [fibMatPow2, fibMatApplyMod, pow_zero, zero_mul, one_mul, zero_add]
    refine Prod.ext (Nat.mod_mod _ _) ?_
    rw [show n + 1 + 1 = n + 2 by ring, fibNat_add_two, Nat.add_comm (fibNat (n + 1)),
      ← Nat.add_mod]
  | k + 1, n => by
    simp only [fibMatPow2]
    rw [← fibMatApplyMod_mul, fibMatPow2_apply m k n, fibMatPow2_apply m k (n + 2 ^ k)]
    rw [show n + 2 ^ k + 2 ^ k = n + 2 ^ (k + 1) by ring]

private theorem fibMat240_mod420_eq_id :
    fibMatMulMod 420 (fibMatPow2 420 7)
      (fibMatMulMod 420 (fibMatPow2 420 6)
        (fibMatMulMod 420 (fibMatPow2 420 5) (fibMatPow2 420 4))) = (1, 0, 0, 1) := rfl

/-- **`Fibonacci Index` §3 Universal Pisano Mod-420 Period `240`:**
    For EVERY `n : ℕ`, `fibNat (n + 240) % 420 = fibNat n % 420`. -/
theorem pisano_mod420_period_240 (n : ℕ) :
    fibNat (n + 240) % 420 = fibNat n % 420 := by
  have h1 : fibMatApplyMod 420
      (fibMatMulMod 420 (fibMatPow2 420 7)
        (fibMatMulMod 420 (fibMatPow2 420 6)
          (fibMatMulMod 420 (fibMatPow2 420 5) (fibMatPow2 420 4))))
      (fibNat n % 420, fibNat (n + 1) % 420) =
      (fibNat (n + 240) % 420, fibNat (n + 240 + 1) % 420) := by
    rw [← fibMatApplyMod_mul, ← fibMatApplyMod_mul, ← fibMatApplyMod_mul]
    rw [fibMatPow2_apply 420 4 n, fibMatPow2_apply 420 5 (n + 2 ^ 4),
      fibMatPow2_apply 420 6 (n + 2 ^ 4 + 2 ^ 5),
      fibMatPow2_apply 420 7 (n + 2 ^ 4 + 2 ^ 5 + 2 ^ 6)]
    rw [show n + 2 ^ 4 + 2 ^ 5 + 2 ^ 6 + 2 ^ 7 = n + 240 by norm_num]
  rw [fibMat240_mod420_eq_id] at h1
  simp only [fibMatApplyMod, one_mul, zero_mul, add_zero, zero_add, Nat.mod_mod] at h1
  exact (congrArg Prod.fst h1).symm


end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Support.SecantAndSemiprimeArchiveBridges
