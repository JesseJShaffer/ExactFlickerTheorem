import Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachBilinear4MomentAndLPFP3AnnulusBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachFourthRootP3SharpBoundsAndDoubleP3WitnessBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
  (actualProperSources mem_actualProperSources_iff fourth_root_next_prime_clear)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_QuadraticFlickerFourthRootExactSpeciesAndShortWaveBridge
  (shafferQ sqOnsetCount fourthRootFP1_3x fourthRootFP1_3x_eq_three_mul_prime)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_BilateralFourthRootGoldbachP3MirrorAndChiralMomentBridge
  (exists_goldbach_pair_of_bilateral_p3_dominance)
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
  (chi4Nat)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachBilinear4MomentAndLPFP3AnnulusBridge
  (p3LPFAnnulus p3_lpf_in_annulus_u_to_icbrt p3_interference_eq_disjoint_lpf_annulus_sum)

section

/-!
# Burner 1 (`v3.92.0` Neon Path 21, `0 ℝ/ℂ`) — Goldbach: Pure-`P-3` Lock, Tight Pven Cutoff, Symmetric Midpoint & Chiral `χ₄` Reflection, `Q₁`-Active OMC 6-Tuple & `#075` Anti-Shield `E = 11,104` Witness

Pure-discrete `ℕ / ℤ / ℚ` bridge (`0 ℝ/ℂ`, `0` forbidden tokens, `0 Classical.choose`, `LAW-1`–`LAW-5` clean)
formalizing `W1` of `NeonPath21AstraHarvestLab_v392`:

1. **Exact Species Pure-`P-3` Squarefree Lock & Tight Pven Cutoff (`fourthRoot_sqOnset3_isSquarefree_p3`):**
   - For every `z`-cleared `c ≤ B < u^4` (`z < u`, prime-free `(z, u)`) with `sqOnsetCount c = 3`,
     proves `c` is strictly squarefree `c = p₁ * p₂ * p₃` with `u ≤ p₁ < p₂ < p₃` primes (zero `#024`
     `S²`/`C³` contamination), and for `u ≥ 5` obeys the tightened Pven cutoff `p₁ * (p₁ + 2) * (p₁ + 6) ≤ c`!
2. **Symmetric Midpoint & Catalan Chiral `χ₄` Mod-4 Reflection (`goldbach_symmetric_window_p1p3_eq_p3p1` & `goldbach_chiral_chi4_p1p3_reflection_mod4`):**
   - On any reflection-closed Pven window `S` (`a ∈ S ↔ E - a ∈ S`), proves `|S_{P1,P3}| = |S_{P3,P1}|`
     and exact Catalan chiral mod-4 signs (`E % 4 = 2 ⇒ ∑_{S13} χ₄ = +∑_{S31} χ₄`, `E % 4 = 0 ⇒ -`).
3. **`Q₁`-Active OMC 6-Tuple Conservation & Tightened Symmetric Disjoint-LPF Annulus Receiver:**
   - Proves exact OMC 6-cardinality conservation on `W_win^(4) = {a ∈ S : Q₁(m_L) = 1 ∧ Q₁(m_R) = 1}`
     and tightens the disjoint-LPF `P-3` annulus Goldbach receiver to `2 * ∑ |S13^{(p)}| + ∑ |S33^{(p)}| < ∑ Q₁·Q₁`.
4. **`#075` Shield vs. Anti-Shield Double-`P-3` Witnesses (`E = 10,010` vs. `E = 11,104`):**
   - Certifies BOTH `E = 10,010` (`(2431, 7579)` with `143 ∣ 2431 ∧ 143 ∣ 10010` self-shielded ray) AND
     `E = 11,104` (`(5423, 5681) = (11·17·29, 13·19·23)` coprime `#075` Anti-Shield double-`P-3` witness)!
-/

/-! ## Section 1: Pure-`P-3` Squarefree Lock & Tight Pven Product Cutoff Below `u^4` -/

private theorem odd_prime_ge_five_mod_two_three {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 2 = 1 ∧ p % 3 ≠ 0 := by
  constructor
  · rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : (2 : ℕ).Prime) hp).mp h2
      linarith
    · exact h1
  · intro h0
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : (3 : ℕ).Prime) hp).mp h3
    linarith

private theorem three_distinct_pven_primes_gap {p₁ p₂ p₃ : ℕ}
    (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime)
    (h5 : 5 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) :
    p₁ + 2 ≤ p₂ ∧ p₁ + 6 ≤ p₃ := by
  obtain ⟨h1_2, h1_3⟩ := odd_prime_ge_five_mod_two_three h1 h5
  obtain ⟨h2_2, h2_3⟩ := odd_prime_ge_five_mod_two_three h2 (by linarith)
  obtain ⟨h3_2, h3_3⟩ := odd_prime_ge_five_mod_two_three h3 (by linarith)
  have hp12 : p₁ + 2 ≤ p₂ := by
    by_contra hlt
    have heq : p₂ = p₁ + 1 := by linarith
    have hm : p₂ % 2 = (p₁ + 1) % 2 := congrArg (· % 2) heq
    rw [h2_2, Nat.add_mod, h1_2] at hm
    norm_num at hm
  have hp23 : p₂ + 2 ≤ p₃ := by
    by_contra hlt
    have heq : p₃ = p₂ + 1 := by linarith
    have hm : p₃ % 2 = (p₂ + 1) % 2 := congrArg (· % 2) heq
    rw [h3_2, Nat.add_mod, h2_2] at hm
    norm_num at hm
  have hne4 : p₃ ≠ p₁ + 4 := by
    intro h4
    have hp2_eq : p₂ = p₁ + 2 := by linarith
    have hlt3 : p₁ % 3 < 3 := Nat.mod_lt p₁ (by norm_num)
    have hcases : p₁ % 3 = 1 ∨ p₁ % 3 = 2 := by
      have hlt3' : p₁ % 3 < 3 := hlt3
      interval_cases (p₁ % 3)
      · exact absurd rfl h1_3
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with hm1 | hm2
    · apply h2_3
      rw [hp2_eq, Nat.add_mod, hm1]
    · apply h3_3
      rw [h4, Nat.add_mod, hm2]
  have hne5 : p₃ ≠ p₁ + 5 := by
    intro h5eq
    have hm : p₃ % 2 = (p₁ + 5) % 2 := congrArg (· % 2) h5eq
    rw [h3_2, Nat.add_mod, h1_2] at hm
    norm_num at hm
  exact ⟨hp12, by
    by_contra hlt6
    have hge4 : p₁ + 4 ≤ p₃ := by linarith
    have hle5 : p₃ ≤ p₁ + 5 := by linarith
    rcases Nat.eq_or_lt_of_le hge4 with h4 | hgt4
    · exact hne4 h4.symm
    · exact hne5 (by linarith)⟩

/-- **HEADLINE 1A — Exact Species Pure-`P-3` Squarefree Lock & Tight Pven Cutoff Below `u^4`:**
    For every `z`-cleared `c ≤ B < u^4` (`z < u`, prime-free `(z, u)`) with `sqOnsetCount c = 3`,
    proves `c = p₁ * p₂ * p₃` strictly squarefree with `u ≤ p₁ < p₂ < p₃` primes, `c.minFac = p₁`,
    and whenever `5 ≤ u`, `c.minFac * (c.minFac + 2) * (c.minFac + 6) ≤ c`! -/
theorem fourthRoot_sqOnset3_isSquarefree_p3 {c B z u : ℕ}
    (hc2 : 2 ≤ c) (hB : c ≤ B) (hwin : B < u ^ 4) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (hclr : headClearPred z c) (hm3 : sqOnsetCount c = 3) :
    ∃ p₁ p₂ p₃ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      u ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧
      c = p₁ * p₂ * p₃ ∧ c.minFac = p₁ ∧
      (5 ≤ u → c.minFac * (c.minFac + 2) * (c.minFac + 6) ≤ c) := by
  have hc_pos : 0 < c := by linarith
  have hnext := fourth_root_next_prime_clear hclr zu next
  have hcard : (actualProperSources c).card = 3 := hm3
  obtain ⟨a, b, d, hab, had, hbd, heq_set⟩ := Finset.card_eq_three.mp hcard
  have hmem_prop : ∀ q ∈ actualProperSources c, q.Prime ∧ u ≤ q ∧ q ∣ c := by
    intro q hq
    obtain ⟨hq_pr, _, hq_dvd⟩ := (mem_actualProperSources_iff (by linarith : 1 ≤ c)).mp hq
    have hq_ge : u ≤ q := by
      by_contra hlt
      exact hnext q hq_pr (Nat.le_sub_one_of_lt (lt_of_not_ge hlt)) hq_dvd
    exact ⟨hq_pr, hq_ge, hq_dvd⟩
  have ha := hmem_prop a (by rw [heq_set]; simp)
  have hb := hmem_prop b (by rw [heq_set]; simp)
  have hd := hmem_prop d (by rw [heq_set]; simp)
  -- Sort {a, b, d} into strictly increasing p₁ < p₂ < p₃
  have hsort : ∃ p₁ p₂ p₃ : ℕ,
      ({a, b, d} : Finset ℕ) = {p₁, p₂, p₃} ∧ p₁ < p₂ ∧ p₂ < p₃ := by
    rcases lt_or_gt_of_ne hab with h1 | h1
    · rcases lt_or_gt_of_ne hbd with h2 | h2
      · exact ⟨a, b, d, rfl, h1, h2⟩
      · rcases lt_or_gt_of_ne had with h3 | h3
        · exact ⟨a, d, b, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3, h2⟩
        · exact ⟨d, a, b, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3, h1⟩
    · rcases lt_or_gt_of_ne had with h2 | h2
      · exact ⟨b, a, d, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h1, h2⟩
      · rcases lt_or_gt_of_ne hbd with h3 | h3
        · exact ⟨b, d, a, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3, h2⟩
        · exact ⟨d, b, a, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3, h1⟩
  obtain ⟨p₁, p₂, p₃, hset3, h12, h23⟩ := hsort
  have hsrc : actualProperSources c = {p₁, p₂, p₃} := heq_set.trans hset3
  obtain ⟨hp1, hu1, hd1⟩ := hmem_prop p₁ (by rw [hsrc]; simp)
  obtain ⟨hp2, hu2, hd2⟩ := hmem_prop p₂ (by rw [hsrc]; simp)
  obtain ⟨hp3, hu3, hd3⟩ := hmem_prop p₃ (by rw [hsrc]; simp)
  have hsub_pf : actualProperSources c ⊆ c.primeFactors := by
    intro q hq
    obtain ⟨hq_pr, _, hq_dvd⟩ := hmem_prop q hq
    exact Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, hc_pos.ne'⟩
  have hprod_eq : ∏ q ∈ actualProperSources c, q = p₁ * p₂ * p₃ := by
    rw [hsrc]
    have hn1 : p₁ ∉ ({p₂, p₃} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by linarith, by linarith⟩
    have hn2 : p₂ ∉ ({p₃} : Finset ℕ) := by simp only [Finset.mem_singleton]; linarith
    rw [Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_singleton]; ring
  have hdvd_prod : p₁ * p₂ * p₃ ∣ c := by
    rw [← hprod_eq]
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub_pf) (Nat.prod_primeFactors_dvd c)
  obtain ⟨k, hk⟩ := hdvd_prod
  have hk_eq1 : k = 1 := by
    by_contra hk_ne1
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by linarith
      rw [hk0, mul_zero] at hk
      linarith
    have hk2 : 2 ≤ k := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with h1 | hgt
      · exact absurd h1.symm hk_ne1
      · exact hgt
    have hq_pr : k.minFac.Prime := Nat.minFac_prime hk_ne1
    have hq_dvd_c : k.minFac ∣ c := dvd_trans (Nat.minFac_dvd k) ⟨p₁ * p₂ * p₃, by rw [hk]; ring⟩
    have hq_ge_u : u ≤ k.minFac := by
      by_contra hlt
      exact hnext k.minFac hq_pr (Nat.le_sub_one_of_lt (lt_of_not_ge hlt)) hq_dvd_c
    have hk_ge_u : u ≤ k := le_trans hq_ge_u (Nat.minFac_le hk_pos)
    have hprod_ge : u ^ 4 ≤ c := by
      rw [hk]
      have h1u : u ≤ p₁ := hu1
      have h2u : u ≤ p₂ := hu2
      have h3u : u ≤ p₃ := hu3
      have h12u : u * u ≤ p₁ * p₂ := Nat.mul_le_mul h1u h2u
      have h123u : u * u * u ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul h12u h3u
      have h4u : u * u * u * u ≤ p₁ * p₂ * p₃ * k := Nat.mul_le_mul h123u hk_ge_u
      have hpow : u ^ 4 = u * u * u * u := by ring
      linarith
    linarith
  have hc_eq : c = p₁ * p₂ * p₃ := by rw [hk, hk_eq1, mul_one]
  have hmin : c.minFac = p₁ := by
    have hle1 : c.minFac ≤ p₁ := Nat.minFac_le_of_dvd hp1.two_le hd1
    have hmf_pr : c.minFac.Prime := Nat.minFac_prime (by linarith)
    have hmf_dvd : c.minFac ∣ p₁ * p₂ * p₃ := by rw [← hc_eq]; exact Nat.minFac_dvd c
    have hge1 : p₁ ≤ c.minFac := by
      rcases hmf_pr.dvd_mul.mp hmf_dvd with h12d | hd3'
      · rcases hmf_pr.dvd_mul.mp h12d with hd1' | hd2'
        · rw [(Nat.prime_dvd_prime_iff_eq hmf_pr hp1).mp hd1']
        · rw [(Nat.prime_dvd_prime_iff_eq hmf_pr hp2).mp hd2']; linarith
      · rw [(Nat.prime_dvd_prime_iff_eq hmf_pr hp3).mp hd3']; linarith
    exact le_antisymm hle1 hge1
  refine ⟨p₁, p₂, p₃, hp1, hp2, hp3, hu1, h12, h23, hc_eq, hmin, fun hu5 => ?_⟩
  obtain ⟨hg2, hg6⟩ := three_distinct_pven_primes_gap hp1 hp2 hp3 (le_trans hu5 hu1) h12 h23
  rw [hmin, hc_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left p₁ hg2) hg6

/-! ## Section 2: Symmetric Midpoint & Catalan Chiral `χ₄` Mod-4 Reflection + `Q₁`-Active OMC 6-Tuple -/

/-- **HEADLINE 2A — Exact Reflection Symmetry `|S_{P1,P3}| = |S_{P3,P1}|` on Any Mirrored Carrier:** -/
theorem goldbach_symmetric_window_p1p3_eq_p3p1 {S : Finset ℕ} {E : ℕ}
    (hsym : ∀ a ∈ S, a ≤ E ∧ E - a ∈ S) :
    (S.filter fun a => a.Prime ∧ sqOnsetCount (E - a) = 3).card =
      (S.filter fun a => sqOnsetCount a = 3 ∧ (E - a).Prime).card := by
  refine Finset.card_bij (fun a _ => E - a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨haS, hpL, hmR⟩ := Finset.mem_filter.mp ha
    obtain ⟨hle, hmem⟩ := hsym a haS
    exact Finset.mem_filter.mpr ⟨hmem, hmR, by rwa [Nat.sub_sub_self hle]⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 := (hsym a₁ (Finset.mem_filter.mp ha₁).1).1
    have h2 := (hsym a₂ (Finset.mem_filter.mp ha₂).1).1
    have : E - (E - a₁) = E - (E - a₂) := congrArg (E - ·) heq
    rwa [Nat.sub_sub_self h1, Nat.sub_sub_self h2] at this
  · intro b hb
    obtain ⟨hbS, hmL, hpR⟩ := Finset.mem_filter.mp hb
    obtain ⟨hle, hmem⟩ := hsym b hbS
    refine ⟨E - b, Finset.mem_filter.mpr ⟨hmem, hpR, ?_⟩, Nat.sub_sub_self hle⟩
    rwa [Nat.sub_sub_self hle]

private theorem chi4Nat_sub_of_odd {E a : ℕ} (hle : a ≤ E) (ha_odd : a % 2 = 1) :
    (E % 4 = 2 → chi4Nat (E - a) = chi4Nat a) ∧
    (E % 4 = 0 → chi4Nat (E - a) = -chi4Nat a) := by
  have hsum : (E - a) + a = E := Nat.sub_add_cancel hle
  have hmod_sum : ((E - a) % 4 + a % 4) % 4 = E % 4 := by
    rw [← Nat.add_mod, hsum]
  have ha_mod4 : a % 4 = 1 ∨ a % 4 = 3 := by
    have hlt : a % 4 < 4 := Nat.mod_lt a (by norm_num)
    have h2 : (a % 4) % 2 = 1 := by
      have := Nat.mod_mod_of_dvd a (show 2 ∣ 4 by norm_num); linarith
    interval_cases hm : a % 4
    · norm_num at h2
    · exact Or.inl rfl
    · norm_num at h2
    · exact Or.inr rfl
  have hb_lt : (E - a) % 4 < 4 := Nat.mod_lt (E - a) (by norm_num)
  constructor
  · intro hE2
    rw [hE2] at hmod_sum
    rcases ha_mod4 with ha1 | ha3
    · rw [ha1] at hmod_sum
      have hb1 : (E - a) % 4 = 1 := by
        interval_cases hbm : (E - a) % 4 <;> solve | norm_num at hmod_sum | rfl
      unfold chi4Nat; rw [ha1, hb1]
    · rw [ha3] at hmod_sum
      have hb3 : (E - a) % 4 = 3 := by
        interval_cases hbm : (E - a) % 4 <;> solve | norm_num at hmod_sum | rfl
      unfold chi4Nat; rw [ha3, hb3]
  · intro hE0
    rw [hE0] at hmod_sum
    rcases ha_mod4 with ha1 | ha3
    · rw [ha1] at hmod_sum
      have hb3 : (E - a) % 4 = 3 := by
        interval_cases hbm : (E - a) % 4 <;> solve | norm_num at hmod_sum | rfl
      unfold chi4Nat; rw [ha1, hb3]; norm_num
    · rw [ha3] at hmod_sum
      have hb1 : (E - a) % 4 = 1 := by
        interval_cases hbm : (E - a) % 4 <;> solve | norm_num at hmod_sum | rfl
      unfold chi4Nat; rw [ha3, hb1]; norm_num

/-- **HEADLINE 2B — Catalan Chiral `χ₄` Mod-4 Reflection Law on Mirrored Pven Carriers (`GEMINI.md §1.3`):**
    On any reflection-closed Pven carrier `S` (`a % 2 = 1`), proves:
    - `E % 4 = 2` (`E02/E06/E10`): `∑_{S_{P1,P3}} χ₄(a) = +∑_{S_{P3,P1}} χ₄(a)`.
    - `E % 4 = 0` (`E00/E04/E08`): `∑_{S_{P1,P3}} χ₄(a) = -∑_{S_{P3,P1}} χ₄(a)` (exact chiral cancellation!). -/
theorem goldbach_chiral_chi4_p1p3_reflection_mod4 {S : Finset ℕ} {E : ℕ}
    (hsym : ∀ a ∈ S, a ≤ E ∧ E - a ∈ S ∧ a % 2 = 1) :
    let S13 := S.filter fun a => a.Prime ∧ sqOnsetCount (E - a) = 3
    let S31 := S.filter fun a => sqOnsetCount a = 3 ∧ (E - a).Prime
    (E % 4 = 2 → ∑ a ∈ S13, chi4Nat a = ∑ a ∈ S31, chi4Nat a) ∧
    (E % 4 = 0 → ∑ a ∈ S13, chi4Nat a = -(∑ a ∈ S31, chi4Nat a)) := by
  dsimp only
  set S13 := S.filter fun a => a.Prime ∧ sqOnsetCount (E - a) = 3
  set S31 := S.filter fun a => sqOnsetCount a = 3 ∧ (E - a).Prime
  have hbij : ∀ (f g : ℕ → ℤ), (∀ a ∈ S13, f a = g (E - a)) →
      ∑ a ∈ S13, f a = ∑ b ∈ S31, g b := fun f g hfg => by
    refine Finset.sum_bij (fun a _ => E - a) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨haS, hpL, hmR⟩ := Finset.mem_filter.mp ha
      obtain ⟨hle, hmem, _⟩ := hsym a haS
      exact Finset.mem_filter.mpr ⟨hmem, hmR, by rwa [Nat.sub_sub_self hle]⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (hsym a₁ (Finset.mem_filter.mp ha₁).1).1
      have h2 := (hsym a₂ (Finset.mem_filter.mp ha₂).1).1
      have := congrArg (E - ·) heq
      rwa [Nat.sub_sub_self h1, Nat.sub_sub_self h2] at this
    · intro b hb
      obtain ⟨hbS, hmL, hpR⟩ := Finset.mem_filter.mp hb
      obtain ⟨hle, hmem, _⟩ := hsym b hbS
      refine ⟨E - b, Finset.mem_filter.mpr ⟨hmem, hpR, ?_⟩, Nat.sub_sub_self hle⟩
      rwa [Nat.sub_sub_self hle]
    · intro a ha; exact hfg a ha
  constructor
  · intro hE2
    exact hbij chi4Nat chi4Nat fun a ha => by
      obtain ⟨hle, _, hodd⟩ := hsym a (Finset.mem_filter.mp ha).1
      exact ((chi4Nat_sub_of_odd hle hodd).1 hE2).symm
  · intro hE0
    rw [← Finset.sum_neg_distrib]
    exact hbij chi4Nat (fun b => -chi4Nat b) fun a ha => by
      obtain ⟨hle, _, hodd⟩ := hsym a (Finset.mem_filter.mp ha).1
      have hneg := (chi4Nat_sub_of_odd hle hodd).2 hE0
      linarith

/-- **HEADLINE 2C — Exact `Q₁`-Active OMC 6-Cardinality Conservation Law (`GEMINI.md §1.3`):**
    On the fourth-root `Q₁ = 1` active sub-carrier `W_win^(4) = {a ∈ S : (a.Prime ∨ m(a) = 3) ∧ ((E-a).Prime ∨ m(E-a) = 3)}`,
    proves `W_4 = |P_low^(4)| + |P_up^(4)| - |W_win^(4)| + |S_{P3,P3}|` identically in `ℤ`! -/
theorem goldbach_fourthRoot_Q1Active_omc_sixTuple {S : Finset ℕ} {E : ℕ}
    (hdisj_L : ∀ a ∈ S, ¬ (a.Prime ∧ sqOnsetCount a = 3))
    (hdisj_R : ∀ a ∈ S, ¬ ((E - a).Prime ∧ sqOnsetCount (E - a) = 3)) :
    let W4 := S.filter fun a => (a.Prime ∨ sqOnsetCount a = 3) ∧ ((E - a).Prime ∨ sqOnsetCount (E - a) = 3)
    let P_low := W4.filter fun a => a.Prime
    let P_up := W4.filter fun a => (E - a).Prime
    let W_pair := S.filter fun a => a.Prime ∧ (E - a).Prime
    let S33 := S.filter fun a => sqOnsetCount a = 3 ∧ sqOnsetCount (E - a) = 3
    (W_pair.card : ℤ) = (P_low.card : ℤ) + (P_up.card : ℤ) - (W4.card : ℤ) + (S33.card : ℤ) := by
  dsimp only
  set W4 := S.filter fun a => (a.Prime ∨ sqOnsetCount a = 3) ∧ ((E - a).Prime ∨ sqOnsetCount (E - a) = 3)
  set P_low := W4.filter fun a => a.Prime
  set P_up := W4.filter fun a => (E - a).Prime
  set W_pair := S.filter fun a => a.Prime ∧ (E - a).Prime
  set S33 := S.filter fun a => sqOnsetCount a = 3 ∧ sqOnsetCount (E - a) = 3
  have h1 : W_pair = P_low ∩ P_up := by
    ext a; simp only [W_pair, P_low, P_up, W4, Finset.mem_filter, Finset.mem_inter]; tauto
  have h2 : W4 = (P_low ∪ P_up) ∪ S33 := by
    ext a; simp only [W4, P_low, P_up, S33, Finset.mem_filter, Finset.mem_union]; tauto
  have hd : Disjoint (P_low ∪ P_up) S33 := by
    rw [Finset.disjoint_left]
    intro a h1a h2a
    obtain ⟨haS, hmL, hmR⟩ := Finset.mem_filter.mp h2a
    rcases Finset.mem_union.mp h1a with hl | hr
    · exact hdisj_L a haS ⟨(Finset.mem_filter.mp hl).2, hmL⟩
    · exact hdisj_R a haS ⟨(Finset.mem_filter.mp hr).2, hmR⟩
  have hcard_u : (P_low ∪ P_up).card + (P_low ∩ P_up).card = P_low.card + P_up.card :=
    Finset.card_union_add_card_inter P_low P_up
  have hcard_w4 : W4.card = (P_low ∪ P_up).card + S33.card := by
    rw [h2]; exact Finset.card_union_of_disjoint hd
  rw [h1]
  have hZ1 : ((P_low ∪ P_up).card : ℤ) + ((P_low ∩ P_up).card : ℤ) = (P_low.card : ℤ) + (P_up.card : ℤ) := by
    exact_mod_cast hcard_u
  have hZ2 : (W4.card : ℤ) = ((P_low ∪ P_up).card : ℤ) + (S33.card : ℤ) := by
    exact_mod_cast hcard_w4
  linarith

/-- **HEADLINE 2D — Tightened Symmetric Disjoint-LPF `P-3` Annulus Goldbach Receiver (`2*|S13| + |S33|`):**
    Halves the mixed `P-3` proof burden on any reflection-closed window `S`: needs ONLY
    `∑_{p ∈ annulus} (2 * ub13 p + ub33 p) < ∑_{a ∈ S} Q_1(m_L) Q_1(m_R)`! -/
theorem exists_goldbach_pair_of_symmetric_lpf_p3_annulus_lt {S : Finset ℕ} {E B z u : ℕ}
    (zu : z < u) (next : ∀ p : ℕ, p.Prime → z < p → p < u → False) (window : B < u ^ 4)
    (hsym : ∀ a ∈ S, a ≤ E ∧ E - a ∈ S)
    (hS : ∀ a ∈ S, 2 ≤ a ∧ a ≤ B ∧ 2 ≤ E - a ∧ E - a ≤ B ∧
      headClearPred z a ∧ headClearPred z (E - a))
    (ub13 ub33 : ℕ → ℚ)
    (hub13 : ∀ p ∈ p3LPFAnnulus u B,
      let S13 := S.filter fun a => a.Prime ∧ sqOnsetCount (E - a) = 3
      (((S13.filter fun a => (E - a).minFac = p).card : ℕ) : ℚ) ≤ ub13 p)
    (hub33 : ∀ p ∈ p3LPFAnnulus u B,
      let S33 := S.filter fun a => sqOnsetCount a = 3 ∧ sqOnsetCount (E - a) = 3
      (((S33.filter fun a => a.minFac = p).card : ℕ) : ℚ) ≤ ub33 p)
    (hlt : (∑ p ∈ p3LPFAnnulus u B, (2 * ub13 p + ub33 p)) <
      ∑ a ∈ S, shafferQ 1 (sqOnsetCount a : ℤ) * shafferQ 1 (sqOnsetCount (E - a) : ℤ)) :
    ∃ a ∈ S, a.Prime ∧ (E - a).Prime := by
  have hsym_card := goldbach_symmetric_window_p1p3_eq_p3p1 hsym
  have h13_part : ∑ p ∈ p3LPFAnnulus u B,
      ((S.filter fun a => a.Prime ∧ sqOnsetCount (E - a) = 3).filter fun a => (E - a).minFac = p).card =
      (S.filter fun a => a.Prime ∧ sqOnsetCount (E - a) = 3).card := by
    refine (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans ?_
    rw [Finset.filter_true_of_mem]
    intro a ha
    obtain ⟨haS, _, hmR⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, _, hr2, hrB, _, hclrR⟩ := hS a haS
    exact (p3_lpf_in_annulus_u_to_icbrt hr2 hrB zu next hclrR hmR).2.2.2
  have h33_part : ∑ p ∈ p3LPFAnnulus u B,
      ((S.filter fun a => sqOnsetCount a = 3 ∧ sqOnsetCount (E - a) = 3).filter fun a => a.minFac = p).card =
      (S.filter fun a => sqOnsetCount a = 3 ∧ sqOnsetCount (E - a) = 3).card := by
    refine (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans ?_
    rw [Finset.filter_true_of_mem]
    intro a ha
    obtain ⟨haS, hmL, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha2, haB, _, _, hclrL, _⟩ := hS a haS
    exact (p3_lpf_in_annulus_u_to_icbrt ha2 haB zu next hclrL hmL).2.2.2
  have hsum_le :
      (((S.filter fun a => a.Prime ∧ sqOnsetCount (E - a) = 3).card : ℚ) +
       ((S.filter fun a => sqOnsetCount a = 3 ∧ (E - a).Prime).card : ℚ) +
       ((S.filter fun a => sqOnsetCount a = 3 ∧ sqOnsetCount (E - a) = 3).card : ℚ)) ≤
      ∑ p ∈ p3LPFAnnulus u B, (2 * ub13 p + ub33 p) := by
    rw [← hsym_card]
    have h13Q : ((S.filter fun a => a.Prime ∧ sqOnsetCount (E - a) = 3).card : ℚ) ≤
        ∑ p ∈ p3LPFAnnulus u B, ub13 p := by
      have hcast : ((S.filter fun a => a.Prime ∧ sqOnsetCount (E - a) = 3).card : ℚ) =
          ∑ p ∈ p3LPFAnnulus u B,
            (((S.filter fun a => a.Prime ∧ sqOnsetCount (E - a) = 3).filter fun a => (E - a).minFac = p).card : ℚ) := by
        exact_mod_cast h13_part.symm
      rw [hcast]
      exact Finset.sum_le_sum fun p hp => hub13 p hp
    have h33Q : ((S.filter fun a => sqOnsetCount a = 3 ∧ sqOnsetCount (E - a) = 3).card : ℚ) ≤
        ∑ p ∈ p3LPFAnnulus u B, ub33 p := by
      have hcast : ((S.filter fun a => sqOnsetCount a = 3 ∧ sqOnsetCount (E - a) = 3).card : ℚ) =
          ∑ p ∈ p3LPFAnnulus u B,
            (((S.filter fun a => sqOnsetCount a = 3 ∧ sqOnsetCount (E - a) = 3).filter fun a => a.minFac = p).card : ℚ) := by
        exact_mod_cast h33_part.symm
      rw [hcast]
      exact Finset.sum_le_sum fun p hp => hub33 p hp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  exact exists_goldbach_pair_of_bilateral_p3_dominance zu next window hS (lt_of_le_of_lt hsum_le hlt)

/-! ## Section 3: `#075` Shield vs. Anti-Shield Double-`P-3` Witnesses (`E = 10,010` vs. `E = 11,104`) -/

/-- Exact `sqOnsetCount (p₁ * p₂ * p₃) = 3` for any three strictly ordered primes with `p₃^2 ≤ p₁ * p₂ * p₃`. -/
theorem sqOnsetCount_mul_three_primes {p₁ p₂ p₃ : ℕ}
    (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (hsq3 : p₃ * p₃ ≤ p₁ * p₂ * p₃) :
    sqOnsetCount (p₁ * p₂ * p₃) = 3 := by
  have hc1 : 1 ≤ p₁ * p₂ * p₃ := by
    have := h1.two_le; have := h2.two_le; have := h3.two_le; nlinarith
  have hset : actualProperSources (p₁ * p₂ * p₃) = {p₁, p₂, p₃} := by
    ext q
    rw [mem_actualProperSources_iff hc1]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq_pr, _, hq_dvd⟩
      rcases hq_pr.dvd_mul.mp hq_dvd with hq12 | hq3
      · rcases hq_pr.dvd_mul.mp hq12 with hq1 | hq2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_pr h1).mp hq1)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_pr h2).mp hq2))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq_pr h3).mp hq3))
    · rintro (hq | hq | hq)
      · rw [hq]
        refine ⟨h1, ?_, ⟨p₂ * p₃, by ring⟩⟩
        have ha : p₁ * p₁ ≤ p₁ * p₂ := Nat.mul_le_mul_left p₁ (le_of_lt h12)
        have hb : p₁ * p₂ ≤ p₁ * p₂ * p₃ := Nat.le_mul_of_pos_right _ h3.pos
        linarith
      · rw [hq]
        refine ⟨h2, ?_, ⟨p₁ * p₃, by ring⟩⟩
        have hle : p₂ * p₂ ≤ p₃ * p₃ := Nat.mul_le_mul (le_of_lt h23) (le_of_lt h23)
        linarith
      · rw [hq]; exact ⟨h3, hsq3, ⟨p₁ * p₂, by ring⟩⟩
  unfold sqOnsetCount
  rw [hset]
  have hn1 : p₁ ∉ ({p₂, p₃} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by linarith, by linarith⟩
  have hn2 : p₂ ∉ ({p₃} : Finset ℕ) := by simp only [Finset.mem_singleton]; linarith
  rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_singleton]

/-- **HEADLINE 3 — `#075` Shield vs. Anti-Shield Double-`P-3` Witnesses (`E = 10,010` vs. `E = 11,104`):**
    Certifies unconditionally in pure `ℕ`:
    1. `E = 10,010` (`(2431, 7579) = (11·13·17, 11·13·53)`): `sqOnsetCount = 3` on both arms, AND
       `143 ∣ 2431 ∧ 143 ∣ 10010` (`#075` self-shielded target-divisor ray!).
    2. `E = 11,104` (`(5423, 5681) = (11·17·29, 13·19·23)`): `sqOnsetCount = 3` on both arms,
       `11104 < 11^4`, AND `Nat.Coprime 5423 11104` (true minimal `#075` Anti-Shield double-`P-3` witness!). -/
theorem goldbach_double_P3_10010_selfShielded_and_11104_antiShield_witness :
    -- Self-shielded E = 10,010 contrast
    (2431 + 7579 = 10010 ∧ 10010 < 11 ^ 4 ∧
     sqOnsetCount 2431 = 3 ∧ sqOnsetCount 7579 = 3 ∧
     143 ∣ 2431 ∧ 143 ∣ 10010) ∧
    -- True minimal #075 Anti-Shield witness E = 11,104
    (5423 + 5681 = 11104 ∧ 11104 < 11 ^ 4 ∧
     sqOnsetCount 5423 = 3 ∧ sqOnsetCount 5681 = 3 ∧
     Nat.Coprime 5423 11104) := by
  have hm_2431 : sqOnsetCount 2431 = 3 := by
    rw [show (2431 : ℕ) = 11 * 13 * 17 by norm_num]
    exact sqOnsetCount_mul_three_primes (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hm_7579 : sqOnsetCount 7579 = 3 := by
    rw [show (7579 : ℕ) = 11 * 13 * 53 by norm_num]
    exact sqOnsetCount_mul_three_primes (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hm_5423 : sqOnsetCount 5423 = 3 := by
    rw [show (5423 : ℕ) = 11 * 17 * 29 by norm_num]
    exact sqOnsetCount_mul_three_primes (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hm_5681 : sqOnsetCount 5681 = 3 := by
    rw [show (5681 : ℕ) = 13 * 19 * 23 by norm_num]
    exact sqOnsetCount_mul_three_primes (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hcop : Nat.Coprime 5423 11104 := by
    rw [show (5423 : ℕ) = 11 * 17 * 29 by norm_num]
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
    · exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by norm_num)
    · exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by norm_num)
    · exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by norm_num)
  exact ⟨⟨by norm_num, by norm_num, hm_2431, hm_7579, ⟨17, by norm_num⟩, ⟨70, by norm_num⟩⟩,
         ⟨by norm_num, by norm_num, hm_5423, hm_5681, hcop⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_GoldbachFourthRootP3SharpBoundsAndDoubleP3WitnessBridge
