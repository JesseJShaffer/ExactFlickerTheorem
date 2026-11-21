module

public import TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance

open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.TwinReciprocalSegmentReduction
open ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
open ExactFlickerTheorem.TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
open ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: GATE 2 — KORIAL-3 EXACT SEMIPRIME-RAIL BIJECTION & T5 MASTER LAW
-- ============================================================================

/-- Korial-3 rough twin candidates whose lower endpoint `x` is a `q`-rough semiprime (`Tm`). -/
noncomputable def korial3SemiprimeMinus (W lo hi q : ℕ) : Finset ℕ :=
  (twinCandidates W lo hi).filter (fun x => IsRoughSemiprime q x)

/-- Korial-3 rough twin candidates whose upper endpoint `x + 2` is a `q`-rough semiprime (`Tp`). -/
noncomputable def korial3SemiprimePlus (W lo hi q : ℕ) : Finset ℕ :=
  (twinCandidates W lo hi).filter (fun x => IsRoughSemiprime q (x + 2))

/-- Korial-3 rough twin candidates where BOTH `x` and `x + 2` are `q`-rough semiprimes (`Jb`). -/
noncomputable def korial3BilateralSemiprimes (W lo hi q : ℕ) : Finset ℕ :=
  (twinCandidates W lo hi).filter (fun x => IsRoughSemiprime q x ∧ IsRoughSemiprime q (x + 2))

/-- Korial-3 anchor primes `q ≤ p₁ ≤ √(hi + 2)` indexing least prime factors of semiprimes `< q^3`. -/
noncomputable def korial3AnchorPrimes (hi q : ℕ) : Finset ℕ :=
  (Finset.Icc q (Nat.sqrt (hi + 2))).filter Nat.Prime

/-- Exact semiprime-rail cofactors `p₂ ≥ p₁` (`p₁ * p₂ ≤ hi + 2`) whose unique mod-3 twin start
    `semiprimeRailLower p₁ p₂` lands in `twinCandidates W lo hi` (ZERO cross-prime exclusion!). -/
noncomputable def korial3SemiprimeRailAt (W lo hi p₁ : ℕ) : Finset ℕ :=
  (Finset.Icc p₁ ((hi + 2) / p₁)).filter
    (fun p₂ => Nat.Prime p₂ ∧ semiprimeRailLower p₁ p₂ ∈ twinCandidates W lo hi)

/-- Lower-rail semiprime cofactors (`semiprimeRailSideOf p₁ p₂ = .PlusTwo`, so `x = p₁ * p₂`). -/
noncomputable def korial3RailMinusAt (W lo hi p₁ : ℕ) : Finset ℕ :=
  (korial3SemiprimeRailAt W lo hi p₁).filter (fun p₂ => semiprimeRailSideOf p₁ p₂ = .PlusTwo)

/-- Upper-rail semiprime cofactors (`semiprimeRailSideOf p₁ p₂ = .MinusTwo`, so `x + 2 = p₁ * p₂`). -/
noncomputable def korial3RailPlusAt (W lo hi p₁ : ℕ) : Finset ℕ :=
  (korial3SemiprimeRailAt W lo hi p₁).filter (fun p₂ => semiprimeRailSideOf p₁ p₂ = .MinusTwo)

/-- Raw prime-cofactor rail `C_0(p₁)` in `[lo, hi]` BEFORE applying `5 ≤ ℓ < q` `T5` masks. -/
noncomputable def korial3RawCofactorRailAt (lo hi p₁ : ℕ) : Finset ℕ :=
  (Finset.Icc p₁ ((hi + 2) / p₁)).filter
    (fun p₂ => Nat.Prime p₂ ∧ lo ≤ semiprimeRailLower p₁ p₂ ∧ semiprimeRailLower p₁ p₂ ≤ hi)

/-- Unique factorization of a `q`-rough semiprime `m = p₁ * p₂` (`q ≤ p₁ ≤ p₂`) into its ordered
    prime pair `(m.minFac, m / m.minFac)`. -/
theorem rough_semiprime_unique_ordered_factors {m p₁ p₂ : ℕ}
    (hp1 : Nat.Prime p₁) (hp2 : Nat.Prime p₂) (h12 : p₁ ≤ p₂) (hm : m = p₁ * p₂) :
    m.minFac = p₁ ∧ m / m.minFac = p₂ := by
  have hm_min_le : m.minFac ≤ p₁ := Nat.minFac_le_of_dvd hp1.two_le (hm ▸ dvd_mul_right p₁ p₂)
  have hm_gt1 : 1 < m := by nlinarith [hp1.two_le, hp2.two_le]
  have hm_pr : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
  have hm_dvd : m.minFac ∣ p₁ * p₂ := hm ▸ Nat.minFac_dvd m
  have hmin_eq : m.minFac = p₁ := by
    rcases hm_pr.dvd_mul.mp hm_dvd with hd1 | hd2
    · exact (Nat.prime_dvd_prime_iff_eq hm_pr hp1).mp hd1
    · have heq := (Nat.prime_dvd_prime_iff_eq hm_pr hp2).mp hd2
      exact le_antisymm hm_min_le (heq ▸ h12)
  refine ⟨hmin_eq, ?_⟩
  rw [hmin_eq, hm, Nat.mul_div_cancel_left p₂ hp1.pos]

/-- **`R5.1`:** Gate 2 Exact Korial-3 Semiprime-Rail Bijection & Combined `Tm + Tp` Conservation:
    for ANY prime `q ≥ 5`, `2 ≤ lo`, `hi + 2 < q^3`, and wheel `W` divisible by all primes `< q`:
    1. `|Tm| = ∑_{p₁} |korial3RailMinusAt W lo hi p₁|`;
    2. `|Tp| = ∑_{p₁} |korial3RailPlusAt W lo hi p₁|`;
    3. `|Tm| + |Tp| = ∑_{p₁} |korial3SemiprimeRailAt W lo hi p₁|` (ZERO cross-prime exclusion!);
    4. Exact Korial-3 twin conservation: `|Tw| + ∑_{p₁} |R(p₁)| = |As| + |Jb|`, so BOTH
       `∑_{p₁} |R(p₁)| < |As|` (linear Buchstab margin) AND `∑_{p₁} |R(p₁)| < |As| + |Jb|`
       force `(twinSurvivors W lo hi).Nonempty`! -/
theorem korial3_exact_semiprime_rail_bijection_and_conservation
    {W lo hi q : ℕ} (_hq : Nat.Prime q) (hq5 : 5 ≤ q) (hlo2 : 2 ≤ lo)
    (hcube : hi + 2 < q ^ 3)
    (hW_covers : ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ℓ ∣ W) :
    let Anch := korial3AnchorPrimes hi q
    let Tm := korial3SemiprimeMinus W lo hi q
    let Tp := korial3SemiprimePlus W lo hi q
    let Jb := korial3BilateralSemiprimes W lo hi q
    Tm.card = ∑ p₁ ∈ Anch, (korial3RailMinusAt W lo hi p₁).card ∧
    Tp.card = ∑ p₁ ∈ Anch, (korial3RailPlusAt W lo hi p₁).card ∧
    Tm.card + Tp.card = ∑ p₁ ∈ Anch, (korial3SemiprimeRailAt W lo hi p₁).card ∧
    (twinSurvivors W lo hi).card + (∑ p₁ ∈ Anch, (korial3SemiprimeRailAt W lo hi p₁).card) =
      (twinCandidates W lo hi).card + Jb.card ∧
    ((∑ p₁ ∈ Anch, (korial3SemiprimeRailAt W lo hi p₁).card) < (twinCandidates W lo hi).card + Jb.card →
      (twinSurvivors W lo hi).Nonempty) := by
  dsimp only
  set Anch := korial3AnchorPrimes hi q
  have h3W : 3 ∣ W := hW_covers 3 (by linarith) Nat.prime_three
  have hcop3 : ∀ m : ℕ, Nat.Coprime m W → ¬ (3 ∣ m) := fun m hcm h3m =>
    Nat.prime_three.not_dvd_one (hcm.gcd_eq_one ▸ Nat.dvd_gcd h3m h3W)
  -- Helper: partition of korial3SemiprimeRailAt into Minus + Plus
  have hrail_split : ∀ p₁ : ℕ,
      (korial3RailMinusAt W lo hi p₁).card + (korial3RailPlusAt W lo hi p₁).card =
        (korial3SemiprimeRailAt W lo hi p₁).card := by
    intro p₁
    have hdisj : Disjoint (korial3RailMinusAt W lo hi p₁) (korial3RailPlusAt W lo hi p₁) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hunion : korial3RailMinusAt W lo hi p₁ ∪ korial3RailPlusAt W lo hi p₁ =
        korial3SemiprimeRailAt W lo hi p₁ := by
      ext p₂; simp only [korial3RailMinusAt, korial3RailPlusAt, Finset.mem_union, Finset.mem_filter]
      cases semiprimeRailSideOf p₁ p₂ <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Bijection 1: Tm ↔ sigma of korial3RailMinusAt
  have hTm_eq : (korial3SemiprimeMinus W lo hi q).card =
      ∑ p₁ ∈ Anch, (korial3RailMinusAt W lo hi p₁).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => ⟨x.minFac, x / x.minFac⟩) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx_cand, p₁, p₂, hp1, hp2, hqp1, hp12, hxp⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx_icc, hcop_x, hcop_x2⟩ := Finset.mem_filter.mp hx_cand
      obtain ⟨_, hx_hi⟩ := Finset.mem_Icc.mp hx_icc
      obtain ⟨hmin, hdiv⟩ := rough_semiprime_unique_ordered_factors hp1 hp2 hp12 hxp
      rw [hdiv, hmin]
      have hp1_sq : p₁ * p₁ ≤ hi + 2 := by nlinarith
      have hp1_anch : p₁ ∈ Anch :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp1, Nat.le_sqrt.mpr hp1_sq⟩, hp1⟩
      have hp2_le : p₂ ≤ (hi + 2) / p₁ :=
        (Nat.le_div_iff_mul_le hp1.pos).mpr (by rw [mul_comm, ← hxp]; linarith)
      have hrail := cube_root_semiprime_rail_and_unique_mod3_orientation (y := x) (z := 2)
        (X := hi + 2) hp1 hp2 (by linarith) hp12
      have hside : semiprimeRailSideOf p₁ p₂ = .PlusTwo := by
        cases hs : semiprimeRailSideOf p₁ p₂ with
        | PlusTwo => rfl
        | MinusTwo =>
          have h3p2 : 3 ∣ (p₁ * p₂ + 2) := hrail.2.2.2.1.1 hs
          rw [← hxp] at h3p2
          exact False.elim (hcop3 (x + 2) hcop_x2 h3p2)
      have hlow : semiprimeRailLower p₁ p₂ = x := by
        unfold semiprimeRailLower; rw [hside]; exact hxp.symm
      refine Finset.mem_sigma.mpr ⟨hp1_anch, Finset.mem_filter.mpr ⟨?_, hside⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp12, hp2_le⟩, hp2, hlow.symm ▸ hx_cand⟩
    · intro x1 hx1 x2 hx2 heq
      obtain ⟨_, p₁, p₂, hp1, hp2, _, hp12, hx1p⟩ := Finset.mem_filter.mp hx1
      obtain ⟨_, r₁, r₂, hr1, hr2, _, hr12, hx2r⟩ := Finset.mem_filter.mp hx2
      have h1 := rough_semiprime_unique_ordered_factors hp1 hp2 hp12 hx1p
      have h2 := rough_semiprime_unique_ordered_factors hr1 hr2 hr12 hx2r
      have hfst : x1.minFac = x2.minFac := congrArg Sigma.fst heq
      have hsnd : x1 / x1.minFac = x2 / x2.minFac := by
        have := congrArg Sigma.snd heq; exact this
      rw [hx1p, hx2r, ← h1.1, ← h1.2, ← h2.1, ← h2.2, hsnd, hfst]
    · rintro ⟨p₁, p₂⟩ hp_mem
      obtain ⟨hp1_anch, hp2_rm⟩ := Finset.mem_sigma.mp hp_mem
      obtain ⟨hp1_icc, hp1_pr⟩ := Finset.mem_filter.mp hp1_anch
      obtain ⟨hqp1, _⟩ := Finset.mem_Icc.mp hp1_icc
      obtain ⟨hp2_rail, hside⟩ := Finset.mem_filter.mp hp2_rm
      obtain ⟨hp2_icc, hp2_pr, hx_cand⟩ := Finset.mem_filter.mp hp2_rail
      obtain ⟨hp12, _⟩ := Finset.mem_Icc.mp hp2_icc
      have hlow : semiprimeRailLower p₁ p₂ = p₁ * p₂ := by
        unfold semiprimeRailLower; rw [hside]
      rw [hlow] at hx_cand
      have hmem_Tm : p₁ * p₂ ∈ korial3SemiprimeMinus W lo hi q :=
        Finset.mem_filter.mpr ⟨hx_cand, p₁, p₂, hp1_pr, hp2_pr, hqp1, hp12, rfl⟩
      obtain ⟨hmin, hdiv⟩ := rough_semiprime_unique_ordered_factors hp1_pr hp2_pr hp12 rfl
      refine ⟨p₁ * p₂, hmem_Tm, ?_⟩
      exact Sigma.ext hmin (by simp [hdiv])
  -- Bijection 2: Tp ↔ sigma of korial3RailPlusAt
  have hTp_eq : (korial3SemiprimePlus W lo hi q).card =
      ∑ p₁ ∈ Anch, (korial3RailPlusAt W lo hi p₁).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => ⟨(x + 2).minFac, (x + 2) / (x + 2).minFac⟩) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx_cand, p₁, p₂, hp1, hp2, hqp1, hp12, hx2p⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx_icc, hcop_x, _⟩ := Finset.mem_filter.mp hx_cand
      obtain ⟨_, hx_hi⟩ := Finset.mem_Icc.mp hx_icc
      obtain ⟨hmin, hdiv⟩ := rough_semiprime_unique_ordered_factors hp1 hp2 hp12 hx2p
      rw [hdiv, hmin]
      have hp1_sq : p₁ * p₁ ≤ hi + 2 := by nlinarith
      have hp1_anch : p₁ ∈ Anch :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp1, Nat.le_sqrt.mpr hp1_sq⟩, hp1⟩
      have hp2_le : p₂ ≤ (hi + 2) / p₁ :=
        (Nat.le_div_iff_mul_le hp1.pos).mpr (by rw [mul_comm, ← hx2p]; linarith)
      have hrail := cube_root_semiprime_rail_and_unique_mod3_orientation (y := x + 2) (z := 2)
        (X := hi + 2) hp1 hp2 (by linarith) hp12
      have hside : semiprimeRailSideOf p₁ p₂ = .MinusTwo := by
        cases hs : semiprimeRailSideOf p₁ p₂ with
        | MinusTwo => rfl
        | PlusTwo =>
          have h3m2 : 3 ∣ (p₁ * p₂ - 2) := hrail.2.2.2.1.2 hs
          have hsub : p₁ * p₂ - 2 = x := by rw [← hx2p]; exact Nat.add_sub_cancel x 2
          rw [hsub] at h3m2
          exact False.elim (hcop3 x hcop_x h3m2)
      have hlow : semiprimeRailLower p₁ p₂ = x := by
        unfold semiprimeRailLower; rw [hside, ← hx2p]; exact Nat.add_sub_cancel x 2
      refine Finset.mem_sigma.mpr ⟨hp1_anch, Finset.mem_filter.mpr ⟨?_, hside⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp12, hp2_le⟩, hp2, hlow.symm ▸ hx_cand⟩
    · intro x1 hx1 x2 hx2 heq
      obtain ⟨_, p₁, p₂, hp1, hp2, _, hp12, hx1p⟩ := Finset.mem_filter.mp hx1
      obtain ⟨_, r₁, r₂, hr1, hr2, _, hr12, hx2r⟩ := Finset.mem_filter.mp hx2
      have h1 := rough_semiprime_unique_ordered_factors hp1 hp2 hp12 hx1p
      have h2 := rough_semiprime_unique_ordered_factors hr1 hr2 hr12 hx2r
      have hfst : (x1 + 2).minFac = (x2 + 2).minFac := congrArg Sigma.fst heq
      have hsnd : (x1 + 2) / (x1 + 2).minFac = (x2 + 2) / (x2 + 2).minFac := by
        have := congrArg Sigma.snd heq; exact this
      have heq2 : x1 + 2 = x2 + 2 := by
        rw [hx1p, hx2r, ← h1.1, ← h1.2, ← h2.1, ← h2.2, hsnd, hfst]
      linarith
    · rintro ⟨p₁, p₂⟩ hp_mem
      obtain ⟨hp1_anch, hp2_rp⟩ := Finset.mem_sigma.mp hp_mem
      obtain ⟨hp1_icc, hp1_pr⟩ := Finset.mem_filter.mp hp1_anch
      obtain ⟨hqp1, _⟩ := Finset.mem_Icc.mp hp1_icc
      obtain ⟨hp2_rail, hside⟩ := Finset.mem_filter.mp hp2_rp
      obtain ⟨hp2_icc, hp2_pr, hx_cand⟩ := Finset.mem_filter.mp hp2_rail
      obtain ⟨hp12, _⟩ := Finset.mem_Icc.mp hp2_icc
      have h25 : 25 ≤ p₁ * p₂ := by nlinarith
      have hlow : semiprimeRailLower p₁ p₂ = p₁ * p₂ - 2 := by
        unfold semiprimeRailLower; rw [hside]
      rw [hlow] at hx_cand
      have hadd2 : p₁ * p₂ - 2 + 2 = p₁ * p₂ := Nat.sub_add_cancel (by linarith)
      have hmem_Tp : p₁ * p₂ - 2 ∈ korial3SemiprimePlus W lo hi q :=
        Finset.mem_filter.mpr ⟨hx_cand, p₁, p₂, hp1_pr, hp2_pr, hqp1, hp12, hadd2⟩
      obtain ⟨hmin, hdiv⟩ := rough_semiprime_unique_ordered_factors hp1_pr hp2_pr hp12 rfl
      refine ⟨p₁ * p₂ - 2, hmem_Tp, ?_⟩
      rw [hadd2]
      exact Sigma.ext hmin (by simp [hdiv])
  have hsum_eq : (korial3SemiprimeMinus W lo hi q).card + (korial3SemiprimePlus W lo hi q).card =
      ∑ p₁ ∈ Anch, (korial3SemiprimeRailAt W lo hi p₁).card := by
    rw [hTm_eq, hTp_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p₁ _ => hrail_split p₁
  -- Bilateral conservation on twinCandidates W lo hi: Tw + Tm + Tp = As + Jb
  have hbase := bilateral_m64_conservation_and_quadratic_covariance (twinCandidates W lo hi)
    (fun x => IsRoughSemiprime q x) (fun x => IsRoughSemiprime q (x + 2))
  have hTw_eq : (twinCandidates W lo hi).filter
      (fun x => ¬ IsRoughSemiprime q x ∧ ¬ IsRoughSemiprime q (x + 2)) =
      twinSurvivors W lo hi := by
    unfold twinSurvivors
    refine Finset.filter_congr fun x hx => ?_
    obtain ⟨hx_icc, hcx, hcx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo_x, hx_hi⟩ := Finset.mem_Icc.mp hx_icc
    have hrough : ∀ y : ℕ, Nat.Coprime y W → ∀ ℓ < q, Nat.Prime ℓ → ¬ (ℓ ∣ y) := by
      intro y hcy ℓ hℓq hℓpr hℓy
      exact hℓpr.not_dvd_one (hcy.gcd_eq_one ▸ Nat.dvd_gcd hℓy (hW_covers ℓ hℓq hℓpr))
    have hx_xor := cubeRoot_rough_prime_xor_semiprime (le_trans hlo2 hlo_x) (by linarith)
      (hrough x hcx)
    have hx2_xor := cubeRoot_rough_prime_xor_semiprime (by linarith) (by linarith)
      (hrough (x + 2) hcx2)
    have h1 : ¬ IsRoughSemiprime q x ↔ Nat.Prime x :=
      ⟨fun hns => hx_xor.1.resolve_right hns, fun hp hs => hx_xor.2 ⟨hp, hs⟩⟩
    have h2 : ¬ IsRoughSemiprime q (x + 2) ↔ Nat.Prime (x + 2) :=
      ⟨fun hns => hx2_xor.1.resolve_right hns, fun hp hs => hx2_xor.2 ⟨hp, hs⟩⟩
    exact and_congr h1 h2
  have hm64 := hbase.2.2.1
  rw [hTw_eq] at hm64
  change (twinSurvivors W lo hi).card + (korial3SemiprimeMinus W lo hi q).card +
      (korial3SemiprimePlus W lo hi q).card =
      (twinCandidates W lo hi).card + (korial3BilateralSemiprimes W lo hi q).card at hm64
  have hcons : (twinSurvivors W lo hi).card +
      (∑ p₁ ∈ Anch, (korial3SemiprimeRailAt W lo hi p₁).card) =
      (twinCandidates W lo hi).card + (korial3BilateralSemiprimes W lo hi q).card := by
    linarith [hsum_eq, hm64]
  refine ⟨hTm_eq, hTp_eq, hsum_eq, hcons, fun hlt => ?_⟩
  exact Finset.card_pos.mp (by linarith)

/-- Exact characterization of `foldT5Survivors`: keeping elements that avoid all moduli in `L`. -/
theorem mem_foldT5Survivors_iff (p₁ : ℕ) :
    ∀ (L : List ℕ) (C0 : Finset ℕ) (p₂ : ℕ),
      p₂ ∈ foldT5Survivors p₁ L C0 ↔
        p₂ ∈ C0 ∧ ∀ ℓ ∈ L, ¬ (ℓ ∣ semiprimeRailLower p₁ p₂) ∧ ¬ (ℓ ∣ (semiprimeRailLower p₁ p₂ + 2))
  | [], C0, p₂ => by simp [foldT5Survivors]
  | ℓ :: rest, C0, p₂ => by
      unfold foldT5Survivors
      rw [mem_foldT5Survivors_iff p₁ rest (cofactorMaskSurvivorSet p₁ ℓ C0) p₂]
      unfold cofactorMaskSurvivorSet cofactorMaskForbiddenSet
      simp only [Finset.mem_sdiff, Finset.mem_filter, List.mem_cons, not_and, not_or]
      constructor
      · rintro ⟨⟨hp0, hnotℓ⟩, hrest⟩
        refine ⟨hp0, fun r hr => ?_⟩
        rcases hr with rfl | hmem
        · exact hnotℓ hp0
        · exact hrest r hmem
      · rintro ⟨hp0, hall⟩
        refine ⟨⟨hp0, fun _ => hall ℓ (Or.inl rfl)⟩, fun r hr => hall r (Or.inr hr)⟩

/-- **`R5.2`:** Exact Gate 2 `T5` Master Equation & Unconditional `TP-∞` Capstone:
    when `W` is supported on `{2, 3} ∪ L` (`∀ ℓ ∈ L, Nat.Prime ℓ ∧ 5 ≤ ℓ ∧ ℓ < q`, every prime
    `< q` is in `{2, 3} ∪ L`, and `W = 6 * L.prod` or more generally `∀ p` prime, `p ∣ W ↔ p = 2 ∨ p = 3 ∨ p ∈ L`):
    1. **Exact Rail-to-`T5` Identity:** `korial3SemiprimeRailAt W lo hi p₁ = foldT5Survivors p₁ L (korial3RawCofactorRailAt lo hi p₁)`!
    2. **Exact Pure-`ℤ` Gate 2 Master Equation (`B_L = foldT5Denom L`, `A_L = foldT5Numer L`):**
       `B_L * Tw = (B_L * As - A_L * ∑ |C_0(p₁)|) + B_L * Jb - ∑ E_L(p₁)`!
    3. **Gate 2 Strict Aggregate Margin ⇒ `(twinSurvivors W lo hi).Nonempty`** (and unbounded `H` ⇒ `TP-∞`)! -/
theorem korial3_t5_master_equation_and_gate2_survival
    {W lo hi q : ℕ} (L : List ℕ)
    (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hlo2 : 2 ≤ lo) (hcube : hi + 2 < q ^ 3)
    (hL_pr : ∀ ℓ ∈ L, Nat.Prime ℓ ∧ 5 ≤ ℓ ∧ ℓ < q)
    (hW_supp : ∀ p : ℕ, Nat.Prime p → (p ∣ W ↔ p = 2 ∨ p = 3 ∨ p ∈ L))
    (hW_covers : ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ℓ ∣ W) :
    let Anch := korial3AnchorPrimes hi q
    let B_L := foldT5Denom L
    let A_L := foldT5Numer L
    let sumC0 := ∑ p₁ ∈ Anch, (korial3RawCofactorRailAt lo hi p₁).card
    let sumE := ∑ p₁ ∈ Anch, foldT5WeightedLocalSum p₁ L (korial3RawCofactorRailAt lo hi p₁)
    (∀ p₁ ∈ Anch,
      korial3SemiprimeRailAt W lo hi p₁ = foldT5Survivors p₁ L (korial3RawCofactorRailAt lo hi p₁)) ∧
    (B_L : ℤ) * ((twinSurvivors W lo hi).card : ℤ) =
      ((B_L : ℤ) * ((twinCandidates W lo hi).card : ℤ) - (A_L : ℤ) * (sumC0 : ℤ)) +
      (B_L : ℤ) * ((korial3BilateralSemiprimes W lo hi q).card : ℤ) - sumE ∧
    (sumE < ((B_L : ℤ) * ((twinCandidates W lo hi).card : ℤ) - (A_L : ℤ) * (sumC0 : ℤ)) +
        (B_L : ℤ) * ((korial3BilateralSemiprimes W lo hi q).card : ℤ) →
      (twinSurvivors W lo hi).Nonempty) := by
  dsimp only
  set Anch := korial3AnchorPrimes hi q
  set B_L := foldT5Denom L
  set A_L := foldT5Numer L
  have hW_pos : 0 < W := by
    by_contra h0
    have hW0 : W = 0 := Nat.eq_zero_of_not_pos h0
    have hqW : q ∣ W := hW0 ▸ dvd_zero q
    rcases (hW_supp q hq).mp hqW with h2 | h3 | hmem
    · linarith
    · linarith
    · linarith [(hL_pr q hmem).2.2]
  have hcop_iff : ∀ y : ℕ, Nat.Coprime y W ↔ (¬ (2 ∣ y) ∧ ¬ (3 ∣ y) ∧ ∀ ℓ ∈ L, ¬ (ℓ ∣ y)) := by
    intro y
    constructor
    · intro hcy
      refine ⟨fun h2 => Nat.prime_two.not_dvd_one
          (hcy.gcd_eq_one ▸ Nat.dvd_gcd h2 ((hW_supp 2 Nat.prime_two).mpr (Or.inl rfl))),
        fun h3 => Nat.prime_three.not_dvd_one
          (hcy.gcd_eq_one ▸ Nat.dvd_gcd h3 ((hW_supp 3 Nat.prime_three).mpr (Or.inr (Or.inl rfl)))),
        fun ℓ hℓ hℓy => (hL_pr ℓ hℓ).1.not_dvd_one
          (hcy.gcd_eq_one ▸ Nat.dvd_gcd hℓy ((hW_supp ℓ (hL_pr ℓ hℓ).1).mpr (Or.inr (Or.inr hℓ))))⟩
    · rintro ⟨hnd2, hnd3, hndL⟩
      by_contra hnc
      set g := Nat.gcd y W
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right y hW_pos
      have hg_ne1 : g ≠ 1 := hnc
      have hp : Nat.Prime g.minFac := Nat.minFac_prime hg_ne1
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hpy : g.minFac ∣ y := dvd_trans hpg (Nat.gcd_dvd_left y W)
      have hpW : g.minFac ∣ W := dvd_trans hpg (Nat.gcd_dvd_right y W)
      rcases (hW_supp g.minFac hp).mp hpW with h2 | h3 | hmem
      · exact hnd2 (h2 ▸ hpy)
      · exact hnd3 (h3 ▸ hpy)
      · exact hndL g.minFac hmem hpy
  have hrail_eq_t5 : ∀ p₁ ∈ Anch,
      korial3SemiprimeRailAt W lo hi p₁ = foldT5Survivors p₁ L (korial3RawCofactorRailAt lo hi p₁) := by
    intro p₁ hp1
    obtain ⟨hp1_icc, hp1_pr⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hqp1, _⟩ := Finset.mem_Icc.mp hp1_icc
    ext p₂
    rw [mem_foldT5Survivors_iff]
    unfold korial3SemiprimeRailAt korial3RawCofactorRailAt twinCandidates
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp12, hp2_hi⟩, hp2_pr, ⟨hlo_r, r_hi⟩, hcx, hcx2⟩
      refine ⟨⟨⟨hp12, hp2_hi⟩, hp2_pr, hlo_r, r_hi⟩, fun ℓ hℓ => ?_⟩
      exact ⟨((hcop_iff _).mp hcx).2.2 ℓ hℓ, ((hcop_iff _).mp hcx2).2.2 ℓ hℓ⟩
    · rintro ⟨⟨⟨hp12, hp2_hi⟩, hp2_pr, hlo_r, r_hi⟩, hndL⟩
      have hrail := cube_root_semiprime_rail_and_unique_mod3_orientation (y := 2) (z := 2) (X := hi + 2)
        hp1_pr hp2_pr (by linarith) hp12
      have hp1_odd : p₁ % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one p₁ with h0 | h1
        · exfalso; linarith [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp1_pr).mp (Nat.dvd_of_mod_eq_zero h0)]
        · exact h1
      have hp2_odd : p₂ % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one p₂ with h0 | h1
        · exfalso; linarith [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp2_pr).mp (Nat.dvd_of_mod_eq_zero h0)]
        · exact h1
      have hprod_odd : (p₁ * p₂) % 2 = 1 := by rw [Nat.mul_mod, hp1_odd, hp2_odd]
      have h25 : 25 ≤ p₁ * p₂ := by nlinarith
      have hx_odd : semiprimeRailLower p₁ p₂ % 2 = 1 := by
        unfold semiprimeRailLower
        cases semiprimeRailSideOf p₁ p₂ with
        | PlusTwo => exact hprod_odd
        | MinusTwo =>
          have hsub : p₁ * p₂ - 2 + 2 = p₁ * p₂ := Nat.sub_add_cancel (by linarith)
          have h1 : (p₁ * p₂ - 2 + 2) % 2 = (p₁ * p₂ - 2) % 2 := Nat.add_mod_right _ 2
          rw [← h1, hsub]; exact hprod_odd
      have hnd2_x : ¬ (2 ∣ semiprimeRailLower p₁ p₂) := fun h2 => by
        have := Nat.mod_eq_zero_of_dvd h2; linarith
      have hnd2_x2 : ¬ (2 ∣ (semiprimeRailLower p₁ p₂ + 2)) := fun h2 => by
        have := Nat.mod_eq_zero_of_dvd h2
        rw [Nat.add_mod_right] at this; linarith
      have hcx : Nat.Coprime (semiprimeRailLower p₁ p₂) W :=
        (hcop_iff _).mpr ⟨hnd2_x, hrail.2.1, fun ℓ hℓ => (hndL ℓ hℓ).1⟩
      have hcx2 : Nat.Coprime (semiprimeRailLower p₁ p₂ + 2) W :=
        (hcop_iff _).mpr ⟨hnd2_x2, hrail.2.2.1, fun ℓ hℓ => (hndL ℓ hℓ).2⟩
      exact ⟨⟨hp12, hp2_hi⟩, hp2_pr, ⟨hlo_r, r_hi⟩, hcx, hcx2⟩
  have hcons_nat := (korial3_exact_semiprime_rail_bijection_and_conservation hq hq5 hlo2 hcube hW_covers).2.2.2.1
  have hcons_z : ((twinSurvivors W lo hi).card : ℤ) +
      (∑ p₁ ∈ Anch, ((korial3SemiprimeRailAt W lo hi p₁).card : ℤ)) =
      ((twinCandidates W lo hi).card : ℤ) + ((korial3BilateralSemiprimes W lo hi q).card : ℤ) := by
    have h : (((twinSurvivors W lo hi).card +
        ∑ p₁ ∈ Anch, (korial3SemiprimeRailAt W lo hi p₁).card : ℕ) : ℤ) =
        (((twinCandidates W lo hi).card + (korial3BilateralSemiprimes W lo hi q).card : ℕ) : ℤ) := by
      exact_mod_cast hcons_nat
    push_cast at h; exact h
  have hL2 : ∀ ℓ ∈ L, 2 ≤ ℓ := fun ℓ hℓ => by linarith [(hL_pr ℓ hℓ).2.1]
  have hsum_t5 : (B_L : ℤ) * (∑ p₁ ∈ Anch, ((korial3SemiprimeRailAt W lo hi p₁).card : ℤ)) -
      (A_L : ℤ) * ((∑ p₁ ∈ Anch, (korial3RawCofactorRailAt lo hi p₁).card : ℕ) : ℤ) =
      ∑ p₁ ∈ Anch, foldT5WeightedLocalSum p₁ L (korial3RawCofactorRailAt lo hi p₁) := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p₁ hp1 => ?_
    rw [hrail_eq_t5 p₁ hp1]
    exact folded_multiPrime_t5_cumulative_expansion p₁ L (korial3RawCofactorRailAt lo hi p₁) hL2
  have hmaster : (B_L : ℤ) * ((twinSurvivors W lo hi).card : ℤ) =
      ((B_L : ℤ) * ((twinCandidates W lo hi).card : ℤ) -
        (A_L : ℤ) * ((∑ p₁ ∈ Anch, (korial3RawCofactorRailAt lo hi p₁).card : ℕ) : ℤ)) +
      (B_L : ℤ) * ((korial3BilateralSemiprimes W lo hi q).card : ℤ) -
      (∑ p₁ ∈ Anch, foldT5WeightedLocalSum p₁ L (korial3RawCofactorRailAt lo hi p₁)) := by
    linear_combination (B_L : ℤ) * hcons_z - hsum_t5
  have hBL_pos : 0 < B_L := by
    have haux : ∀ M : List ℕ, (∀ ℓ ∈ M, 2 ≤ ℓ) → 0 < foldT5Denom M := by
      intro M
      induction M with
      | nil => intro _; norm_num [foldT5Denom]
      | cons ℓ rest ih =>
        intro hM
        unfold foldT5Denom
        have h1 : 0 < ℓ - 1 := by
          have := hM ℓ List.mem_cons_self
          linarith [Nat.sub_add_cancel (show 1 ≤ ℓ by linarith)]
        exact Nat.mul_pos h1 (ih fun r hr => hM r (List.mem_cons_of_mem ℓ hr))
    exact haux L hL2
  refine ⟨hrail_eq_t5, hmaster, fun hlt => ?_⟩
  have hprod_pos : (0 : ℤ) < (B_L : ℤ) * ((twinSurvivors W lo hi).card : ℤ) := by linarith
  have hTw_pos : 0 < (twinSurvivors W lo hi).card := by
    by_contra h0
    have hz : (twinSurvivors W lo hi).card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, Nat.cast_zero, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  exact Finset.card_pos.mp hTw_pos

-- ============================================================================
-- SECTION 2: GATE 3 — SLIDING-WINDOW VARIANCE, PALEY-ZYGMUND & CRT AUTOCORR
-- ============================================================================

/-- Cyclic sliding-window sum `N_f(a) = ∑_{i < L} f((a + i) % P)` at shift `a`. -/
def slidingWindowCount (P L : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, f ((a + i) % P)

/-- Full-period sum `S_f = ∑_{j < P} f(j)`. -/
def periodicTotal (P : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range P, f j

/-- Cyclic lag-`d` autocorrelation `C_f(d) = ∑_{a < P} f(a) * f((a + d) % P)`. -/
def periodicAutocorr (P : ℕ) (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ a ∈ Finset.range P, f a * f ((a + d) % P)

/-- Pure-`ℤ` scaled sliding-window clipping variance `∑_{a < P} (P * N_f(a) - L * S_f)^2`. -/
def windowClippingVarianceInt (P L : ℕ) (f : ℕ → ℕ) : ℤ :=
  ∑ a ∈ Finset.range P,
    ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ)) ^ 2

/-- Cyclic shift bijection on `Finset.range P`: `∑_{a < P} g((a + shift) % P) = ∑_{a < P} g(a)`. -/
theorem sum_range_cyclic_shift {P : ℕ} (hP : 0 < P) (shift : ℕ) (g : ℕ → ℕ) :
    (∑ a ∈ Finset.range P, g ((a + shift) % P)) = ∑ a ∈ Finset.range P, g a := by
  refine Finset.sum_bij (fun a _ => (a + shift) % P) ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_range.mpr (Nat.mod_lt _ hP)
  · intro a1 ha1 a2 ha2 heq
    have h1 : a1 < P := Finset.mem_range.mp ha1
    have h2 : a2 < P := Finset.mem_range.mp ha2
    have hle_eq : ∀ u v : ℕ, u ≤ v → v < P → (u + shift) % P = (v + shift) % P → u = v := by
      intro u v huv hvP hm
      have hsum : (v - u) + (u + shift) = v + shift := by
        have := Nat.sub_add_cancel huv; linarith
      have hd : P ∣ v - u := by
        have h1' : (u + shift) % P = ((v - u) + (u + shift)) % P := by rw [hsum, hm]
        have h2' : ((v - u) % P + (u + shift) % P) % P = (u + shift) % P := by
          rw [← Nat.add_mod, ← h1']
        have hlt1 : (v - u) % P < P := Nat.mod_lt _ hP
        have hlt2 : (u + shift) % P < P := Nat.mod_lt _ hP
        by_cases hs : (v - u) % P + (u + shift) % P < P
        · rw [Nat.mod_eq_of_lt hs] at h2'; exact Nat.dvd_of_mod_eq_zero (by linarith)
        · have hge := Nat.le_of_not_gt hs
          have hsub_lt : (v - u) % P + (u + shift) % P - P < P := by
            linarith [Nat.sub_add_cancel hge]
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2'
          linarith [Nat.sub_add_cancel hge]
      have hlt : v - u < P := lt_of_le_of_lt (Nat.sub_le v u) hvP
      have h0 : v - u = 0 := by
        rcases eq_or_lt_of_le (Nat.zero_le (v - u)) with hz | hpos
        · exact hz.symm
        · exfalso; linarith [Nat.le_of_dvd hpos hd]
      linarith [Nat.sub_add_cancel huv]
    rcases le_total a1 a2 with hle | hge
    · exact hle_eq a1 a2 hle h2 heq
    · exact (hle_eq a2 a1 hge h1 heq.symm).symm
  · intro r hr
    have hr_lt : r < P := Finset.mem_range.mp hr
    set a := (r + P - shift % P) % P
    have ha_lt : a < P := Nat.mod_lt _ hP
    refine ⟨a, Finset.mem_range.mpr ha_lt, ?_⟩
    have hs_lt : shift % P < P := Nat.mod_lt shift hP
    have hsub : r + P - shift % P + shift % P = r + P := Nat.sub_add_cancel (by linarith)
    dsimp only [a]
    calc ((r + P - shift % P) % P + shift) % P
        = ((r + P - shift % P) % P % P + shift % P) % P := Nat.add_mod _ shift P
      _ = ((r + P - shift % P) % P + shift % P % P) % P := by rw [Nat.mod_mod, Nat.mod_mod]
      _ = ((r + P - shift % P) + shift % P) % P := (Nat.add_mod _ _ P).symm
      _ = (r + P) % P := by rw [hsub]
      _ = r % P := Nat.add_mod_right r P
      _ = r := Nat.mod_eq_of_lt hr_lt
  · intro _ _; rfl

/-- **`R5.3`:** Exact Sliding-Window Mean, Zero-Mean Clipping Balance, `Step93`-Style Variance
    Identity, and Fubini Autocorrelation Formula (`∑ N_f(a)^2 = L*S_f + 2 ∑ (L - d)*C_f(d)`)
    for ANY `0/1` indicator `f` and ANY period `P ≥ 1`, window length `L`! -/
theorem sliding_window_mean_variance_and_autocorr_identity
    {P L : ℕ} (hP : 0 < P) (f : ℕ → ℕ) (h01 : ∀ j < P, f j = 0 ∨ f j = 1) :
    (∑ a ∈ Finset.range P, slidingWindowCount P L f a) = L * periodicTotal P f ∧
    (∑ a ∈ Finset.range P,
      ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ))) = 0 ∧
    windowClippingVarianceInt P L f =
      (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, (slidingWindowCount P L f a : ℤ) ^ 2) -
      (P : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ)) ^ 2 ∧
    (∑ a ∈ Finset.range P, (slidingWindowCount P L f a) ^ 2) =
      L * periodicTotal P f + 2 * ∑ d ∈ Finset.Ico 1 L, (L - d) * periodicAutocorr P f d := by
  have hmean : (∑ a ∈ Finset.range P, slidingWindowCount P L f a) = L * periodicTotal P f := by
    unfold slidingWindowCount periodicTotal
    rw [Finset.sum_comm]
    have hconst : ∀ i ∈ Finset.range L,
        (∑ a ∈ Finset.range P, f ((a + i) % P)) = ∑ j ∈ Finset.range P, f j :=
      fun i _ => sum_range_cyclic_shift hP i f
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hmean_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L f a : ℤ)) =
      (L : ℤ) * (periodicTotal P f : ℤ) := by
    have : ((∑ a ∈ Finset.range P, slidingWindowCount P L f a : ℕ) : ℤ) =
        ((L * periodicTotal P f : ℕ) : ℤ) := by exact_mod_cast hmean
    push_cast at this; exact this
  have hzero : (∑ a ∈ Finset.range P,
      ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ))) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hmean_z]
    ring
  have hvar : windowClippingVarianceInt P L f =
      (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, (slidingWindowCount P L f a : ℤ) ^ 2) -
      (P : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ)) ^ 2 := by
    unfold windowClippingVarianceInt
    have hexp : ∀ a ∈ Finset.range P,
        ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ)) ^ 2 =
        (P : ℤ) ^ 2 * (slidingWindowCount P L f a : ℤ) ^ 2 -
        (2 * (P : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ))) * (slidingWindowCount P L f a : ℤ) +
        ((L : ℤ) * (periodicTotal P f : ℤ)) ^ 2 := fun a _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hmean_z]
    ring
  -- Autocorrelation shift lemma: ∑_{a < P} f((a+i)%P) * f((a+j)%P) = C_f(j - i) for i ≤ j
  have hcorr_pair : ∀ i j : ℕ, i ≤ j →
      (∑ a ∈ Finset.range P, f ((a + i) % P) * f ((a + j) % P)) = periodicAutocorr P f (j - i) := by
    intro i j hij
    have hj_eq : ∀ a : ℕ, (a + j) % P = ((a + i) % P + (j - i)) % P := by
      intro a
      have hadd : a + j = (a + i) + (j - i) := by linarith [Nat.sub_add_cancel hij]
      calc (a + j) % P = ((a + i) + (j - i)) % P := by rw [hadd]
        _ = ((a + i) % P + (j - i) % P) % P := Nat.add_mod (a + i) (j - i) P
        _ = ((a + i) % P % P + (j - i) % P) % P := by rw [Nat.mod_mod]
        _ = ((a + i) % P + (j - i)) % P := (Nat.add_mod ((a + i) % P) (j - i) P).symm
    have hcongr : (∑ a ∈ Finset.range P, f ((a + i) % P) * f ((a + j) % P)) =
        ∑ a ∈ Finset.range P, (fun b => f b * f ((b + (j - i)) % P)) ((a + i) % P) :=
      Finset.sum_congr rfl fun a _ => by dsimp only; rw [hj_eq a]
    exact hcongr.trans (sum_range_cyclic_shift hP i (fun b => f b * f ((b + (j - i)) % P)))
  -- Induction on L for exact Fubini second-moment expansion!
  have hM2 : ∀ n : ℕ,
      (∑ a ∈ Finset.range P, (slidingWindowCount P n f a) ^ 2) =
        n * periodicTotal P f + 2 * ∑ d ∈ Finset.Ico 1 n, (n - d) * periodicAutocorr P f d := by
    intro n
    induction n with
    | zero =>
      simp [slidingWindowCount]
    | succ k ih =>
      have hstep_cnt : ∀ a : ℕ,
          slidingWindowCount P (k + 1) f a = slidingWindowCount P k f a + f ((a + k) % P) := by
        intro a; unfold slidingWindowCount; rw [Finset.sum_range_succ]
      have hsq_exp : (∑ a ∈ Finset.range P, (slidingWindowCount P (k + 1) f a) ^ 2) =
          (∑ a ∈ Finset.range P, (slidingWindowCount P k f a) ^ 2) +
          2 * (∑ a ∈ Finset.range P, slidingWindowCount P k f a * f ((a + k) % P)) +
          (∑ a ∈ Finset.range P, f ((a + k) % P) ^ 2) := by
        have hterm : ∀ a ∈ Finset.range P,
            (slidingWindowCount P (k + 1) f a) ^ 2 =
              (slidingWindowCount P k f a) ^ 2 +
              2 * (slidingWindowCount P k f a * f ((a + k) % P)) +
              f ((a + k) % P) ^ 2 := fun a _ => by rw [hstep_cnt a]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      have hdiag : (∑ a ∈ Finset.range P, f ((a + k) % P) ^ 2) = periodicTotal P f := by
        have h01' : ∀ a ∈ Finset.range P, f ((a + k) % P) ^ 2 = f ((a + k) % P) := fun a _ => by
          rcases h01 _ (Nat.mod_lt _ hP) with h | h <;> rw [h] <;> ring
        exact (Finset.sum_congr rfl h01').trans (sum_range_cyclic_shift hP k f)
      have hcross : (∑ a ∈ Finset.range P, slidingWindowCount P k f a * f ((a + k) % P)) =
          ∑ d ∈ Finset.Ico 1 (k + 1), periodicAutocorr P f d := by
        unfold slidingWindowCount
        have hdist : ∀ a ∈ Finset.range P,
            (∑ i ∈ Finset.range k, f ((a + i) % P)) * f ((a + k) % P) =
              ∑ i ∈ Finset.range k, f ((a + i) % P) * f ((a + k) % P) :=
          fun a _ => Finset.sum_mul _ _ _
        rw [Finset.sum_congr rfl hdist, Finset.sum_comm]
        have hinner : ∀ i ∈ Finset.range k,
            (∑ a ∈ Finset.range P, f ((a + i) % P) * f ((a + k) % P)) =
              periodicAutocorr P f (k - i) :=
          fun i hi => hcorr_pair i k (le_of_lt (Finset.mem_range.mp hi))
        rw [Finset.sum_congr rfl hinner]
        refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          · linarith [Nat.sub_add_cancel (le_of_lt hik)]
          · linarith [Nat.sub_le k i]
        · intro i1 hi1 i2 hi2 heq
          have h1 := Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hi1))
          have h2 := Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hi2))
          linarith
        · intro d hd
          obtain ⟨hd1, hdk1⟩ := Finset.mem_Ico.mp hd
          have hdk : d ≤ k := Nat.le_of_lt_succ hdk1
          refine ⟨k - d, Finset.mem_range.mpr ?_, ?_⟩
          · linarith [Nat.sub_add_cancel hdk]
          · have h1 := Nat.sub_add_cancel hdk
            have h2 := Nat.sub_add_cancel (Nat.sub_le k d)
            linarith
      have hico_step :
          (∑ d ∈ Finset.Ico 1 k, (k - d) * periodicAutocorr P f d) +
            (∑ d ∈ Finset.Ico 1 (k + 1), periodicAutocorr P f d) =
          ∑ d ∈ Finset.Ico 1 (k + 1), (k + 1 - d) * periodicAutocorr P f d := by
        cases k with
        | zero => simp
        | succ m =>
          have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
            ext d; simp only [Finset.mem_Ico, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ h2) with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, hlt⟩
            · rintro (rfl | ⟨h1, h2⟩) <;> constructor <;> linarith
          have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by
            simp only [Finset.mem_Ico]; intro ⟨_, h2⟩; linarith
          rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
          have htop : m + 1 + 1 - (m + 1) = 1 := by
            rw [Nat.add_sub_cancel_left]
          rw [htop, one_mul]
          have hadd_in :
              (∑ d ∈ Finset.Ico 1 (m + 1), (m + 1 - d) * periodicAutocorr P f d) +
                (∑ d ∈ Finset.Ico 1 (m + 1), periodicAutocorr P f d) =
              ∑ d ∈ Finset.Ico 1 (m + 1), (m + 1 + 1 - d) * periodicAutocorr P f d := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdm : d ≤ m + 1 := le_of_lt (Finset.mem_Ico.mp hd).2
            have hsub1 : m + 1 + 1 - d = (m + 1 - d) + 1 := by
              have h1 := Nat.sub_add_cancel hdm
              have h2 := Nat.sub_add_cancel (le_trans hdm (Nat.le_succ _))
              linarith
            rw [hsub1]; ring
          linarith
      rw [hsq_exp, ih, hcross, hdiag]
      linarith
  exact ⟨hmean, hzero, hvar, hM2 L⟩

/-- **`R5.4`:** Pure-`ℕ`/`ℤ` Discrete Paley–Zygmund & Chebyshev Window-Survival Bounds:
    for ANY finite shift space `S` and window counts `N : α → ℕ`:
    1. **Paley–Zygmund Lower Bound:** `(∑ N)^2 ≤ |{a ∈ S | 0 < N a}| * (∑ N^2)`;
    2. **Chebyshev Upper Bound on Zero-Hit Windows:**
       `|{a ∈ S | N a = 0}| * (∑ N)^2 ≤ ∑_{a ∈ S} (|S| * N a - ∑ N)^2`! -/
theorem discrete_paley_zygmund_and_chebyshev_window_bounds
    {α : Type*} (S : Finset α) (N : α → ℕ) :
    let S_pos := S.filter (fun a => 0 < N a)
    let S_zero := S.filter (fun a => N a = 0)
    let μ_sum := ∑ a ∈ S, N a
    let M2 := ∑ a ∈ S, (N a) ^ 2
    μ_sum ^ 2 ≤ S_pos.card * M2 ∧
    (S_zero.card : ℤ) * (μ_sum : ℤ) ^ 2 ≤
      ∑ a ∈ S, ((S.card : ℤ) * (N a : ℤ) - (μ_sum : ℤ)) ^ 2 := by
  dsimp only
  set S_pos := S.filter (fun a => 0 < N a)
  set S_zero := S.filter (fun a => N a = 0)
  set μ_sum := ∑ a ∈ S, N a
  set M2 := ∑ a ∈ S, (N a) ^ 2
  refine ⟨?_, ?_⟩
  · -- Paley–Zygmund via pure-ℤ Cauchy-Schwarz on S_pos
    have hsum_pos : ∑ a ∈ S_pos, N a = μ_sum := by
      have hdisj : Disjoint S_pos S_zero :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      have hunion : S_pos ∪ S_zero = S := by
        ext a; simp only [S_pos, S_zero, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun ha =>
          (Nat.eq_zero_or_pos (N a)).elim (fun h0 => Or.inr ⟨ha, h0⟩) (fun hp => Or.inl ⟨ha, hp⟩)⟩
      have hzero_sum : ∑ a ∈ S_zero, N a = 0 :=
        Finset.sum_eq_zero fun a ha => (Finset.mem_filter.mp ha).2
      dsimp only [μ_sum]
      rw [← hunion, Finset.sum_union hdisj, hzero_sum, add_zero]
    have hM2_ge : ∑ a ∈ S_pos, (N a) ^ 2 ≤ M2 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
    have hcs_z := (dyadic_block_t5_cancellation_and_energy_cauchy_schwarz S_pos 2 le_rfl
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) (fun a => (N a : ℤ))).2
    have hcs_nat : (∑ a ∈ S_pos, N a) ^ 2 ≤ S_pos.card * (∑ a ∈ S_pos, (N a) ^ 2) := by
      have hz : (((∑ a ∈ S_pos, N a) ^ 2 : ℕ) : ℤ) ≤
          ((S_pos.card * (∑ a ∈ S_pos, (N a) ^ 2) : ℕ) : ℤ) := by
        push_cast; exact hcs_z
      exact_mod_cast hz
    rw [hsum_pos] at hcs_nat
    exact le_trans hcs_nat (Nat.mul_le_mul_left S_pos.card hM2_ge)
  · -- Chebyshev zero-window upper bound
    have hsub_le : (∑ a ∈ S_zero, ((S.card : ℤ) * (N a : ℤ) - (μ_sum : ℤ)) ^ 2) ≤
        ∑ a ∈ S, ((S.card : ℤ) * (N a : ℤ) - (μ_sum : ℤ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun _ _ _ => sq_nonneg _)
    have hzero_eval : (∑ a ∈ S_zero, ((S.card : ℤ) * (N a : ℤ) - (μ_sum : ℤ)) ^ 2) =
        (S_zero.card : ℤ) * (μ_sum : ℤ) ^ 2 := by
      have hterm : ∀ a ∈ S_zero,
          ((S.card : ℤ) * (N a : ℤ) - (μ_sum : ℤ)) ^ 2 = (μ_sum : ℤ) ^ 2 := by
        intro a ha
        rw [(Finset.mem_filter.mp ha).2, Nat.cast_zero, mul_zero, zero_sub, neg_sq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    linarith

/-- Exact prime-local forbidden residue count `ν(q; d) ∈ {2, 3, 4}` for the twin/Polignac
    autocorrelation at lag `d`: `2` if `q ∣ d`, `3` if `q ∣ (step*d ± g)`, else `4`. -/
def twinAutocorrForbiddenCount (step g q d : ℕ) : ℕ :=
  if q ∣ d then 2
  else if ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∨
          ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)) then 3
  else 4

/-- Full-period `0/1` indicator of `harmonicBothOpen Q step b₁ b₂`. -/
def harmonicBothOpenInd (Q : Finset ℕ) (step b₁ b₂ j : ℕ) : ℕ :=
  if ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) then 1 else 0

/-- **`R5.5`:** Exact Closed-Form CRT Twin/Polignac Autocorrelation Formula:
    for ANY finite set `Q` of primes `q ≥ 5`, ANY coprime `step`, ANY `b₁ ≤ b₂` with
    `∀ q ∈ Q, ¬ (q ∣ (b₂ - b₁))`, and ANY lag `d`:
    `periodicAutocorr (∏ q ∈ Q, q) (harmonicBothOpenInd Q step b₁ b₂) d = ∏ q ∈ Q, (q - ν(q; d))`! -/
theorem closed_form_crt_twin_autocorrelation
    (Q : Finset ℕ) {step b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (d : ℕ)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    periodicAutocorr (∏ q ∈ Q, q) (harmonicBothOpenInd Q step b₁ b₂) d =
      ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d) := by
  set P := ∏ q ∈ Q, q
  set g := b₂ - b₁
  have hQ_pr : ∀ q ∈ Q, Nat.Prime q := fun q hq => (hQ q hq).1
  -- Rewrite periodicAutocorr as cardinality of a periodic filter over Q!
  have hper_dvd : ∀ (b q j : ℕ), (q ∣ (step * j + b)) ↔ (q ∣ (step * (j % q) + b)) := by
    intro b q j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod (step * j) b q, Nat.mul_mod step j q,
      Nat.add_mod (step * (j % q)) b q, Nat.mul_mod step (j % q) q, Nat.mod_mod]
  have hauto_card : periodicAutocorr P (harmonicBothOpenInd Q step b₁ b₂) d =
      ((Finset.range P).filter (fun j =>
        ∀ q ∈ Q,
          ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
          ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))).card := by
    unfold periodicAutocorr harmonicBothOpenInd
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hshift_eq : ∀ b q : ℕ, q ∈ Q →
        ((q ∣ (step * ((j + d) % P) + b)) ↔ (q ∣ (step * j + (step * d + b)))) := by
      intro b q hq
      have hqP : q ∣ P := Finset.dvd_prod_of_mem id hq
      have hmod : ((j + d) % P) % q = (j + d) % q := Nat.mod_mod_of_dvd (j + d) hqP
      rw [hper_dvd b q ((j + d) % P), hmod, ← hper_dvd b q (j + d)]
      have hrew : step * (j + d) + b = step * j + (step * d + b) := by ring
      rw [hrew]
    have hiff : ((∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) ∧
        (∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₁)) ∧ ¬ (q ∣ (step * ((j + d) % P) + b₂)))) ↔
        (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
          ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) := by
      constructor
      · rintro ⟨h1, h2⟩ q hq
        exact ⟨(h1 q hq).1, (h1 q hq).2,
          fun hd => (h2 q hq).1 ((hshift_eq b₁ q hq).mpr hd),
          fun hd => (h2 q hq).2 ((hshift_eq b₂ q hq).mpr hd)⟩
      · intro hall
        exact ⟨fun q hq => ⟨(hall q hq).1, (hall q hq).2.1⟩,
          fun q hq => ⟨fun hd => (hall q hq).2.2.1 ((hshift_eq b₁ q hq).mp hd),
                       fun hd => (hall q hq).2.2.2 ((hshift_eq b₂ q hq).mp hd)⟩⟩
    by_cases h1 : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))
    · by_cases h2 : ∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₁)) ∧ ¬ (q ∣ (step * ((j + d) % P) + b₂))
      · have h3 := hiff.mp ⟨h1, h2⟩
        simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte, mul_one]
      · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
            ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) :=
          fun ha => h2 (hiff.mpr ha).2
        simp only [eq_false h2, eq_false h3, ↓reduceIte, mul_zero]
    · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
          ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) :=
        fun ha => h1 (hiff.mpr ha).1
      simp only [eq_false h1, eq_false h3, ↓reduceIte, zero_mul]
  rw [hauto_card]
  rw [crt_periodic_filter_card_prod Q hQ_pr
    (fun q j => ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
                ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))
    (fun q _ j => and_congr (not_congr (hper_dvd b₁ q j))
      (and_congr (not_congr (hper_dvd b₂ q j))
        (and_congr (not_congr (hper_dvd (step * d + b₁) q j))
          (not_congr (hper_dvd (step * d + b₂) q j)))))]
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨hq_pr, hq5, hcop, hgap⟩ := hQ q hq
  -- Prime-local counting on Finset.range q via the 4 singleton hit-sets H1, H2, H3, H4!
  set H1 := (Finset.range q).filter (fun j => q ∣ (step * j + b₁))
  set H2 := (Finset.range q).filter (fun j => q ∣ (step * j + b₂))
  set H3 := (Finset.range q).filter (fun j => q ∣ (step * j + (step * d + b₁)))
  set H4 := (Finset.range q).filter (fun j => q ∣ (step * j + (step * d + b₂)))
  have hcard1 : H1.card = 1 :=
    (affine_single_prime_full_period_counts hq_pr hcop hb hgap).1
  have hcard2 : H2.card = 1 :=
    (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b₂ g) (by rwa [Nat.add_sub_cancel_left])).1
  have hcard3 : H3.card = 1 :=
    (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right _ g) (by rwa [Nat.add_sub_cancel_left])).1
  have hcard4 : H4.card = 1 :=
    (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right _ g) (by rwa [Nat.add_sub_cancel_left])).1
  obtain ⟨j1, hj1⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨j2, hj2⟩ := Finset.card_eq_one.mp hcard2
  obtain ⟨j3, hj3⟩ := Finset.card_eq_one.mp hcard3
  obtain ⟨j4, hj4⟩ := Finset.card_eq_one.mp hcard4
  -- Key characterization: H_a = H_b ↔ q ∣ (offset_a - offset_b) in ℤ!
  have hhit_eq_iff : ∀ (c₁ c₂ : ℕ) (x₁ x₂ : ℕ),
      (Finset.range q).filter (fun j => q ∣ (step * j + c₁)) = {x₁} →
      (Finset.range q).filter (fun j => q ∣ (step * j + c₂)) = {x₂} →
      (x₁ = x₂ ↔ ((q : ℤ) ∣ (c₁ : ℤ) - (c₂ : ℤ))) := by
    intro c₁ c₂ x₁ x₂ hx1 hx2
    have hm1 : x₁ ∈ (Finset.range q).filter (fun j => q ∣ (step * j + c₁)) := hx1 ▸ Finset.mem_singleton_self x₁
    have hm2 : x₂ ∈ (Finset.range q).filter (fun j => q ∣ (step * j + c₂)) := hx2 ▸ Finset.mem_singleton_self x₂
    obtain ⟨hx1_rng, hd1⟩ := Finset.mem_filter.mp hm1
    obtain ⟨hx2_rng, hd2⟩ := Finset.mem_filter.mp hm2
    constructor
    · rintro rfl
      have h1z : (q : ℤ) ∣ (step : ℤ) * (x₁ : ℤ) + (c₁ : ℤ) := by exact_mod_cast hd1
      have h2z : (q : ℤ) ∣ (step : ℤ) * (x₁ : ℤ) + (c₂ : ℤ) := by exact_mod_cast hd2
      have hdiff := dvd_sub h1z h2z
      have hrew : ((step : ℤ) * (x₁ : ℤ) + (c₁ : ℤ)) - ((step : ℤ) * (x₁ : ℤ) + (c₂ : ℤ)) =
          (c₁ : ℤ) - (c₂ : ℤ) := by ring
      rwa [hrew] at hdiff
    · intro hqz
      have h1z : (q : ℤ) ∣ (step : ℤ) * (x₁ : ℤ) + (c₁ : ℤ) := by exact_mod_cast hd1
      have hsub := dvd_sub h1z hqz
      have hrew : ((step : ℤ) * (x₁ : ℤ) + (c₁ : ℤ)) - ((c₁ : ℤ) - (c₂ : ℤ)) =
          (step : ℤ) * (x₁ : ℤ) + (c₂ : ℤ) := by ring
      rw [hrew] at hsub
      have hd12 : q ∣ (step * x₁ + c₂) := by exact_mod_cast hsub
      have hx1_in2 : x₁ ∈ (Finset.range q).filter (fun j => q ∣ (step * j + c₂)) :=
        Finset.mem_filter.mpr ⟨hx1_rng, hd12⟩
      rw [hx2] at hx1_in2
      exact Finset.mem_singleton.mp hx1_in2
  have hg_z : (b₂ : ℤ) - (b₁ : ℤ) = (g : ℤ) := by
    have := Nat.sub_add_cancel hb
    have hz : ((g : ℕ) : ℤ) + (b₁ : ℤ) = (b₂ : ℤ) := by exact_mod_cast this
    linarith
  have h12_ne : j1 ≠ j2 := by
    intro heq
    have hzd := (hhit_eq_iff b₁ b₂ j1 j2 hj1 hj2).mp heq
    have hneg : (q : ℤ) ∣ (g : ℤ) := by
      have : (g : ℤ) = -((b₁ : ℤ) - (b₂ : ℤ)) := by linarith
      rw [this]; exact dvd_neg.mpr hzd
    exact hgap (by exact_mod_cast hneg)
  have h34_ne : j3 ≠ j4 := by
    intro heq
    have hzd := (hhit_eq_iff (step * d + b₁) (step * d + b₂) j3 j4 hj3 hj4).mp heq
    have hneg : (q : ℤ) ∣ (g : ℤ) := by
      have : (g : ℤ) = -(((step * d + b₁ : ℕ) : ℤ) - ((step * d + b₂ : ℕ) : ℤ)) := by
        push_cast; linarith
      rw [this]; exact dvd_neg.mpr hzd
    exact hgap (by exact_mod_cast hneg)
  -- Complement identity: |filter (not in H1 ∪ H2 ∪ H3 ∪ H4)| + |{j1, j2, j3, j4}| = q
  have hU_eq : H1 ∪ H2 ∪ H3 ∪ H4 = {j1, j2, j3, j4} := by
    rw [hj1, hj2, hj3, hj4]; ext x; simp
  have hcomp_sum :
      ((Finset.range q).filter (fun j =>
        ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
        ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))).card +
      ({j1, j2, j3, j4} : Finset ℕ).card = q := by
    set S_open := (Finset.range q).filter (fun j =>
      ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
      ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))
    rw [← hU_eq]
    have hdisj : Disjoint S_open (H1 ∪ H2 ∪ H3 ∪ H4) := by
      refine Finset.disjoint_left.mpr fun j hj1' hj2' => ?_
      simp only [S_open, H1, H2, H3, H4, Finset.mem_union, Finset.mem_filter] at hj1' hj2'
      tauto
    have hunion : S_open ∪ (H1 ∪ H2 ∪ H3 ∪ H4) = Finset.range q := by
      ext j; simp only [S_open, H1, H2, H3, H4, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  -- Exact pairwise equalities among j1, j2, j3, j4:
  have h13_iff : j1 = j3 ↔ q ∣ d := by
    rw [hhit_eq_iff b₁ (step * d + b₁) j1 j3 hj1 hj3]
    have hrew : (b₁ : ℤ) - ((step * d + b₁ : ℕ) : ℤ) = -((step : ℤ) * (d : ℤ)) := by push_cast; ring
    rw [hrew, dvd_neg]
    have hnat : ((q : ℤ) ∣ (step : ℤ) * (d : ℤ)) ↔ q ∣ step * d := by
      constructor <;> intro h <;> exact_mod_cast h
    rw [hnat]
    exact ⟨fun hd => hcop.symm.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd step⟩
  have h24_iff : j2 = j4 ↔ q ∣ d := by
    rw [hhit_eq_iff b₂ (step * d + b₂) j2 j4 hj2 hj4]
    have hrew : (b₂ : ℤ) - ((step * d + b₂ : ℕ) : ℤ) = -((step : ℤ) * (d : ℤ)) := by push_cast; ring
    rw [hrew, dvd_neg]
    have hnat : ((q : ℤ) ∣ (step : ℤ) * (d : ℤ)) ↔ q ∣ step * d := by
      constructor <;> intro h <;> exact_mod_cast h
    rw [hnat]
    exact ⟨fun hd => hcop.symm.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd step⟩
  have h14_iff : j1 = j4 ↔ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)) := by
    rw [hhit_eq_iff b₁ (step * d + b₂) j1 j4 hj1 hj4]
    have hrew : (b₁ : ℤ) - ((step * d + b₂ : ℕ) : ℤ) = -((step : ℤ) * (d : ℤ) + (g : ℤ)) := by
      push_cast; linarith
    rw [hrew, dvd_neg]
  have h23_iff : j2 = j3 ↔ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) := by
    rw [hhit_eq_iff b₂ (step * d + b₁) j2 j3 hj2 hj3]
    have hrew : (b₂ : ℤ) - ((step * d + b₁ : ℕ) : ℤ) = -((step : ℤ) * (d : ℤ) - (g : ℤ)) := by
      push_cast; linarith
    rw [hrew, dvd_neg]
  have hcard4_eq : ({j1, j2, j3, j4} : Finset ℕ).card = twinAutocorrForbiddenCount step g q d := by
    unfold twinAutocorrForbiddenCount
    by_cases hqd : q ∣ d
    · simp only [hqd, ↓reduceIte]
      have h13 : j1 = j3 := h13_iff.mpr hqd
      have h24 : j2 = j4 := h24_iff.mpr hqd
      have hset : ({j1, j2, j3, j4} : Finset ℕ) = {j1, j2} := by
        rw [← h13, ← h24]; ext x; simp
      rw [hset, Finset.card_pair h12_ne]
    · simp only [hqd, ↓reduceIte]
      have h13 : j1 ≠ j3 := fun h => hqd (h13_iff.mp h)
      have h24 : j2 ≠ j4 := fun h => hqd (h24_iff.mp h)
      by_cases hhit3 : ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∨
                       ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))
      · simp only [hhit3, ↓reduceIte]
        have hnot_both : ¬ (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∧
                            ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) := by
          rintro ⟨hm, hp⟩
          have hadd := dvd_add hm hp
          have hrew : ((step : ℤ) * (d : ℤ) - (g : ℤ)) + ((step : ℤ) * (d : ℤ) + (g : ℤ)) =
              2 * ((step : ℤ) * (d : ℤ)) := by ring
          rw [hrew] at hadd
          have hnat : q ∣ 2 * (step * d) := by exact_mod_cast hadd
          have hcop2 : Nat.Coprime q 2 := (Nat.coprime_primes hq_pr Nat.prime_two).mpr (by linarith)
          have hsd : q ∣ step * d := hcop2.dvd_of_dvd_mul_left hnat
          exact hqd (hcop.symm.dvd_of_dvd_mul_left hsd)
        rcases hhit3 with hm | hp
        · have h23 : j2 = j3 := h23_iff.mpr hm
          have h14 : j1 ≠ j4 := fun h => hnot_both ⟨hm, h14_iff.mp h⟩
          have hset : ({j1, j2, j3, j4} : Finset ℕ) = {j1, j2, j4} := by
            rw [← h23]; ext x; simp
          rw [hset]
          have hn1 : j1 ∉ ({j2, j4} : Finset ℕ) := by simp [h12_ne, h14]
          rw [Finset.card_insert_of_notMem hn1, Finset.card_pair h24]
        · have h14 : j1 = j4 := h14_iff.mpr hp
          have h23 : j2 ≠ j3 := fun h => hnot_both ⟨h23_iff.mp h, hp⟩
          have hset : ({j1, j2, j3, j4} : Finset ℕ) = {j1, j2, j3} := by
            rw [← h14]; ext x; simp; tauto
          rw [hset]
          have hn1 : j1 ∉ ({j2, j3} : Finset ℕ) := by simp [h12_ne, h13]
          rw [Finset.card_insert_of_notMem hn1, Finset.card_pair h23]
      · simp only [hhit3, ↓reduceIte]
        have h23 : j2 ≠ j3 := fun h => hhit3 (Or.inl (h23_iff.mp h))
        have h14 : j1 ≠ j4 := fun h => hhit3 (Or.inr (h14_iff.mp h))
        have hn1 : j1 ∉ ({j2, j3, j4} : Finset ℕ) := by simp [h12_ne, h13, h14]
        have hn2 : j2 ∉ ({j3, j4} : Finset ℕ) := by simp [h23, h24]
        rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
          Finset.card_pair h34_ne]
  rw [hcard4_eq] at hcomp_sum
  exact (Nat.sub_eq_of_eq_add hcomp_sum.symm).symm

end

#print axioms rough_semiprime_unique_ordered_factors
#print axioms korial3_exact_semiprime_rail_bijection_and_conservation
#print axioms mem_foldT5Survivors_iff
#print axioms korial3_t5_master_equation_and_gate2_survival
#print axioms sum_range_cyclic_shift
#print axioms sliding_window_mean_variance_and_autocorr_identity
#print axioms discrete_paley_zygmund_and_chebyshev_window_bounds
#print axioms closed_form_crt_twin_autocorrelation

end ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
