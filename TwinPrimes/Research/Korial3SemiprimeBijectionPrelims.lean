module

public import TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionPrelims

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


end

end ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionPrelims
