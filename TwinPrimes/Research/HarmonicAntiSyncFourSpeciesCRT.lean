module

public import TwinPrimes.Research.TwinSquareHorizonAndSingleHitBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT

open ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies
open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.TwinMod24ParityExclusion
open ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
open ExactFlickerTheorem.TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
open ExactFlickerTheorem.TwinPrimes.Research.TwinSquareHorizonAndSingleHitBridge

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: SEED ALIGNMENT (2, 3, 4 = 2^2 NON-PRIME) & 4 PRIME SPECIES SPLIT
-- ============================================================================

/-- **`R4.1`:** Seed Alignment (`2` prime, `3` prime, `4 = 2^2` composite square, all primes `q ≥ 5`
    coprime to `12`) and Exhaustive 4-Prime-Species (`Mod12PrimeRail`: `R1, R5, R7, R11`, plus
    5th subfamily `P_Lower = {2, 3, 5}`) Decomposition of `6k ± 1` Twin Slots:
    - Odd `k`: `(6k - 1, 6k + 1)` lands on `(R5, R7)`, **permanently square-immune on BOTH rails**!
    - Even `k ≥ 2`: `(6k - 1, 6k + 1)` lands on `(R11, R1)` (lower rail square-immune!). -/
theorem seed_alignment_2_3_4_and_four_species_twin_split :
    (Nat.Prime 2 ∧ Nat.Prime 3 ∧ ¬ Nat.Prime 4 ∧
      ∀ q : ℕ, Nat.Prime q → 5 ≤ q → Nat.Coprime q 12 ∧ 3 ≤ q - 2) ∧
    (∀ p : ℕ, Nat.Prime p → 7 ≤ p →
      primeSubfamilyOf p = some .P_R1 ∨ primeSubfamilyOf p = some .P_R5 ∨
      primeSubfamilyOf p = some .P_R7 ∨ primeSubfamilyOf p = some .P_R11) ∧
    (∀ k : ℕ, 1 ≤ k → k % 2 = 1 →
      mod12PrimeRailOf (TwinMinus k) = some .R5 ∧
      mod12PrimeRailOf (TwinPlus k) = some .R7 ∧
      (∀ T : ℕ, TwinMinus k ≠ T * T ∧ TwinPlus k ≠ T * T)) ∧
    (∀ k : ℕ, 2 ≤ k → k % 2 = 0 →
      mod12PrimeRailOf (TwinMinus k) = some .R11 ∧
      mod12PrimeRailOf (TwinPlus k) = some .R1 ∧
      (∀ T : ℕ, TwinMinus k ≠ T * T)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Nat.prime_two, Nat.prime_three, by norm_num, fun q hq hq5 => ?_⟩
    have hcop2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by linarith)
    have hcop3 : Nat.Coprime q 3 := (Nat.coprime_primes hq Nat.prime_three).mpr (by linarith)
    have hcop12 : Nat.Coprime q 12 :=
      (show 12 = 2 * 2 * 3 by norm_num) ▸ (hcop2.mul_right hcop2).mul_right hcop3
    exact ⟨hcop12, by linarith [Nat.sub_add_cancel (show 2 ≤ q by linarith)]⟩
  · intro p hp hp7
    have hcop2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by linarith)
    have hcop3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by linarith)
    have hcop6 : Nat.Coprime p 6 := (show 6 = 2 * 3 by norm_num) ▸ hcop2.mul_right hcop3
    have hmem := rough_purePk_mod12_rail_determined_by_factors hcop6
    unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hne2 : (p == 2) = false := beq_false_of_ne (by linarith)
    have hne3 : (p == 3) = false := beq_false_of_ne (by linarith)
    have hne5 : (p == 5) = false := beq_false_of_ne (by linarith)
    unfold primeSubfamilyOf mod12PrimeRailOf
    rw [hne2, hne3, hne5]
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rcases hmem with h1 | h5 | h7 | h11
    · left; rw [h1]; rfl
    · right; left; rw [h5]; rfl
    · right; right; left; rw [h7]; rfl
    · right; right; right; rw [h11]; rfl
  · intro k hk1 hk_odd
    set m := k / 2
    have hdiv : 2 * m + 1 = k := by
      have h := Nat.div_add_mod k 2; rw [hk_odd] at h; exact h
    have hm_eq : TwinMinus k = 12 * m + 5 := by
      unfold TwinMinus
      exact Nat.sub_eq_of_eq_add (by linarith)
    have hp_eq : TwinPlus k = 12 * m + 7 := by
      unfold TwinPlus; linarith
    have hm12 : TwinMinus k % 12 = 5 := by rw [hm_eq, Nat.mul_add_mod]
    have hp12 : TwinPlus k % 12 = 7 := by rw [hp_eq, Nat.mul_add_mod]
    refine ⟨?_, ?_, fun T => ⟨twin_minus_never_square hk1, ?_⟩⟩
    · unfold mod12PrimeRailOf; rw [hm12]; rfl
    · unfold mod12PrimeRailOf; rw [hp12]; rfl
    · intro hsq
      have hmod4 : (T * T) % 4 = 3 := by
        rw [← hsq, hp_eq, show 12 * m + 7 = 4 * (3 * m + 1) + 3 by ring, Nat.mul_add_mod]
      have hTm : (T * T) % 4 = ((T % 4) * (T % 4)) % 4 := Nat.mul_mod T T 4
      rw [hTm] at hmod4
      set r := T % 4
      have hr : r < 4 := Nat.mod_lt T (by norm_num)
      interval_cases r <;> norm_num at hmod4
  · intro k hk2 hk_ev
    set m := k / 2
    have hdiv : 2 * m = k := by
      have h := Nat.div_add_mod k 2; rw [hk_ev, add_zero] at h; exact h
    have hm1 : 1 ≤ m := by linarith
    have hm_eq : TwinMinus k = 12 * (m - 1) + 11 := by
      unfold TwinMinus
      have hsub := Nat.sub_add_cancel hm1
      exact Nat.sub_eq_of_eq_add (by linarith)
    have hp_eq : TwinPlus k = 12 * m + 1 := by
      unfold TwinPlus; linarith
    have hm12 : TwinMinus k % 12 = 11 := by rw [hm_eq, Nat.mul_add_mod]
    have hp12 : TwinPlus k % 12 = 1 := by rw [hp_eq, Nat.mul_add_mod]
    refine ⟨?_, ?_, fun T => twin_minus_never_square (by linarith)⟩
    · unfold mod12PrimeRailOf; rw [hm12]; rfl
    · unfold mod12PrimeRailOf; rw [hp12]; rfl

-- ============================================================================
-- SECTION 2: GENERALIZED AFFINE WAVE PERIODICITY & UNIVERSAL CRT PRODUCT ENGINE
-- ============================================================================

/-- Generalized single-prime affine congruence count on a full period `Finset.range q`:
    for `Nat.Prime q`, `Nat.Coprime step q`, and ANY offsets `b₁ ≤ b₂` with `¬ (q ∣ (b₂ - b₁))`:
    1. Exactly `1` hit on rail `step * j + b₁`, leaving `q - 1` open phases;
    2. Exactly `1` hit on rail `step * j + b₂`, leaving `q - 1` open phases;
    3. `0` simultaneous collisions (`q` cannot hit both rails at the same `j`), leaving `q - 2` both-open! -/
theorem affine_single_prime_full_period_counts
    {q step b₁ b₂ : ℕ} (hq : Nat.Prime q) (hcop : Nat.Coprime step q)
    (hb : b₁ ≤ b₂) (hgap : ¬ (q ∣ (b₂ - b₁))) :
    ((Finset.range q).filter (fun j => q ∣ (step * j + b₁))).card = 1 ∧
    ((Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₁)))).card = q - 1 ∧
    ((Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₂)))).card = q - 1 ∧
    ((Finset.range q).filter (fun j => q ∣ (step * j + b₁) ∧ q ∣ (step * j + b₂))).card = 0 ∧
    ((Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)))).card =
      q - 2 := by
  have hsingle : ∀ b : ℕ, ((Finset.range q).filter (fun j => q ∣ (step * j + b))).card = 1 := by
    intro b
    have hinj : ∀ x ∈ Finset.range q, ∀ y ∈ Finset.range q,
        (step * x + b) % q = (step * y + b) % q → x = y := by
      intro x hx y hy hmod
      have hx_lt : x < q := Finset.mem_range.mp hx
      have hy_lt : y < q := Finset.mem_range.mp hy
      have hle_eq : ∀ u v : ℕ, u ≤ v → v < q →
          (step * u + b) % q = (step * v + b) % q → u = v := by
        intro u v huv hvq hm
        have hsum : step * (v - u) + (step * u + b) = step * v + b := by
          have := Nat.sub_add_cancel huv; nlinarith
        have hd_prod : q ∣ step * (v - u) := by
          have h1 : (step * u + b) % q = (step * (v - u) + (step * u + b)) % q := by
            rw [hsum, hm]
          have h2 : ((step * (v - u)) % q + (step * u + b) % q) % q = (step * u + b) % q := by
            rw [← Nat.add_mod, ← h1]
          have hlt1 : (step * (v - u)) % q < q := Nat.mod_lt _ hq.pos
          have hlt2 : (step * u + b) % q < q := Nat.mod_lt _ hq.pos
          by_cases hs : (step * (v - u)) % q + (step * u + b) % q < q
          · rw [Nat.mod_eq_of_lt hs] at h2; exact Nat.dvd_of_mod_eq_zero (by linarith)
          · have hge := Nat.le_of_not_gt hs
            have hsub_lt : (step * (v - u)) % q + (step * u + b) % q - q < q := by
              linarith [Nat.sub_add_cancel hge]
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2
            linarith [Nat.sub_add_cancel hge]
        have hq_vu : q ∣ v - u := hcop.symm.dvd_of_dvd_mul_left hd_prod
        have hvu_lt : v - u < q := lt_of_le_of_lt (Nat.sub_le v u) hvq
        have hvu0 : v - u = 0 := by
          rcases eq_or_lt_of_le (Nat.zero_le (v - u)) with h0 | hpos
          · exact h0.symm
          · exfalso; linarith [Nat.le_of_dvd hpos hq_vu]
        linarith [Nat.sub_add_cancel huv]
      rcases le_total x y with hle | hge
      · exact hle_eq x y hle hy_lt hmod
      · exact (hle_eq y x hge hx_lt hmod.symm).symm
    have himg : (Finset.range q).image (fun j => (step * j + b) % q) = Finset.range q := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro r hr; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)
      · rw [Finset.card_image_of_injOn (fun a ha b' hb' h =>
          hinj a (Finset.mem_coe.mp ha) b' (Finset.mem_coe.mp hb') h)]
    have h0_mem : 0 ∈ (Finset.range q).image (fun j => (step * j + b) % q) := by
      rw [himg]; exact Finset.mem_range.mpr hq.pos
    obtain ⟨j0, hj0_mem, hj0_eq⟩ := Finset.mem_image.mp h0_mem
    have hfilt_eq : (Finset.range q).filter (fun j => q ∣ (step * j + b)) = {j0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨hj, hmod⟩
        exact hinj j hj j0 hj0_mem (hmod.trans hj0_eq.symm)
      · rintro rfl; exact ⟨hj0_mem, hj0_eq⟩
    rw [hfilt_eq, Finset.card_singleton]
  have h1 := hsingle b₁
  have h2 := hsingle b₂
  have hdisj_hits : Disjoint ((Finset.range q).filter (fun j => q ∣ (step * j + b₁)))
      ((Finset.range q).filter (fun j => q ∣ (step * j + b₂))) := by
    refine Finset.disjoint_filter.mpr fun j _ hd1 hd2 => ?_
    have hsum : (step * j + b₁) + (b₂ - b₁) = step * j + b₂ := by
      have := Nat.sub_add_cancel hb; linarith
    exact hgap ((Nat.dvd_add_right hd1).mp (hsum.symm ▸ hd2))
  have hboth_empty : (Finset.range q).filter (fun j => q ∣ (step * j + b₁) ∧ q ∣ (step * j + b₂)) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨hj, hd1, hd2⟩
    exact Finset.disjoint_left.mp hdisj_hits
      (Finset.mem_filter.mpr ⟨hj, hd1⟩) (Finset.mem_filter.mpr ⟨hj, hd2⟩)
  have hcov := bilateral_m64_conservation_and_quadratic_covariance (Finset.range q)
    (fun j => q ∣ (step * j + b₁)) (fun j => q ∣ (step * j + b₂))
  have hm64 := hcov.2.2.1
  rw [Finset.card_range, h1, h2, hboth_empty, Finset.card_empty] at hm64
  have hopen1 : ((Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₁)))).card = q - 1 := by
    have hu := Finset.filter_union_filter_not_eq (fun j => q ∣ (step * j + b₁)) (Finset.range q)
    have hd : Disjoint ((Finset.range q).filter (fun j => q ∣ (step * j + b₁)))
        ((Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₁)))) :=
      Finset.disjoint_filter.mpr fun _ _ a b => b a
    have hc : 1 + ((Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₁)))).card = q := by
      rw [← h1, ← Finset.card_union_of_disjoint hd, hu, Finset.card_range]
    linarith [Nat.sub_add_cancel (show 1 ≤ q by linarith [hq.two_le])]
  have hopen2 : ((Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₂)))).card = q - 1 := by
    have hu := Finset.filter_union_filter_not_eq (fun j => q ∣ (step * j + b₂)) (Finset.range q)
    have hd : Disjoint ((Finset.range q).filter (fun j => q ∣ (step * j + b₂)))
        ((Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₂)))) :=
      Finset.disjoint_filter.mpr fun _ _ a b => b a
    have hc : 1 + ((Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₂)))).card = q := by
      rw [← h2, ← Finset.card_union_of_disjoint hd, hu, Finset.card_range]
    linarith [Nat.sub_add_cancel (show 1 ≤ q by linarith [hq.two_le])]
  have hboth_open :
      ((Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)))).card =
        q - 2 := by
    linarith [Nat.sub_add_cancel hq.two_le]
  exact ⟨h1, hopen1, hopen2, by rw [hboth_empty, Finset.card_empty], hboth_open⟩

/-- **`R4.2`:** Universal Commutative Harmonic CRT Product Engine:
    for ANY finite set `Q : Finset ℕ` of primes and ANY family of modular predicates `F q j`
    that depends only on `j % q`, the full-period survival count on `Finset.range (∏ q ∈ Q, q)`
    factors EXACTLY as `∏ q ∈ Q, |{j < q | F q j}|`! -/
theorem crt_periodic_filter_card_prod (Q : Finset ℕ)
    (hQ_pr : ∀ q ∈ Q, Nat.Prime q)
    (F : ℕ → ℕ → Prop) [∀ q, DecidablePred (F q)]
    (hper : ∀ q ∈ Q, ∀ j : ℕ, F q j ↔ F q (j % q)) :
    ((Finset.range (∏ q ∈ Q, q)).filter (fun j => ∀ q ∈ Q, F q j)).card =
      ∏ q ∈ Q, ((Finset.range q).filter (F q)).card := by
  induction Q using Finset.cons_induction with
  | empty =>
    simp
  | cons q s hqs ih =>
    have hq_pr : Nat.Prime q := hQ_pr q (Finset.mem_cons_self q s)
    have hs_pr : ∀ r ∈ s, Nat.Prime r := fun r hr => hQ_pr r (Finset.mem_cons_of_mem hr)
    have hq_per : ∀ j : ℕ, F q j ↔ F q (j % q) := hper q (Finset.mem_cons_self q s)
    have hs_per : ∀ r ∈ s, ∀ j : ℕ, F r j ↔ F r (j % r) := fun r hr => hper r (Finset.mem_cons_of_mem hr)
    set P := ∏ r ∈ s, r
    have hP_pos : 0 < P := Finset.prod_pos fun r hr => (hs_pr r hr).pos
    have hqP_pos : 0 < q * P := Nat.mul_pos hq_pr.pos hP_pos
    have hcop : Nat.Coprime q P := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hne : q ≠ r := fun heq => hqs (heq ▸ hr)
      exact (Nat.coprime_primes hq_pr (hs_pr r hr)).mpr hne
    rw [Finset.prod_cons, Finset.prod_cons, ← ih hs_pr hs_per]
    set S_q := (Finset.range q).filter (F q)
    set S_s := (Finset.range P).filter (fun j => ∀ r ∈ s, F r j)
    rw [← Finset.card_product]
    refine Finset.card_bij (fun j _ => (j % q, j % P)) ?_ ?_ ?_
    · -- Maps into S_q ×ˢ S_s
      intro j hj
      obtain ⟨_, hall⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hq_pr.pos), ?_⟩
        exact (hq_per j).mp (hall q (Finset.mem_cons_self q s))
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hP_pos), fun r hr => ?_⟩
        have hr_dvd_P : r ∣ P := Finset.dvd_prod_of_mem id hr
        have hmod_r : (j % P) % r = j % r := Nat.mod_mod_of_dvd j hr_dvd_P
        exact (hs_per r hr (j % P)).mpr (hmod_r.symm ▸ (hs_per r hr j).mp (hall r (Finset.mem_cons_of_mem hr)))
    · -- Injectivity via CRT uniqueness mod q * P
      intro j1 hj1 j2 hj2 heq
      have hj1_lt : j1 < q * P := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
      have hj2_lt : j2 < q * P := Finset.mem_range.mp (Finset.mem_filter.mp hj2).1
      have hmod_q : j1 ≡ j2 [MOD q] := congrArg Prod.fst heq
      have hmod_P : j1 ≡ j2 [MOD P] := congrArg Prod.snd heq
      have hmod_qP : j1 ≡ j2 [MOD q * P] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_q, hmod_P⟩
      change j1 % (q * P) = j2 % (q * P) at hmod_qP
      rwa [Nat.mod_eq_of_lt hj1_lt, Nat.mod_eq_of_lt hj2_lt] at hmod_qP
    · -- Surjectivity via Nat.chineseRemainder
      rintro ⟨a, b⟩ hab
      obtain ⟨ha_mem, hb_mem⟩ := Finset.mem_product.mp hab
      obtain ⟨ha_rng, hFa⟩ := Finset.mem_filter.mp ha_mem
      obtain ⟨hb_rng, hFb⟩ := Finset.mem_filter.mp hb_mem
      have ha_lt : a < q := Finset.mem_range.mp ha_rng
      have hb_lt : b < P := Finset.mem_range.mp hb_rng
      set cr := Nat.chineseRemainder hcop a b
      set c := cr.val % (q * P)
      have hc_lt : c < q * P := Nat.mod_lt cr.val hqP_pos
      have hc_q : c % q = a := by
        calc c % q = cr.val % q := Nat.mod_mod_of_dvd cr.val (dvd_mul_right q P)
          _ = a % q := cr.property.1
          _ = a := Nat.mod_eq_of_lt ha_lt
      have hc_P : c % P = b := by
        calc c % P = cr.val % P := Nat.mod_mod_of_dvd cr.val (dvd_mul_left P q)
          _ = b % P := cr.property.2
          _ = b := Nat.mod_eq_of_lt hb_lt
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, fun r hr => ?_⟩,
        Prod.ext hc_q hc_P⟩
      rcases Finset.mem_cons.mp hr with rfl | hrs
      · exact (hq_per c).mpr (hc_q.symm ▸ hFa)
      · have hr_dvd_P : r ∣ P := Finset.dvd_prod_of_mem id hrs
        have hmod_r : c % r = b % r := by
          rw [← Nat.mod_mod_of_dvd c hr_dvd_P, hc_P]
        exact (hs_per r hrs c).mpr (hmod_r.symm ▸ (hs_per r hrs b).mp (hFb r hrs))

/-- Full-period both-open set for affine paired waves `(step * j + b₁, step * j + b₂)` over `Q`. -/
def harmonicBothOpen (Q : Finset ℕ) (step b₁ b₂ : ℕ) : Finset ℕ :=
  (Finset.range (∏ q ∈ Q, q)).filter (fun j =>
    ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)))

/-- Full-period single-rail hit set for `step * j + b` over `Q`. -/
def harmonicHitRail (Q : Finset ℕ) (step b : ℕ) : Finset ℕ :=
  (Finset.range (∏ q ∈ Q, q)).filter (fun j => ∃ q ∈ Q, q ∣ (step * j + b))

/-- Full-period bilateral collision set (`J_both`) over `Q`. -/
def harmonicHitBoth (Q : Finset ℕ) (step b₁ b₂ : ℕ) : Finset ℕ :=
  (Finset.range (∏ q ∈ Q, q)).filter (fun j =>
    (∃ q ∈ Q, q ∣ (step * j + b₁)) ∧ (∃ q ∈ Q, q ∣ (step * j + b₂)))

/-- **`R4.3`:** Exact Harmonic Commutative Multiplicity & Strict Periodic Non-Extinction
    for ANY finite set `Q` of primes `q ≥ 5`, ANY step coprime to `Q`, and ANY `b₁ ≤ b₂`
    with `∀ q ∈ Q, ¬ (q ∣ (b₂ - b₁))` (simultaneously covering `6k ± 1`, `(R5, R7)`, `(R11, R1)`,
    and ALL Polignac `2h` shifts!):
    - `|bothOpen| = ∏_{q ∈ Q} (q - 2) ≥ 3^{|Q|} ≥ 1`;
    - `P_Q - |hitM| = P_Q - |hitP| = ∏_{q ∈ Q} (q - 1)`;
    - **No finite superposition of prime waves can EVER cause periodic obstruction forever**:
      beyond EVERY height `N`, there exist surviving indices in `[N, N + P_Q)`! -/
theorem harmonic_crt_exact_counts_and_periodic_non_extinction
    (Q : Finset ℕ) (step b₁ b₂ : ℕ)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hb : b₁ ≤ b₂) :
    let P := ∏ q ∈ Q, q
    let Tw := (harmonicBothOpen Q step b₁ b₂).card
    let Tm := (harmonicHitRail Q step b₁).card
    let Tp := (harmonicHitRail Q step b₂).card
    let Jb := (harmonicHitBoth Q step b₁ b₂).card
    Tw = ∏ q ∈ Q, (q - 2) ∧
    3 ^ Q.card ≤ Tw ∧
    1 ≤ Tw ∧
    P - Tm = ∏ q ∈ Q, (q - 1) ∧
    P - Tp = ∏ q ∈ Q, (q - 1) ∧
    Tw + Tm + Tp = P + Jb ∧
    (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ j < N + P ∧
      ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  have hQ_pr : ∀ q ∈ Q, Nat.Prime q := fun q hq => (hQ q hq).1
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ_pr q hq).pos
  have hdvd_per : ∀ (b q j : ℕ), (q ∣ (step * j + b)) ↔ (q ∣ (step * (j % q) + b)) := by
    intro b q j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod (step * j) b q, Nat.mul_mod step j q,
      Nat.add_mod (step * (j % q)) b q, Nat.mul_mod step (j % q) q, Nat.mod_mod]
  have hTw_eq : (harmonicBothOpen Q step b₁ b₂).card = ∏ q ∈ Q, (q - 2) := by
    unfold harmonicBothOpen
    rw [crt_periodic_filter_card_prod Q hQ_pr
      (fun q j => ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)))
      (fun q _ j => and_congr (not_congr (hdvd_per b₁ q j)) (not_congr (hdvd_per b₂ q j)))]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, _, hcop, hgap⟩ := hQ q hq
    exact (affine_single_prime_full_period_counts hq_pr hcop hb hgap).2.2.2.2
  have hopen_rail : ∀ b : ℕ,
      P - (harmonicHitRail Q step b).card = ∏ q ∈ Q, (q - 1) := by
    intro b
    have hcomp : (Finset.range P).filter (fun j => ∀ q ∈ Q, ¬ (q ∣ (step * j + b))) =
        (Finset.range P).filter (fun j => ¬ (∃ q ∈ Q, q ∣ (step * j + b))) :=
      Finset.filter_congr fun _ _ => by push Not; rfl
    have hdisj : Disjoint (harmonicHitRail Q step b)
        ((Finset.range P).filter (fun j => ¬ (∃ q ∈ Q, q ∣ (step * j + b)))) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : harmonicHitRail Q step b ∪
        ((Finset.range P).filter (fun j => ¬ (∃ q ∈ Q, q ∣ (step * j + b)))) = Finset.range P :=
      Finset.filter_union_filter_not_eq _ (Finset.range P)
    have hsum : (harmonicHitRail Q step b).card +
        ((Finset.range P).filter (fun j => ∀ q ∈ Q, ¬ (q ∣ (step * j + b)))).card = P := by
      rw [hcomp, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have hopen_prod : ((Finset.range P).filter (fun j => ∀ q ∈ Q, ¬ (q ∣ (step * j + b)))).card =
        ∏ q ∈ Q, (q - 1) := by
      rw [crt_periodic_filter_card_prod Q hQ_pr
        (fun q j => ¬ (q ∣ (step * j + b))) (fun q _ j => not_congr (hdvd_per b q j))]
      refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨hq_pr, _, hcop, hgap⟩ := hQ q hq
      have hgap' : ¬ (q ∣ ((b + (b₂ - b₁)) - b)) := by rwa [Nat.add_sub_cancel_left]
      exact (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b _) hgap').2.1
    rw [← hopen_prod]; exact Nat.sub_eq_of_eq_add (by rw [add_comm]; exact hsum.symm)
  have h3pow : 3 ^ Q.card ≤ ∏ q ∈ Q, (q - 2) := by
    calc 3 ^ Q.card = ∏ _q ∈ Q, 3 := (Finset.prod_const 3).symm
      _ ≤ ∏ q ∈ Q, (q - 2) := Finset.prod_le_prod fun q hq => by
          have hq5 := (hQ q hq).2.1
          linarith [Nat.sub_add_cancel (show 2 ≤ q by linarith)]
  have h1le : 1 ≤ 3 ^ Q.card := Nat.one_le_pow Q.card 3 (by norm_num)
  have hbase := bilateral_m64_conservation_and_quadratic_covariance (Finset.range P)
    (fun j => ∃ q ∈ Q, q ∣ (step * j + b₁)) (fun j => ∃ q ∈ Q, q ∣ (step * j + b₂))
  have hboth_eq : (Finset.range P).filter (fun j =>
      ¬ (∃ q ∈ Q, q ∣ (step * j + b₁)) ∧ ¬ (∃ q ∈ Q, q ∣ (step * j + b₂))) =
      harmonicBothOpen Q step b₁ b₂ := by
    unfold harmonicBothOpen
    refine Finset.filter_congr fun j _ => ?_
    push Not
    exact ⟨fun ⟨h1, h2⟩ q hq => ⟨h1 q hq, h2 q hq⟩,
      fun h => ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩⟩
  have hm64 : (harmonicBothOpen Q step b₁ b₂).card + (harmonicHitRail Q step b₁).card +
      (harmonicHitRail Q step b₂).card = P + (harmonicHitBoth Q step b₁ b₂).card := by
    have h := hbase.2.2.1
    rw [hboth_eq, Finset.card_range] at h
    exact h
  refine ⟨hTw_eq, hTw_eq.symm ▸ h3pow, le_trans h1le (hTw_eq.symm ▸ h3pow),
    hopen_rail b₁, hopen_rail b₂, hm64, fun N => ?_⟩
  obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp (show 0 < (harmonicBothOpen Q step b₁ b₂).card by linarith)
  obtain ⟨hr_rng, hr_open⟩ := Finset.mem_filter.mp hr_mem
  have hr_lt : r < P := Finset.mem_range.mp hr_rng
  set off := (r + P - N % P) % P
  set j := N + off
  have hoff_lt : off < P := Nat.mod_lt _ hP_pos
  have hj_mod : j % P = r := by
    have hNP_lt : N % P < P := Nat.mod_lt N hP_pos
    have hsub : r + P - N % P + N % P = r + P := Nat.sub_add_cancel (by linarith)
    dsimp only [j, off]
    calc (N + (r + P - N % P) % P) % P
        = (N % P + (r + P - N % P) % P % P) % P := Nat.add_mod N ((r + P - N % P) % P) P
      _ = (N % P % P + (r + P - N % P) % P) % P := by rw [Nat.mod_mod, Nat.mod_mod]
      _ = (N % P + (r + P - N % P)) % P := (Nat.add_mod (N % P) (r + P - N % P) P).symm
      _ = (r + P) % P := by rw [add_comm, hsub]
      _ = r % P := Nat.add_mod_right r P
      _ = r := Nat.mod_eq_of_lt hr_lt
  refine ⟨j, Nat.le_add_right N off, by dsimp only [j]; linarith, fun q hq => ?_⟩
  have hq_dvd_P : q ∣ P := Finset.dvd_prod_of_mem id hq
  have hj_q : j % q = r % q := by rw [← Nat.mod_mod_of_dvd j hq_dvd_P, hj_mod]
  obtain ⟨h1, h2⟩ := hr_open q hq
  exact ⟨fun hd => h1 ((hdvd_per b₁ q r).mpr (hj_q ▸ (hdvd_per b₁ q j).mp hd)),
         fun hd => h2 ((hdvd_per b₂ q r).mpr (hj_q ▸ (hdvd_per b₂ q j).mp hd))⟩

-- ============================================================================
-- SECTION 3: PURE-ℚ/ℕ UNIFORM ANTI-SYNCHRONIZATION FLOOR (ρ_CRT > -1/4 & TAIL → 0)
-- ============================================================================

/-- Pure-`ℚ` Finite Weierstrass / Bernoulli Product Lower Bound:
    `1 - ∑_{i ∈ S} x i ≤ ∏_{i ∈ S} (1 - x i)` whenever `0 ≤ x i ≤ 1`. -/
theorem finset_bernoulli_prod_one_sub_ge {α : Type*} (S : Finset α) (x : α → ℚ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have ha := hx a (Finset.mem_cons_self a s)
    have hs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (Finset.mem_cons_of_mem hi)
    have hih := ih hs
    rw [Finset.sum_cons, Finset.prod_cons]
    have h1a : 0 ≤ 1 - x a := by linarith [ha.2]
    have hmul : (1 - x a) * (1 - ∑ i ∈ s, x i) ≤ (1 - x a) * (∏ i ∈ s, (1 - x i)) :=
      mul_le_mul_of_nonneg_left hih h1a
    have hsum_nn : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => (hs i hi).1
    have hcross : 0 ≤ x a * (∑ i ∈ s, x i) := mul_nonneg ha.1 hsum_nn
    linarith

/-- Pure-`ℚ` Telescoping Bound on Even Reciprocal Squares:
    for ANY `2 ≤ a` and ANY `b`, `∑_{m ∈ Icc a b} 1/(4*m^2) < 1/(4*(a - 1))`! -/
theorem even_recip_sq_sum_lt_tail {a b : ℕ} (ha2 : 2 ≤ a) :
    (∑ m ∈ Finset.Icc a b, (1 : ℚ) / (4 * (m : ℚ) ^ 2)) <
      (1 : ℚ) / (4 * ((a - 1 : ℕ) : ℚ)) := by
  have ha1_pos : (0 : ℚ) < ((a - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < a - 1 by linarith [Nat.sub_add_cancel (show 1 ≤ a by linarith)])
  by_cases hab : a ≤ b
  · have hterm : ∀ m ∈ Finset.Icc a b,
        (1 : ℚ) / (4 * (m : ℚ) ^ 2) <
          (1 : ℚ) / 4 * ((1 : ℚ) / ((m - 1 : ℕ) : ℚ) - (1 : ℚ) / (m : ℚ)) := by
      intro m hm
      have hm2 : 2 ≤ m := le_trans ha2 (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by linarith)
      have hm1_pos : (0 : ℚ) < ((m - 1 : ℕ) : ℚ) := by
        exact_mod_cast (show 0 < m - 1 by linarith [Nat.sub_add_cancel (show 1 ≤ m by linarith)])
      have hm_sub : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := Nat.cast_sub (by linarith)
      have hdiff : (1 : ℚ) / 4 * ((1 : ℚ) / ((m - 1 : ℕ) : ℚ) - (1 : ℚ) / (m : ℚ)) =
          (1 : ℚ) / (4 * ((m - 1 : ℕ) : ℚ) * (m : ℚ)) := by
        have h1 : ((m - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hm1_pos
        have h2 : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
        field_simp
        rw [hm_sub]; ring
      rw [hdiff]
      have hden_lt : 4 * ((m - 1 : ℕ) : ℚ) * (m : ℚ) < 4 * (m : ℚ) ^ 2 := by
        rw [hm_sub]; nlinarith
      exact one_div_lt_one_div_of_lt (by positivity) hden_lt
    have htel : ∀ d : ℕ,
        (∑ m ∈ Finset.Icc a (a + d),
          ((1 : ℚ) / ((m - 1 : ℕ) : ℚ) - (1 : ℚ) / (m : ℚ))) =
        (1 : ℚ) / ((a - 1 : ℕ) : ℚ) - (1 : ℚ) / ((a + d : ℕ) : ℚ) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hnot : a + (d + 1) ∉ Finset.Icc a (a + d) := by
          simp only [Finset.mem_Icc]; intro ⟨_, h2⟩; linarith
        have hins : Finset.Icc a (a + (d + 1)) = insert (a + (d + 1)) (Finset.Icc a (a + d)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h2 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩
          · rintro (rfl | ⟨h1, h2⟩) <;> constructor <;> linarith
        rw [hins, Finset.sum_insert hnot, ih]
        have hsub_eq : a + (d + 1) - 1 = a + d := by
          rw [← add_assoc, Nat.add_sub_cancel]
        rw [hsub_eq]; ring
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hne : (Finset.Icc a (a + d)).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right a d⟩⟩
    have hlt_sum : (∑ m ∈ Finset.Icc a (a + d), (1 : ℚ) / (4 * (m : ℚ) ^ 2)) <
        ∑ m ∈ Finset.Icc a (a + d),
          (1 : ℚ) / 4 * ((1 : ℚ) / ((m - 1 : ℕ) : ℚ) - (1 : ℚ) / (m : ℚ)) :=
      Finset.sum_lt_sum_of_nonempty hne hterm
    rw [← Finset.mul_sum, htel d] at hlt_sum
    have hpos_end : (0 : ℚ) < (1 : ℚ) / ((a + d : ℕ) : ℚ) := by
      have : (0 : ℚ) < ((a + d : ℕ) : ℚ) := by exact_mod_cast (show 0 < a + d by linarith)
      positivity
    have hle_top : (1 : ℚ) / 4 * ((1 : ℚ) / ((a - 1 : ℕ) : ℚ) - (1 : ℚ) / ((a + d : ℕ) : ℚ)) <
        (1 : ℚ) / (4 * ((a - 1 : ℕ) : ℚ)) := by
      have h1 : (1 : ℚ) / 4 * ((1 : ℚ) / ((a - 1 : ℕ) : ℚ)) =
          (1 : ℚ) / (4 * ((a - 1 : ℕ) : ℚ)) := by ring
      linarith
    exact lt_trans hlt_sum hle_top
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

/-- **`R4.4`:** Uniform Pure-`ℚ` & Pure-`ℕ` Prime-Tail Anti-Synchronization Floor:
    for ANY finite set `Q` of primes with `q ≥ q_min ≥ 5`, setting `m₀ = (q_min - 1) / 2 - 1 ≥ 1`:
    1. `∑_{q ∈ Q} 1 / (q - 1)^2 < 1 / (4 * m₀)`;
    2. `1 - 1 / (4 * m₀) < ∏_{q ∈ Q} q(q - 2) / (q - 1)^2` (in particular, `> 3/4` for ALL `Q`!);
    3. Pure-`ℕ` cleared-denominator form:
       `(4 * m₀ - 1) * (∏ q ∈ Q, (q - 1)) ^ 2 < (4 * m₀) * (∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2))`! -/
theorem prime_tail_anti_synchronization_product_floor
    (Q : Finset ℕ) {q_min : ℕ} (hqmin5 : 5 ≤ q_min)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ q_min ≤ q) :
    let m₀ := (q_min - 1) / 2 - 1
    1 ≤ m₀ ∧
    (∑ q ∈ Q, (1 : ℚ) / (((q - 1 : ℕ) : ℚ) ^ 2)) < (1 : ℚ) / (4 * (m₀ : ℚ)) ∧
    1 - (1 : ℚ) / (4 * (m₀ : ℚ)) <
      ∏ q ∈ Q, ((q : ℚ) * ((q - 2 : ℕ) : ℚ) / (((q - 1 : ℕ) : ℚ) ^ 2)) ∧
    (4 * m₀ - 1) * (∏ q ∈ Q, (q - 1)) ^ 2 <
      (4 * m₀) * ((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2))) ∧
    3 * (∏ q ∈ Q, (q - 1)) ^ 2 < 4 * ((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2))) := by
  dsimp only
  set a := (q_min - 1) / 2
  set m₀ := a - 1
  have ha2 : 2 ≤ a := by
    have h4 : 4 ≤ q_min - 1 := by linarith [Nat.sub_add_cancel (show 1 ≤ q_min by linarith)]
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
  have hm0_1 : 1 ≤ m₀ := by linarith [Nat.sub_add_cancel (show 1 ≤ a by linarith)]
  have hQ_odd : ∀ q ∈ Q, q % 2 = 1 := by
    intro q hq
    obtain ⟨hq_pr, hq_ge⟩ := hQ q hq
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_pr).mp (Nat.dvd_of_mod_eq_zero h0)
      linarith
    · exact h1
  set f : ℕ → ℕ := fun q => (q - 1) / 2
  have hf_eq : ∀ q ∈ Q, 2 * f q = q - 1 := by
    intro q hq
    have hodd := hQ_odd q hq
    have hdiv := Nat.div_add_mod q 2
    rw [hodd] at hdiv
    have hsub : q - 1 = 2 * (q / 2) := by
      have h1 : 1 ≤ q := by linarith [(hQ q hq).2]
      linarith [Nat.sub_add_cancel h1]
    dsimp [f]; rw [hsub, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have hf_inj : Set.InjOn f (Q : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hf_eq q1 hq1
    have h2 := hf_eq q2 hq2
    have hge1 : 1 ≤ q1 := by linarith [(hQ q1 hq1).2]
    have hge2 : 1 ≤ q2 := by linarith [(hQ q2 hq2).2]
    linarith [Nat.sub_add_cancel hge1, Nat.sub_add_cancel hge2]
  set b := Q.sup f
  have himg_sub : Q.image f ⊆ Finset.Icc a b := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_Icc.mpr ⟨?_, Finset.le_sup (f := f) hq⟩
    have hle : q_min - 1 ≤ q - 1 := Nat.sub_le_sub_right (hQ q hq).2 1
    exact Nat.div_le_div_right hle
  have hsum_eq : (∑ q ∈ Q, (1 : ℚ) / (((q - 1 : ℕ) : ℚ) ^ 2)) =
      ∑ m ∈ Q.image f, (1 : ℚ) / (4 * (m : ℚ) ^ 2) := by
    rw [Finset.sum_image hf_inj]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h2f : ((q - 1 : ℕ) : ℚ) = 2 * ((f q : ℕ) : ℚ) := by
      exact_mod_cast (hf_eq q hq).symm
    rw [h2f]; ring
  have hsum_lt : (∑ q ∈ Q, (1 : ℚ) / (((q - 1 : ℕ) : ℚ) ^ 2)) < (1 : ℚ) / (4 * (m₀ : ℚ)) := by
    rw [hsum_eq]
    have hle_icc : (∑ m ∈ Q.image f, (1 : ℚ) / (4 * (m : ℚ) ^ 2)) ≤
        ∑ m ∈ Finset.Icc a b, (1 : ℚ) / (4 * (m : ℚ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
    exact lt_of_le_of_lt hle_icc (even_recip_sq_sum_lt_tail ha2)
  have hfac_eq : ∀ q ∈ Q,
      ((q : ℚ) * ((q - 2 : ℕ) : ℚ) / (((q - 1 : ℕ) : ℚ) ^ 2)) =
        1 - (1 : ℚ) / (((q - 1 : ℕ) : ℚ) ^ 2) := by
    intro q hq
    have hq5 : 5 ≤ q := le_trans hqmin5 (hQ q hq).2
    have hq1_pos : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < q - 1 by linarith [Nat.sub_add_cancel (show 1 ≤ q by linarith)])
    have hq1_ne : ((q - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hq1_pos
    have h1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := Nat.cast_sub (by linarith)
    have h2 : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := Nat.cast_sub (by linarith)
    field_simp
    rw [h1, h2]; ring
  have hprod_gt : 1 - (1 : ℚ) / (4 * (m₀ : ℚ)) <
      ∏ q ∈ Q, ((q : ℚ) * ((q - 2 : ℕ) : ℚ) / (((q - 1 : ℕ) : ℚ) ^ 2)) := by
    rw [Finset.prod_congr rfl hfac_eq]
    have hbern := finset_bernoulli_prod_one_sub_ge Q
      (fun q => (1 : ℚ) / (((q - 1 : ℕ) : ℚ) ^ 2)) (fun q hq => by
        have hq5 : 5 ≤ q := le_trans hqmin5 (hQ q hq).2
        have h4 : (4 : ℚ) ≤ ((q - 1 : ℕ) : ℚ) := by
          exact_mod_cast (show 4 ≤ q - 1 by linarith [Nat.sub_add_cancel (show 1 ≤ q by linarith)])
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]; nlinarith)
    linarith
  have hden_pos : (0 : ℚ) < ((∏ q ∈ Q, (q - 1) : ℕ) : ℚ) ^ 2 := by
    have hpos : 0 < ∏ q ∈ Q, (q - 1) := Finset.prod_pos fun q hq => by
      have hq5 : 5 ≤ q := le_trans hqmin5 (hQ q hq).2
      linarith [Nat.sub_add_cancel (show 1 ≤ q by linarith)]
    rw [sq]; exact_mod_cast Nat.mul_pos hpos hpos
  have hprod_rew :
      ∏ q ∈ Q, ((q : ℚ) * ((q - 2 : ℕ) : ℚ) / (((q - 1 : ℕ) : ℚ) ^ 2)) =
      (((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2)) : ℕ) : ℚ) / (((∏ q ∈ Q, (q - 1) : ℕ) : ℚ) ^ 2) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
    push_cast; rfl
  rw [hprod_rew] at hprod_gt
  have hm0_posQ : (0 : ℚ) < 4 * (m₀ : ℚ) := by
    have : (0 : ℚ) < (m₀ : ℚ) := by exact_mod_cast (show 0 < m₀ by linarith)
    positivity
  have hnat_bound : (4 * m₀ - 1) * (∏ q ∈ Q, (q - 1)) ^ 2 <
      (4 * m₀) * ((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2))) := by
    have hq_ineq : (1 - (1 : ℚ) / (4 * (m₀ : ℚ))) * (((∏ q ∈ Q, (q - 1) : ℕ) : ℚ) ^ 2) <
        (((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2)) : ℕ) : ℚ) :=
      (lt_div_iff₀ hden_pos).mp hprod_gt
    have hmul4 : ((4 * (m₀ : ℚ) - 1) * (((∏ q ∈ Q, (q - 1) : ℕ) : ℚ) ^ 2)) <
        (4 * (m₀ : ℚ)) * (((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2)) : ℕ) : ℚ) := by
      have h := mul_lt_mul_of_pos_left hq_ineq hm0_posQ
      have hlhs : (4 * (m₀ : ℚ)) * ((1 - (1 : ℚ) / (4 * (m₀ : ℚ))) *
          (((∏ q ∈ Q, (q - 1) : ℕ) : ℚ) ^ 2)) =
          (4 * (m₀ : ℚ) - 1) * (((∏ q ∈ Q, (q - 1) : ℕ) : ℚ) ^ 2) := by
        field_simp
      linarith
    have h4m_sub : ((4 * m₀ - 1 : ℕ) : ℚ) = 4 * (m₀ : ℚ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ 4 * m₀ by linarith)]; push_cast; ring
    have hcast : (((4 * m₀ - 1) * (∏ q ∈ Q, (q - 1)) ^ 2 : ℕ) : ℚ) <
        (((4 * m₀) * ((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2))) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, h4m_sub, Nat.cast_mul, Nat.cast_ofNat]
      exact hmul4
    exact_mod_cast hcast
  have h34 : 3 * (∏ q ∈ Q, (q - 1)) ^ 2 < 4 * ((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2))) := by
    have h1 : 3 * (4 * m₀) ≤ 4 * (4 * m₀ - 1) := by
      have hsub := Nat.sub_add_cancel (show 1 ≤ 4 * m₀ by linarith)
      linarith
    have h2 : 3 * (4 * m₀) * (∏ q ∈ Q, (q - 1)) ^ 2 <
        4 * (4 * m₀) * ((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2))) := by
      calc 3 * (4 * m₀) * (∏ q ∈ Q, (q - 1)) ^ 2
          ≤ 4 * (4 * m₀ - 1) * (∏ q ∈ Q, (q - 1)) ^ 2 := Nat.mul_le_mul_right _ h1
        _ = 4 * ((4 * m₀ - 1) * (∏ q ∈ Q, (q - 1)) ^ 2) := by ring
        _ < 4 * ((4 * m₀) * ((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2)))) :=
            Nat.mul_lt_mul_of_pos_left hnat_bound (by norm_num)
        _ = 4 * (4 * m₀) * ((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2))) := by ring
    have hrew1 : 3 * (4 * m₀) * (∏ q ∈ Q, (q - 1)) ^ 2 =
        (4 * m₀) * (3 * (∏ q ∈ Q, (q - 1)) ^ 2) := by ring
    have hrew2 : 4 * (4 * m₀) * ((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2))) =
        (4 * m₀) * (4 * ((∏ q ∈ Q, q) * (∏ q ∈ Q, (q - 2)))) := by ring
    rw [hrew1, hrew2] at h2
    exact lt_of_mul_lt_mul_left h2 (Nat.zero_le _)
  exact ⟨hm0_1, hsum_lt, by rw [← hprod_rew] at hprod_gt; exact hprod_gt, hnat_bound, h34⟩

/-- **`R4.5`:** Full-Period Bilateral Anti-Synchronization & Quantitative Covariance Floor:
    combines `R4.3` + `R4.4` + `R1.5` on `Finset.range P_Q` for ANY finite prime-wave set `Q`
    (`q ≥ q_min ≥ 5`) and ANY affine paired progression `(step * j + b₁, step * j + b₂)`
    (covering `6k ± 1`, `(R5, R7)`, `(R11, R1)`, and ALL Polignac `2h` shifts):
    1. Exact bilateral covariance: `P_Q * Tw = (P_Q - Tm)(P_Q - Tp) + (P_Q * Jb - Tm * Tp)`;
    2. **Uniform anti-synchronization floor (`ρ_CRT(Q) > -1/4 > -1` for ALL finite `Q`!)**:
       `-((P_Q - Tm)(P_Q - Tp)) < 4 * bilateralCovarianceInt P_Q Tm Tp Jb`;
    3. **Sharp tail convergence (`ρ_CRT(Q) > -1 / (4 * m₀) → 0` as `q_min → ∞`!)**:
       `-((P_Q - Tm)(P_Q - Tp)) < (4 * m₀) * bilateralCovarianceInt P_Q Tm Tp Jb`! -/
theorem harmonic_full_period_covariance_anti_synchronization_floor
    (Q : Finset ℕ) {q_min step b₁ b₂ : ℕ} (hqmin5 : 5 ≤ q_min) (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ q_min ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let Tw := (harmonicBothOpen Q step b₁ b₂).card
    let Tm := (harmonicHitRail Q step b₁).card
    let Tp := (harmonicHitRail Q step b₂).card
    let Jb := (harmonicHitBoth Q step b₁ b₂).card
    let m₀ := (q_min - 1) / 2 - 1
    1 ≤ m₀ ∧
    (P : ℤ) * (Tw : ℤ) =
      ((P - Tm : ℕ) : ℤ) * ((P - Tp : ℕ) : ℤ) + bilateralCovarianceInt P Tm Tp Jb ∧
    -(((P - Tm : ℕ) : ℤ) * ((P - Tp : ℕ) : ℤ)) <
      4 * bilateralCovarianceInt P Tm Tp Jb ∧
    -(((P - Tm : ℕ) : ℤ) * ((P - Tp : ℕ) : ℤ)) <
      (4 * (m₀ : ℤ)) * bilateralCovarianceInt P Tm Tp Jb := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set m₀ := (q_min - 1) / 2 - 1
  have hQ5 : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) :=
    fun q hq => ⟨(hQ q hq).1, le_trans hqmin5 (hQ q hq).2.1, (hQ q hq).2.2.1, (hQ q hq).2.2.2⟩
  have hcrt := harmonic_crt_exact_counts_and_periodic_non_extinction Q step b₁ b₂ hQ5 hb
  have htail := prime_tail_anti_synchronization_product_floor Q hqmin5
    (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩)
  have hbase := bilateral_m64_conservation_and_quadratic_covariance (Finset.range P)
    (fun j => ∃ q ∈ Q, q ∣ (step * j + b₁)) (fun j => ∃ q ∈ Q, q ∣ (step * j + b₂))
  have hboth_eq : (Finset.range P).filter (fun j =>
      ¬ (∃ q ∈ Q, q ∣ (step * j + b₁)) ∧ ¬ (∃ q ∈ Q, q ∣ (step * j + b₂))) =
      harmonicBothOpen Q step b₁ b₂ := by
    unfold harmonicBothOpen
    refine Finset.filter_congr fun j _ => ?_
    push Not
    exact ⟨fun ⟨h1, h2⟩ q hq => ⟨h1 q hq, h2 q hq⟩,
      fun h => ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩⟩
  have hcov : (P : ℤ) * ((harmonicBothOpen Q step b₁ b₂).card : ℤ) =
      ((P - (harmonicHitRail Q step b₁).card : ℕ) : ℤ) *
        ((P - (harmonicHitRail Q step b₂).card : ℕ) : ℤ) +
      bilateralCovarianceInt P (harmonicHitRail Q step b₁).card
        (harmonicHitRail Q step b₂).card (harmonicHitBoth Q step b₁ b₂).card := by
    have h := hbase.2.2.2.1
    rw [hboth_eq, Finset.card_range] at h
    exact h
  have hPm : P - (harmonicHitRail Q step b₁).card = ∏ q ∈ Q, (q - 1) := hcrt.2.2.2.1
  have hPp : P - (harmonicHitRail Q step b₂).card = ∏ q ∈ Q, (q - 1) := hcrt.2.2.2.2.1
  have hTw : (harmonicBothOpen Q step b₁ b₂).card = ∏ q ∈ Q, (q - 2) := hcrt.1
  have hsq_eq : (∏ q ∈ Q, (q - 1)) ^ 2 =
      (P - (harmonicHitRail Q step b₁).card) * (P - (harmonicHitRail Q step b₂).card) := by
    rw [sq, hPm, hPp]
  have h34_z : (3 : ℤ) * (((P - (harmonicHitRail Q step b₁).card : ℕ) : ℤ) *
        ((P - (harmonicHitRail Q step b₂).card : ℕ) : ℤ)) <
      (4 : ℤ) * ((P : ℤ) * ((harmonicBothOpen Q step b₁ b₂).card : ℤ)) := by
    have h := htail.2.2.2.2
    rw [← hTw, hsq_eq] at h
    have hz : ((3 * ((P - (harmonicHitRail Q step b₁).card) * (P - (harmonicHitRail Q step b₂).card)) : ℕ) : ℤ) <
        ((4 * (P * (harmonicBothOpen Q step b₁ b₂).card) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hz; exact hz
  have hm0_z : ((4 * (m₀ : ℤ) - 1) * (((P - (harmonicHitRail Q step b₁).card : ℕ) : ℤ) *
        ((P - (harmonicHitRail Q step b₂).card : ℕ) : ℤ))) <
      (4 * (m₀ : ℤ)) * ((P : ℤ) * ((harmonicBothOpen Q step b₁ b₂).card : ℤ)) := by
    have h := htail.2.2.2.1
    rw [← hTw, hsq_eq] at h
    have hz : (((4 * m₀ - 1) * ((P - (harmonicHitRail Q step b₁).card) * (P - (harmonicHitRail Q step b₂).card)) : ℕ) : ℤ) <
        (((4 * m₀) * (P * (harmonicBothOpen Q step b₁ b₂).card) : ℕ) : ℤ) := by exact_mod_cast h
    have h4m_sub : ((4 * m₀ - 1 : ℕ) : ℤ) = 4 * (m₀ : ℤ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ 4 * m₀ by linarith [htail.1])]; push_cast; ring
    push_cast at hz; rw [h4m_sub] at hz; exact hz
  refine ⟨htail.1, hcov, ?_, ?_⟩
  · linarith
  · have hmul : (4 * (m₀ : ℤ)) * ((P : ℤ) * ((harmonicBothOpen Q step b₁ b₂).card : ℤ)) =
        (4 * (m₀ : ℤ)) * (((P - (harmonicHitRail Q step b₁).card : ℕ) : ℤ) *
          ((P - (harmonicHitRail Q step b₂).card : ℕ) : ℤ)) +
        (4 * (m₀ : ℤ)) * bilateralCovarianceInt P (harmonicHitRail Q step b₁).card
          (harmonicHitRail Q step b₂).card (harmonicHitBoth Q step b₁ b₂).card := by
      rw [hcov]; ring
    linarith

/-- **`R4.6`:** Four-Species `(R5, R7)` & `(R11, R1)` Explicit Instantiation Corollary:
    for ANY finite set `Q` of primes `q ≥ 5`, BOTH the square-immune `(R5, R7)` rail (`12j + 5, 12j + 7`)
    AND the `(R11, R1)` rail (`12j + 11, 12j + 13`) independently retain `∏_{q ∈ Q} (q - 2) ≥ 3^{|Q|}`
    open twin slots per harmonic period `P_Q`, with `ρ_CRT(Q) > -1/4` on EACH rail! -/
theorem four_species_both_twin_rails_anti_synchronized
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q) :
    let P := ∏ q ∈ Q, q
    ((harmonicBothOpen Q 12 5 7).card = ∏ q ∈ Q, (q - 2) ∧
     3 ^ Q.card ≤ (harmonicBothOpen Q 12 5 7).card ∧
     -(((P - (harmonicHitRail Q 12 5).card : ℕ) : ℤ) *
         ((P - (harmonicHitRail Q 12 7).card : ℕ) : ℤ)) <
       4 * bilateralCovarianceInt P (harmonicHitRail Q 12 5).card
         (harmonicHitRail Q 12 7).card (harmonicHitBoth Q 12 5 7).card) ∧
    ((harmonicBothOpen Q 12 11 13).card = ∏ q ∈ Q, (q - 2) ∧
     3 ^ Q.card ≤ (harmonicBothOpen Q 12 11 13).card ∧
     -(((P - (harmonicHitRail Q 12 11).card : ℕ) : ℤ) *
         ((P - (harmonicHitRail Q 12 13).card : ℕ) : ℤ)) <
       4 * bilateralCovarianceInt P (harmonicHitRail Q 12 11).card
         (harmonicHitRail Q 12 13).card (harmonicHitBoth Q 12 11 13).card) := by
  dsimp only
  have hQ12 : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime 12 q ∧ ¬ (q ∣ 2) := by
    intro q hq
    obtain ⟨hq_pr, hq5⟩ := hQ q hq
    have hcop := (seed_alignment_2_3_4_and_four_species_twin_split.1.2.2.2 q hq_pr hq5).1.symm
    refine ⟨hq_pr, hq5, hcop, fun hd => ?_⟩
    linarith [Nat.le_of_dvd (by norm_num : 0 < 2) hd]
  have h57_c := harmonic_crt_exact_counts_and_periodic_non_extinction Q 12 5 7 hQ12 (by norm_num)
  have h57_f := harmonic_full_period_covariance_anti_synchronization_floor Q (q_min := 5)
    (step := 12) (b₁ := 5) (b₂ := 7) le_rfl (by norm_num) hQ12
  have h11_c := harmonic_crt_exact_counts_and_periodic_non_extinction Q 12 11 13 hQ12 (by norm_num)
  have h11_f := harmonic_full_period_covariance_anti_synchronization_floor Q (q_min := 5)
    (step := 12) (b₁ := 11) (b₂ := 13) le_rfl (by norm_num) hQ12
  exact ⟨⟨h57_c.1, h57_c.2.1, h57_f.2.2.1⟩, ⟨h11_c.1, h11_c.2.1, h11_f.2.2.1⟩⟩

-- ============================================================================
-- SECTION 4: RECIPROCAL PRIMORIAL-HORIZON SILENCE THEOREM (p_k > P_n# SILENCE!)
-- ============================================================================

/-- **`R4.7`:** Generalized Reciprocal Primorial-Horizon Silence Theorem:
    for ANY wheel support `W` (e.g., primorial `P_n#`) and next-prime floor `q_next ≥ 2` such that
    every prime `ℓ < q_next` divides `W`:
    1. **Universal `2 * W` Silence in `ℕ`:** NO prime `p_k > W` can properly divide ANY integer
       `x ≤ 2 * W` (`p_k ∣ x ∧ p_k < x` is impossible because `2 * p_k > 2 * W`);
    2. **General Reciprocal Distance Cutoff on `[1, X]`:** on `W`-coprime integers `x ≤ X`,
       ANY proper prime divisor `p_k` satisfies `p_k * q_next ≤ x ≤ X` (hence `p_k ≤ X / q_next`!),
       so EVERY prime `p_k > X / q_next` is **100% SILENT** on the `W`-coprime wheel up to `X`;
    3. **Extended `q_next * W` Silence (`p_{n+1}` Full Primorial Periods!):** NO prime `p_k > W`
       can properly obstruct ANY `W`-coprime `2h`-shift Polignac/Twin pair `(x, x + 2*h)` with
       `x + 2*h ≤ q_next * W` (nor ANY `W`-coprime slot in the first period `[1, W]` if `p_k > W / q_next`)! -/
theorem primorial_reciprocal_silence_and_active_band_cutoff
    {W q_next : ℕ} (hq_ge2 : 2 ≤ q_next)
    (hW_covers : ∀ ℓ : ℕ, ℓ < q_next → Nat.Prime ℓ → ℓ ∣ W) :
    (∀ p_k x : ℕ, W < p_k → x ≤ 2 * W → ¬ (p_k ∣ x ∧ p_k < x)) ∧
    (∀ X p_k x : ℕ, Nat.Coprime x W → x ≤ X → p_k ∣ x → p_k < x →
      p_k * q_next ≤ x ∧ p_k ≤ X / q_next) ∧
    (∀ h p_k x : ℕ, W < p_k → Nat.Coprime x W → Nat.Coprime (x + 2 * h) W →
      x + 2 * h ≤ q_next * W →
      ¬ (p_k ∣ x ∧ p_k < x) ∧ ¬ (p_k ∣ (x + 2 * h) ∧ p_k < x + 2 * h)) := by
  have hrecip : ∀ X p_k x : ℕ, Nat.Coprime x W → x ≤ X → p_k ∣ x → p_k < x →
      p_k * q_next ≤ x ∧ p_k ≤ X / q_next := by
    intro X p_k x hcop hxX ⟨c, hxc⟩ hlt
    have hc2 : 2 ≤ c := by
      by_contra hlt2
      rcases eq_or_lt_of_le (Nat.zero_le c) with h0 | hpos
      · rw [← h0, mul_zero] at hxc; linarith
      · have hc1 : c = 1 := le_antisymm (by linarith) (Nat.succ_le_of_lt hpos)
        rw [hc1, mul_one] at hxc; linarith
    have hc_cop : Nat.Coprime c W := (Nat.coprime_mul_iff_left.mp (hxc ▸ hcop)).2
    have hmin_ge : q_next ≤ c.minFac := by
      by_contra hlt_q
      have hm_pr : Nat.Prime c.minFac := Nat.minFac_prime (by linarith)
      exact hm_pr.not_dvd_one
        (hc_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd c) (hW_covers _ (Nat.lt_of_not_ge hlt_q) hm_pr))
    have hc_ge : q_next ≤ c := le_trans hmin_ge (Nat.minFac_le (by linarith))
    have hmul : p_k * q_next ≤ x := by
      rw [hxc]; exact Nat.mul_le_mul_left p_k hc_ge
    refine ⟨hmul, (Nat.le_div_iff_mul_le (by linarith)).mpr (le_trans hmul hxX)⟩
  refine ⟨?_, hrecip, ?_⟩
  · intro p_k x hWp hx2W ⟨⟨c, hxc⟩, hlt⟩
    have hc2 : 2 ≤ c := by
      by_contra hlt2
      rcases eq_or_lt_of_le (Nat.zero_le c) with h0 | hpos
      · rw [← h0, mul_zero] at hxc; linarith
      · have hc1 : c = 1 := le_antisymm (by linarith) (Nat.succ_le_of_lt hpos)
        rw [hc1, mul_one] at hxc; linarith
    have : 2 * p_k ≤ x := by rw [hxc]; nlinarith
    linarith
  · intro h p_k x hWp hcx hcy hxy_le
    refine ⟨?_, ?_⟩
    · rintro ⟨hd, hlt⟩
      have hmul := (hrecip (q_next * W) p_k x hcx (by linarith) hd hlt).1
      nlinarith
    · rintro ⟨hd, hlt⟩
      have hmul := (hrecip (q_next * W) p_k (x + 2 * h) hcy hxy_le hd hlt).1
      nlinarith

end

#print axioms seed_alignment_2_3_4_and_four_species_twin_split
#print axioms affine_single_prime_full_period_counts
#print axioms crt_periodic_filter_card_prod
#print axioms harmonic_crt_exact_counts_and_periodic_non_extinction
#print axioms finset_bernoulli_prod_one_sub_ge
#print axioms even_recip_sq_sum_lt_tail
#print axioms prime_tail_anti_synchronization_product_floor
#print axioms harmonic_full_period_covariance_anti_synchronization_floor
#print axioms four_species_both_twin_rails_anti_synchronized
#print axioms primorial_reciprocal_silence_and_active_band_cutoff

end ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
