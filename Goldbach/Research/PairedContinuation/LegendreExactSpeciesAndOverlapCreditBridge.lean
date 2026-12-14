module

public import Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge

@[expose] public section

/-!
# `20-M2` — Pure-`ℕ` Legendre Exact Species, Overlap Credit & Multi-Period `W`-Tile Bridge
Pure discrete (`LAW-4` / `LAW-5`, zero floating-point/analytic imports, zero choice) bridge:
all-`N` cubic cofactor cutoff & prospective triprime `r ≤ N` bound, exact `0 / 1 / 2` overlap
credit & 4-species partition, credited hybrid prime existence, un-capped multi-period `W`-tile
subadditivity & divisibility monotonicity (`19# ≤ 17# ≤ 13#`), and Pillar-12 export bundle.
-/

-- SECTION 1: ALL-`N` CUBIC COFACTOR CUTOFF & PROSPECTIVE TRIPRIME BOUND

/-- Every integer `p > ⌊√N⌋` satisfies `N + 1 ≤ p^2`. -/
theorem nextPrime_sq_ge_succ (N p : ℕ) (hp : Nat.sqrt N < p) : N + 1 ≤ p ^ 2 := by
  have h2 : Nat.sqrt N + 1 ≤ p := Nat.succ_le_of_lt hp
  rw [pow_two]; exact le_trans (Nat.succ_le_of_lt (Nat.lt_succ_sqrt N)) (Nat.mul_le_mul h2 h2)

/-- **All-`N` Cubic Cofactor Cutoff (`Runs 23 & 24 A1`):** `⌊√N⌋ < p ≤ q → ((N + 1)^2 - 1) / q < p^3`. -/
theorem cubic_cofactor_cutoff_of_isqrt {N p q : ℕ} (hp : Nat.sqrt N < p) (hpq : p ≤ q) :
    ((N + 1) * (N + 1) - 1) / q < p ^ 3 := by
  have hq_pos : 0 < q := lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hp) hpq
  have hsq : N + 1 ≤ p ^ 2 := nextPrime_sq_ge_succ N p hp
  have hlt : (N + 1) * (N + 1) - 1 < (N + 1) * (N + 1) :=
    Nat.sub_lt (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos N)) Nat.one_pos
  have h4 : (N + 1) * (N + 1) ≤ p ^ 3 * q :=
    calc (N + 1) * (N + 1) ≤ p ^ 2 * p ^ 2 := Nat.mul_le_mul hsq hsq
      _ = p ^ 3 * p := by ring
      _ ≤ p ^ 3 * q := Nat.mul_le_mul_left (p ^ 3) hpq
  exact (Nat.div_lt_iff_lt_mul hq_pos).mpr (lt_of_lt_of_le hlt h4)

/-- No cofactor `≤ ((N + 1)^2 - 1) / q` is a product of three factors `a, b, c ≥ p > ⌊√N⌋`. -/
theorem cofactor_at_most_two_prime_factors {N p q a b c : ℕ}
    (hp : Nat.sqrt N < p) (hpq : p ≤ q) (ha : p ≤ a) (hb : p ≤ b) (hc : p ≤ c)
    (hle : a * b * c ≤ ((N + 1) * (N + 1) - 1) / q) : False := by
  have hcube : p ^ 3 ≤ a * b * c :=
    calc p ^ 3 = p * p * p := by ring
      _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  exact Nat.not_lt_of_ge (le_trans hcube hle) (cubic_cofactor_cutoff_of_isqrt hp hpq)

/-- **Prospective Triprime Bound (`Runs 23 B2 & 24 A1`):** `⌊√N⌋ < p ≤ q ≤ r`, `p q r ≤ (N+1)^2 - 1 → r ≤ N`. -/
theorem triprime_third_factor_le_N {N p q r : ℕ}
    (hp : Nat.sqrt N < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hU : p * q * r ≤ (N + 1) * (N + 1) - 1) : r ≤ N := by
  have _ : p ≤ r := le_trans hpq hqr
  have hpq_ge : N + 1 ≤ p * q :=
    le_trans (nextPrime_sq_ge_succ N p hp) (by rw [pow_two]; exact Nat.mul_le_mul_left p hpq)
  have hlt : (N + 1) * r < (N + 1) * (N + 1) :=
    calc (N + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r hpq_ge
      _ ≤ (N + 1) * (N + 1) - 1 := hU
      _ < (N + 1) * (N + 1) := Nat.sub_lt (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos N)) Nat.one_pos
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)

/-- All three factors of a shell triprime `⌊√N⌋ < p ≤ q ≤ r` with `p q r ≤ (N+1)^2 - 1` satisfy `≤ N`. -/
theorem triprime_all_factors_le_N {N p q r : ℕ}
    (hp : Nat.sqrt N < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hU : p * q * r ≤ (N + 1) * (N + 1) - 1) : p ≤ N ∧ q ≤ N ∧ r ≤ N := by
  have hr := triprime_third_factor_le_N hp hpq hqr hU
  exact ⟨le_trans (le_trans hpq hqr) hr, le_trans hqr hr, hr⟩

-- SECTION 2: EXACT ALL-`N` LEGENDRE SPECIES IDENTITY & CREDITED HYBRID THEOREM

/-- Total overlap credit `C(N; z) = ∑_{m ∈ T(N) comp} (omegaLe N m - 1)`. -/
def overlapCredit (N z : ℕ) : ℕ :=
  ∑ m ∈ (headSurvivors N z).filter (fun m => ¬ Nat.Prime m), (omegaLe N m - 1)
/-- Composite head-survivors with `omegaLe N m = 1` (semiprimes and prime cubes, credit `0`). -/
def semiprimeSurvivors (N z : ℕ) : Finset ℕ :=
  (headSurvivors N z).filter (fun m => ¬ Nat.Prime m ∧ omegaLe N m = 1)
/-- Composite head-survivors with `omegaLe N m = 2` (repeated noncube triprimes, credit `1`). -/
def repeatedNoncubeSurvivors (N z : ℕ) : Finset ℕ :=
  (headSurvivors N z).filter (fun m => ¬ Nat.Prime m ∧ omegaLe N m = 2)
/-- Composite head-survivors with `omegaLe N m = 3` (squarefree triprimes, credit `2`). -/
def sqfreeTriprimeSurvivors (N z : ℕ) : Finset ℕ :=
  (headSurvivors N z).filter (fun m => ¬ Nat.Prime m ∧ omegaLe N m = 3)
/-- Multi-owner composite head-survivors (`omegaLe N m ∈ {2, 3}`). -/
def triprimeSurvivors (N z : ℕ) : Finset ℕ :=
  (headSurvivors N z).filter (fun m => ¬ Nat.Prime m ∧ (omegaLe N m = 2 ∨ omegaLe N m = 3))

private theorem one_le_omegaLe_of_composite_headSurvivor {N z m : ℕ}
    (hm : m ∈ headSurvivors N z) (hcomp : ¬ Nat.Prime m) : 1 ≤ omegaLe N m := by
  obtain ⟨_, hq_m, _⟩ := composite_headSurvivor_firstOwner_mem_cofactorClearSet (le_refl z) hm hcomp
  obtain ⟨hq_Ioc, hq_pr⟩ := Finset.mem_filter.mp hq_m
  exact Finset.card_pos.mpr ⟨m.minFac, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, (Finset.mem_Ioc.mp hq_Ioc).2⟩, hq_pr, Nat.minFac_dvd m⟩⟩

private theorem eq_one_or_two_or_three {k : ℕ} (h1 : 1 ≤ k) (h3 : k ≤ 3) :
    k = 1 ∨ k = 2 ∨ k = 3 := by
  rcases k with _ | _ | _ | _ | k <;> [linarith; exact Or.inl rfl; exact Or.inr (Or.inl rfl);
    exact Or.inr (Or.inr rfl); linarith]

private theorem disjoint_rep_sqfree (N z : ℕ) :
    Disjoint (repeatedNoncubeSurvivors N z) (sqfreeTriprimeSurvivors N z) :=
  Finset.disjoint_left.mpr fun m h2 h3 => by
    have := (Finset.mem_filter.mp h2).2.2; have := (Finset.mem_filter.mp h3).2.2; linarith

private theorem triprimeSurvivors_eq_union (N z : ℕ) :
    triprimeSurvivors N z = repeatedNoncubeSurvivors N z ∪ sqfreeTriprimeSurvivors N z := by
  ext m
  simp only [triprimeSurvivors, repeatedNoncubeSurvivors, sqfreeTriprimeSurvivors,
    Finset.mem_union, Finset.mem_filter]
  exact ⟨fun ⟨hm, hnp, h23⟩ => h23.elim (fun h2 => Or.inl ⟨hm, hnp, h2⟩) (fun h3 => Or.inr ⟨hm, hnp, h3⟩),
    fun h => h.elim (fun ⟨hm, hnp, h2⟩ => ⟨hm, hnp, Or.inl h2⟩) (fun ⟨hm, hnp, h3⟩ => ⟨hm, hnp, Or.inr h3⟩)⟩

/-- Exact cardinality decomposition of `triprimeSurvivors` into `omegaLe = 2` and `omegaLe = 3`. -/
theorem triprimeSurvivors_card_eq (N z : ℕ) :
    (triprimeSurvivors N z).card =
      (repeatedNoncubeSurvivors N z).card + (sqfreeTriprimeSurvivors N z).card := by
  rw [triprimeSurvivors_eq_union, Finset.card_union_of_disjoint (disjoint_rep_sqfree N z)]

private theorem composite_headSurvivors_species_decomp (N : ℕ) :
    (headSurvivors N (Nat.sqrt N)).filter (fun m => ¬ Nat.Prime m) =
      semiprimeSurvivors N (Nat.sqrt N) ∪
        (repeatedNoncubeSurvivors N (Nat.sqrt N) ∪ sqfreeTriprimeSurvivors N (Nat.sqrt N)) ∧
    Disjoint (semiprimeSurvivors N (Nat.sqrt N))
      (repeatedNoncubeSurvivors N (Nat.sqrt N) ∪ sqfreeTriprimeSurvivors N (Nat.sqrt N)) ∧
    Disjoint (repeatedNoncubeSurvivors N (Nat.sqrt N)) (sqfreeTriprimeSurvivors N (Nat.sqrt N)) := by
  refine ⟨?_, ?_, disjoint_rep_sqfree N (Nat.sqrt N)⟩
  · ext m
    simp only [semiprimeSurvivors, repeatedNoncubeSurvivors, sqfreeTriprimeSurvivors,
      Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hm, hnp⟩ => ?_, fun h => ?_⟩
    · rcases eq_one_or_two_or_three (one_le_omegaLe_of_composite_headSurvivor hm hnp)
        (four_factor_extinction_omegaLe_le_three hm) with h1 | h2 | h3
      · exact Or.inl ⟨hm, hnp, h1⟩
      · exact Or.inr (Or.inl ⟨hm, hnp, h2⟩)
      · exact Or.inr (Or.inr ⟨hm, hnp, h3⟩)
    · rcases h with ⟨hm, hnp, _⟩ | ⟨hm, hnp, _⟩ | ⟨hm, hnp, _⟩ <;> exact ⟨hm, hnp⟩
  · refine Finset.disjoint_left.mpr fun m h1 h23 => ?_
    have := (Finset.mem_filter.mp h1).2.2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · have := (Finset.mem_filter.mp h2).2.2; linarith
    · have := (Finset.mem_filter.mp h3).2.2; linarith

private theorem headSurvivors_filter_prime_eq_shellPrimes {N z : ℕ} (hz : z ≤ N * N) :
    (headSurvivors N z).filter Nat.Prime = shellPrimes N := by
  ext p; simp only [headSurvivors, shellPrimes, Finset.mem_filter]
  refine ⟨fun ⟨⟨hp_s, _⟩, hp⟩ => ⟨hp_s, hp⟩, fun ⟨hp_s, hp⟩ => ⟨⟨hp_s, fun q hq hqz hqp => ?_⟩, hp⟩⟩
  have hlo := (Finset.mem_Ioc.mp hp_s).1
  exact (hp.eq_one_or_self_of_dvd q hqp).elim hq.ne_one (fun heq => by linarith)

/-- **Exact `0 / 1 / 2` Overlap-Credit Weighting (`Runs 23 & 24`):**
    `overlapCredit N ⌊√N⌋ = |repeatedNoncube| + 2 * |sqfreeTriprime|`. -/
theorem overlapCredit_eq_rep_add_two_mul_sqfree (N : ℕ) (hN : 1 ≤ N) :
    overlapCredit N (Nat.sqrt N) =
      (repeatedNoncubeSurvivors N (Nat.sqrt N)).card +
        2 * (sqfreeTriprimeSurvivors N (Nat.sqrt N)).card := by
  have _ : 0 < N := hN
  obtain ⟨hunion, hdisj1, hdisj23⟩ := composite_headSurvivors_species_decomp N
  unfold overlapCredit; rw [hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj23]
  have hs1 : ∑ m ∈ semiprimeSurvivors N (Nat.sqrt N), (omegaLe N m - 1) = 0 :=
    Finset.sum_eq_zero fun m hm => by rw [(Finset.mem_filter.mp hm).2.2]; rfl
  have hs2 : ∑ m ∈ repeatedNoncubeSurvivors N (Nat.sqrt N), (omegaLe N m - 1) =
      (repeatedNoncubeSurvivors N (Nat.sqrt N)).card := by
    rw [Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2.2]]; simp
  have hs3 : ∑ m ∈ sqfreeTriprimeSurvivors N (Nat.sqrt N), (omegaLe N m - 1) =
      2 * (sqfreeTriprimeSurvivors N (Nat.sqrt N)).card := by
    rw [Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2.2],
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hs1, hs2, hs3, zero_add]

/-- **Exact All-`N` Legendre Species Conservation Identity:**
    `|T(N)| + overlapCredit(N) = |P(N)| + D_z(N; z)` at `z = ⌊√N⌋`. -/
theorem legendre_exact_species_card_identity (N : ℕ) (hN : 1 ≤ N) :
    (headSurvivors N (Nat.sqrt N)).card + overlapCredit N (Nat.sqrt N) =
      (shellPrimes N).card + headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) :=
  legendre_fullHeadAligned_exact_identity
    (le_trans (Nat.sqrt_le_self N) (Nat.le_mul_of_pos_right N hN))

/-- **Exact 4-Species Partition:** `|T| = |P| + |omegaLe=1| + |omegaLe=2| + |omegaLe=3|` at `z = ⌊√N⌋`. -/
theorem legendre_exact_species_partition (N : ℕ) (hN : 1 ≤ N) :
    (headSurvivors N (Nat.sqrt N)).card =
      (shellPrimes N).card + (semiprimeSurvivors N (Nat.sqrt N)).card +
        (repeatedNoncubeSurvivors N (Nat.sqrt N)).card +
        (sqfreeTriprimeSurvivors N (Nat.sqrt N)).card := by
  have hz : Nat.sqrt N ≤ N * N := le_trans (Nat.sqrt_le_self N) (Nat.le_mul_of_pos_right N hN)
  obtain ⟨hunion, hdisj1, hdisj23⟩ := composite_headSurvivors_species_decomp N
  have hsplit : (headSurvivors N (Nat.sqrt N)).card =
      (shellPrimes N).card + ((headSurvivors N (Nat.sqrt N)).filter (fun m => ¬ Nat.Prime m)).card := by
    rw [← headSurvivors_filter_prime_eq_shellPrimes hz]
    exact (Finset.card_filter_add_card_filter_not (s := headSurvivors N (Nat.sqrt N)) Nat.Prime).symm
  have hcomp : ((headSurvivors N (Nat.sqrt N)).filter (fun m => ¬ Nat.Prime m)).card =
      (semiprimeSurvivors N (Nat.sqrt N)).card +
        ((repeatedNoncubeSurvivors N (Nat.sqrt N)).card + (sqfreeTriprimeSurvivors N (Nat.sqrt N)).card) := by
    rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj23]
  linarith

/-- **Exact `ℕ`-Safe Subtraction Identities:** `|P| = |T| - |S2| - |N3|` and `|P| = |T| + C - D_z`. -/
theorem legendre_exact_P_eq_T_sub_S2_sub_N3 (N : ℕ) (hN : 1 ≤ N) :
    (shellPrimes N).card =
      (headSurvivors N (Nat.sqrt N)).card - (semiprimeSurvivors N (Nat.sqrt N)).card -
        (triprimeSurvivors N (Nat.sqrt N)).card ∧
    (shellPrimes N).card =
      (headSurvivors N (Nat.sqrt N)).card + overlapCredit N (Nat.sqrt N) -
        headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) := by
  have hpart := legendre_exact_species_partition N hN
  have htri := triprimeSurvivors_card_eq N (Nat.sqrt N)
  have hid := legendre_exact_species_card_identity N hN
  exact ⟨by rw [Nat.sub_sub]; exact Nat.eq_sub_of_add_eq (by linarith), Nat.eq_sub_of_add_eq hid.symm⟩

/-- **Credited Hybrid Prime-Existence Receiver (`388/388` at `δ = 0.30`):**
    `D_z ≤ U_wide + D_narrow`, `C_lo ≤ C`, and `U_wide + D_narrow < |T| + C_lo` certify a prime. -/
theorem legendre_credited_hybrid_prime_exists {N U_wide D_narrow C_lo : ℕ} (hN : 1 ≤ N)
    (hD : headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤ U_wide + D_narrow)
    (hC : C_lo ≤ overlapCredit N (Nat.sqrt N))
    (hmargin : U_wide + D_narrow < (headSurvivors N (Nat.sqrt N)).card + C_lo) :
    ∃ p ∈ shellIoc N, Nat.Prime p := by
  have hid := legendre_exact_species_card_identity N hN
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by linarith : 0 < (shellPrimes N).card)
  exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

/-- Credited specialization to cyclic `W`-tile wide band plus exact narrow band. -/
theorem legendre_credited_cyclicWide_exactNarrow_prime_exists {N Q_split W C_lo : ℕ}
    (hN : 1 ≤ N) (hzQ : Nat.sqrt N ≤ Q_split) (hQN : Q_split ≤ N)
    (hW : 1 ≤ W) (hW_le : ∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ Nat.sqrt N)
    (hC : C_lo ≤ overlapCredit N (Nat.sqrt N))
    (hlt : (∑ q ∈ (Finset.Ioc (Nat.sqrt N) Q_split).filter Nat.Prime,
        cyclicCoprimeMax W (((N + 1) * (N + 1) - 1) / q - N * N / q)) +
      (∑ q ∈ (Finset.Ioc Q_split N).filter Nat.Prime, (cofactorClearSet N (Nat.sqrt N) q).card) <
      (headSurvivors N (Nat.sqrt N)).card + C_lo) :
    ∃ p ∈ shellIoc N, Nat.Prime p := by
  have hu : (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime =
      (Finset.Ioc (Nat.sqrt N) Q_split).filter Nat.Prime ∪ (Finset.Ioc Q_split N).filter Nat.Prime := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨hzq, hqN⟩, hpr⟩ => if hqQ : q ≤ Q_split then Or.inl ⟨⟨hzq, hqQ⟩, hpr⟩
        else Or.inr ⟨⟨Nat.lt_of_not_ge hqQ, hqN⟩, hpr⟩,
      fun h => h.elim (fun ⟨⟨hzq, hqQ⟩, hpr⟩ => ⟨⟨hzq, le_trans hqQ hQN⟩, hpr⟩)
        (fun ⟨⟨hQq, hqN⟩, hpr⟩ => ⟨⟨lt_of_le_of_lt hzQ hQq, hqN⟩, hpr⟩)⟩
  have hd : Disjoint ((Finset.Ioc (Nat.sqrt N) Q_split).filter Nat.Prime)
      ((Finset.Ioc Q_split N).filter Nat.Prime) := Finset.disjoint_left.mpr fun q h1 h2 =>
    Nat.not_lt_of_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
  have hsplit : headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) =
      (∑ q ∈ (Finset.Ioc (Nat.sqrt N) Q_split).filter Nat.Prime, (cofactorClearSet N (Nat.sqrt N) q).card) +
      (∑ q ∈ (Finset.Ioc Q_split N).filter Nat.Prime, (cofactorClearSet N (Nat.sqrt N) q).card) := by
    unfold headAlignedDebit; rw [hu, Finset.sum_union hd]
  have hwide := Finset.sum_le_sum (s := (Finset.Ioc (Nat.sqrt N) Q_split).filter Nat.Prime) fun q _ =>
    cofactorClearSet_card_le_cyclicCoprimeMax (N := N) (h := Nat.sqrt N) (q := q) hW hW_le
  exact legendre_credited_hybrid_prime_exists hN (by linarith) hC hlt

-- SECTION 3: UN-CAPPED MULTI-PERIOD `W`-TILE SUBADDITIVITY & WHEEL MONOTONICITY

private theorem add_mod_left_mod (a b W : ℕ) : (a + b) % W = (a % W + b) % W := by
  rw [Nat.add_mod a b W, Nat.add_mod (a % W) b W, Nat.mod_mod]
private theorem coprime_mod_iff (a W : ℕ) : Nat.Coprime a W ↔ Nat.Coprime (a % W) W := by
  unfold Nat.Coprime; rw [Nat.gcd_comm a W, Nat.gcd_rec]
private theorem coprime_add_iff_mod_add (a j W : ℕ) :
    Nat.Coprime (a + j) W ↔ Nat.Coprime (a % W + j) W := by
  rw [coprime_mod_iff (a + j) W, add_mod_left_mod a j W, ← coprime_mod_iff (a % W + j) W]

private theorem eq_of_add_mod_eq_of_Icc {W r j₁ j₂ : ℕ}
    (h1 : j₁ ∈ Finset.Icc 1 W) (h2 : j₂ ∈ Finset.Icc 1 W)
    (hmod : (r + j₁) % W = (r + j₂) % W) : j₁ = j₂ := by
  have hlt_absurd : ∀ a b : ℕ, a ∈ Finset.Icc 1 W → b ∈ Finset.Icc 1 W →
      a < b → (r + a) % W = (r + b) % W → False := fun a b ha hb hab hm => by
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha; obtain ⟨_, hbW⟩ := Finset.mem_Icc.mp hb
    have hda := Nat.div_add_mod (r + a) W; have hdb := Nat.div_add_mod (r + b) W
    have hq_lt := Nat.lt_of_mul_lt_mul_left (by linarith : W * ((r + a) / W) < W * ((r + b) / W))
    have hmul_ge : W * ((r + a) / W) + W ≤ W * ((r + b) / W) :=
      calc W * ((r + a) / W) + W = W * ((r + a) / W + 1) := by ring
        _ ≤ W * ((r + b) / W) := Nat.mul_le_mul_left W (Nat.succ_le_of_lt hq_lt)
    linarith
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exact False.elim (hlt_absurd j₁ j₂ h1 h2 hlt hmod)
  · exact heq
  · exact False.elim (hlt_absurd j₂ j₁ h2 h1 hgt hmod.symm)

private theorem cyclicCoprimeCount_period_eq (W r : ℕ) (hW : 1 ≤ W) :
    ((Finset.Icc 1 W).filter (fun j => Nat.Coprime (r + j) W)).card = Nat.totient W := by
  rw [Nat.totient]
  refine Finset.card_bij (fun j _ => (r + j) % W)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt (r + j) hW),
      ((coprime_mod_iff (r + j) W).mp (Finset.mem_filter.mp hj).2).symm⟩)
    (fun j₁ hj₁ j₂ hj₂ hmod => eq_of_add_mod_eq_of_Icc
      (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1 hmod)
    (fun x hx => ?_)
  obtain ⟨hx_rng, hx_cop⟩ := Finset.mem_filter.mp hx
  have hxW : x < W := Finset.mem_range.mp hx_rng; have hrW : r % W < W := Nat.mod_lt r hW
  by_cases hrx : r % W < x
  · have hmod : (r + (x - r % W)) % W = x := by
      rw [add_mod_left_mod, Nat.add_sub_of_le (le_of_lt hrx), Nat.mod_eq_of_lt hxW]
    exact ⟨x - r % W, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.sub_pos_of_lt hrx, le_trans (Nat.sub_le x (r % W)) (le_of_lt hxW)⟩,
      (coprime_mod_iff _ W).mpr (hmod.symm ▸ hx_cop.symm)⟩, hmod⟩
  · have hxr : x ≤ r % W := Nat.le_of_not_gt hrx
    have hmod : (r + (W + x - r % W)) % W = x := by
      rw [add_mod_left_mod, Nat.add_sub_of_le (le_trans (le_of_lt hrW) (Nat.le_add_right W x)),
        Nat.add_mod_left, Nat.mod_eq_of_lt hxW]
    exact ⟨W + x - r % W, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.le_sub_of_add_le' (le_trans (Nat.succ_le_of_lt hrW) (Nat.le_add_right W x)),
       Nat.sub_le_of_le_add (by linarith)⟩,
      (coprime_mod_iff _ W).mpr (hmod.symm ▸ hx_cop.symm)⟩, hmod⟩

/-- **Subadditivity of `cyclicCoprimeMax`:** `cyclicCoprimeMax W (w₁ + w₂) ≤ M(W, w₁) + M(W, w₂)`. -/
theorem cyclicCoprimeMax_add_le (W w₁ w₂ : ℕ) (hW : 1 ≤ W) :
    cyclicCoprimeMax W (w₁ + w₂) ≤ cyclicCoprimeMax W w₁ + cyclicCoprimeMax W w₂ := by
  unfold cyclicCoprimeMax; refine Finset.sup_le fun r hr => ?_
  let A := (Finset.Icc 1 w₁).filter (fun j => Nat.Coprime (r + j) W)
  let B := (Finset.Icc (w₁ + 1) (w₁ + w₂)).filter (fun j => Nat.Coprime (r + j) W)
  have hunion : (Finset.Icc 1 (w₁ + w₂)).filter (fun j => Nat.Coprime (r + j) W) = A ∪ B := by
    ext j; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hj1, hj12⟩, hcop⟩ => if hj : j ≤ w₁ then Or.inl ⟨⟨hj1, hj⟩, hcop⟩
        else Or.inr ⟨⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge hj), hj12⟩, hcop⟩,
      fun h => h.elim (fun ⟨⟨hj1, hjw1⟩, hcop⟩ => ⟨⟨hj1, le_trans hjw1 (Nat.le_add_right w₁ w₂)⟩, hcop⟩)
        (fun ⟨⟨hjw1, hj12⟩, hcop⟩ => ⟨⟨le_trans (Nat.succ_le_succ (Nat.zero_le w₁)) hjw1, hj12⟩, hcop⟩)⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hA hB => by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hA).1).2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hB).1).1; linarith
  have hA_le := Finset.le_sup
    (f := fun s => ((Finset.Icc 1 w₁).filter (fun j => Nat.Coprime (s + j) W)).card) hr
  have hB_le_shift : B.card ≤
      ((Finset.Icc 1 w₂).filter (fun k => Nat.Coprime ((r + w₁) % W + k) W)).card := by
    refine Finset.card_le_card_of_injOn (fun j => j - w₁) ?_ ?_
    · intro j hj; obtain ⟨hjIcc, hcop⟩ := Finset.mem_filter.mp hj; obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hjIcc
      have hsub : r + w₁ + (j - w₁) = r + j := by
        rw [add_assoc, Nat.add_sub_of_le (le_trans (Nat.le_succ w₁) hjlo)]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.le_sub_of_add_le' hjlo, Nat.sub_le_of_le_add (by linarith)⟩,
         (coprime_add_iff_mod_add (r + w₁) (j - w₁) W).mp (hsub.symm ▸ hcop)⟩
    · intro j₁ hj₁ j₂ hj₂ heq; dsimp only at heq
      have h1 := le_trans (Nat.le_succ w₁) (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1).1
      have h2 := le_trans (Nat.le_succ w₁) (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1).1
      calc j₁ = w₁ + (j₁ - w₁) := (Nat.add_sub_of_le h1).symm
        _ = w₁ + (j₂ - w₁) := by rw [heq]
        _ = j₂ := Nat.add_sub_of_le h2
  have hB_le := le_trans hB_le_shift (Finset.le_sup
    (f := fun s => ((Finset.Icc 1 w₂).filter (fun j => Nat.Coprime (s + j) W)).card)
    (Finset.mem_range.mpr (Nat.mod_lt (r + w₁) hW)))
  rw [hunion, Finset.card_union_of_disjoint hdisj]; exact Nat.add_le_add hA_le hB_le

/-- **Exact Full-Period Identity:** every `W`-block contains exactly `Nat.totient W` coprime slots. -/
theorem cyclicCoprimeMax_period_eq (W : ℕ) (hW : 1 ≤ W) :
    cyclicCoprimeMax W W = Nat.totient W :=
  le_antisymm (Finset.sup_le fun r _ => le_of_eq (cyclicCoprimeCount_period_eq W r hW))
    (le_trans (le_of_eq (cyclicCoprimeCount_period_eq W 0 hW).symm)
      (Finset.le_sup (f := fun r => ((Finset.Icc 1 W).filter (fun j => Nat.Coprime (r + j) W)).card)
        (Finset.mem_range.mpr hW)))

/-- **Multi-Period `W`-Tile Split:** `cyclicCoprimeMax W (q * W + r) ≤ q * φ(W) + cyclicCoprimeMax W r`. -/
theorem cyclicCoprimeMax_period_split (W q r : ℕ) (hW : 1 ≤ W) :
    cyclicCoprimeMax W (q * W + r) ≤ q * Nat.totient W + cyclicCoprimeMax W r := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * W + r = (k * W + r) + W by ring]
    calc cyclicCoprimeMax W ((k * W + r) + W)
        ≤ cyclicCoprimeMax W (k * W + r) + cyclicCoprimeMax W W := cyclicCoprimeMax_add_le W _ W hW
      _ ≤ (k * Nat.totient W + cyclicCoprimeMax W r) + Nat.totient W := by
          rw [cyclicCoprimeMax_period_eq W hW]; exact Nat.add_le_add_right ih _
      _ = (k + 1) * Nat.totient W + cyclicCoprimeMax W r := by ring

/-- **Wheel Divisibility Monotonicity:** `1 ≤ W₁ → W₁ ∣ W₂ → cyclicCoprimeMax W₂ w ≤ cyclicCoprimeMax W₁ w`. -/
theorem cyclicCoprimeMax_dvd_anti {W₁ W₂ w : ℕ} (h1 : 1 ≤ W₁) (hdvd : W₁ ∣ W₂) :
    cyclicCoprimeMax W₂ w ≤ cyclicCoprimeMax W₁ w := by
  unfold cyclicCoprimeMax; refine Finset.sup_le fun r _ => ?_
  have hsub : ((Finset.Icc 1 w).filter (fun j => Nat.Coprime (r + j) W₂)).card ≤
      ((Finset.Icc 1 w).filter (fun j => Nat.Coprime (r % W₁ + j) W₁)).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨hjIcc, hcop2⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr
        ⟨hjIcc, (coprime_add_iff_mod_add r j W₁).mp (hcop2.coprime_dvd_right hdvd)⟩
  exact le_trans hsub (Finset.le_sup
    (f := fun s => ((Finset.Icc 1 w).filter (fun j => Nat.Coprime (s + j) W₁)).card)
    (Finset.mem_range.mpr (Nat.mod_lt r h1)))

/-- Concrete primorial monotonicity chain `19# ≤ 17# ≤ 13#` (`9699690`, `510510`, `30030`). -/
theorem cyclicCoprimeMax_primorial_chain_19_17_13 (w : ℕ) :
    cyclicCoprimeMax 9699690 w ≤ cyclicCoprimeMax 510510 w ∧
    cyclicCoprimeMax 510510 w ≤ cyclicCoprimeMax 30030 w :=
  ⟨cyclicCoprimeMax_dvd_anti (by norm_num) ⟨19, by norm_num⟩,
   cyclicCoprimeMax_dvd_anti (by norm_num) ⟨17, by norm_num⟩⟩

-- SECTION 4: COMPACT PILLAR-12 EXPORT BUNDLE (`def`, NOT `abbrev`)

/-- Compact Pillar-12 export bundle (`def` to keep Capstone `.olean` `< 215 KB`) uniting all
    `20-M2` headline theorems for `ExactFlickerFrameworkMasterCapstone`. -/
def Pillar12LegendreExactSpeciesBundle : Prop :=
  (∀ {N p q r : ℕ}, Nat.sqrt N < p → p ≤ q → q ≤ r → p * q * r ≤ (N + 1) * (N + 1) - 1 → r ≤ N) ∧
  (∀ {N p q : ℕ}, Nat.sqrt N < p → p ≤ q → ((N + 1) * (N + 1) - 1) / q < p ^ 3) ∧
  (∀ (N : ℕ), 1 ≤ N → overlapCredit N (Nat.sqrt N) =
      (repeatedNoncubeSurvivors N (Nat.sqrt N)).card + 2 * (sqfreeTriprimeSurvivors N (Nat.sqrt N)).card) ∧
  (∀ (N : ℕ), 1 ≤ N → (headSurvivors N (Nat.sqrt N)).card + overlapCredit N (Nat.sqrt N) =
      (shellPrimes N).card + headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N)) ∧
  (∀ {N U_wide D_narrow C_lo : ℕ}, 1 ≤ N →
      headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤ U_wide + D_narrow →
      C_lo ≤ overlapCredit N (Nat.sqrt N) →
      U_wide + D_narrow < (headSurvivors N (Nat.sqrt N)).card + C_lo →
      ∃ p ∈ shellIoc N, Nat.Prime p) ∧
  (∀ (W w₁ w₂ : ℕ), 1 ≤ W → cyclicCoprimeMax W (w₁ + w₂) ≤ cyclicCoprimeMax W w₁ + cyclicCoprimeMax W w₂) ∧
  (∀ (W : ℕ), 1 ≤ W → cyclicCoprimeMax W W = Nat.totient W) ∧
  (∀ (W q r : ℕ), 1 ≤ W → cyclicCoprimeMax W (q * W + r) ≤ q * Nat.totient W + cyclicCoprimeMax W r) ∧
  (∀ {W₁ W₂ w : ℕ}, 1 ≤ W₁ → W₁ ∣ W₂ → cyclicCoprimeMax W₂ w ≤ cyclicCoprimeMax W₁ w)

/-- Unconditional proof of `Pillar12LegendreExactSpeciesBundle`. -/
theorem pillar12LegendreExactSpeciesBundle_holds : Pillar12LegendreExactSpeciesBundle :=
  ⟨fun hp hpq hqr hU => triprime_third_factor_le_N hp hpq hqr hU,
   fun hp hpq => cubic_cofactor_cutoff_of_isqrt hp hpq,
   overlapCredit_eq_rep_add_two_mul_sqfree, legendre_exact_species_card_identity,
   fun hN hD hC hmargin => legendre_credited_hybrid_prime_exists hN hD hC hmargin,
   cyclicCoprimeMax_add_le, cyclicCoprimeMax_period_eq, cyclicCoprimeMax_period_split,
   fun h1 hdvd => cyclicCoprimeMax_dvd_anti h1 hdvd⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge
