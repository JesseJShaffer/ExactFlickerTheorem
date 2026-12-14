module

public import Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
public import Goldbach.Research.PairedContinuation.AdaptiveTailDepthAndFixedCoreObstructionBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AdaptiveTailDepthAndFixedCoreObstructionBridge

@[expose] public section

/-!
# `22-M2` — Single Difference-of-Squares Sum, Primorial-Quotient Birth & Unified Square/Cube Ladder
Pure discrete `ℕ / ℤ / ℚ` constructive bridge (`LAW-4` & `LAW-5` clean):
1. Single difference-of-squares collapse (`Nat.div_div_eq_div_mul`), automatic vanishing above
   `(N + 1)² - 1`, sparse `0 / 1` bound for `2 * N < M`, sharp multiplier bound `m ≤ (N + 1) / 2`
   (`N = 4002, 4003` witnesses), and the `#090` dense/sparse `ℚ` centered discrepancy split (`Run 28 B1`);
2. Primorial-quotient contributor birth `p_{ℓ+j}# / p_ℓ#` reusing `21-M4.primeDivisors_card_le_of_prod_gt`
   and `21-M4.prod_primeDivisors_dvd`, plus the minimal 5th-hit witness at `N = 407,537` (`Run 27 B`);
3. Exact 3-rung Unified Square/Cube Ladder (`Run 28 B2` & `Run 29 B1`): Rung 1 `q * u < (⌊√N⌋ + 1)⁴`
   & `N = 15` sharpness (`#309`), Rung 2 `N^{3/8}` uniform `Ω(u) ≤ 3`, Rung 3 `N^{7/20}` (`N ≥ 8`)
   `u < ℓ⁵`, `Ω(u) ≤ 4`, and 4-factor source cutoff;
4. Compact Pillar-14 export bundle (`Pillar14SingleSumAndUnifiedLadderBundle`).
-/

-- Private Constructive Helpers

private theorem shell_upper_eq (N : ℕ) : (N + 1) ^ 2 - 1 = N ^ 2 + 2 * N := by
  have h : (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 := by ring
  rw [h, Nat.add_sub_cancel]

private theorem shell_lo_le_hi (N : ℕ) : N ^ 2 ≤ (N + 1) ^ 2 - 1 := by
  rw [shell_upper_eq]; exact Nat.le_add_right (N ^ 2) (2 * N)

private theorem pow_length_le_list_prod {y : ℕ} :
    ∀ {L : List ℕ}, (∀ p ∈ L, y ≤ p) → y ^ L.length ≤ L.prod
  | [], _ => by simp
  | a :: rest, h => by
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
        (pow_length_le_list_prod fun p hp => h p (List.mem_cons_of_mem a hp))

private theorem add_two_pow_four_lt_pow_five {N : ℕ} (hN : 8 ≤ N) : (N + 2) ^ 4 < N ^ 5 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hpoly :
      (8 + d) ^ 5 = (8 + d + 2) ^ 4 +
        (d ^ 5 + 39 * d ^ 4 + 600 * d ^ 3 + 4520 * d ^ 2 + 16480 * d + 22768) := by ring
  rw [hpoly]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

-- SECTION 1: SINGLE DIFFERENCE-OF-SQUARES COLLAPSE, `2N` SPLIT & SHARP `m ≤ ⌈N/2⌉` (`Run 28 B1`)

/-- **Single Difference-of-Squares Collapse (`Run 28 B1`):** merges nested floor divisions via
    `21-M2.sieveCoprimeCount_eq_inclusionExclusion` and `Nat.div_div_eq_div_mul`. -/
theorem sum_sieveCoprimeCount_eq_single_diffOfSquares_sum
    (S Q : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    (∑ q ∈ Q, (sieveCoprimeCount S (N ^ 2 / q) (((N + 1) ^ 2 - 1) / q) : ℤ)) =
      ∑ q ∈ Q, ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card *
        (((((N + 1) ^ 2 - 1) / (q * ∏ p ∈ s, p) : ℕ) : ℤ) -
          ((N ^ 2 / (q * ∏ p ∈ s, p) : ℕ) : ℤ)) := by
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sieveCoprimeCount_eq_inclusionExclusion S hS (N ^ 2 / q) (((N + 1) ^ 2 - 1) / q)
    (Nat.div_le_div_right (shell_lo_le_hi N))]
  exact Finset.sum_congr rfl fun s _ => by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

/-- Automatic vanishing of every single-sum modulus strictly exceeding `(N + 1)² - 1`. -/
theorem single_sum_vanishes_above_shell_upper {N M : ℕ} (hM : (N + 1) ^ 2 - 1 < M) :
    ((N + 1) ^ 2 - 1) / M - N ^ 2 / M = 0 := by
  rw [Nat.div_eq_of_lt hM, Nat.div_eq_of_lt (lt_of_le_of_lt (shell_lo_le_hi N) hM)]

/-- **Sparse `0 / 1` Bound (`Run 28 B1`):** any modulus `M > 2 * N` hits the shell at most once. -/
theorem single_sum_sparse_le_one_of_gt_two_mul_N {N M : ℕ} (hN : 1 ≤ N) (hM : 2 * N < M) :
    ((N + 1) ^ 2 - 1) / M - N ^ 2 / M ≤ 1 := by
  have _ := hN
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM
  have hlt : (N + 1) ^ 2 - 1 < (N ^ 2 / M + 2) * M := by
    have hdm := Nat.div_add_mod (N ^ 2) M
    have hmod := Nat.mod_lt (N ^ 2) hMpos
    rw [shell_upper_eq]; nlinarith
  have hdiv : ((N + 1) ^ 2 - 1) / M < N ^ 2 / M + 2 := (Nat.div_lt_iff_lt_mul hMpos).mpr hlt
  exact Nat.sub_le_of_le_add (le_trans (Nat.lt_succ_iff.mp hdiv) (le_of_eq (add_comm _ 1)))

/-- Cardinality form of the sparse `0 / 1` bound directly reusing `21-M2.divisible_Ioc_card_eq`. -/
theorem shell_multiples_card_le_one_of_gt_two_mul_N {N M : ℕ} (hN : 1 ≤ N) (hM : 2 * N < M) :
    ((Finset.Ioc (N ^ 2) ((N + 1) ^ 2 - 1)).filter (fun x => M ∣ x)).card ≤ 1 := by
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM
  rw [divisible_Ioc_card_eq (N ^ 2) ((N + 1) ^ 2 - 1) M (shell_lo_le_hi N) hMpos]
  exact single_sum_sparse_le_one_of_gt_two_mul_N hN hM

/-- **Sharp Sparse Multiplier Bound (`Run 28 B1`, `#301`):** `2 * N < M` and `m * M ≤ (N + 1)² - 1`
    force `m ≤ (N + 1) / 2` (i.e. `⌈N / 2⌉`), tight for both even and odd `N`. -/
theorem single_sum_sparse_multiplier_le_ceil_half {N M m : ℕ}
    (hM : 2 * N < M) (hm : m * M ≤ (N + 1) ^ 2 - 1) : m ≤ (N + 1) / 2 := by
  refine Nat.le_of_not_lt fun hgt => ?_
  have hdm : 2 * ((N + 1) / 2) + (N + 1) % 2 = N + 1 := Nat.div_add_mod (N + 1) 2
  have hmod : (N + 1) % 2 < 2 := Nat.mod_lt (N + 1) (by norm_num)
  have h2m : N + 2 ≤ 2 * m := by have hsucc := Nat.succ_le_of_lt hgt; nlinarith
  have hprod : (N + 2) * (2 * N + 1) ≤ 2 * (m * M) := by
    calc (N + 2) * (2 * N + 1) ≤ (2 * m) * M := Nat.mul_le_mul h2m (Nat.succ_le_of_lt hM)
      _ = 2 * (m * M) := by ring
  rw [shell_upper_eq] at hm; nlinarith

/-- Concrete equality witnesses for `m ≤ (N + 1) / 2` at `N = 4002` (even) and `N = 4003` (odd). -/
theorem single_sum_sparse_ceil_half_witnesses :
    (2 * 4002 < 8005 ∧ 4002 ^ 2 < 2001 * 8005 ∧ 2001 * 8005 ≤ (4002 + 1) ^ 2 - 1 ∧
      2001 = (4002 + 1) / 2 ∧ ((4002 + 1) ^ 2 - 1) / 8005 - 4002 ^ 2 / 8005 = 1) ∧
    (2 * 4003 < 8007 ∧ 4003 ^ 2 < 2002 * 8007 ∧ 2002 * 8007 ≤ (4003 + 1) ^ 2 - 1 ∧
      2002 = (4003 + 1) / 2 ∧ ((4003 + 1) ^ 2 - 1) / 8007 - 4003 ^ 2 / 8007 = 1) :=
  ⟨⟨Nat.lt_add_of_pos_right (Nat.succ_pos 0), Nat.lt_add_of_pos_right (Nat.succ_pos 2000),
    Nat.le_add_right _ 6003, rfl, rfl⟩,
   ⟨Nat.lt_add_of_pos_right (Nat.succ_pos 0), Nat.lt_add_of_pos_right (Nat.succ_pos 6004),
    Nat.le_add_right _ 2001, rfl, rfl⟩⟩

/-- Centered rational discrepancy `(N² mod M) / M - (((N + 1)² - 1) mod M) / M` for shell modulus `M`. -/
def centeredShellDiscrepancy (N M : ℕ) : ℚ :=
  ((N ^ 2 % M : ℕ) : ℚ) / (M : ℚ) - ((((N + 1) ^ 2 - 1) % M : ℕ) : ℚ) / (M : ℚ)

private theorem shell_floor_diff_sub_main_eq_disc {N M : ℕ} (hM : 0 < M) :
    (((((N + 1) ^ 2 - 1) / M : ℕ) : ℚ) - ((N ^ 2 / M : ℕ) : ℚ)) -
      ((2 * N : ℚ) / (M : ℚ)) = centeredShellDiscrepancy N M := by
  unfold centeredShellDiscrepancy
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hlo : (M : ℚ) * ((N ^ 2 / M : ℕ) : ℚ) + ((N ^ 2 % M : ℕ) : ℚ) = (N ^ 2 : ℚ) := by
    exact_mod_cast Nat.div_add_mod (N ^ 2) M
  have hhi : (M : ℚ) * ((((N + 1) ^ 2 - 1) / M : ℕ) : ℚ) +
      ((((N + 1) ^ 2 - 1) % M : ℕ) : ℚ) = (N ^ 2 : ℚ) + (2 * N : ℚ) := by
    have hnat : M * (((N + 1) ^ 2 - 1) / M) + ((N + 1) ^ 2 - 1) % M = N ^ 2 + 2 * N := by
      rw [Nat.div_add_mod, shell_upper_eq]
    exact_mod_cast hnat
  field_simp [hMq]; linarith

/-- **`#090` Dense / Sparse Centered Discrepancy Split (`Run 28 B1`):** exact `ℚ` partition over
    `M ≤ 2 * N` (`E_dense`) and `2 * N < M` (`E_sparse`) for any finite family `P` of `(q, s)` pairs. -/
theorem single_sum_dense_sparse_discrepancy_split (P : Finset (ℕ × Finset ℕ)) (N : ℕ)
    (hpos : ∀ qs ∈ P, 0 < qs.1 * ∏ p ∈ qs.2, p) :
    (∑ qs ∈ P, (-1 : ℚ) ^ qs.2.card *
        (((((N + 1) ^ 2 - 1) / (qs.1 * ∏ p ∈ qs.2, p) : ℕ) : ℚ) -
          ((N ^ 2 / (qs.1 * ∏ p ∈ qs.2, p) : ℕ) : ℚ))) -
      (∑ qs ∈ P, (-1 : ℚ) ^ qs.2.card * ((2 * N : ℚ) / ((qs.1 * ∏ p ∈ qs.2, p : ℕ) : ℚ))) =
      (∑ qs ∈ P.filter (fun qs => qs.1 * ∏ p ∈ qs.2, p ≤ 2 * N),
        (-1 : ℚ) ^ qs.2.card * centeredShellDiscrepancy N (qs.1 * ∏ p ∈ qs.2, p)) +
      (∑ qs ∈ P.filter (fun qs => 2 * N < qs.1 * ∏ p ∈ qs.2, p),
        (-1 : ℚ) ^ qs.2.card * centeredShellDiscrepancy N (qs.1 * ∏ p ∈ qs.2, p)) := by
  have hcomb :
      (∑ qs ∈ P, (-1 : ℚ) ^ qs.2.card *
          (((((N + 1) ^ 2 - 1) / (qs.1 * ∏ p ∈ qs.2, p) : ℕ) : ℚ) -
            ((N ^ 2 / (qs.1 * ∏ p ∈ qs.2, p) : ℕ) : ℚ))) -
        (∑ qs ∈ P, (-1 : ℚ) ^ qs.2.card * ((2 * N : ℚ) / ((qs.1 * ∏ p ∈ qs.2, p : ℕ) : ℚ))) =
      ∑ qs ∈ P, (-1 : ℚ) ^ qs.2.card * centeredShellDiscrepancy N (qs.1 * ∏ p ∈ qs.2, p) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun qs hqs => by
      rw [← mul_sub, shell_floor_diff_sub_main_eq_disc (hpos qs hqs)]
  rw [hcomb, ← Finset.sum_filter_add_sum_filter_not P (fun qs => qs.1 * ∏ p ∈ qs.2, p ≤ 2 * N)]
  congr 1; exact Finset.sum_congr (Finset.filter_congr fun _ _ => not_le) fun _ _ => rfl

-- SECTION 2: PRIMORIAL-QUOTIENT CONTRIBUTOR BIRTH & MINIMAL `N = 407,537` WITNESS (`Run 27 B`)

/-- **Primorial-Quotient Contributor Birth (`Run 27 B`):** if `f : Fin j → ℕ` is strictly
    increasing and enumerates the `j` smallest elements of `S`, every `j`-subset `t ⊆ S` obeys
    `∏ i, f i ≤ ∏ p ∈ t, p` (exact birth address `p_{ℓ+j}# / p_ℓ#`). -/
theorem primorial_quotient_birth_minimal {S t : Finset ℕ} {j : ℕ} {f : Fin j → ℕ}
    (hf : StrictMono f)
    (hmin : ∀ x ∈ S, (∃ i : Fin j, f i = x) ∨ (∀ i : Fin j, f i < x))
    (htS : t ⊆ S) (htCard : t.card = j) : ∏ i : Fin j, f i ≤ ∏ p ∈ t, p := by
  let g : Fin j ↪o ℕ := t.orderEmbOfFin htCard
  have hfg : ∀ k : Fin j, f k ≤ g k := by
    intro k; refine Nat.le_of_not_lt fun hlt => ?_
    let A : Finset (Fin j) := Finset.univ.filter (fun m => m ≤ k)
    let B : Finset (Fin j) := Finset.univ.filter (fun i => i < k)
    have hsub : A.image g ⊆ B.image f := by
      intro y hy; obtain ⟨m, hmA, rfl⟩ := Finset.mem_image.mp hy
      have hgm_lt : g m < f k := lt_of_le_of_lt (g.monotone (Finset.mem_filter.mp hmA).2) hlt
      rcases hmin (g m) (htS (Finset.orderEmbOfFin_mem t htCard m)) with ⟨i, hi⟩ | hgt_all
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, hf.lt_iff_lt.mp (hi.symm ▸ hgm_lt)⟩, hi⟩
      · exact False.elim (not_lt_of_gt (hgt_all k) hgm_lt)
    have hAB : A = insert k B := by
      ext m; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hkB : k ∉ B := by simp [B]
    have hcard : B.card + 1 ≤ B.card :=
      calc B.card + 1 = A.card := by rw [hAB, Finset.card_insert_of_notMem hkB]
        _ = (A.image g).card := (Finset.card_image_of_injective A g.injective).symm
        _ ≤ (B.image f).card := Finset.card_le_card hsub
        _ ≤ B.card := Finset.card_image_le
    exact Nat.not_succ_le_self B.card hcard
  have hprod : ∏ i : Fin j, g i = ∏ p ∈ t, p := by
    refine Finset.prod_bij (fun i _ => g i) (fun i _ => Finset.orderEmbOfFin_mem t htCard i)
      (fun _ _ _ _ h => g.injective h) (fun p hp => ?_) (fun _ _ => rfl)
    have hr : p ∈ Set.range (g : Fin j → ℕ) := by rw [Finset.range_orderEmbOfFin]; exact hp
    obtain ⟨i, hi⟩ := hr; exact ⟨i, Finset.mem_univ i, hi⟩
  calc ∏ i : Fin j, f i ≤ ∏ i : Fin j, g i := Finset.prod_le_prod fun i _ => hfg i
    _ = ∏ p ∈ t, p := hprod

/-- Primorial-quotient birth cutoff directly reusing `21-M4.primeDivisors_card_le_of_prod_gt`. -/
theorem primeDivisors_card_le_of_lt_primorial_birth {S : Finset ℕ} {u b K : ℕ}
    {f : Fin (K + 1) → ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (hf : StrictMono f)
    (hmin : ∀ x ∈ S, (∃ i : Fin (K + 1), f i = x) ∨ (∀ i : Fin (K + 1), f i < x))
    (hu0 : 0 < u) (hub : u ≤ b) (hb : b < ∏ i : Fin (K + 1), f i) :
    (S.filter (fun p => p ∣ u)).card ≤ K :=
  primeDivisors_card_le_of_prod_gt hS hu0 hub fun _ htS htCard =>
    lt_of_lt_of_le hb (primorial_quotient_birth_minimal hf hmin htS htCard)

/-- **Minimal 5th-Hit Witness (`Run 27 B`, `#299`):** first 5-prime product above `37#` hits shell
    `N = 407,537` with `q = 641 > ⌊√407,537⌋`. -/
theorem minimal_fifth_hit_witness_407537 :
    41 * 43 * 47 * 53 * 59 = 259106347 ∧
    631 ^ 3 < 259106347 ∧ 259106347 < 641 ^ 3 ∧
    407537 ^ 2 < 641 * 259106347 ∧ 641 * 259106347 < 407538 ^ 2 ∧
    Nat.sqrt 407537 < 641 :=
  ⟨rfl, Nat.lt_add_of_pos_right (Nat.succ_pos 7866755),
   Nat.lt_add_of_pos_right (Nat.succ_pos 4268373),
   Nat.lt_add_of_pos_right (Nat.succ_pos 762057),
   Nat.lt_add_of_pos_right (Nat.succ_pos 53016),
   Nat.sqrt_lt'.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos 3343))⟩

-- SECTION 3: EXACT UNIFIED SQUARE/CUBE LADDER (`q x`, `p x`, `d`) — ALL 3 RUNGS (`Run 28 B2 / Run 29 B1`)

/-- General pure-`ℕ` `Ω(u)` cutoff: `0 < u < y^(k+1)` and every prime factor `≥ y` force `Ω(u) ≤ k`. -/
theorem primeFactorsList_length_le_of_lt_pow {u y k : ℕ}
    (hu0 : 0 < u) (hrough : ∀ p : ℕ, Nat.Prime p → p ∣ u → y ≤ p) (hlt : u < y ^ (k + 1)) :
    u.primeFactorsList.length ≤ k := by
  have hypos : 0 < y := Nat.pos_of_ne_zero fun hy0 => by
    rw [hy0, zero_pow (Nat.succ_ne_zero k)] at hlt; exact Nat.not_lt_zero u hlt
  have hpow : y ^ u.primeFactorsList.length ≤ u :=
    calc y ^ u.primeFactorsList.length
        ≤ u.primeFactorsList.prod := pow_length_le_list_prod fun p hp =>
            hrough p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
      _ = u := Nat.prod_primeFactorsList (Nat.ne_of_gt hu0)
  exact Nat.le_of_not_lt fun hgt =>
    not_lt_of_ge (le_trans (Nat.pow_le_pow_right hypos (Nat.succ_le_of_lt hgt)) hpow) hlt

/-- Distinct prime-divisor cutoff on any prime block `S` with `∀ p ∈ S, y ≤ p`
    (directly reusing `21-M4.prod_primeDivisors_dvd`). -/
theorem distinct_primeDivisors_card_le_of_lt_pow {S : Finset ℕ} {u y k : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hmin : ∀ p ∈ S, y ≤ p) (hu0 : 0 < u) (hlt : u < y ^ (k + 1)) :
    (S.filter (fun p => p ∣ u)).card ≤ k := by
  have hypos : 0 < y := Nat.pos_of_ne_zero fun hy0 => by
    rw [hy0, zero_pow (Nat.succ_ne_zero k)] at hlt; exact Nat.not_lt_zero u hlt
  have hle : y ^ (S.filter (fun p => p ∣ u)).card ≤ u :=
    calc y ^ (S.filter (fun p => p ∣ u)).card
        = ∏ _p ∈ S.filter (fun p => p ∣ u), y := (Finset.prod_const y).symm
      _ ≤ ∏ p ∈ S.filter (fun p => p ∣ u), p :=
          Finset.prod_le_prod fun p hp => hmin p (Finset.mem_filter.mp hp).1
      _ ≤ u := Nat.le_of_dvd hu0 (prod_primeDivisors_dvd hS)
  exact Nat.le_of_not_lt fun hgt =>
    not_lt_of_ge (le_trans (Nat.pow_le_pow_right hypos (Nat.succ_le_of_lt hgt)) hle) hlt

/-- **Rung 1 (`Run 29 B1`, `#309`):** exact shell fourth-power bound `q * u < (⌊√N⌋ + 1)⁴`. -/
theorem rung1_cofactor_lt_fourth_power {N q u : ℕ}
    (hq : Nat.sqrt N < q) (hqu : q * u ≤ (N + 1) ^ 2 - 1) : q * u < (Nat.sqrt N + 1) ^ 4 := by
  have _ := hq
  have hN : N + 1 ≤ (Nat.sqrt N + 1) ^ 2 := by
    rw [sq]; exact Nat.succ_le_of_lt (Nat.lt_succ_sqrt N)
  have hsq2 : (N + 1) ^ 2 ≤ (Nat.sqrt N + 1) ^ 4 :=
    calc (N + 1) ^ 2 ≤ ((Nat.sqrt N + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hN 2
      _ = (Nat.sqrt N + 1) ^ 4 := by ring
  exact lt_of_le_of_lt hqu (lt_of_lt_of_le (Nat.sub_lt (by positivity) Nat.zero_lt_one) hsq2)

/-- Rung 1 cofactor cube bound `u < (⌊√N⌋ + 1)³` for every `q > ⌊√N⌋`. -/
theorem rung1_cofactor_lt_succ_sqrt_cube {N q u : ℕ}
    (hq : Nat.sqrt N < q) (hqu : q * u ≤ (N + 1) ^ 2 - 1) : u < (Nat.sqrt N + 1) ^ 3 := by
  have hmul : (Nat.sqrt N + 1) * u < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ^ 3 :=
    calc (Nat.sqrt N + 1) * u ≤ q * u := Nat.mul_le_mul_right u (Nat.succ_le_of_lt hq)
      _ < (Nat.sqrt N + 1) ^ 4 := rung1_cofactor_lt_fourth_power hq hqu
      _ = (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ^ 3 := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Rung 1 `Ω(u) ≤ 2` bound for `(⌊√N⌋ + 1)`-rough cofactors `u`. -/
theorem cofactor_omega_le_two_of_rung1 {N q u : ℕ}
    (hq : Nat.sqrt N < q) (hu0 : 0 < u) (hqu : q * u ≤ (N + 1) ^ 2 - 1)
    (hrough : ∀ p : ℕ, Nat.Prime p → p ∣ u → Nat.sqrt N + 1 ≤ p) :
    u.primeFactorsList.length ≤ 2 :=
  primeFactorsList_length_le_of_lt_pow hu0 hrough (rung1_cofactor_lt_succ_sqrt_cube hq hqu)

/-- **Rung 1 Sharpness Witness (`Run 29 B1`, `#309`):** `N = 15`, `z = 3`, `q = 5`, `u = 47 > 3³`. -/
theorem rung1_floor_sqrt_cube_sharpness_witness_15 :
    15 ^ 2 < 5 * 47 ∧ 5 * 47 < 16 ^ 2 ∧ 3 ^ 3 < 47 ∧ Nat.sqrt 15 = 3 :=
  ⟨Nat.lt_add_of_pos_right (Nat.succ_pos 9), Nat.lt_add_of_pos_right (Nat.succ_pos 20),
   Nat.lt_add_of_pos_right (Nat.succ_pos 19),
   le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos 0))))
     (Nat.le_sqrt.mpr (Nat.le_add_right 9 6))⟩

/-- **Rung 2 (`N^{3/8}` Quartic Cofactor Cutoff, `Run 28 B2 / Run 29 B1`):**
    `N + 1 ≤ q²` and `(N + 1)³ ≤ y⁸` force `((N + 1)² - 1) / q < y⁴`. -/
theorem quartic_cofactor_cutoff_three_eighths {N q y : ℕ}
    (hq : N + 1 ≤ q ^ 2) (hy : (N + 1) ^ 3 ≤ y ^ 8) : ((N + 1) ^ 2 - 1) / q < y ^ 4 := by
  set u := ((N + 1) ^ 2 - 1) / q
  have hqu : q * u < (N + 1) ^ 2 :=
    lt_of_le_of_lt (Nat.mul_div_le ((N + 1) ^ 2 - 1) q) (Nat.sub_lt (by positivity) Nat.zero_lt_one)
  have hsq : (q * u) ^ 2 < (q * y ^ 4) ^ 2 :=
    calc (q * u) ^ 2 < ((N + 1) ^ 2) ^ 2 := Nat.pow_lt_pow_left hqu (by norm_num)
      _ = (N + 1) * (N + 1) ^ 3 := by ring
      _ ≤ q ^ 2 * y ^ 8 := Nat.mul_le_mul hq hy
      _ = (q * y ^ 4) ^ 2 := by ring
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_not_ge fun hge => not_lt_of_ge (Nat.pow_le_pow_left hge 2) hsq)

/-- **Rung 2 Uniform `Ω(u) ≤ 3` Bound (`N^{3/8}`):** every `y`-rough cofactor `u > 0` in the shell
    with `N + 1 ≤ q²` and `(N + 1)³ ≤ y⁸` has `u.primeFactorsList.length ≤ 3`. -/
theorem cofactor_omega_le_three_of_three_eighths {N q y u : ℕ}
    (hq : N + 1 ≤ q ^ 2) (hy : (N + 1) ^ 3 ≤ y ^ 8)
    (hu0 : 0 < u) (hqu : q * u ≤ (N + 1) ^ 2 - 1)
    (hrough : ∀ p : ℕ, Nat.Prime p → p ∣ u → y ≤ p) : u.primeFactorsList.length ≤ 3 := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hq; nlinarith
  have hu_le : u ≤ ((N + 1) ^ 2 - 1) / q :=
    (Nat.le_div_iff_mul_le hqpos).mpr (by simpa [mul_comm] using hqu)
  exact primeFactorsList_length_le_of_lt_pow hu0 hrough
    (lt_of_le_of_lt hu_le (quartic_cofactor_cutoff_three_eighths hq hy))

/-- **Rung 3 (`N^{7/20}` All-`N ≥ 8` Fifth-Power Cutoff, `Run 28 B2`):**
    `8 ≤ N`, `N + 1 ≤ q²`, and `N⁷ < ℓ²⁰` force `((N + 1)² - 1) / q < ℓ⁵`. -/
theorem seven_twentieths_cofactor_lt_fifth_power {N q ℓ : ℕ}
    (hN : 8 ≤ N) (hq : N + 1 ≤ q ^ 2) (hℓ : N ^ 7 < ℓ ^ 20) : ((N + 1) ^ 2 - 1) / q < ℓ ^ 5 := by
  set u := ((N + 1) ^ 2 - 1) / q
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hqu : q * u ≤ N * (N + 2) :=
    calc q * u ≤ (N + 1) ^ 2 - 1 := Nat.mul_div_le _ _
      _ = N ^ 2 + 2 * N := shell_upper_eq N
      _ = N * (N + 2) := by ring
  have hq4 : N ^ 2 ≤ q ^ 4 :=
    calc N ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ N) 2
      _ ≤ (q ^ 2) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = q ^ 4 := by ring
  have h4 : (q * u) ^ 4 < (q * ℓ ^ 5) ^ 4 :=
    calc (q * u) ^ 4 ≤ (N * (N + 2)) ^ 4 := Nat.pow_le_pow_left hqu 4
      _ = N ^ 4 * (N + 2) ^ 4 := by ring
      _ < N ^ 4 * N ^ 5 := Nat.mul_lt_mul_of_pos_left (add_two_pow_four_lt_pow_five hN) (Nat.pow_pos hNpos)
      _ = N ^ 2 * N ^ 7 := by ring
      _ ≤ q ^ 4 * ℓ ^ 20 := Nat.mul_le_mul hq4 (le_of_lt hℓ)
      _ = (q * ℓ ^ 5) ^ 4 := by ring
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_not_ge fun hge => not_lt_of_ge (Nat.pow_le_pow_left hge 4) h4)

/-- **Rung 3 Four-Factor Source Cutoff (`Run 28 B2`):** `q * u ≤ (N + 1)² - 1` and `ℓ⁴ ≤ u` force
    `q ≤ ((N + 1)² - 1) / ℓ⁴`. -/
theorem seven_twentieths_four_factor_source_cutoff {N q u ℓ : ℕ}
    (hℓ : 0 < ℓ) (hqu : q * u ≤ (N + 1) ^ 2 - 1) (hu : ℓ ^ 4 ≤ u) :
    q ≤ ((N + 1) ^ 2 - 1) / ℓ ^ 4 :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos hℓ)).mpr (le_trans (Nat.mul_le_mul_left q hu) hqu)

/-- **Rung 3 Uniform `Ω(u) ≤ 4` Bound (`N^{7/20}`, `N ≥ 8`):** every `ℓ`-rough cofactor `u > 0`
    in the shell with `8 ≤ N`, `N + 1 ≤ q²`, and `N⁷ < ℓ²⁰` has `u.primeFactorsList.length ≤ 4`. -/
theorem cofactor_omega_le_four_of_seven_twentieths {N q ℓ u : ℕ}
    (hN : 8 ≤ N) (hq : N + 1 ≤ q ^ 2) (hℓ : N ^ 7 < ℓ ^ 20)
    (hu0 : 0 < u) (hqu : q * u ≤ (N + 1) ^ 2 - 1)
    (hrough : ∀ p : ℕ, Nat.Prime p → p ∣ u → ℓ ≤ p) : u.primeFactorsList.length ≤ 4 := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hq; nlinarith
  have hu_le : u ≤ ((N + 1) ^ 2 - 1) / q :=
    (Nat.le_div_iff_mul_le hqpos).mpr (by simpa [mul_comm] using hqu)
  exact primeFactorsList_length_le_of_lt_pow hu0 hrough
    (lt_of_le_of_lt hu_le (seven_twentieths_cofactor_lt_fifth_power hN hq hℓ))

-- SECTION 4: COMPACT PILLAR-14 EXPORT BUNDLE (`def`, NOT `abbrev`)

/-- Compact Pillar-14 export bundle (`def`, not `abbrev`, for Capstone `.olean` budget). -/
def Pillar14SingleSumAndUnifiedLadderBundle : Prop :=
  (∀ (S Q : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ N : ℕ,
      (∑ q ∈ Q, (sieveCoprimeCount S (N ^ 2 / q) (((N + 1) ^ 2 - 1) / q) : ℤ)) =
        ∑ q ∈ Q, ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card *
          (((((N + 1) ^ 2 - 1) / (q * ∏ p ∈ s, p) : ℕ) : ℤ) - ((N ^ 2 / (q * ∏ p ∈ s, p) : ℕ) : ℤ))) ∧
  (∀ {N M : ℕ}, (N + 1) ^ 2 - 1 < M → ((N + 1) ^ 2 - 1) / M - N ^ 2 / M = 0) ∧
  (∀ {N M : ℕ}, 1 ≤ N → 2 * N < M → ((N + 1) ^ 2 - 1) / M - N ^ 2 / M ≤ 1) ∧
  (∀ {N M m : ℕ}, 2 * N < M → m * M ≤ (N + 1) ^ 2 - 1 → m ≤ (N + 1) / 2) ∧
  ((2 * 4002 < 8005 ∧ 4002 ^ 2 < 2001 * 8005 ∧ 2001 * 8005 ≤ (4002 + 1) ^ 2 - 1 ∧
      2001 = (4002 + 1) / 2 ∧ ((4002 + 1) ^ 2 - 1) / 8005 - 4002 ^ 2 / 8005 = 1) ∧
    (2 * 4003 < 8007 ∧ 4003 ^ 2 < 2002 * 8007 ∧ 2002 * 8007 ≤ (4003 + 1) ^ 2 - 1 ∧
      2002 = (4003 + 1) / 2 ∧ ((4003 + 1) ^ 2 - 1) / 8007 - 4003 ^ 2 / 8007 = 1)) ∧
  (∀ (P : Finset (ℕ × Finset ℕ)) (N : ℕ), (∀ qs ∈ P, 0 < qs.1 * ∏ p ∈ qs.2, p) →
      (∑ qs ∈ P, (-1 : ℚ) ^ qs.2.card * (((((N + 1) ^ 2 - 1) / (qs.1 * ∏ p ∈ qs.2, p) : ℕ) : ℚ) -
          ((N ^ 2 / (qs.1 * ∏ p ∈ qs.2, p) : ℕ) : ℚ))) -
        (∑ qs ∈ P, (-1 : ℚ) ^ qs.2.card * ((2 * N : ℚ) / ((qs.1 * ∏ p ∈ qs.2, p : ℕ) : ℚ))) =
        (∑ qs ∈ P.filter (fun qs => qs.1 * ∏ p ∈ qs.2, p ≤ 2 * N),
          (-1 : ℚ) ^ qs.2.card * centeredShellDiscrepancy N (qs.1 * ∏ p ∈ qs.2, p)) +
        (∑ qs ∈ P.filter (fun qs => 2 * N < qs.1 * ∏ p ∈ qs.2, p),
          (-1 : ℚ) ^ qs.2.card * centeredShellDiscrepancy N (qs.1 * ∏ p ∈ qs.2, p))) ∧
  (∀ {S t : Finset ℕ} {j : ℕ} {f : Fin j → ℕ}, StrictMono f →
      (∀ x ∈ S, (∃ i : Fin j, f i = x) ∨ (∀ i : Fin j, f i < x)) → t ⊆ S → t.card = j →
      ∏ i : Fin j, f i ≤ ∏ p ∈ t, p) ∧
  (41 * 43 * 47 * 53 * 59 = 259106347 ∧ 631 ^ 3 < 259106347 ∧ 259106347 < 641 ^ 3 ∧
      407537 ^ 2 < 641 * 259106347 ∧ 641 * 259106347 < 407538 ^ 2 ∧ Nat.sqrt 407537 < 641) ∧
  (∀ {N q u : ℕ}, Nat.sqrt N < q → q * u ≤ (N + 1) ^ 2 - 1 → q * u < (Nat.sqrt N + 1) ^ 4) ∧
  (15 ^ 2 < 5 * 47 ∧ 5 * 47 < 16 ^ 2 ∧ 3 ^ 3 < 47 ∧ Nat.sqrt 15 = 3) ∧
  (∀ {N q y : ℕ}, N + 1 ≤ q ^ 2 → (N + 1) ^ 3 ≤ y ^ 8 → ((N + 1) ^ 2 - 1) / q < y ^ 4) ∧
  (∀ {N q y u : ℕ}, N + 1 ≤ q ^ 2 → (N + 1) ^ 3 ≤ y ^ 8 → 0 < u → q * u ≤ (N + 1) ^ 2 - 1 →
      (∀ p : ℕ, Nat.Prime p → p ∣ u → y ≤ p) → u.primeFactorsList.length ≤ 3) ∧
  (∀ {N q ℓ : ℕ}, 8 ≤ N → N + 1 ≤ q ^ 2 → N ^ 7 < ℓ ^ 20 → ((N + 1) ^ 2 - 1) / q < ℓ ^ 5) ∧
  (∀ {N q u ℓ : ℕ}, 0 < ℓ → q * u ≤ (N + 1) ^ 2 - 1 → ℓ ^ 4 ≤ u → q ≤ ((N + 1) ^ 2 - 1) / ℓ ^ 4) ∧
  (∀ {N q ℓ u : ℕ}, 8 ≤ N → N + 1 ≤ q ^ 2 → N ^ 7 < ℓ ^ 20 → 0 < u → q * u ≤ (N + 1) ^ 2 - 1 →
      (∀ p : ℕ, Nat.Prime p → p ∣ u → ℓ ≤ p) → u.primeFactorsList.length ≤ 4)

/-- Unconditional proof of `Pillar14SingleSumAndUnifiedLadderBundle`. -/
theorem pillar14SingleSumAndUnifiedLadderBundle_holds : Pillar14SingleSumAndUnifiedLadderBundle :=
  ⟨sum_sieveCoprimeCount_eq_single_diffOfSquares_sum, single_sum_vanishes_above_shell_upper,
   single_sum_sparse_le_one_of_gt_two_mul_N, single_sum_sparse_multiplier_le_ceil_half,
   single_sum_sparse_ceil_half_witnesses, single_sum_dense_sparse_discrepancy_split,
   primorial_quotient_birth_minimal, minimal_fifth_hit_witness_407537,
   rung1_cofactor_lt_fourth_power, rung1_floor_sqrt_cube_sharpness_witness_15,
   quartic_cofactor_cutoff_three_eighths, cofactor_omega_le_three_of_three_eighths,
   seven_twentieths_cofactor_lt_fifth_power, seven_twentieths_four_factor_source_cutoff,
   cofactor_omega_le_four_of_seven_twentieths⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
