module

public import Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
public import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
public import Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
public import FlickerWaveform.PrefixCoset_Definition
public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
public import ExactSpecies.Catalan.CatalanWeightingFunctions

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge (endpointSumFromTo)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
  (two_mul_endpointSumFromTo_zero two_mul_endpointSumFromTo_cast_eq_sHat sHat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (korial korial_eq_factorial_mul_choose factorial_dvd_korial korial_newtonian_diff)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge (flexp)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge (chi3Int)
open ExactFlickerTheorem.Topologies.ModularSignatures (chi4Nat)
open ExactFlickerTheorem.Topologies.ModularTopologies (unitResidueFinset)
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures (factorialAnchor_prod)
open ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition (symm_prefixCoset_reflect)
open ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions (catalanWeightQ)

/-!
# `17-M2` — `kFlexp` Calculus, Exact `log ↔ flog` Crossovers, Mod-12 Klein-4 Reflections & `Q`-Rough Extinction
Pure discrete `ℕ`/`ℤ`/`ℚ` bridge (`LAW-4` & `LAW-5` clean: zero continuous imports, constructive):
1. `kFlexp` falling-factorial calculus, Jesse's 4-factor `0..H` identity & unique Base-10 cubic crossing;
2. All three exact rational `log ↔ flog` crossovers (`kFlexp X 1 / X^2`, `kFlexp (d + 1) 2 / d^3`,
   and all-radius MUR symmetric korial product with `315 / 1024` witness);
3. Mod-12 Klein-4 orthogonal reflections (`12 ∣ A`, `M % 12 = 6`, `r ↦ r + 6`), Gauss `R1 ∪ R5` lock,
   `PrefixCoset`/`catalanWeightQ` bridge, and `PA-PA` reflected prime-pair sign cancellation;
4. Prime-step recurrences (`e = 1, 2, 3`) + binomial lift, Mod-12 unit power locks, and `Q`-rough cofactor extinction.
-/

-- Section 1: `kFlexp` Calculus, Jesse's 4-Factor `0..H` Identity & Base-10 Crossing

/-- Falling `k`-order factorial product `kFlexp X k = (X - k) * (X - k + 1) * ... * X`. -/
def kFlexp (X k : ℕ) : ℕ := korial (X - k) (k + 1)

theorem factorial_dvd_kFlexp (X k : ℕ) : Nat.factorial (k + 1) ∣ kFlexp X k :=
  factorial_dvd_korial (X - k) (k + 1)

theorem kFlexp_zero (X : ℕ) : kFlexp X 0 = X := by simp [kFlexp, korial]

theorem kFlexp_one_eq {X : ℕ} (hX : 1 ≤ X) : kFlexp X 1 = (X - 1) * X := by
  unfold kFlexp korial; rw [Finset.prod_range_succ, Finset.prod_range_one, add_zero, Nat.sub_add_cancel hX]

theorem kFlexp_two_eq {X : ℕ} (hX : 2 ≤ X) : kFlexp X 2 = (X - 2) * (X - 1) * X := by
  unfold kFlexp korial
  have h1 : X - 2 + 1 = X - 1 := by linarith [Nat.sub_add_cancel hX, Nat.sub_add_cancel (le_trans (Nat.le_succ 1) hX)]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, add_zero, h1, Nat.sub_add_cancel hX]

private theorem kFlexp_succ_three_eq {X : ℕ} (hX : 2 ≤ X) :
    kFlexp (X + 1) 3 = (X - 2) * (X - 1) * X * (X + 1) := by
  unfold kFlexp korial
  have hsub : X + 1 - 3 = X - 2 := by apply Nat.sub_eq_of_eq_add; linarith [Nat.sub_add_cancel hX]
  have h1 : X - 2 + 1 = X - 1 := by linarith [Nat.sub_add_cancel hX, Nat.sub_add_cancel (le_trans (Nat.le_succ 1) hX)]
  have h3 : X - 2 + 3 = X + 1 := by linarith [Nat.sub_add_cancel hX]
  rw [hsub, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one, add_zero, h1, Nat.sub_add_cancel hX, h3]

theorem kFlexp_factorial_eq_flexp {n : ℕ} (hn : 1 ≤ n) : kFlexp n (n - 1) = flexp n := by
  unfold kFlexp flexp
  have hsub1 : n - (n - 1) = 1 := by apply Nat.sub_eq_of_eq_add; linarith [Nat.sub_add_cancel hn]
  rw [hsub1, Nat.sub_add_cancel hn, korial_eq_factorial_mul_choose le_rfl n,
    show 1 + n - 1 = n by rw [add_comm, Nat.add_sub_cancel], Nat.choose_self, mul_one, factorialAnchor_prod]

private theorem kFlexp_fwd_diff_add {X k : ℕ} (hk : k ≤ X) :
    kFlexp (X + 1) k = kFlexp X k + (k + 1) * korial (X + 1 - k) k := by
  unfold kFlexp; rw [Nat.sub_add_comm hk]; exact korial_newtonian_diff (Nat.succ_pos k)

theorem kFlexp_fwd_diff {X k : ℕ} (hk : k ≤ X) :
    kFlexp (X + 1) k - kFlexp X k = (k + 1) * korial (X + 1 - k) k ∧
    (1 ≤ k → kFlexp (X + 1) k - kFlexp X k = (k + 1) * kFlexp X (k - 1)) := by
  have hsub : kFlexp (X + 1) k - kFlexp X k = (k + 1) * korial (X + 1 - k) k := by
    rw [kFlexp_fwd_diff_add hk, Nat.add_sub_cancel_left]
  refine ⟨hsub, fun hk1 => ?_⟩
  rw [hsub]; unfold kFlexp
  have hkm : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  rw [hkm, show X + 1 - k = X - (k - 1) by conv_lhs => rw [← hkm]; exact Nat.succ_sub_succ X (k - 1)]

private theorem korial_zero_succ (L : ℕ) : korial 0 (L + 1) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos L)) (by simp)

private theorem icc_succ_eq_insert {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
  exact ⟨fun ⟨hax, hxb⟩ => (eq_or_lt_of_le hxb).elim Or.inl fun h => Or.inr ⟨hax, Nat.lt_succ_iff.mp h⟩,
    by rintro (rfl | ⟨hax, hxb⟩); exact ⟨hab, le_rfl⟩; exact ⟨hax, le_trans hxb (Nat.le_succ b)⟩⟩

theorem sum_kFlexp_telescope (k N : ℕ) :
    (k + 2) * (∑ j ∈ Finset.Icc k N, kFlexp j k) = kFlexp (N + 1) (k + 1) := by
  induction N with
  | zero =>
      cases k with
      | zero => rw [Finset.Icc_self, Finset.sum_singleton, kFlexp_zero, mul_zero]; unfold kFlexp; rw [Nat.sub_self, korial_zero_succ]
      | succ k' =>
          rw [show Finset.Icc (k' + 1) 0 = ∅ by simp, Finset.sum_empty, mul_zero]
          unfold kFlexp; rw [Nat.sub_eq_zero_of_le (by linarith : 0 + 1 ≤ k' + 1 + 1), korial_zero_succ]
  | succ N ih =>
      rcases lt_or_ge (N + 1) k with hlt | hge
      · rw [Finset.Icc_eq_empty (by linarith : ¬ k ≤ N + 1), Finset.sum_empty, mul_zero]
        unfold kFlexp; rw [Nat.sub_eq_zero_of_le (by linarith), korial_zero_succ]
      · rcases eq_or_lt_of_le hge with heq | hgt
        · rw [← heq, Finset.Icc_self, Finset.sum_singleton]; unfold kFlexp
          rw [Nat.sub_self, korial_zero_succ, mul_zero, Nat.sub_self, korial_zero_succ]
        · have hnot : N + 1 ∉ Finset.Icc k N := fun h => by linarith [(Finset.mem_Icc.mp h).2]
          rw [icc_succ_eq_insert hge, Finset.sum_insert hnot, mul_add, ih,
            kFlexp_fwd_diff_add (X := N + 1) (k := k + 1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp hgt)),
            show k + 1 + 1 = k + 2 by ring,
            show N + 1 + 1 - (k + 1) = N + 1 - k from Nat.succ_sub_succ (N + 1) k]
          unfold kFlexp; ring

/-- Jesse's 4-factor `0..H` identity in `ℤ`: `4 * sHat y (H - y) + 8 * (y - 1) * H = (X + 1) * X * (X - 1) * (X - 2)`. -/
theorem jesse_four_factor_sHat_int {X H y : ℤ} (hH : 2 * H = X * (X - 1)) :
    4 * sHat y (H - y) + 8 * (y - 1) * H = (X + 1) * X * (X - 1) * (X - 2) := by
  have h1 : 4 * sHat y (H - y) + 8 * (y - 1) * H = (2 * H) * (2 * H - 2) := by unfold sHat; ring
  rw [h1, hH]; ring

/-- Jesse's 4-factor `0..H` identity in `ℕ`, preserving operational `endpointSumFromTo`. -/
theorem jesse_four_factor_endpointSum_nat {X y : ℕ} (hX : 2 ≤ X) (hy1 : 1 ≤ y)
    (hyH : 2 * y ≤ X * (X - 1) / 2) :
    8 * (endpointSumFromTo y (X * (X - 1) / 2 - y) + (y - 1) * (X * (X - 1) / 2)) = kFlexp (X + 1) 3 := by
  set H := X * (X - 1) / 2
  have hX1 : 1 ≤ X := le_trans (Nat.le_succ 1) hX
  have htri : 2 * endpointSumFromTo 0 (X - 1) = X * (X - 1) := by
    rw [two_mul_endpointSumFromTo_zero (X - 1)]; nlinarith [Nat.sub_add_cancel hX1]
  have h2H : 2 * H = X * (X - 1) := by dsimp only [H]; rw [← htri, Nat.mul_div_cancel_left _ (Nat.succ_pos 1)]
  have hy_le_H : y ≤ H := by linarith
  have hsHat := two_mul_endpointSumFromTo_cast_eq_sHat (by linarith [Nat.sub_add_cancel hy_le_H] : y ≤ H - y)
  have h2HZ : 2 * (H : ℤ) = (X : ℤ) * ((X : ℤ) - 1) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) h2H; push_cast [hX1] at h; exact h
  have hsHat' : 2 * (endpointSumFromTo y (H - y) : ℤ) = sHat (y : ℤ) ((H : ℤ) - (y : ℤ)) := by
    rw [← Int.ofNat_sub hy_le_H]; exact_mod_cast hsHat
  have h4 := jesse_four_factor_sHat_int (X := (X : ℤ)) (H := (H : ℤ)) (y := (y : ℤ)) h2HZ
  apply Int.ofNat.inj
  change ((8 * (endpointSumFromTo y (H - y) + (y - 1) * H) : ℕ) : ℤ) = ((kFlexp (X + 1) 3 : ℕ) : ℤ)
  rw [kFlexp_succ_three_eq hX]; push_cast [hX, hX1, hy1]
  calc 8 * ((endpointSumFromTo y (H - y) : ℤ) + ((y : ℤ) - 1) * (H : ℤ))
      = 4 * (2 * (endpointSumFromTo y (H - y) : ℤ)) + 8 * ((y : ℤ) - 1) * (H : ℤ) := by ring
    _ = 4 * sHat (y : ℤ) ((H : ℤ) - (y : ℤ)) + 8 * ((y : ℤ) - 1) * (H : ℤ) := by rw [hsHat']
    _ = ((X : ℤ) + 1) * (X : ℤ) * ((X : ℤ) - 1) * ((X : ℤ) - 2) := h4
    _ = ((X : ℤ) - 2) * ((X : ℤ) - 1) * (X : ℤ) * ((X : ℤ) + 1) := by ring

/-- Exact unique Base-10 cubic crossing in `ℤ`: `(X + 1) X (X - 1) (X - 2) + 8 X = 8 X^3 ↔ X ∈ {-1, 0, 1, 10}`. -/
theorem kFlexp3_base10_crossing_int_iff (X : ℤ) :
    (X + 1) * X * (X - 1) * (X - 2) + 8 * X = 8 * X ^ 3 ↔ X = -1 ∨ X = 0 ∨ X = 1 ∨ X = 10 := by
  have hfac : (X + 1) * X * (X - 1) * (X - 2) + 8 * X - 8 * X ^ 3 = X * (X + 1) * (X - 1) * (X - 10) := by ring
  rw [← Int.sub_eq_zero, hfac]; simp only [Int.mul_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro (((h0 | hm1) | h1) | h10) <;>
      [exact Or.inr (Or.inl h0); exact Or.inl (by rw [← Int.add_zero (-1), ← hm1]; ring);
       exact Or.inr (Or.inr (Or.inl (Int.sub_eq_zero.mp h1))); exact Or.inr (Or.inr (Or.inr (Int.sub_eq_zero.mp h10)))]
  · rintro (rfl | rfl | rfl | rfl) <;>
      [exact Or.inl (Or.inl (Or.inr rfl)); exact Or.inl (Or.inl (Or.inl rfl)); exact Or.inl (Or.inr rfl); exact Or.inr rfl]

/-- Exact unique Base-10 cubic crossing in `ℕ` (unconditional for all `X : ℕ`). -/
theorem kFlexp3_base10_crossing_nat_iff (X : ℕ) :
    kFlexp (X + 1) 3 + 8 * X = 8 * X ^ 3 ↔ X = 0 ∨ X = 1 ∨ X = 10 := by
  rcases X with _ | _ | n
  · simp [show kFlexp (0 + 1) 3 = 0 by unfold kFlexp; rw [show 0 + 1 - 3 = 0 from rfl]; exact korial_zero_succ 3]
  · simp [show kFlexp (1 + 1) 3 = 0 by unfold kFlexp; rw [show 1 + 1 - 3 = 0 from rfl]; exact korial_zero_succ 3]
  · set m := n + 2; have hm2 : 2 ≤ m := Nat.le_add_left 2 n; have hm1 : 1 ≤ m := le_trans (Nat.le_succ 1) hm2
    have hcast : (kFlexp (m + 1) 3 + 8 * m = 8 * m ^ 3) ↔
        (((m : ℤ) + 1) * (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) + 8 * (m : ℤ) = 8 * (m : ℤ) ^ 3) := by
      rw [kFlexp_succ_three_eq hm2]
      refine ⟨fun h => ?_, fun hz => ?_⟩
      · have hz := congrArg (Nat.cast : ℕ → ℤ) h; push_cast [hm2, hm1] at hz; linear_combination hz
      · apply Int.ofNat.inj
        change (((m - 2) * (m - 1) * m * (m + 1) + 8 * m : ℕ) : ℤ) = ((8 * m ^ 3 : ℕ) : ℤ)
        push_cast [hm2, hm1]; linear_combination hz
    rw [hcast, kFlexp3_base10_crossing_int_iff (m : ℤ)]
    refine ⟨?_, ?_⟩
    · rintro (hm1z | h0z | h1z | h10z) <;>
        [linarith [Int.natCast_nonneg m]; exact Or.inl (Int.ofNat.inj h0z);
         exact Or.inr (Or.inl (Int.ofNat.inj h1z)); exact Or.inr (Or.inr (Int.ofNat.inj h10z))]
    · rintro (h0 | h1 | h10) <;>
        [exact Or.inr (Or.inl (by exact_mod_cast h0)); exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h1)));
         exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h10)))]

-- Section 2: All Three Exact Rational `log ↔ flog` Crossovers (`ℚ`)

theorem kFlexp_one_div_sq_eq_u085 {X : ℕ} (hX : 1 ≤ X) :
    (kFlexp X 1 : ℚ) / (X : ℚ) ^ 2 = 1 - 1 / (X : ℚ) := by
  have hX0 : (X : ℚ) ≠ 0 := by exact_mod_cast (by linarith : X ≠ 0)
  rw [kFlexp_one_eq hX, Nat.cast_mul, Nat.cast_sub hX, Nat.cast_one]; field_simp

theorem kFlexp_two_div_cube_eq_recip_sq {d : ℕ} (hd : 1 ≤ d) :
    (kFlexp (d + 1) 2 : ℚ) / (d : ℚ) ^ 3 = 1 - 1 / (d : ℚ) ^ 2 := by
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by linarith : d ≠ 0)
  have hsub2 : d + 1 - 2 = d - 1 := Nat.succ_sub_succ d 1
  have hsub1 : d + 1 - 1 = d := Nat.add_sub_cancel d 1
  rw [kFlexp_two_eq (Nat.succ_le_succ hd), hsub2, hsub1]; push_cast [hd]; field_simp; ring

theorem mur_allRadius_korial_prod_nat {M r : ℕ} (hr : r < M) :
    korial (M - r) (2 * r + 1) = M * ∏ j ∈ Finset.Icc 1 r, (M ^ 2 - j ^ 2) := by
  induction r with
  | zero => simp [korial]
  | succ r ih =>
      have hrM : r < M := lt_trans (Nat.lt_succ_self r) hr
      have hsub1 : M - (r + 1) + 1 = M - r := by
        linarith [Nat.sub_add_cancel (le_of_lt hr), Nat.sub_add_cancel (le_of_lt hrM)]
      have hfront : korial (M - (r + 1)) (2 * (r + 1) + 1) = (M - (r + 1)) * korial (M - r) (2 * r + 2) := by
        unfold korial
        rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by ring, Finset.prod_range_succ', add_zero, mul_comm _ (M - (r + 1))]
        congr 1; exact Finset.prod_congr rfl fun j _ => by
          rw [show M - (r + 1) + (j + 1) = (M - (r + 1) + 1) + j by ring, hsub1]
      have hback : korial (M - r) (2 * r + 2) = korial (M - r) (2 * r + 1) * (M + (r + 1)) := by
        unfold korial; rw [show 2 * r + 2 = (2 * r + 1) + 1 by ring, Finset.prod_range_succ,
          show M - r + (2 * r + 1) = M + (r + 1) by linarith [Nat.sub_add_cancel (le_of_lt hrM)]]
      have hdiffsq : (M - (r + 1)) * (M + (r + 1)) = M ^ 2 - (r + 1) ^ 2 := by
        zify [le_of_lt hr, Nat.pow_le_pow_left (le_of_lt hr) 2]; ring
      have hnot : r + 1 ∉ Finset.Icc 1 r := fun h => by linarith [(Finset.mem_Icc.mp h).2]
      rw [hfront, hback, ih hrM, icc_succ_eq_insert (Nat.succ_pos r), Finset.prod_insert hnot, ← hdiffsq]; ring

theorem mur_allRadius_korial_div_pow_rat {M r : ℕ} (hr : r < M) :
    (korial (M - r) (2 * r + 1) : ℚ) / (M : ℚ) ^ (2 * r + 1) =
      ∏ j ∈ Finset.Icc 1 r, (1 - (j : ℚ) ^ 2 / (M : ℚ) ^ 2) := by
  have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast (by linarith : M ≠ 0)
  rw [mur_allRadius_korial_prod_nat hr, Nat.cast_mul, Nat.cast_prod,
    show (M : ℚ) ^ (2 * r + 1) = (M : ℚ) * ((M : ℚ) ^ 2) ^ r by rw [pow_succ, pow_mul]; ring,
    mul_div_mul_left _ _ hM0,
    show ((M : ℚ) ^ 2) ^ r = ∏ _ ∈ Finset.Icc 1 r, (M : ℚ) ^ 2 by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel],
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hsq : j ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (le_trans (Finset.mem_Icc.mp hj).2 (le_of_lt hr)) 2
  rw [Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_pow]; field_simp

theorem mur_allRadius_m4_r3_witness : (korial (4 - 3) (2 * 3 + 1) : ℚ) / (4 : ℚ) ^ 7 = 315 / 1024 := by
  have hk : korial (4 - 3) (2 * 3 + 1) = Nat.factorial 7 := by
    simpa [Nat.choose_self] using korial_eq_factorial_mul_choose (a := 1) le_rfl 7
  rw [hk]; norm_num [Nat.factorial]

-- Section 3: Mod-12 Klein-4 Orthogonal Reflections (constructive `ℕ`/`ℤ`)

/-- 1-line syntactic wrapper for `χ_{-3}` reusing `OddChannelInvarianceMod12AndSquierConeBridge.chi3Int`. -/
abbrev chiNeg3Nat (n : ℕ) : ℤ := chi3Int (n : ℤ)

/-- 1-line syntactic wrapper for `χ_{+12} = χ_4 · χ_{-3}` reusing canonical `chi4Nat` and `chi3Int`. -/
abbrev chiPos12Nat (n : ℕ) : ℤ := chi4Nat n * chi3Int (n : ℤ)

theorem mod12_twelve_cases (r : ℕ) :
    r % 12 = 0 ∨ r % 12 = 1 ∨ r % 12 = 2 ∨ r % 12 = 3 ∨ r % 12 = 4 ∨ r % 12 = 5 ∨
    r % 12 = 6 ∨ r % 12 = 7 ∨ r % 12 = 8 ∨ r % 12 = 9 ∨ r % 12 = 10 ∨ r % 12 = 11 := by
  have hlt := Nat.mod_lt r (Nat.succ_pos 11)
  match r % 12, hlt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | 8, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | 9, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  | 10, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  | 11, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
  | n + 12, hlt => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 12 n) hlt)

private theorem chi4Nat_mod12 (n : ℕ) : chi4Nat n = chi4Nat (n % 12) := by
  unfold chi4Nat; rw [Nat.mod_mod_of_dvd n (⟨6, rfl⟩ : 2 ∣ 12), Nat.mod_mod_of_dvd n (⟨3, rfl⟩ : 4 ∣ 12)]

private theorem chiNeg3Nat_mod12 (n : ℕ) : chiNeg3Nat n = chiNeg3Nat (n % 12) := by
  unfold chiNeg3Nat chi3Int
  rw [show (n : ℤ) % 3 = ((n % 3 : ℕ) : ℤ) from rfl,
    show ((n % 12 : ℕ) : ℤ) % 3 = (((n % 12) % 3 : ℕ) : ℤ) from rfl,
    Nat.mod_mod_of_dvd n (⟨4, rfl⟩ : 3 ∣ 12)]

private theorem sub_mod12_eq {M r : ℕ} (hr : r ≤ M) : (M - r) % 12 = (M % 12 + 12 - r % 12) % 12 := by
  have hrlt : r % 12 ≤ M % 12 + 12 :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt r (Nat.succ_pos 11))) (Nat.le_add_left 12 (M % 12))
  have hMdm : (M : ℤ) = 12 * ((M / 12 : ℕ) : ℤ) + ((M % 12 : ℕ) : ℤ) := by exact_mod_cast (Nat.div_add_mod M 12).symm
  have hrdm : (r : ℤ) = 12 * ((r / 12 : ℕ) : ℤ) + ((r % 12 : ℕ) : ℤ) := by exact_mod_cast (Nat.div_add_mod r 12).symm
  have heq : ((M - r : ℕ) : ℤ) =
      ((M % 12 + 12 - r % 12 : ℕ) : ℤ) + (((M / 12 : ℕ) : ℤ) - ((r / 12 : ℕ) : ℤ) - 1) * 12 := by
    rw [Int.ofNat_sub hr, Int.ofNat_sub hrlt, Nat.cast_add, Nat.cast_ofNat, hMdm, hrdm]; ring
  have hmodZ : (((M - r) % 12 : ℕ) : ℤ) = (((M % 12 + 12 - r % 12) % 12 : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Int.natCast_emod, Nat.cast_ofNat, heq, Int.add_mul_emod_self_right]
  exact Int.ofNat.inj hmodZ

/-- **(a) Klein-4 Reflection `r ↦ A - r` at `12 ∣ A`:** swaps `R1 ↔ R11`, `R5 ↔ R7`, flips `χ_4` & `χ_{-3}`, fixes `χ_{+12}`. -/
theorem klein4_div12_reflect {A r : ℕ} (hA : 12 ∣ A) (hr : r < A) :
    (A - r) % 12 = (12 - r % 12) % 12 ∧
    (((A - r) % 12 = 1 ↔ r % 12 = 11) ∧ ((A - r) % 12 = 11 ↔ r % 12 = 1) ∧
     ((A - r) % 12 = 5 ↔ r % 12 = 7) ∧ ((A - r) % 12 = 7 ↔ r % 12 = 5)) ∧
    chi4Nat (A - r) = -chi4Nat r ∧ chiNeg3Nat (A - r) = -chiNeg3Nat r ∧ chiPos12Nat (A - r) = chiPos12Nat r := by
  have hmod : (A - r) % 12 = (12 - r % 12) % 12 := by
    have h0 := sub_mod12_eq (Nat.le_of_lt hr); rwa [Nat.mod_eq_zero_of_dvd hA, Nat.zero_add] at h0
  have h4 : chi4Nat (A - r) = -chi4Nat r := by
    rw [chi4Nat_mod12 (A - r), chi4Nat_mod12 r, hmod]
    rcases mod12_twelve_cases r with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  have h3 : chiNeg3Nat (A - r) = -chiNeg3Nat r := by
    rw [chiNeg3Nat_mod12 (A - r), chiNeg3Nat_mod12 r, hmod]
    rcases mod12_twelve_cases r with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  refine ⟨hmod, ?_, h4, h3, by unfold chiPos12Nat; rw [h4, show chi3Int ((A - r : ℕ) : ℤ) = -chi3Int (r : ℤ) from h3]; ring⟩
  rw [hmod]; rcases mod12_twelve_cases r with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- Bridge linking `klein4_div12_reflect` to `symm_prefixCoset_reflect` and `catalanWeightQ`. -/
theorem klein4_div12_prefixCoset_reflect {A r : ℕ} (hA : 12 ∣ A) (hApos : 0 < A)
    (hr : r ∈ unitResidueFinset A) :
    A - r ∈ unitResidueFinset A ∧ chi4Nat (A - r) = -chi4Nat r ∧
    catalanWeightQ (A - r) = -(chi4Nat r : ℚ) / (((A - r : ℕ) : ℚ) ^ 2) ∧
    catalanWeightQ r * catalanWeightQ (A - r) = -1 / (((r : ℚ) ^ 2) * (((A - r : ℕ) : ℚ) ^ 2)) := by
  have hA12 : 12 ≤ A := Nat.le_of_dvd hApos hA
  have hr_lt : r < A := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hr_cop : Nat.Coprime r A := (Finset.mem_filter.mp hr).2
  have hchi4 := (klein4_div12_reflect hA hr_lt).2.2.1
  have hodd : r % 2 = 1 := (Nat.mod_two_eq_zero_or_one r).resolve_left fun h0 =>
    Nat.not_dvd_of_pos_of_lt (Nat.succ_pos 0) (Nat.lt_succ_self 1)
      (show 2 ∣ 1 from hr_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_trans (⟨6, rfl⟩ : 2 ∣ 12) hA))
  have hsq1 : (chi4Nat r : ℚ) * (chi4Nat r : ℚ) = 1 := by
    unfold chi4Nat; rw [hodd]; simp only [beq_iff_eq, show (1 : ℕ) ≠ 0 by norm_num, ↓reduceIte]; split_ifs <;> norm_num
  refine ⟨symm_prefixCoset_reflect (by linarith) hr, hchi4,
    by unfold catalanWeightQ; rw [hchi4]; push_cast; ring,
    by unfold catalanWeightQ; rw [hchi4, div_mul_div_comm]; push_cast; rw [mul_neg, hsq1]⟩

/-- **(b) Klein-4 Reflection `r ↦ M - r` at `M % 12 = 6`:** swaps `R1 ↔ R5`, `R7 ↔ R11`, fixes `χ_4`, flips `χ_{-3}` & `χ_{+12}`. -/
theorem klein4_sixMod12_reflect {M r : ℕ} (hM : M % 12 = 6) (hr : r < M) :
    (M - r) % 12 = (18 - r % 12) % 12 ∧
    (((M - r) % 12 = 1 ↔ r % 12 = 5) ∧ ((M - r) % 12 = 5 ↔ r % 12 = 1) ∧
     ((M - r) % 12 = 7 ↔ r % 12 = 11) ∧ ((M - r) % 12 = 11 ↔ r % 12 = 7)) ∧
    chi4Nat (M - r) = chi4Nat r ∧ chiNeg3Nat (M - r) = -chiNeg3Nat r ∧ chiPos12Nat (M - r) = -chiPos12Nat r := by
  have hmod : (M - r) % 12 = (18 - r % 12) % 12 := by have h0 := sub_mod12_eq (Nat.le_of_lt hr); rwa [hM] at h0
  have h4 : chi4Nat (M - r) = chi4Nat r := by
    rw [chi4Nat_mod12 (M - r), chi4Nat_mod12 r, hmod]
    rcases mod12_twelve_cases r with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  have h3 : chiNeg3Nat (M - r) = -chiNeg3Nat r := by
    rw [chiNeg3Nat_mod12 (M - r), chiNeg3Nat_mod12 r, hmod]
    rcases mod12_twelve_cases r with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  refine ⟨hmod, ?_, h4, h3, by unfold chiPos12Nat; rw [h4, show chi3Int ((M - r : ℕ) : ℤ) = -chi3Int (r : ℤ) from h3]; ring⟩
  rw [hmod]; rcases mod12_twelve_cases r with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- Reflection at `M % 12 = 6` preserves the Gauss split rails `R1 ∪ R5` and `n % 4 = 1`, involutively on `[1, M - 1]`. -/
theorem klein4_sixMod12_preserves_gauss_R1_R5 {M r : ℕ} (hM : M % 12 = 6) (hr1 : 1 ≤ r) (hrM : r < M) :
    ((M - r) % 12 = 1 ∨ (M - r) % 12 = 5 ↔ r % 12 = 1 ∨ r % 12 = 5) ∧
    ((M - r) % 4 = 1 ↔ r % 4 = 1) ∧ 1 ≤ M - r ∧ M - r < M ∧ M - (M - r) = r := by
  have hmod := (klein4_sixMod12_reflect hM hrM).1; have hswap := (klein4_sixMod12_reflect hM hrM).2.1
  refine ⟨⟨fun h => h.elim (fun h1 => Or.inr (hswap.1.mp h1)) (fun h5 => Or.inl (hswap.2.1.mp h5)),
      fun h => h.elim (fun h1 => Or.inr (hswap.2.1.mpr h1)) (fun h5 => Or.inl (hswap.1.mpr h5))⟩,
    ?_, Nat.le_sub_of_add_le (Nat.add_comm r 1 ▸ Nat.succ_le_of_lt hrM),
    Nat.sub_lt (Nat.lt_of_lt_of_le hr1 (Nat.le_of_lt hrM)) hr1, Nat.sub_sub_self (Nat.le_of_lt hrM)⟩
  rw [← Nat.mod_mod_of_dvd (M - r) (⟨3, rfl⟩ : 4 ∣ 12), ← Nat.mod_mod_of_dvd r (⟨3, rfl⟩ : 4 ∣ 12), hmod]
  rcases mod12_twelve_cases r with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- **(c) Klein-4 Shift `r ↦ r + 6`:** swaps `R1 ↔ R7`, `R5 ↔ R11`, flips `χ_4` & `χ_{+12}`, fixes `χ_{-3}`. -/
theorem klein4_add6_shift (r : ℕ) :
    (r + 6) % 12 = (r % 12 + 6) % 12 ∧
    (((r + 6) % 12 = 1 ↔ r % 12 = 7) ∧ ((r + 6) % 12 = 7 ↔ r % 12 = 1) ∧
     ((r + 6) % 12 = 5 ↔ r % 12 = 11) ∧ ((r + 6) % 12 = 11 ↔ r % 12 = 5)) ∧
    chi4Nat (r + 6) = -chi4Nat r ∧ chiNeg3Nat (r + 6) = chiNeg3Nat r ∧ chiPos12Nat (r + 6) = -chiPos12Nat r := by
  have hmod : (r + 6) % 12 = (r % 12 + 6) % 12 := by rw [Nat.add_mod]
  have h4 : chi4Nat (r + 6) = -chi4Nat r := by
    rw [chi4Nat_mod12 (r + 6), chi4Nat_mod12 r, hmod]
    rcases mod12_twelve_cases r with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  have h3 : chiNeg3Nat (r + 6) = chiNeg3Nat r := by
    rw [chiNeg3Nat_mod12 (r + 6), chiNeg3Nat_mod12 r, hmod]
    rcases mod12_twelve_cases r with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  refine ⟨hmod, ?_, h4, h3, by unfold chiPos12Nat; rw [h4, show chi3Int ((r + 6 : ℕ) : ℤ) = chi3Int (r : ℤ) from h3]; ring⟩
  rw [hmod]; rcases mod12_twelve_cases r with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- Opposite-sign `PA-PA` reflected prime-pair cancellation for any character `χ : ℕ → ℤ`. -/
theorem pa_pa_reflected_prime_pair_sign_flip (χ : ℕ → ℤ) {p q : ℕ} (hflip : χ q = -χ p) :
    (-1 : ℤ) * χ q = -((-1 : ℤ) * χ p) ∧ (-1 : ℤ) * χ p + (-1 : ℤ) * χ q = 0 := by
  rw [hflip]; exact ⟨by ring, by ring⟩

-- Section 4: Prime-Step Recurrences (`e = 1, 2, 3`), Mod-12 Power Locks & `Q`-Rough Extinction

theorem recip_pow_prime_step_split (e : ℕ) {p d : ℚ} (hp : p ≠ 0) (hd : d ≠ 0) :
    1 - 1 / ((p * d) ^ e) = (1 - 1 / p ^ e) + (1 / p ^ e) * (1 - 1 / d ^ e) := by
  have hp0 : p ^ e ≠ 0 := pow_ne_zero e hp; have hd0 : d ^ e ≠ 0 := pow_ne_zero e hd
  rw [mul_pow]; field_simp; ring

theorem recip_pow_prime_step_e123 {p d : ℚ} (hp : p ≠ 0) (hd : d ≠ 0) :
    (1 - 1 / (p * d) = (1 - 1 / p) + (1 / p) * (1 - 1 / d)) ∧
    (1 - 1 / ((p * d) ^ 2) = (1 - 1 / p ^ 2) + (1 / p ^ 2) * (1 - 1 / d ^ 2)) ∧
    (1 - 1 / ((p * d) ^ 3) = (1 - 1 / p ^ 3) + (1 / p ^ 3) * (1 - 1 / d ^ 3)) :=
  ⟨by simpa only [pow_one] using recip_pow_prime_step_split 1 hp hd,
   recip_pow_prime_step_split 2 hp hd, recip_pow_prime_step_split 3 hp hd⟩

theorem recip_sq_prime_step_pow_binom (k : ℕ) {p d : ℚ} (hp : p ≠ 0) (hd : d ≠ 0) :
    (1 - 1 / ((p * d) ^ 2)) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (1 - 1 / p ^ 2) ^ j * ((1 / p ^ 2) * (1 - 1 / d ^ 2)) ^ (k - j) * (Nat.choose k j : ℚ) := by
  rw [recip_pow_prime_step_split 2 hp hd, add_pow]

theorem mod12_unit_sq_eq_one_and_cube_eq_self {u : ℕ} (hcop : Nat.Coprime u 6) :
    (u ^ 2) % 12 = 1 ∧ (u ^ 3) % 12 = u % 12 := by
  have h2 : (u % 12) % 2 ≠ 0 := fun h0 => by
    rw [Nat.mod_mod_of_dvd u (⟨6, rfl⟩ : 2 ∣ 12)] at h0
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos 0) (Nat.lt_succ_self 1)
      (show 2 ∣ 1 from hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (⟨3, rfl⟩ : 2 ∣ 6))
  have h3 : (u % 12) % 3 ≠ 0 := fun h0 => by
    rw [Nat.mod_mod_of_dvd u (⟨4, rfl⟩ : 3 ∣ 12)] at h0
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos 1))
      (show 3 ∣ 1 from hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (⟨2, rfl⟩ : 3 ∣ 6))
  rw [Nat.pow_mod u 2 12, Nat.pow_mod u 3 12]
  rcases mod12_twelve_cases u with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h] at h2 h3 ⊢

private def leastDivFrom (c d : ℕ) : ℕ → ℕ
  | 0 => c
  | fuel + 1 => if c % d == 0 then d else leastDivFrom c (d + 1) fuel

private theorem leastDivFrom_spec (c : ℕ) (hc : 2 ≤ c) :
    ∀ fuel d, 2 ≤ d → d ≤ c → c ≤ d + fuel → (∀ k, 2 ≤ k → k < d → ¬ k ∣ c) →
      let q := leastDivFrom c d fuel
      2 ≤ q ∧ q ≤ c ∧ q ∣ c ∧ ∀ k, 2 ≤ k → k < q → ¬ k ∣ c := by
  intro fuel; induction fuel with
  | zero =>
    intro d _ hdc hle hmin
    exact ⟨hc, Nat.le_refl c, Nat.dvd_refl c, Nat.le_antisymm hdc (by simpa using hle) ▸ hmin⟩
  | succ fuel ih =>
    intro d hd hdc hle hmin; unfold leastDivFrom; cases h : (c % d == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hndvd : ¬ d ∣ c := fun hdvd => by rw [beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)] at h; cases h
      have hlt : d < c := Nat.lt_of_le_of_ne hdc fun heq => hndvd (heq ▸ Nat.dvd_refl c)
      refine ih (d + 1) (Nat.le_trans hd (Nat.le_succ d)) hlt (by rw [Nat.add_right_comm]; exact hle) fun k hk2 hklt => ?_
      exact (Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hklt)).elim (fun e => e ▸ hndvd) (hmin k hk2)
    · simp only [↓reduceIte]; exact ⟨hd, hdc, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h), hmin⟩

theorem qrough_cofactor_extinction {n c p V p_next T : ℕ}
    (hn : n = c * p) (hp : V < p) (hc : 2 ≤ c)
    (hrough : ∀ q : ℕ, Nat.Prime q → q ∣ c → p_next ≤ q) (hbound : T < p_next * (V + 1)) : T < n := by
  obtain ⟨hq2, hqc, hqdvd, hqmin⟩ := leastDivFrom_spec c hc c 2 (Nat.le_refl 2) hc
    (Nat.le_add_left c 2) fun _ hk2 hklt => False.elim (Nat.not_lt_of_ge hk2 hklt)
  set q := leastDivFrom c 2 c
  have hqpr : Nat.Prime q := Nat.prime_def_lt.mpr ⟨hq2, fun m hmlt hmdvd => by
    cases m with
    | zero => obtain ⟨k, hk⟩ := hmdvd; rw [Nat.zero_mul] at hk; exact False.elim (Nat.not_le_of_gt (Nat.succ_pos 1) (hk ▸ hq2))
    | succ m' => cases m' with
      | zero => rfl
      | succ m'' => exact False.elim (hqmin (m'' + 2) (Nat.le_add_left 2 m'') hmlt (Nat.dvd_trans hmdvd hqdvd))⟩
  exact Nat.lt_of_lt_of_le hbound (hn ▸ Nat.mul_le_mul (Nat.le_trans (hrough q hqpr hqdvd) hqc) (Nat.succ_le_of_lt hp))

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
