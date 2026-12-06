module

public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseAnchoredCyclicTilesAndTail9SweetSpotBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
  (GridCoord toGridCoord ofGridCoord ofGridCoord_toGridCoord)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness)

@[expose] public section

/-!
# `28-M2b2` — Phase-Anchored Cyclic Tiles, Sharp `nextPrime(C)^2` Floor & Tail 9 Sweet Spot
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`, `Run 27` / Pillar 20):
1. `#010` grid bijection (`x ↔ (x / A, x % A)`), `#013` Wave-Shear identity, chiral mod-4 lock
   (`4 ∣ A`), and coarse-band non-injectivity (`2 ≤ A`);
2. Phase-anchored cyclic zero-mean tile theorem & single-sliver reduction (permanent closure of
   `DRIFT-12`, plus `N = 6,000,001, A = 9,699,690` witness);
3. Sharp `nextPrime(C)^2` roughness primality (`rough_lt_sq_is_prime_sharp`), `1M` recovery gaps
   (`4521`, `1857`, `2397`), universal Tail 9 zero-unseen sweet spot (`N / P < W < N^(2/3)`), and
   `N = 6,000,000, W = 30,030, P = 211` (`39917 < 211^2`) witness;
4. Formal guardrails `LMT-GUARD-15` & strictly narrow `LMT-GUARD-16` + `PhaseAnchoredAndSweetSpotBundle`.
-/

-- SECTION 1: EXACT GRID BIJECTION, `#013` WAVE-SHEAR & CHIRAL MOD-4 LOCK

private theorem gridCoord_ext {A : ℕ} {c₁ c₂ : GridCoord A}
    (ht : c₁.t_wave = c₂.t_wave) (hr : c₁.r_slot = c₂.r_slot) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at ht hr; subst ht; subst hr; rfl

/-- Left inverse of the exact `#010` anchor-grid bijection `x ↦ (x / A, x % A)` for `0 < A`. -/
theorem gridBijection_left_inv {A : ℕ} (hA : 0 < A) (x : ℕ) :
    A * (x / A) + x % A = x ∧ x % A < A ∧
    ofGridCoord (toGridCoord A (Nat.succ_le_of_lt hA) x) = x :=
  ⟨Nat.div_add_mod x A, Nat.mod_lt x hA, ofGridCoord_toGridCoord (Nat.succ_le_of_lt hA) x⟩

/-- Right inverse of the exact `#010` anchor-grid bijection `(q, r) ↦ A * q + r` for `r < A`. -/
theorem gridBijection_right_inv {A q r : ℕ} (hA : 0 < A) (hr : r < A) :
    (A * q + r) / A = q ∧ (A * q + r) % A = r ∧
    toGridCoord A (Nat.succ_le_of_lt hA) (ofGridCoord ⟨q, r, hr⟩) = ⟨q, r, hr⟩ := by
  have hdiv : (A * q + r) / A = q := by
    rw [Nat.mul_comm A q, Nat.add_comm (q * A) r, Nat.add_mul_div_right r q hA,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod : (A * q + r) % A = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨hdiv, hmod, gridCoord_ext hdiv hmod⟩

/-- Exact `#013` Wave-Shear identity coupling `(A, x / A, x % A)` to divisor fiber `(d, x / d, x % d)`. -/
theorem waveshear_013_identity {A d : ℕ} (hA : 0 < A) (hd : 0 < d) (x : ℕ) :
    A * (x / A) + x % A = d * (x / d) + x % d ∧ x % A < A ∧ x % d < d ∧
    ∃ W : WaveShearQuotientWitness, W.A = A ∧ W.d = d ∧ W.t_wave = x / A ∧ W.r_slot = x % A ∧
      W.u_cof = x / d ∧ W.rem = x % d ∧ W.cardinal = x :=
  ⟨(Nat.div_add_mod x A).trans (Nat.div_add_mod x d).symm, Nat.mod_lt x hA, Nat.mod_lt x hd,
   ⟨{ A := A, t_wave := x / A, r_slot := x % A, d := d, u_cof := x / d, rem := x % d,
      hA := Nat.succ_le_of_lt hA, hd := Nat.succ_le_of_lt hd, hr_lt := Nat.mod_lt x hA,
      hrem_lt := Nat.mod_lt x hd, h_grid_eq := (Nat.div_add_mod x A).trans (Nat.div_add_mod x d).symm },
    rfl, rfl, rfl, rfl, rfl, rfl, Nat.div_add_mod x A⟩⟩

/-- Chiral mod-4 invariance across wave translates whenever `4 ∣ A`. -/
theorem chiral_mod4_lock_of_four_dvd {A : ℕ} (h4 : 4 ∣ A) (x t : ℕ) :
    (x + t * A) % 4 = x % 4 := by
  rcases h4 with ⟨k, rfl⟩
  rw [show x + t * (4 * k) = x + (t * k) * 4 by ring, Nat.add_mul_mod_self_right]

/-- Dropping the slot residual loses injectivity: `x ↦ x / A` collapses `0` and `1` for `2 ≤ A`. -/
theorem coarse_band_not_injective {A : ℕ} (hA : 2 ≤ A) :
    ¬ Function.Injective (fun x : ℕ => x / A) := fun hinj =>
  Nat.one_ne_zero (hinj ((Nat.div_eq_of_lt (lt_of_lt_of_le (by norm_num : 0 < 2) hA)).trans
    (Nat.div_eq_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2) hA)).symm)).symm

-- SECTION 2: PHASE-ANCHORED CYCLIC ZERO-MEAN TILE THEOREM (CLOSES `DRIFT-12`)

private theorem Ico_zero_eq_range (n : ℕ) : Finset.Ico 0 n = Finset.range n := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le x, h⟩⟩

private theorem Ico_self_empty (n : ℕ) : Finset.Ico n n = ∅ := by
  ext x; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
  exact fun ⟨h1, h2⟩ => not_lt_of_ge h1 h2

private theorem Ico_singleton (n : ℕ) : Finset.Ico n (n + 1) = {n} := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm (Nat.le_of_lt_succ h2) h1,
    fun h => by subst h; exact ⟨le_rfl, Nat.lt_succ_self x⟩⟩

private theorem sum_Ico_split (f : ℕ → ℤ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ x ∈ Finset.Ico a c, f x) = (∑ x ∈ Finset.Ico a b, f x) + ∑ x ∈ Finset.Ico b c, f x := by
  have hunion : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]
    exact ⟨fun ⟨hax, hxc⟩ => (lt_or_ge x b).elim (fun h => Or.inl ⟨hax, h⟩) (fun h => Or.inr ⟨h, hxc⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, lt_of_lt_of_le h2 hbc⟩) (fun ⟨h1, h2⟩ => ⟨le_trans hab h1, h2⟩)⟩
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (Finset.mem_Ico.mp h2).1 (Finset.mem_Ico.mp h1).2
  rw [hunion, Finset.sum_union hdisj]

private theorem sum_Ico_cons (f : ℕ → ℤ) {a b : ℕ} (hab : a < b) :
    (∑ x ∈ Finset.Ico a b, f x) = f a + ∑ x ∈ Finset.Ico (a + 1) b, f x := by
  rw [sum_Ico_split f (Nat.le_add_right a 1) (Nat.succ_le_of_lt hab), Ico_singleton a, Finset.sum_singleton]

/-- Any `A`-periodic integer function has identical sum over every length-`A` window `[L, L + A)`. -/
theorem sum_Ico_one_period_eq {A : ℕ} (f : ℕ → ℤ) (hper : ∀ x, f (x + A) = f x) (L : ℕ) :
    (∑ x ∈ Finset.Ico L (L + A), f x) = ∑ r ∈ Finset.range A, f r := by
  induction L with
  | zero => rw [Nat.zero_add, Ico_zero_eq_range]
  | succ L ih =>
    have h1 := sum_Ico_split f (Nat.le_add_right L 1) (Nat.add_le_add_right (Nat.le_add_right L A) 1)
    have h2 := sum_Ico_split f (Nat.le_add_right L A) (Nat.le_add_right (L + A) 1)
    rw [Ico_singleton L, Finset.sum_singleton] at h1
    rw [Ico_singleton (L + A), Finset.sum_singleton] at h2
    have hEq : f (L + A) = f L := hper L
    have hstep : (∑ x ∈ Finset.Ico (L + 1) (L + A + 1), f x) = ∑ x ∈ Finset.Ico L (L + A), f x := by
      linarith
    rw [show L + 1 + A = L + A + 1 by ring]; exact hstep.trans ih

/-- Exact multi-period sum over `q` phase-anchored periods `[L, L + q * A)` at arbitrary origin `L`. -/
theorem sum_Ico_phaseAnchored_periods {A : ℕ} (f : ℕ → ℤ)
    (hper : ∀ x, f (x + A) = f x) (L q : ℕ) :
    (∑ x ∈ Finset.Ico L (L + q * A), f x) = (q : ℤ) * ∑ r ∈ Finset.range A, f r := by
  induction q with
  | zero => rw [Nat.zero_mul, Nat.add_zero, Ico_self_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
  | succ q ih =>
    rw [show L + (q + 1) * A = (L + q * A) + A by ring,
      sum_Ico_split f (Nat.le_add_right L (q * A)) (Nat.le_add_right (L + q * A) A),
      ih, sum_Ico_one_period_eq f hper (L + q * A), Nat.cast_add, Nat.cast_one]; ring

/-- **Phase-Anchored Cyclic Zero-Mean Tile Theorem (permanent closure of `DRIFT-12`):**
    zero mean over `Finset.range A` forces exact cancellation over `[L, L + q * A)` for every `L, q`. -/
theorem phaseAnchored_cyclic_zero_mean_tile {A : ℕ} (f : ℕ → ℤ)
    (hper : ∀ x, f (x + A) = f x) (hzero : ∑ r ∈ Finset.range A, f r = 0) (L q : ℕ) :
    ∑ x ∈ Finset.Ico L (L + q * A), f x = 0 := by
  rw [sum_Ico_phaseAnchored_periods f hper L q, hzero, mul_zero]

/-- Exact two-piece phase-anchored decomposition of `[L, U)` into `q = (U - L) / A` full periods
    plus a single residual sliver `[M, U)` of width `U - M < A`. -/
theorem phaseAnchored_two_piece_decomp {A L U : ℕ} (hA : 0 < A) (hLU : L ≤ U) (f : ℕ → ℤ) :
    let q := (U - L) / A; let M := L + q * A
    L ≤ M ∧ M ≤ U ∧ U - M < A ∧
    (∑ x ∈ Finset.Ico L U, f x) = (∑ x ∈ Finset.Ico L M, f x) + ∑ x ∈ Finset.Ico M U, f x := by
  dsimp only
  have hLM : L ≤ L + (U - L) / A * A := Nat.le_add_right L ((U - L) / A * A)
  have hMU_eq : L + (U - L) / A * A + (U - L) % A = U := by
    rw [show L + (U - L) / A * A + (U - L) % A = (A * ((U - L) / A) + (U - L) % A) + L by ring,
      Nat.div_add_mod (U - L) A, Nat.sub_add_cancel hLU]
  have hMU : L + (U - L) / A * A ≤ U := Nat.le.intro hMU_eq
  have hUM_eq : U - (L + (U - L) / A * A) = (U - L) % A :=
    Nat.sub_eq_of_eq_add (hMU_eq.symm.trans (Nat.add_comm _ _))
  have hUM_lt : U - (L + (U - L) / A * A) < A := by rw [hUM_eq]; exact Nat.mod_lt (U - L) hA
  exact ⟨hLM, hMU, hUM_lt, sum_Ico_split f hLM hMU⟩

/-- **Single-Sliver Reduction:** every `A`-periodic zero-mean sum over `[L, U)` reduces identically
    to the single residual sliver `[L + ((U - L) / A) * A, U)`. -/
theorem phaseAnchored_zero_mean_reduces_to_single_sliver {A L U : ℕ}
    (hA : 0 < A) (hLU : L ≤ U) (f : ℕ → ℤ)
    (hper : ∀ x, f (x + A) = f x) (hzero : ∑ r ∈ Finset.range A, f r = 0) :
    (∑ x ∈ Finset.Ico L U, f x) = ∑ x ∈ Finset.Ico (L + ((U - L) / A) * A) U, f x := by
  have hdecomp := phaseAnchored_two_piece_decomp hA hLU f; dsimp only at hdecomp
  rw [hdecomp.2.2.2, phaseAnchored_cyclic_zero_mean_tile f hper hzero L ((U - L) / A), zero_add]

/-- Concrete `DRIFT-12` closure witness on `N = 6,000,001`, `A = 19# = 9,699,690`:
    `12000002 / 9699690 = 1` full phase-anchored tile + single sliver of width `2300312`. -/
theorem phaseAnchored_drift12_witness_6000001 (f : ℕ → ℤ)
    (hper : ∀ x, f (x + 9699690) = f x) (hzero : ∑ r ∈ Finset.range 9699690, f r = 0) :
    9699690 = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 ∧
    12000002 / 9699690 = 1 ∧ 12000002 % 9699690 = 2300312 ∧
    (6000001 + 1) ^ 2 - (6000001 ^ 2 + 1) = 12000002 ∧
    (∑ x ∈ Finset.Ico (6000001 ^ 2 + 1) ((6000001 + 1) ^ 2), f x) =
      ∑ x ∈ Finset.Ico (6000001 ^ 2 + 1 + 9699690) ((6000001 + 1) ^ 2), f x := by
  have hqr := gridBijection_right_inv (A := 9699690) (q := 1) (r := 2300312) (by norm_num) (by norm_num)
  have h12 : 9699690 * 1 + 2300312 = 12000002 := by norm_num
  have hdiv : 12000002 / 9699690 = 1 := (congrArg (· / 9699690) h12.symm).trans hqr.1
  have hmod : 12000002 % 9699690 = 2300312 := (congrArg (· % 9699690) h12.symm).trans hqr.2.1
  have hsub : (6000001 + 1) ^ 2 - (6000001 ^ 2 + 1) = 12000002 := Nat.sub_eq_of_eq_add (by norm_num)
  have hred := phaseAnchored_zero_mean_reduces_to_single_sliver
    (A := 9699690) (L := 6000001 ^ 2 + 1) (U := (6000001 + 1) ^ 2) (by norm_num) (by norm_num) f hper hzero
  rw [hsub, hdiv, Nat.one_mul] at hred
  exact ⟨by norm_num, hdiv, hmod, hsub, hred⟩

-- SECTION 3: SHARPER `nextPrime(C)^2` FLOOR & TAIL 9 ZERO-UNSEEN-BANK SWEET SPOT (`Saito v10` / `W8`)

/-- **Sharp `P^2` Roughness Primality:** every `P`-rough integer `2 ≤ b < P * P` is prime
    (strictly tighter than `(C + 1)^2` whenever `P = nextPrime(C) > C + 1`). -/
theorem rough_lt_sq_is_prime_sharp {P b : ℕ} (_hP : 2 ≤ P) (hb2 : 2 ≤ b) (hlt : b < P * P)
    (hrough : ∀ q : ℕ, Nat.Prime q → q ∣ b → P ≤ q) : Nat.Prime b := by
  by_cases hpr : Nat.Prime b
  · exact hpr
  · exfalso
    have hmf_ge : P ≤ b.minFac := hrough b.minFac (Nat.minFac_prime (by linarith)) (Nat.minFac_dvd b)
    have hmf_sq : b.minFac ^ 2 ≤ b := Nat.minFac_sq_le_self (by linarith) hpr
    rw [sq] at hmf_sq
    exact not_lt_of_ge ((Nat.mul_le_mul hmf_ge hmf_ge).trans hmf_sq) hlt

/-- Prime-gap upgrade: clearing primes `≤ C` with no primes in `(C, P)` resolves `2 ≤ b < P * P`. -/
theorem rough_gap_upgrade_to_nextPrime {C P b : ℕ} (hP : 2 ≤ P) (hb2 : 2 ≤ b) (hlt : b < P * P)
    (hclear : ∀ q : ℕ, Nat.Prime q → q ≤ C → ¬ (q ∣ b))
    (hgap : ∀ q : ℕ, Nat.Prime q → C < q → q < P → False) : Nat.Prime b :=
  rough_lt_sq_is_prime_sharp hP hb2 hlt fun q hq hqdvd =>
    (lt_or_ge q P).elim (fun hltP => (lt_or_ge C q).elim
      (fun hgtC => False.elim (hgap q hq hgtC hltP))
      (fun hleC => False.elim (hclear q hq hleC hqdvd))) id

/-- Concrete `1M` recovery witnesses `nextPrime(C)^2 - (C + 1)^2` at `P ∈ {211, 311, 401}`. -/
theorem nextPrime_sq_recovery_witnesses_1M :
    Nat.Prime 211 ∧ 200 ^ 2 < 211 ^ 2 ∧ 211 ^ 2 - 200 ^ 2 = 4521 ∧
    Nat.Prime 311 ∧ 308 ^ 2 < 311 ^ 2 ∧ 311 ^ 2 - 308 ^ 2 = 1857 ∧
    Nat.Prime 401 ∧ 398 ^ 2 < 401 ^ 2 ∧ 401 ^ 2 - 398 ^ 2 = 2397 :=
  ⟨by norm_num, by norm_num, Nat.sub_eq_of_eq_add (by norm_num),
   by norm_num, by norm_num, Nat.sub_eq_of_eq_add (by norm_num),
   by norm_num, by norm_num, Nat.sub_eq_of_eq_add (by norm_num)⟩

/-- **Tail 9 Zero-Unseen-Bank Sweet Spot (`N / P < W < N^(2/3)`):**
    when `N < P * W` and `W ^ 3 < N ^ 2`, the raw tail is populated AND the bank cofactor ceiling
    `(N ^ 2 + 2 * N) / (W + 1) ^ 2 < P ^ 2`, unconditionally resolving every `P`-rough cofactor as prime. -/
theorem tail9_zero_unseen_sweet_spot {N W P : ℕ}
    (hW : 1 ≤ W) (hP : 2 ≤ P) (hNPW : N < P * W) (hpop : W ^ 3 < N ^ 2) :
    W ^ 3 < N ^ 2 ∧ (N ^ 2 + 2 * N) / (W + 1) ^ 2 < P ^ 2 ∧
    ∀ b : ℕ, 2 ≤ b → b ≤ (N ^ 2 + 2 * N) / (W + 1) ^ 2 →
      (∀ q : ℕ, Nat.Prime q → q ∣ b → P ≤ q) → Nat.Prime b := by
  have hP2pos : 0 < P ^ 2 := pow_pos (lt_of_lt_of_le (by norm_num : 0 < 2) hP) 2
  have hden : 0 < (W + 1) ^ 2 := pow_pos (lt_trans (lt_of_lt_of_le Nat.zero_lt_one hW) (Nat.lt_succ_self W)) 2
  have hsq1 : N ^ 2 + 2 * N < (N + 1) ^ 2 := by
    rw [show (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 by ring]; exact Nat.lt_succ_self _
  have hsq2 : (N + 1) ^ 2 ≤ (P * W) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hNPW) 2
  have hWlt : W ^ 2 < (W + 1) ^ 2 := by
    rw [show (W + 1) ^ 2 = W ^ 2 + 2 * W + 1 by ring]
    exact lt_of_le_of_lt (Nat.le_add_right (W ^ 2) (2 * W)) (Nat.lt_succ_self _)
  have hsq3 : (P * W) ^ 2 < P ^ 2 * (W + 1) ^ 2 := by
    rw [show (P * W) ^ 2 = P ^ 2 * W ^ 2 by ring]; exact Nat.mul_lt_mul_of_pos_left hWlt hP2pos
  have hceil : (N ^ 2 + 2 * N) / (W + 1) ^ 2 < P ^ 2 :=
    (Nat.div_lt_iff_lt_mul hden).mpr (lt_trans (lt_of_lt_of_le hsq1 hsq2) hsq3)
  refine ⟨hpop, hceil, fun b hb2 hb_le hrough => ?_⟩
  have hlt : b < P * P := by have hlt2 : b < P ^ 2 := lt_of_le_of_lt hb_le hceil; rwa [sq] at hlt2
  exact rough_lt_sq_is_prime_sharp hP hb2 hlt hrough

/-- Concrete `N = 6,000,000, W = 13# = 30,030, P = 211` Tail 9 sweet-spot witness (`39917 < 211^2`). -/
theorem tail9_sweet_spot_witness_6M :
    30030 = 2 * 3 * 5 * 7 * 11 * 13 ∧ Nat.Prime 211 ∧ 6000000 < 211 * 30030 ∧
    30030 ^ 3 < 6000000 ^ 2 ∧ (6000000 ^ 2 + 2 * 6000000) / (30030 + 1) ^ 2 = 39917 ∧
    39917 < 211 ^ 2 ∧ (6000000 ^ 2 + 2 * 6000000) / (30030 + 1) ^ 2 < 211 ^ 2 := by
  have hq : (6000000 ^ 2 + 2 * 6000000) / (30030 + 1) ^ 2 = 39917 := by
    rw [show 6000000 ^ 2 + 2 * 6000000 = (30030 + 1) ^ 2 * 39917 + 428019763 by norm_num]
    exact (gridBijection_right_inv (by norm_num : 0 < (30030 + 1) ^ 2)
      (by norm_num : 428019763 < (30030 + 1) ^ 2)).1
  have hsw := tail9_zero_unseen_sweet_spot (N := 6000000) (W := 30030) (P := 211)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, hsw.1, hq, by norm_num, hsw.2.1⟩

-- SECTION 4: FORMAL GUARDRAILS (`LMT-GUARD-15`, NARROW `LMT-GUARD-16`) & MASTER BUNDLE

private def altPeriod2 (x : ℕ) : ℤ := if x % 2 = 0 then 1 else -1

private theorem altPeriod2_periodic (x : ℕ) : altPeriod2 (x + 2) = altPeriod2 x := by
  unfold altPeriod2; rw [show x + 2 = x + 1 * 2 by ring, Nat.add_mul_mod_self_right]

private theorem altPeriod2_one : altPeriod2 1 = -1 := by
  have h1 : 1 % 2 ≠ 0 := by rw [Nat.mod_eq_of_lt (by norm_num : 1 < 2)]; exact Nat.one_ne_zero
  unfold altPeriod2; rw [ite_eq_right h1]

private theorem altPeriod2_zero_mean : ∑ r ∈ Finset.range 2, altPeriod2 r = 0 := by
  rw [← Ico_zero_eq_range, sum_Ico_cons altPeriod2 (by norm_num : 0 < 2),
    show (0 + 1 : ℕ) = 1 by norm_num, sum_Ico_cons altPeriod2 (by norm_num : 1 < 2),
    show (1 + 1 : ℕ) = 2 by norm_num, Ico_self_empty 2, Finset.sum_empty, add_zero]
  have h0 : altPeriod2 0 = 1 := by unfold altPeriod2; rw [ite_eq_left (Nat.zero_mod 2)]
  rw [h0, altPeriod2_one]; ring

/-- **Formal Guardrail `LMT-GUARD-15`:** raw periodic unit cancellation `= 0` holds at arbitrary origin `L`,
    yet is strictly distinct from the prime-cofactor masked sum (which can remain nonzero on a full tile). -/
def LMTGuard15OriginAlignmentAndPhaseMaskDistinction : Prop :=
  (∀ (A L q : ℕ) (f : ℕ → ℤ), (∀ x, f (x + A) = f x) → (∑ r ∈ Finset.range A, f r = 0) →
    ∑ x ∈ Finset.Ico L (L + q * A), f x = 0) ∧
  (∃ (A L q : ℕ) (f : ℕ → ℤ), 0 < A ∧ (∀ x, f (x + A) = f x) ∧ (∑ r ∈ Finset.range A, f r = 0) ∧
    (∑ x ∈ Finset.Ico L (L + q * A), f x = 0) ∧
    (∑ x ∈ Finset.Ico L (L + q * A), f x * (if Nat.Prime x then (1 : ℤ) else 0)) ≠ 0)

/-- Unconditional constructive proof of `LMT-GUARD-15`. -/
theorem lmt_guard_15_originAlignment_and_phaseMask_distinction :
    LMTGuard15OriginAlignmentAndPhaseMaskDistinction := by
  refine ⟨fun _ L q f hper hzero => phaseAnchored_cyclic_zero_mean_tile f hper hzero L q,
    2, 2, 2, altPeriod2, by norm_num, altPeriod2_periodic, altPeriod2_zero_mean,
    phaseAnchored_cyclic_zero_mean_tile altPeriod2 altPeriod2_periodic altPeriod2_zero_mean 2 2, ?_⟩
  let g : ℕ → ℤ := fun x => altPeriod2 x * (if Nat.Prime x then (1 : ℤ) else 0)
  change (∑ x ∈ Finset.Ico 2 (2 + 2 * 2), g x) ≠ 0
  have h2 : altPeriod2 2 = 1 := by unfold altPeriod2; rw [ite_eq_left (Nat.mod_self 2)]
  have h3 : altPeriod2 3 = -1 := by rw [show (3 : ℕ) = 1 + 2 by norm_num, altPeriod2_periodic]; exact altPeriod2_one
  have h4 : altPeriod2 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by norm_num, altPeriod2_periodic]; exact h2
  have h5 : altPeriod2 5 = -1 := by rw [show (5 : ℕ) = 3 + 2 by norm_num, altPeriod2_periodic]; exact h3
  rw [show 2 + 2 * 2 = 6 by norm_num,
    sum_Ico_cons g (by norm_num : 2 < 6), show (2 + 1 : ℕ) = 3 by norm_num,
    sum_Ico_cons g (by norm_num : 3 < 6), show (3 + 1 : ℕ) = 4 by norm_num,
    sum_Ico_cons g (by norm_num : 4 < 6), show (4 + 1 : ℕ) = 5 by norm_num,
    sum_Ico_cons g (by norm_num : 5 < 6), show (5 + 1 : ℕ) = 6 by norm_num,
    Ico_self_empty 6, Finset.sum_empty, add_zero]
  dsimp only [g]
  rw [h2, h3, h4, h5, ite_eq_left (by norm_num : Nat.Prime 2), ite_eq_left (by norm_num : Nat.Prime 3),
    ite_eq_right (by norm_num : ¬ Nat.Prime 4), ite_eq_left (by norm_num : Nat.Prime 5)]
  norm_num

/-- Triangular Geode normalization scale `T_d = d * (d + 1) / 2`. -/
def triangularScale (d : ℕ) : ℕ := d * (d + 1) / 2

private theorem triangularScale_pos {d : ℕ} (hd : 1 ≤ d) : 0 < triangularScale d := by
  unfold triangularScale
  have h2 : 1 * 2 ≤ d * (d + 1) := Nat.mul_le_mul hd (Nat.succ_le_succ hd)
  exact lt_of_lt_of_le Nat.zero_lt_one ((Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr h2)

/-- Open uniform all-shell remainder supply predicate for a fixed-degree odd Triangular Geode. -/
def UniformTriangularGeodeRemainderSupply (N₀ d : ℕ) (K : ℕ → ℕ) (Main Err : ℕ → ℚ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N →
    Main N + Err N ≤ (triangularScale d : ℚ) * (K N : ℚ) ∧
    0 < Main N ∧ -Main N < Err N ∧ Err N < Main N

/-- **Strictly Narrow `LMT-GUARD-16` Open Uniform Remainder Interface (zero overclaim):**
    supplying `UniformTriangularGeodeRemainderSupply` for any `d ≥ 1` implies both
    `(Main N + Err N) / T_d ≤ K N` and `1 ≤ K N` for all `N ≥ N₀`, keeping the supplier open. -/
def LMTGuard16OpenUniformRemainderInterface : Prop :=
  ∀ (N₀ d : ℕ) (K : ℕ → ℕ) (Main Err : ℕ → ℚ),
    1 ≤ d → UniformTriangularGeodeRemainderSupply N₀ d K Main Err →
    ∀ N : ℕ, N₀ ≤ N →
      0 < (Main N + Err N) / (triangularScale d : ℚ) ∧
      (Main N + Err N) / (triangularScale d : ℚ) ≤ (K N : ℚ) ∧ 1 ≤ K N

/-- Unconditional proof of the strictly narrow `LMT-GUARD-16` supplier interface. -/
theorem lmt_guard_16_open_uniform_remainder_interface : LMTGuard16OpenUniformRemainderInterface := by
  intro N₀ d K Main Err hd hsup N hN
  obtain ⟨hdom, _, hErrLo, _⟩ := hsup N hN
  have hTpos : (0 : ℚ) < (triangularScale d : ℚ) := Nat.cast_pos.mpr (triangularScale_pos hd)
  have hdiv_pos : (0 : ℚ) < (Main N + Err N) / (triangularScale d : ℚ) := div_pos (by linarith) hTpos
  have hdiv_le : (Main N + Err N) / (triangularScale d : ℚ) ≤ (K N : ℚ) :=
    (div_le_iff₀ hTpos).mpr (by rw [mul_comm]; exact hdom)
  have hKne0 : K N ≠ 0 := by intro hK0; rw [hK0, Nat.cast_zero] at hdiv_le; linarith
  exact ⟨hdiv_pos, hdiv_le, Nat.pos_of_ne_zero hKne0⟩

/-- Compact `28-M2b2` export bundle (`def`, not `abbrev`) uniting Blocks 1–4. -/
def PhaseAnchoredAndSweetSpotBundle : Prop :=
  (∀ {A d : ℕ}, 0 < A → 0 < d → ∀ x : ℕ,
    A * (x / A) + x % A = d * (x / d) + x % d ∧ x % A < A ∧ x % d < d) ∧
  (∀ {A : ℕ}, 4 ∣ A → ∀ x t : ℕ, (x + t * A) % 4 = x % 4) ∧
  (∀ {A : ℕ}, 2 ≤ A → ¬ Function.Injective (fun x : ℕ => x / A)) ∧
  (∀ {A L U : ℕ}, 0 < A → L ≤ U → ∀ f : ℕ → ℤ,
    (∀ x, f (x + A) = f x) → (∑ r ∈ Finset.range A, f r = 0) →
    (∑ x ∈ Finset.Ico L U, f x) = ∑ x ∈ Finset.Ico (L + ((U - L) / A) * A) U, f x) ∧
  (12000002 / 9699690 = 1 ∧ 12000002 % 9699690 = 2300312) ∧
  (211 ^ 2 - 200 ^ 2 = 4521 ∧ 311 ^ 2 - 308 ^ 2 = 1857 ∧ 401 ^ 2 - 398 ^ 2 = 2397) ∧
  (∀ {N W P : ℕ}, 1 ≤ W → 2 ≤ P → N < P * W → W ^ 3 < N ^ 2 →
    W ^ 3 < N ^ 2 ∧ (N ^ 2 + 2 * N) / (W + 1) ^ 2 < P ^ 2) ∧
  (30030 ^ 3 < 6000000 ^ 2 ∧ (6000000 ^ 2 + 2 * 6000000) / (30030 + 1) ^ 2 = 39917 ∧ 39917 < 211 ^ 2) ∧
  LMTGuard15OriginAlignmentAndPhaseMaskDistinction ∧ LMTGuard16OpenUniformRemainderInterface

/-- Unconditional proof of `PhaseAnchoredAndSweetSpotBundle` (`28-M2b2`). -/
theorem phaseAnchored_and_sweetSpot_bundle : PhaseAnchoredAndSweetSpotBundle := by
  have h12 : 9699690 * 1 + 2300312 = 12000002 := by norm_num
  have hqr := gridBijection_right_inv (A := 9699690) (q := 1) (r := 2300312) (by norm_num) (by norm_num)
  obtain ⟨_, _, hg1, _, _, hg2, _, _, hg3⟩ := nextPrime_sq_recovery_witnesses_1M
  obtain ⟨_, _, _, hpop6, hq6, hlt6, _⟩ := tail9_sweet_spot_witness_6M
  exact ⟨fun hA hd x => let h := waveshear_013_identity hA hd x; ⟨h.1, h.2.1, h.2.2.1⟩,
    fun h4 x t => chiral_mod4_lock_of_four_dvd h4 x t, fun hA => coarse_band_not_injective hA,
    fun hA hLU f hper hzero => phaseAnchored_zero_mean_reduces_to_single_sliver hA hLU f hper hzero,
    ⟨(congrArg (· / 9699690) h12.symm).trans hqr.1, (congrArg (· % 9699690) h12.symm).trans hqr.2.1⟩, ⟨hg1, hg2, hg3⟩,
    fun hW hP hNPW hpop => let h := tail9_zero_unseen_sweet_spot hW hP hNPW hpop; ⟨h.1, h.2.1⟩,
    ⟨hpop6, hq6, hlt6⟩, lmt_guard_15_originAlignment_and_phaseMask_distinction,
    lmt_guard_16_open_uniform_remainder_interface⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseAnchoredCyclicTilesAndTail9SweetSpotBridge
