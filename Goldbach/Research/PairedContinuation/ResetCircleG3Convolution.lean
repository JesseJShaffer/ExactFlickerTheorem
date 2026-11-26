import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
import Goldbach.Research.PairedContinuation.SignedGoldbachEscapeHatch
import Goldbach.Research.PairedContinuation.MixedOwnerRootFold
import Goldbach.Research.PairedContinuation.TwoSourceReplay

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ResetCircleG3Convolution

open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (omcLowerPrimes omcUpperPrimes omcWitnessPA omcCCSet omc_six_cardinality_conservation
   goldbach_through_fact7_sq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SignedGoldbachEscapeHatch
  (unclipped_complete_wave_residue_balance)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MixedOwnerRootFold
  (mixed_credit_from_frames)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwoSourceReplay
  (clearCopies chargedCopies strikes phases first_incidence_balance short_strikes)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-!
# Antigravity Route `A4` — Zero-Unfolding `G3` Slot-Inverted `PA-PA` Convolution,
  Reset-Circle `ℤ/Xℤ` Coupling & Astra `PairedContinuation` Cross-Links

Strictly separated in Antigravity's lane (`A4` synthesis + `A1–A3` hooks; never collapses or
mutates Jesse's protected `J1`/`J2` operational forms). Pure discrete `ℕ`/`ℤ` (`0` `ℝ`/`ℂ`):
1. **Exact Discrete `G3` Derivative Isolation (`A.5` + `A4`):**
   On linear-width `5!`-snapped `PA` arms `[X, 2X)` and `[8X, 9X)` with `E = 10X + c` (`c < X`),
   the slot-matched pairs split disjointly into `E - X = 9X + c` and `E = 10X + c`, and the pure-`ℕ`
   first-moment operator `(M₁ - (E - X)·M₀) / X` isolates `N_E` identically with zero unfolding.
2. **Sharp Uniform `O(1)` Leakage Ceiling (`N_{E-X} ≤ 320` for all `X ≥ 120, c < 1200`):**
   Proves unconditionally in pure `ℕ` that `N_{E-X} ≤ 320` uniformly as `X → ∞` — hence ANY bound
   `g3ZeroMoment X c ≥ 321` immediately forces `N_E ≥ 1` and `HasGoldbachPair (10X + c)`!
3. **Exact Reset-Circle `ℤ/Xℤ` Self-Convolution Coupling (`A.7 §3`):**
   On the Repeating Middle Core `C(H) = 𝒫[H/4, 3H/4)` (`4 ∣ H`, `X = H/2`), proves the exact
   pre-reset/post-reset coupling `(C *_{ℤ/Xℤ} C)(c) = W_C(H/2 + c) + W_C(H + c)` and exact total
   DC mass `∑_{c < X} (C * C)(c) = |C|^2`.
4. **Astra `PairedContinuation` Cross-Links:**
   - Wires `MixedOwnerRootFold.mixed_credit_from_frames` directly into `A.5`'s `omcCCSet` credit!
   - Wires `TwoSourceReplay.first_incidence_balance` + `short_strikes` for short-clip phase caps!
5. **Coset-Anchored `Gate A4` Capstone:** Anchored at `10 · 2,540,160 = (7!)^2 = 25,401,600`.
-/

-- ============================================================================
-- Section 1: `G3` Zero-Unfolding Slot-Inverted `PA-PA` Convolution & Derivative
-- ============================================================================

/-- Lower linear-width `PA` arm `L^{PA} = 𝒫[X, 2X)`. -/
def g3LowerArm (X : ℕ) : Finset ℕ :=
  (Finset.Ico X (2 * X)).filter Nat.Prime

/-- Upper linear-width `PA` arm `U^{PA} = 𝒫[8X, 9X)`. -/
def g3UpperArm (X : ℕ) : Finset ℕ :=
  (Finset.Ico (8 * X) (9 * X)).filter Nat.Prime

/-- Exact `PA-PA` pair set inside `L^{PA} × U^{PA}` hitting target sum `S`. -/
def g3PairsAtSum (X S : ℕ) : Finset (ℕ × ℕ) :=
  (g3LowerArm X ×ˢ g3UpperArm X).filter (fun p => p.1 + p.2 = S)

/-- Unfolding-free slot-matched pair set `(a + b) % X = c % X` (`G3`). -/
def g3SlotMatchPairs (X c : ℕ) : Finset (ℕ × ℕ) :=
  (g3LowerArm X ×ˢ g3UpperArm X).filter (fun p => (p.1 + p.2) % X = c % X)

/-- Zero-order evaluation `P(1) = |Match|` (`N_{E-X} + N_E`). -/
def g3ZeroMoment (X c : ℕ) : ℕ :=
  (g3SlotMatchPairs X c).card

/-- Pure-`ℕ` discrete first-moment evaluation `(z ∂_z P)(1) = ∑_{(a,b) ∈ Match} (a + b)`. -/
def g3FirstMoment (X c : ℕ) : ℕ :=
  ∑ p ∈ g3SlotMatchPairs X c, (p.1 + p.2)

/-- **`G3` Exact Two-Sum Split & Pure-`ℕ` Discrete Derivative Isolation:**
    For any `0 < X` and `c < X` with `E = 10X + c`:
    1. `g3SlotMatchPairs X c` splits disjointly into `g3PairsAtSum X (9X + c)` and `g3PairsAtSum X E`.
    2. `g3ZeroMoment X c = N_{E-X} + N_E`.
    3. `g3FirstMoment X c = (9X + c) · g3ZeroMoment X c + X · N_E`.
    4. `(g3FirstMoment X c - (9X + c) · g3ZeroMoment X c) / X = N_E` (exact zero-unfolding isolation!). -/
theorem g3_discrete_derivative_isolates_NE {X c : ℕ} (hX : 0 < X) (hc : c < X) :
    let E := 10 * X + c
    Disjoint (g3PairsAtSum X (9 * X + c)) (g3PairsAtSum X E) ∧
    g3PairsAtSum X (9 * X + c) ∪ g3PairsAtSum X E = g3SlotMatchPairs X c ∧
    g3ZeroMoment X c = (g3PairsAtSum X (9 * X + c)).card + (g3PairsAtSum X E).card ∧
    g3FirstMoment X c = (9 * X + c) * g3ZeroMoment X c + X * (g3PairsAtSum X E).card ∧
    (g3FirstMoment X c - (9 * X + c) * g3ZeroMoment X c) / X = (g3PairsAtSum X E).card := by
  intro E
  have hdisj : Disjoint (g3PairsAtSum X (9 * X + c)) (g3PairsAtSum X E) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have s1 := (Finset.mem_filter.mp h1).2
    have s2 := (Finset.mem_filter.mp h2).2
    dsimp [E] at s2
    linarith
  have hunion : g3PairsAtSum X (9 * X + c) ∪ g3PairsAtSum X E = g3SlotMatchPairs X c := by
    ext p
    simp only [g3PairsAtSum, g3SlotMatchPairs, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hmem, hsum⟩ | ⟨hmem, hsum⟩)
      · refine ⟨hmem, ?_⟩
        rw [hsum, Nat.add_comm (9 * X) c, Nat.add_mul_mod_self_right]
      · refine ⟨hmem, ?_⟩
        rw [hsum, show E = c + 10 * X by dsimp [E]; ring, Nat.add_mul_mod_self_right]
    · rintro ⟨hmem, hmod⟩
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
      have ha := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
      have hb := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
      have hlo : 9 * X ≤ p.1 + p.2 := by linarith
      have hhi : p.1 + p.2 < 11 * X := by linarith
      have hrem : (p.1 + p.2) % X = c := by rwa [Nat.mod_eq_of_lt hc] at hmod
      have hdiv := Nat.div_add_mod (p.1 + p.2) X
      rw [hrem] at hdiv
      have hq_ge : 9 ≤ (p.1 + p.2) / X := by
        by_contra hlt
        have hle8 : (p.1 + p.2) / X ≤ 8 := by linarith
        have : X * ((p.1 + p.2) / X) ≤ 8 * X := by nlinarith
        linarith
      have hq_le : (p.1 + p.2) / X ≤ 10 := by
        by_contra hgt
        have hge11 : 11 ≤ (p.1 + p.2) / X := by linarith
        have : 11 * X ≤ X * ((p.1 + p.2) / X) := by nlinarith
        linarith
      have hq_cases : (p.1 + p.2) / X = 9 ∨ (p.1 + p.2) / X = 10 := by
        rcases eq_or_lt_of_le hq_ge with h9 | hgt9
        · exact Or.inl h9.symm
        · exact Or.inr (le_antisymm hq_le hgt9)
      rcases hq_cases with h9 | h10
      · left; exact ⟨hmem, by rw [h9] at hdiv; linarith⟩
      · right; exact ⟨hmem, by rw [h10] at hdiv; dsimp [E]; linarith⟩
  have hzero : g3ZeroMoment X c = (g3PairsAtSum X (9 * X + c)).card + (g3PairsAtSum X E).card := by
    unfold g3ZeroMoment
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hfirst : g3FirstMoment X c = (9 * X + c) * g3ZeroMoment X c + X * (g3PairsAtSum X E).card := by
    unfold g3FirstMoment
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ p ∈ g3PairsAtSum X (9 * X + c), (p.1 + p.2) =
        (g3PairsAtSum X (9 * X + c)).card * (9 * X + c) := by
      have : ∀ p ∈ g3PairsAtSum X (9 * X + c), p.1 + p.2 = 9 * X + c :=
        fun p hp => (Finset.mem_filter.mp hp).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hs2 : ∑ p ∈ g3PairsAtSum X E, (p.1 + p.2) =
        (g3PairsAtSum X E).card * E := by
      have : ∀ p ∈ g3PairsAtSum X E, p.1 + p.2 = E :=
        fun p hp => (Finset.mem_filter.mp hp).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    rw [hs1, hs2, hzero]
    dsimp [E]; ring
  have hiso : (g3FirstMoment X c - (9 * X + c) * g3ZeroMoment X c) / X = (g3PairsAtSum X E).card := by
    rw [hfirst, Nat.add_sub_cancel_left, Nat.mul_div_right _ hX]
  exact ⟨hdisj, hunion, hzero, hfirst, hiso⟩

-- ============================================================================
-- Section 2: Sharp Uniform `O(1)` Leakage Ceiling (`N_{E-X} ≤ 320` Forever!)
-- ============================================================================

private theorem prime_gt5_mod30_mem {a : ℕ} (ha_pr : Nat.Prime a) (ha5 : 5 < a) :
    a % 30 ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
  have h2 : a % 2 ≠ 0 := fun h => by
    have hd : 2 ∣ a := Nat.dvd_of_mod_eq_zero h
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ha_pr).mp hd
    linarith
  have h3 : a % 3 ≠ 0 := fun h => by
    have hd : 3 ∣ a := Nat.dvd_of_mod_eq_zero h
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha_pr).mp hd
    linarith
  have h5 : a % 5 ≠ 0 := fun h => by
    have hd : 5 ∣ a := Nat.dvd_of_mod_eq_zero h
    have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) ha_pr).mp hd
    linarith
  have hlt : a % 30 < 30 := Nat.mod_lt a (by norm_num)
  have hm2 : (a % 30) % 2 ≠ 0 := by rw [Nat.mod_mod_of_dvd a (show 2 ∣ 30 from ⟨15, rfl⟩)]; exact h2
  have hm3 : (a % 30) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd a (show 3 ∣ 30 from ⟨10, rfl⟩)]; exact h3
  have hm5 : (a % 30) % 5 ≠ 0 := by rw [Nat.mod_mod_of_dvd a (show 5 ∣ 30 from ⟨6, rfl⟩)]; exact h5
  generalize hr : a % 30 = r at hlt hm2 hm3 hm5
  interval_cases r <;> simp_all

/-- **Sharp Uniform `O(1)` `G3` Leakage Bound (`N_{E-X} ≤ 320` for ALL `X ≥ 120`, `c < 1200`):**
    Because `a ∈ [X, 2X)` and `b ∈ [8X, 9X)` with `a + b = 9X + c` forces `a ∈ [X, X + 1200)`
    (`40` complete periods of `30`, `8` prime-capable Mod-30 residues per period), `N_{E-X}` NEVER
    exceeds `40 · 8 = 320` regardless of how large `X` grows! -/
theorem g3_uniform_leakage_le_320 {X c : ℕ} (hX : 120 ≤ X) (hc : c < 1200) :
    (g3PairsAtSum X (9 * X + c)).card ≤ 320 := by
  let R30 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
  let targetSet : Finset ℕ :=
    R30.biUnion (fun r => (Finset.Ico X (X + 40 * 30)).filter (fun a => a % 30 = r))
  have hinj : (g3PairsAtSum X (9 * X + c)).card ≤ targetSet.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hprod, hsum⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      obtain ⟨ha_ico, ha_pr⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hb_ico, _⟩ := Finset.mem_filter.mp hp2
      have ha_lo : X ≤ p.1 := (Finset.mem_Ico.mp ha_ico).1
      have hb_lo : 8 * X ≤ p.2 := (Finset.mem_Ico.mp hb_ico).1
      have ha_hi : p.1 < X + 40 * 30 := by linarith
      have ha5 : 5 < p.1 := by linarith
      have hmod_mem : p.1 % 30 ∈ R30 := prime_gt5_mod30_mem ha_pr ha5
      exact Finset.mem_biUnion.mpr ⟨p.1 % 30, hmod_mem,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha_lo, ha_hi⟩, rfl⟩⟩
    · intro p hp q hq heq
      have sp := (Finset.mem_filter.mp hp).2
      have sq := (Finset.mem_filter.mp hq).2
      exact Prod.ext heq (by linarith)
  have hcard_target : targetSet.card ≤ 320 := by
    calc targetSet.card
        ≤ ∑ r ∈ R30, ((Finset.Ico X (X + 40 * 30)).filter (fun a => a % 30 = r)).card :=
          Finset.card_biUnion_le
      _ = ∑ _r ∈ R30, 40 := by
          apply Finset.sum_congr rfl
          intro r hr
          have hr30 : r < 30 := by
            simp only [R30, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
          exact unclipped_complete_wave_residue_balance (by norm_num : 0 < 30) hr30
      _ = R30.card * 40 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 320 := by norm_num [R30]
  exact le_trans hinj hcard_target

/-- **Refined `A4` Constant-Threshold Corollary:**
    For ALL `X ≥ 120`, `c < 1200`, `c < X`, beating the fixed constant `320` in the zero-unfolding
    slot count `g3ZeroMoment X c` IMMEDIATELY forces `N_{10X+c} ≥ 1` and `HasGoldbachPair (10X + c)`! -/
theorem goldbach_of_g3ZeroMoment_gt_320 {X c : ℕ}
    (hX : 120 ≤ X) (hc_X : c < X) (hc_1200 : c < 1200)
    (hgt : 320 < g3ZeroMoment X c) :
    HasGoldbachPair (10 * X + c) := by
  have hsplit := g3_discrete_derivative_isolates_NE (by linarith : 0 < X) hc_X
  have hleak := g3_uniform_leakage_le_320 hX hc_1200
  have hpos : 0 < (g3PairsAtSum X (10 * X + c)).card := by linarith [hsplit.2.2.1]
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
  obtain ⟨hprod, hsum⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
  obtain ⟨ha_ico, ha_pr⟩ := Finset.mem_filter.mp ha
  obtain ⟨_, hb_pr⟩ := Finset.mem_filter.mp hb
  have ha_lo : X ≤ a := (Finset.mem_Ico.mp ha_ico).1
  have ha_hi : a < 2 * X := (Finset.mem_Ico.mp ha_ico).2
  have haM : a ≤ (10 * X + c) / 2 := by
    have : 2 * (2 * X) ≤ 10 * X + c := by linarith
    have hdiv : 2 * X ≤ (10 * X + c) / 2 := by
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
    linarith
  have hsub : (10 * X + c) - a = b := Nat.sub_eq_of_eq_add (by linarith)
  exact ⟨a, by linarith, haM, ha_pr, hsub.symm ▸ hb_pr⟩

-- ============================================================================
-- Section 3: Exact Reset-Circle `ℤ/Xℤ` Core Self-Convolution Coupling (`A.7 §3`)
-- ============================================================================

/-- Persistent Repeating Middle Core `C(H) = 𝒫[H/4, 3H/4)` (`A.7`). -/
def repeatingCore (H : ℕ) : Finset ℕ :=
  (Finset.Ico (H / 4) (3 * H / 4)).filter Nat.Prime

/-- Exact core pair count at sum `S`. -/
def coreTargetPairs (H S : ℕ) : ℕ :=
  ((repeatingCore H ×ˢ repeatingCore H).filter (fun p => p.1 + p.2 = S)).card

/-- Reset-circle self-convolution `(C *_{ℤ/Xℤ} C)(c)` with `X = H / 2`. -/
def coreCircConv (H c : ℕ) : ℕ :=
  ((repeatingCore H ×ˢ repeatingCore H).filter (fun p => (p.1 + p.2) % (H / 2) = c % (H / 2))).card

/-- **`A.7 §3` Exact Reset-Circle Coupling (`(C *_{ℤ/Xℤ} C)(c) = W_C(H/2 + c) + W_C(H + c)`):**
    Couples every pre-reset target `H/2 + c` directly to its post-reset twin `H + c` on `ℤ/Xℤ`,
    and sums across `c ∈ [0, H/2)` identically to the exact DC total `|C(H)|^2`. -/
theorem reset_circle_self_convolution_coupling {H c : ℕ}
    (h4H : 4 ∣ H) (hH : 0 < H) (hc : c < H / 2) :
    coreCircConv H c = coreTargetPairs H (H / 2 + c) + coreTargetPairs H (H + c) ∧
    (∑ r ∈ Finset.range (H / 2), coreCircConv H r) = (repeatingCore H).card * (repeatingCore H).card := by
  rcases h4H with ⟨h, rfl⟩
  have hh_pos : 0 < h := by linarith
  have hX_eq : 4 * h / 2 = 2 * h := by
    have : 4 * h = 2 * (2 * h) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  have hlo_eq : 4 * h / 4 = h := Nat.mul_div_right h (by norm_num)
  have hhi_eq : 3 * (4 * h) / 4 = 3 * h := by
    have : 3 * (4 * h) = 4 * (3 * h) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  have hX_pos : 0 < 2 * h := by linarith
  have hc' : c < 2 * h := by rwa [hX_eq] at hc
  let Aset := (repeatingCore (4 * h) ×ˢ repeatingCore (4 * h)).filter (fun p => p.1 + p.2 = 2 * h + c)
  let Bset := (repeatingCore (4 * h) ×ˢ repeatingCore (4 * h)).filter (fun p => p.1 + p.2 = 4 * h + c)
  have hdisj : Disjoint Aset Bset := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have s1 := (Finset.mem_filter.mp h1).2
    have s2 := (Finset.mem_filter.mp h2).2
    linarith
  have hunion : Aset ∪ Bset =
      (repeatingCore (4 * h) ×ˢ repeatingCore (4 * h)).filter
        (fun p => (p.1 + p.2) % (2 * h) = c % (2 * h)) := by
    ext p
    simp only [Aset, Bset, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hmem, hsum⟩ | ⟨hmem, hsum⟩)
      · refine ⟨hmem, ?_⟩
        rw [hsum, Nat.add_comm (2 * h) c, Nat.add_mod_right]
      · refine ⟨hmem, ?_⟩
        rw [hsum, show 4 * h + c = c + 2 * (2 * h) by ring, Nat.add_mul_mod_self_right]
    · rintro ⟨hmem, hmod⟩
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
      have ha := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
      have hb := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
      rw [hlo_eq, hhi_eq] at ha hb
      have hlo : 2 * h ≤ p.1 + p.2 := by linarith
      have hhi : p.1 + p.2 < 6 * h := by linarith
      have hrem : (p.1 + p.2) % (2 * h) = c := by rwa [Nat.mod_eq_of_lt hc'] at hmod
      have hdiv := Nat.div_add_mod (p.1 + p.2) (2 * h)
      rw [hrem] at hdiv
      have hq_ge : 1 ≤ (p.1 + p.2) / (2 * h) := by
        by_contra hlt
        have hq0 : (p.1 + p.2) / (2 * h) = 0 := by lia
        rw [hq0, mul_zero, zero_add] at hdiv
        linarith
      have hq_le : (p.1 + p.2) / (2 * h) ≤ 2 := by
        by_contra hgt
        have hq3 : 3 ≤ (p.1 + p.2) / (2 * h) := by linarith
        have : 6 * h ≤ (2 * h) * ((p.1 + p.2) / (2 * h)) := by nlinarith
        linarith
      rcases eq_or_lt_of_le hq_ge with h1 | hgt1
      · left; exact ⟨hmem, by rw [← h1] at hdiv; linarith⟩
      · right
        have h2 : (p.1 + p.2) / (2 * h) = 2 := le_antisymm hq_le hgt1
        exact ⟨hmem, by rw [h2] at hdiv; linarith⟩
  have hcouple : coreCircConv (4 * h) c =
      coreTargetPairs (4 * h) (4 * h / 2 + c) + coreTargetPairs (4 * h) (4 * h + c) := by
    unfold coreCircConv coreTargetPairs
    rw [hX_eq, ← hunion, Finset.card_union_of_disjoint hdisj]
  have htot : (∑ r ∈ Finset.range (4 * h / 2), coreCircConv (4 * h) r) =
      (repeatingCore (4 * h)).card * (repeatingCore (4 * h)).card := by
    unfold coreCircConv
    rw [hX_eq]
    have hcongr : ∑ r ∈ Finset.range (2 * h),
        ((repeatingCore (4 * h) ×ˢ repeatingCore (4 * h)).filter
          (fun p => (p.1 + p.2) % (2 * h) = r % (2 * h))).card =
        ∑ r ∈ Finset.range (2 * h),
        ((repeatingCore (4 * h) ×ˢ repeatingCore (4 * h)).filter
          (fun p => (p.1 + p.2) % (2 * h) = r)).card := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    rw [hcongr, ← Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => (p.1 + p.2) % (2 * h))
      (s := repeatingCore (4 * h) ×ˢ repeatingCore (4 * h)) (t := Finset.range (2 * h))
      (fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ hX_pos)),
      Finset.card_product]
  exact ⟨hcouple, htot⟩

-- ============================================================================
-- Section 4: Astra `PairedContinuation` Cross-Links (`|CC|` Credit & Short Replay)
-- ============================================================================

/-- **Astra Cross-Link #1 (`MixedOwnerRootFold` → `A.5` `|CC|` Credit):**
    Crossing two smaller-frame FTDM winners `(2m, 2n)` directly supplies a certified double-composite
    element inside `omcCCSet (2 * M) W_win`, raising `A.5`'s `|CC|` term constructively. -/
theorem omc_cc_credit_from_mixed_owner_frames {A m n u v M : ℕ} (hA : 0 < A)
    (hu : u ≤ m) (hv : v ≤ n)
    (first : m - u ∈ frameWinners A (2 * m))
    (second : n - v ∈ frameWinners A (2 * n))
    (ordered : m + u ≤ n - v)
    (target : m * n = M + u * v) (W_win : Finset ℕ)
    (row : min ((m - u) * (n + v)) ((m + u) * (n - v)) ∈ W_win)
    (off : (m - u) * (n + v) ≠ (m + u) * (n - v)) :
    min ((m - u) * (n + v)) ((m + u) * (n - v)) ∈ omcCCSet (2 * M) W_win := by
  have hmix := mixed_credit_from_frames hA hu hv first second ordered target W_win row off
  have hmem := hmix.2.2.2
  simp only [Finset.mem_filter] at hmem
  exact Finset.mem_filter.mpr ⟨hmem.1, hmem.2.2.1, hmem.2.2.2⟩

/-- **Astra Cross-Link #2 (`TwoSourceReplay` Short-Clip First-Incidence Cap):**
    Combines `TwoSourceReplay.first_incidence_balance` and `short_strikes` on a replay clip of
    length `N` with incoming primes `p ≥ N` coprime to `W`. -/
theorem short_clip_first_incidence_and_phase_cap {E x W N : ℕ} (P : Finset ℕ)
    (hcop : ∀ p ∈ P, W.Coprime p ∧ N ≤ p) :
    let prior := fun p => P.filter (fun r => r < p)
    (clearCopies E x W N P).card + P.sum (fun p => (chargedCopies E x W N prior p).card) = N ∧
    ∀ p ∈ P, (chargedCopies E x W N prior p).card ≤ (phases E p).card := by
  intro prior
  refine ⟨first_incidence_balance E x W N P, ?_⟩
  intro p hp
  have hsub : chargedCopies E x W N prior p ⊆ strikes E x W N p := Finset.sdiff_subset
  exact le_trans (Finset.card_le_card hsub) (short_strikes (hcop p hp).1 (hcop p hp).2)

-- ============================================================================
-- Section 5: Antigravity's `Gate A4` & Coset-Anchored Capstone (`(7!)^2`)
-- ============================================================================

/-- **Antigravity's `Gate A4` (Anchored at `X₀ = 2,540,160`, so `10 · X₀ = (7!)^2 = 25,401,600`):**
    Uniform non-vanishing of `G3`'s isolated `PA-PA` convolution across every even shift `c < 1200`. -/
def GateA4_G3NonVanishing (X₀ : ℕ) : Prop :=
  ∀ X c : ℕ, X₀ ≤ X → 120 ∣ X → c < 1200 → 2 ∣ c → 1 ≤ (g3PairsAtSum X (10 * X + c)).card

/-- **Antigravity's Refined `Gate A4'` (Zero-Unfolding Slot-Count Floor `> 320`):**
    Because `N_{E-X} ≤ 320` uniformly forever, proving `320 < g3ZeroMoment X c` automatically
    implies `GateA4_G3NonVanishing X₀` (for any `X₀ ≥ 1200`). -/
def GateA4_ZeroMomentExceeds320 (X₀ : ℕ) : Prop :=
  ∀ X c : ℕ, X₀ ≤ X → 120 ∣ X → c < 1200 → 2 ∣ c → 320 < g3ZeroMoment X c

theorem gateA4_of_zeroMomentExceeds320 {X₀ : ℕ} (hX₀ : 1200 ≤ X₀)
    (hZ : GateA4_ZeroMomentExceeds320 X₀) :
    GateA4_G3NonVanishing X₀ := by
  intro X c hX h120 hc h2c
  have hsplit := g3_discrete_derivative_isolates_NE (by linarith : 0 < X) (by linarith : c < X)
  have hleak := g3_uniform_leakage_le_320 (by linarith : 120 ≤ X) hc
  have hgt := hZ X c hX h120 hc h2c
  linarith [hsplit.2.2.1]

/-- **Antigravity Route `A4` Capstone (Anchored at Exact Factorial Coset `(7!)^2 = 25,401,600`):**
    Since `25,401,600 = 10 · 2,540,160` with `120 ∣ 2,540,160`, `GateA4_G3NonVanishing 2540160`
    discharges Binary Goldbach for EVERY even `E ≥ 4`! -/
theorem binary_goldbach_of_gateA4_above_fact7_sq
    (h_gate : GateA4_G3NonVanishing 2540160) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E := by
  intro E h4 hEven
  rcases lt_or_ge E ((factorialExec 7) ^ 2) with hlt | hge
  · exact goldbach_through_fact7_sq E h4 hlt hEven
  · have hF7 : (factorialExec 7) ^ 2 = 25401600 := by norm_num [factorialExec]
    rw [hF7] at hge
    let q := E / 1200
    let X := 120 * q
    let c := E % 1200
    have hE_eq : 10 * X + c = E := by
      have hdiv := Nat.div_add_mod E 1200
      dsimp [X, q, c]
      linarith
    have hq_ge : 21168 ≤ q := by
      dsimp [q]
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 1200)).mpr (by linarith)
    have hX_ge : 2540160 ≤ X := by dsimp [X]; linarith
    have h120 : 120 ∣ X := ⟨q, rfl⟩
    have hc_lt : c < 1200 := Nat.mod_lt E (by norm_num)
    have h2c : 2 ∣ c := by
      have h2E : 2 ∣ 10 * X + c := hE_eq.symm ▸ hEven
      have h2X : 2 ∣ 10 * X := ⟨5 * X, by ring⟩
      exact (Nat.dvd_add_right h2X).mp h2E
    have hpos := h_gate X c hX_ge h120 hc_lt h2c
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
    obtain ⟨hprod, hsum⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
    obtain ⟨ha_ico, ha_pr⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hb_pr⟩ := Finset.mem_filter.mp hb
    have ha_lo : X ≤ a := (Finset.mem_Ico.mp ha_ico).1
    have ha_hi : a < 2 * X := (Finset.mem_Ico.mp ha_ico).2
    have haM : a ≤ E / 2 := by
      have : 2 * (2 * X) ≤ E := by linarith
      have hdiv : 2 * X ≤ E / 2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
      linarith
    have hsub : E - a = b := Nat.sub_eq_of_eq_add (by linarith)
    exact ⟨a, by linarith, haM, ha_pr, hsub.symm ▸ hb_pr⟩

#print axioms g3_discrete_derivative_isolates_NE
#print axioms g3_uniform_leakage_le_320
#print axioms goldbach_of_g3ZeroMoment_gt_320
#print axioms reset_circle_self_convolution_coupling
#print axioms omc_cc_credit_from_mixed_owner_frames
#print axioms short_clip_first_incidence_and_phase_cap
#print axioms gateA4_of_zeroMomentExceeds320
#print axioms binary_goldbach_of_gateA4_above_fact7_sq

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ResetCircleG3Convolution
