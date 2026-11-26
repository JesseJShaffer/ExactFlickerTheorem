module

public import ExactSpecies.FourRailPrimeSpecies
public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
public import FlickerWaveform.Evolution.LucasLimiters
public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
public import TwinPrimes.TwinWaveFunctions
public import TwinPrimes.TwinMod24ParityExclusion
public import LegendreClosure.Gate1WPhaseTemplates

set_option autoImplicit false

namespace ExactFlickerTheorem.LegendreClosure.TwinLaneBlockageAndDualGears

open ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies
open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.LegendreClosure.Gate1WPhaseTemplates

@[expose] public section

-- ============================================================================
-- SECTION 1: CORE DEFINITIONS (ZERO `ite`, PURE `ℕ`, DUAL FIBONACCI GEARS)
-- ============================================================================

/-- Pure `natMin` coprime-to-6 prefix count (zero `ite`, `LEG-GUARD-06`). -/
def coprime6Prefix (n : ℕ) : ℕ :=
  2 * (n / 6) + natMin 1 (n % 6) + natMin 1 (n % 6 - 4)

/-- Exact blocked Mod-6 twin-lane slots strictly inside `(p₁, p₂)`. -/
def blockedMod6Lanes (p₁ p₂ : ℕ) : ℕ :=
  coprime6Prefix (p₂ - 1) - coprime6Prefix p₁

/-- Native pair-step Fibonacci generator `(F_n, F_{n+1})`. -/
def fibPair : ℕ → ℕ × ℕ
  | 0     => (0, 1)
  | n + 1 => let p := fibPair n; (p.2, p.1 + p.2)

/-- Fibonacci sequence `fib 0 = 0, fib 1 = 1, fib (n + 2) = fib n + fib (n + 1)`. -/
def fib (n : ℕ) : ℕ := (fibPair n).1

/-- Lucas sequence `lucas 0 = 2`, `lucas (n + 1) = fib n + fib (n + 2)`. -/
def lucas : ℕ → ℕ
  | 0     => 2
  | n + 1 => fib n + fib (n + 2)

/-- Coordinate-disjoint Dual Fibonacci Gears: Gear 1 active on `n ≥ 2`, Gear 2 active on `n ≥ 3`. -/
def gear1Tooth (p₀ Δ n : ℕ) : ℕ := p₀ + Δ * fib n
def gear2Tooth (p₀ Δ n : ℕ) : ℕ := p₀ + Δ * (fib n * fib n)

/-- Squarorial (`#037`) & `P_{n+1}`-locked Squarorial (`#048`) timing steps. -/
def sqStep (x t W : ℕ) : ℕ := x + t * (W * W)
def pn1SqStep (x t q W : ℕ) : ℕ := x + t * (q * (W * W))

-- ============================================================================
-- SECTION 2: MOD-6 TWIN-LANE & MOD-12 FOUR-RAIL BLOCKAGE (`#127.1`–`#127.4`)
-- ============================================================================

/-- **`#127.1` (Twin-Pair Distinct Owner Exclusion):**
    No odd `q ≥ 3` can divide both `TwinMinus k = 6k - 1` and `TwinPlus k = 6k + 1`. -/
theorem twin_pair_distinct_owner {k q : ℕ} (hk : 1 ≤ k) (hq3 : 3 ≤ q) (_hq_odd : q % 2 = 1) :
    ¬ (q ∣ TwinMinus k ∧ q ∣ TwinPlus k) := by
  rintro ⟨hm, hp⟩
  have hdiff : TwinPlus k - TwinMinus k = 2 := by
    unfold TwinPlus TwinMinus
    have h1 : 1 ≤ 6 * k := by linarith
    have hsub := Nat.sub_add_cancel h1
    apply Nat.sub_eq_of_eq_add; linarith
  have hq2 : q ∣ 2 := by rw [← hdiff]; exact Nat.dvd_sub hp hm
  have hle := Nat.le_of_dvd (by norm_num) hq2
  linarith

private theorem coprime6_iff_mod6 (m : ℕ) :
    Nat.Coprime m 6 ↔ m % 6 = 1 ∨ m % 6 = 5 := by
  have hdm := Nat.div_add_mod m 6
  have hlt : m % 6 < 6 := Nat.mod_lt m (by norm_num)
  set r := m % 6
  have hmod_cop : Nat.Coprime m 6 ↔ Nat.Coprime r 6 := by
    have : Nat.Coprime (r + (m / 6) * 6) 6 ↔ Nat.Coprime r 6 := by
      rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm, Nat.gcd_comm r, mul_comm (m / 6) 6,
        Nat.gcd_add_mul_left_right]
    rw [← this, show r + m / 6 * 6 = m by linarith]
  rw [hmod_cop]
  rcases r with _ | _ | _ | _ | _ | _ | r'
  · simp [Nat.Coprime]
  · simp [Nat.Coprime]
  · simp [Nat.Coprime]
  · simp [Nat.Coprime]
  · simp [Nat.Coprime]
  · simp [Nat.Coprime]
  · linarith

/-- **`#127.2a` (Exact Step Recurrence of `coprime6Prefix`):** -/
theorem coprime6Prefix_step (n : ℕ) :
    coprime6Prefix (n + 1) = coprime6Prefix n + (if Nat.Coprime (n + 1) 6 then 1 else 0) := by
  have hdm := Nat.div_add_mod n 6
  have hlt : n % 6 < 6 := Nat.mod_lt n (by norm_num)
  set q := n / 6
  set r := n % 6
  rcases r with _ | _ | _ | _ | _ | _ | r'
  · have hn : n = 6 * q := by linarith
    have hn1 : n + 1 = 6 * q + 1 := by linarith
    have hcop : Nat.Coprime (n + 1) 6 := (coprime6_iff_mod6 _).mpr (Or.inl (by rw [hn1, Nat.mul_add_mod]))
    split_ifs
    rw [hn1, hn]; simp only [coprime6Prefix, natMin]
    rw [Nat.mul_div_right q (by norm_num), Nat.mul_mod_right,
      Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
    norm_num
  · have hn : n = 6 * q + 1 := by linarith
    have hn1 : n + 1 = 6 * q + 2 := by linarith
    have hnc : ¬ Nat.Coprime (n + 1) 6 := fun h => by
      rcases (coprime6_iff_mod6 _).mp h with h' | h' <;> (rw [hn1, Nat.mul_add_mod] at h'; norm_num at h')
    split_ifs
    rw [add_zero, hn1, hn]; simp only [coprime6Prefix, natMin]
    rw [Nat.mul_add_div (by norm_num), Nat.mul_add_div (by norm_num),
      Nat.mul_add_mod, Nat.mul_add_mod]
  · have hn : n = 6 * q + 2 := by linarith
    have hn1 : n + 1 = 6 * q + 3 := by linarith
    have hnc : ¬ Nat.Coprime (n + 1) 6 := fun h => by
      rcases (coprime6_iff_mod6 _).mp h with h' | h' <;> (rw [hn1, Nat.mul_add_mod] at h'; norm_num at h')
    split_ifs
    rw [add_zero, hn1, hn]; simp only [coprime6Prefix, natMin]
    rw [Nat.mul_add_div (by norm_num), Nat.mul_add_div (by norm_num),
      Nat.mul_add_mod, Nat.mul_add_mod]
  · have hn : n = 6 * q + 3 := by linarith
    have hn1 : n + 1 = 6 * q + 4 := by linarith
    have hnc : ¬ Nat.Coprime (n + 1) 6 := fun h => by
      rcases (coprime6_iff_mod6 _).mp h with h' | h' <;> (rw [hn1, Nat.mul_add_mod] at h'; norm_num at h')
    split_ifs
    rw [add_zero, hn1, hn]; simp only [coprime6Prefix, natMin]
    rw [Nat.mul_add_div (by norm_num), Nat.mul_add_div (by norm_num),
      Nat.mul_add_mod, Nat.mul_add_mod]
  · have hn : n = 6 * q + 4 := by linarith
    have hn1 : n + 1 = 6 * q + 5 := by linarith
    have hcop : Nat.Coprime (n + 1) 6 := (coprime6_iff_mod6 _).mpr (Or.inr (by rw [hn1, Nat.mul_add_mod]))
    split_ifs
    rw [hn1, hn]; simp only [coprime6Prefix, natMin]
    rw [Nat.mul_add_div (by norm_num), Nat.mul_add_div (by norm_num),
      Nat.mul_add_mod, Nat.mul_add_mod]
  · have hn : n = 6 * q + 5 := by linarith
    have hn1 : n + 1 = 6 * (q + 1) := by linarith
    have hnc : ¬ Nat.Coprime (n + 1) 6 := fun h => by
      rcases (coprime6_iff_mod6 _).mp h with h' | h' <;> (rw [hn1, Nat.mul_mod_right] at h'; norm_num at h')
    split_ifs
    rw [add_zero, hn1, hn]; simp only [coprime6Prefix, natMin]
    rw [Nat.mul_div_right (q + 1) (by norm_num), Nat.mul_mod_right,
      Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
    norm_num; ring
  · linarith

private theorem coprime6Prefix_eq_card_Icc (n : ℕ) :
    coprime6Prefix n = ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).card := by
  induction n with
  | zero => simp [coprime6Prefix, natMin]
  | succ k ih =>
    rw [coprime6Prefix_step, ih]
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, Nat.lt_succ_iff.mp hlt⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.succ_pos k, le_rfl⟩
        · exact ⟨h1, by linarith⟩
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.filter_insert]
    split_ifs with hc
    · rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
    · rw [add_zero]

/-- **`#127.2b` (Exact Bridge `blockedMod6Lanes = wOpenInteriorCount 6`):** -/
theorem blockedMod6Lanes_eq_wOpenInteriorCount_6 {p₁ p₂ : ℕ} (h12 : p₁ < p₂) :
    blockedMod6Lanes p₁ p₂ = wOpenInteriorCount 6 p₁ (p₂ - p₁) := by
  unfold blockedMod6Lanes wOpenInteriorCount
  rw [coprime6Prefix_eq_card_Icc, coprime6Prefix_eq_card_Icc, Nat.add_sub_of_le h12.le]
  have hsplit : Finset.Icc 1 (p₂ - 1) = Finset.Icc 1 p₁ ∪ Finset.Ioo p₁ p₂ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioo]
    have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ p₂)
    constructor
    · intro ⟨h1, h2⟩
      by_cases hle : m ≤ p₁
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨Nat.lt_of_not_ge hle, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Finset.Icc 1 p₁) (Finset.Ioo p₁ p₂) := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioo] at h1 h2; linarith
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    Nat.add_sub_cancel_left]

/-- **`#127.3` (Exact Mod-6 Twin-Lane Blockage Law `3 * B_6 + {3, 2, 4} = g`):** -/
theorem blockedMod6Lanes_exact_by_mod6 {p₁ p₂ : ℕ} (hp₁ : 5 ≤ p₁) (h12 : p₁ < p₂)
    (hc1 : Nat.Coprime p₁ 6) (hc2 : Nat.Coprime p₂ 6) :
    let g := p₂ - p₁
    (g % 6 = 0 → 3 * blockedMod6Lanes p₁ p₂ + 3 = g) ∧
    (g % 6 = 2 → p₁ % 6 = 5 ∧ p₂ % 6 = 1 ∧ 3 * blockedMod6Lanes p₁ p₂ + 2 = g) ∧
    (g % 6 = 4 → p₁ % 6 = 1 ∧ p₂ % 6 = 5 ∧ 3 * blockedMod6Lanes p₁ p₂ + 4 = g) := by
  dsimp only
  set q₁ := p₁ / 6
  set q₂ := p₂ / 6
  have hdm1 : 6 * q₁ + p₁ % 6 = p₁ := Nat.div_add_mod p₁ 6
  have hdm2 : 6 * q₂ + p₂ % 6 = p₂ := Nat.div_add_mod p₂ 6
  have hp1_15 := (coprime6_iff_mod6 p₁).mp hc1
  have hp2_15 := (coprime6_iff_mod6 p₂).mp hc2
  have hB_calc : ∀ a b : ℕ, a ≤ b → coprime6Prefix b - coprime6Prefix a + coprime6Prefix a = coprime6Prefix b :=
    fun a b hab => by
      have hmono : coprime6Prefix a ≤ coprime6Prefix b := by
        rw [coprime6Prefix_eq_card_Icc, coprime6Prefix_eq_card_Icc]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab))
      exact Nat.sub_add_cancel hmono
  have h_sub_g : p₂ - p₁ + p₁ = p₂ := Nat.sub_add_cancel h12.le
  have hp2_sub : p₂ - 1 + 1 = p₂ := Nat.sub_add_cancel (by linarith)
  rcases hp1_15 with h1 | h1 <;> rcases hp2_15 with h2 | h2
  · have hq_lt : q₁ < q₂ := by linarith
    have hg : p₂ - p₁ = 6 * (q₂ - q₁) := by have := Nat.sub_add_cancel hq_lt.le; linarith
    have hg_mod : (p₂ - p₁) % 6 = 0 := by rw [hg, Nat.mul_mod_right]
    have hc_p1 : coprime6Prefix p₁ = 2 * q₁ + 1 := by
      unfold coprime6Prefix natMin; rw [h1]
    have hc_p2 : coprime6Prefix (p₂ - 1) = 2 * q₂ := by
      have hp2m : p₂ - 1 = 6 * q₂ := by linarith
      rw [hp2m]; unfold coprime6Prefix natMin
      rw [Nat.mul_div_right q₂ (by norm_num), Nat.mul_mod_right]; norm_num
    have hB : blockedMod6Lanes p₁ p₂ = 2 * q₂ - (2 * q₁ + 1) := by
      unfold blockedMod6Lanes; rw [hc_p1, hc_p2]
    have hBsub := Nat.sub_add_cancel (by linarith : 2 * q₁ + 1 ≤ 2 * q₂)
    refine ⟨fun _ => by linarith, fun h => by rw [hg_mod] at h; norm_num at h,
      fun h => by rw [hg_mod] at h; norm_num at h⟩
  · have hq_le : q₁ ≤ q₂ := by linarith
    have hg : p₂ - p₁ = 6 * (q₂ - q₁) + 4 := by have := Nat.sub_add_cancel hq_le; linarith
    have hg_mod : (p₂ - p₁) % 6 = 4 := by rw [hg, Nat.mul_add_mod]
    have hc_p1 : coprime6Prefix p₁ = 2 * q₁ + 1 := by
      unfold coprime6Prefix natMin; rw [h1]
    have hc_p2 : coprime6Prefix (p₂ - 1) = 2 * q₂ + 1 := by
      have hp2m : p₂ - 1 = 6 * q₂ + 4 := by linarith
      rw [hp2m]; unfold coprime6Prefix natMin
      rw [Nat.mul_add_div (by norm_num), Nat.mul_add_mod]; norm_num
    have hB : blockedMod6Lanes p₁ p₂ = 2 * (q₂ - q₁) := by
      unfold blockedMod6Lanes; rw [hc_p1, hc_p2]
      have := Nat.sub_add_cancel hq_le
      have := Nat.sub_add_cancel (by linarith : 2 * q₁ + 1 ≤ 2 * q₂ + 1)
      linarith
    refine ⟨fun h => by rw [hg_mod] at h; norm_num at h,
      fun h => by rw [hg_mod] at h; norm_num at h,
      fun _ => ⟨h1, h2, by linarith⟩⟩
  · have hq_lt : q₁ < q₂ := by linarith
    have hg : p₂ - p₁ = 6 * (q₂ - q₁ - 1) + 2 := by
      have a1 := Nat.sub_add_cancel hq_lt.le
      have a2 := Nat.sub_add_cancel (by linarith : 1 ≤ q₂ - q₁)
      linarith
    have hg_mod : (p₂ - p₁) % 6 = 2 := by rw [hg, Nat.mul_add_mod]
    have hc_p1 : coprime6Prefix p₁ = 2 * q₁ + 2 := by
      unfold coprime6Prefix natMin; rw [h1]
    have hc_p2 : coprime6Prefix (p₂ - 1) = 2 * q₂ := by
      have hp2m : p₂ - 1 = 6 * q₂ := by linarith
      rw [hp2m]; unfold coprime6Prefix natMin
      rw [Nat.mul_div_right q₂ (by norm_num), Nat.mul_mod_right]; norm_num
    have hB : blockedMod6Lanes p₁ p₂ = 2 * (q₂ - q₁ - 1) := by
      unfold blockedMod6Lanes; rw [hc_p1, hc_p2]
      have a1 := Nat.sub_add_cancel hq_lt.le
      have a2 := Nat.sub_add_cancel (by linarith : 1 ≤ q₂ - q₁)
      have a3 := Nat.sub_add_cancel (by linarith : 2 * q₁ + 2 ≤ 2 * q₂)
      linarith
    refine ⟨fun h => by rw [hg_mod] at h; norm_num at h,
      fun _ => ⟨h1, h2, by linarith⟩,
      fun h => by rw [hg_mod] at h; norm_num at h⟩
  · have hq_lt : q₁ < q₂ := by linarith
    have hg : p₂ - p₁ = 6 * (q₂ - q₁) := by have := Nat.sub_add_cancel hq_lt.le; linarith
    have hg_mod : (p₂ - p₁) % 6 = 0 := by rw [hg, Nat.mul_mod_right]
    have hc_p1 : coprime6Prefix p₁ = 2 * q₁ + 2 := by
      unfold coprime6Prefix natMin; rw [h1]
    have hc_p2 : coprime6Prefix (p₂ - 1) = 2 * q₂ + 1 := by
      have hp2m : p₂ - 1 = 6 * q₂ + 4 := by linarith
      rw [hp2m]; unfold coprime6Prefix natMin
      rw [Nat.mul_add_div (by norm_num), Nat.mul_add_mod]; norm_num
    have hB : blockedMod6Lanes p₁ p₂ = 2 * q₂ + 1 - (2 * q₁ + 2) := by
      unfold blockedMod6Lanes; rw [hc_p1, hc_p2]
    have hBsub := Nat.sub_add_cancel (by linarith : 2 * q₁ + 2 ≤ 2 * q₂ + 1)
    refine ⟨fun _ => by linarith, fun h => by rw [hg_mod] at h; norm_num at h,
      fun h => by rw [hg_mod] at h; norm_num at h⟩

/-- **`#127.4` (Mod-12 Four-Rail Prime-Species Gap Blockage):** -/
theorem four_rail_prime_species_gap_blockage {p₁ p₂ m : ℕ}
    (hp₁ : 2 ≤ p₁) (hfree : ∀ x : ℕ, p₁ < x → x < p₂ → ¬ Nat.Prime x)
    (hm_lo : p₁ < m) (hm_hi : m < p₂) {r : Mod12PrimeRail}
    (hrail : mod12PrimeRailOf m = some r) :
    ¬ Nat.Prime m ∧ m.minFac * m.minFac ≤ m ∧ 5 ≤ m.minFac := by
  have hnp : ¬ Nat.Prime m := hfree m hm_lo hm_hi
  have hm2 : 2 ≤ m := by linarith
  have hsq : m.minFac * m.minFac ≤ m := by
    simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnp
  have hcop6 : Nat.Coprime m 6 := by
    unfold mod12PrimeRailOf at hrail
    have hm12 : m % 12 = 1 ∨ m % 12 = 5 ∨ m % 12 = 7 ∨ m % 12 = 11 := by
      split_ifs at hrail with h1 h5 h7 h11
      · exact Or.inl (beq_iff_eq.mp h1)
      · exact Or.inr (Or.inl (beq_iff_eq.mp h5))
      · exact Or.inr (Or.inr (Or.inl (beq_iff_eq.mp h7)))
      · exact Or.inr (Or.inr (Or.inr (beq_iff_eq.mp h11)))
    refine (coprime6_iff_mod6 m).mpr ?_
    have h6 : m % 6 = (m % 12) % 6 := (Nat.mod_mod_of_dvd m (by norm_num : 6 ∣ 12)).symm
    rcases hm12 with h | h | h | h <;> (rw [h6, h]; first | (left; rfl) | (right; rfl))
  have hpr := Nat.minFac_prime (Nat.ne_of_gt (by linarith : 1 < m))
  have hd := Nat.minFac_dvd m
  have hnd2 : ¬ (2 ∣ m.minFac) := fun h2 =>
    (by norm_num : ¬ (2 ∣ 1)) (hcop6 ▸ Nat.dvd_gcd (dvd_trans h2 hd) (by norm_num))
  have hnd3 : ¬ (3 ∣ m.minFac) := fun h3 =>
    (by norm_num : ¬ (3 ∣ 1)) (hcop6 ▸ Nat.dvd_gcd (dvd_trans h3 hd) (by norm_num))
  have hge5 : 5 ≤ m.minFac := by
    have h2le := hpr.two_le
    by_contra hlt
    have hle4 : m.minFac ≤ 4 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
    rcases Nat.le_iff_lt_or_eq.mp h2le with hgt2 | h2
    · rcases Nat.le_iff_lt_or_eq.mp hgt2 with hgt3 | h3
      · have h4 : m.minFac = 4 := le_antisymm hle4 hgt3
        exact hnd2 ⟨2, h4⟩
      · exact hnd3 ⟨1, by linarith⟩
    · exact hnd2 ⟨1, by linarith⟩
  exact ⟨hnp, hsq, hge5⟩

-- ============================================================================
-- SECTION 3: COORDINATE-DISJOINT DUAL FIBONACCI GEARS & LUCAS ESCAPE
-- ============================================================================

private theorem fibPair_snd (n : ℕ) : (fibPair n).2 = fib (n + 1) := rfl

private theorem fib_succ_succ (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := rfl

private theorem fib_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ fib n := by
  induction n with
  | zero => linarith
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      rw [fib_succ_succ]
      have := ih (Nat.succ_pos m); linarith

private theorem fib_monotone {a b : ℕ} (hab : a ≤ b) : fib a ≤ fib b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    cases m with
    | zero =>
      have h0 : fib 0 = 0 := rfl
      have h1 : fib 1 = 1 := rfl
      linarith
    | succ k =>
      have : fib (k + 2) = fib k + fib (k + 1) := fib_succ_succ k
      linarith

private theorem fib_add (a b : ℕ) :
    fib (a + b + 1) = fib a * fib b + fib (a + 1) * fib (b + 1) := by
  induction b generalizing a with
  | zero => simp [fib, fibPair]
  | succ k ih =>
    have h1 := ih (a + 1)
    rw [show a + 1 + k + 1 = a + (k + 1) + 1 by ring] at h1
    rw [h1, fib_succ_succ a, fib_succ_succ k]
    ring

private theorem fib_coprime_succ (n : ℕ) : Nat.Coprime (fib n) (fib (n + 1)) := by
  induction n with
  | zero => simp [fib, fibPair]
  | succ k ih =>
    rw [fib_succ_succ k, Nat.coprime_add_self_right]
    exact ih.symm

/-- **`#127.5` (Dual Timing Interleaving & Exact Pocket Widths):** -/
theorem dual_timing_interleaving_and_pocket_widths (k : ℕ) :
    fib (k + 5) < lucas (k + 4) ∧
    lucas (k + 4) < fib (k + 6) ∧
    fib (k + 6) < lucas (k + 5) ∧
    lucas (k + 4) - fib (k + 5) = fib (k + 3) ∧
    fib (k + 6) - lucas (k + 4) = fib (k + 2) := by
  have hL4 : lucas (k + 4) = fib (k + 3) + fib (k + 5) := rfl
  have hL5 : lucas (k + 5) = fib (k + 4) + fib (k + 6) := rfl
  have hf4 : fib (k + 4) = fib (k + 2) + fib (k + 3) := fib_succ_succ (k + 2)
  have hf6 : fib (k + 6) = fib (k + 4) + fib (k + 5) := fib_succ_succ (k + 4)
  have hp2 : 1 ≤ fib (k + 2) := fib_pos_of_pos (by linarith)
  have hp3 : 1 ≤ fib (k + 3) := fib_pos_of_pos (by linarith)
  have hp4 : 1 ≤ fib (k + 4) := fib_pos_of_pos (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [hL4, Nat.add_sub_cancel]
  · apply Nat.sub_eq_of_eq_add; linarith

/-- **`#127.6` (`LEG-GUARD-04` Elementary 5-Line Sandwich & Global Dual-Gear Coordinate Disjointness):**
    Proves `F_{2m-2} + F_{m-2}^2 = F_m^2` and `F_m^2 + F_{m-1}^2 = F_{2m-1}`, forcing
    `F_{2m-2} < F_m^2 < F_{2m-1}` and `gear1Tooth p₀ Δ n₁ ≠ gear2Tooth p₀ Δ m` for ALL `n₁ : ℕ, m ≥ 3`! -/
theorem fib_sq_strict_sandwich_and_dual_gear_disjoint (p₀ Δ n₁ m : ℕ) (hm : 3 ≤ m) (hΔ : 0 < Δ) :
    fib (2 * m - 2) + fib (m - 2) ^ 2 = fib m ^ 2 ∧
    fib m ^ 2 + fib (m - 1) ^ 2 = fib (2 * m - 1) ∧
    fib (2 * m - 2) < fib m ^ 2 ∧
    fib m ^ 2 < fib (2 * m - 1) ∧
    gear1Tooth p₀ Δ n₁ ≠ gear2Tooth p₀ Δ m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 3 := ⟨m - 3, (Nat.sub_add_cancel hm).symm⟩
  have h1 : fib (k + 3) ^ 2 + fib (k + 2) ^ 2 = fib (2 * k + 5) := by
    have h := fib_add (k + 2) (k + 2)
    rw [show k + 2 + (k + 2) + 1 = 2 * k + 5 by ring] at h
    rw [h]; ring
  have h2 : fib (2 * k + 4) + fib (k + 1) ^ 2 = fib (k + 3) ^ 2 := by
    have h := fib_add (k + 1) (k + 2)
    rw [show k + 1 + (k + 2) + 1 = 2 * k + 4 by ring] at h
    have hf3 : fib (k + 3) = fib (k + 1) + fib (k + 2) := fib_succ_succ (k + 1)
    rw [h, hf3]; ring
  have hrew1 : 2 * (k + 3) - 2 = 2 * k + 4 := by
    apply Nat.sub_eq_of_eq_add; ring
  have hrew2 : 2 * (k + 3) - 1 = 2 * k + 5 := by
    apply Nat.sub_eq_of_eq_add; ring
  have hrew3 : k + 3 - 2 = k + 1 := by apply Nat.sub_eq_of_eq_add; ring
  have hrew4 : k + 3 - 1 = k + 2 := by apply Nat.sub_eq_of_eq_add; ring
  rw [hrew1, hrew2, hrew3, hrew4]
  have hp1 : 1 ≤ fib (k + 1) := fib_pos_of_pos (by linarith)
  have hp2 : 1 ≤ fib (k + 2) := fib_pos_of_pos (by linarith)
  have hlt1 : fib (2 * k + 4) < fib (k + 3) ^ 2 := by nlinarith
  have hlt2 : fib (k + 3) ^ 2 < fib (2 * k + 5) := by nlinarith
  refine ⟨h2, h1, hlt1, hlt2, ?_⟩
  intro heq
  unfold gear1Tooth gear2Tooth at heq
  have hfeq : fib n₁ = fib (k + 3) ^ 2 := by
    rw [sq]
    exact Nat.eq_of_mul_eq_mul_left hΔ (Nat.add_left_cancel heq)
  rcases le_or_gt n₁ (2 * k + 4) with hle | hgt
  · have := fib_monotone hle; linarith
  · have := fib_monotone hgt; linarith

/-- **`#127.7` (Gear-2 Addition-Form 1-Step, 2-Step & 4-Step Identities):** -/
theorem gear2_step1_step2_step4_identities (n : ℕ) :
    fib (n + 1) ^ 2 + fib n * fib (n + 3) = fib (n + 2) ^ 2 ∧
    fib n ^ 2 + fib (n + 1) * lucas (n + 1) = fib (n + 2) ^ 2 ∧
    fib n ^ 2 + 3 * fib (n + 2) * lucas (n + 2) = fib (n + 4) ^ 2 := by
  have hf2 : fib (n + 2) = fib n + fib (n + 1) := fib_succ_succ n
  have hf3 : fib (n + 3) = fib (n + 1) + fib (n + 2) := fib_succ_succ (n + 1)
  have hf4 : fib (n + 4) = fib (n + 2) + fib (n + 3) := fib_succ_succ (n + 2)
  have hL1 : lucas (n + 1) = fib n + fib (n + 2) := rfl
  have hL2 : lucas (n + 2) = fib (n + 1) + fib (n + 3) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hf3, hf2]; ring
  · rw [hL1, hf2]; ring
  · rw [hL2, hf4, hf3, hf2]; ring

private theorem fib_mul_lucas_eq_fib_double (m : ℕ) :
    fib (m + 1) * lucas (m + 1) = fib (2 * m + 2) := by
  have h := fib_add m (m + 1)
  rw [show m + (m + 1) + 1 = 2 * m + 2 by ring] at h
  have hL : lucas (m + 1) = fib m + fib (m + 2) := rfl
  rw [hL, h]; ring

/-- **`#127.8` (Unconditional Coprimality of Consecutive Gear-2 Lucas-Fibonacci Products):** -/
theorem gear2_lucas_pair_coprime (n : ℕ) :
    Nat.Coprime (fib (n + 1) * lucas (n + 1)) (fib (n + 2) * lucas (n + 2)) := by
  rw [fib_mul_lucas_eq_fib_double n, fib_mul_lucas_eq_fib_double (n + 1),
    show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, fib_succ_succ (2 * n + 2),
    Nat.coprime_self_add_right]
  exact fib_coprime_succ (2 * n + 2)

/-- **`#127.9` (Gear-1 & Composite-Safe Gear-2 4-Step Escape Theorems):** -/
theorem gear1_and_composite_safe_gear2_4step_escape {p₀ Δ q n : ℕ}
    (hq2 : 2 ≤ q) (hcopΔ : Nat.Coprime Δ q) :
    (q ∣ gear1Tooth p₀ Δ n → q ∣ gear1Tooth p₀ Δ (n + 2) → ¬ (q ∣ gear1Tooth p₀ Δ (n + 4))) ∧
    (Nat.Coprime q 6 →
      q ∣ gear2Tooth p₀ Δ n → q ∣ gear2Tooth p₀ Δ (n + 2) → ¬ (q ∣ gear2Tooth p₀ Δ (n + 4))) := by
  refine ⟨fun h0 h2 h4 => ?_, fun hcop6 h0 h2 h4 => ?_⟩
  · have hstep2 : gear1Tooth p₀ Δ (n + 2) = gear1Tooth p₀ Δ n + Δ * fib (n + 1) := by
      unfold gear1Tooth; rw [fib_succ_succ n]; ring
    have hstep4 : gear1Tooth p₀ Δ (n + 4) = gear1Tooth p₀ Δ n + Δ * (fib n + 3 * fib (n + 1)) := by
      unfold gear1Tooth; rw [fib_succ_succ (n + 2), fib_succ_succ (n + 1), fib_succ_succ n]; ring
    have hq_fn1 : q ∣ fib (n + 1) := by
      have hd : q ∣ Δ * fib (n + 1) := (Nat.dvd_add_right h0).mp (hstep2 ▸ h2)
      exact hcopΔ.symm.dvd_of_dvd_mul_left hd
    have hq_lin : q ∣ fib n + 3 * fib (n + 1) := by
      have hd : q ∣ Δ * (fib n + 3 * fib (n + 1)) := (Nat.dvd_add_right h0).mp (hstep4 ▸ h4)
      exact hcopΔ.symm.dvd_of_dvd_mul_left hd
    have hq_fn : q ∣ fib n := (Nat.dvd_add_left (dvd_mul_of_dvd_right hq_fn1 3)).mp hq_lin
    have h1 : q ∣ 1 := (fib_coprime_succ n).gcd_eq_one ▸ Nat.dvd_gcd hq_fn hq_fn1
    linarith [Nat.le_of_dvd zero_lt_one h1]
  · obtain ⟨_, h2id, h4id⟩ := gear2_step1_step2_step4_identities n
    have hstep2 : gear2Tooth p₀ Δ (n + 2) = gear2Tooth p₀ Δ n + Δ * (fib (n + 1) * lucas (n + 1)) := by
      unfold gear2Tooth; rw [← sq, ← sq, ← h2id]; ring
    have hstep4 : gear2Tooth p₀ Δ (n + 4) = gear2Tooth p₀ Δ n + Δ * (3 * (fib (n + 2) * lucas (n + 2))) := by
      unfold gear2Tooth; rw [← sq, ← sq, ← h4id]; ring
    have hq_1 : q ∣ fib (n + 1) * lucas (n + 1) :=
      hcopΔ.symm.dvd_of_dvd_mul_left ((Nat.dvd_add_right h0).mp (hstep2 ▸ h2))
    have hq_3 : q ∣ 3 * (fib (n + 2) * lucas (n + 2)) :=
      hcopΔ.symm.dvd_of_dvd_mul_left ((Nat.dvd_add_right h0).mp (hstep4 ▸ h4))
    have hcop3 : Nat.Coprime q 3 := Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 6) hcop6
    have hq_2 : q ∣ fib (n + 2) * lucas (n + 2) := hcop3.dvd_of_dvd_mul_left hq_3
    have h1 : q ∣ 1 := (gear2_lucas_pair_coprime n).gcd_eq_one ▸ Nat.dvd_gcd hq_1 hq_2
    linarith [Nat.le_of_dvd zero_lt_one h1]

/-- **`#127.10` (Gear-1 / Gear-2 Pseudosquare Shell Interlock):** -/
theorem gear1_gear2_pseudosquare_shell_interlock {m : ℕ} (hm : 2 ≤ m) :
    Nat.sqrt (fib (m + 1) ^ 2 - 1) = fib (m + 1) - 1 ∧
    (Finset.Ioo (fib m) (fib (m + 1))).card = fib (m - 1) - 1 := by
  have hp1 : 1 ≤ fib (m + 1) := fib_pos_of_pos (by linarith)
  have hsub1 : fib (m + 1) - 1 + 1 = fib (m + 1) := Nat.sub_add_cancel hp1
  have hsq1 : (fib (m + 1) - 1) * (fib (m + 1) - 1) ≤ fib (m + 1) ^ 2 - 1 := by
    have h1 : 1 ≤ fib (m + 1) ^ 2 := by nlinarith
    have hsub := Nat.sub_add_cancel h1
    nlinarith
  have hsq2 : fib (m + 1) ^ 2 - 1 < (fib (m + 1) - 1 + 1) * (fib (m + 1) - 1 + 1) := by
    rw [hsub1, ← sq]
    have h1 : 1 ≤ fib (m + 1) ^ 2 := by nlinarith
    have hsub := Nat.sub_add_cancel h1
    linarith
  refine ⟨(Nat.eq_sqrt.mpr ⟨hsq1, hsq2⟩).symm, ?_⟩
  rw [Nat.card_Ioo]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
  have hrew : k + 2 - 1 = k + 1 := by apply Nat.sub_eq_of_eq_add; ring
  rw [hrew, fib_succ_succ (k + 1), show fib (k + 1) + fib (k + 2) - fib (k + 2) - 1 = fib (k + 1) - 1 by
    rw [Nat.add_sub_cancel]]

/-- **`#127.11` (Catalan Mod-4 Sync & Coset-Clean Invariance Across Both Gears):** -/
theorem dual_gear_catalan_mod4_sync_and_coset_invariance (p₀ Δ W n : ℕ) :
    (Δ % 4 = 0 → gear1Tooth p₀ Δ n % 4 = p₀ % 4 ∧ gear2Tooth p₀ Δ n % 4 = p₀ % 4) ∧
    (Δ % 4 = 2 →
      gear1Tooth p₀ Δ (n + 3) % 4 = gear1Tooth p₀ Δ n % 4 ∧
      gear2Tooth p₀ Δ (n + 3) % 4 = gear2Tooth p₀ Δ n % 4) ∧
    (W ∣ Δ → Nat.Coprime p₀ W →
      Nat.Coprime (gear1Tooth p₀ Δ n) W ∧ Nat.Coprime (gear2Tooth p₀ Δ n) W) := by
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun hW hcop => ?_⟩
  · have hd4 : 4 ∣ Δ := Nat.dvd_of_mod_eq_zero h0
    rcases hd4 with ⟨k, rfl⟩
    unfold gear1Tooth gear2Tooth
    exact ⟨by rw [show p₀ + 4 * k * fib n = p₀ + (k * fib n) * 4 by ring, Nat.add_mul_mod_self_right],
      by rw [show p₀ + 4 * k * (fib n * fib n) = p₀ + (k * fib n * fib n) * 4 by ring, Nat.add_mul_mod_self_right]⟩
  · set q := Δ / 4 with hq_def
    have hΔ : Δ = 4 * q + 2 := by have := Nat.div_add_mod Δ 4; rw [← hq_def] at this; linarith
    have hf3 : fib (n + 3) = fib n + 2 * fib (n + 1) := by
      rw [fib_succ_succ (n + 1), fib_succ_succ n]; ring
    unfold gear1Tooth gear2Tooth
    constructor
    · rw [hf3, show p₀ + Δ * (fib n + 2 * fib (n + 1)) = (p₀ + Δ * fib n) + ((2 * q + 1) * fib (n + 1)) * 4 by
        rw [hΔ]; ring]
      rw [Nat.add_mul_mod_self_right]
    · rw [hf3, show p₀ + Δ * ((fib n + 2 * fib (n + 1)) * (fib n + 2 * fib (n + 1))) =
        (p₀ + Δ * (fib n * fib n)) + (Δ * (fib n * fib (n + 1) + fib (n + 1) ^ 2)) * 4 by ring]
      rw [Nat.add_mul_mod_self_right]
  · rcases hW with ⟨k, rfl⟩
    unfold gear1Tooth gear2Tooth
    have hadd : ∀ c : ℕ, Nat.Coprime (p₀ + W * k * c) W := fun c => by
      rw [show p₀ + W * k * c = p₀ + W * (k * c) by ring]
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_add_mul_left_right, Nat.gcd_comm]
      exact hcop
    exact ⟨hadd (fib n), hadd (fib n * fib n)⟩

/-- **`#127.12` (Squarorial Dual-Timing Lock & `P_{n+1}` Exact Cofactor Shear):** -/
theorem sqStep_dual_lock_and_pn1SqStep_cofactor_shear (x t q W p : ℕ) :
    (p ∣ W → sqStep x t W % p = x % p ∧ sqStep x t W % (p * p) = x % (p * p)) ∧
    (1 ≤ q → q ∣ x →
      q ∣ pn1SqStep x t q W ∧ pn1SqStep x t q W / q = x / q + t * (W * W)) := by
  refine ⟨fun hpW => ?_, fun hq1 hqx => ?_⟩
  · rcases hpW with ⟨k, rfl⟩
    unfold sqStep
    exact ⟨by rw [show x + t * (p * k * (p * k)) = x + (t * p * k * k) * p by ring, Nat.add_mul_mod_self_right],
      by rw [show x + t * (p * k * (p * k)) = x + (t * k * k) * (p * p) by ring, Nat.add_mul_mod_self_right]⟩
  · unfold pn1SqStep
    have hrew : x + t * (q * (W * W)) = x + q * (t * (W * W)) := by ring
    rw [hrew]
    refine ⟨dvd_add hqx (dvd_mul_right q _), ?_⟩
    rw [Nat.add_mul_div_left x (t * (W * W)) hq1]

end

#print axioms twin_pair_distinct_owner
#print axioms coprime6Prefix_step
#print axioms blockedMod6Lanes_eq_wOpenInteriorCount_6
#print axioms blockedMod6Lanes_exact_by_mod6
#print axioms four_rail_prime_species_gap_blockage
#print axioms dual_timing_interleaving_and_pocket_widths
#print axioms fib_sq_strict_sandwich_and_dual_gear_disjoint
#print axioms gear2_step1_step2_step4_identities
#print axioms gear2_lucas_pair_coprime
#print axioms gear1_and_composite_safe_gear2_4step_escape
#print axioms gear1_gear2_pseudosquare_shell_interlock
#print axioms dual_gear_catalan_mod4_sync_and_coset_invariance
#print axioms sqStep_dual_lock_and_pn1SqStep_cofactor_shear

end ExactFlickerTheorem.LegendreClosure.TwinLaneBlockageAndDualGears
