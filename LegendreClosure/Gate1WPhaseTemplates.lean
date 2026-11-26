module

public import Topologies.Domains.NaturalNumbers
public import Topologies.ModularTopologies
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection
public import Operations.OMC.QuotientWaveShearCRT
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.LegendreClosure.Gate1WPhaseTemplates

open scoped BigOperators

@[expose] public section

-- ============================================================================
-- SECTION 1: CORE DEFINITIONS (PURE ℕ / ℚ, ZERO ℝ/ℂ)
-- ============================================================================

/-- Pure-`ℕ` truncated-subtraction minimum `natMin a b = a - (a - b)` (zero `ite`). -/
def natMin (a b : ℕ) : ℕ := a - (a - b)

/-- Reduced residue unit carrier `U_W = {u < W | Coprime u W}` of cardinality `φ(W)`. -/
def unitCarrier (W : ℕ) : Finset ℕ :=
  (Finset.range W).filter (fun u => Nat.Coprime u W)

/-- Exact count of `W`-coprime integers strictly inside the open interval `(x, x + g)`. -/
def wOpenInteriorCount (W x g : ℕ) : ℕ :=
  ((Finset.Ioo x (x + g)).filter (fun m => Nat.Coprime m W)).card

/-- Admissible unit endpoint phases `A_W(g) = {u ∈ U_W | Coprime (u + g) W}`. -/
def wAdmissiblePhases (W g : ℕ) : Finset ℕ :=
  (unitCarrier W).filter (fun u => Nat.Coprime (u + g) W)

/-- Exact finite-horizon Gate-1 rational pair factor over any finite set of primes `P`. -/
def gate1SingularSeriesQ (g : ℕ) (P : Finset ℕ) : ℚ :=
  ∏ p ∈ P,
    if p ∣ g then (p : ℚ) / ((p : ℚ) - 1)
    else ((p : ℚ) * ((p : ℚ) - 2)) / (((p : ℚ) - 1) ^ 2)

/-- Exact finite-horizon twin-prime product `C_2(P)` over odd primes in `P`. -/
def gate1TwinConstantQ (P : Finset ℕ) : ℚ :=
  ∏ p ∈ P.filter (fun p => 3 ≤ p), (1 - 1 / (((p : ℚ) - 1) ^ 2))

/-- Exact finite-horizon Step-87 desynchronization multiplier over odd primes `p ∈ P` dividing `g`. -/
def gate1DesyncFactorQ (g : ℕ) (P : Finset ℕ) : ℚ :=
  ∏ p ∈ P.filter (fun p => 3 ≤ p ∧ p ∣ g), (((p : ℚ) - 1) / ((p : ℚ) - 2))

/-- Division-free `U_30` modular-inverse rail involution (`1↔1, 7↔13, 11↔11, 17↔23, 19↔19, 29↔29`). -/
def u30Inv (u : ℕ) : ℕ :=
  match u % 30 with
  | 1  => 1  | 7  => 13 | 11 => 11 | 13 => 7
  | 17 => 23 | 19 => 19 | 23 => 17 | 29 => 29
  | _  => 0

/-- Cofactor rail `c(ud, u) = (u * u30Inv ud) % 30` in `U_30`. -/
def u30CofactorRail (ud u : ℕ) : ℕ := (u * u30Inv ud) % 30

/-- Exact `U_30` zero-fiber carry `(ud * c - u) / 30`. -/
def u30Carry (ud u : ℕ) : ℕ := (ud * u30CofactorRail ud u - u) / 30

/-- Exact `U_30` zero-fiber phase `t_0(td, ud, u) = td * c + carry`. -/
def u30ZeroFiberPhase (td ud u : ℕ) : ℕ := td * u30CofactorRail ud u + u30Carry ud u

/-- Strict `j ≥ 1` Following-Wave guard (`GUARD-44` / `#036`): forbids `j = 0` Prefix leakage. -/
def InFollowingWave (A lo : ℕ) : Prop := A ≤ lo

-- ============================================================================
-- SECTION 2: FOLLOWING-WAVE GUARD & UNIVERSAL W-PHASE OPEN-INTERIOR LAWS
-- ============================================================================

private theorem coprime_add_mul_right_iff (m k W : ℕ) :
    Nat.Coprime (m + k * W) W ↔ Nat.Coprime m W := by
  rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm, Nat.gcd_comm m, mul_comm k W, Nat.gcd_add_mul_left_right]

private theorem coprime_mod_left_iff (m W : ℕ) :
    Nat.Coprime (m % W) W ↔ Nat.Coprime m W := by
  have hdm : m % W + (m / W) * W = m := by
    have := Nat.div_add_mod m W
    linarith [mul_comm W (m / W)]
  rw [← coprime_add_mul_right_iff (m % W) (m / W) W, hdm]

private theorem coprime_of_dvd_add {a b W : ℕ} (h : W ∣ a + b) :
    Nat.Coprime a W ↔ Nat.Coprime b W := by
  rcases h with ⟨k, hk⟩
  constructor <;> intro hc
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd b W ∣ b := Nat.gcd_dvd_left b W
    have hd2 : Nat.gcd b W ∣ W := Nat.gcd_dvd_right b W
    have hda : Nat.gcd b W ∣ a := (Nat.dvd_add_left hd1).mp (hk ▸ dvd_mul_of_dvd_left hd2 k)
    exact Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hda hd2)
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd a W ∣ a := Nat.gcd_dvd_left a W
    have hd2 : Nat.gcd a W ∣ W := Nat.gcd_dvd_right a W
    have hdb : Nat.gcd a W ∣ b := (Nat.dvd_add_right hd1).mp (hk ▸ dvd_mul_of_dvd_left hd2 k)
    exact Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hdb hd2)

private theorem ico_period_coprime_card {W : ℕ} (hW : 1 ≤ W) (a : ℕ) :
    ((Finset.Ico a (a + W)).filter (fun m => Nat.Coprime m W)).card = (unitCarrier W).card := by
  have hW_pos : 0 < W := hW
  refine Finset.card_bij (fun m _ => m % W) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    simp only [unitCarrier, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt m hW_pos, (coprime_mod_left_iff m W).mpr hm.2⟩
  · intro m₁ hm₁ m₂ hm₂ hmod
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
    have h1 := Nat.div_add_mod m₁ W
    have h2 := Nat.div_add_mod m₂ W
    have hdiff : m₁ / W = m₂ / W := by
      rcases lt_trichotomy (m₁ / W) (m₂ / W) with hlt | heq | hgt
      · exfalso
        have hstep : W * (m₁ / W + 1) ≤ W * (m₂ / W) := Nat.mul_le_mul_left W hlt
        nlinarith [hm₁.1.1, hm₂.1.2]
      · exact heq
      · exfalso
        have hstep : W * (m₂ / W + 1) ≤ W * (m₁ / W) := Nat.mul_le_mul_left W hgt
        nlinarith [hm₂.1.1, hm₁.1.2]
    rw [← h1, ← h2, hdiff, hmod]
  · intro u hu
    simp only [unitCarrier, Finset.mem_filter, Finset.mem_range] at hu
    have ham : a % W < W := Nat.mod_lt a hW_pos
    have hdm := Nat.div_add_mod a W
    by_cases hle : a % W ≤ u
    · refine ⟨W * (a / W) + u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by linarith, by linarith [hu.1, Nat.zero_le (a % W)]⟩, ?_⟩
        rw [add_comm, mul_comm W (a / W), coprime_add_mul_right_iff]
        exact hu.2
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu.1]
    · have hgt : u < a % W := Nat.lt_of_not_ge hle
      refine ⟨W * (a / W + 1) + u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
        rw [add_comm, mul_comm W (a / W + 1), coprime_add_mul_right_iff]
        exact hu.2
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu.1]

private theorem ico_mul_period_coprime_card {W : ℕ} (hW : 1 ≤ W) (a q : ℕ) :
    ((Finset.Ico a (a + q * W)).filter (fun m => Nat.Coprime m W)).card = q * (unitCarrier W).card := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico a (a + (k + 1) * W) =
        Finset.Ico a (a + k * W) ∪ Finset.Ico (a + k * W) (a + k * W + W) := by
      have hle1 : a ≤ a + k * W := Nat.le_add_right a (k * W)
      have hle2 : a + k * W ≤ a + (k + 1) * W := by nlinarith
      rw [show a + (k + 1) * W = a + k * W + W by ring] at hle2 ⊢
      exact (Finset.Ico_union_Ico_eq_Ico hle1 hle2).symm
    have hdisj : Disjoint (Finset.Ico a (a + k * W)) (Finset.Ico (a + k * W) (a + k * W + W)) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + k * W) (a + k * W + W)
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, ico_period_coprime_card hW (a + k * W)]
    ring

private theorem wOpenInteriorCount_eq_ico_card (W x g : ℕ) :
    wOpenInteriorCount W x g = ((Finset.Ico 1 g).filter (fun d => Nat.Coprime (x + d) W)).card := by
  unfold wOpenInteriorCount
  refine Finset.card_bij (fun m _ => m - x) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hsub := Nat.sub_add_cancel hm.1.1.le
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [add_comm, hsub]; exact hm.2
  · intro m₁ hm₁ m₂ hm₂ hEq
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm₁ hm₂
    have h1 := Nat.sub_add_cancel hm₁.1.1.le
    have h2 := Nat.sub_add_cancel hm₂.1.1.le
    linarith
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Ico] at hd
    refine ⟨x + d, ?_, Nat.add_sub_cancel_left x d⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by linarith [hd.1.1], by linarith [hd.1.2]⟩, hd.2⟩

/-- **`#124.1` (Strict Following-Wave Guard):** `InFollowingWave A lo` enforces `1 ≤ lo / A`. -/
theorem following_wave_quotient_pos {A lo : ℕ} (hA : 0 < A) (hfw : InFollowingWave A lo) :
    1 ≤ lo / A :=
  (Nat.one_le_div_iff hA).mpr hfw

/-- **`#124.2` (`W`-Period Shift Invariance):** Shifting anchor `x` by `k * W` preserves `wOpenInteriorCount`. -/
theorem wOpenInteriorCount_shift_periodic (W x k g : ℕ) :
    wOpenInteriorCount W (x + k * W) g = wOpenInteriorCount W x g := by
  rw [wOpenInteriorCount_eq_ico_card, wOpenInteriorCount_eq_ico_card]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Ico, add_right_comm x (k * W) d, coprime_add_mul_right_iff]

/-- **`#124.3` (Full-Period Plus Positive Remainder Decomposition):**
    For `1 ≤ W`, `1 ≤ r`: `wOpenInteriorCount W x (q * W + r) = q * φ(W) + wOpenInteriorCount W x r`. -/
theorem wOpenInteriorCount_full_period_pos_rem {W x q r : ℕ} (hW : 1 ≤ W) (hr : 1 ≤ r) :
    wOpenInteriorCount W x (q * W + r) = q * (unitCarrier W).card + wOpenInteriorCount W x r := by
  unfold wOpenInteriorCount
  have hsplit : Finset.Ioo x (x + (q * W + r)) =
      Finset.Ioo x (x + r) ∪ Finset.Ico (x + r) (x + r + q * W) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ico]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hlt : m < x + r
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨Nat.le_of_not_lt hlt, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by nlinarith⟩
      · exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Finset.Ioo x (x + r)) (Finset.Ico (x + r) (x + r + q * W)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Ioo, Finset.mem_Ico] at hm1 hm2
    linarith
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    ico_mul_period_coprime_card hW (x + r) q, add_comm]

/-- **`#124.4` (`LEG-GUARD-02` Exact Multiple Endpoint Law):**
    For `1 ≤ W`, `1 ≤ q`: `wOpenInteriorCount W x (q * W) + [Coprime x W] = q * φ(W)`. -/
theorem wOpenInteriorCount_exact_multiple {W x q : ℕ} (hW : 1 ≤ W) (hq : 1 ≤ q) :
    wOpenInteriorCount W x (q * W) + (if Nat.Coprime x W then 1 else 0) = q * (unitCarrier W).card := by
  have hpos : 0 < q * W := Nat.mul_pos hq hW
  have hsplit : Finset.Ico x (x + q * W) = insert x (Finset.Ioo x (x + q * W)) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · intro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨h1.le, h2⟩
  have hx_not : x ∉ Finset.Ioo x (x + q * W) := by simp only [Finset.mem_Ioo, lt_irrefl, false_and, not_false_eq_true]
  have hcard := ico_mul_period_coprime_card hW x q
  rw [hsplit, Finset.filter_insert] at hcard
  split_ifs at hcard with hc
  · rw [Finset.card_insert_of_notMem (fun h => hx_not (Finset.mem_filter.mp h).1)] at hcard
    split_ifs; unfold wOpenInteriorCount; linarith
  · split_ifs; rw [add_zero]; exact hcard

/-- **`#124.5` (Sum Over All `W` Residue Anchors):**
    `∑ x < W, wOpenInteriorCount W x g = (g - 1) * φ(W)` for `1 ≤ W`, `1 ≤ g`. -/
theorem wOpenInteriorCount_sum_all_residues {W g : ℕ} (hW : 1 ≤ W) (_hg : 1 ≤ g) :
    ∑ x ∈ Finset.range W, wOpenInteriorCount W x g = (g - 1) * (unitCarrier W).card := by
  have hrew : ∀ x, wOpenInteriorCount W x g =
      ∑ d ∈ Finset.Ico 1 g, if Nat.Coprime (x + d) W then 1 else 0 := fun x => by
    rw [wOpenInteriorCount_eq_ico_card, Finset.card_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hinner : ∀ d : ℕ, (∑ x ∈ Finset.range W, if Nat.Coprime (x + d) W then 1 else 0) =
      (unitCarrier W).card := fun d => by
    rw [← Finset.card_filter, ← ico_period_coprime_card hW d]
    refine Finset.card_bij (fun x _ => x + d) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by linarith, by linarith⟩, hx.2⟩
    · intro _ _ _ _ h; linarith
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨m - d, ?_, Nat.sub_add_cancel hm.1.1⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      have hsub := Nat.sub_add_cancel hm.1.1
      exact ⟨by linarith, by rw [hsub]; exact hm.2⟩
  simp_rw [hinner, Finset.sum_const, Nat.card_Ico, smul_eq_mul]

/-- **`#124.6` (Unit-Lane Sum Equals Cumulative Admissible Phases):** -/
theorem wOpenInteriorCount_sum_unit_lanes_eq_cum_admissible (W g : ℕ) :
    ∑ u ∈ unitCarrier W, wOpenInteriorCount W u g =
      ∑ d ∈ Finset.Ico 1 g, (wAdmissiblePhases W d).card := by
  have hrew : ∀ u, wOpenInteriorCount W u g =
      ∑ d ∈ Finset.Ico 1 g, if Nat.Coprime (u + d) W then 1 else 0 := fun u => by
    rw [wOpenInteriorCount_eq_ico_card, Finset.card_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.card_filter]
  rfl

/-- **`#124.7` (MUR Mirror Involution on Admissible Phases & Open-Interior Counts):** -/
theorem wAdmissiblePhases_mirror_involution {W g u : ℕ} (hW : 1 ≤ W)
    (hu : u ∈ wAdmissiblePhases W g) :
    let u' := (W - (u + g) % W) % W
    u' ∈ wAdmissiblePhases W g ∧
    (W - (u' + g) % W) % W = u ∧
    wOpenInteriorCount W u' g = wOpenInteriorCount W u g := by
  dsimp only
  simp only [wAdmissiblePhases, unitCarrier, Finset.mem_filter, Finset.mem_range] at hu
  rcases hu with ⟨⟨hu_lt, hu_cop⟩, hug_cop⟩
  set r := (u + g) % W
  have hr_lt : r < W := Nat.mod_lt (u + g) hW
  set u' := (W - r) % W
  have hu'_lt : u' < W := Nat.mod_lt (W - r) hW
  have hsum_dvd : W ∣ u' + (u + g) := by
    have hmod_u' : (u' + r) % W = 0 := by
      have h1 : (W - r + r) % W = 0 := by rw [Nat.sub_add_cancel hr_lt.le, Nat.mod_self]
      dsimp only [u']
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
    have hmod : (u' + (u + g)) % W = 0 := by
      rw [Nat.add_mod, show (u + g) % W = r from rfl, ← Nat.mod_eq_of_lt hr_lt, ← Nat.add_mod]
      exact hmod_u'
    exact Nat.dvd_of_mod_eq_zero hmod
  have hu'_cop : Nat.Coprime u' W := (coprime_of_dvd_add hsum_dvd).mpr hug_cop
  have hsum_dvd2 : W ∣ (u' + g) + u := by
    simpa only [show u' + g + u = u' + (u + g) by ring] using hsum_dvd
  have hu'g_cop : Nat.Coprime (u' + g) W := (coprime_of_dvd_add hsum_dvd2).mpr hu_cop
  have hmem : u' ∈ wAdmissiblePhases W g := by
    simp only [wAdmissiblePhases, unitCarrier, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨hu'_lt, hu'_cop⟩, hu'g_cop⟩
  have hinv : (W - (u' + g) % W) % W = u := by
    set r' := (u' + g) % W
    have hr'_lt : r' < W := Nat.mod_lt (u' + g) hW
    have hru_dvd : W ∣ r' + u := by
      rcases hsum_dvd2 with ⟨k, hk⟩
      have hdm := Nat.div_add_mod (u' + g) W
      have hmod : (r' + u) % W = 0 := by
        have h2 : ((u' + g) + u) % W = 0 := by rw [hk, Nat.mul_mod_right]
        rw [Nat.add_mod] at h2
        rw [Nat.add_mod, Nat.mod_eq_of_lt hr'_lt]
        exact h2
      exact Nat.dvd_of_mod_eq_zero hmod
    by_cases hr'0 : r' = 0
    · rw [hr'0, Nat.sub_zero, Nat.mod_self]
      rw [hr'0, zero_add] at hru_dvd
      rcases hru_dvd with ⟨k, hk⟩
      cases k with
      | zero => simp at hk; exact hk.symm
      | succ k' => nlinarith
    · have hr'_pos : 1 ≤ r' := Nat.pos_of_ne_zero hr'0
      have hsum_eq : r' + u = W := by
        rcases hru_dvd with ⟨k, hk⟩
        cases k with
        | zero => simp at hk; linarith
        | succ k' =>
          cases k' with
          | zero => linarith
          | succ k'' => nlinarith
      have hsub_eq : W - r' = u := by have := Nat.sub_add_cancel hr'_lt.le; linarith
      rw [hsub_eq, Nat.mod_eq_of_lt hu_lt]
  have hcnt : wOpenInteriorCount W u' g = wOpenInteriorCount W u g := by
    rw [wOpenInteriorCount_eq_ico_card, wOpenInteriorCount_eq_ico_card]
    refine Finset.card_bij (fun d _ => g - d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Ico] at hd ⊢
      have hdg : d ≤ g := hd.1.2.le
      have hsub := Nat.sub_add_cancel hdg
      refine ⟨⟨by linarith [hd.1.2], by linarith [hd.1.1]⟩, ?_⟩
      have hsum_d : (u' + d) + (u + (g - d)) = u' + (u + g) := by linarith
      exact (coprime_of_dvd_add (hsum_d ▸ hsum_dvd)).mp hd.2
    · intro d₁ hd₁ d₂ hd₂ hEq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hd₁ hd₂
      have h1 := Nat.sub_add_cancel hd₁.1.2.le
      have h2 := Nat.sub_add_cancel hd₂.1.2.le
      linarith
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Ico] at hd
      have hdg : d ≤ g := hd.1.2.le
      have hsub := Nat.sub_add_cancel hdg
      refine ⟨g - d, ?_, Nat.sub_sub_self hdg⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by linarith [hd.1.2], by linarith [hd.1.1]⟩, ?_⟩
      have hsum_d : (u' + (g - d)) + (u + d) = u' + (u + g) := by linarith
      exact (coprime_of_dvd_add (hsum_d ▸ hsum_dvd)).mpr hd.2
  exact ⟨hmem, hinv, hcnt⟩

-- ============================================================================
-- SECTION 3: EXACT CRT SINGULAR SERIES IN ℚ & TWIN/DESYNC FACTORIZATION
-- ============================================================================

private theorem unitCarrier_card_prime {p : ℕ} (hp : Nat.Prime p) :
    (unitCarrier p).card = p - 1 := by
  have heq : unitCarrier p = (Finset.range p).erase 0 := by
    ext u
    simp only [unitCarrier, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · intro ⟨hlt, hcop⟩
      refine ⟨?_, hlt⟩
      intro h0; subst h0
      rw [Nat.coprime_zero_left] at hcop
      linarith [hp.two_le]
    · intro ⟨hne, hlt⟩
      refine ⟨hlt, (hp.coprime_iff_not_dvd.mpr fun hd => ?_).symm⟩
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
      linarith
  rw [heq, Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range]

private theorem unitCarrier_card_coprime_mul {W₁ W₂ : ℕ} (hcop : Nat.Coprime W₁ W₂) :
    (unitCarrier (W₁ * W₂)).card = (unitCarrier W₁).card * (unitCarrier W₂).card := by
  have htot : ∀ n : ℕ, (unitCarrier n).card = Nat.totient n := fun n => by
    unfold unitCarrier Nat.totient
    congr 1; ext u; simp only [Finset.mem_filter, Nat.coprime_comm]
  rw [htot, htot, htot, Nat.totient_mul hcop]

/-- **`#124.8` (Prime Admissible Phase Count):** `|A_p(g)| = p - 1` if `p ∣ g`, else `p - 2`. -/
theorem wAdmissiblePhases_card_prime {p g : ℕ} (hp : Nat.Prime p) :
    (wAdmissiblePhases p g).card = if p ∣ g then p - 1 else p - 2 := by
  by_cases hd : p ∣ g
  · simp only [hd, ↓reduceIte]
    have heq : wAdmissiblePhases p g = unitCarrier p := by
      ext u
      simp only [wAdmissiblePhases, unitCarrier, Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.1
      · intro ⟨hlt, hc⟩
        refine ⟨⟨hlt, hc⟩, ?_⟩
        rcases hd with ⟨k, rfl⟩
        rw [mul_comm, coprime_add_mul_right_iff]
        exact hc
    rw [heq, unitCarrier_card_prime hp]
  · simp only [hd, ↓reduceIte]
    set r := p - g % p
    have hgmod_pos : 1 ≤ g % p := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
    have hgmod_lt : g % p < p := Nat.mod_lt g hp.pos
    have hr_add : r + g % p = p := Nat.sub_add_cancel hgmod_lt.le
    have hr_lt : r < p := by linarith
    have hr_pos : 1 ≤ r := by linarith
    have hr_mem : r ∈ unitCarrier p := by
      simp only [unitCarrier, Finset.mem_filter, Finset.mem_range]
      refine ⟨hr_lt, (hp.coprime_iff_not_dvd.mpr fun hd' => ?_).symm⟩
      have := Nat.le_of_dvd hr_pos hd'; linarith
    have heq : wAdmissiblePhases p g = (unitCarrier p).erase r := by
      ext u
      simp only [wAdmissiblePhases, Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro ⟨hu, hug⟩
        refine ⟨?_, hu⟩
        intro hur; subst hur
        have hpd : p ∣ r + g := by
          have hdm := Nat.div_add_mod g p
          exact ⟨g / p + 1, by linarith⟩
        have := hp.coprime_iff_not_dvd.mp hug.symm
        exact this hpd
      · intro ⟨hne, hu⟩
        refine ⟨hu, ?_⟩
        have hu_lt : u < p := (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
        refine (hp.coprime_iff_not_dvd.mpr fun hpd => hne ?_).symm
        have hmod : (u + g % p) % p = 0 := by
          have h1 : (u + g) % p = 0 := Nat.mod_eq_zero_of_dvd hpd
          rw [Nat.add_mod] at h1
          rw [Nat.add_mod, Nat.mod_mod]
          exact h1
        have hdvd := Nat.dvd_of_mod_eq_zero hmod
        rcases hdvd with ⟨k, hk⟩
        cases k with
        | zero => simp at hk; linarith
        | succ k' =>
          cases k' with
          | zero => linarith
          | succ k'' => nlinarith
    rw [heq, Finset.card_erase_of_mem hr_mem, unitCarrier_card_prime hp, Nat.sub_sub]

/-- **`#124.9` (CRT Multiplicativity of Admissible Phases):**
    For `Nat.Coprime W₁ W₂`: `|A_{W₁*W₂}(g)| = |A_{W₁}(g)| * |A_{W₂}(g)|`. -/
theorem wAdmissiblePhases_card_coprime_mul {W₁ W₂ g : ℕ} (hcop : Nat.Coprime W₁ W₂) :
    (wAdmissiblePhases (W₁ * W₂) g).card =
      (wAdmissiblePhases W₁ g).card * (wAdmissiblePhases W₂ g).card := by
  by_cases h10 : W₁ = 0
  · subst h10; simp [wAdmissiblePhases, unitCarrier]
  by_cases h20 : W₂ = 0
  · subst h20; simp [wAdmissiblePhases, unitCarrier]
  have h1p : 0 < W₁ := Nat.pos_of_ne_zero h10
  have h2p : 0 < W₂ := Nat.pos_of_ne_zero h20
  have h12p : 0 < W₁ * W₂ := Nat.mul_pos h1p h2p
  rw [← Finset.card_product]
  refine Finset.card_bij (fun u _ => (u % W₁, u % W₂)) ?_ ?_ ?_
  · intro u hu
    simp only [wAdmissiblePhases, unitCarrier, Finset.mem_filter, Finset.mem_range] at hu
    simp only [Finset.mem_product, wAdmissiblePhases, unitCarrier, Finset.mem_filter, Finset.mem_range]
    have hcu := Nat.coprime_mul_iff_right.mp hu.1.2
    have hcug := Nat.coprime_mul_iff_right.mp hu.2
    have hmod1 : (u % W₁ + g) % W₁ = (u + g) % W₁ := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hmod2 : (u % W₂ + g) % W₂ = (u + g) % W₂ := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    refine ⟨⟨⟨Nat.mod_lt u h1p, (coprime_mod_left_iff u W₁).mpr hcu.1⟩, ?_⟩,
            ⟨⟨Nat.mod_lt u h2p, (coprime_mod_left_iff u W₂).mpr hcu.2⟩, ?_⟩⟩
    · rw [← coprime_mod_left_iff, hmod1, coprime_mod_left_iff]; exact hcug.1
    · rw [← coprime_mod_left_iff, hmod2, coprime_mod_left_iff]; exact hcug.2
  · intro u₁ hu₁ u₂ hu₂ hEq
    simp only [Prod.mk.injEq] at hEq
    simp only [wAdmissiblePhases, unitCarrier, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
    have hm1 : u₁ ≡ u₂ [MOD W₁] := hEq.1
    have hm2 : u₁ ≡ u₂ [MOD W₂] := hEq.2
    have hm12 : u₁ ≡ u₂ [MOD W₁ * W₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
    change u₁ % (W₁ * W₂) = u₂ % (W₁ * W₂) at hm12
    rwa [Nat.mod_eq_of_lt hu₁.1.1, Nat.mod_eq_of_lt hu₂.1.1] at hm12
  · intro p hp
    simp only [Finset.mem_product, wAdmissiblePhases, unitCarrier, Finset.mem_filter, Finset.mem_range] at hp
    let cr := Nat.chineseRemainder hcop p.1 p.2
    refine ⟨cr.val % (W₁ * W₂), ?_, ?_⟩
    · have h1 : (cr.val % (W₁ * W₂)) % W₁ = p.1 := by
        rw [Nat.mod_mul_right_mod, cr.property.1, Nat.mod_eq_of_lt hp.1.1.1]
      have h2 : (cr.val % (W₁ * W₂)) % W₂ = p.2 := by
        rw [Nat.mod_mul_left_mod, cr.property.2, Nat.mod_eq_of_lt hp.2.1.1]
      have hc1 : Nat.Coprime (cr.val % (W₁ * W₂)) W₁ := by
        rw [← coprime_mod_left_iff, h1]; exact hp.1.1.2
      have hc2 : Nat.Coprime (cr.val % (W₁ * W₂)) W₂ := by
        rw [← coprime_mod_left_iff, h2]; exact hp.2.1.2
      have hcg1 : Nat.Coprime (cr.val % (W₁ * W₂) + g) W₁ := by
        rw [← coprime_mod_left_iff, Nat.add_mod, h1, ← Nat.mod_eq_of_lt hp.1.1.1, ← Nat.add_mod, coprime_mod_left_iff]; exact hp.1.2
      have hcg2 : Nat.Coprime (cr.val % (W₁ * W₂) + g) W₂ := by
        rw [← coprime_mod_left_iff, Nat.add_mod, h2, ← Nat.mod_eq_of_lt hp.2.1.1, ← Nat.add_mod, coprime_mod_left_iff]; exact hp.2.2
      simp only [wAdmissiblePhases, unitCarrier, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨Nat.mod_lt _ h12p, Nat.coprime_mul_iff_right.mpr ⟨hc1, hc2⟩⟩,
        Nat.coprime_mul_iff_right.mpr ⟨hcg1, hcg2⟩⟩
    · ext
      · dsimp only; rw [Nat.mod_mul_right_mod, cr.property.1, Nat.mod_eq_of_lt hp.1.1.1]
      · dsimp only; rw [Nat.mod_mul_left_mod, cr.property.2, Nat.mod_eq_of_lt hp.2.1.1]

/-- **`#124.10` (Squarefree Prime-Product Admissible Phase Formula):** -/
theorem wAdmissiblePhases_card_squarefree_prod (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (g : ℕ) :
    (wAdmissiblePhases (∏ p ∈ P, p) g).card =
      ∏ p ∈ P, (if p ∣ g then p - 1 else p - 2) := by
  induction P using Finset.induction_on with
  | empty =>
    simp [wAdmissiblePhases, unitCarrier]
  | @insert p s hps ih =>
    have hp : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hps (heq ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps,
      wAdmissiblePhases_card_coprime_mul hcop, wAdmissiblePhases_card_prime hp, ih hs]

private theorem unitCarrier_card_squarefree_prod (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (unitCarrier (∏ p ∈ P, p)).card = ∏ p ∈ P, (p - 1) := by
  induction P using Finset.induction_on with
  | empty => simp [unitCarrier]
  | @insert p s hps ih =>
    have hp : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hps (heq ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps,
      unitCarrier_card_coprime_mul hcop, unitCarrier_card_prime hp, ih hs]

/-- **`#124.11` (Exact CRT Singular-Series Density Identity in `ℚ`):** -/
theorem gate1SingularSeriesQ_eq_crt_density (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (g : ℕ) :
    let W := ∏ p ∈ P, p
    ((W * (wAdmissiblePhases W g).card : ℕ) : ℚ) / (((unitCarrier W).card : ℚ) ^ 2) =
      gate1SingularSeriesQ g P := by
  dsimp only
  rw [wAdmissiblePhases_card_squarefree_prod P hP g, unitCarrier_card_squarefree_prod P hP]
  unfold gate1SingularSeriesQ
  push_cast
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := hP p hp
  have hp2 : 2 ≤ p := hpr.two_le
  have hpm1_ne : ((p : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
    linarith
  have hsub1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by linarith : 1 ≤ p), Nat.cast_one]
  by_cases hdv : p ∣ g
  · simp only [hdv, ↓reduceIte, hsub1]
    field_simp [hpm1_ne]
  · simp only [hdv, ↓reduceIte, hsub1]
    have hsub2 : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
      rw [Nat.cast_sub hp2]; norm_num
    rw [hsub2]

/-- **`#124.12` (Disjoint-Union Multiplicativity of `gate1SingularSeriesQ`):** -/
theorem gate1SingularSeriesQ_disjoint_union (g : ℕ) {P₁ P₂ : Finset ℕ} (hdisj : Disjoint P₁ P₂) :
    gate1SingularSeriesQ g (P₁ ∪ P₂) = gate1SingularSeriesQ g P₁ * gate1SingularSeriesQ g P₂ :=
  Finset.prod_union hdisj

/-- **`#124.13` (Exact Twin-Constant × Step-87 Desynchronization Factorization):** -/
theorem gate1SingularSeriesQ_twin_desync_factorization {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (h2P : 2 ∈ P) {g : ℕ} (h2g : 2 ∣ g) :
    gate1SingularSeriesQ g P = 2 * gate1TwinConstantQ P * gate1DesyncFactorQ g P := by
  have hsplit : P = insert 2 (P.erase 2) := (Finset.insert_erase h2P).symm
  have hodd_eq : P.filter (fun p => 3 ≤ p) = P.erase 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro ⟨hp, h3⟩; exact ⟨by linarith, hp⟩
    · intro ⟨hne, hp⟩
      have h2 := (hP p hp).two_le
      exact ⟨hp, by rcases eq_or_lt_of_le h2 with h | h; exact False.elim (hne h.symm); exact h⟩
  have hdes_eq : P.filter (fun p => 3 ≤ p ∧ p ∣ g) = (P.erase 2).filter (fun p => p ∣ g) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro ⟨hp, h3, hd⟩; exact ⟨⟨by linarith, hp⟩, hd⟩
    · intro ⟨⟨hne, hp⟩, hd⟩
      have h2 := (hP p hp).two_le
      exact ⟨hp, by rcases eq_or_lt_of_le h2 with h | h; exact False.elim (hne h.symm); exact h, hd⟩
  unfold gate1SingularSeriesQ gate1TwinConstantQ gate1DesyncFactorQ
  rw [hodd_eq, hdes_eq]
  conv_lhs => rw [hsplit, Finset.prod_insert (Finset.notMem_erase 2 P)]
  have h2fac : (if 2 ∣ g then ((2 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) - 1) else (((2 : ℕ) : ℚ) * (((2 : ℕ) : ℚ) - 2)) / ((((2 : ℕ) : ℚ) - 1) ^ 2)) = 2 := by
    simp only [h2g, ↓reduceIte, Nat.cast_ofNat]; norm_num
  rw [h2fac, mul_assoc]
  congr 1
  have hdes_rew :
      ∏ p ∈ (P.erase 2).filter (fun p => p ∣ g), (((p : ℚ) - 1) / ((p : ℚ) - 2)) =
      ∏ p ∈ P.erase 2, if p ∣ g then (((p : ℚ) - 1) / ((p : ℚ) - 2)) else 1 := by
    rw [Finset.prod_filter]
  rw [hdes_rew, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp3 : 3 ≤ p := by
    have hmem := Finset.mem_erase.mp hp
    have h2 := (hP p hmem.2).two_le
    rcases eq_or_lt_of_le h2 with h | h
    · exact False.elim (hmem.1 h.symm)
    · exact h
  have hpQ : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  have h1ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have h2ne : (p : ℚ) - 2 ≠ 0 := by linarith
  by_cases hd : p ∣ g
  · simp only [hd, ↓reduceIte]; field_simp [h1ne, h2ne]; ring
  · simp only [hd, ↓reduceIte, mul_one]; field_simp [h1ne]; ring

/-- **`#124.14` (Exact Boost vs. Damping on Inserting an Odd Prime `q ∉ P`):** -/
theorem gate1SingularSeriesQ_insert_monotone {P : Finset ℕ} {q g : ℕ}
    (hqP : q ∉ P) (hq3 : 3 ≤ q) :
    gate1SingularSeriesQ g (insert q P) =
      gate1SingularSeriesQ g P *
        (if q ∣ g then (q : ℚ) / ((q : ℚ) - 1) else 1 - 1 / (((q : ℚ) - 1) ^ 2)) ∧
    1 < (q : ℚ) / ((q : ℚ) - 1) ∧
    0 < 1 - 1 / (((q : ℚ) - 1) ^ 2) ∧
    1 - 1 / (((q : ℚ) - 1) ^ 2) < 1 := by
  have hqQ : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3
  have h1pos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hsq_gt1 : (1 : ℚ) < ((q : ℚ) - 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gate1SingularSeriesQ
    rw [Finset.prod_insert hqP, mul_comm]
    congr 1
    by_cases hd : q ∣ g
    · simp [hd]
    · simp only [hd, ↓reduceIte]; field_simp [h1pos.ne']; ring
  · rw [one_lt_div h1pos]; linarith
  · have : 1 / (((q : ℚ) - 1) ^ 2) < 1 := (div_lt_one (by positivity)).mpr hsq_gt1
    linarith
  · have : (0 : ℚ) < 1 / (((q : ℚ) - 1) ^ 2) := by positivity
    linarith

-- ============================================================================
-- SECTION 4: U_30 ZERO-FIBER (t_N, u) EXACT COFACTOR & MIRROR ALGEBRA
-- ============================================================================

private theorem mem_unitCarrier_30_cases {u : ℕ} (hu : u ∈ unitCarrier 30) :
    u = 1 ∨ u = 7 ∨ u = 11 ∨ u = 13 ∨ u = 17 ∨ u = 19 ∨ u = 23 ∨ u = 29 := by
  simp only [unitCarrier, Finset.mem_filter, Finset.mem_range] at hu
  rcases hu with ⟨hlt, hcop⟩
  have hnd2 : ¬ (2 ∣ u) := fun h => (by norm_num : ¬ (2 ∣ 1)) (hcop ▸ Nat.dvd_gcd h (by norm_num))
  have hnd3 : ¬ (3 ∣ u) := fun h => (by norm_num : ¬ (3 ∣ 1)) (hcop ▸ Nat.dvd_gcd h (by norm_num))
  have hnd5 : ¬ (5 ∣ u) := fun h => (by norm_num : ¬ (5 ∣ 1)) (hcop ▸ Nat.dvd_gcd h (by norm_num))
  have hq_lt : u / 6 < 5 := Nat.div_lt_of_lt_mul (by linarith)
  have hr_lt : u % 6 < 6 := Nat.mod_lt u (by norm_num)
  have hdm : 6 * (u / 6) + u % 6 = u := Nat.div_add_mod u 6
  set q := u / 6
  set r := u % 6
  have hr_15 : r = 1 ∨ r = 5 := by
    rcases r with _ | _ | _ | _ | _ | _ | r'
    · exact False.elim (hnd2 ⟨3 * q, by linarith⟩)
    · exact Or.inl rfl
    · exact False.elim (hnd2 ⟨3 * q + 1, by linarith⟩)
    · exact False.elim (hnd3 ⟨2 * q + 1, by linarith⟩)
    · exact False.elim (hnd2 ⟨3 * q + 2, by linarith⟩)
    · exact Or.inr rfl
    · linarith
  rcases q with _ | _ | _ | _ | _ | q'
  · rcases hr_15 with hr1 | hr5
    · exact Or.inl (by linarith)
    · exact False.elim (hnd5 ⟨1, by linarith⟩)
  · rcases hr_15 with hr1 | hr5
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · rcases hr_15 with hr1 | hr5
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
  · rcases hr_15 with hr1 | hr5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
  · rcases hr_15 with hr1 | hr5
    · exact False.elim (hnd5 ⟨5, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))))
  · linarith

private theorem u30Inv_mul_mod {ud : ℕ} (hud : ud ∈ unitCarrier 30) :
    (ud * u30Inv ud) % 30 = 1 := by
  rcases mem_unitCarrier_30_cases hud with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem u30_carry_exact {ud u : ℕ} (hud : ud ∈ unitCarrier 30) (hu : u ∈ unitCarrier 30) :
    30 * u30Carry ud u + u = ud * u30CofactorRail ud u := by
  have hu_lt : u < 30 := (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
  have hinv := u30Inv_mul_mod hud
  have hmod : (ud * u30CofactorRail ud u) % 30 = u := by
    unfold u30CofactorRail
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      show ud * (u * u30Inv ud) = u * (ud * u30Inv ud) by ring,
      Nat.mul_mod, hinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hu_lt]
  have hle : u ≤ ud * u30CofactorRail ud u := by
    by_cases h30 : 30 ≤ ud * u30CofactorRail ud u
    · linarith
    · have hlt30 : ud * u30CofactorRail ud u < 30 := Nat.lt_of_not_ge h30
      have heq : ud * u30CofactorRail ud u = u := by rw [← Nat.mod_eq_of_lt hlt30, hmod]
      exact heq.symm.le
  have hdvd : 30 ∣ ud * u30CofactorRail ud u - u := by
    have hdm := Nat.div_add_mod (ud * u30CofactorRail ud u) 30
    have hsub := Nat.sub_add_cancel hle
    rw [hmod] at hdm
    exact ⟨ud * u30CofactorRail ud u / 30, by linarith⟩
  unfold u30Carry
  rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]

/-- **`#124.15a` (`U_30` Zero-Fiber Exact Cofactor Identity):**
    For `ud, u ∈ U_30`, `d := 30 * td + ud`: `30 * (t_0 + k * d) + u = d * (30 * k + c(ud, u))`. -/
theorem u30_zero_fiber_exact_cofactor (td k : ℕ) {ud u : ℕ}
    (hud : ud ∈ unitCarrier 30) (hu : u ∈ unitCarrier 30) :
    let d := 30 * td + ud
    30 * (u30ZeroFiberPhase td ud u + k * d) + u = d * (30 * k + u30CofactorRail ud u) := by
  dsimp only
  unfold u30ZeroFiberPhase
  have hc := u30_carry_exact hud hu
  linarith [show 30 * (td * u30CofactorRail ud u + u30Carry ud u + k * (30 * td + ud)) + u =
      30 * td * u30CofactorRail ud u + (30 * u30Carry ud u + u) + 30 * k * (30 * td + ud) by ring,
    show (30 * td + ud) * (30 * k + u30CofactorRail ud u) =
      30 * td * u30CofactorRail ud u + ud * u30CofactorRail ud u + 30 * k * (30 * td + ud) by ring]

/-- **`#124.15b` (`U_30` Zero-Fiber Mirror Identity):**
    `u30ZeroFiberPhase td ud u + u30ZeroFiberPhase td ud (30 - u) + 1 = 30 * td + ud`. -/
theorem u30_zero_fiber_mirror_identity (td : ℕ) {ud u : ℕ}
    (hud : ud ∈ unitCarrier 30) (hu : u ∈ unitCarrier 30) :
    u30ZeroFiberPhase td ud u + u30ZeroFiberPhase td ud (30 - u) + 1 = 30 * td + ud := by
  have hu_lt : u < 30 := (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
  have hu_cop : Nat.Coprime u 30 := (Finset.mem_filter.mp hu).2
  have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by
    subst h0; rw [Nat.coprime_zero_left] at hu_cop; norm_num at hu_cop
  have hu_sub : 30 - u + u = 30 := Nat.sub_add_cancel hu_lt.le
  have hu'_mem : 30 - u ∈ unitCarrier 30 := by
    simp only [unitCarrier, Finset.mem_filter, Finset.mem_range]
    refine ⟨by linarith, (coprime_of_dvd_add (a := 30 - u) (b := u) (W := 30) ?_).mpr hu_cop⟩
    rw [hu_sub]
  have hc1 := u30_carry_exact hud hu
  have hc2 := u30_carry_exact hud hu'_mem
  set c₁ := u30CofactorRail ud u
  set c₂ := u30CofactorRail ud (30 - u)
  have hc1_lt : c₁ < 30 := Nat.mod_lt _ (by norm_num)
  have hc2_lt : c₂ < 30 := Nat.mod_lt _ (by norm_num)
  have hc1_pos : 1 ≤ c₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hc1; linarith
  have hc2_pos : 1 ≤ c₂ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hc2; linarith
  have hsum_mod : (c₁ + c₂) % 30 = 0 := by
    dsimp only [c₁, c₂]; unfold u30CofactorRail
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← add_mul,
      Nat.add_sub_of_le hu_lt.le, show 30 * u30Inv ud = u30Inv ud * 30 by ring, Nat.mul_mod_left]
  have hsum_eq : c₁ + c₂ = 30 := by
    rcases Nat.dvd_of_mod_eq_zero hsum_mod with ⟨k, hk⟩
    cases k with
    | zero => simp at hk; linarith
    | succ k' =>
      cases k' with
      | zero => linarith
      | succ k'' => nlinarith
  have hmul30 : 30 * (u30ZeroFiberPhase td ud u + u30ZeroFiberPhase td ud (30 - u) + 1) =
      30 * (30 * td + ud) := by
    unfold u30ZeroFiberPhase
    have hsub := Nat.sub_add_cancel hu_lt.le
    calc 30 * (td * c₁ + u30Carry ud u + (td * c₂ + u30Carry ud (30 - u)) + 1)
        = 30 * td * (c₁ + c₂) + (30 * u30Carry ud u + u) + (30 * u30Carry ud (30 - u) + (30 - u)) := by
            linarith [show 30 * (td * c₁ + u30Carry ud u + (td * c₂ + u30Carry ud (30 - u)) + 1) =
              30 * td * (c₁ + c₂) + 30 * u30Carry ud u + 30 * u30Carry ud (30 - u) + 30 by ring]
      _ = 30 * td * (c₁ + c₂) + ud * (c₁ + c₂) := by rw [hc1, hc2]; ring
      _ = 30 * (30 * td + ud) := by rw [hsum_eq]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 30) hmul30

-- ============================================================================
-- SECTION 5: PURE-ℚ DISCRETE JENSEN CONVEXITY & BINOMIAL BOUNDS
-- ============================================================================

private theorem rat_pow_sub_geom (r : ℚ) (m d : ℕ) :
    r ^ m - r ^ (m + d) = (1 - r) * ∑ j ∈ Finset.range d, r ^ (m + j) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, ← add_assoc, pow_succ]
    ring

/-- **`#124.16a` (Pure-`ℚ` Discrete Supporting Line for `k ↦ r^k` on `0 ≤ r ≤ 1`):** -/
theorem rat_pow_supporting_line {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m n : ℕ) :
    r ^ m + ((n : ℚ) - (m : ℚ)) * (r ^ (m + 1) - r ^ m) ≤ r ^ n := by
  have h1r : 0 ≤ 1 - r := by linarith
  have hslope : r ^ (m + 1) - r ^ m = -(r ^ m * (1 - r)) := by rw [pow_succ]; ring
  rw [hslope]
  rcases le_total m n with hmn | hnm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hgeom := rat_pow_sub_geom r m d
    have hsum_le : ∑ j ∈ Finset.range d, r ^ (m + j) ≤ (d : ℚ) * r ^ m := by
      calc ∑ j ∈ Finset.range d, r ^ (m + j)
          ≤ ∑ _j ∈ Finset.range d, r ^ m := Finset.sum_le_sum fun j _ => by
              rw [pow_add]
              exact mul_le_of_le_one_right (pow_nonneg hr0 m) (pow_le_one₀ hr0 hr1)
        _ = (d : ℚ) * r ^ m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_le h1r
    push_cast; linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hgeom := rat_pow_sub_geom r n d
    have hsum_ge : (d : ℚ) * r ^ (n + d) ≤ ∑ j ∈ Finset.range d, r ^ (n + j) := by
      calc (d : ℚ) * r ^ (n + d)
          = ∑ _j ∈ Finset.range d, r ^ (n + d) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range d, r ^ (n + j) := Finset.sum_le_sum fun j hj => by
              have hjd : j ≤ d := (Finset.mem_range.mp hj).le
              obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hjd
              rw [← add_assoc, pow_add]
              exact mul_le_of_le_one_right (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1)
    have hmul := mul_le_mul_of_nonneg_left hsum_ge h1r
    push_cast; linarith

/-- **`#124.16b` (Pure-`ℚ` Discrete Jensen Inequality on Phase Sums):** -/
theorem rat_pow_discrete_jensen_phase_sum {ι : Type*} (S : Finset ι) (N : ι → ℕ)
    {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {m : ℕ}
    (hmean : ∑ u ∈ S, N u ≤ S.card * m) :
    (S.card : ℚ) * r ^ m ≤ ∑ u ∈ S, r ^ (N u) := by
  have hsupp := Finset.sum_le_sum fun u (_ : u ∈ S) => rat_pow_supporting_line hr0 hr1 m (N u)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hsupp
  have hmeanQ : (∑ u ∈ S, (N u : ℚ)) ≤ (S.card : ℚ) * (m : ℚ) := by
    have : ((∑ u ∈ S, N u : ℕ) : ℚ) ≤ ((S.card * m : ℕ) : ℚ) := by exact_mod_cast hmean
    simpa only [Nat.cast_sum, Nat.cast_mul] using this
  have hdiff_le : (∑ u ∈ S, ((N u : ℚ) - (m : ℚ))) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; linarith
  have hslope_le : r ^ (m + 1) - r ^ m ≤ 0 := by
    rw [pow_succ]; nlinarith [pow_nonneg hr0 m]
  have hprod_nn : 0 ≤ (∑ u ∈ S, ((N u : ℚ) - (m : ℚ))) * (r ^ (m + 1) - r ^ m) :=
    mul_nonneg_of_nonpos_of_nonpos hdiff_le hslope_le
  linarith

/-- **`#124.16c` (Phase-Sum Monotone Sandwich in `ℚ`):** -/
theorem rat_pow_phase_sum_sandwich {ι : Type*} (S : Finset ι) (N : ι → ℕ)
    {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {m_lo m_hi : ℕ}
    (hbounds : ∀ u ∈ S, m_lo ≤ N u ∧ N u ≤ m_hi) :
    (S.card : ℚ) * r ^ m_hi ≤ ∑ u ∈ S, r ^ (N u) ∧
    ∑ u ∈ S, r ^ (N u) ≤ (S.card : ℚ) * r ^ m_lo := by
  have hanti : ∀ {a b : ℕ}, a ≤ b → r ^ b ≤ r ^ a := fun {a b} hab => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hr0 a) (pow_le_one₀ hr0 hr1)
  constructor
  · calc (S.card : ℚ) * r ^ m_hi
        = ∑ _u ∈ S, r ^ m_hi := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ S, r ^ (N u) := Finset.sum_le_sum fun u hu => hanti (hbounds u hu).2
  · calc ∑ u ∈ S, r ^ (N u)
        ≤ ∑ _u ∈ S, r ^ m_lo := Finset.sum_le_sum fun u hu => hanti (hbounds u hu).1
      _ = (S.card : ℚ) * r ^ m_lo := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **`#124.16d` (Pure-`ℚ` Binomial vs. Inverse Bounds):**
    `(1 - ρ)^n * (1 + n * ρ) ≤ 1` and `(1 - ρ)^n * (1 + ρ)^n ≤ 1` for `0 ≤ ρ ≤ 1`. -/
theorem rat_binomial_vs_inverse_bound {ρ : ℚ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (n : ℕ) :
    (1 - ρ) ^ n * (1 + (n : ℚ) * ρ) ≤ 1 ∧ (1 - ρ) ^ n * (1 + ρ) ^ n ≤ 1 := by
  refine ⟨?_, ?_⟩
  · induction n with
    | zero => simp
    | succ k ih =>
      have h1ρ : 0 ≤ 1 - ρ := by linarith
      have hpow : 0 ≤ (1 - ρ) ^ k := pow_nonneg h1ρ k
      have halg : (1 - ρ) ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℚ) * ρ) =
          (1 - ρ) ^ k * (1 + (k : ℚ) * ρ) - (1 - ρ) ^ k * (((k : ℚ) + 1) * ρ ^ 2) := by
        rw [pow_succ]; push_cast; ring
      have hsub_nn : 0 ≤ (1 - ρ) ^ k * (((k : ℚ) + 1) * ρ ^ 2) := by positivity
      linarith
  · rw [← mul_pow, show (1 - ρ) * (1 + ρ) = 1 - ρ ^ 2 by ring]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)

end

#print axioms following_wave_quotient_pos
#print axioms wOpenInteriorCount_shift_periodic
#print axioms wOpenInteriorCount_full_period_pos_rem
#print axioms wOpenInteriorCount_exact_multiple
#print axioms wOpenInteriorCount_sum_all_residues
#print axioms wOpenInteriorCount_sum_unit_lanes_eq_cum_admissible
#print axioms wAdmissiblePhases_mirror_involution
#print axioms wAdmissiblePhases_card_prime
#print axioms wAdmissiblePhases_card_coprime_mul
#print axioms wAdmissiblePhases_card_squarefree_prod
#print axioms gate1SingularSeriesQ_eq_crt_density
#print axioms gate1SingularSeriesQ_disjoint_union
#print axioms gate1SingularSeriesQ_twin_desync_factorization
#print axioms gate1SingularSeriesQ_insert_monotone
#print axioms u30_zero_fiber_exact_cofactor
#print axioms u30_zero_fiber_mirror_identity
#print axioms rat_pow_supporting_line
#print axioms rat_pow_discrete_jensen_phase_sum
#print axioms rat_pow_phase_sum_sandwich
#print axioms rat_binomial_vs_inverse_bound

end ExactFlickerTheorem.LegendreClosure.Gate1WPhaseTemplates
