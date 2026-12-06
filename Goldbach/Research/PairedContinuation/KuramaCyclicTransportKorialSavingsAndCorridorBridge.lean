module

public import LimitsAndBounds.CompositeKnowledgeRules
public import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaCyclicTransportKorialSavingsAndCorridorBridge

open scoped BigOperators

@[expose] public section

/-!
# `28-M2b1` — Kurama Cyclic Transport, Korial Cubic Savings Bank, Moving Horizon & Compact Corridor
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`, Pillar 20), promoting Astra's sealed Phase 4 modules:
1. Six-phase cyclic norm `3 * x ^ 2 ≤ 4 * (x ^ 2 - x * y + y ^ 2)` (`ℤ`/`ℚ`), leave-one-out, nine-lane
   receiver, five-window telescoping, `c = 5027/5000` (`> 2879/1000000`), & `5,400`-shell anchor floor;
2. Constructive roughness, `433` discarded-event primality/first-owner, & strict-head cubic savings bank;
3. `#013` peeled superwave `T * (A * K') + s * A + r`, physical `6q` tile conservation (`physical_six_q`),
   moving cubic horizon, compact `R' = 487,410` corridor witness, & formal `LMT-GUARD-14`.
-/

-- SECTION 1: CYCLIC TRANSPORT, NINE-LANE RECEIVER, BLOCK TELESCOPING & `5,400`-SHELL ANCHOR

/-- Integer quadratic form of the six-phase cyclic receiver, coordinate bounds, & six-shift invariance. -/
def cyclicQ3 (x y : ℤ) : ℤ := 4 * (x ^ 2 - x * y + y ^ 2)
theorem cyclicQ3_first_coordinate (x y : ℤ) : 3 * x ^ 2 ≤ 4 * (x ^ 2 - x * y + y ^ 2) := by nlinarith [sq_nonneg (x - 2 * y)]
theorem cyclicQ3_first_coordinate_rat (x y : ℚ) : 3 * x ^ 2 ≤ 4 * (x ^ 2 - x * y + y ^ 2) := by nlinarith [sq_nonneg (x - 2 * y)]
theorem cyclicQ3_invariants (x y : ℤ) :
    0 ≤ cyclicQ3 x y ∧ 3 * y ^ 2 ≤ cyclicQ3 x y ∧
    cyclicQ3 x y = cyclicQ3 y (y - x) ∧ cyclicQ3 x y = cyclicQ3 (y - x) (-x) ∧
    cyclicQ3 x y = cyclicQ3 (-x) (-y) ∧ cyclicQ3 x y = cyclicQ3 (-y) (x - y) ∧
    cyclicQ3 x y = cyclicQ3 (x - y) x := by
  unfold cyclicQ3
  exact ⟨by nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y],
    by nlinarith [sq_nonneg (2 * x - y)], by ring, by ring, by ring, by ring, by ring⟩
theorem cyclic_leave_one_out {α : Type*} [DecidableEq α] (A : Finset α) (n : α) (t : α → ℤ) (hn : n ∈ A) :
    (((A.card - 1 : ℕ) : ℤ) * t n - ∑ a ∈ A.erase n, t a) = (A.card : ℤ) * t n - ∑ a ∈ A, t a := by
  have hc : ((A.card - 1 : ℕ) : ℤ) + 1 = (A.card : ℤ) := by exact_mod_cast Nat.sub_add_cancel (Finset.card_pos.mpr ⟨n, hn⟩)
  rw [← Finset.sum_erase_add A t hn, ← hc]; ring

/-- Nine-lane Kurama share (`1` whole, `2` pronic/chiral half, `4` intersection) & imbalance receiver. -/
def kuramaLaneShare (i : Fin 9) : ℕ := if i.1 = 0 then 1 else if i.1 ≤ 4 then 2 else 4
theorem kuramaLaneShare_cases (i : Fin 9) :
    kuramaLaneShare i = 1 ∨ kuramaLaneShare i = 2 ∨ kuramaLaneShare i = 4 := by
  unfold kuramaLaneShare; by_cases h0 : i.1 = 0
  · simp [h0]
  · by_cases h4 : i.1 ≤ 4 <;> simp [h0, h4]
theorem kurama_nine_lane_share_imbalance (C S wholeUpper : ℚ) (laneLower laneActual : Fin 9 → ℚ)
    (hwhole : C * S ≤ wholeUpper) (hlane : ∀ i, laneLower i ≤ laneActual i) :
    ∀ i : Fin 9, C * S + ((kuramaLaneShare i : ℚ) * laneLower i - wholeUpper) ≤
      (kuramaLaneShare i : ℚ) * laneActual i := fun i => by
  have hs : (0 : ℚ) ≤ (kuramaLaneShare i : ℚ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hs (sub_nonneg.mpr (hlane i))]

/-- Consecutive prefix-difference telescoping and native five-window `(1, 2, 1, -1, -2)` lift. -/
theorem consecutive_head_prefix_telescope (f : ℕ → ℤ) (A B : ℕ) (hAB : A ≤ B) :
    (∑ a ∈ Finset.Ico A B, (f (a + 1) - f a)) = f B - f A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih => rw [Finset.sum_Ico_succ_top hAB, ih]; ring
theorem five_window_head_telescope (F : Fin 5 → ℕ → ℤ) (A B : ℕ) (hAB : A ≤ B) :
    (∑ a ∈ Finset.Ico A B, ((F 0 (a + 1) - F 0 a) + 2 * (F 1 (a + 1) - F 1 a) +
       (F 2 (a + 1) - F 2 a) - (F 3 (a + 1) - F 3 a) - 2 * (F 4 (a + 1) - F 4 a))) =
    (F 0 B - F 0 A) + 2 * (F 1 B - F 1 A) + (F 2 B - F 2 A) - (F 3 B - F 3 A) - 2 * (F 4 B - F 4 A) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    consecutive_head_prefix_telescope (F 0) A B hAB, consecutive_head_prefix_telescope (F 1) A B hAB,
    consecutive_head_prefix_telescope (F 2) A B hAB, consecutive_head_prefix_telescope (F 3) A B hAB,
    consecutive_head_prefix_telescope (F 4) A B hAB]

/-- Exact rational telescoping mean threshold at `c = 5027 / 5000 = 1.0054` (`> +0.002879`). -/
theorem full_block_source_threshold :
    (5027 / 5000 : ℚ) = 10054 / 10000 ∧
    (7 : ℚ) / 30 - (59 : ℚ) / 20 * 2 * (6573568213 / 31250000000000 : ℚ) *
      (((5027 / 5000 : ℚ) ^ 2 + 1) / ((5027 / 5000 : ℚ) ^ 2 - 1)) > 2879 / 1000000 := by
  constructor <;> norm_num

/-- Certified product-price lower bound plus dyadic tick comparison yields the integer floor. -/
theorem dyadic_tick_product_bridge (m n k scale value S log2hi P₁ P₂ P₃ P₆ : ℕ)
    (hbit : m * log2hi ≤ scale * value * S) (hlog : 1 ≤ log2hi)
    (hprice : 2 ^ ((scale * value * S) * n) * (P₁ * P₆ ^ 2) ^ k ≤ (P₂ * P₃ ^ 2) ^ k) :
    2 ^ (m * n) * (P₁ * P₆ ^ 2) ^ k ≤ (P₂ * P₃ ^ 2) ^ k := by
  have hm : m * n ≤ (m * log2hi) * n :=
    calc m * n = (m * n) * 1 := (Nat.mul_one _).symm
      _ ≤ (m * n) * log2hi := Nat.mul_le_mul_left _ hlog
      _ = (m * log2hi) * n := by ring
  exact (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by norm_num) (hm.trans (Nat.mul_le_mul_right n hbit)))).trans hprice
private theorem le_of_pow_four_le {a b : ℕ} (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
  by_contra hgt; have hlt : b < a := Nat.lt_of_not_ge hgt; have ha : 0 < a := lt_of_le_of_lt (Nat.zero_le b) hlt
  have h2 : b * b < a * a := lt_of_le_of_lt (Nat.mul_le_mul_left b hlt.le) (Nat.mul_lt_mul_of_pos_right hlt ha)
  have h4 : (b * b) * (b * b) < (a * a) * (a * a) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (b * b) h2.le) (Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos ha ha))
  have ha4 : a ^ 4 = (a * a) * (a * a) := by ring
  have hb4 : b ^ 4 = (b * b) * (b * b) := by ring
  linarith

/-- Exact `5,400`-shell block multiplicative anchor floor `(P₂ * P₃ ^ 2) ^ 250 ≥ 2 ^ (601 * n) * (P₁ * P₆ ^ 2) ^ 250`. -/
theorem block_5400_multiplicative_anchor_floor (n P₁ P₂ P₃ P₆ : ℕ) :
    (2 ^ (601 * n) * (P₁ * P₆ ^ 2) ^ 250 ≤ (P₂ * P₃ ^ 2) ^ 250 ↔
      2 ^ (2404 * n) * (P₁ * P₆ ^ 2) ^ 1000 ≤ (P₂ * P₃ ^ 2) ^ 1000) ∧
    (∀ scale value S log2hi : ℕ, 601 * log2hi ≤ scale * value * S → 1 ≤ log2hi →
      2 ^ ((scale * value * S) * n) * (P₁ * P₆ ^ 2) ^ 250 ≤ (P₂ * P₃ ^ 2) ^ 250 →
      2 ^ (601 * n) * (P₁ * P₆ ^ 2) ^ 250 ≤ (P₂ * P₃ ^ 2) ^ 250) ∧
    (0 < P₁ → 0 < P₆ → 2 ^ (601 * n) * (P₁ * P₆ ^ 2) ^ 250 ≤ (P₂ * P₃ ^ 2) ^ 250 →
      (2 : ℚ) ^ (601 * n) ≤ (((P₂ : ℚ) * (P₃ : ℚ) ^ 2) / ((P₁ : ℚ) * (P₆ : ℚ) ^ 2)) ^ 250) := by
  have hlhs : (2 ^ (601 * n) * (P₁ * P₆ ^ 2) ^ 250) ^ 4 = 2 ^ (2404 * n) * (P₁ * P₆ ^ 2) ^ 1000 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show 601 * n * 4 = 2404 * n by ring, show 250 * 4 = 1000 by norm_num]
  have hrhs : ((P₂ * P₃ ^ 2) ^ 250) ^ 4 = (P₂ * P₃ ^ 2) ^ 1000 := by rw [← pow_mul, show 250 * 4 = 1000 by norm_num]
  refine ⟨⟨fun h => by rw [← hlhs, ← hrhs]; exact Nat.pow_le_pow_left h 4,
      fun h => le_of_pow_four_le (by rw [hlhs, hrhs]; exact h)⟩,
    fun scale value S log2hi hbit hlog hprice =>
      dyadic_tick_product_bridge 601 n 250 scale value S log2hi P₁ P₂ P₃ P₆ hbit hlog hprice,
    fun hP1 hP6 hnat => ?_⟩
  have hden : (0 : ℚ) < ((P₁ : ℚ) * (P₆ : ℚ) ^ 2) ^ 250 :=
    pow_pos (mul_pos (Nat.cast_pos.mpr hP1) (pow_pos (Nat.cast_pos.mpr hP6) 2)) 250
  rw [div_pow, le_div_iff₀ hden]
  have hq : ((2 ^ (601 * n) * (P₁ * P₆ ^ 2) ^ 250 : ℕ) : ℚ) ≤ (((P₂ * P₃ ^ 2) ^ 250 : ℕ) : ℚ) := by exact_mod_cast hnat
  push_cast at hq; linarith

-- SECTION 2: ROUGHNESS, `433` DISCARDED-EVENT EQUIVALENCE & STRICT-HEAD CUBIC SAVINGS BANK

/-- Constructive square-cutoff roughness and pre-edge discard predicates attached to cofactors. -/
def roughAt (X b : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ b → X ≤ p
def discardedBefore (X b : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p < X ∧ p ∣ b
theorem roughAt_iff_not_discardedBefore (X b : ℕ) : roughAt X b ↔ ¬ discardedBefore X b :=
  ⟨fun hr ⟨p, pp, plt, hit⟩ => not_le_of_gt plt (hr p pp hit),
   fun hnd p pp hit => by by_contra hlt; exact hnd ⟨p, pp, Nat.lt_of_not_ge hlt, hit⟩⟩
instance decDiscardedBefore (X b : ℕ) : Decidable (discardedBefore X b) :=
  decidable_of_iff (0 < ((Finset.range X).filter (fun p => p.Prime ∧ p ∣ b)).card) (by
    simp only [discardedBefore, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨p, hlt, hp, hd⟩ => ⟨p, hp, hlt, hd⟩, fun ⟨p, hp, hlt, hd⟩ => ⟨p, hlt, hp, hd⟩⟩)
instance decRoughAt (X b : ℕ) : Decidable (roughAt X b) :=
  decidable_of_iff (¬ discardedBefore X b) (roughAt_iff_not_discardedBefore X b).symm
private theorem first_strike_of_composite {q : ℕ} (hq : 2 ≤ q) (hcomp : ¬ q.Prime) :
    ∃ a : ℕ, a.Prime ∧ a ≤ q.sqrt ∧ a ∣ q :=
  ⟨q.minFac, Nat.minFac_prime (by linarith),
    Nat.le_sqrt.mpr (by simpa only [pow_two] using Nat.minFac_sq_le_self (by linarith) hcomp), Nat.minFac_dvd q⟩
/-- Prime characterization in `[X, X ^ 2)`, exact `433` bank equivalence, & first-owner rule. -/
theorem rough_bank_is_prime {X b : ℕ} (hX : 2 ≤ X) (hlo : X ≤ b) (hhi : b < X * X)
    (rough : roughAt X b) : b.Prime := by
  by_contra composite; obtain ⟨p, pp, root, hit⟩ := first_strike_of_composite (hX.trans hlo) composite
  have sq := Nat.mul_le_mul (rough p pp hit) (rough p pp hit); have psq := Nat.le_sqrt.mp root; linarith
theorem bank_prime_iff_not_discarded {X b : ℕ} (hX : 2 ≤ X) (hlo : X ≤ b) (hhi : b < X * X) :
    b.Prime ↔ ¬ discardedBefore X b :=
  ⟨fun bp ⟨p, pp, small, hit⟩ => by have eq := (Nat.prime_dvd_prime_iff_eq pp bp).mp hit; linarith,
   fun clear => rough_bank_is_prime hX hlo hhi ((roughAt_iff_not_discardedBefore X b).mpr clear)⟩
theorem discarded_433_iff_prime {b : ℕ} (hlo : 433 ≤ b) (hhi : b ≤ 187241) :
    ¬ discardedBefore 433 b ↔ b.Prime :=
  (bank_prime_iff_not_discarded (by norm_num) hlo (by nlinarith : b < 433 * 433)).symm
theorem minFac_of_ordered_primes {a b : ℕ} (ap : a.Prime) (bp : b.Prime) (hab : a ≤ b) :
    Nat.minFac (a * b) = a := by
  have hle : Nat.minFac (a * b) ≤ a := Nat.minFac_le_of_dvd ap.two_le (dvd_mul_right a b)
  have hne : a * b ≠ 1 := by nlinarith [ap.two_le, bp.two_le]
  have hge : a ≤ Nat.minFac (a * b) := ((Nat.le_minFac).2 (by
    intro p pp hit; rcases (Nat.Prime.dvd_mul pp).mp hit with hpa | hpb
    · exact (Nat.prime_dvd_prime_iff_eq pp ap).mp hpa ▸ le_refl a
    · exact hab.trans ((Nat.prime_dvd_prime_iff_eq pp bp).mp hpb ▸ le_refl b))).resolve_left hne
  exact le_antisymm hle hge
theorem discarded_433_first_owner {a b : ℕ} (ap : a.Prime) (ha : 2311 ≤ a) (hab : a ≤ b) (hhi : b ≤ 187241) :
    Nat.minFac (a * b) = a ↔ ¬ discardedBefore 433 b := by
  rw [discarded_433_iff_prime (by linarith) hhi]
  refine ⟨fun hmin => ?_, fun bp => minFac_of_ordered_primes ap bp hab⟩
  by_contra bcomp; obtain ⟨p, pp, root, hit⟩ := first_strike_of_composite (by linarith : 2 ≤ b) bcomp
  have psq : p * p ≤ b := Nat.le_sqrt.mp root; have plt : p < a := by nlinarith [pp.two_le]
  have ple : Nat.minFac (a * b) ≤ p := Nat.minFac_le_of_dvd pp.two_le (dvd_mul_of_dvd_right hit a); linarith

/-- Subcubic rough composites are unique sorted semiprimes from the old prime bank `[X, X ^ 2)`. -/
theorem rough_cubic_composite_two_bank_primes {X n : ℕ} (hX : 2 ≤ X) (hlo : X * X ≤ n) (hhi : n < X * X * X)
    (rough : roughAt X n) (composite : ¬ n.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ X ≤ a ∧ a ≤ b ∧ b < X * X ∧ n = a * b := by
  obtain ⟨a, ap, root, ⟨b, eq⟩⟩ := first_strike_of_composite (by nlinarith [hX] : 2 ≤ n) composite
  have age : X ≤ a := rough a ap ⟨b, eq⟩
  have aleb : a ≤ b := (Nat.mul_le_mul_left_iff ap.pos).mp (by simpa only [eq] using Nat.le_sqrt.mp root)
  have blt : b < X * X := (Nat.mul_lt_mul_left (lt_of_lt_of_le (by norm_num : 0 < 2) hX)).mp
    (lt_of_le_of_lt (Nat.mul_le_mul_right b age) (by simpa only [eq, mul_assoc] using hhi : a * b < X * (X * X)))
  have brough : roughAt X b := fun p pp hit => rough p pp (dvd_trans hit ⟨a, by rw [eq]; ring⟩)
  exact ⟨a, b, ap, rough_bank_is_prime hX (age.trans aleb) blt brough, age, aleb, blt, eq⟩
theorem ordered_prime_pair_unique {n a b c d : ℕ} (ap : a.Prime) (_bp : b.Prime) (cp : c.Prime) (dp : d.Prime)
    (hab : a ≤ b) (hcd : c ≤ d) (hn1 : n = a * b) (hn2 : n = c * d) : a = c ∧ b = d := by
  rcases (Nat.Prime.dvd_mul ap).mp (show a ∣ c * d by rw [← hn2, hn1]; exact ⟨b, by ring⟩) with hac | had
  · have ac := (Nat.prime_dvd_prime_iff_eq ap cp).mp hac; subst c
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ap.pos (by rw [← hn1, hn2])⟩
  · have ad := (Nat.prime_dvd_prime_iff_eq ap dp).mp had; subst d
    have bc : b = c := Nat.eq_of_mul_eq_mul_left ap.pos (by rw [← hn1, hn2, mul_comm])
    have ac : a = c := by linarith
    exact ⟨ac, by simpa [ac] using bc⟩

def phaseFourPrimeBank (X : ℕ) : Finset ℕ := (Finset.Ico X (X * X)).filter Nat.Prime
def phaseFourRoughWindow (X L U : ℕ) : Finset ℕ := (Finset.Ioc L U).filter (roughAt X)
def phaseFourPairWindow (X L U : ℕ) : Finset (ℕ × ℕ) :=
  (phaseFourPrimeBank X ×ˢ phaseFourPrimeBank X).filter (fun ab => ab.1 ≤ ab.2 ∧ L < ab.1 * ab.2 ∧ ab.1 * ab.2 ≤ U)
def phaseFourRawCofWindow (X a L U : ℕ) : Finset ℕ :=
  (Finset.Ico X (X * X)).filter (fun b => a ≤ b ∧ L < a * b ∧ a * b ≤ U)

/-- Strict-head cubic savings-bank bijection, injectivity, & exact discarded-cofactor prime debit. -/
theorem phaseFour_pair_image_eq_composite (X L U : ℕ) (hX : 2 ≤ X) (hL : X * X ≤ L) (hU : U < X * X * X) :
    (phaseFourPairWindow X L U).image (fun ab => ab.1 * ab.2) =
      (phaseFourRoughWindow X L U).filter (fun n => ¬ n.Prime) := by
  ext n; constructor
  · intro hn; obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hprod, _, hlow, hup⟩ := Finset.mem_filter.mp hp; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
    obtain ⟨hai, ap⟩ := Finset.mem_filter.mp ha; obtain ⟨hbi, bp⟩ := Finset.mem_filter.mp hb
    have hr : roughAt X (a * b) := fun p pp hit => by
      rcases (Nat.Prime.dvd_mul pp).mp hit with hpa | hpb
      · exact (Nat.prime_dvd_prime_iff_eq pp ap).mp hpa ▸ (Finset.mem_Ico.mp hai).1
      · exact (Nat.prime_dvd_prime_iff_eq pp bp).mp hpb ▸ (Finset.mem_Ico.mp hbi).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlow, hup⟩, hr⟩,
      Nat.not_prime_mul ap.ne_one bp.ne_one⟩
  · intro hn; obtain ⟨hrw, nonprime⟩ := Finset.mem_filter.mp hn
    obtain ⟨hi, rough⟩ := Finset.mem_filter.mp hrw; obtain ⟨hlow, hup⟩ := Finset.mem_Ioc.mp hi
    obtain ⟨a, b, ap, bp, haX, hab, hbhi, heq⟩ := rough_cubic_composite_two_bank_primes hX
      (hL.trans (Nat.le_of_lt hlow)) (lt_of_le_of_lt hup hU) rough nonprime
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨haX, lt_of_le_of_lt hab hbhi⟩, ap⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨haX.trans hab, hbhi⟩, bp⟩⟩,
      hab, heq ▸ hlow, heq ▸ hup⟩, heq.symm⟩
theorem phaseFour_pair_product_injective (X L U : ℕ) :
    Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2) (phaseFourPairWindow X L U : Set (ℕ × ℕ)) := by
  rintro ⟨a, b⟩ hx ⟨c, d⟩ hy heq
  obtain ⟨hxp, hxa, _, _⟩ := Finset.mem_filter.mp hx; obtain ⟨hyp, hyc, _, _⟩ := Finset.mem_filter.mp hy
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hxp; obtain ⟨hc, hd⟩ := Finset.mem_product.mp hyp
  obtain ⟨hac, hbd⟩ := ordered_prime_pair_unique (Finset.mem_filter.mp ha).2
    (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2 hxa hyc rfl heq
  exact Prod.ext hac hbd
theorem phaseFour_prime_count_eq_rough_sub_pairs (X L U : ℕ) (hX : 2 ≤ X) (hL : X * X ≤ L) (hU : U < X * X * X) :
    ((phaseFourRoughWindow X L U).filter Nat.Prime).card =
      (phaseFourRoughWindow X L U).card - (phaseFourPairWindow X L U).card := by
  have himage := Finset.card_image_of_injOn (phaseFour_pair_product_injective X L U)
  rw [phaseFour_pair_image_eq_composite X L U hX hL hU] at himage
  have hsplit := Finset.card_filter_add_card_filter_not (s := phaseFourRoughWindow X L U) Nat.Prime
  rw [← himage, ← hsplit]; exact (Nat.add_sub_cancel_right _ _).symm
theorem phaseFour_pair_count_eq_cofactor_sum (X L U : ℕ) :
    (phaseFourPairWindow X L U).card =
      ∑ a ∈ phaseFourPrimeBank X, ((phaseFourPrimeBank X).filter (fun b => a ≤ b ∧ L < a * b ∧ a * b ≤ U)).card := by
  simp only [phaseFourPairWindow, Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_product]
theorem phaseFour_cofactor_debit_eq_raw_sub_discarded (X a L U : ℕ) (hX : 2 ≤ X) :
    ((phaseFourPrimeBank X).filter (fun b => a ≤ b ∧ L < a * b ∧ a * b ≤ U)).card =
      (phaseFourRawCofWindow X a L U).card - ((phaseFourRawCofWindow X a L U).filter (discardedBefore X)).card := by
  have hkept : (phaseFourPrimeBank X).filter (fun b => a ≤ b ∧ L < a * b ∧ a * b ≤ U) =
      (phaseFourRawCofWindow X a L U).filter (fun b => ¬ discardedBefore X b) := by
    ext b; simp only [phaseFourPrimeBank, phaseFourRawCofWindow, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨⟨⟨hlo, hhi⟩, bp⟩, w⟩ => ⟨⟨⟨hlo, hhi⟩, w⟩, (bank_prime_iff_not_discarded hX hlo hhi).mp bp⟩,
      fun ⟨⟨⟨hlo, hhi⟩, w⟩, clr⟩ => ⟨⟨⟨hlo, hhi⟩, (bank_prime_iff_not_discarded hX hlo hhi).mpr clr⟩, w⟩⟩
  rw [hkept]
  have h := Finset.card_filter_add_card_filter_not (s := phaseFourRawCofWindow X a L U) (discardedBefore X)
  rw [← h]; exact (Nat.add_sub_cancel_left _ _).symm
theorem phaseFour_prime_count_exact_discarded_debit (X L U : ℕ) (hX : 2 ≤ X) (hL : X * X ≤ L) (hU : U < X * X * X) :
    ((phaseFourRoughWindow X L U).filter Nat.Prime).card =
      (phaseFourRoughWindow X L U).card -
        ∑ a ∈ phaseFourPrimeBank X,
          ((phaseFourRawCofWindow X a L U).card - ((phaseFourRawCofWindow X a L U).filter (discardedBefore X)).card) := by
  rw [phaseFour_prime_count_eq_rough_sub_pairs X L U hX hL hU, phaseFour_pair_count_eq_cofactor_sum]; congr 1
  exact Finset.sum_congr rfl fun a _ => phaseFour_cofactor_debit_eq_raw_sub_discarded X a L U hX

-- SECTION 3: PEELED SUPERWAVE, PHYSICAL `6q` TILE, MOVING HORIZON & COMPACT CORRIDOR

/-- The `#013` peeled superwave retains slot, quotient, remainder, and phase transport. -/
theorem peeled_superwave_coordinates (A K' T s r q : ℕ)
    (hs : s < K') (hr : r < A) (hq : 0 < q) (hsource : q ∣ A * K') :
    let t := T * K' + s; let x := t * A + r; let u := x / q; let rem := x % q
    t = T * K' + s ∧ x = T * (A * K') + (s * A + r) ∧ s * A + r < A * K' ∧
      x = q * u + rem ∧ rem < q ∧ r < A ∧ s < K' ∧
      rem = (s * A + r) % q ∧ u = T * (A * K' / q) + (s * A + r) / q := by
  dsimp only; have hx : (T * K' + s) * A + r = T * (A * K') + (s * A + r) := by ring
  have hslot : s * A + r < A * K' := by nlinarith [Nat.mul_le_mul_right A (Nat.succ_le_of_lt hs), hr]
  obtain ⟨m, hm⟩ := hsource
  have hxm : (T * K' + s) * A + r = (s * A + r) + q * (T * m) := by rw [hx, hm]; ring
  have hrem : ((T * K' + s) * A + r) % q = (s * A + r) % q := by rw [hxm, Nat.add_mul_mod_self_left]
  have hu : ((T * K' + s) * A + r) / q = T * (A * K' / q) + (s * A + r) / q := by
    rw [hxm, Nat.add_mul_div_left _ _ hq, hm, Nat.mul_div_cancel_left m hq, Nat.add_comm]
  exact ⟨rfl, hx, hslot, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ hq, hr, hs, hrem, hu⟩

/-- Period-`6` zero-mean cancellation on complete `6`-blocks & complete physical `6q` tiles. -/
theorem raw_complete_six_phase_zero (f : ℕ → ℤ) (hperiod : ∀ j, f (j + 6) = f j)
    (hzero : ∑ j ∈ Finset.range 6, f j = 0) (T : ℕ) :
    ∑ j ∈ Finset.Ico (6 * T) (6 * (T + 1)), f j = 0 := by
  have shift : ∀ j, f (6 * T + j) = f j := fun j => by
    induction T with
    | zero => simp
    | succ T ih => rw [show 6 * (T + 1) + j = 6 * T + j + 6 by ring, hperiod, ih]
  calc ∑ j ∈ Finset.Ico (6 * T) (6 * (T + 1)), f j
      = ∑ j ∈ Finset.range 6, f (6 * T + j) := by
          simpa only [Nat.Ico_zero_eq_range, zero_add, show 6 * (T + 1) = 6 + 6 * T by ring]
            using (Finset.sum_Ico_add f 0 6 (6 * T)).symm
    _ = ∑ j ∈ Finset.range 6, f j := Finset.sum_congr rfl fun j _ => shift j
    _ = 0 := hzero
theorem physical_complete_six_q_raw_zero (f : ℕ → ℤ) (hperiod : ∀ j, f (j + 6) = f j)
    (hzero : ∑ j ∈ Finset.range 6, f j = 0) (q T : ℕ) (hq : 0 < q) :
    (∑ x ∈ Finset.Ico (6 * q * T) (6 * q * (T + 1)), if q ∣ x then f (x / q) else 0) = 0 := by
  rw [← Finset.sum_filter]
  have bij : (∑ k ∈ Finset.Ico (6 * T) (6 * (T + 1)), f k) =
      ∑ x ∈ (Finset.Ico (6 * q * T) (6 * q * (T + 1))).filter (fun x => q ∣ x), f (x / q) := by
    refine Finset.sum_bij (fun k _ => q * k) ?_ (fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left hq eq) ?_
      (fun k _ => by simp [Nat.mul_div_cancel_left _ hq])
    · intro k hk; have hk' := Finset.mem_Ico.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨by nlinarith [Nat.mul_le_mul_left q hk'.1], by nlinarith [(Nat.mul_lt_mul_left hq).mpr hk'.2]⟩,
        dvd_mul_right q k⟩
    · intro x hx; have hx' := Finset.mem_filter.mp hx; have hb := Finset.mem_Ico.mp hx'.1
      have heq : q * (x / q) = x := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hx'.2
      exact ⟨x / q, Finset.mem_Ico.mpr ⟨by nlinarith [hb.1, heq, hq], by nlinarith [hb.2, heq, hq]⟩, heq⟩
  exact bij.symm.trans (raw_complete_six_phase_zero f hperiod hzero T)
theorem physical_six_q (f : ℕ → ℤ) (hperiod : ∀ j, f (j + 6) = f j)
    (hzero : ∑ j ∈ Finset.range 6, f j = 0) (q T : ℕ) (hq : 0 < q)
    (rawSliver discardComplete discardSliver : ℤ) :
    (∑ x ∈ Finset.Ico (6 * q * T) (6 * q * (T + 1)), if q ∣ x then f (x / q) else 0) = 0 ∧
    (∑ k ∈ Finset.Ico (6 * T) (6 * (T + 1)), if q ∣ q * k then f ((q * k) / q) else 0) = 0 ∧
    ((∑ x ∈ Finset.Ico (6 * q * T) (6 * q * (T + 1)), if q ∣ x then f (x / q) else 0) + rawSliver) -
      (discardComplete + discardSliver) = rawSliver - discardComplete - discardSliver := by
  have hphys := physical_complete_six_q_raw_zero f hperiod hzero q T hq
  have hhits : (∑ k ∈ Finset.Ico (6 * T) (6 * (T + 1)), if q ∣ q * k then f ((q * k) / q) else 0) = 0 := by
    simpa only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hq]
      using raw_complete_six_phase_zero f hperiod hzero T
  exact ⟨hphys, hhits, by rw [hphys]; ring⟩

/-- Nonempty two-axis tail forces the moving cubic horizon `W ^ 3 < U` and cofactor past `√W`. -/
theorem moving_horizon_cubic {W U : ℕ} (hW : 0 < W) (h : W * W ≤ U / (W + 1)) : W ^ 3 < U := by
  have hmul : W * W * (W + 1) ≤ U := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ W)).mp h; nlinarith
theorem moving_horizon_cofactor_past_sqrt {W U : ℕ} (hW : 3 ≤ W) (h : W * W ≤ U / (W + 1)) :
    Nat.sqrt W < U / ((W + 1) * (W + 1)) := by
  have hmul : W * W * (W + 1) ≤ U := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ W)).mp h
  have hsub : W - 1 + 1 = W := Nat.sub_add_cancel (by linarith : 1 ≤ W)
  have hcof : W - 1 ≤ U / ((W + 1) * (W + 1)) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.zero_lt_succ W) (Nat.zero_lt_succ W))).2 (by nlinarith)
  have hsub3 : W - 3 + 3 = W := Nat.sub_add_cancel hW
  exact lt_of_lt_of_le (Nat.sqrt_lt.mpr (by nlinarith [Nat.zero_le ((W - 3) * W)])) hcof

/-- Compact `R' = 487,410` corridor witness (`u ∈ [200, 220]`), base escape `211`, LPF shadowing `29 ≠ 211`, & `LMT-GUARD-14`. -/
def corridorDivisor (u : ℕ) : ℕ :=
  if 2 ∣ u then 2 else if 3 ∣ u then 3 else if 5 ∣ u then 5 else
  if 7 ∣ u then 7 else if 11 ∣ u then 11 else 211
theorem corridor_divisor_schedule {u : ℕ} (hu : 200 ≤ u ∧ u ≤ 220) :
    2 ≤ corridorDivisor u ∧ corridorDivisor u ≤ 211 ∧ corridorDivisor u ∣ u ∧ corridorDivisor u ∣ 487410 := by
  obtain ⟨hlo, hhi⟩ := hu; interval_cases u <;> norm_num [corridorDivisor]
theorem compact_corridor_all_composite {k u : ℕ} (hk : 1 ≤ k) (hu : 200 ≤ u ∧ u ≤ 220) :
    ¬ (487410 * k + u).Prime := by
  obtain ⟨h2, hbound, hit, hstride⟩ := corridor_divisor_schedule hu; intro prime
  rcases prime.eq_one_or_self_of_dvd (corridorDivisor u) (dvd_add (dvd_mul_of_dvd_left hstride k) hit) with one | self
  · linarith
  · have hlt : corridorDivisor u < 487410 * k + u := by nlinarith [hk, hu.1]
    linarith
theorem compact_corridor_base_escape : (211 : ℕ).Prime := by norm_num
theorem compact_corridor_owner_change :
    211 ∣ 487410 * 3 + 211 ∧ Nat.minFac (487410 * 3 + 211) = 29 ∧ Nat.minFac (487410 * 3 + 211) ≠ 211 := by norm_num
theorem lmt_guard_14_corridor_shadowing_and_moving_horizon :
    (487410 = 210 * 11 * 211 ∧ 19 * 487410 = 9260790) ∧
    ((∀ k u : ℕ, 1 ≤ k → 200 ≤ u ∧ u ≤ 220 → ¬ (487410 * k + u).Prime) ∧ (211 : ℕ).Prime ∧
      211 ∣ 487410 * 3 + 211 ∧ Nat.minFac (487410 * 3 + 211) = 29 ∧ Nat.minFac (487410 * 3 + 211) ≠ 211) ∧
    (∀ f : ℕ → ℤ, (∀ j, f (j + 6) = f j) → (∑ j ∈ Finset.range 6, f j = 0) →
      ∀ q T : ℕ, 0 < q → ∀ rawSliver discardComplete discardSliver : ℤ,
        ((∑ x ∈ Finset.Ico (6 * q * T) (6 * q * (T + 1)), if q ∣ x then f (x / q) else 0) + rawSliver) -
          (discardComplete + discardSliver) = rawSliver - discardComplete - discardSliver) ∧
    (∀ W U : ℕ, 3 ≤ W → W * W ≤ U / (W + 1) → W ^ 3 < U ∧ Nat.sqrt W < U / ((W + 1) * (W + 1))) :=
  ⟨by norm_num,
   ⟨fun _ _ hk hu => compact_corridor_all_composite hk hu, compact_corridor_base_escape, compact_corridor_owner_change⟩,
   fun f hp hz q T hq rs dc ds => (physical_six_q f hp hz q T hq rs dc ds).2.2,
   fun _ _ hW h => ⟨moving_horizon_cubic (by linarith) h, moving_horizon_cofactor_past_sqrt hW h⟩⟩

-- SECTION 4: COMPACT MASTER BUNDLE (`def`, NOT `abbrev`, FOR `.olean` HYGIENE)

/-- Compact `28-M2b1` Kurama cyclic transport, Korial savings bank, moving horizon & corridor bundle. -/
def KuramaCyclicTransportKorialCorridorBundle : Prop :=
  (∀ x y : ℤ, 3 * x ^ 2 ≤ 4 * (x ^ 2 - x * y + y ^ 2)) ∧
  (∀ x y : ℚ, 3 * x ^ 2 ≤ 4 * (x ^ 2 - x * y + y ^ 2)) ∧
  ((7 : ℚ) / 30 - (59 : ℚ) / 20 * 2 * (6573568213 / 31250000000000 : ℚ) *
      (((5027 / 5000 : ℚ) ^ 2 + 1) / ((5027 / 5000 : ℚ) ^ 2 - 1)) > 2879 / 1000000) ∧
  (∀ n P₁ P₂ P₃ P₆ : ℕ, 2 ^ (601 * n) * (P₁ * P₆ ^ 2) ^ 250 ≤ (P₂ * P₃ ^ 2) ^ 250 ↔
      2 ^ (2404 * n) * (P₁ * P₆ ^ 2) ^ 1000 ≤ (P₂ * P₃ ^ 2) ^ 1000) ∧
  (∀ b : ℕ, 433 ≤ b → b ≤ 187241 → (¬ discardedBefore 433 b ↔ b.Prime)) ∧
  (∀ X L U : ℕ, 2 ≤ X → X * X ≤ L → U < X * X * X →
    ((phaseFourRoughWindow X L U).filter Nat.Prime).card = (phaseFourRoughWindow X L U).card -
      ∑ a ∈ phaseFourPrimeBank X,
        ((phaseFourRawCofWindow X a L U).card - ((phaseFourRawCofWindow X a L U).filter (discardedBefore X)).card)) ∧
  (∀ A K' T s r q : ℕ, s < K' → r < A → 0 < q → q ∣ A * K' →
    (T * K' + s) * A + r = T * (A * K') + (s * A + r) ∧ ((T * K' + s) * A + r) % q = (s * A + r) % q) ∧
  (∀ f : ℕ → ℤ, (∀ j, f (j + 6) = f j) → (∑ j ∈ Finset.range 6, f j = 0) →
    ∀ q T : ℕ, 0 < q → (∑ x ∈ Finset.Ico (6 * q * T) (6 * q * (T + 1)), if q ∣ x then f (x / q) else 0) = 0) ∧
  (∀ W U : ℕ, 3 ≤ W → W * W ≤ U / (W + 1) → W ^ 3 < U ∧ Nat.sqrt W < U / ((W + 1) * (W + 1))) ∧
  ((∀ k u : ℕ, 1 ≤ k → 200 ≤ u ∧ u ≤ 220 → ¬ (487410 * k + u).Prime) ∧ (211 : ℕ).Prime ∧
    211 ∣ 487410 * 3 + 211 ∧ Nat.minFac (487410 * 3 + 211) = 29 ∧ Nat.minFac (487410 * 3 + 211) ≠ 211)
theorem kurama_cyclic_transport_korial_corridor_bundle : KuramaCyclicTransportKorialCorridorBundle :=
  ⟨cyclicQ3_first_coordinate, cyclicQ3_first_coordinate_rat, full_block_source_threshold.2,
   fun n P₁ P₂ P₃ P₆ => (block_5400_multiplicative_anchor_floor n P₁ P₂ P₃ P₆).1,
   fun _ hlo hhi => discarded_433_iff_prime hlo hhi, phaseFour_prime_count_exact_discarded_debit,
   fun A K' T s r q hs hr hq hsrc => by
     obtain ⟨_, hx, _, _, _, _, _, hrem, _⟩ := peeled_superwave_coordinates A K' T s r q hs hr hq hsrc
     exact ⟨hx, hrem⟩,
   fun f hp hz q T hq => physical_complete_six_q_raw_zero f hp hz q T hq,
   fun _ _ hW h => ⟨moving_horizon_cubic (by linarith) h, moving_horizon_cofactor_past_sqrt hW h⟩,
   lmt_guard_14_corridor_shadowing_and_moving_horizon.2.1⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaCyclicTransportKorialSavingsAndCorridorBridge
