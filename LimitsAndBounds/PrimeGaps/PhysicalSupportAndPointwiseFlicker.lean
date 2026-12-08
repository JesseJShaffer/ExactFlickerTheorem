module

public import LimitsAndBounds.PrimeGaps.TargetedWaveSegmentGeometry
public import FlickerWaveform.ExactFlicker
public import FlickerWaveform.ExactSpeciesBridge
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker

@[expose] public section

/-!
# Physical Support, Pointwise Square-Onset Flicker, Masked Tails, and Local Burau Caps

Canonical Stage-6 spine module (`#165`, Pillar 31) promoting pure-discrete `ℕ`/`ℤ` theorems:
wave-segment congruence duality (`Saito v26` + `S01`), window-free pointwise square-onset
flicker isolation (`Saito v27`), binary onset switches, exact masked physical tails (`S02`–`S03`),
generalized coupled support-capacity cuts (`S07`), all-`N` pronic 4-factor exclusion (`S_4 = 0`),
and the sharp local pure-`ℕ` Burau balanced-energy cap with attainment (`S09`).
-/

/-! ## Section 1: Wave-Segment Congruence Duality (`Saito v26` + `S01`) -/

private theorem above_ceil_mul (n q : ℕ) (hq : 0 < q) : n < q * (n / q + 1) := by
  calc n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
    _ < q * (n / q) + q := Nat.add_lt_add_left (Nat.mod_lt n hq) (q * (n / q))
    _ = q * (n / q + 1) := by rw [Nat.mul_add, Nat.mul_one]

private theorem least_multiple {n q k : ℕ} (hq : 0 < q) (h : n < q * k) : n / q + 1 ≤ k :=
  Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm]; exact h))

private theorem only_index {n L q k : ℕ} (hL : L < q)
    (lo : n < q * k) (hi : q * k ≤ n + L) : n / q + 1 = k := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le L) hL
  rcases eq_or_lt_of_le (least_multiple hq lo) with heq | hlt
  · exact heq
  · exfalso
    have hmul : q * (n / q + 1) + q ≤ q * k := by
      calc q * (n / q + 1) + q = q * (n / q + 1 + 1) := by ring
        _ ≤ q * k := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hlt)
    have hgt : n + L < q * k := by
      calc n + L < q * (n / q + 1) + L := Nat.add_lt_add_right (above_ceil_mul n q hq) L
        _ < q * (n / q + 1) + q := Nat.add_lt_add_left hL (q * (n / q + 1))
        _ ≤ q * k := hmul
    exact Nat.not_le_of_gt hgt hi

private theorem remainder_hit (n L q : ℕ) (hl : L ≤ q) :
    q * (n / q + 1) ≤ n + L ↔ q - L ≤ n % q := by
  have h1 : q * (n / q + 1) = (q * (n / q) + (q - L)) + L := by
    calc q * (n / q + 1) = q * (n / q) + q := by rw [Nat.mul_add, Nat.mul_one]
      _ = q * (n / q) + (q - L + L) := congrArg (q * (n / q) + ·) (Nat.sub_add_cancel hl).symm
      _ = (q * (n / q) + (q - L)) + L := (Nat.add_assoc _ _ _).symm
  have h2 : n + L = (q * (n / q) + n % q) + L := congrArg (· + L) (Nat.div_add_mod n q).symm
  rw [h1, h2]
  exact ⟨fun h => Nat.le_of_add_le_add_left (Nat.le_of_add_le_add_right h),
    fun h => Nat.add_le_add_right (Nat.add_le_add_left h (q * (n / q))) L⟩

private theorem window_end (a L x : ℕ) (ha : 1 ≤ a) : x < a + L ↔ x ≤ a - 1 + L := by
  have hh : a + L = (a - 1 + L) + 1 := by
    calc a + L = (a - 1 + 1) + L := congrArg (· + L) (Nat.sub_add_cancel ha).symm
      _ = (a - 1 + L) + 1 := by ring
  rw [hh, Nat.lt_succ_iff]

/-- Exact congruence criterion for a large divisor `q > L` to hit `[a, a + L)`. -/
theorem single_hit_congruence_iff (a L q : ℕ) (ha : 1 ≤ a) (hL : L < q) :
    q * ((a - 1) / q + 1) < a + L ↔ q - L ≤ (a - 1) % q := by
  rw [window_end a L _ ha]; exact remainder_hit (a - 1) L q (Nat.le_of_lt hL)

/-- Membership of the ceiling multiple `q * ((a - 1) / q + 1)` in `[a, a + L)`. -/
theorem ceil_mul_mem_window_iff (a L q : ℕ) (ha : 1 ≤ a) (hL : L < q) :
    (a ≤ q * ((a - 1) / q + 1) ∧ q * ((a - 1) / q + 1) < a + L) ↔ q - L ≤ (a - 1) % q := by
  have hge : a ≤ q * ((a - 1) / q + 1) := by
    calc a = a - 1 + 1 := (Nat.sub_add_cancel ha).symm
      _ ≤ q * ((a - 1) / q + 1) :=
        Nat.succ_le_of_lt (above_ceil_mul (a - 1) q (lt_of_le_of_lt (Nat.zero_le L) hL))
  exact ⟨fun h => (single_hit_congruence_iff a L q ha hL).mp h.2,
    fun h => ⟨hge, (single_hit_congruence_iff a L q ha hL).mpr h⟩⟩

/-- Exact uniqueness (`S01`): any multiple `x` of `q > L` in `[a, a + L)` equals the ceiling hit. -/
theorem unique_short_window_hit (a L q x : ℕ) (ha : 1 ≤ a) (hL : L < q)
    (hx_lo : a ≤ x) (hx_hi : x < a + L) (hqx : q ∣ x) : x = q * ((a - 1) / q + 1) := by
  obtain ⟨k, rfl⟩ := hqx
  have hlo : a - 1 < q * k := by
    calc a - 1 < a - 1 + 1 := Nat.lt_succ_self (a - 1)
      _ = a := Nat.sub_add_cancel ha
      _ ≤ q * k := hx_lo
  rw [only_index hL hlo ((window_end a L (q * k) ha).mp hx_hi)]

/-- Lifted cofactor divisibility duality for `L < q` and `1 ≤ d` on `[a, a + L)`. -/
theorem lifted_cofactor_hit_congruence_iff (a L q d : ℕ)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hL : L < q) :
    (d ∣ ((a - 1) / q + 1) ∧ q * ((a - 1) / q + 1) < a + L) ↔
      d * q - L ≤ (a - 1) % (d * q) := by
  let n := a - 1
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le L) hL
  have hqd : q ≤ d * q := by
    calc q = 1 * q := (Nat.one_mul q).symm
      _ ≤ d * q := Nat.mul_le_mul_right q hd
  have hp : 0 < d * q := lt_of_lt_of_le hq hqd
  rw [window_end a L _ ha, ← remainder_hit n L (d * q) ((Nat.le_of_lt hL).trans hqd)]
  change (d ∣ (n / q + 1) ∧ q * (n / q + 1) ≤ n + L) ↔ d * q * (n / (d * q) + 1) ≤ n + L
  constructor
  · rintro ⟨⟨k, hk⟩, hit⟩
    have lift : d * q * k = q * (n / q + 1) := by rw [hk]; ring
    have lo : n < d * q * k := by rw [lift]; exact above_ceil_mul n q hq
    exact (Nat.mul_le_mul_left (d * q) (least_multiple hp lo)).trans (by rw [lift]; exact hit)
  · intro hit
    let k := n / (d * q) + 1
    have factor : q * (d * k) = d * q * k := by ring
    have lo : n < q * (d * k) := by rw [factor]; exact above_ceil_mul n (d * q) hp
    have hi : q * (d * k) ≤ n + L := by rw [factor]; exact hit
    have heq : n / q + 1 = d * k := only_index hL lo hi
    exact ⟨⟨k, heq⟩, by rw [heq]; exact hi⟩

/-! ## Section 2: All-Window Pointwise Square-Onset Flicker (`Saito v27`) -/

/-- A proper pointwise square-onset flicker of prime `p` at `x`: `p ∣ x` and `p * p ≤ x`. -/
def ProperFlicker (p x : ℕ) : Prop := p.Prime ∧ p ∣ x ∧ p * p ≤ x
/-- Head-roughness predicate: every prime factor of `x` is at least `q0`. -/
def HeadRough (q0 x : ℕ) : Prop := ∀ t : ℕ, t.Prime → t ∣ x → q0 ≤ t

/-- Two distinct proper flickers `p < q` on a `q0`-rough address force `q * q0 * q0 ≤ x`. -/
theorem two_sources_force_cubic_onset {p q q0 x : ℕ}
    (hp : ProperFlicker p x) (hq : ProperFlicker q x) (hpq : p < q)
    (clear : HeadRough q0 x) : q * q0 * q0 ≤ x := by
  obtain ⟨v, hv⟩ := hp.2.1
  have hqv : q ∣ v := by
    have hd : q ∣ p * v := by rw [← hv]; exact hq.2.1
    rcases hq.1.dvd_mul.mp hd with h | h
    · exact False.elim (hpq.ne ((Nat.prime_dvd_prime_iff_eq hq.1 hp.1).mp h).symm)
    · exact h
  obtain ⟨u, hu⟩ := hqv
  have he : x = p * q * u := by rw [hv, hu, Nat.mul_assoc]
  have hu2 : 2 ≤ u := by
    rcases Nat.lt_or_ge u 2 with hu_lt | hu_ge
    · exfalso
      have hx : x ≤ p * q := by
        calc x = p * q * u := he
          _ ≤ p * q * 1 := Nat.mul_le_mul_left (p * q) (Nat.le_of_lt_succ hu_lt)
          _ = p * q := Nat.mul_one (p * q)
      exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hpq hq.1.pos) (le_trans hq.2.2 hx)
    · exact hu_ge
  have hmin : u.minFac.Prime :=
    Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hu2))
  have hdiv : u.minFac ∣ x := by rw [he]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd u) _
  have hqu : q0 ≤ u :=
    le_trans (clear _ hmin hdiv) (Nat.minFac_le (lt_of_lt_of_le (Nat.succ_pos 1) hu2))
  calc q * q0 * q0 = q0 * q * q0 := by ring
    _ ≤ p * q * u := Nat.mul_le_mul (Nat.mul_le_mul_right q (clear p hp.1 hp.2.1)) hqu
    _ = x := he.symm

/-- High-source isolation: below `p * q0 * q0`, a `q0`-rough address carries at most one flicker. -/
theorem high_source_isolated {p q q0 x U : ℕ}
    (hp : ProperFlicker p x) (hq : ProperFlicker q x) (hne : p ≠ q)
    (clear : HeadRough q0 x) (top : x ≤ U) (high : U < p * q0 * q0) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hmono : p * q0 * q0 ≤ q * q0 * q0 :=
      Nat.mul_le_mul_right q0 (Nat.mul_le_mul_right q0 (Nat.le_of_lt h))
    exact Nat.not_le_of_gt high (le_trans hmono (le_trans (two_sources_force_cubic_onset hp hq h clear) top))
  · exact Nat.not_le_of_gt high (le_trans (two_sources_force_cubic_onset hq hp h clear) top)

/-- Cofactor primality for an isolated high source below `p * q0 * q0`. -/
theorem high_source_cofactor_prime {p u q0 U : ℕ}
    (hp : p.Prime) (onset : p ≤ u) (top : p * u ≤ U)
    (clear : HeadRough q0 (p * u)) (high : U < p * q0 * q0) : u.Prime := by
  have hu2 : 2 ≤ u := le_trans hp.two_le onset
  have hu : u < q0 * q0 := by
    rcases Nat.lt_or_ge u (q0 * q0) with hlt | hge
    · exact hlt
    · exfalso
      have hmul : p * q0 * q0 ≤ p * u := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left p hge
      exact Nat.not_le_of_gt high (le_trans hmul top)
  match Nat.decidablePrime u with
  | Decidable.isTrue hup => exact hup
  | Decidable.isFalse hc =>
    exfalso
    have hmin : u.minFac.Prime :=
      Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hu2))
    have hm : q0 ≤ u.minFac := clear _ hmin (dvd_mul_of_dvd_right (Nat.minFac_dvd u) p)
    have hs : u.minFac * u.minFac ≤ u := by
      have hsq : u.minFac ^ 2 ≤ u := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hu2) hc
      rw [pow_two] at hsq; exact hsq
    exact Nat.not_le_of_gt hu (le_trans (Nat.mul_le_mul hm hm) hs)

/-! ## Section 3: Jesse's Binary Onset Switches -/

/-- Branch-free binary onset switch: `0` for `U < b` and `1` for `b ≤ U`. -/
def active (U b : ℕ) : ℕ := min 1 (U + 1 - b)
/-- Below threshold `b`, the onset switch evaluates to `0`. -/
theorem active_before {U b : ℕ} (h : U < b) : active U b = 0 := by
  unfold active; rw [Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt h)]; exact min_eq_right (Nat.zero_le 1)
/-- At or above threshold `b`, the onset switch evaluates to `1`. -/
theorem active_after {U b : ℕ} (h : b ≤ U) : active U b = 1 := by
  unfold active
  exact min_eq_left (Nat.le_sub_of_add_le (by rw [Nat.add_comm 1 b]; exact Nat.add_le_add_right h 1))
/-- Every onset switch takes a binary value in `{0, 1}`. -/
theorem active_is_binary (U b : ℕ) : active U b = 0 ∨ active U b = 1 :=
  (Nat.lt_or_ge U b).elim (fun h => Or.inl (active_before h)) (fun h => Or.inr (active_after h))
/-- Multiplicative switch identity for any binary exponent `e ∈ {0, 1}`. -/
theorem multiplicative_switch (X : ℤ) (e : ℕ) (he : e = 0 ∨ e = 1) :
    X ^ e = 1 + (e : ℤ) * (X - 1) := by
  rcases he with rfl | rfl
  · simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
  · simp only [pow_one, Nat.cast_one, one_mul]; ring
/-- Composed onset-gated multiplicative switch identity `X ^ active U b`. -/
theorem multiplicative_switch_active (X : ℤ) (U b : ℕ) :
    X ^ active U b = 1 + (active U b : ℤ) * (X - 1) :=
  multiplicative_switch X (active U b) (active_is_binary U b)

/-! ## Section 4: Exact Masked Physical Tail (`S02`–`S03`) -/

/-- Masking a superset cover `V ⊇ F` onto `R` charges only `R ∩ F` when `R ∩ V ⊆ F`. -/
theorem masked_cover {α : Type} (R F V : Set α) (hf : F ⊆ V)
    (h : ∀ x ∈ R ∩ V, x ∈ F) : R ∩ V = R ∩ F := by
  ext x; exact ⟨fun hx => ⟨hx.1, h x hx⟩, fun hx => ⟨hx.1, hf hx.2⟩⟩
/-- Exact `Finset` survivor-vs-masked-hit partition on the live carrier `R`. -/
theorem masked_tail_finset_partition {α : Type} [DecidableEq α] (R U_h : Finset α) :
    R.card = (R \ U_h).card + (R ∩ U_h).card := (Finset.card_sdiff_add_card_inter R U_h).symm
/-- Exact signed artificial-loss decomposition (`S03`) into collision excess and off-carrier spill. -/
theorem masked_tail_artificial_loss_split {α : Type} [DecidableEq α]
    (R U_h : Finset α) (C_h : ℕ) (hCU : U_h.card ≤ C_h) :
    (C_h : ℤ) - ((R ∩ U_h).card : ℤ) =
      ((C_h : ℤ) - (U_h.card : ℤ)) + ((U_h \ R).card : ℤ) ∧
      0 ≤ (C_h : ℤ) - (U_h.card : ℤ) ∧ 0 ≤ ((U_h \ R).card : ℤ) := by
  have hpart : (U_h \ R).card + (R ∩ U_h).card = U_h.card := by
    rw [Finset.inter_comm R U_h]; exact Finset.card_sdiff_add_card_inter U_h R
  have hpartZ : ((U_h \ R).card : ℤ) + ((R ∩ U_h).card : ℤ) = (U_h.card : ℤ) := by
    rw [← Nat.cast_add, hpart]
  refine ⟨?_, sub_nonneg.mpr (Int.ofNat_le.mpr hCU), Int.natCast_nonneg _⟩
  rw [← hpartZ]; ring
/-- Safe `ℕ`-clamped survivor lower bound from an upper bound `D` on masked hits `|R ∩ U_h|`. -/
theorem masked_tail_survivor_lower_bound {α : Type} [DecidableEq α]
    (R U_h : Finset α) (D : ℕ) (hD : (R ∩ U_h).card ≤ D) : R.card - D ≤ (R \ U_h).card := by
  apply Nat.sub_le_of_le_add
  calc R.card = (R \ U_h).card + (R ∩ U_h).card := masked_tail_finset_partition R U_h
    _ ≤ (R \ U_h).card + D := Nat.add_le_add_left hD _

/-! ## Section 5: Generalized Coupled Support-Capacity Cut (`S07`) -/

/-- Generalized support-capacity cut (`S07` / `C_coupled`) for an arbitrary cut witness `J`. -/
theorem coupled_cut {ι α : Type} [DecidableEq ι] [DecidableEq α]
    (I J : Finset ι) (T V : ι → Finset α) (k : ι → ℕ)
    (cover : ∀ i ∈ I, T i ⊆ V i) (cap : ∀ i ∈ I, (T i).card ≤ k i) :
    (I.biUnion T).card ≤ (J.biUnion V).card + ∑ i ∈ I \ J, min (k i) (V i).card := by
  have hs : I.biUnion T ⊆ (J.biUnion V) ∪ ((I \ J).biUnion T) := by
    intro x hx; obtain ⟨i, hi, hit⟩ := Finset.mem_biUnion.mp hx; apply Finset.mem_union.mpr
    exact if hj : i ∈ J then Or.inl (Finset.mem_biUnion.mpr ⟨i, hj, cover i hi hit⟩)
      else Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hj⟩, hit⟩)
  calc
    (I.biUnion T).card ≤ ((J.biUnion V) ∪ ((I \ J).biUnion T)).card := Finset.card_le_card hs
    _ ≤ (J.biUnion V).card + ((I \ J).biUnion T).card := Finset.card_union_le _ _
    _ ≤ (J.biUnion V).card + ∑ i ∈ I \ J, (T i).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (J.biUnion V).card + ∑ i ∈ I \ J, min (k i) (V i).card :=
      Nat.add_le_add_left (Finset.sum_le_sum fun i hi =>
        le_min (cap i (Finset.mem_sdiff.mp hi).1)
          (Finset.card_le_card (cover i (Finset.mem_sdiff.mp hi).1))) _

/-- Coupled-cut survivor lower bound on a live carrier `R` after deleting `I.biUnion T`. -/
theorem coupled_cut_survivor_lower_bound {ι α : Type} [DecidableEq ι] [DecidableEq α]
    (R : Finset α) (I J : Finset ι) (T V : ι → Finset α) (k : ι → ℕ)
    (cover : ∀ i ∈ I, T i ⊆ V i) (cap : ∀ i ∈ I, (T i).card ≤ k i) :
    R.card - ((J.biUnion V).card + ∑ i ∈ I \ J, min (k i) (V i).card) ≤
      (R \ I.biUnion T).card :=
  masked_tail_survivor_lower_bound R (I.biUnion T) _
    (le_trans (Finset.card_le_card Finset.inter_subset_right) (coupled_cut I J T V k cover cap))

/-! ## Section 6: 4-Factor Exclusion, All-`N` Pronic `S_4 = 0`, & Local Burau Cap (`S09`) -/

/-- Universal 4-factor exclusion: four rough factors `≥ q0` with `u ≥ 1` overshoot `U < q0^4`. -/
theorem four_factor_exclusion (q0 a b c d u U : ℕ)
    (ha : q0 ≤ a) (hb : q0 ≤ b) (hc : q0 ≤ c) (hd : q0 ≤ d)
    (hu : 1 ≤ u) (wall : U < q0 * q0 * q0 * q0) : U < a * b * c * d * u := by
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  exact lt_of_lt_of_le wall (by
    calc q0 * q0 * q0 * q0 = q0 * q0 * q0 * q0 * 1 := (Nat.mul_one _).symm
      _ ≤ a * b * c * d * u := Nat.mul_le_mul h4 hu)

/-- Quartic pronic strict separation for every `s ≥ 1`: `(s + 1)^4 < (4 * s + 1)^4`. -/
theorem pronic_four_source_impossibility (s : ℕ) (hs : 1 ≤ s) :
    (s + 1) ^ 4 < (4 * s + 1) ^ 4 := by
  have hlt : s + 1 < 4 * s + 1 := by
    have h3s : 0 < 3 * s := Nat.mul_pos (Nat.succ_pos 2) (lt_of_lt_of_le (Nat.succ_pos 0) hs)
    calc s + 1 = (s + 1) + 0 := (Nat.add_zero _).symm
      _ < (s + 1) + 3 * s := Nat.add_lt_add_left h3s (s + 1)
      _ = 4 * s + 1 := by ring
  exact Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero 3)

/-- All-`N` pronic quartic wall: `1 ≤ N < (s + 1)^2` and `1 ≤ s` imply `(N + 1)^2 < (4 * s + 1)^4`. -/
theorem pronic_four_source_wall_all_N (N s : ℕ)
    (hN : 1 ≤ N) (hs1 : 1 ≤ s) (hs : N < (s + 1) ^ 2) :
    (N + 1) ^ 2 < (4 * s + 1) ^ 4 := by
  have _ := hN
  calc (N + 1) ^ 2 ≤ ((s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hs) 2
    _ = (s + 1) ^ 4 := by ring
    _ < (4 * s + 1) ^ 4 := pronic_four_source_impossibility s hs1

/-- All-`N` pronic `S_4 = 0` corollary: four factors `≥ 4 * s + 1` with `u ≥ 1` overshoot `(N + 1)^2`. -/
theorem pronic_four_factor_exclusion_all_N (N s a b c d u : ℕ)
    (hN : 1 ≤ N) (hs1 : 1 ≤ s) (hs : N < (s + 1) ^ 2)
    (ha : 4 * s + 1 ≤ a) (hb : 4 * s + 1 ≤ b) (hc : 4 * s + 1 ≤ c) (hd : 4 * s + 1 ≤ d)
    (hu : 1 ≤ u) : (N + 1) ^ 2 < a * b * c * d * u := by
  have hwall : (N + 1) ^ 2 < (4 * s + 1) * (4 * s + 1) * (4 * s + 1) * (4 * s + 1) := by
    have hpow : (4 * s + 1) ^ 4 = (4 * s + 1) * (4 * s + 1) * (4 * s + 1) * (4 * s + 1) := by ring
    rw [← hpow]; exact pronic_four_source_wall_all_N N s hN hs1 hs
  exact four_factor_exclusion (4 * s + 1) a b c d u ((N + 1) ^ 2) ha hb hc hd hu hwall

/-- Exact algebraic expansion of a balanced two-level gap-energy face. -/
theorem balanced_gap_energy (n r s : ℤ) :
    (n - r) * s * s + r * (s + 1) * (s + 1) = n * s * s + 2 * r * s + r := by ring

private theorem nat_sq_ge_secant_int (g s : ℕ) :
    (2 * (s : ℤ) + 1) * (g : ℤ) - (s : ℤ) * ((s : ℤ) + 1) ≤ (g : ℤ) * (g : ℤ) := by
  have hdiff : (g : ℤ) * (g : ℤ) - ((2 * (s : ℤ) + 1) * (g : ℤ) - (s : ℤ) * ((s : ℤ) + 1)) =
      ((g : ℤ) - (s : ℤ)) * ((g : ℤ) - ((s : ℤ) + 1)) := by ring
  apply sub_nonneg.mp; rw [hdiff]
  rcases Nat.lt_or_ge s g with hlt | hge
  · have h2 : (s : ℤ) + 1 ≤ (g : ℤ) := by
      have h' : ((s + 1 : ℕ) : ℤ) ≤ (g : ℤ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
      rwa [Nat.cast_add, Nat.cast_one] at h'
    exact Int.mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_of_lt hlt))) (sub_nonneg.mpr h2)
  · have h2 : (g : ℤ) ≤ (s : ℤ) + 1 := by
      have h' : (g : ℤ) ≤ ((s + 1 : ℕ) : ℤ) := Nat.cast_le.mpr (le_trans hge (Nat.le_succ s))
      rwa [Nat.cast_add, Nat.cast_one] at h'
    rw [show ((g : ℤ) - (s : ℤ)) * ((g : ℤ) - ((s : ℤ) + 1)) =
        ((s : ℤ) - (g : ℤ)) * (((s : ℤ) + 1) - (g : ℤ)) by ring]
    exact Int.mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hge)) (sub_nonneg.mpr h2)

private theorem list_sum_sq_ge_secant_int (gs : List ℕ) (s : ℕ) :
    (2 * (s : ℤ) + 1) * (gs.sum : ℤ) - (gs.length : ℤ) * ((s : ℤ) * ((s : ℤ) + 1)) ≤
      (((gs.map (fun g : ℕ => g * g)).sum : ℕ) : ℤ) := by
  induction gs with
  | nil =>
    simp only [List.sum_nil, List.length_nil, List.map_nil, Nat.cast_zero, mul_zero, zero_mul, sub_self]
    exact le_rfl
  | cons g tl ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    have hadd := add_le_add (nat_sq_ge_secant_int g s) ih
    rw [show (2 * (s : ℤ) + 1) * ((g : ℤ) + (tl.sum : ℤ)) -
          ((tl.length : ℤ) + 1) * ((s : ℤ) * ((s : ℤ) + 1)) =
        ((2 * (s : ℤ) + 1) * (g : ℤ) - (s : ℤ) * ((s : ℤ) + 1)) +
          ((2 * (s : ℤ) + 1) * (tl.sum : ℤ) - (tl.length : ℤ) * ((s : ℤ) * ((s : ℤ) + 1))) by ring]
    exact hadd

private theorem int_sub_le_sub_left {a b : ℤ} (h : a ≤ b) (c : ℤ) : c - b ≤ c - a := by
  apply sub_nonneg.mp; rw [show (c - a) - (c - b) = b - a by ring]; exact sub_nonneg.mpr h

/-- Sharp local pure-`ℕ` Burau minimum-energy lower bound (`S09`) for any nonempty `gs : List ℕ`. -/
theorem burau_balanced_energy_lower_bound (gs : List ℕ) (hm : 0 < gs.length) :
    (gs.length - gs.sum % gs.length) * (gs.sum / gs.length) ^ 2 +
      (gs.sum % gs.length) * (gs.sum / gs.length + 1) ^ 2 ≤
      (gs.map (fun g : ℕ => g * g)).sum := by
  set m := gs.length; set d := gs.sum; set s := d / m; set r := d % m
  have hr_le : r ≤ m := Nat.le_of_lt (Nat.mod_lt d hm)
  have hdm : m * s + r = d := Nat.div_add_mod d m
  have hdmZ : (m : ℤ) * (s : ℤ) + (r : ℤ) = (d : ℤ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, hdm]
  have hsec : (2 * (s : ℤ) + 1) * (d : ℤ) - (m : ℤ) * ((s : ℤ) * ((s : ℤ) + 1)) ≤
      (((gs.map (fun g : ℕ => g * g)).sum : ℕ) : ℤ) := list_sum_sq_ge_secant_int gs s
  have hlhsZ : (((m - r) * s ^ 2 + r * (s + 1) ^ 2 : ℕ) : ℤ) =
      (2 * (s : ℤ) + 1) * (d : ℤ) - (m : ℤ) * ((s : ℤ) * ((s : ℤ) + 1)) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    rw [Nat.cast_sub hr_le, ← hdmZ]; ring
  have hineqZ : (((m - r) * s ^ 2 + r * (s + 1) ^ 2 : ℕ) : ℤ) ≤
      (((gs.map (fun g : ℕ => g * g)).sum : ℕ) : ℤ) := by
    rw [hlhsZ]; exact hsec
  exact Int.ofNat_le.mp hineqZ

/-- Sharp local Burau coalescence gain cap (`S09`): `d^2 - ∑ g_i^2` capped by balanced energy. -/
theorem local_burau_coalescence_cap (gs : List ℕ) (hm : 0 < gs.length) :
    (gs.sum : ℤ) ^ 2 - (((gs.map (fun g : ℕ => g * g)).sum : ℕ) : ℤ) ≤
      (gs.sum : ℤ) ^ 2 -
        (((gs.length - gs.sum % gs.length : ℕ) : ℤ) * ((gs.sum / gs.length : ℕ) : ℤ) ^ 2 +
          ((gs.sum % gs.length : ℕ) : ℤ) * (((gs.sum / gs.length : ℕ) : ℤ) + 1) ^ 2) := by
  have hint :
      (((gs.length - gs.sum % gs.length) * (gs.sum / gs.length) ^ 2 +
          (gs.sum % gs.length) * (gs.sum / gs.length + 1) ^ 2 : ℕ) : ℤ) ≤
        (((gs.map (fun g : ℕ => g * g)).sum : ℕ) : ℤ) :=
    Nat.cast_le.mpr (burau_balanced_energy_lower_bound gs hm)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at hint
  exact int_sub_le_sub_left hint ((gs.sum : ℤ) ^ 2)

/-- Euclidean `d = (k + 1) * s + r` specialization of `local_burau_coalescence_cap` (`S09`). -/
theorem local_burau_coalescence_cap_euclid (gs : List ℕ) (k d s r : ℕ)
    (hlen : gs.length = k + 1) (hsum : gs.sum = d)
    (hdiv : d = (k + 1) * s + r) (hr : r < k + 1) :
    (d : ℤ) ^ 2 - (((gs.map (fun g : ℕ => g * g)).sum : ℕ) : ℤ) ≤
      (d : ℤ) ^ 2 -
        (((k + 1 : ℕ) : ℤ) * (s : ℤ) * (s : ℤ) + 2 * (r : ℤ) * (s : ℤ) + (r : ℤ)) := by
  have hkpos : 0 < k + 1 := Nat.succ_pos k
  have hm : 0 < gs.length := by rw [hlen]; exact hkpos
  have hq : gs.sum / gs.length = s := by
    rw [hsum, hlen, hdiv, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : gs.sum % gs.length = r := by
    rw [hsum, hlen, hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hcap := local_burau_coalescence_cap gs hm
  rw [hq, hmod, hsum, hlen] at hcap
  have hbal : ((k + 1 - r : ℕ) : ℤ) * (s : ℤ) ^ 2 + (r : ℤ) * ((s : ℤ) + 1) ^ 2 =
      ((k + 1 : ℕ) : ℤ) * (s : ℤ) * (s : ℤ) + 2 * (r : ℤ) * (s : ℤ) + (r : ℤ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hr)]; ring
  rw [hbal] at hcap; exact hcap

private theorem list_sum_replicate (n a : ℕ) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => change ([] : List ℕ).sum = 0 * a; simp only [List.sum_nil, Nat.zero_mul]
  | succ n ih => simp only [List.replicate_succ, List.sum_cons, ih]; ring

/-- Sharpness witness (`S09`): the balanced two-level list attains exact minimum squared energy. -/
theorem burau_balanced_energy_attained (k s r : ℕ) (hr : r < k + 1) :
    let gs := List.replicate (k + 1 - r) s ++ List.replicate r (s + 1)
    gs.length = k + 1 ∧ gs.sum = (k + 1) * s + r ∧
      (gs.map (fun g => g * g)).sum = (k + 1 - r) * s ^ 2 + r * (s + 1) ^ 2 := by
  dsimp only
  have hadd : k + 1 - r + r = k + 1 := Nat.sub_add_cancel (Nat.le_of_lt hr)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, List.length_replicate, hadd]
  · rw [List.sum_append, list_sum_replicate, list_sum_replicate]
    calc (k + 1 - r) * s + r * (s + 1) = (k + 1 - r + r) * s + r := by ring
      _ = (k + 1) * s + r := by rw [hadd]
  · rw [List.map_append, List.sum_append, List.map_replicate, List.map_replicate,
      list_sum_replicate, list_sum_replicate]; ring


/-! ## Additive FAPA native carrier hardening, proposed for Pillar 32 -/
open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open FlickerWaveform.ExactFlicker

abbrev FAPASpecies := ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14

def bandPass (z on off : ℕ) : ℕ := active z on * active off z

theorem bandPass_binary (z on off : ℕ) : bandPass z on off = 0 ∨ bandPass z on off = 1 := by
  rcases active_is_binary z on with h | h <;>
    rcases active_is_binary off z with k | k <;> simp [bandPass, h, k]

theorem bandPass_inside {z on off : ℕ} (h : on ≤ z) (k : z ≤ off) :
    bandPass z on off = 1 := by simp [bandPass, active_after h, active_after k]

theorem bandPass_before {z on off : ℕ} (h : z < on) : bandPass z on off = 0 := by
  simp [bandPass, active_before h]

theorem bandPass_after {z on off : ℕ} (h : off < z) : bandPass z on off = 0 := by
  simp [bandPass, active_before h]

theorem bandPass_switch (X : ℤ) (z on off : ℕ) :
    X ^ bandPass z on off = 1 + (bandPass z on off : ℤ) * (X - 1) :=
  multiplicative_switch X _ (bandPass_binary z on off)

/-- The pointwise source guard is exactly zero-fiber membership with cofactor onset. -/
theorem properFlicker_witness_iff (w : WaveShearQuotientWitness) (hp : w.d.Prime) :
    ProperFlicker w.d w.cardinal ↔ w.isZeroFiberHit ∧ w.d ≤ w.u_cof := by
  constructor
  · intro h
    have hit := (zeroFiberHit_iff_dvd w).2 h.2.1
    refine ⟨hit, ?_⟩
    have sq := h.2.2
    rw [hit.2] at sq
    rcases Nat.lt_or_ge w.u_cof w.d with hlt | hge
    · exact False.elim (Nat.not_lt_of_ge sq (Nat.mul_lt_mul_of_pos_left hlt hp.pos))
    · exact hge
  · rintro ⟨hit, onset⟩
    refine ⟨hp, (zeroFiberHit_iff_dvd w).1 hit, ?_⟩
    rw [hit.2]
    exact Nat.mul_le_mul_left w.d onset

/-- Clip the actual native polynomial by its physical carrier and pointwise onset. -/
def properWeight (R : Finset ℕ) (p : ℕ) (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n ∈ R ∧ p.Prime ∧ p ∣ n ∧ p * p ≤ n then w n else 0

theorem clipped_native_grid_eq_quotient (sp : FAPASpecies) (hsp : sp ≠ .UNIT)
    (R : Finset ℕ) (p : ℕ) (w : ℕ → ℚ) {A W U : ℕ}
    (hA : 1 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) :
    pulseGridFlickerPoly sp (properWeight R p w) A W U =
    quotientZoneFlickerPoly sp (properWeight R p w) A W U :=
  pulseGridFlickerPoly_eq_quotientZoneFlickerPoly sp hsp (properWeight R p w) hA hW hdvd


end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
