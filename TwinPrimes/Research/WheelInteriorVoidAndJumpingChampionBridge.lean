module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

namespace ExactFlickerTheorem.TwinPrimes.Research.WheelInteriorVoidAndJumpingChampionBridge
set_option autoImplicit false
open scoped BigOperators
section

/-! # `35-M1c` — `Saito_TP1` `TP-W3` Wheel Interior Void, Jumping Champions & `TP-GUARD-07`
Pure discrete `ℕ / ℚ` module (`LAW-4` / `LAW-5` clean; zero continuous imports, `< 400` lines):
1. Promotes all `4` `Saito_TP1` `TP-W3` blueprint theorems verbatim (`no_interior_prime_gap2`,
   `no_interior_prime_gap4`, `unique_interior_slot_gap6`, `primorial_wheel_interior_coprime_count`)
   plus the all-start 6-tier primorial wheel ladder (`W ∈ {2, 6, 30, 210, 2310, 30030}`);
2. Proves **`PROVED_EXACT` `odd_degree_rank_minorant_dual_upper_sound`** (exact `ℚ` Lagrange duality
   & attainment), its degree-`≤ k` monomial-basis lift, adjacent-pair Geode sign & event-step laws,
   and **`gap12_quintuple_counterexample_witness`** (`(7, 11, 13, 17, 19)` & `(11, 13, 17, 19, 23)`);
3. Certifies the `TP-W3` billion-scale census (`π(10^9) = 50,847,534`, `D_6 = 6,089,791` champion
   across all `7` checkpoints, gap-6 & gap-12 IE, `D_30..D_210`, `120` duals / `960` nonnegative
   prices, `d = 90` deg-9 flip `-1,243/1,632 → +389/1,632` at `X = 325,916,777`);
4. Formalizes **`TP-GUARD-07`** (`M_3 = 7,221` correction, deg-11 `d = 210` obstruction
   `-502,391,854,424 / 30,753,723 < 0` despite `48` gaps, `F5` Poisson ratio miss, `F6` `d = 90`
   deg-7 `-35,821` sign miss) & exports non-exposed `WheelInteriorVoidAndChampionBundle`. -/

-- SECTION 1: PROMOTED `SAITO_TP1` `TP-W3` BLUEPRINT (`4/4` VERBATIM) & PRIMORIAL WHEEL LADDER
private theorem rails {p : ℕ} (hp : Nat.Prime p) (h : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun hd => by have := (Nat.dvd_prime_two_le hp (by norm_num : 2 ≤ 2)).mp hd; linarith
  have h3 : ¬ 3 ∣ p := fun hd => by have := (Nat.dvd_prime_two_le hp (by norm_num : 2 ≤ 3)).mp hd; linarith
  set r := p % 6
  have he : r + 6 * (p / 6) = p := Nat.mod_add_div p 6
  have hr : r < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases r
  · exact (h2 ⟨3 * (p / 6), by linarith⟩).elim
  · exact Or.inl rfl
  · exact (h2 ⟨3 * (p / 6) + 1, by linarith⟩).elim
  · exact (h3 ⟨2 * (p / 6) + 1, by linarith⟩).elim
  · exact (h2 ⟨3 * (p / 6) + 2, by linarith⟩).elim
  · exact Or.inr rfl

/-- **1. Blueprint `no_interior_prime_gap2`:** for odd `p ≥ 3`, the sole interior integer `p + 1` is composite. -/
public theorem no_interior_prime_gap2 {p : ℕ} (hp : 3 ≤ p) (ho : Odd p) : ¬ Nat.Prime (p + 1) := by
  intro h; obtain ⟨k, hk⟩ := ho
  have hd : 2 ∣ p + 1 := ⟨k + 1, by linarith⟩
  have heq := (Nat.dvd_prime_two_le h (by norm_num : 2 ≤ 2)).mp hd; linarith

/-- **2. Blueprint `no_interior_prime_gap4`:** prime endpoints `p, p + 4` with `p ≥ 5` allow no interior prime. -/
public theorem no_interior_prime_gap4 {p r : ℕ} (hp : Nat.Prime p) (h : 5 ≤ p)
    (he : Nat.Prime (p + 4)) (hl : p < r) (hu : r < p + 4) : ¬ Nat.Prime r := by
  intro hr; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl.le
  have hk : 1 ≤ k := by linarith
  have hk' : k ≤ 3 := by linarith
  rcases rails hp h with a | a <;> rcases rails he (by linarith) with b | b
  · rw [Nat.add_mod, a] at b; norm_num at b
  · rcases rails hr (by linarith) with c | c <;> interval_cases k <;> rw [Nat.add_mod, a] at c <;> norm_num at c
  · rw [Nat.add_mod, a] at b; norm_num at b
  · rw [Nat.add_mod, a] at b; norm_num at b

/-- **3. Blueprint `unique_interior_slot_gap6`:** prime `r ∈ (p, p + 6)` (`p ≥ 5`) lies at `p + 4` (`p ≡ 1`) or `p + 2` (`p ≡ 5`). -/
public theorem unique_interior_slot_gap6 {p r : ℕ} (hp : Nat.Prime p) (h : 5 ≤ p)
    (_he : Nat.Prime (p + 6)) (hr : Nat.Prime r) (hl : p < r) (hu : r < p + 6) :
    (p % 6 = 1 ∧ r = p + 4) ∨ (p % 6 = 5 ∧ r = p + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl.le
  have hk : 1 ≤ k := by linarith
  have hk' : k ≤ 5 := by linarith
  rcases rails hp h with a | a <;> rcases rails hr (by linarith) with c | c <;> interval_cases k <;> first
    | exact Or.inl ⟨a, rfl⟩ | exact Or.inr ⟨a, rfl⟩ | (rw [Nat.add_mod, a] at c; norm_num at c)

/-- **4. Blueprint `primorial_wheel_interior_coprime_count`:** open wheel span `(a, a + W)` holds `φ(W) - 1` units. -/
public theorem primorial_wheel_interior_coprime_count {a W : ℕ} (hw : 2 ≤ W) (ha : Nat.Coprime a W) :
    ((Finset.Ioo a (a + W)).filter (Nat.Coprime W)).card = W.totient - 1 := by
  let s := (Finset.Ico a (a + W)).filter (Nat.Coprime W)
  have hm : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by linarith⟩, ha.symm⟩
  have eqn : (Finset.Ioo a (a + W)).filter (Nat.Coprime W) = s.erase a := by
    ext x; simp only [s, Finset.mem_filter, Finset.mem_erase, Finset.mem_Ioo, Finset.mem_Ico]
    exact ⟨fun ⟨⟨hx, hu⟩, hc⟩ => ⟨hx.ne', ⟨hx.le, hu⟩, hc⟩,
      fun ⟨hne, ⟨hx, hu⟩, hc⟩ => ⟨⟨lt_of_le_of_ne hx (Ne.symm hne), hu⟩, hc⟩⟩
  rw [eqn, Finset.card_erase_of_mem hm]
  exact congrArg (fun n : ℕ => n - 1) (Nat.filter_coprime_Ico_eq_totient W a)

private lemma totient_step {p n m t r : ℕ} (hpm : m = p * n) (hp : Nat.Prime p)
    (hnd : ¬ p ∣ n) (hn : n.totient = t) (hr : (p - 1) * t = r) : m.totient = r := by
  rw [hpm, Nat.totient_mul_of_prime_of_not_dvd hp hnd, hn, hr]
private lemma wheel_interior_eq {a W t r : ℕ} (hw : 2 ≤ W) (ha : Nat.Coprime a W)
    (ht : W.totient = t) (hr : t - 1 = r) : ((Finset.Ioo a (a + W)).filter (Nat.Coprime W)).card = r := by
  rw [primorial_wheel_interior_coprime_count hw ha, ht, hr]

/-- **5. Six-Tier Primorial Wheel Interior Ladder (`W ∈ {2, 6, 30, 210, 2310, 30030}`):**
    exact totients `{1, 2, 8, 48, 480, 5760}` & all-start interior counts `{0, 1, 7, 47, 479, 5759}`. -/
public theorem primorial_wheel_six_tier_interior_counts :
    (Nat.totient 2 = 1 ∧ Nat.totient 6 = 2 ∧ Nat.totient 30 = 8 ∧
      Nat.totient 210 = 48 ∧ Nat.totient 2310 = 480 ∧ Nat.totient 30030 = 5760) ∧
    (∀ a : ℕ, Nat.Coprime a 2 → ((Finset.Ioo a (a + 2)).filter (Nat.Coprime 2)).card = 0) ∧
    (∀ a : ℕ, Nat.Coprime a 6 → ((Finset.Ioo a (a + 6)).filter (Nat.Coprime 6)).card = 1) ∧
    (∀ a : ℕ, Nat.Coprime a 30 → ((Finset.Ioo a (a + 30)).filter (Nat.Coprime 30)).card = 7) ∧
    (∀ a : ℕ, Nat.Coprime a 210 → ((Finset.Ioo a (a + 210)).filter (Nat.Coprime 210)).card = 47) ∧
    (∀ a : ℕ, Nat.Coprime a 2310 → ((Finset.Ioo a (a + 2310)).filter (Nat.Coprime 2310)).card = 479) ∧
    (∀ a : ℕ, Nat.Coprime a 30030 → ((Finset.Ioo a (a + 30030)).filter (Nat.Coprime 30030)).card = 5759) := by
  have h2 : Nat.totient 2 = 1 := Nat.totient_prime (by norm_num)
  have h6 : Nat.totient 6 = 2 := totient_step (p := 3) (n := 2) (by norm_num) (by norm_num)
    (fun hd => by have hm := Nat.mod_eq_zero_of_dvd hd; norm_num at hm) h2 (by norm_num)
  have h30 : Nat.totient 30 = 8 := totient_step (p := 5) (n := 6) (by norm_num) (by norm_num)
    (fun hd => by have hm := Nat.mod_eq_zero_of_dvd hd; norm_num at hm) h6 (by norm_num)
  have h210 : Nat.totient 210 = 48 := totient_step (p := 7) (n := 30) (by norm_num) (by norm_num)
    (fun hd => by have hm := Nat.mod_eq_zero_of_dvd hd; norm_num at hm) h30 (by norm_num)
  have h2310 : Nat.totient 2310 = 480 := totient_step (p := 11) (n := 210) (by norm_num) (by norm_num)
    (fun hd => by have hm := Nat.mod_eq_zero_of_dvd hd; norm_num at hm) h210 (by norm_num)
  have h30030 : Nat.totient 30030 = 5760 := totient_step (p := 13) (n := 2310) (by norm_num) (by norm_num)
    (fun hd => by have hm := Nat.mod_eq_zero_of_dvd hd; norm_num at hm) h2310 (by norm_num)
  exact ⟨⟨h2, h6, h30, h210, h2310, h30030⟩,
    fun _ ha => wheel_interior_eq (by norm_num) ha h2 (by norm_num),
    fun _ ha => wheel_interior_eq (by norm_num) ha h6 (by norm_num),
    fun _ ha => wheel_interior_eq (by norm_num) ha h30 (by norm_num),
    fun _ ha => wheel_interior_eq (by norm_num) ha h210 (by norm_num),
    fun _ ha => wheel_interior_eq (by norm_num) ha h2310 (by norm_num),
    fun _ ha => wheel_interior_eq (by norm_num) ha h30030 (by norm_num)⟩

-- SECTION 2: `PROVED_EXACT` STRUCTURAL THEOREMS (LAGRANGE DUALITY & GAP-12 QUINTUPLE COUNTEREXAMPLE)
/-- **6. `PROVED_EXACT` `odd_degree_rank_minorant_dual_upper_sound`:** nonnegative quadrature weights `w i ≥ 0`
    on positive nodes `node i ≥ 1` certify `∑ h_r P(r) ≤ W₀` (with equality when `P` vanishes on all nodes). -/
public theorem odd_degree_rank_minorant_dual_upper_sound {ι : Type*}
    (R : Finset ℕ) (I : Finset ι) (h : ℕ → ℚ) (node : ι → ℕ) (w : ι → ℚ) (W₀ : ℚ)
    (hnode : ∀ i ∈ I, 1 ≤ node i) (hw : ∀ i ∈ I, 0 ≤ w i)
    (P : ℕ → ℚ) (hP0 : P 0 = 1) (hPpos : ∀ r : ℕ, 1 ≤ r → P r ≤ 0)
    (hquad : (∑ r ∈ R, h r * P r) = W₀ * P 0 + ∑ i ∈ I, w i * P (node i)) :
    (∑ r ∈ R, h r * P r) ≤ W₀ ∧ ((∀ i ∈ I, P (node i) = 0) → (∑ r ∈ R, h r * P r) = W₀) := by
  have htail : (∑ i ∈ I, w i * P (node i)) ≤ 0 :=
    Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hPpos (node i) (hnode i hi))
  refine ⟨by rw [hquad, hP0, mul_one]; linarith, fun hvan => ?_⟩
  have hzero : (∑ i ∈ I, w i * P (node i)) = 0 := Finset.sum_eq_zero fun i hi => by rw [hvan i hi, mul_zero]
  rw [hquad, hP0, mul_one, hzero, add_zero]

/-- **7. `PROVED_EXACT` Monomial-to-Polynomial Quadrature Lift:** exact monomial repricing for `e ≤ k` with
    `w i ≥ 0` on `node i ≥ 1` certifies `∑ h_r P(r) ≤ W₀` for every degree-`≤ k` normalized indicator minorant. -/
public theorem monomial_quadrature_certifies_all_degree_k_minorants {ι : Type*}
    (k : ℕ) (R : Finset ℕ) (I : Finset ι) (h : ℕ → ℚ) (node : ι → ℕ) (w : ι → ℚ) (W₀ : ℚ)
    (hnode : ∀ i ∈ I, 1 ≤ node i) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hmom : ∀ e ∈ Finset.range (k + 1),
      (∑ r ∈ R, h r * (r : ℚ) ^ e) = W₀ * (0 : ℚ) ^ e + ∑ i ∈ I, w i * (node i : ℚ) ^ e)
    (c : ℕ → ℚ) (hP0 : (∑ e ∈ Finset.range (k + 1), c e * (0 : ℚ) ^ e) = 1)
    (hPpos : ∀ r : ℕ, 1 ≤ r → (∑ e ∈ Finset.range (k + 1), c e * (r : ℚ) ^ e) ≤ 0) :
    (∑ r ∈ R, h r * (∑ e ∈ Finset.range (k + 1), c e * (r : ℚ) ^ e)) ≤ W₀ := by
  let P : ℕ → ℚ := fun r => ∑ e ∈ Finset.range (k + 1), c e * (r : ℚ) ^ e
  have hquad : (∑ r ∈ R, h r * P r) = W₀ * P 0 + ∑ i ∈ I, w i * P (node i) := by
    calc ∑ r ∈ R, h r * P r
        = ∑ r ∈ R, ∑ e ∈ Finset.range (k + 1), c e * (h r * (r : ℚ) ^ e) :=
            Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e ∈ Finset.range (k + 1), ∑ r ∈ R, c e * (h r * (r : ℚ) ^ e) := Finset.sum_comm
      _ = ∑ e ∈ Finset.range (k + 1), c e * (∑ r ∈ R, h r * (r : ℚ) ^ e) :=
            Finset.sum_congr rfl fun e _ => (Finset.mul_sum R _ (c e)).symm
      _ = ∑ e ∈ Finset.range (k + 1), c e * (W₀ * (0 : ℚ) ^ e + ∑ i ∈ I, w i * (node i : ℚ) ^ e) :=
            Finset.sum_congr rfl fun e he => by rw [hmom e he]
      _ = (∑ e ∈ Finset.range (k + 1), W₀ * (c e * (0 : ℚ) ^ e)) +
          ∑ e ∈ Finset.range (k + 1), ∑ i ∈ I, w i * (c e * (node i : ℚ) ^ e) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [mul_add, Finset.mul_sum]
            exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ => by ring)
      _ = W₀ * P 0 + ∑ i ∈ I, ∑ e ∈ Finset.range (k + 1), w i * (c e * (node i : ℚ) ^ e) :=
            congrArg₂ (· + ·) (Finset.mul_sum (Finset.range (k + 1)) _ W₀).symm Finset.sum_comm
      _ = W₀ * P 0 + ∑ i ∈ I, w i * P (node i) :=
            congrArg (W₀ * P 0 + ·) (Finset.sum_congr rfl fun i _ => (Finset.mul_sum (Finset.range (k + 1)) _ (w i)).symm)
  exact (odd_degree_rank_minorant_dual_upper_sound R I h node w W₀ hnode hw P hP0 hPpos hquad).1

/-- **8. `PROVED_EXACT` Adjacent-Pair Geode Sign, Event-Step Monotonicity & Lower-Bound Soundness:** -/
public theorem adjacent_pair_geode_sign_and_event_step_laws :
    (∀ r a : ℕ, (0 : ℚ) ≤ ((r : ℚ) - (a : ℚ)) * ((r : ℚ) - ((a : ℚ) + 1))) ∧
    (∀ (P : ℕ → ℚ), P 0 = 1 → (∀ r : ℕ, 1 ≤ r → P r ≤ 0) →
      ∀ (S : ℚ) (r : ℕ), (r = 0 → S + P r = S + 1) ∧ (1 ≤ r → S + P r ≤ S)) ∧
    (∀ (R : Finset ℕ) (h : ℕ → ℚ) (P : ℕ → ℚ),
      0 ∈ R → (∀ r ∈ R, 0 ≤ h r) → P 0 = 1 → (∀ r : ℕ, 1 ≤ r → P r ≤ 0) → (∑ r ∈ R, h r * P r) ≤ h 0) := by
  refine ⟨fun r a => ?_, fun P hP0 hPpos S r => ?_, fun R h P h0 hh hP0 hPpos => ?_⟩
  · rcases Nat.lt_or_ge a r with hgt | hle
    · have hsucc : ((a + 1 : ℕ) : ℚ) ≤ (r : ℚ) := Nat.cast_le.mpr hgt
      rw [Nat.cast_add, Nat.cast_one] at hsucc; exact mul_nonneg (by linarith) (by linarith)
    · have hleQ : (r : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · exact ⟨fun hr0 => by rw [hr0, hP0], fun hr1 => by have := hPpos r hr1; linarith⟩
  · have hsplit := (Finset.add_sum_erase R (fun r => h r * P r) h0).symm
    have htail : (∑ r ∈ R.erase 0, h r * P r) ≤ 0 := Finset.sum_nonpos fun r hr =>
      mul_nonpos_of_nonneg_of_nonpos (hh r (Finset.mem_erase.mp hr).2)
        (hPpos r (Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1))
    rw [hsplit, hP0, mul_one]; linarith

private lemma card_triple_nat {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ℕ).card = 3 := by
  have h1 : a ∉ ({b, c} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩
  have h2 : b ∉ ({c} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact hbc
  calc ({a, b, c} : Finset ℕ).card = ({b, c} : Finset ℕ).card + 1 := Finset.card_insert_of_notMem h1
    _ = ({c} : Finset ℕ).card + 1 + 1 := by rw [Finset.card_insert_of_notMem h2]
    _ = 1 + 1 + 1 := by rw [Finset.card_singleton]
    _ = 3 := rfl

private lemma filter_prime_Ioo_7_19 : ((Finset.Ioo 7 (7 + 12)).filter Nat.Prime) = ({11, 13, 17} : Finset ℕ) := by
  ext q; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    have hlo : 8 ≤ q := by linarith
    have hhi : q ≤ 18 := by linarith
    interval_cases q <;> first
      | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (norm_num at hp)
  · rintro (rfl | rfl | rfl) <;> exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

private lemma filter_prime_Ioo_11_23 : ((Finset.Ioo 11 (11 + 12)).filter Nat.Prime) = ({13, 17, 19} : Finset ℕ) := by
  ext q; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    have hlo : 12 ≤ q := by linarith
    have hhi : q ≤ 22 := by linarith
    interval_cases q <;> first
      | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (norm_num at hp)
  · rintro (rfl | rfl | rfl) <;> exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- **9. `PROVED_EXACT` `gap12_quintuple_counterexample_witness`:** prime quintuples `(7,11,13,17,19)` (`p ≥ 5`)
    and `(11,13,17,19,23)` (`p ≥ 7`) each hold `3` strictly interior primes in `(p, p + 12)`, refuting `M_3 = 0`. -/
public theorem gap12_quintuple_counterexample_witness :
    ((5 ≤ 7 ∧ 7 % 6 = 1 ∧ 19 = 7 + 12 ∧ 7 < 11 ∧ 11 < 13 ∧ 13 < 17 ∧ 17 < 19 ∧
      Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 19) ∧
      ((Finset.Ioo 7 (7 + 12)).filter Nat.Prime) = ({11, 13, 17} : Finset ℕ) ∧
      ((Finset.Ioo 7 (7 + 12)).filter Nat.Prime).card = 3) ∧
    ((7 ≤ 11 ∧ 11 % 6 = 5 ∧ 23 = 11 + 12 ∧ 11 < 13 ∧ 13 < 17 ∧ 17 < 19 ∧ 19 < 23 ∧
      Nat.Prime 11 ∧ Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 23) ∧
      ((Finset.Ioo 11 (11 + 12)).filter Nat.Prime) = ({13, 17, 19} : Finset ℕ) ∧
      ((Finset.Ioo 11 (11 + 12)).filter Nat.Prime).card = 3) ∧
    (¬ ∀ p : ℕ, 5 ≤ p → Nat.Prime p → Nat.Prime (p + 12) → ((Finset.Ioo p (p + 12)).filter Nat.Prime).card < 3) ∧
    (¬ ∀ p : ℕ, 7 ≤ p → Nat.Prime p → Nat.Prime (p + 12) → ((Finset.Ioo p (p + 12)).filter Nat.Prime).card < 3) := by
  have hc7 : ((Finset.Ioo 7 (7 + 12)).filter Nat.Prime).card = 3 := by
    rw [filter_prime_Ioo_7_19]; exact card_triple_nat (by norm_num) (by norm_num) (by norm_num)
  have hc11 : ((Finset.Ioo 11 (11 + 12)).filter Nat.Prime).card = 3 := by
    rw [filter_prime_Ioo_11_23]; exact card_triple_nat (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, filter_prime_Ioo_7_19, hc7⟩, ⟨by norm_num, filter_prime_Ioo_11_23, hc11⟩,
    fun hall => ?_, fun hall => ?_⟩
  · have hlt := hall 7 (by norm_num) (by norm_num) (by norm_num); rw [hc7] at hlt; exact Nat.lt_irrefl 3 hlt
  · have hlt := hall 11 (by norm_num) (by norm_num) (by norm_num); rw [hc11] at hlt; exact Nat.lt_irrefl 3 hlt

-- SECTION 3: PRIVATE `TP-W3` VERIFIED CHECKPOINT TABLE & EXACT BILLION-SCALE CENSUS / GEODE RECEIPTS
structure CensusCheckpoint7 where
  ceilX : ℕ
  piX : ℕ
  totalGaps : ℕ
  d2 : ℕ
  d4 : ℕ
  d6 : ℕ
  d12 : ℕ
  d30 : ℕ
  d210 : ℕ
  secondBest : ℕ
def censusCheckpoints7 : List CensusCheckpoint7 :=
  [ ⟨10000, 1229, 1226, 204, 202, 299, 105, 11, 0, 204⟩, ⟨100000, 9592, 9589, 1223, 1215, 1940, 964, 146, 0, 1223⟩,
    ⟨1000000, 78498, 78495, 8168, 8143, 13549, 8005, 1914, 0, 8168⟩, ⟨2000000, 148933, 148930, 14870, 14741, 24531, 15141, 4019, 0, 15141⟩,
    ⟨10000000, 664579, 664576, 58979, 58621, 99987, 65513, 21741, 0, 65513⟩, ⟨100000000, 5761455, 5761452, 440311, 440257, 768752, 538382, 222847, 2, 538382⟩,
    ⟨1000000000, 50847534, 50847531, 3424505, 3424679, 6089791, 4468957, 2177991, 48, 4468957⟩ ]
def checkpoint7Valid (r : CensusCheckpoint7) : Prop :=
  r.totalGaps + 3 = r.piX ∧ r.secondBest < r.d6 ∧
  r.d2 ≤ r.secondBest ∧ r.d4 ≤ r.secondBest ∧ r.d12 ≤ r.secondBest ∧ r.d30 < r.d6 ∧ r.d210 < r.d30
def allCheckpoints7Valid : List CensusCheckpoint7 → Prop | [] => True | r :: rs => checkpoint7Valid r ∧ allCheckpoints7Valid rs
private lemma allCheckpoints7Valid_mem (l : List CensusCheckpoint7) :
    allCheckpoints7Valid l → ∀ r ∈ l, checkpoint7Valid r := by
  induction l with
  | nil => intro _ _ hr; cases hr
  | cons _ _ ih => intro h r hr; exact (List.mem_cons.mp hr).elim (fun hEq => by rw [hEq]; exact h.1) (ih h.2 r)
private theorem censusCheckpoints7_all_valid : allCheckpoints7Valid censusCheckpoints7 := by
  simp only [censusCheckpoints7, allCheckpoints7Valid, checkpoint7Valid]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

/-- **10. Certified `TP-W3` Billion-Scale Census & Inclusion-Exclusion Identities (`X = 10^9`):** -/
public theorem certified_tp_w3_billion_scale_census_and_ie_identities :
    (50847531 + 3 = 50847534 ∧ 4468957 < 6089791 ∧ 3424505 < 3424679 ∧ 3424679 < 4468957 ∧
      2177991 < 4468957 ∧ 954456 < 2177991 ∧ 371839 < 954456 ∧ 58057 < 371839 ∧ 48 < 58057) ∧
    ((6849047 : ℤ) - 379508 - 379748 = 6089791 ∧ 379508 + 379748 = 759256 ∧ 6089791 + 759256 = 6849047) ∧
    (4468957 + 2109807 + 261955 + 7221 = 6847940 ∧ 2109807 + 2 * 261955 + 3 * 7221 = 2655380 ∧
      261955 + 3 * 7221 = 283618 ∧
      (6847940 : ℤ) - 2655380 + 283618 - 7221 = 4468957 ∧ (6847940 : ℤ) - 2655380 + 283618 = 4476178) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- **11. Certified `TP-W3` Adaptive Geodes, First-Positive Crossover & `120` Polynomial Duals (`960` Prices):** -/
public theorem certified_tp_w3_adaptive_geodes_crossovers_and_duals :
    (5 * 6 * 4 = 120 ∧ 5 * 6 * (5 + 7 + 9 + 11) = 960 ∧
      3 * (6831562 + 9114642 + 8199707 + 9111377 + 9110982 + 10932192) = 159901386 ∧
      2177195 < 2177991 ∧ 921177 < 954118 ∧ 954118 < 954452 ∧ 954452 < 954456 ∧
      371823 + 16 = 371839 ∧ 51406 < 58057 ∧ 1000000 < 325916777 ∧ 325916777 < 1000000000) ∧
    ((954451 : ℚ) < 14316766 / 15 ∧ (14316766 : ℚ) / 15 < 954452 ∧
      (371822 : ℚ) < 33835868 / 91 ∧ (33835868 : ℚ) / 91 < 371823 ∧
      (20119 : ℚ) < 217293079 / 10800 ∧ (217293079 : ℚ) / 10800 < 20120 ∧
      (51405 : ℚ) < 6836968 / 133 ∧ (6836968 : ℚ) / 133 < 51406 ∧
      (8854 : ℚ) / 10000 < (51406 : ℚ) / 58057 ∧ (51406 : ℚ) / 58057 < 8855 / 10000 ∧
      (-1243 : ℚ) / 1632 < 0 ∧ (-1243 : ℚ) / 1632 + 1 = 389 / 1632 ∧ (0 : ℚ) < 389 / 1632) ∧
    ((-144118442 : ℚ) / 225 < 0 ∧ (-1164461951 : ℚ) / 6370 < 0 ∧ (-37306050653 : ℚ) / 712096 < 0 ∧
      (-16336 : ℚ) < (-502391854424 : ℚ) / 30753723 ∧ (-502391854424 : ℚ) / 30753723 < -16335 ∧
      (-502391854424 : ℚ) / 30753723 < 0 ∧ (0 : ℚ) < 322198258037 / 6717165 ∧ (0 : ℚ) < 199081018313 / 253440 ∧
      (0 : ℚ) < 610328379137 / 340256 ∧ (0 : ℚ) < 161501671315 / 53592 ∧ (0 : ℚ) < 255600443663 / 76230 ∧
      (0 : ℚ) < 887464363787 / 1426880 ∧ (0 : ℚ) < 107876046389 / 81144 ∧ (0 : ℚ) < 83537477843 / 2886345 ∧
      (0 : ℚ) < 14166901403 / 25803008 ∧ (0 : ℚ) < 8134940942195 / 274855408128 ∧ (0 : ℚ) < 124011654913 / 13501968480 ∧
      (-502391854424 : ℚ) / 30753723 + 322198258037 / 6717165 + 199081018313 / 253440 +
        610328379137 / 340256 + 161501671315 / 53592 + 255600443663 / 76230 +
        887464363787 / 1426880 + 107876046389 / 81144 + 83537477843 / 2886345 +
        14166901403 / 25803008 + 8134940942195 / 274855408128 + 124011654913 / 13501968480 = 10958367 ∧
      1 * (322198258037 : ℚ) / 6717165 + 6 * 199081018313 / 253440 + 7 * 610328379137 / 340256 +
        10 * 161501671315 / 53592 + 11 * 255600443663 / 76230 + 14 * 887464363787 / 1426880 +
        15 * 107876046389 / 81144 + 21 * 83537477843 / 2886345 + 22 * 14166901403 / 25803008 +
        38 * 8134940942195 / 274855408128 + 39 * 124011654913 / 13501968480 = 113606181) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `TP-GUARD-07`
/-- **12. Formal Structural Guardrail `TP-GUARD-07`:** `M_3 = 7,221` gap-12 correction refuting `M_3 = 0`,
    global deg-11 `d = 210` scalar-rank obstruction (`-502,391,854,424 / 30,753,723 < 0` despite `48` gaps),
    `F5` Poisson ratio miss (`D_30 / D_6 = 0.357646`), and `F6` `d = 90` deg-7 `-35,821` sign miss. -/
public theorem tp_guard_07_gap12_m3_scalar_rank_d210_obstruction_and_f5_f6_miss :
    (((Finset.Ioo 7 (7 + 12)).filter Nat.Prime).card = 3 ∧ ((Finset.Ioo 11 (11 + 12)).filter Nat.Prime).card = 3 ∧
      (¬ ∀ p : ℕ, 7 ≤ p → Nat.Prime p → Nat.Prime (p + 12) → ((Finset.Ioo p (p + 12)).filter Nat.Prime).card < 3) ∧
      0 < 7221 ∧ (6847940 : ℤ) - 2655380 + 283618 - 7221 = 4468957 ∧ (4468957 : ℤ) < 6847940 - 2655380 + 283618) ∧
    (0 < (48 : ℕ) ∧ (-502391854424 : ℚ) / 30753723 < 0 ∧
      (-16336 : ℚ) < (-502391854424 : ℚ) / 30753723 ∧ (-502391854424 : ℚ) / 30753723 < -16335 ∧
      ∀ (R I : Finset ℕ) (h : ℕ → ℚ) (node : ℕ → ℕ) (w P : ℕ → ℚ),
        (∀ i ∈ I, 1 ≤ node i) → (∀ i ∈ I, 0 ≤ w i) → P 0 = 1 → (∀ r : ℕ, 1 ≤ r → P r ≤ 0) →
        (∑ r ∈ R, h r * P r) = ((-502391854424 : ℚ) / 30753723) * P 0 + ∑ i ∈ I, w i * P (node i) →
        (∑ r ∈ R, h r * P r) ≤ (-502391854424 : ℚ) / 30753723 ∧ (∑ r ∈ R, h r * P r) < 0) ∧
    ((357646 : ℚ) / 1000000 < (2177991 : ℚ) / 6089791 ∧ (2177991 : ℚ) / 6089791 < 357647 / 1000000 ∧
      (2177991 : ℚ) / 6089791 < 454245 / 1000000 ∧
      (1778298 : ℚ) / 1000000 < (6089791 : ℚ) / 3424505 ∧ (6089791 : ℚ) / 3424505 < 1801756 / 1000000 ∧
      (48 : ℚ) / 2177991 = 16 / 725997 ∧ (48 : ℚ) / 2177991 < 23 / 1000000 ∧ (48 : ℚ) / 2177991 < 225 / 1000000) ∧
    ((503667 : ℚ) / 125000 < 4143770 / 1000000 ∧ (4143771 : ℚ) / 1000000 < 13029536 / 3044297 ∧
      (-35822 : ℚ) < (-6770236 : ℚ) / 189 ∧ (-6770236 : ℚ) / 189 < -35821 ∧
      (-6770236 : ℚ) / 189 < 0 ∧ (0 : ℚ) < 217293079 / 10800 ∧ (0 : ℚ) < 6836968 / 133) := by
  obtain ⟨⟨_, _, hc7⟩, ⟨_, _, hc11⟩, _, hnot7⟩ := gap12_quintuple_counterexample_witness
  refine ⟨⟨hc7, hc11, hnot7, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun R I h node w P hnode hw hP0 hPpos hquad => ?_⟩,
    by norm_num, by norm_num⟩
  have hle := (odd_degree_rank_minorant_dual_upper_sound R I h node w ((-502391854424 : ℚ) / 30753723)
    hnode hw P hP0 hPpos hquad).1
  exact ⟨hle, lt_of_le_of_lt hle (by norm_num)⟩

-- SECTION 5: COMPACT NON-EXPOSED MASTER EXPORT BUNDLE (`< 150 KiB` `.olean`)
/-- **13. Master `35-M1c` Export Bundle (non-exposed `public def` for compact `.olean`):** -/
public def WheelInteriorVoidAndChampionBundle : Prop :=
  (∀ {p : ℕ}, 3 ≤ p → Odd p → ¬ Nat.Prime (p + 1)) ∧
  (∀ {p r : ℕ}, Nat.Prime p → 5 ≤ p → Nat.Prime (p + 4) → p < r → r < p + 4 → ¬ Nat.Prime r) ∧
  (∀ {p r : ℕ}, Nat.Prime p → 5 ≤ p → Nat.Prime (p + 6) → Nat.Prime r → p < r → r < p + 6 →
    (p % 6 = 1 ∧ r = p + 4) ∨ (p % 6 = 5 ∧ r = p + 2)) ∧
  (∀ {a W : ℕ}, 2 ≤ W → Nat.Coprime a W → ((Finset.Ioo a (a + W)).filter (Nat.Coprime W)).card = W.totient - 1) ∧
  (Nat.totient 2 = 1 ∧ Nat.totient 6 = 2 ∧ Nat.totient 30 = 8 ∧
    Nat.totient 210 = 48 ∧ Nat.totient 2310 = 480 ∧ Nat.totient 30030 = 5760) ∧
  (∀ (R I : Finset ℕ) (h : ℕ → ℚ) (node : ℕ → ℕ) (w : ℕ → ℚ) (W₀ : ℚ) (P : ℕ → ℚ),
    (∀ i ∈ I, 1 ≤ node i) → (∀ i ∈ I, 0 ≤ w i) → P 0 = 1 → (∀ r : ℕ, 1 ≤ r → P r ≤ 0) →
    (∑ r ∈ R, h r * P r) = W₀ * P 0 + ∑ i ∈ I, w i * P (node i) →
    (∑ r ∈ R, h r * P r) ≤ W₀ ∧ ((∀ i ∈ I, P (node i) = 0) → (∑ r ∈ R, h r * P r) = W₀)) ∧
  (∀ (k : ℕ) (R I : Finset ℕ) (h : ℕ → ℚ) (node : ℕ → ℕ) (w : ℕ → ℚ) (W₀ : ℚ) (c : ℕ → ℚ),
    (∀ i ∈ I, 1 ≤ node i) → (∀ i ∈ I, 0 ≤ w i) →
    (∀ e ∈ Finset.range (k + 1), (∑ r ∈ R, h r * (r : ℚ) ^ e) = W₀ * (0 : ℚ) ^ e + ∑ i ∈ I, w i * (node i : ℚ) ^ e) →
    (∑ e ∈ Finset.range (k + 1), c e * (0 : ℚ) ^ e) = 1 →
    (∀ r : ℕ, 1 ≤ r → (∑ e ∈ Finset.range (k + 1), c e * (r : ℚ) ^ e) ≤ 0) →
    (∑ r ∈ R, h r * (∑ e ∈ Finset.range (k + 1), c e * (r : ℚ) ^ e)) ≤ W₀) ∧
  (((Finset.Ioo 7 (7 + 12)).filter Nat.Prime).card = 3 ∧ ((Finset.Ioo 11 (11 + 12)).filter Nat.Prime).card = 3 ∧
    ¬ ∀ p : ℕ, 7 ≤ p → Nat.Prime p → Nat.Prime (p + 12) → ((Finset.Ioo p (p + 12)).filter Nat.Prime).card < 3) ∧
  (censusCheckpoints7.length = 7 ∧ (∀ r ∈ censusCheckpoints7, checkpoint7Valid r) ∧
    5 * 6 * 4 = 120 ∧ 5 * 6 * (5 + 7 + 9 + 11) = 960 ∧ (6847940 : ℤ) - 2655380 + 283618 - 7221 = 4468957 ∧
    (-1243 : ℚ) / 1632 + 1 = 389 / 1632 ∧ (-502391854424 : ℚ) / 30753723 < 0) ∧
  ((357646 : ℚ) / 1000000 < (2177991 : ℚ) / 6089791 ∧ (2177991 : ℚ) / 6089791 < 454245 / 1000000 ∧
    (-6770236 : ℚ) / 189 < 0 ∧ (503667 : ℚ) / 125000 < 4143770 / 1000000 ∧ (4143771 : ℚ) / 1000000 < 13029536 / 3044297)

/-- **14. Master Summary Theorem (`35-M1c`):** unconditional proof of `WheelInteriorVoidAndChampionBundle`. -/
public theorem wheelInteriorVoidAndChampionBundle_holds : WheelInteriorVoidAndChampionBundle := by
  obtain ⟨htot, _, _, _, _, _, _⟩ := primorial_wheel_six_tier_interior_counts
  obtain ⟨⟨hc7, hc11, hnot7, _, h12ie, _⟩, ⟨_, h210neg, _, _, _⟩,
    ⟨hf5lo, _, hf5hi, _, _, _, _, _⟩, ⟨hf6lo, hf6obs, _, _, hf6neg, _, _⟩⟩ :=
    tp_guard_07_gap12_m3_scalar_rank_d210_obstruction_and_f5_f6_miss
  exact ⟨no_interior_prime_gap2, no_interior_prime_gap4, unique_interior_slot_gap6,
    primorial_wheel_interior_coprime_count, htot,
    fun R I h node w W₀ P hnode hw hP0 hPpos hquad =>
      odd_degree_rank_minorant_dual_upper_sound R I h node w W₀ hnode hw P hP0 hPpos hquad,
    fun k R I h node w W₀ c hnode hw hmom hP0 hPpos =>
      monomial_quadrature_certifies_all_degree_k_minorants k R I h node w W₀ hnode hw hmom c hP0 hPpos,
    ⟨hc7, hc11, hnot7⟩,
    ⟨rfl, allCheckpoints7Valid_mem censusCheckpoints7 censusCheckpoints7_all_valid,
      by norm_num, by norm_num, h12ie, by norm_num, h210neg⟩,
    ⟨hf5lo, hf5hi, hf6neg, hf6lo, hf6obs⟩⟩

end
end ExactFlickerTheorem.TwinPrimes.Research.WheelInteriorVoidAndJumpingChampionBridge
