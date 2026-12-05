module

public import Goldbach.Research.PairedContinuation.LemniscateGoldbachVoidAndQuotientShearBridge
public import Goldbach.Research.PairedContinuation.VarFlogAbsorberDepth5AndPronicSemiprimeBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachV13TwoClockMod3RenewalAndCounterexampleBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules (gpfOf)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LemniscateGoldbachVoidAndQuotientShearBridge (unbalanced_large_prime_unique_and_gpf)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.VarFlogAbsorberDepth5AndPronicSemiprimeBridge (varFlogWitness_absorber_transfer_sub)

/-!
# `27-M2b` — `V3.2-GB-01/02` + Saito v3/v4.5 V13 Two-Clock, Mod-3 Renewal & Counterexamples
Pure discrete `ℕ / ℤ / ℚ` `LAW-4`/`LAW-5` bridge (`0` continuous imports):
(1) `V3.2-GB-01` + `R37-GUARD-W2-01` V13 dedup `H - A_miss_y = S_bal + R_rep + 2*T_tri` & `S_unbal` irreducibility;
(2) `M ≡ 1 (mod 3)` phase lock, `E ↦ E+2`/`E+4` zero-persistence, & three-frame `∑ W(M+i,ℓ) ≥ n - B₂ + P₂`;
(3) Forced mod-3 phase-switch two-arm renewal shears `(-2 + 6k, 4 - 6k)` & MUR radius shift `3 - 6k`;
(4) `GB-GUARD-V13-01` infinite `M = ℓ(ℓ-1)` (`ℓ ≡ 4 mod 15, ℓ ≥ 19`) family & `M = 342, ℓ = 19` (`{19,23,29,31}`);
(5) `GB-GUARD-V13-02` general CRT `2M = ℓ(ℓ+h)+L`, thin `2M = ℓ² + 115`, & `M = 3319, ℓ = 73` (`{73,79,83,89}`).
-/

private theorem coprime_six_mod_two_three {n : ℕ} (h : Nat.Coprime n 6) : n % 2 = 1 ∧ (n % 3 = 1 ∨ n % 3 = 2) := by
  have h2 : n % 2 ≠ 0 := fun h0 => by have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (show 2 ∣ 6 by norm_num); rw [h.gcd_eq_one] at hd; linarith [Nat.le_of_dvd zero_lt_one hd]
  have h3 : n % 3 ≠ 0 := fun h0 => by have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (show 3 ∣ 6 by norm_num); rw [h.gcd_eq_one] at hd; linarith [Nat.le_of_dvd zero_lt_one hd]
  have _ := Nat.mod_lt n (by norm_num : 0 < 2); have _ := Nat.mod_lt n (by norm_num : 0 < 3)
  exact ⟨by interval_cases n % 2 <;> [exact absurd rfl h2; rfl], by interval_cases n % 3 <;> [exact absurd rfl h3; exact Or.inl rfl; exact Or.inr rfl]⟩

private theorem coprime_six_of_mod_two_three {n : ℕ} (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) : Nat.Coprime n 6 :=
  (Nat.coprime_mul_iff_right.mpr ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by rw [Nat.dvd_iff_mod_eq_zero] at hd; linarith).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => h3 (Nat.dvd_iff_mod_eq_zero.mp hd)).symm⟩ : Nat.Coprime n (2 * 3))

private theorem coprime_six_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime p 6 :=
  (Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes hp Nat.prime_two).mpr (by linarith), (Nat.coprime_primes hp Nat.prime_three).mpr (by linarith)⟩ : Nat.Coprime p (2 * 3))

private theorem three_frame_pointwise {d0 d1 d2 p0 p1 p2 : Prop}
    [Decidable d0] [Decidable d1] [Decidable d2] [Decidable p0] [Decidable p1] [Decidable p2]
    (htr : (¬ d0 ∧ d1 ∧ d2) ∨ (d0 ∧ ¬ d1 ∧ d2) ∨ (d0 ∧ d1 ∧ ¬ d2)) :
    ((if d0 then 1 else 0) + (if d1 then 1 else 0) + (if d2 then 1 else 0) = 2) ∧
    ((if (d0 ∧ ¬ p0) ∧ (d1 ∧ ¬ p1) then 1 else 0) + (if (d0 ∧ ¬ p0) ∧ (d2 ∧ ¬ p2) then 1 else 0) + (if (d1 ∧ ¬ p1) ∧ (d2 ∧ ¬ p2) then 1 else 0) ≤ 1) ∧
    ((if d0 ∧ p0 then 1 else 0) + (if d1 ∧ p1 then 1 else 0) + (if d2 ∧ p2 then 1 else 0) +
      ((if (d0 ∧ ¬ p0) ∧ (d1 ∧ ¬ p1) then 1 else 0) + (if (d0 ∧ ¬ p0) ∧ (d2 ∧ ¬ p2) then 1 else 0) + (if (d1 ∧ ¬ p1) ∧ (d2 ∧ ¬ p2) then 1 else 0)) =
      1 + ((if (d0 ∧ p0) ∧ (d1 ∧ p1) then 1 else 0) + (if (d0 ∧ p0) ∧ (d2 ∧ p2) then 1 else 0) + (if (d1 ∧ p1) ∧ (d2 ∧ p2) then 1 else 0))) := by
  rcases htr with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    rcases Decidable.em p0 with hp0 | hp0 <;> rcases Decidable.em p1 with hp1 | hp1 <;> rcases Decidable.em p2 with hp2 | hp2 <;> simp [h0, h1, h2, hp0, hp1, hp2]

/-- `6`-clear V13 donor, prime-reflection win, and composite-reflection obstruction at frame `M + i`. -/
abbrev v13Donor6 (M ℓ k i : ℕ) : Prop := Nat.Coprime (2 * (M + i) - ℓ * k) 6
abbrev v13Win6 (M ℓ k i : ℕ) : Prop := v13Donor6 M ℓ k i ∧ (2 * (M + i) - ℓ * k).Prime
abbrev v13Obs6 (M ℓ k i : ℕ) : Prop := v13Donor6 M ℓ k i ∧ ¬ (2 * (M + i) - ℓ * k).Prime

-- Section 1: `V3.2-GB-01` V13 Two-Clock Deduplication & `R37-GUARD-W2-01` `S_unbal` Irreducibility

/-- **1. Exact V13 Two-Clock Deduplication & `S_unbal` Single-Hit Irreducibility (`V3.2-GB-01` / `R37-GUARD-W2-01`):** -/
theorem v13_twoClock_dedup_excess_and_sunbal_irreducibility
    {L₁ S_unbal P_pure S_bal R_rep T_tri A_miss_y H N_y W_y : ℕ}
    (hL1 : L₁ = S_unbal + P_pure) (hA : A_miss_y = L₁ + S_bal + R_rep + T_tri) (hH : H = L₁ + 2 * S_bal + 2 * R_rep + 3 * T_tri) :
    H = A_miss_y + (S_bal + R_rep + 2 * T_tri) ∧ A_miss_y ≤ H ∧ H - A_miss_y = S_bal + R_rep + 2 * T_tri ∧
    S_unbal ≤ A_miss_y ∧ (A_miss_y < N_y ↔ S_unbal + (A_miss_y - S_unbal) < N_y) ∧ ((S_bal = 0 ∧ R_rep = 0 ∧ T_tri = 0) ↔ H = A_miss_y) ∧
    (A_miss_y + W_y = N_y → (0 < W_y ↔ S_unbal + (A_miss_y - S_unbal) < N_y) ∧ H + W_y = N_y + (S_bal + R_rep + 2 * T_tri)) := by
  have hSadd : S_unbal + (A_miss_y - S_unbal) = A_miss_y := Nat.add_sub_of_le (by linarith)
  refine ⟨by linarith, by linarith, Nat.sub_eq_of_eq_add (by linarith), by linarith, by rw [hSadd],
    ⟨fun ⟨_, _, _⟩ => by linarith, fun _ => ⟨by linarith, by linarith, by linarith⟩⟩,
    fun _ => ⟨by rw [hSadd]; exact ⟨fun _ => by linarith, fun _ => by linarith⟩, by linarith⟩⟩

/-- **2. `#066` `S_unbal` Unique Small-Prime Hit Below `√E` & Finite `1 ≤ m ≤ 3` Multiplicity Partition:** -/
theorem sunbal_unique_small_prime_hit_and_finset_multiplicity_dedup
    {E x q : ℕ} (hx1 : 1 ≤ x) (hxE : x ≤ E) (hq : q.Prime) (hsqrt : E.sqrt < q)
    (hqx : q ∣ x) (hcof : (x / q).Prime) (A : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ a ∈ A, 1 ≤ m a ∧ m a ≤ 3) :
    (x = (x / q) * q ∧ x / q ≤ E.sqrt ∧ x / q < q ∧ gpfOf x = q ∧ x.minFac = x / q ∧
      ∀ r : ℕ, r.Prime → r ∣ x → r ≤ E.sqrt → r = x / q) ∧
    (let L₁ := (A.filter (fun a => m a = 1)).card; let D₂ := (A.filter (fun a => m a = 2)).card
     let T₃ := (A.filter (fun a => m a = 3)).card; let H := ∑ a ∈ A, m a
     A.card = L₁ + D₂ + T₃ ∧ H = L₁ + 2 * D₂ + 3 * T₃ ∧ H - A.card = D₂ + 2 * T₃ ∧ ((∀ a ∈ A, m a = 1) ↔ H = A.card)) := by
  have hu := unbalanced_large_prime_unique_and_gpf hx1 hxE hq hsqrt hqx
  have hmul : x = (x / q) * q := by rw [mul_comm, Nat.mul_div_cancel' hqx]
  have hnp : ¬ x.Prime := by rw [hmul]; exact Nat.not_prime_mul (by linarith [hcof.two_le]) (by linarith [hq.two_le])
  have huniq : ∀ r : ℕ, r.Prime → r ∣ x → r ≤ E.sqrt → r = x / q := fun r hr hrx hrle => by
    rcases hr.dvd_mul.mp (show r ∣ (x / q) * q by rw [← hmul]; exact hrx) with hdc | hdq
    · exact (Nat.prime_dvd_prime_iff_eq hr hcof).mp hdc
    · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp hdq; linarith
  refine ⟨⟨hmul, hu.1, hu.2.1, hu.2.2.2.2.1,
    huniq x.minFac (Nat.minFac_prime (by nlinarith [hcof.two_le, hq.two_le])) (Nat.minFac_dvd x) (hu.2.2.2.2.2 hnp).2.2.1, huniq⟩, ?_⟩; dsimp only
  have hcard : A.card = (A.filter (fun a => m a = 1)).card + (A.filter (fun a => m a = 2)).card + (A.filter (fun a => m a = 3)).card := by
    simp only [Finset.card_filter]; rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => by obtain ⟨_, _⟩ := hm a ha; interval_cases m a <;> simp
  have hsum : ∑ a ∈ A, m a = (A.filter (fun a => m a = 1)).card + 2 * (A.filter (fun a => m a = 2)).card + 3 * (A.filter (fun a => m a = 3)).card := by
    simp only [Finset.card_filter, Finset.mul_sum]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => by obtain ⟨_, _⟩ := hm a ha; interval_cases m a <;> simp
  refine ⟨hcard, hsum, Nat.sub_eq_of_eq_add (by linarith), ⟨fun hall => by rw [Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl fun a ha => hall a ha, fun hEq a ha => ?_⟩⟩
  have h2z : (A.filter (fun b => m b = 2)).card = 0 := by linarith
  have h3z : (A.filter (fun b => m b = 3)).card = 0 := by linarith
  obtain ⟨_, _⟩ := hm a ha; interval_cases hma : m a
  · rfl
  · exfalso; have : 0 < (A.filter (fun b => m b = 2)).card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hma⟩⟩; linarith
  · exfalso; have : 0 < (A.filter (fun b => m b = 3)).card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hma⟩⟩; linarith

-- Section 2: `M ≡ 1 (mod 3)` Transport Disjointness, Zero-Persistence & Three-Frame Lower Bound

/-- **3. `M ≡ 1 (mod 3)` Transport Phase Lock, Step Disjointness & Unique Seed-`3` Exception (`RATCHET.md`):** -/
theorem mod3_one_transport_phase_lock_and_step_disjointness {M : ℕ} (hM : M % 3 = 1) :
    (∀ x ≤ 2 * M, Nat.Coprime x 6 → Nat.Coprime (2 * M - x) 6 → x % 3 = 1 ∧ (2 * M - x) % 3 = 1) ∧
    (∀ x ≤ 2 * (M + 1), Nat.Coprime x 6 → Nat.Coprime (2 * (M + 1) - x) 6 → x % 3 = 2 ∧ (2 * (M + 1) - x) % 3 = 2) ∧
    (∀ x ≤ 2 * M, Nat.Coprime x 6 → ¬ (Nat.Coprime (2 * M - x) 6 ∧ Nat.Coprime (2 * (M + 1) - x) 6) ∧ (3 ∣ (2 * M - x) ∨ 3 ∣ (2 * (M + 1) - x))) ∧
    (∀ g : ℕ, g.Prime → 5 ≤ g → g < 2 * M → (2 * M - g).Prime → (2 * (M + 1) - g).Prime → 2 * M - g = 3 ∧ 2 * (M + 1) - g = 5) := by
  have h2M : (2 * M) % 3 = 2 := by rw [Nat.mul_mod, hM]
  have h2M1 : (2 * (M + 1)) % 3 = 1 := by rw [Nat.mul_mod, Nat.add_mod, hM]
  have hlock0 : ∀ x ≤ 2 * M, Nat.Coprime x 6 → Nat.Coprime (2 * M - x) 6 → x % 3 = 1 ∧ (2 * M - x) % 3 = 1 := fun x hle hx hrx => by
    have hs : (x % 3 + (2 * M - x) % 3) % 3 = 2 := by rw [← Nat.add_mod, Nat.add_sub_of_le hle, h2M]
    rcases (coprime_six_mod_two_three hx).2 with h1 | h2 <;> rcases (coprime_six_mod_two_three hrx).2 with r1 | r2 <;> simp_all
  have hlock1 : ∀ x ≤ 2 * (M + 1), Nat.Coprime x 6 → Nat.Coprime (2 * (M + 1) - x) 6 → x % 3 = 2 ∧ (2 * (M + 1) - x) % 3 = 2 := fun x hle hx hrx => by
    have hs : (x % 3 + (2 * (M + 1) - x) % 3) % 3 = 1 := by rw [← Nat.add_mod, Nat.add_sub_of_le hle, h2M1]
    rcases (coprime_six_mod_two_three hx).2 with h1 | h2 <;> rcases (coprime_six_mod_two_three hrx).2 with r1 | r2 <;> simp_all
  have hdiv3 : ∀ x ≤ 2 * M, Nat.Coprime x 6 → 3 ∣ (2 * M - x) ∨ 3 ∣ (2 * (M + 1) - x) := fun x hle hx => by
    have hstep : 2 * (M + 1) - x = (2 * M - x) + 2 := Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hle])
    have hs : (x % 3 + (2 * M - x) % 3) % 3 = 2 := by rw [← Nat.add_mod, Nat.add_sub_of_le hle, h2M]
    have _ := Nat.mod_lt (2 * M - x) (by norm_num : 0 < 3)
    rcases (coprime_six_mod_two_three hx).2 with h1 | h2 <;> interval_cases hr : (2 * M - x) % 3
    · exact Or.inl (Nat.dvd_of_mod_eq_zero hr)
    · exact Or.inr (Nat.dvd_of_mod_eq_zero (by rw [hstep, Nat.add_mod, hr]))
    · rw [h1] at hs; norm_num at hs
    · exact Or.inl (Nat.dvd_of_mod_eq_zero hr)
    · rw [h2] at hs; norm_num at hs
    · rw [h2] at hs; norm_num at hs
  refine ⟨hlock0, hlock1, fun x hle hx => ⟨fun ⟨hc0, hc1⟩ => by linarith [(hlock0 x hle hx hc0).1, (hlock1 x (by linarith) hx hc1).1],
    hdiv3 x hle hx⟩, fun g hg hg5 hglt hp0 hp1 => ?_⟩
  have hstep : 2 * (M + 1) - g = (2 * M - g) + 2 := Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hglt.le])
  rcases hdiv3 g hglt.le (coprime_six_of_prime_ge_five hg hg5) with hd0 | hd1
  · have h3 : 2 * M - g = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp0).mp hd0).symm; exact ⟨h3, by rw [hstep, h3]⟩
  · have h3 : 2 * (M + 1) - g = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp1).mp hd1).symm
    rw [show 2 * M - g = 1 by linarith] at hp0; exact absurd hp0 Nat.not_prime_one

/-- **4. Three-Step Common-Divisor Exclusion & `E ↦ E + 2` / `E + 4` Zero-Persistence (`R37-POS-W2-02`):** -/
theorem three_frame_obstruction_disjointness_and_zero_persistence (M ℓ x : ℕ) :
    ((ℓ ∣ M ∧ ℓ ∣ M + 1) → ℓ ∣ 1) ∧ ((ℓ ∣ M + 1 ∧ ℓ ∣ M + 2) → ℓ ∣ 1) ∧ ((ℓ ∣ M ∧ ℓ ∣ M + 2) → ℓ ∣ 2) ∧
    (3 ≤ ℓ → ¬ (ℓ ∣ M ∧ ℓ ∣ M + 1) ∧ ¬ (ℓ ∣ M + 1 ∧ ℓ ∣ M + 2) ∧ ¬ (ℓ ∣ M ∧ ℓ ∣ M + 2)) ∧
    (x % 2 = 1 → Nat.Coprime x (x + 2) ∧ Nat.Coprime (x + 2) (x + 4) ∧ Nat.Coprime x (x + 4)) := by
  have h01 : (ℓ ∣ M ∧ ℓ ∣ M + 1) → ℓ ∣ 1 := fun ⟨h0, h1⟩ => by simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub h1 h0
  have h12 : (ℓ ∣ M + 1 ∧ ℓ ∣ M + 2) → ℓ ∣ 1 := fun ⟨h1, h2⟩ => by have := Nat.dvd_sub h2 h1; rwa [show M + 2 - (M + 1) = 1 from Nat.sub_eq_of_eq_add (by ring)] at this
  have h02 : (ℓ ∣ M ∧ ℓ ∣ M + 2) → ℓ ∣ 2 := fun ⟨h0, h2⟩ => by simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub h2 h0
  have hc2 : ∀ y : ℕ, y % 2 = 1 → Nat.Coprime y 2 := fun y hy => (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by rw [Nat.dvd_iff_mod_eq_zero] at hd; linarith).symm
  exact ⟨h01, h12, h02, fun h3 => ⟨fun h => by linarith [Nat.le_of_dvd zero_lt_one (h01 h)], fun h => by linarith [Nat.le_of_dvd zero_lt_one (h12 h)],
      fun h => by linarith [Nat.le_of_dvd (by norm_num) (h02 h)]⟩,
    fun hx => ⟨Nat.coprime_self_add_right.mpr (hc2 x hx), Nat.coprime_self_add_right.mpr (hc2 (x + 2) (by rw [Nat.add_mod, hx])),
      Nat.coprime_self_add_right.mpr (show Nat.Coprime x (2 * 2) from Nat.coprime_mul_iff_right.mpr ⟨hc2 x hx, hc2 x hx⟩)⟩⟩

/-- **5. Exact Three-Frame V13 Identity & Lower Bound (`∑ W(M + i, ℓ) ≥ n - B₂ + P₂`):** -/
theorem three_frame_v13_exact_identity_and_lower_bound
    (M ℓ : ℕ) (P : Finset ℕ) (hP : ∀ k ∈ P, (ℓ * k) % 2 = 1 ∧ ℓ * k ≤ 2 * M)
    (W_full : Fin 3 → ℕ) (hfull : ∀ i : Fin 3, (P.filter (fun k => v13Win6 M ℓ k i.1)).card ≤ W_full i) :
    let n := P.card
    let D_tot := (P.filter (fun k => v13Donor6 M ℓ k 0)).card + (P.filter (fun k => v13Donor6 M ℓ k 1)).card + (P.filter (fun k => v13Donor6 M ℓ k 2)).card
    let W_com := (P.filter (fun k => v13Win6 M ℓ k 0)).card + (P.filter (fun k => v13Win6 M ℓ k 1)).card + (P.filter (fun k => v13Win6 M ℓ k 2)).card
    let B₂ := (P.filter (fun k => v13Obs6 M ℓ k 0 ∧ v13Obs6 M ℓ k 1)).card + (P.filter (fun k => v13Obs6 M ℓ k 0 ∧ v13Obs6 M ℓ k 2)).card + (P.filter (fun k => v13Obs6 M ℓ k 1 ∧ v13Obs6 M ℓ k 2)).card
    let P₂ := (P.filter (fun k => v13Win6 M ℓ k 0 ∧ v13Win6 M ℓ k 1)).card + (P.filter (fun k => v13Win6 M ℓ k 0 ∧ v13Win6 M ℓ k 2)).card + (P.filter (fun k => v13Win6 M ℓ k 1 ∧ v13Win6 M ℓ k 2)).card
    D_tot = 2 * n ∧ B₂ ≤ n ∧ W_com + B₂ = n + P₂ ∧ W_com = n - B₂ + P₂ ∧ n - B₂ + P₂ ≤ W_full 0 + W_full 1 + W_full 2 ∧ n - B₂ ≤ W_full 0 + W_full 1 + W_full 2 ∧
    (M % 3 = 1 → (∀ k ∈ P, Nat.Coprime (ℓ * k) 6) → (P.filter (fun k => v13Obs6 M ℓ k 0 ∧ v13Obs6 M ℓ k 1)).card = 0 ∧ (P.filter (fun k => v13Win6 M ℓ k 0 ∧ v13Win6 M ℓ k 1)).card = 0) := by
  dsimp only
  have htr : ∀ k ∈ P, (¬ v13Donor6 M ℓ k 0 ∧ v13Donor6 M ℓ k 1 ∧ v13Donor6 M ℓ k 2) ∨ (v13Donor6 M ℓ k 0 ∧ ¬ v13Donor6 M ℓ k 1 ∧ v13Donor6 M ℓ k 2) ∨ (v13Donor6 M ℓ k 0 ∧ v13Donor6 M ℓ k 1 ∧ ¬ v13Donor6 M ℓ k 2) := by
    intro k hk; obtain ⟨hodd, hle⟩ := hP k hk; set x0 := 2 * M - ℓ * k
    have hx1 : 2 * (M + 1) - ℓ * k = x0 + 2 := Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hle])
    have hx2 : 2 * (M + 2) - ℓ * k = x0 + 4 := Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hle])
    have hx0_odd : x0 % 2 = 1 := by
      have hs : (x0 % 2 + (ℓ * k) % 2) % 2 = 0 := by rw [← Nat.add_mod, Nat.sub_add_cancel hle, Nat.mul_mod]; norm_num
      have _ := Nat.mod_lt x0 (by norm_num : 0 < 2); interval_cases x0 % 2 <;> [(rw [hodd] at hs; norm_num at hs); rfl]
    have hnd3 : ∀ y : ℕ, y % 3 = 0 → ¬ Nat.Coprime y 6 := fun y hy hc => by rcases (coprime_six_mod_two_three hc).2 with h | h <;> linarith
    have _ := Nat.mod_lt x0 (by norm_num : 0 < 3); unfold v13Donor6; simp only [add_zero]; rw [hx1, hx2]
    interval_cases hr : x0 % 3
    · exact Or.inl ⟨hnd3 _ hr, coprime_six_of_mod_two_three (by rw [Nat.add_mod, hx0_odd]) (by rw [Nat.add_mod, hr]; norm_num), coprime_six_of_mod_two_three (by rw [Nat.add_mod, hx0_odd]) (by rw [Nat.add_mod, hr]; norm_num)⟩
    · exact Or.inr (Or.inl ⟨coprime_six_of_mod_two_three hx0_odd (by rw [hr]; norm_num), hnd3 _ (by rw [Nat.add_mod, hr]), coprime_six_of_mod_two_three (by rw [Nat.add_mod, hx0_odd]) (by rw [Nat.add_mod, hr]; norm_num)⟩)
    · exact Or.inr (Or.inr ⟨coprime_six_of_mod_two_three hx0_odd (by rw [hr]; norm_num), coprime_six_of_mod_two_three (by rw [Nat.add_mod, hx0_odd]) (by rw [Nat.add_mod, hr]; norm_num), hnd3 _ (by rw [Nat.add_mod, hr])⟩)
  have hD : (P.filter (fun k => v13Donor6 M ℓ k 0)).card + (P.filter (fun k => v13Donor6 M ℓ k 1)).card + (P.filter (fun k => v13Donor6 M ℓ k 2)).card = 2 * P.card := by
    simp only [Finset.card_filter]; rw [Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => by simpa using (three_frame_pointwise (p0 := True) (p1 := True) (p2 := True) (htr k hk)).1
  have hBle : (P.filter (fun k => v13Obs6 M ℓ k 0 ∧ v13Obs6 M ℓ k 1)).card + (P.filter (fun k => v13Obs6 M ℓ k 0 ∧ v13Obs6 M ℓ k 2)).card + (P.filter (fun k => v13Obs6 M ℓ k 1 ∧ v13Obs6 M ℓ k 2)).card ≤ P.card := by
    simp only [Finset.card_filter]; rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k hk => (three_frame_pointwise (p0 := (2 * (M + 0) - ℓ * k).Prime) (p1 := (2 * (M + 1) - ℓ * k).Prime) (p2 := (2 * (M + 2) - ℓ * k).Prime) (htr k hk)).2.1
  have hEq : (P.filter (fun k => v13Win6 M ℓ k 0)).card + (P.filter (fun k => v13Win6 M ℓ k 1)).card + (P.filter (fun k => v13Win6 M ℓ k 2)).card +
      ((P.filter (fun k => v13Obs6 M ℓ k 0 ∧ v13Obs6 M ℓ k 1)).card + (P.filter (fun k => v13Obs6 M ℓ k 0 ∧ v13Obs6 M ℓ k 2)).card + (P.filter (fun k => v13Obs6 M ℓ k 1 ∧ v13Obs6 M ℓ k 2)).card) =
      P.card + ((P.filter (fun k => v13Win6 M ℓ k 0 ∧ v13Win6 M ℓ k 1)).card + (P.filter (fun k => v13Win6 M ℓ k 0 ∧ v13Win6 M ℓ k 2)).card + (P.filter (fun k => v13Win6 M ℓ k 1 ∧ v13Win6 M ℓ k 2)).card) := by
    simp only [Finset.card_filter]; rw [Finset.card_eq_sum_ones]; simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => (three_frame_pointwise (p0 := (2 * (M + 0) - ℓ * k).Prime) (p1 := (2 * (M + 1) - ℓ * k).Prime) (p2 := (2 * (M + 2) - ℓ * k).Prime) (htr k hk)).2.2
  have hf0 := hfull 0; have hf1 := hfull 1; have hf2 := hfull 2; simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hf0 hf1 hf2
  have _ := Nat.sub_add_cancel hBle
  refine ⟨hD, hBle, hEq, by linarith, by linarith, by linarith, fun hM1 hcop => ?_⟩
  have hdisj := (mod3_one_transport_phase_lock_and_step_disjointness hM1).2.2.1
  exact ⟨by rw [Finset.filter_eq_empty_iff.mpr fun k hk ⟨⟨hd0, _⟩, ⟨hd1, _⟩⟩ => (hdisj (ℓ * k) (hP k hk).2 (hcop k hk)).1 ⟨hd0, hd1⟩, Finset.card_empty],
    by rw [Finset.filter_eq_empty_iff.mpr fun k hk ⟨⟨hd0, _⟩, ⟨hd1, _⟩⟩ => (hdisj (ℓ * k) (hP k hk).2 (hcop k hk)).1 ⟨hd0, hd1⟩, Finset.card_empty]⟩

-- Section 3: Forced Mod-3 Phase-Switch Two-Arm Renewal Shears `(-2 + 6k, 4 - 6k)`

/-- **6. Forced Mod-3 Phase-Switch Two-Arm Renewal Shears (`RATCHET.md` / `EXTRA.md`):** -/
theorem forced_mod3_phase_switch_two_arm_renewal_shears
    {E x p δ_L δ_U : ℤ} (hE : E % 6 = 2) (hsum : x + p = E)
    (hx : x % 6 = 1 ∨ x % 6 = 5) (hp : p % 6 = 1 ∨ p % 6 = 5) (hδ : δ_L + δ_U = 2)
    (hx' : (x + δ_L) % 6 = 1 ∨ (x + δ_L) % 6 = 5) (hp' : (p + δ_U) % 6 = 1 ∨ (p + δ_U) % 6 = 5) :
    (x % 6 = 1 ∧ p % 6 = 1 ∧ (x + δ_L) % 6 = 5 ∧ (p + δ_U) % 6 = 5 ∧ (E + 2) % 6 = 4) ∧
    (δ_L % 6 = 4 ∧ δ_U % 6 = 4 ∧ δ_L ≠ 0 ∧ δ_U ≠ 0) ∧
    (∃ k : ℤ, δ_L = -2 + 6 * k ∧ δ_U = 4 - 6 * k) ∧ (∃ k' : ℤ, δ_L = 4 - 6 * k' ∧ δ_U = -2 + 6 * k') ∧
    (4 ≤ max |δ_L| |δ_U| ∧ (max |δ_L| |δ_U| = 4 ↔ (δ_L = -2 ∧ δ_U = 4) ∨ (δ_L = 4 ∧ δ_U = -2))) := by
  have hE' : (E + 2) % 6 = 4 := by rw [Int.add_emod, hE]; norm_num
  have hs0 : (x % 6 + p % 6) % 6 = 2 := by rw [← Int.add_emod, hsum, hE]
  have hxp : x % 6 = 1 ∧ p % 6 = 1 := by rcases hx with h1 | h5 <;> rcases hp with q1 | q5 <;> simp_all
  have hs1 : ((x + δ_L) % 6 + (p + δ_U) % 6) % 6 = 4 := by rw [← Int.add_emod, show (x + δ_L) + (p + δ_U) = E + 2 by linarith, hE']
  have hxp' : (x + δ_L) % 6 = 5 ∧ (p + δ_U) % 6 = 5 := by rcases hx' with h1 | h5 <;> rcases hp' with q1 | q5 <;> simp_all
  have hstep : ∀ a δ : ℤ, a % 6 = 1 → (a + δ) % 6 = 5 → δ % 6 = 4 := fun a δ ha ha' => by
    have _ := Int.mul_ediv_add_emod a 6; have _ := Int.mul_ediv_add_emod (a + δ) 6
    rw [show δ = 4 + 6 * ((a + δ) / 6 - a / 6) by linarith, Int.add_mul_emod_self_left]; norm_num
  have hδL4 : δ_L % 6 = 4 := hstep x δ_L hxp.1 hxp'.1; have hδU4 : δ_U % 6 = 4 := hstep p δ_U hxp.2 hxp'.2
  set k : ℤ := δ_L / 6 + 1; have hkL : δ_L = -2 + 6 * k := by linarith [Int.mul_ediv_add_emod δ_L 6]
  have hkU : δ_U = 4 - 6 * k := by linarith
  have hmin : 4 ≤ max |δ_L| |δ_U| ∧ (max |δ_L| |δ_U| = 4 ↔ (δ_L = -2 ∧ δ_U = 4) ∨ (δ_L = 4 ∧ δ_U = -2)) := by
    rcases le_or_gt k (-1) with hle | hgt
    · have : 8 ≤ max |δ_L| |δ_U| := le_trans (by rw [hkL, abs_of_nonpos (by linarith)]; linarith) (le_max_left _ _)
      exact ⟨by linarith, ⟨fun _ => by linarith, fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩⟩
    · rcases le_or_gt 2 k with hge | hlt
      · have : 10 ≤ max |δ_L| |δ_U| := le_trans (by rw [hkL, abs_of_nonneg (by linarith)]; linarith) (le_max_left _ _)
        exact ⟨by linarith, ⟨fun _ => by linarith, fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩⟩
      · have _ : 0 ≤ k := by linarith
        have _ : k ≤ 1 := by linarith
        interval_cases k <;> (rw [hkL, hkU]; norm_num)
  exact ⟨⟨hxp.1, hxp.2, hxp'.1, hxp'.2, hE'⟩, ⟨hδL4, hδU4, fun h => by rw [h] at hδL4; norm_num at hδL4, fun h => by rw [h] at hδU4; norm_num at hδU4⟩,
    ⟨k, hkL, hkU⟩, ⟨1 - k, by linarith, by linarith⟩, hmin⟩

/-- **7. Converse Two-Arm Shear Parameterization, Swap Duality & MUR Radius Shift `3 - 6k`:** -/
theorem two_arm_renewal_shear_converse_and_mur_radius (k M x p : ℤ) :
    let δ_L := -2 + 6 * k; let δ_U := 4 - 6 * k
    δ_L + δ_U = 2 ∧ δ_L % 6 = 4 ∧ δ_U % 6 = 4 ∧ δ_L ≠ 0 ∧ δ_U ≠ 0 ∧ (x % 6 = 1 → (x + δ_L) % 6 = 5) ∧
    (p % 6 = 1 → (p + δ_U) % 6 = 5) ∧ (-2 + 6 * (1 - k) = δ_U ∧ 4 - 6 * (1 - k) = δ_L) ∧ (M + 1) - (x + δ_L) = (M - x) + (3 - 6 * k) := by
  dsimp only
  have hL4 : (-2 + 6 * k) % 6 = 4 := by rw [show -2 + 6 * k = 4 + 6 * (k - 1) by ring, Int.add_mul_emod_self_left]; norm_num
  have hU4 : (4 - 6 * k) % 6 = 4 := by rw [show 4 - 6 * k = 4 + 6 * (-k) by ring, Int.add_mul_emod_self_left]; norm_num
  exact ⟨by ring, hL4, hU4, fun h => by rw [h] at hL4; norm_num at hL4, fun h => by rw [h] at hU4; norm_num at hU4,
    fun hx => by rw [Int.add_emod, hx, hL4]; norm_num, fun hp => by rw [Int.add_emod, hp, hU4]; norm_num, ⟨by ring, by ring⟩, by ring⟩

-- Section 4: `GB-GUARD-V13-01` Infinite Counterexample Family & `M = 342, ℓ = 19` Witness

/-- **8. `GB-GUARD-V13-01` Infinite Zero-Surplus Family (`M = ℓ(ℓ - 1)`, `ℓ ≡ 4 (mod 15)`, `ℓ ≥ 19`):** -/
theorem gb_guard_v13_01_infinite_family_zero_surplus {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod15 : ℓ % 15 = 4) (hℓ19 : 19 ≤ ℓ) :
    let M := ℓ * (ℓ - 1)
    (2 ∣ M ∧ 3 ∣ M ∧ 6 ∣ M) ∧ (5 ∣ (2 * ℓ - 3) ∧ ¬ (2 * ℓ - 3).Prime) ∧
    ((M - 1).sqrt = ℓ - 1 ∧ M - 1 < ℓ * ℓ ∧ ∀ q : ℕ, (M - 1).sqrt < q → ℓ ≤ q) ∧ (max ℓ (M / ℓ + 1) = ℓ ∧ (2 * M - 3) / ℓ = 2 * ℓ - 3) ∧
    (∀ k : ℕ, k.Prime → ℓ ≤ k → k ≤ 2 * ℓ - 3 → 2 * M - ℓ * k = ℓ * (2 * ℓ - 2 - k) ∧ ℓ ∣ (2 * M - ℓ * k) ∧
      Nat.Coprime (2 * M - ℓ * k) 6 ∧ 2 ≤ 2 * ℓ - 2 - k ∧ ¬ (2 * M - ℓ * k).Prime) := by
  dsimp only; set M := ℓ * (ℓ - 1)
  have hℓ1 : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel (by linarith); have h23c : (2 * ℓ - 3) + 3 = 2 * ℓ := Nat.sub_add_cancel (by linarith)
  have h22c : (2 * ℓ - 2) + 2 = 2 * ℓ := Nat.sub_add_cancel (by linarith); have hℓ3c : (ℓ - 3) + 3 = ℓ := Nat.sub_add_cancel (by linarith)
  have hℓodd : ℓ % 2 = 1 := (Nat.Prime.eq_two_or_odd hℓ).resolve_left (by linarith)
  have hmod3 : ℓ % 3 = 1 := by rw [← Nat.mod_mod_of_dvd ℓ (⟨5, rfl⟩ : 3 ∣ 15), hmod15]
  have hmod5 : ℓ % 5 = 4 := by rw [← Nat.mod_mod_of_dvd ℓ (⟨3, rfl⟩ : 5 ∣ 15), hmod15]
  have h2M : 2 ∣ M := dvd_mul_of_dvd_right ⟨ℓ / 2, Nat.sub_eq_of_eq_add (by linarith [Nat.div_add_mod ℓ 2])⟩ ℓ
  have h3M : 3 ∣ M := dvd_mul_of_dvd_right ⟨ℓ / 3, Nat.sub_eq_of_eq_add (by linarith [Nat.div_add_mod ℓ 3])⟩ ℓ
  have h6M : 6 ∣ M := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2M h3M
  have h5_23 : 5 ∣ 2 * ℓ - 3 := ⟨2 * (ℓ / 5) + 1, Nat.sub_eq_of_eq_add (by linarith [Nat.div_add_mod ℓ 5])⟩
  have hnp23 : ¬ (2 * ℓ - 3).Prime := fun hp => by have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h5_23; linarith
  have hM_eq : M + ℓ = ℓ * ℓ := by change ℓ * (ℓ - 1) + ℓ = ℓ * ℓ; nlinarith only [hℓ1]
  have hM1c : (M - 1) + 1 = M := Nat.sub_add_cancel (by nlinarith only [hℓ1, hℓ19, hM_eq])
  have hsq_hi : M - 1 < ℓ * ℓ := by linarith only [hℓ19, hM_eq, hM1c]
  have hsqrt_eq : (M - 1).sqrt = ℓ - 1 := le_antisymm
    (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by rw [show (ℓ - 1).succ = ℓ from hℓ1, pow_two]; exact hsq_hi))) (Nat.le_sqrt.mpr (by nlinarith only [hℓ1, hℓ19, hM_eq, hM1c]))
  have h2M3 : (2 * M - 3) / ℓ = 2 * ℓ - 3 := by
    rw [show 2 * M - 3 = ℓ * (2 * ℓ - 3) + (ℓ - 3) from Nat.sub_eq_of_eq_add (by nlinarith only [hM_eq, h23c, hℓ3c]), Nat.mul_add_div hℓ.pos, Nat.div_eq_of_lt (by linarith only [hℓ3c]), add_zero]
  refine ⟨⟨h2M, h3M, h6M⟩, ⟨h5_23, hnp23⟩, ⟨hsqrt_eq, hsq_hi, fun q hq => by rw [hsqrt_eq] at hq; linarith only [hq, hℓ1]⟩,
    ⟨by rw [show M / ℓ = ℓ - 1 from Nat.mul_div_cancel_left (ℓ - 1) hℓ.pos, hℓ1, max_self], h2M3⟩, fun k hk hℓk hkhi => ?_⟩
  have hk22 : (2 * ℓ - 2 - k) + k = 2 * ℓ - 2 := Nat.sub_add_cancel (by linarith only [hkhi, h23c, h22c])
  have hfac : 2 * M - ℓ * k = ℓ * (2 * ℓ - 2 - k) := Nat.sub_eq_of_eq_add (by nlinarith only [hM_eq, hk22, h22c])
  have hℓk_le : ℓ * k ≤ 2 * M := by nlinarith only [hM_eq, hkhi, h23c, hℓ19]
  have hdvdℓ : ℓ ∣ 2 * M - ℓ * k := by simpa [pow_one] using (varFlogWitness_absorber_transfer_sub (p := ℓ) (k := 1) hℓk_le (by rw [pow_one]; exact dvd_mul_of_dvd_right (dvd_mul_right ℓ _) 2)).mpr (by rw [pow_one]; exact dvd_mul_right ℓ k)
  have hcop_lk : Nat.Coprime (ℓ * k) 6 := Nat.Coprime.mul_left (coprime_six_of_prime_ge_five hℓ (by linarith only [hℓ19])) (coprime_six_of_prime_ge_five hk (by linarith only [hℓ19, hℓk]))
  have hnd2 : ¬ (2 ∣ 2 * M - ℓ * k) := fun hd => by
    have hd' : 2 ∣ ℓ * k := by simpa [pow_one] using (varFlogWitness_absorber_transfer_sub (p := 2) (k := 1) hℓk_le (by rw [pow_one]; exact dvd_mul_right 2 M)).mp (by simpa [pow_one] using hd)
    have := (coprime_six_mod_two_three hcop_lk).1; rw [Nat.dvd_iff_mod_eq_zero] at hd'; linarith
  have hn3 : (2 * M - ℓ * k) % 3 ≠ 0 := fun h0 => by
    have hd' : 3 ∣ ℓ * k := by simpa [pow_one] using (varFlogWitness_absorber_transfer_sub (p := 3) (k := 1) hℓk_le (by rw [pow_one]; exact dvd_mul_of_dvd_right h3M 2)).mp (by simpa [pow_one] using Nat.dvd_of_mod_eq_zero h0)
    rcases (coprime_six_mod_two_three hcop_lk).2 with h1 | h2 <;> (rw [Nat.dvd_iff_mod_eq_zero] at hd'; linarith)
  have _ := Nat.mod_lt (2 * M - ℓ * k) (by norm_num : 0 < 2)
  have hge2 : 2 ≤ 2 * ℓ - 2 - k := by linarith only [Nat.lt_of_le_of_ne hkhi (fun heq => hnp23 (heq ▸ hk)), hk22, h22c, h23c]
  exact ⟨hfac, hdvdℓ, coprime_six_of_mod_two_three (by interval_cases h : (2 * M - ℓ * k) % 2 <;> [exact absurd (Nat.dvd_of_mod_eq_zero h) hnd2; rfl]) hn3,
    hge2, by rw [hfac]; exact Nat.not_prime_mul (by linarith only [hℓ19]) (by linarith only [hge2])⟩

/-- **9. Concrete `GB-GUARD-V13-01` Witness (`M = 342, ℓ = 19`):** `{19, 23, 29, 31}`, `4` donors, `0` surplus. -/
theorem gb_guard_v13_01_witness_M342_ell19 :
    let P := (Finset.Icc 19 35).filter Nat.Prime
    Nat.Prime 19 ∧ 19 % 15 = 4 ∧ 342 = 19 * (19 - 1) ∧ 6 ∣ 342 ∧ 5 ∣ (2 * 19 - 3) ∧ max 19 (342 / 19 + 1) = 19 ∧ (2 * 342 - 3) / 19 = 35 ∧
    P = {19, 23, 29, 31} ∧ P.card = 4 ∧ (P.filter (fun k => v13Donor6 342 19 k 0)).card = 4 ∧ (P.filter (fun k => v13Obs6 342 19 k 0)).card = 4 ∧
    (P.filter (fun k => v13Win6 342 19 k 0)).card = 0 ∧
    (2 * 342 - 19 * 19 = 19 * 17 ∧ 2 * 342 - 19 * 23 = 19 * 13 ∧ 2 * 342 - 19 * 29 = 19 * 7 ∧ 2 * 342 - 19 * 31 = 19 * 5) := by
  dsimp only; set P := (Finset.Icc 19 35).filter Nat.Prime
  have hPeq : P = {19, 23, 29, 31} := by
    ext k; simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, _⟩, hp⟩ => by interval_cases k <;> first | (simp; done) | (exfalso; norm_num at hp), fun h => by rcases h with rfl | rfl | rfl | rfl <;> norm_num⟩
  have hPcard : P.card = 4 := by rw [hPeq]; norm_num
  have hfam := gb_guard_v13_01_infinite_family_zero_surplus (ℓ := 19) (by norm_num) (by norm_num) (by norm_num)
  have hall_d : ∀ k ∈ P, v13Donor6 342 19 k 0 := fun k hk => by rw [hPeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; unfold v13Donor6; rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  have hall_np : ∀ k ∈ P, ¬ (2 * (342 + 0) - 19 * k).Prime := fun k hk => by obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm; simpa using (hfam.2.2.2.2 k hp h1 h2).2.2.2.2
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hPeq, hPcard,
    by rw [Finset.filter_true_of_mem hall_d, hPcard], by rw [Finset.filter_true_of_mem fun k hk => ⟨hall_d k hk, hall_np k hk⟩, hPcard],
    by rw [Finset.filter_eq_empty_iff.mpr fun k hk ⟨_, hp⟩ => hall_np k hk hp, Finset.card_empty], by norm_num⟩

-- Section 5: `GB-GUARD-V13-02` General CRT Three-Frame Annihilation & `M = 3319, ℓ = 73` Witness
private theorem crt_three_frame_core {M ℓ h L : ℕ} (hℓ : ℓ.Prime) (hEq : 2 * M = ℓ * (ℓ + h) + L)
    (hL3 : 3 ≤ L) (hLℓ : L + 4 < ℓ) (hh : h + 2 ≤ ℓ) (s : ℕ → ℕ → ℕ)
    (hs : ∀ j ≤ h, ∀ i ≤ 2, 2 ≤ s j i ∧ s j i < L ∧ (s j i : ℤ) ∣ ((L : ℤ) + (ℓ : ℤ) * ((h - j : ℕ) : ℤ) + 2 * (i : ℤ))) :
    ∀ i ≤ 2, M + i < ℓ * ℓ ∧ max ℓ ((M + i) / ℓ + 1) = ℓ ∧ (2 * (M + i) - 3) / ℓ = ℓ + h ∧ Nat.Coprime ℓ (2 * (M + i)) ∧
      (∀ k : ℕ, ℓ ≤ k → k ≤ ℓ + h → 2 * (M + i) - ℓ * k = ℓ * (ℓ + h - k) + L + 2 * i ∧ ¬ (2 * (M + i) - ℓ * k).Prime) ∧
      ((Finset.Icc ℓ (ℓ + h)).filter (fun k => k.Prime ∧ v13Win6 M ℓ k i)).card = 0 := by
  intro i hi; have hlt_sq : M + i < ℓ * ℓ := by nlinarith
  have hhi_div : (2 * (M + i) - 3) / ℓ = ℓ + h := by
    rw [show 2 * (M + i) - 3 = ℓ * (ℓ + h) + (L + 2 * i - 3) from Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel (by linarith : 3 ≤ L + 2 * i)]),
      Nat.mul_add_div hℓ.pos, Nat.div_eq_of_lt (by linarith [Nat.sub_le (L + 2 * i) 3]), add_zero]
  have hprim : Nat.Coprime ℓ (2 * (M + i)) := hℓ.coprime_iff_not_dvd.mpr fun hd => by
    have hdL : ℓ ∣ L + 2 * i := (Nat.dvd_add_right (dvd_mul_right ℓ (ℓ + h))).mp (by rw [show ℓ * (ℓ + h) + (L + 2 * i) = 2 * (M + i) by linarith]; exact hd)
    linarith [Nat.le_of_dvd (by linarith) hdL]
  have hcomp : ∀ k : ℕ, ℓ ≤ k → k ≤ ℓ + h → 2 * (M + i) - ℓ * k = ℓ * (ℓ + h - k) + L + 2 * i ∧ ¬ (2 * (M + i) - ℓ * k).Prime := by
    intro k hk1 hk2; set j := k - ℓ; have hjh : j ≤ h := by linarith [Nat.sub_add_cancel hk1]
    have hsub : ℓ + h - k = h - j := by linarith [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hk2, Nat.sub_add_cancel hjh]
    have hval : 2 * (M + i) - ℓ * k = ℓ * (ℓ + h - k) + L + 2 * i := Nat.sub_eq_of_eq_add (by nlinarith [Nat.sub_add_cancel hk2])
    obtain ⟨hs2, hslt, hsdvdZ⟩ := hs j hjh i hi
    have hsdvdN : s j i ∣ ℓ * (h - j) + L + 2 * i := Int.natCast_dvd_natCast.mp (by push_cast; convert hsdvdZ using 1; ring)
    exact ⟨hval, by rw [hval, hsub]; intro hpr; rcases hpr.eq_one_or_self_of_dvd (s j i) hsdvdN with h1 | heq <;> linarith [Nat.zero_le (ℓ * (h - j))]⟩
  exact ⟨hlt_sq, max_eq_left (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul hlt_sq)), hhi_div, hprim, hcomp,
    by rw [Finset.filter_eq_empty_iff.mpr fun k hk ⟨_, _, hpr⟩ => (hcomp k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).2 hpr, Finset.card_empty]⟩

/-- **10. `GB-GUARD-V13-02` General CRT Three-Frame Annihilation & Infinite Thin Family (`2M = ℓ² + 115`):** -/
theorem gb_guard_v13_02_general_crt_three_frame_annihilation
    {M ℓ h L : ℕ} (hℓ : ℓ.Prime) (hEq : 2 * M = ℓ * (ℓ + h) + L)
    (hL3 : 3 ≤ L) (hLℓ : L + 4 < ℓ) (hh : h + 2 ≤ ℓ) (s : ℕ → ℕ → ℕ)
    (hs : ∀ j ≤ h, ∀ i ≤ 2, 2 ≤ s j i ∧ s j i < L ∧ (s j i : ℤ) ∣ ((L : ℤ) + (ℓ : ℤ) * ((h - j : ℕ) : ℤ) + 2 * (i : ℤ))) :
    (∀ i ≤ 2, M + i < ℓ * ℓ ∧ max ℓ ((M + i) / ℓ + 1) = ℓ ∧ (2 * (M + i) - 3) / ℓ = ℓ + h ∧ Nat.Coprime ℓ (2 * (M + i)) ∧
      (∀ k : ℕ, ℓ ≤ k → k ≤ ℓ + h → 2 * (M + i) - ℓ * k = ℓ * (ℓ + h - k) + L + 2 * i ∧ ¬ (2 * (M + i) - ℓ * k).Prime) ∧
      ((Finset.Icc ℓ (ℓ + h)).filter (fun k => k.Prime ∧ v13Win6 M ℓ k i)).card = 0) ∧
    (ℓ ∈ (Finset.Icc ℓ (ℓ + h)).filter Nat.Prime) ∧
    (∀ p N : ℕ, p.Prime → 127 ≤ p → 2 * N = p * p + 115 → ∀ i ≤ 2,
      N + i < p * p ∧ max p ((N + i) / p + 1) = p ∧ (2 * (N + i) - 3) / p = p ∧ Nat.Coprime p (2 * (N + i)) ∧ ¬ (2 * (N + i) - p * p).Prime) := by
  refine ⟨crt_three_frame_core hℓ hEq hL3 hLℓ hh s hs, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right ℓ h⟩, hℓ⟩, fun p N hp hp127 hN i hi => ?_⟩
  have hc := crt_three_frame_core (h := 0) (L := 115) hp (by simpa using hN) (by norm_num) (by linarith) (by linarith)
    (fun _ r => if r = 0 then 5 else if r = 1 then 3 else 7) (fun j hj r hr => by rw [Nat.le_zero.mp hj]; interval_cases r <;> norm_num) i hi
  exact ⟨hc.1, hc.2.1, by simpa using hc.2.2.1, hc.2.2.2.1, (hc.2.2.2.2.1 p le_rfl (by linarith)).2⟩

/-- **11. Concrete `GB-GUARD-V13-02` Multi-Address Witness (`M = 3319, ℓ = 73`):** `{73, 79, 83, 89}`, `0` surplus across `3` frames. -/
theorem gb_guard_v13_02_witness_M3319_ell73 :
    let P := (Finset.Icc 73 90).filter Nat.Prime
    Nat.Prime 73 ∧ 2 * 3319 = 73 * (73 + 17) + 68 ∧ 3319 % 3 = 1 ∧
    (∀ i ≤ 2, max 73 ((3319 + i) / 73 + 1) = 73 ∧ (2 * (3319 + i) - 3) / 73 = 90 ∧ Nat.Coprime 73 (2 * (3319 + i))) ∧
    P = {73, 79, 83, 89} ∧ P.card = 4 ∧
    ((P.filter (fun k => v13Donor6 3319 73 k 0)).card = 2 ∧ (P.filter (fun k => v13Donor6 3319 73 k 1)).card = 2 ∧ (P.filter (fun k => v13Donor6 3319 73 k 2)).card = 4) ∧
    ((P.filter (fun k => v13Obs6 3319 73 k 0)).card = 2 ∧ (P.filter (fun k => v13Obs6 3319 73 k 1)).card = 2 ∧ (P.filter (fun k => v13Obs6 3319 73 k 2)).card = 4) ∧
    ((P.filter (fun k => v13Win6 3319 73 k 0)).card = 0 ∧ (P.filter (fun k => v13Win6 3319 73 k 1)).card = 0 ∧ (P.filter (fun k => v13Win6 3319 73 k 2)).card = 0) ∧
    ((P.filter (fun k => v13Obs6 3319 73 k 0 ∧ v13Obs6 3319 73 k 1)).card = 0 ∧ (P.filter (fun k => v13Obs6 3319 73 k 0 ∧ v13Obs6 3319 73 k 2)).card = 2 ∧ (P.filter (fun k => v13Obs6 3319 73 k 1 ∧ v13Obs6 3319 73 k 2)).card = 2) := by
  dsimp only; set P := (Finset.Icc 73 90).filter Nat.Prime
  have hPeq : P = {73, 79, 83, 89} := by
    ext k; simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, _⟩, hp⟩ => by interval_cases k <;> first | (simp; done) | (exfalso; norm_num at hp), fun h => by rcases h with rfl | rfl | rfl | rfl <;> norm_num⟩
  have hPcard : P.card = 4 := by rw [hPeq]; norm_num
  have hD0 : P.filter (fun k => v13Donor6 3319 73 k 0) = {73, 79} := by
    rw [hPeq]; ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, v13Donor6]
    exact ⟨fun ⟨h, hc⟩ => by rcases h with rfl | rfl | rfl | rfl <;> first | (simp; done) | (exfalso; norm_num at hc), fun h => by rcases h with rfl | rfl <;> norm_num⟩
  have hD1 : P.filter (fun k => v13Donor6 3319 73 k 1) = {83, 89} := by
    rw [hPeq]; ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, v13Donor6]
    exact ⟨fun ⟨h, hc⟩ => by rcases h with rfl | rfl | rfl | rfl <;> first | (simp; done) | (exfalso; norm_num at hc), fun h => by rcases h with rfl | rfl <;> norm_num⟩
  have hd2 : ∀ k ∈ P, v13Donor6 3319 73 k 2 := fun k hk => by rw [hPeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; unfold v13Donor6; rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  have hD2 : P.filter (fun k => v13Donor6 3319 73 k 2) = P := Finset.filter_true_of_mem hd2
  have hnp : ∀ i ≤ 2, ∀ k ∈ P, ¬ (2 * (3319 + i) - 73 * k).Prime := fun i hi k hk => by rw [hPeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; interval_cases i <;> (rcases hk with rfl | rfl | rfl | rfl <;> norm_num)
  have hOeq : ∀ i ≤ 2, P.filter (fun k => v13Obs6 3319 73 k i) = P.filter (fun k => v13Donor6 3319 73 k i) := fun i hi => by ext k; simp only [Finset.mem_filter, v13Obs6]; exact ⟨fun ⟨hk, hd, _⟩ => ⟨hk, hd⟩, fun ⟨hk, hd⟩ => ⟨hk, hd, hnp i hi k hk⟩⟩
  have hW0 : ∀ i ≤ 2, P.filter (fun k => v13Win6 3319 73 k i) = ∅ := fun i hi => Finset.filter_eq_empty_iff.mpr fun k hk ⟨_, hp⟩ => hnp i hi k hk hp
  have hBpair : ∀ i ≤ 2, P.filter (fun k => v13Obs6 3319 73 k i ∧ v13Obs6 3319 73 k 2) = P.filter (fun k => v13Donor6 3319 73 k i) := fun i hi => by
    ext k; simp only [Finset.mem_filter, v13Obs6]
    exact ⟨fun ⟨hk, ⟨hdi, _⟩, _⟩ => ⟨hk, hdi⟩, fun ⟨hk, hdi⟩ => ⟨hk, ⟨hdi, hnp i hi k hk⟩, hd2 k hk, hnp 2 (by norm_num) k hk⟩⟩
  have hB01 : P.filter (fun k => v13Obs6 3319 73 k 0 ∧ v13Obs6 3319 73 k 1) = ∅ := Finset.filter_eq_empty_iff.mpr fun k hk ⟨⟨hd0, _⟩, ⟨hd1, _⟩⟩ => by
    rw [hPeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; unfold v13Donor6 at hd0 hd1; rcases hk with rfl | rfl | rfl | rfl <;> first | (norm_num at hd0; done) | norm_num at hd1
  refine ⟨by norm_num, by norm_num, by norm_num, fun i hi => by interval_cases i <;> norm_num, hPeq, hPcard,
    ⟨by rw [hD0]; norm_num, by rw [hD1]; norm_num, by rw [hD2, hPcard]⟩,
    ⟨by rw [hOeq 0 (by norm_num), hD0]; norm_num, by rw [hOeq 1 (by norm_num), hD1]; norm_num, by rw [hOeq 2 (by norm_num), hD2, hPcard]⟩,
    ⟨by rw [hW0 0 (by norm_num), Finset.card_empty], by rw [hW0 1 (by norm_num), Finset.card_empty], by rw [hW0 2 (by norm_num), Finset.card_empty]⟩,
    ⟨by rw [hB01, Finset.card_empty], by rw [hBpair 0 (by norm_num), hD0]; norm_num, by rw [hBpair 1 (by norm_num), hD1]; norm_num⟩⟩

-- Section 6: Compact Master Summary Bundle (`def`, NOT `abbrev`)

/-- Compact `v3.2.0` `27-M2b` master summary bundle (`def`, not `abbrev`, for Capstone `.olean` budget). -/
def V32GBV13TwoClockMod3CounterexampleBundle : Prop :=
  (∀ {L₁ S_unbal P_pure S_bal R_rep T_tri A_miss_y H N_y : ℕ},
    L₁ = S_unbal + P_pure → A_miss_y = L₁ + S_bal + R_rep + T_tri → H = L₁ + 2 * S_bal + 2 * R_rep + 3 * T_tri →
    H - A_miss_y = S_bal + R_rep + 2 * T_tri ∧ S_unbal ≤ A_miss_y ∧ (A_miss_y < N_y ↔ S_unbal + (A_miss_y - S_unbal) < N_y) ∧ ((S_bal = 0 ∧ R_rep = 0 ∧ T_tri = 0) ↔ H = A_miss_y)) ∧
  (∀ {M : ℕ}, M % 3 = 1 → ∀ x ≤ 2 * M, Nat.Coprime x 6 → (Nat.Coprime (2 * M - x) 6 → x % 3 = 1 ∧ (2 * M - x) % 3 = 1) ∧ ¬ (Nat.Coprime (2 * M - x) 6 ∧ Nat.Coprime (2 * (M + 1) - x) 6)) ∧
  (∀ {E x p δ_L δ_U : ℤ}, E % 6 = 2 → x + p = E → (x % 6 = 1 ∨ x % 6 = 5) → (p % 6 = 1 ∨ p % 6 = 5) → δ_L + δ_U = 2 →
    ((x + δ_L) % 6 = 1 ∨ (x + δ_L) % 6 = 5) → ((p + δ_U) % 6 = 1 ∨ (p + δ_U) % 6 = 5) → δ_L % 6 = 4 ∧ δ_U % 6 = 4 ∧ ∃ k : ℤ, δ_L = -2 + 6 * k ∧ δ_U = 4 - 6 * k) ∧
  (∀ {ℓ : ℕ}, ℓ.Prime → ℓ % 15 = 4 → 19 ≤ ℓ → 6 ∣ ℓ * (ℓ - 1) ∧ 5 ∣ (2 * ℓ - 3) ∧ ∀ k : ℕ, k.Prime → ℓ ≤ k → k ≤ 2 * ℓ - 3 → ¬ (2 * (ℓ * (ℓ - 1)) - ℓ * k).Prime) ∧
  (((Finset.Icc 19 35).filter Nat.Prime).card = 4 ∧ ((Finset.Icc 19 35).filter (fun k => k.Prime ∧ v13Win6 342 19 k 0)).card = 0) ∧
  (((Finset.Icc 73 90).filter Nat.Prime).card = 4 ∧ ∀ i ≤ 2, ((Finset.Icc 73 90).filter (fun k => k.Prime ∧ v13Win6 3319 73 k i)).card = 0)

/-- **12. Master Summary Theorem:** unconditional proof of `V32GBV13TwoClockMod3CounterexampleBundle`. -/
theorem v3_2_gb_v13_twoclock_mod3_counterexample_bundle : V32GBV13TwoClockMod3CounterexampleBundle := by
  have h342 := gb_guard_v13_01_witness_M342_ell19; have h3319 := gb_guard_v13_02_witness_M3319_ell73
  refine ⟨fun {_ _ _ _ _ _ _ _ N_y} hL1 hA hH => let h := v13_twoClock_dedup_excess_and_sunbal_irreducibility (N_y := N_y) (W_y := 0) hL1 hA hH; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
    fun hM x hle hx => let h := mod3_one_transport_phase_lock_and_step_disjointness hM; ⟨fun hrx => h.1 x hle hx hrx, (h.2.2.1 x hle hx).1⟩,
    fun hE hsum hx hp hδ hx' hp' => let h := forced_mod3_phase_switch_two_arm_renewal_shears hE hsum hx hp hδ hx' hp'; ⟨h.2.1.1, h.2.1.2.1, h.2.2.1⟩,
    fun hℓ h15 h19 => let h := gb_guard_v13_01_infinite_family_zero_surplus hℓ h15 h19; ⟨h.1.2.2, h.2.1.1, fun k hk h1 h2 => (h.2.2.2.2 k hk h1 h2).2.2.2.2⟩,
    ⟨h342.2.2.2.2.2.2.2.2.1, by simpa [Finset.filter_filter] using h342.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨h3319.2.2.2.2.2.1, fun i hi => by interval_cases i <;> first | simpa [Finset.filter_filter] using h3319.2.2.2.2.2.2.2.2.1.1 | simpa [Finset.filter_filter] using h3319.2.2.2.2.2.2.2.2.1.2.1 | simpa [Finset.filter_filter] using h3319.2.2.2.2.2.2.2.2.1.2.2⟩⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachV13TwoClockMod3RenewalAndCounterexampleBridge
