module

public import Topologies.ModularSignatures
public import ExactSpecies.FourRailPrimeSpecies
public import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
public import ExactSpecies.PrimeEX.RehydratingPrimeEx
public import LimitsAndBounds.UniversalModularRestrictions
public import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity

@[expose] public section

open ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies (Mod12PrimeRail mulMod12Rail)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
  (toSquareAbsorberPair fromSquareAbsorberPair squareAbsorber_global_and_gcd_recovery)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (dehydrateNat)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.RehydratingPrimeEx
  (rehydrateR rehydrateS rehydrateC rehydrateValue_dehydrateNat_eq rehydrateR_C_squarefree_and_coprime)

/-! ### 1. Reversible `x²`-Absorber Bijection & Canonical Squarefree Characterization (`#024`/`#026`) -/

/-- Canonical squarefree core `A_sq(n) = R(n) * C(n)` built from `#024`/`#026`. -/
def x2AbsorberCore (n : ℕ) : ℕ :=
  (toSquareAbsorberPair (rehydrateR (dehydrateNat n)) (rehydrateS (dehydrateNat n))
    (rehydrateC (dehydrateNat n))).1

/-- Canonical `x²`-absorber amplitude `T(n) = S(n) * C(n)` built from `#024`/`#026`. -/
def x2AbsorberAmp (n : ℕ) : ℕ :=
  (toSquareAbsorberPair (rehydrateR (dehydrateNat n)) (rehydrateS (dehydrateNat n))
    (rehydrateC (dehydrateNat n))).2

theorem x2_absorber_reconstruct (R S C : ℕ) :
    let p := toSquareAbsorberPair R S C
    p.1 * (p.2 * p.2) = R * (S * S) * (C * C * C) := by
  dsimp only [toSquareAbsorberPair]; ring

theorem x2_absorber_reversible_bijection {R S C : ℕ}
    (hC1 : 1 ≤ C) (hR_sqf : Squarefree R) (hC_sqf : Squarefree C)
    (hRS : Nat.Coprime R S) (hRC : Nat.Coprime R C) :
    let p := toSquareAbsorberPair R S C
    p.1 * (p.2 * p.2) = R * (S * S) * (C * C * C) ∧ Squarefree p.1 ∧
    Nat.gcd p.1 p.2 = C ∧ p.1 / C = R ∧ p.2 / C = S ∧
    fromSquareAbsorberPair p.1 p.2 = (R, S, C) := by
  dsimp only [toSquareAbsorberPair]
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero fun h0 =>
    (by simp : ¬ IsUnit (0 : ℕ)) (hR_sqf 0 (by rw [h0]; simp))
  have hsqf_RC : Squarefree (R * C) :=
    (squareAbsorber_global_and_gcd_recovery hR1 le_rfl hC1 hR_sqf hC_sqf (by simpa using hRC)).2.2.1
  have hgcd : Nat.gcd (R * C) (S * C) = C := by rw [Nat.gcd_mul_right, hRS.gcd_eq_one, one_mul]
  have hdivR : (R * C) / C = R := Nat.mul_div_left R hC1
  have hdivS : (S * C) / C = S := Nat.mul_div_left S hC1
  refine ⟨by ring, hsqf_RC, hgcd, hdivR, hdivS, ?_⟩
  unfold fromSquareAbsorberPair; dsimp only; rw [Nat.gcd_comm, hgcd, hdivR, hdivS]

theorem x2Absorber_reconstruct_and_squarefree_iff {n : ℕ} (hn : 1 ≤ n) :
    x2AbsorberCore n * (x2AbsorberAmp n * x2AbsorberAmp n) = n ∧
    Squarefree (x2AbsorberCore n) ∧ (x2AbsorberAmp n = 1 ↔ Squarefree n) := by
  set D := dehydrateNat n; set R := rehydrateR D; set S := rehydrateS D; set C := rehydrateC D
  have hval : R * S ^ 2 * C ^ 3 = n := rehydrateValue_dehydrateNat_eq hn
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul, zero_mul] at hval; linarith
  have hS1 : 1 ≤ S := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hval; norm_num at hval; linarith
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hval; norm_num at hval; linarith
  obtain ⟨hR_sqf, hC_sqf, hR_cop⟩ := rehydrateR_C_squarefree_and_coprime hn
  have hrec := squareAbsorber_global_and_gcd_recovery hR1 hS1 hC1 hR_sqf hC_sqf hR_cop
  have hprod : x2AbsorberCore n * (x2AbsorberAmp n * x2AbsorberAmp n) = n := by
    change (R * C) * ((S * C) * (S * C)) = n
    calc (R * C) * ((S * C) * (S * C)) = R * S ^ 2 * C ^ 3 := by ring
      _ = n := hval
  refine ⟨hprod, hrec.2.2.1, ⟨fun hT1 => by
      have heq : x2AbsorberCore n = n := by simpa [hT1] using hprod
      rw [← heq]; exact hrec.2.2.1,
    fun hsqf_n => Nat.isUnit_iff.mp (hsqf_n (x2AbsorberAmp n) ⟨x2AbsorberCore n, by rw [mul_comm, hprod]⟩)⟩⟩

/-! ### 2. Universal Square Extinction & Mod-24 Exclusive `1 mod 24` Square Lock -/

theorem w_minus_no_odd_square (n : ℕ) (hn : n % 4 = 3) : ¬ ∃ m : ℕ, n = m * m := by
  rintro ⟨m, rfl⟩; rw [Nat.mul_mod] at hn
  set u := m % 4; have hu : u < 4 := Nat.mod_lt m (by norm_num)
  interval_cases u <;> norm_num at hn

theorem goldbach_E04_E10_open_rail_square_immune {E p : ℕ}
    (hE : E % 12 = 4 ∨ E % 12 = 10) (hp6 : p % 6 = 5) (hlt : p < E) :
    (E - p) % 6 = 5 ∧ ¬ ∃ m : ℕ, E - p = m * m := by
  have hE6 : E % 6 = 4 := by
    rw [← Nat.mod_mod_of_dvd E (by norm_num : 6 ∣ 12)]; rcases hE with h | h <;> rw [h]
  have hdmE : 6 * (E / 6) + 4 = E := by rw [← hE6]; exact Nat.div_add_mod E 6
  have hdmp : 6 * (p / 6) + 5 = p := by rw [← hp6]; exact Nat.div_add_mod p 6
  have hq_lt : p / 6 + 1 ≤ E / 6 := by
    by_contra hge; have := Nat.le_of_not_gt (by linarith : ¬ (E / 6 < p / 6 + 1)); linarith
  have hmod5 : (E - p) % 6 = 5 := by
    rw [show E - p = 5 + (E / 6 - (p / 6 + 1)) * 6 from
      Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel hq_lt; linarith), Nat.add_mul_mod_self_right]
  exact ⟨hmod5, fun ⟨m, hm⟩ =>
    LimitsAndBounds.UniversalModularRestrictions.mod6_five_isSquareImmune m (by rw [← hm, hmod5])⟩

theorem goldbach_E04_E10_prime_open_rail_square_immune {E p : ℕ}
    (hE : E % 12 = 4 ∨ E % 12 = 10) (hp : Nat.Prime p) (hp3 : 3 < p) (hnd3 : ¬ (3 ∣ E - p)) :
    (p % 12 = 5 ∨ p % 12 = 11) ∧ ¬ ∃ m : ℕ, E - p = m * m := by
  have hlt : p < E := by
    by_contra hle; exact hnd3 (by rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hle)]; exact dvd_zero 3)
  have hp5 : 5 ≤ p := Nat.succ_le_of_lt
    (lt_of_le_of_ne (Nat.succ_le_of_lt hp3) fun h4 => (by norm_num : ¬ Nat.Prime 4) (h4 ▸ hp))
  have hrails := Topologies.PrimeModularSignatures.prime_mod_twelve_mem_unitRails hp hp5
  simp only [Topologies.PrimeModularSignatures.mod12UnitRailsFinset, Finset.mem_insert,
    Finset.mem_singleton] at hrails
  have hE6 : E % 6 = 4 := by
    rw [← Nat.mod_mod_of_dvd E (by norm_num : 6 ∣ 12)]; rcases hE with h | h <;> rw [h]
  have hp6_from12 : p % 6 = (p % 12) % 6 := (Nat.mod_mod_of_dvd p (by norm_num : 6 ∣ 12)).symm
  have hnot1 : p % 6 ≠ 1 := fun hp1 => by
    have hdmE : 6 * (E / 6) + 4 = E := by rw [← hE6]; exact Nat.div_add_mod E 6
    have hdmp : 6 * (p / 6) + 1 = p := by rw [← hp1]; exact Nat.div_add_mod p 6
    have hq_le : p / 6 ≤ E / 6 := by
      by_contra hgt; have := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); linarith
    exact hnd3 ⟨2 * (E / 6 - p / 6) + 1,
      Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel hq_le; linarith)⟩
  have hrail511 : p % 12 = 5 ∨ p % 12 = 11 := by
    rcases hrails with h | h | h | h
    · exact absurd (by rw [hp6_from12, h]) hnot1
    · exact Or.inl h
    · exact absurd (by rw [hp6_from12, h]) hnot1
    · exact Or.inr h
  have hp6 : p % 6 = 5 := by rw [hp6_from12]; rcases hrail511 with h | h <;> rw [h]
  exact ⟨hrail511, (goldbach_E04_E10_open_rail_square_immune hE hp6 hlt).2⟩

theorem twin_lower_rail_square_immune (k : ℕ) (hk : 1 ≤ k) : ¬ ∃ m : ℕ, 6 * k - 1 = m * m := by
  have hmod : (6 * k - 1) % 6 = 5 := by
    rw [show 6 * k - 1 = 5 + (k - 1) * 6 from
      Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel hk; linarith), Nat.add_mul_mod_self_right]
  exact fun ⟨m, hm⟩ =>
    LimitsAndBounds.UniversalModularRestrictions.mod6_five_isSquareImmune m (by rw [← hm, hmod])

theorem mod24_exclusive_one_square_lock (m : ℕ) (hcop : Nat.Coprime m 6) : (m * m) % 24 = 1 := by
  have h2 : m % 2 = 1 := (Nat.mod_two_eq_zero_or_one m).resolve_left fun h0 =>
    (by norm_num : ¬ (2 ∣ 1)) (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num))
  have h3 : m % 3 ≠ 0 := fun h0 =>
    (by norm_num : ¬ (3 ∣ 1)) (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num))
  exact (Topologies.ModularSignatures.unit_sq_mod_twentyFour_eq_one h2 h3).1

/-! ### 3. Pure Finite-Field `(ZMod q)ˣ` Non-Square Locks & Klein-4 Subgroup Immunity (`#030`) -/

private theorem not_isSquare_neg_one_zmod {q : ℕ} (hq : Nat.Prime q) (hq4 : q % 4 = 3) :
    ¬ IsSquare (-1 : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  rintro ⟨x, hx⟩
  have hx_sq : x ^ 2 = -1 := by rw [sq, ← hx]
  have hx_ne : x ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hx_sq; exact one_ne_zero (neg_eq_zero.mp hx_sq.symm)
  have hq_sub : q - 1 = 2 * (2 * (q / 4) + 1) := by
    have hdm := Nat.div_add_mod q 4; have := Nat.sub_add_cancel hq.pos; linarith
  have hpow : x ^ (q - 1) = -1 := by
    rw [hq_sub, pow_mul, hx_sq, pow_add, pow_mul, show (-1 : ZMod q) ^ 2 = 1 by ring,
      one_pow, pow_one, one_mul]
  rw [ZMod.pow_card_sub_one_eq_one hx_ne] at hpow
  have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by norm_num)
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by push_cast; linear_combination hpow))
  have hq_ge3 : 3 ≤ q := hq4 ▸ Nat.mod_le q 4; linarith

private theorem not_isSquare_neg_three_zmod {q : ℕ} (hq : Nat.Prime q)
    (hq2 : 2 < q) (hq3 : q % 3 = 2) : ¬ IsSquare (-3 : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  rintro ⟨x, hx⟩
  have h2_ne : (2 : ZMod q) ≠ 0 := fun h0 => by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)); linarith
  have h3_ne : (3 : ZMod q) ≠ 0 := fun h0 => by
    have hle := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h0))
    have hq3' : q = 3 := le_antisymm hle (Nat.succ_le_of_lt hq2); subst hq3'; norm_num at hq3
  set w : ZMod q := (-1 + x) * (2 : ZMod q)⁻¹
  have h2w : 2 * w = -1 + x := by dsimp only [w]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2_ne, mul_one]
  have h4mul : (2 : ZMod q) * (2 * (w ^ 2 + w + 1)) = 0 := by
    rw [show (2 : ZMod q) * (2 * (w ^ 2 + w + 1)) = (2 * w + 1) ^ 2 + 3 by ring, h2w]
    linear_combination -hx
  have hquad : w ^ 2 + w + 1 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h4mul).resolve_left h2_ne)).resolve_left h2_ne
  have hw3 : w ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (w - 1) * hquad)
  have hw_ne0 : w ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at hw3; exact one_ne_zero hw3.symm
  have hw_ne1 : w ≠ 1 := fun h1 => by rw [h1] at hquad; exact h3_ne (by linear_combination hquad)
  have hq_sub : q - 1 = 3 * (q / 3) + 1 := by
    have hdm := Nat.div_add_mod q 3; have := Nat.sub_add_cancel hq.pos; linarith
  have hferm : w ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hw_ne0
  rw [hq_sub, pow_add, pow_mul, hw3, one_pow, pow_one, one_mul] at hferm
  exact hw_ne1 hferm

private theorem zmod_exists_prim_root_of_dvd {q d : ℕ} (hq : Nat.Prime q) (hdvd : d ∣ q - 1) :
    ∃ z : ZMod q, z ^ d = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < d → z ^ k ≠ 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hq]
  obtain ⟨m, hm⟩ := hdvd
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm; linarith
  set u : (ZMod q)ˣ := g ^ m
  refine ⟨(u : ZMod q), ?_, fun k hk1 hkd hzk => ?_⟩
  · have hu_d : u ^ d = 1 := by
      dsimp only [u]; rw [← pow_mul, mul_comm, ← hm, ← hord, pow_orderOf_eq_one]
    rw [← Units.val_pow_eq_pow_val, hu_d, Units.val_one]
  · have huk : u ^ k = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hzk, Units.val_one])
    dsimp only [u] at huk; rw [← pow_mul] at huk
    have hle : orderOf g ≤ m * k := Nat.le_of_dvd (Nat.mul_pos hm_pos hk1) (orderOf_dvd_of_pow_eq_one huk)
    have hlt : m * k < m * d := Nat.mul_lt_mul_of_pos_left hkd hm_pos
    rw [hord, hm, mul_comm] at hle; linarith

private theorem not_isSquare_three_zmod {q : ℕ} (hq : Nat.Prime q)
    (hq12 : q % 12 = 5 ∨ q % 12 = 7) : ¬ IsSquare (3 : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hdm12 := Nat.div_add_mod q 12
  rcases hq12 with hq5 | hq7
  · have hq_ge5 : 5 ≤ q := hq5 ▸ Nat.mod_le q 12
    have hq4_dvd : 4 ∣ q - 1 := ⟨3 * (q / 12) + 1, by have := Nat.sub_add_cancel hq.pos; linarith⟩
    have hq3 : q % 3 = 2 := by rw [← Nat.mod_mod_of_dvd q (by norm_num : 3 ∣ 12), hq5]
    obtain ⟨u, hu4, hu_prim⟩ := zmod_exists_prim_root_of_dvd hq hq4_dvd
    have hu2_sq : u ^ 2 = -1 := eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp (by linear_combination hu4 : (u ^ 2 - 1) * (u ^ 2 + 1) = 0)).resolve_left
        (sub_ne_zero.mpr (hu_prim 2 (by norm_num) (by norm_num))))
    exact fun ⟨y, hy⟩ => not_isSquare_neg_three_zmod hq (by linarith) hq3
      ⟨u * y, by linear_combination -3 * hu2_sq + u ^ 2 * hy⟩
  · have hq_ge7 : 7 ≤ q := hq7 ▸ Nat.mod_le q 12
    have hq3_dvd : 3 ∣ q - 1 := ⟨4 * (q / 12) + 2, by have := Nat.sub_add_cancel hq.pos; linarith⟩
    have hq4 : q % 4 = 3 := by rw [← Nat.mod_mod_of_dvd q (by norm_num : 4 ∣ 12), hq7]
    obtain ⟨w, hw3, hw_prim⟩ := zmod_exists_prim_root_of_dvd hq hq3_dvd
    have hquad : w ^ 2 + w + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination hw3 : (w - 1) * (w ^ 2 + w + 1) = 0)).resolve_left
        (sub_ne_zero.mpr (by simpa using hw_prim 1 le_rfl (by norm_num)))
    have hsq_neg3 : (2 * w + 1) ^ 2 = -3 := by linear_combination 4 * hquad
    have h3_ne : (3 : ZMod q) ≠ 0 := fun h0 => by
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h0)); linarith
    rintro ⟨y, hy⟩
    apply not_isSquare_neg_one_zmod hq hq4
    refine ⟨(2 * w + 1) * y⁻¹, ?_⟩
    calc (-1 : ZMod q) = (-3) * (3 : ZMod q)⁻¹ := by rw [neg_mul, mul_inv_cancel₀ h3_ne]
      _ = (2 * w + 1) ^ 2 * (y * y)⁻¹ := by rw [hsq_neg3, hy]
      _ = ((2 * w + 1) * y⁻¹) * ((2 * w + 1) * y⁻¹) := by rw [mul_inv]; ring

private theorem coprime_quad_eq_imp_isSquare {a k q : ℕ} {c : ZMod q}
    (hcop : Nat.Coprime a k) (hq : Nat.Prime q)
    (heq : (a : ZMod q) * (a : ZMod q) = c * ((k : ZMod q) * (k : ZMod q))) : IsSquare c := by
  have : Fact q.Prime := ⟨hq⟩
  have hk_ne : (k : ZMod q) ≠ 0 := fun hk0 => by
    have hqk : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp hk0
    rw [hk0, mul_zero, mul_zero] at heq
    have hqa : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp (mul_self_eq_zero.mp heq)
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa hqk)
  refine ⟨(a : ZMod q) * (k : ZMod q)⁻¹, ?_⟩
  calc c = c * ((k : ZMod q) * (k : ZMod q)⁻¹) * ((k : ZMod q) * (k : ZMod q)⁻¹) := by
        rw [mul_inv_cancel₀ hk_ne, mul_one, mul_one]
    _ = (c * ((k : ZMod q) * (k : ZMod q))) * ((k : ZMod q)⁻¹ * (k : ZMod q)⁻¹) := by ring
    _ = ((a : ZMod q) * (k : ZMod q)⁻¹) * ((a : ZMod q) * (k : ZMod q)⁻¹) := by rw [← heq]; ring

/-- Semiprime Klein-4 rail classification locking `mulMod12Rail` outputs on `{R1, R5, R7, R11}`. -/
theorem mulMod12Rail_semiprime_rail_locks (r1 r2 : Mod12PrimeRail) :
    (mulMod12Rail r1 r2 = .R1 ↔ r1 = r2) ∧
    (mulMod12Rail r1 r2 = .R5 ↔
      (r1 = .R1 ∧ r2 = .R5) ∨ (r1 = .R5 ∧ r2 = .R1) ∨ (r1 = .R7 ∧ r2 = .R11) ∨ (r1 = .R11 ∧ r2 = .R7)) ∧
    (mulMod12Rail r1 r2 = .R7 ↔
      (r1 = .R1 ∧ r2 = .R7) ∨ (r1 = .R7 ∧ r2 = .R1) ∨ (r1 = .R5 ∧ r2 = .R11) ∨ (r1 = .R11 ∧ r2 = .R5)) ∧
    (mulMod12Rail r1 r2 = .R11 ↔
      (r1 = .R1 ∧ r2 = .R11) ∨ (r1 = .R11 ∧ r2 = .R1) ∨ (r1 = .R5 ∧ r2 = .R7) ∨ (r1 = .R7 ∧ r2 = .R5)) := by
  cases r1 <;> cases r2 <;> simp [mulMod12Rail]

private theorem opp_parity_cases {a k : ℕ} (hpar : (a + k) % 2 = 1) :
    ∃ m n : ℕ, (a = 2 * m + 1 ∧ k = 2 * n) ∨ (a = 2 * m ∧ k = 2 * n + 1) := by
  have hdma := Nat.div_add_mod a 2; have hdmk := Nat.div_add_mod k 2
  refine ⟨a / 2, k / 2, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exfalso; rw [Nat.add_mod, ha, hk] at hpar; norm_num at hpar
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exfalso; rw [Nat.add_mod, ha, hk] at hpar; norm_num at hpar

theorem klein4_R1_R5_quadratic_immunity {a k q : ℕ}
    (hcop : Nat.Coprime a k) (hpar : (a + k) % 2 = 1)
    (hq : Nat.Prime q) (hq12 : q % 12 = 7 ∨ q % 12 = 11) :
    ((a * a + k * k) % 12 = 1 ∨ (a * a + k * k) % 12 = 5) ∧ ¬ (q ∣ a * a + k * k) := by
  have hmod12 : (a * a + k * k) % 12 = 1 ∨ (a * a + k * k) % 12 = 5 := by
    have h4 : (a * a + k * k) % 4 = 1 := by
      obtain ⟨m, n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := opp_parity_cases hpar
      · rw [show (2 * m + 1) * (2 * m + 1) + (2 * n) * (2 * n) = 1 + (m * m + m + n * n) * 4 by ring,
          Nat.add_mul_mod_self_right]
      · rw [show (2 * m) * (2 * m) + (2 * n + 1) * (2 * n + 1) = 1 + (m * m + n * n + n) * 4 by ring,
          Nat.add_mul_mod_self_right]
    have h3 : (a * a + k * k) % 3 ≠ 0 := fun h0 => by
      rw [Nat.add_mod, Nat.mul_mod a a 3, Nat.mul_mod k k 3] at h0
      have ha3 : a % 3 < 3 := Nat.mod_lt a (by norm_num); have hk3 : k % 3 < 3 := Nat.mod_lt k (by norm_num)
      have hboth : a % 3 = 0 ∧ k % 3 = 0 := by
        set u := a % 3; set v := k % 3
        interval_cases u <;> interval_cases v <;> first | exact ⟨rfl, rfl⟩ | (exfalso; norm_num at h0)
      exact (by norm_num : ¬ (3 ∣ 1)) (hcop.gcd_eq_one ▸
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hboth.1) (Nat.dvd_of_mod_eq_zero hboth.2))
    have h4' : ((a * a + k * k) % 12) % 4 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 12)]; exact h4
    have h3' : ((a * a + k * k) % 12) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 12)]; exact h3
    have hlt12 : (a * a + k * k) % 12 < 12 := Nat.mod_lt _ (by norm_num)
    set r := (a * a + k * k) % 12; interval_cases r <;> simp_all
  refine ⟨hmod12, fun hdvd => ?_⟩
  have hq4 : q % 4 = 3 := by
    rw [← Nat.mod_mod_of_dvd q (by norm_num : 4 ∣ 12)]; rcases hq12 with h | h <;> rw [h]
  have hcast : ((a * a + k * k : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
  push_cast at hcast
  exact not_isSquare_neg_one_zmod hq hq4 (coprime_quad_eq_imp_isSquare hcop hq (by linear_combination hcast))

theorem klein4_R1_R7_quadratic_immunity {a k q : ℕ}
    (ha3 : ¬ (3 ∣ a)) (hcop : Nat.Coprime a k) (hpar : (a + k) % 2 = 1)
    (hq : Nat.Prime q) (hq12 : q % 12 = 5 ∨ q % 12 = 11) :
    ((a * a + 3 * k * k) % 12 = 1 ∨ (a * a + 3 * k * k) % 12 = 7) ∧ ¬ (q ∣ a * a + 3 * k * k) := by
  have hmod12 : (a * a + 3 * k * k) % 12 = 1 ∨ (a * a + 3 * k * k) % 12 = 7 := by
    have h3 : (a * a + 3 * k * k) % 3 = 1 := by
      have ha_m3 : a % 3 ≠ 0 := fun h0 => ha3 (Nat.dvd_of_mod_eq_zero h0)
      have ha3_lt : a % 3 < 3 := Nat.mod_lt a (by norm_num)
      rw [show a * a + 3 * k * k = a * a + (k * k) * 3 by ring,
        Nat.add_mul_mod_self_right, Nat.mul_mod a a 3]
      set u := a % 3; interval_cases u <;> simp_all
    have h2 : (a * a + 3 * k * k) % 2 = 1 := by
      obtain ⟨m, n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := opp_parity_cases hpar
      · rw [show (2 * m + 1) * (2 * m + 1) + 3 * (2 * n) * (2 * n) =
            1 + (2 * m * m + 2 * m + 6 * n * n) * 2 by ring, Nat.add_mul_mod_self_right]
      · rw [show (2 * m) * (2 * m) + 3 * (2 * n + 1) * (2 * n + 1) =
            1 + (2 * m * m + 6 * n * n + 6 * n + 1) * 2 by ring, Nat.add_mul_mod_self_right]
    have h3' : ((a * a + 3 * k * k) % 12) % 3 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 12)]; exact h3
    have h2' : ((a * a + 3 * k * k) % 12) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 12)]; exact h2
    have hlt12 : (a * a + 3 * k * k) % 12 < 12 := Nat.mod_lt _ (by norm_num)
    set r := (a * a + 3 * k * k) % 12; interval_cases r <;> simp_all
  refine ⟨hmod12, fun hdvd => ?_⟩
  have hq2 : 2 < q := by
    have hle := Nat.mod_le q 12; rcases hq12 with h | h <;> rw [h] at hle <;> linarith
  have hq3 : q % 3 = 2 := by
    rw [← Nat.mod_mod_of_dvd q (by norm_num : 3 ∣ 12)]; rcases hq12 with h | h <;> rw [h]
  have hcast : ((a * a + 3 * k * k : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
  push_cast at hcast
  exact not_isSquare_neg_three_zmod hq hq2 hq3 (coprime_quad_eq_imp_isSquare hcop hq (by linear_combination hcast))

theorem klein4_R1_R11_quadratic_immunity {a k q : ℕ}
    (ha3 : ¬ (3 ∣ a)) (hcop : Nat.Coprime a k) (hpar : (a + k) % 2 = 1)
    (hq : Nat.Prime q) (hq12 : q % 12 = 5 ∨ q % 12 = 7) :
    ¬ (q ∣ Int.natAbs ((a : ℤ) ^ 2 - 3 * (k : ℤ) ^ 2)) ∧
    (3 * k * k < a * a → (a * a - 3 * k * k) % 12 = 1) ∧
    (a * a < 3 * k * k → (3 * k * k - a * a) % 12 = 11) := by
  have hndvd : ¬ (q ∣ Int.natAbs ((a : ℤ) ^ 2 - 3 * (k : ℤ) ^ 2)) := fun hdvd => by
    have hcast : (((a : ℤ) ^ 2 - 3 * (k : ℤ) ^ 2 : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (Int.natCast_dvd.mpr hdvd)
    push_cast at hcast
    exact not_isSquare_three_zmod hq hq12 (coprime_quad_eq_imp_isSquare hcop hq (by linear_combination hcast))
  set Z : ℤ := (a : ℤ) ^ 2 - 3 * (k : ℤ) ^ 2
  have h4_dvd : (4 : ℤ) ∣ Z - 1 := by
    obtain ⟨m, n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := opp_parity_cases hpar
    · exact ⟨(m : ℤ) ^ 2 + m - 3 * (n : ℤ) ^ 2, by dsimp only [Z]; push_cast; ring⟩
    · exact ⟨(m : ℤ) ^ 2 - 3 * (n : ℤ) ^ 2 - 3 * n - 1, by dsimp only [Z]; push_cast; ring⟩
  have h3_dvd : (3 : ℤ) ∣ Z - 1 := by
    have ha_m3 : a % 3 ≠ 0 := fun h0 => ha3 (Nat.dvd_of_mod_eq_zero h0)
    have ha3_lt : a % 3 < 3 := Nat.mod_lt a (by norm_num)
    have hdm : (a : ℤ) = 3 * (a / 3 : ℕ) + (a % 3 : ℕ) := by exact_mod_cast (Nat.div_add_mod a 3).symm
    set u := a % 3; interval_cases u
    · exact absurd rfl ha_m3
    · exact ⟨3 * ((a / 3 : ℕ) : ℤ) ^ 2 + 2 * (a / 3 : ℕ) - (k : ℤ) ^ 2, by dsimp only [Z]; rw [hdm]; push_cast; ring⟩
    · exact ⟨3 * ((a / 3 : ℕ) : ℤ) ^ 2 + 4 * (a / 3 : ℕ) + 1 - (k : ℤ) ^ 2, by dsimp only [Z]; rw [hdm]; push_cast; ring⟩
  obtain ⟨m4, hm4⟩ := h4_dvd; obtain ⟨m3, hm3⟩ := h3_dvd
  obtain ⟨m12, hm12⟩ : (12 : ℤ) ∣ Z - 1 := ⟨m3 - m4, by linarith⟩
  refine ⟨hndvd, fun hgt => ?_, fun hlt => ?_⟩
  · have hz : (((a * a - 3 * k * k : ℕ) : ℤ) % 12) = 1 := by
      rw [show ((a * a - 3 * k * k : ℕ) : ℤ) = 1 + 12 * m12 by
        rw [Nat.cast_sub (le_of_lt hgt)]; push_cast; dsimp only [Z] at hm12; linarith,
        Int.add_mul_emod_self_left]; norm_num
    exact_mod_cast hz
  · have hz : (((3 * k * k - a * a : ℕ) : ℤ) % 12) = 11 := by
      rw [show ((3 * k * k - a * a : ℕ) : ℤ) = 11 + 12 * (-m12 - 1) by
        rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; dsimp only [Z] at hm12; linarith,
        Int.add_mul_emod_self_left]; norm_num
    exact_mod_cast hz

/-! ### 4. Mod-24 Alternating `+4 / +2` Ring Duality & Wave-Obstruction Pigeonhole -/

/-- The `4` interior `(6k + 1, 6k + 5)` cousin pairs inside `[24 * t, 24 * (t + 1))`. -/
def mod24InteriorPairs (t : ℕ) : List (ℕ × ℕ) :=
  [(24 * t + 1, 24 * t + 5), (24 * t + 7, 24 * t + 11),
   (24 * t + 13, 24 * t + 17), (24 * t + 19, 24 * t + 23)]

/-- The `8` unit-coprime slots inside the mod-24 wave `[24 * t, 24 * (t + 1))`. -/
def mod24CoprimeSlots (t : ℕ) : Finset ℕ :=
  {24 * t + 1, 24 * t + 5, 24 * t + 7, 24 * t + 11,
   24 * t + 13, 24 * t + 17, 24 * t + 19, 24 * t + 23}

theorem mod24_alternating_plus4_plus2_ring_duality (t : ℕ) :
    (∀ p ∈ mod24InteriorPairs t, p.2 = p.1 + 4) ∧
    (24 * t + 5) + 2 = 24 * t + 7 ∧ (24 * t + 11) + 2 = 24 * t + 13 ∧
    (24 * t + 17) + 2 = 24 * t + 19 ∧ (24 * t + 23) + 2 = 24 * (t + 1) + 1 := by
  refine ⟨fun p hp => ?_, by ring, by ring, by ring, by ring⟩
  simp only [mod24InteriorPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> ring

theorem mod24_w_minus_pairs_square_immune (t : ℕ) :
    ((24 * t + 7) % 4 = 3 ∧ ¬ ∃ m : ℕ, 24 * t + 7 = m * m) ∧
    ((24 * t + 11) % 4 = 3 ∧ ¬ ∃ m : ℕ, 24 * t + 11 = m * m) ∧
    ((24 * t + 19) % 4 = 3 ∧ ¬ ∃ m : ℕ, 24 * t + 19 = m * m) ∧
    ((24 * t + 23) % 4 = 3 ∧ ¬ ∃ m : ℕ, 24 * t + 23 = m * m) := by
  have hm : ∀ k : ℕ, (24 * t + (4 * k + 3)) % 4 = 3 := fun k => by
    rw [show 24 * t + (4 * k + 3) = 3 + (6 * t + k) * 4 by ring, Nat.add_mul_mod_self_right]
  exact ⟨⟨hm 1, w_minus_no_odd_square _ (hm 1)⟩, ⟨hm 2, w_minus_no_odd_square _ (hm 2)⟩,
    ⟨hm 4, w_minus_no_odd_square _ (hm 4)⟩, ⟨hm 5, w_minus_no_odd_square _ (hm 5)⟩⟩

private theorem pair_filter_prime_card_le_one {a b : ℕ} (h : ¬ (Nat.Prime a ∧ Nat.Prime b)) :
    (({a, b} : Finset ℕ).filter Nat.Prime).card ≤ 1 := by
  by_cases ha : Nat.Prime a <;> by_cases hb : Nat.Prime b
  · exact absurd ⟨ha, hb⟩ h
  · exact (Finset.card_le_card (t := {a}) fun x hx => by
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hx).1 with rfl | hxb
      · exact Finset.mem_singleton_self _
      · exact absurd ((Finset.mem_singleton.mp hxb) ▸ (Finset.mem_filter.mp hx).2) hb).trans
      (Finset.card_singleton a).le
  · exact (Finset.card_le_card (t := {b}) fun x hx => by
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hx).1 with rfl | hxb
      · exact absurd (Finset.mem_filter.mp hx).2 ha
      · exact hxb).trans (Finset.card_singleton b).le
  · have hemp : ({a, b} : Finset ℕ).filter Nat.Prime = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]; rintro (rfl | rfl) <;> assumption
    rw [hemp]; simp

theorem mod24_five_primes_forces_cousin_pair (t : ℕ)
    (h5 : 5 ≤ ((mod24CoprimeSlots t).filter Nat.Prime).card) :
    ∃ r ∈ ({1, 7, 13, 19} : Finset ℕ),
      Nat.Prime (24 * t + r) ∧ Nat.Prime (24 * t + r + 4) := by
  by_cases h1 : Nat.Prime (24 * t + 1) ∧ Nat.Prime (24 * t + 1 + 4); · exact ⟨1, by simp, h1⟩
  by_cases h7 : Nat.Prime (24 * t + 7) ∧ Nat.Prime (24 * t + 7 + 4); · exact ⟨7, by simp, h7⟩
  by_cases h13 : Nat.Prime (24 * t + 13) ∧ Nat.Prime (24 * t + 13 + 4); · exact ⟨13, by simp, h13⟩
  by_cases h19 : Nat.Prime (24 * t + 19) ∧ Nat.Prime (24 * t + 19 + 4); · exact ⟨19, by simp, h19⟩
  exfalso
  let P : ℕ → Finset ℕ := fun r => {24 * t + r, 24 * t + r + 4}
  have hunion : mod24CoprimeSlots t = (P 1 ∪ P 7) ∪ (P 13 ∪ P 19) := by
    simp only [P, mod24CoprimeSlots, Finset.insert_union, Finset.singleton_union, add_assoc]
  rw [hunion, Finset.filter_union, Finset.filter_union, Finset.filter_union] at h5
  have hle1 := Finset.card_union_le ((P 1).filter Nat.Prime ∪ (P 7).filter Nat.Prime)
    ((P 13).filter Nat.Prime ∪ (P 19).filter Nat.Prime)
  have hle2 := Finset.card_union_le ((P 1).filter Nat.Prime) ((P 7).filter Nat.Prime)
  have hle3 := Finset.card_union_le ((P 13).filter Nat.Prime) ((P 19).filter Nat.Prime)
  linarith [pair_filter_prime_card_le_one h1, pair_filter_prime_card_le_one h7,
    pair_filter_prime_card_le_one h13, pair_filter_prime_card_le_one h19]

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity
