module

public import TwinPrimes.Research.Gate3FTDMChannelBankSelection

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation

open ExactFlickerTheorem.TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr
open ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovAndOnePrimeStep
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
open ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelBankSelection

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 3: GATE 4 DEEPENING — JACOBSTHAL 4-CHANNEL CARDINALITY, EXACT
--            KORIAL-3 BILATERAL SPLIT CONSERVATION & GATE 3 × GATE 4 SYNERGY
-- ============================================================================

/-- Discrete odd-prime quadratic Dirichlet character `χ : ℕ → ℤ` (abstracting the Legendre symbol
    `(· / D)` with ZERO `ℝ`/`ℂ` or heavy `ZMod` dependencies). -/
structure IsPrimeQuadChar (D : ℕ) (χ : ℕ → ℤ) : Prop where
  hprime : Nat.Prime D
  hodd : 3 ≤ D
  hone : χ 1 = 1
  hmul : ∀ a b : ℕ, χ (a * b) = χ a * χ b
  hvals : ∀ n : ℕ, χ n = -1 ∨ χ n = 0 ∨ χ n = 1
  hper : ∀ n : ℕ, χ (n % D) = χ n
  hzero_iff : ∀ n : ℕ, D ∣ n ↔ χ n = 0
  hsum_zero : (∑ x ∈ Finset.range D, χ x) = 0

/-- Exact `D`-periodic residue channel selected by `(χ(step·j + b₁), χ(step·j + b₂)) = (ε₁, ε₂)`. -/
def charChannelResidues (D step b₁ b₂ : ℕ) (χ : ℕ → ℤ) (ε₁ ε₂ : ℤ) : Finset ℕ :=
  (Finset.range D).filter (fun j => χ (step * j + b₁) = ε₁ ∧ χ (step * j + b₂) = ε₂)


/-- Helper: constructive modular inverse via `Nat.chineseRemainder`:
    if `Nat.Coprime a m` and `0 < m`, returns `v` with `(a * v) % m = 1 % m`. -/
private theorem exists_nat_mod_inv {a m : ℕ} (hcop : Nat.Coprime a m) :
    ∃ v : ℕ, (a * v) % m = 1 % m := by
  set cr := Nat.chineseRemainder hcop 0 1
  have ha_dvd : a ∣ cr.val := by
    have h0 : cr.val % a = 0 % a := cr.property.1
    rw [Nat.zero_mod] at h0
    exact Nat.dvd_of_mod_eq_zero h0
  refine ⟨cr.val / a, ?_⟩
  rw [Nat.mul_div_cancel' ha_dvd]
  exact cr.property.2


/-- Helper: `mul_cancel_mod` for `ℕ` when `(a * ainv) % D = 1`. -/
private theorem nat_mul_inv_cancel_mod {D a ainv u : ℕ} (hinv : (a * ainv) % D = 1) :
    (ainv * (a * u)) % D = u % D := by
  rw [show ainv * (a * u) = (a * ainv) * u by ring,
    Nat.mul_mod (a * ainv) u D, hinv, one_mul, Nat.mod_mod]

private theorem jacobsthal_prime_quad_char_sum_aux
    {D g : ℕ} {χ : ℕ → ℤ} (hχ : IsPrimeQuadChar D χ) (hgap : ¬ (D ∣ g)) :
    (∑ x ∈ Finset.range D, χ x * χ (x + g)) = -1 := by
  have hD_pos : 0 < D := hχ.hprime.pos
  have h1_lt_D : 1 < D := by linarith [hχ.hodd]
  have hχ_mod_eq : ∀ u w : ℕ, u % D = w % D → χ u = χ w := by
    intro u w hm; rw [← hχ.hper u, ← hχ.hper w, hm]
  have hcop_nz : ∀ x : ℕ, 0 < x → x < D → Nat.Coprime x D := by
    intro x hx0 hxD
    exact (hχ.hprime.coprime_iff_not_dvd.mpr fun hd => by linarith [Nat.le_of_dvd hx0 hd]).symm
  have hinv_exists : ∀ x : ℕ, 0 < x → x < D → ∃ y : ℕ, y < D ∧ (x * y) % D = 1 := by
    intro x hx0 hxD
    obtain ⟨v, hv⟩ := exists_nat_mod_inv (hcop_nz x hx0 hxD)
    refine ⟨v % D, Nat.mod_lt v hD_pos, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hv, Nat.mod_eq_of_lt h1_lt_D]
  have hcop_g : Nat.Coprime g D := (hχ.hprime.coprime_iff_not_dvd.mpr hgap).symm
  obtain ⟨ginv, hginv_raw⟩ := exists_nat_mod_inv hcop_g
  have hginv : (g * ginv) % D = 1 := by rw [hginv_raw, Nat.mod_eq_of_lt h1_lt_D]
  have h0_mem : 0 ∈ Finset.range D := Finset.mem_range.mpr hD_pos
  have h1_mem : 1 ∈ Finset.range D := Finset.mem_range.mpr h1_lt_D
  have hχ0 : χ 0 = 0 := (hχ.hzero_iff 0).mp (dvd_zero D)
  rw [← Finset.add_sum_erase _ _ h0_mem, hχ0, zero_mul, zero_add]
  set invF : ℕ → ℕ := fun x =>
    if h : 0 < x ∧ x < D then Classical.choose (hinv_exists x h.1 h.2) else 0
  have hinv_spec : ∀ x ∈ (Finset.range D).erase 0, invF x < D ∧ (x * invF x) % D = 1 := by
    intro x hx
    have hx0 : 0 < x := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hx)
    have hxD : x < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hx)
    dsimp only [invF]
    have hcond : 0 < x ∧ x < D := ⟨hx0, hxD⟩
    simp only [eq_true hcond, ↓reduceDIte]
    exact Classical.choose_spec (hinv_exists x hx0 hxD)
  have hbij : (∑ x ∈ (Finset.range D).erase 0, χ x * χ (x + g)) =
      ∑ y ∈ (Finset.range D).erase 1, χ y := by
    refine Finset.sum_bij (fun x _ => (1 + g * invF x) % D) ?_ ?_ ?_ ?_
    · intro x hx
      have hlt : (1 + g * invF x) % D < D := Nat.mod_lt _ hD_pos
      have hne1 : (1 + g * invF x) % D ≠ 1 := by
        intro heq
        have h1 : (1 + (g * invF x) % D) % D = 1 := by
          rw [Nat.add_mod 1 ((g * invF x) % D), Nat.mod_mod, ← Nat.add_mod]; exact heq
        have hr_lt : (g * invF x) % D < D := Nat.mod_lt _ hD_pos
        have hsub : D ∣ g * invF x := by
          by_cases hs : 1 + (g * invF x) % D < D
          · rw [Nat.mod_eq_of_lt hs] at h1; exact Nat.dvd_of_mod_eq_zero (by linarith)
          · have hge := Nat.le_of_not_gt hs
            have hsub_lt : 1 + (g * invF x) % D - D < D := by linarith [Nat.sub_add_cancel hge]
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h1
            linarith [Nat.sub_add_cancel hge]
        have hinv_dvd : D ∣ invF x := hcop_g.symm.dvd_of_dvd_mul_left hsub
        have h1mod := (hinv_spec x hx).2
        have h0mod : (x * invF x) % D = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hinv_dvd x)
        linarith
      exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_range.mpr hlt⟩
    · intro x1 hx1 x2 hx2 heq
      have hspec1 := hinv_spec x1 hx1
      have hspec2 := hinv_spec x2 hx2
      have hmul_eq : (g * invF x1) % D = (g * invF x2) % D := by
        have hstep : ∀ u w : ℕ, u < D → w < D → (1 + u) % D = (1 + w) % D → u = w := by
          intro u w hu hw hm
          by_cases h1u : 1 + u < D <;> by_cases h1w : 1 + w < D
          · rw [Nat.mod_eq_of_lt h1u, Nat.mod_eq_of_lt h1w] at hm; linarith
          · have hwD : 1 + w = D := by linarith [Nat.le_of_not_gt h1w]
            rw [Nat.mod_eq_of_lt h1u, hwD, Nat.mod_self] at hm; linarith
          · have huD : 1 + u = D := by linarith [Nat.le_of_not_gt h1u]
            rw [huD, Nat.mod_self, Nat.mod_eq_of_lt h1w] at hm; linarith
          · linarith [Nat.le_of_not_gt h1u, Nat.le_of_not_gt h1w]
        have heq' : (1 + (g * invF x1) % D) % D = (1 + (g * invF x2) % D) % D := by
          rw [Nat.add_mod 1 ((g * invF x1) % D), Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod 1 ((g * invF x2) % D), Nat.mod_mod, ← Nat.add_mod]
          exact heq
        exact hstep _ _ (Nat.mod_lt _ hD_pos) (Nat.mod_lt _ hD_pos) heq'
      have hinv_eq : invF x1 = invF x2 := by
        have h1 : (ginv * ((g * invF x1) % D)) % D = invF x1 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hginv,
            Nat.mod_eq_of_lt hspec1.1]
        have h2 : (ginv * ((g * invF x2) % D)) % D = invF x2 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hginv,
            Nat.mod_eq_of_lt hspec2.1]
        rw [← h1, ← h2, hmul_eq]
      have hx1_lt : x1 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hx1)
      have hx2_lt : x2 < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hx2)
      have h1 : (x1 * (x2 * invF x1)) % D = x1 := by
        rw [hinv_eq, Nat.mul_mod x1, hspec2.2, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx1_lt]
      have h2 : (x1 * (x2 * invF x1)) % D = x2 := by
        rw [show x1 * (x2 * invF x1) = x2 * (x1 * invF x1) by ring,
          Nat.mul_mod x2, hspec1.2, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx2_lt]
      exact h1.symm.trans h2
    · intro y hy
      have hy_ne1 : y ≠ 1 := Finset.ne_of_mem_erase hy
      have hy_lt : y < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hy)
      set d := (y + D - 1) % D
      have hd_pos : 0 < d := by
        dsimp only [d]
        rcases Nat.eq_zero_or_pos y with rfl | hypos
        · have hD1_lt : D - 1 < D := Nat.sub_lt hD_pos (by norm_num)
          have hD1_add : D - 1 + 1 = D := Nat.sub_add_cancel (by linarith)
          rw [zero_add, Nat.mod_eq_of_lt hD1_lt]; linarith
        · have hy1_add : y - 1 + 1 = y := Nat.sub_add_cancel hypos
          have hy1_lt : y - 1 < D := lt_of_le_of_lt (Nat.sub_le y 1) hy_lt
          have hsub_eq : y + D - 1 = D + (y - 1) := by
            apply Nat.sub_eq_of_eq_add; linarith
          rw [hsub_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hy1_lt]
          have hy2 : 2 ≤ y := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hypos) with h1 | hgt
            · exact False.elim (hy_ne1 h1.symm)
            · exact Nat.succ_le_of_lt hgt
          linarith
      have hd_lt : d < D := Nat.mod_lt _ hD_pos
      have h1d : (1 + d) % D = y := by
        dsimp only [d]
        rcases Nat.eq_zero_or_pos y with rfl | hypos
        · have hD1_lt : D - 1 < D := Nat.sub_lt hD_pos (by norm_num)
          rw [zero_add, Nat.mod_eq_of_lt hD1_lt, Nat.add_sub_of_le (by linarith : 1 ≤ D), Nat.mod_self]
        · have hy1_add : y - 1 + 1 = y := Nat.sub_add_cancel hypos
          have hy1_lt : y - 1 < D := lt_of_le_of_lt (Nat.sub_le y 1) hy_lt
          have hsub_eq : y + D - 1 = D + (y - 1) := by
            apply Nat.sub_eq_of_eq_add; linarith
          rw [hsub_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hy1_lt,
            show 1 + (y - 1) = y by linarith, Nat.mod_eq_of_lt hy_lt]
      obtain ⟨dinv, _, hdinv_mul⟩ := hinv_exists d hd_pos hd_lt
      set x := (g * dinv) % D
      have hx_lt : x < D := Nat.mod_lt _ hD_pos
      have hx_ne0 : x ≠ 0 := by
        intro h0
        have hdvd : D ∣ g * dinv := Nat.dvd_of_mod_eq_zero h0
        have hdi : D ∣ dinv := hcop_g.symm.dvd_of_dvd_mul_left hdvd
        have h0m : (d * dinv) % D = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdi d)
        linarith
      have hx_mem : x ∈ (Finset.range D).erase 0 :=
        Finset.mem_erase.mpr ⟨hx_ne0, Finset.mem_range.mpr hx_lt⟩
      refine ⟨x, hx_mem, ?_⟩
      have hspec_x := hinv_spec x hx_mem
      have hgx : (g * invF x) % D = d := by
        have h1 : (x * (g * invF x)) % D = g % D := by
          rw [show x * (g * invF x) = g * (x * invF x) by ring,
            Nat.mul_mod g, hspec_x.2, mul_one, Nat.mod_mod]
        have h2 : (d * (x * (g * invF x))) % D = (d * g) % D := by
          rw [Nat.mul_mod d, h1, ← Nat.mul_mod]
        have h3 : (d * x) % D = g % D := by
          dsimp only [x]
          rw [Nat.mul_mod d (g * dinv % D) D, Nat.mod_mod (g * dinv) D, ← Nat.mul_mod d (g * dinv) D,
            show d * (g * dinv) = g * (d * dinv) by ring,
            Nat.mul_mod g (d * dinv) D, hdinv_mul, mul_one, Nat.mod_mod]
        have h4 : (d * (x * (g * invF x))) % D = (g * (g * invF x)) % D := by
          rw [← mul_assoc, Nat.mul_mod (d * x), h3, ← Nat.mul_mod]
        have h5 : (g * (g * invF x)) % D = (g * d) % D := by
          rw [← h4, h2, mul_comm d g]
        have h6 : (ginv * ((g * (g * invF x)) % D)) % D = (g * invF x) % D := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hginv]
        have h7 : (ginv * ((g * d) % D)) % D = d := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hginv,
            Nat.mod_eq_of_lt hd_lt]
        rw [← h6, h5, h7]
      have hadd_mod : (1 + g * invF x) % D = (1 + d) % D := by
        rw [Nat.add_mod 1 (g * invF x) D, hgx, ← Nat.mod_eq_of_lt hd_lt, ← Nat.add_mod 1 d D,
          Nat.mod_eq_of_lt hd_lt]
      rw [hadd_mod, h1d]
    · intro x hx
      have hspec := hinv_spec x hx
      have hprod1 : χ x * χ (invF x) = 1 := by
        rw [← hχ.hmul, ← hχ.hper (x * invF x), hspec.2, hχ.hone]
      have hχx_eq : χ x = χ (invF x) := by
        rcases hχ.hvals x with h | h | h <;> rcases hχ.hvals (invF x) with h' | h' | h' <;>
          rw [h, h'] at hprod1 <;> norm_num at hprod1 <;> linarith
      rw [hχx_eq, ← hχ.hmul]
      apply hχ_mod_eq
      rw [mul_add, Nat.add_mod, mul_comm (invF x) x, hspec.2, mul_comm (invF x) g,
        Nat.add_mod 1 (g * invF x), Nat.mod_eq_of_lt h1_lt_D, Nat.mod_mod]
  rw [hbij]
  have hsum1 := hχ.hsum_zero
  rw [← Finset.add_sum_erase _ _ h1_mem, hχ.hone] at hsum1
  linarith

private theorem quad_char_four_channel_card_aux
    {D step b₁ b₂ : ℕ} {χ : ℕ → ℤ} (hχ : IsPrimeQuadChar D χ)
    (hb : b₁ ≤ b₂) (hcop : Nat.Coprime step D) (hgap : ¬ (D ∣ (b₂ - b₁)))
    (hjac : (∑ x ∈ Finset.range D, χ x * χ (x + (b₂ - b₁))) = -1)
    {ε₁ ε₂ : ℤ} (hε1 : ε₁ = 1 ∨ ε₁ = -1) (hε2 : ε₂ = 1 ∨ ε₂ = -1) :
    4 * ((charChannelResidues D step b₁ b₂ χ ε₁ ε₂).card : ℤ) =
      (D : ℤ) - 2 - ε₁ * ε₂ - ε₂ * χ (b₂ - b₁) - ε₁ * χ (D - (b₂ - b₁) % D) := by
  set g := b₂ - b₁
  have hD_pos : 0 < D := hχ.hprime.pos
  have h1_lt_D : 1 < D := by linarith [hχ.hodd]
  have hχ_mod_eq : ∀ u w : ℕ, u % D = w % D → χ u = χ w := by
    intro u w hm; rw [← hχ.hper u, ← hχ.hper w, hm]
  obtain ⟨sinv, hsinv_raw⟩ := exists_nat_mod_inv hcop
  have hsinv : (step * sinv) % D = 1 := by rw [hsinv_raw, Nat.mod_eq_of_lt h1_lt_D]
  have hcard_bij : (charChannelResidues D step b₁ b₂ χ ε₁ ε₂).card =
      ((Finset.range D).filter (fun x => χ x = ε₁ ∧ χ (x + g) = ε₂)).card := by
    unfold charChannelResidues
    refine Finset.card_bij (fun j _ => (step * j + b₁) % D) ?_ ?_ ?_
    · intro j hj
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD_pos), ?_, ?_⟩
      · rw [hχ.hper]; exact h1
      · have hmod : ((step * j + b₁) % D + g) % D = (step * j + b₂) % D := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_sub_of_le hb]
        rw [hχ_mod_eq _ _ hmod]; exact h2
    · intro j1 hj1 j2 hj2 heq
      have hj1_lt : j1 < D := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
      have hj2_lt : j2 < D := Finset.mem_range.mp (Finset.mem_filter.mp hj2).1
      have hstep_eq : (step * j1) % D = (step * j2) % D := by
        have hle_eq : ∀ u w : ℕ, u ≤ w → w < D → (u + b₁) % D = (w + b₁) % D → u = w := by
          intro u w huw hw hm
          have hsum : (w - u) + (u + b₁) = w + b₁ := by linarith [Nat.sub_add_cancel huw]
          have h1' : (u + b₁) % D = ((w - u) + (u + b₁)) % D := by rw [hsum, hm]
          have h2' : ((w - u) % D + (u + b₁) % D) % D = (u + b₁) % D := by rw [← Nat.add_mod, ← h1']
          have hlt1 : (u + b₁) % D < D := Nat.mod_lt _ hD_pos
          have hlt2 : (w - u) % D < D := Nat.mod_lt _ hD_pos
          have hdvd : D ∣ w - u := by
            by_cases hs : (w - u) % D + (u + b₁) % D < D
            · rw [Nat.mod_eq_of_lt hs] at h2'; exact Nat.dvd_of_mod_eq_zero (by linarith)
            · have hge := Nat.le_of_not_gt hs
              have hsub_lt : (w - u) % D + (u + b₁) % D - D < D := by linarith [Nat.sub_add_cancel hge]
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2'
              linarith [Nat.sub_add_cancel hge]
          have h0 : w - u = 0 := by
            rcases eq_or_lt_of_le (Nat.zero_le (w - u)) with hz | hpos
            · exact hz.symm
            · exfalso; linarith [Nat.le_of_dvd hpos hdvd, Nat.sub_le w u]
          linarith [Nat.sub_add_cancel huw]
        have hm1 : ((step * j1) % D + b₁) % D = ((step * j2) % D + b₁) % D := by
          rw [Nat.add_mod ((step * j1) % D), Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((step * j2) % D), Nat.mod_mod, ← Nat.add_mod]
          exact heq
        rcases le_total ((step * j1) % D) ((step * j2) % D) with hle | hge
        · exact hle_eq _ _ hle (Nat.mod_lt _ hD_pos) hm1
        · exact (hle_eq _ _ hge (Nat.mod_lt _ hD_pos) hm1.symm).symm
      have h1 : (sinv * ((step * j1) % D)) % D = j1 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hsinv, Nat.mod_eq_of_lt hj1_lt]
      have h2 : (sinv * ((step * j2) % D)) % D = j2 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_inv_cancel_mod hsinv, Nat.mod_eq_of_lt hj2_lt]
      rw [← h1, ← h2, hstep_eq]
    · intro x hx
      obtain ⟨hx_rng, h1, h2⟩ := Finset.mem_filter.mp hx
      have hx_lt : x < D := Finset.mem_range.mp hx_rng
      set diff := (x + D - b₁ % D) % D
      set j := (sinv * diff) % D
      have hstepj : (step * j + b₁) % D = x := by
        have hb1_lt : b₁ % D < D := Nat.mod_lt b₁ hD_pos
        have hsub : x + D - b₁ % D + b₁ % D = x + D := Nat.sub_add_cancel (by linarith)
        have h1' : (step * j) % D = diff := by
          dsimp only [j]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
            show step * (sinv * diff) = (step * sinv) * diff by ring,
            Nat.mul_mod (step * sinv), hsinv, one_mul, Nat.mod_mod,
            Nat.mod_eq_of_lt (Nat.mod_lt _ hD_pos)]
        calc (step * j + b₁) % D
            = ((step * j) % D + b₁ % D) % D := Nat.add_mod _ _ D
          _ = (diff + b₁ % D) % D := by rw [h1']
          _ = ((x + D - b₁ % D) + b₁ % D) % D := by
              dsimp only [diff]; rw [Nat.add_mod ((x + D - b₁ % D) % D), Nat.mod_mod, ← Nat.add_mod]
          _ = (x + D) % D := by rw [hsub]
          _ = x % D := Nat.add_mod_right x D
          _ = x := Nat.mod_eq_of_lt hx_lt
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD_pos), ?_, ?_⟩, hstepj⟩
      · rw [← hχ.hper (step * j + b₁), hstepj]; exact h1
      · have hmod : (step * j + b₂) % D = (x + g) % D := by
          rw [show step * j + b₂ = (step * j + b₁) + g by linarith [Nat.sub_add_cancel hb],
            Nat.add_mod, hstepj, ← Nat.mod_eq_of_lt hx_lt, ← Nat.add_mod, Nat.mod_eq_of_lt hx_lt]
        rw [hχ_mod_eq _ _ hmod]; exact h2
  have hsum_rhs : (∑ x ∈ Finset.range D, (1 + ε₁ * χ x) * (1 + ε₂ * χ (x + g))) =
      (D : ℤ) - ε₁ * ε₂ := by
    have hexp : ∀ x ∈ Finset.range D,
        (1 + ε₁ * χ x) * (1 + ε₂ * χ (x + g)) =
          1 + ε₁ * χ x + ε₂ * χ (x + g) + (ε₁ * ε₂) * (χ x * χ (x + g)) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hχ.hsum_zero, hjac]
    have hshift_zero : (∑ x ∈ Finset.range D, χ (x + g)) = 0 := by
      have h1 : (∑ x ∈ Finset.range D, χ (x + g)) = ∑ x ∈ Finset.range D, χ ((x + g) % D) :=
        Finset.sum_congr rfl fun x _ => (hχ.hper _).symm
      rw [h1, sum_range_cyclic_shift_int hD_pos g χ, hχ.hsum_zero]
    rw [hshift_zero]; ring
  set xg := D - g % D
  have hgmod_pos : 0 < g % D := Nat.pos_of_ne_zero fun h0 => hgap (Nat.dvd_of_mod_eq_zero h0)
  have hgmod_lt : g % D < D := Nat.mod_lt g hD_pos
  have hxg_pos : 0 < xg := by dsimp only [xg]; linarith [Nat.sub_add_cancel (le_of_lt hgmod_lt)]
  have hxg_lt : xg < D := Nat.sub_lt hD_pos hgmod_pos
  have h0_mem : 0 ∈ Finset.range D := Finset.mem_range.mpr hD_pos
  have hxg_mem_er : xg ∈ (Finset.range D).erase 0 :=
    Finset.mem_erase.mpr ⟨ne_of_gt hxg_pos, Finset.mem_range.mpr hxg_lt⟩
  have hχ0 : χ 0 = 0 := (hχ.hzero_iff 0).mp (dvd_zero D)
  have hχ_xgg : χ (xg + g) = 0 := by
    apply (hχ.hzero_iff _).mp
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    dsimp only [xg]
    rw [Nat.mod_eq_of_lt hxg_lt, Nat.sub_add_cancel (le_of_lt hgmod_lt), Nat.mod_self]
  have hsum_lhs : (∑ x ∈ Finset.range D, (1 + ε₁ * χ x) * (1 + ε₂ * χ (x + g))) =
      (1 + ε₂ * χ g) + (1 + ε₁ * χ xg) +
      4 * (((Finset.range D).filter (fun x => χ x = ε₁ ∧ χ (x + g) = ε₂)).card : ℤ) := by
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hxg_mem_er,
      hχ0, zero_add, mul_zero, add_zero, one_mul, hχ_xgg, mul_zero, add_zero, mul_one]
    set R := ((Finset.range D).erase 0).erase xg
    have hterm_R : ∀ x ∈ R,
        (1 + ε₁ * χ x) * (1 + ε₂ * χ (x + g)) =
          if χ x = ε₁ ∧ χ (x + g) = ε₂ then (4 : ℤ) else 0 := by
      intro x hx
      have hne_xg : x ≠ xg := Finset.ne_of_mem_erase hx
      have hx_er0 := Finset.mem_of_mem_erase hx
      have hne_0 : x ≠ 0 := Finset.ne_of_mem_erase hx_er0
      have hx_lt : x < D := Finset.mem_range.mp (Finset.mem_of_mem_erase hx_er0)
      have hnd1 : ¬ (D ∣ x) := fun hd => by linarith [Nat.le_of_dvd (Nat.pos_of_ne_zero hne_0) hd]
      have hnd2 : ¬ (D ∣ (x + g)) := by
        intro hd
        have hm0 : (x + g % D) % D = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact Nat.mod_eq_zero_of_dvd hd
        have hx_ge : D ≤ x + g % D := by
          by_contra hlt
          rw [Nat.mod_eq_of_lt (lt_of_not_ge hlt)] at hm0
          linarith
        have hsub_lt : x + g % D - D < D := by linarith [Nat.sub_add_cancel hx_ge]
        rw [Nat.mod_eq_sub_mod hx_ge, Nat.mod_eq_of_lt hsub_lt] at hm0
        have heqD : x + g % D = D := by linarith [Nat.sub_add_cancel hx_ge]
        exact hne_xg (Nat.eq_sub_of_add_eq heqD)
      have hv1 : χ x = 1 ∨ χ x = -1 := by
        rcases hχ.hvals x with h | h | h
        · exact Or.inr h
        · exact False.elim (hnd1 ((hχ.hzero_iff x).mpr h))
        · exact Or.inl h
      have hv2 : χ (x + g) = 1 ∨ χ (x + g) = -1 := by
        rcases hχ.hvals (x + g) with h | h | h
        · exact Or.inr h
        · exact False.elim (hnd2 ((hχ.hzero_iff (x + g)).mpr h))
        · exact Or.inl h
      rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;>
        rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2 <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl hterm_R, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt_eq : R.filter (fun x => χ x = ε₁ ∧ χ (x + g) = ε₂) =
        (Finset.range D).filter (fun x => χ x = ε₁ ∧ χ (x + g) = ε₂) := by
      ext x; simp only [R, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, _, hx⟩, hc⟩; exact ⟨hx, hc⟩
      · rintro ⟨hx, h1, h2⟩
        refine ⟨⟨?_, ?_, hx⟩, h1, h2⟩
        · intro hxeq; rw [hxeq, hχ_xgg] at h2; rcases hε2 with rfl | rfl <;> norm_num at h2
        · intro hx0; rw [hx0, hχ0] at h1; rcases hε1 with rfl | rfl <;> norm_num at h1
    rw [hfilt_eq]; ring
  rw [hcard_bij]
  linarith

/-- **`R11.5`:** Exact Discrete Jacobsthal Character-Sum Identity & All-Four Character-Channel Cardinalities:
    For ANY `IsPrimeQuadChar D χ`, ANY affine twin/Polignac shift `(step, b₁, b₂)` (`b₁ ≤ b₂`,
    `Nat.Coprime step D`, `¬ D ∣ (b₂ - b₁)`), and `g = b₂ - b₁`:
    1. **Exact Discrete Jacobsthal Character Sum (Pure `ℕ`/`ℤ`!):**
       `∑_{x < D} χ(x) * χ(x + g) = -1`;
    2. **Exact All-Four Character-Channel Cardinality Formula (`ε₁, ε₂ ∈ {1, -1}`):**
       `4 * |(charChannelResidues D step b₁ b₂ χ ε₁ ε₂)| = D - 2 - ε₁*ε₂ - ε₂*χ(g) - ε₁*χ(D - g % D)`;
    3. **Gate 4 `(-1, -1)` Channel Non-Extinction & `D ≡ 3 (mod 4)` Invariance:**
       - `4 * |N_{--}| = D - 3 + χ(g) + χ(D - g % D)`,
       - If `χ(D - 1) = -1` (e.g., `D ≡ 3 (mod 4)` such as `D = 7, 11, 19, 43, 67, 163`), then
         `4 * |N_{--}| = D - 3` (independent of `g`!),
       - For EVERY prime `D ≥ 7`, `1 ≤ |charChannelResidues D step b₁ b₂ χ (-1) (-1)|`! -/
theorem jacobsthal_prime_quad_char_sum_and_four_channel_card
    {D step b₁ b₂ : ℕ} {χ : ℕ → ℤ} (hχ : IsPrimeQuadChar D χ)
    (hb : b₁ ≤ b₂) (hcop : Nat.Coprime step D) (hgap : ¬ (D ∣ (b₂ - b₁))) :
    let g := b₂ - b₁
    (∑ x ∈ Finset.range D, χ x * χ (x + g)) = -1 ∧
    (∀ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      4 * ((charChannelResidues D step b₁ b₂ χ ε₁ ε₂).card : ℤ) =
        (D : ℤ) - 2 - ε₁ * ε₂ - ε₂ * χ g - ε₁ * χ (D - g % D)) ∧
    (4 * ((charChannelResidues D step b₁ b₂ χ (-1) (-1)).card : ℤ) =
      (D : ℤ) - 3 + χ g + χ (D - g % D)) ∧
    (χ (D - 1) = -1 →
      4 * ((charChannelResidues D step b₁ b₂ χ (-1) (-1)).card : ℤ) = (D : ℤ) - 3) ∧
    (7 ≤ D → 1 ≤ (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card) := by
  dsimp only
  set g := b₂ - b₁
  have hD_pos : 0 < D := hχ.hprime.pos
  have hjac := jacobsthal_prime_quad_char_sum_aux hχ hgap
  have hfour : ∀ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      4 * ((charChannelResidues D step b₁ b₂ χ ε₁ ε₂).card : ℤ) =
        (D : ℤ) - 2 - ε₁ * ε₂ - ε₂ * χ g - ε₁ * χ (D - g % D) :=
    fun _ _ h1 h2 => quad_char_four_channel_card_aux hχ hb hcop hgap hjac h1 h2
  have hmm := hfour (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hmm_simp : 4 * ((charChannelResidues D step b₁ b₂ χ (-1) (-1)).card : ℤ) =
      (D : ℤ) - 3 + χ g + χ (D - g % D) := by linarith
  refine ⟨hjac, hfour, hmm_simp, ?_, ?_⟩
  · intro hD1
    have hmod_neg : ((D - 1) * g) % D = (D - g % D) % D := by
      have hg_lt : g % D < D := Nat.mod_lt g hD_pos
      have hg_pos : 0 < g % D := Nat.pos_of_ne_zero fun h0 => hgap (Nat.dvd_of_mod_eq_zero h0)
      have h1 : (D - 1) * g + g = D * g := by
        have hD1_eq : D - 1 + 1 = D := Nat.sub_add_cancel (by linarith [hχ.hodd])
        calc (D - 1) * g + g = (D - 1 + 1) * g := by ring
          _ = D * g := by rw [hD1_eq]
      have hmod1 : ((D - 1) * g + g) % D = 0 := by rw [h1, Nat.mul_mod_right]
      have hmod2 : ((D - g % D) + g) % D = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hD_pos hg_pos),
          Nat.sub_add_cancel (le_of_lt hg_lt), Nat.mod_self]
      have hcancel : ∀ u w : ℕ, (u + g) % D = 0 → (w + g) % D = 0 → u % D = w % D := by
        intro u w hu hw
        have hlt_u : u % D < D := Nat.mod_lt u hD_pos
        have hlt_w : w % D < D := Nat.mod_lt w hD_pos
        have hu' : (u % D + g % D) % D = 0 := by rwa [← Nat.add_mod]
        have hw' : (w % D + g % D) % D = 0 := by rwa [← Nat.add_mod]
        have hu_eq : u % D + g % D = D := by
          have hge : D ≤ u % D + g % D := by
            by_contra hlt
            rw [Nat.mod_eq_of_lt (lt_of_not_ge hlt)] at hu'
            linarith [Nat.zero_le (u % D)]
          have hsub_lt : u % D + g % D - D < D := by linarith [Nat.sub_add_cancel hge]
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hu'
          linarith [Nat.sub_add_cancel hge]
        have hw_eq : w % D + g % D = D := by
          have hge : D ≤ w % D + g % D := by
            by_contra hlt
            rw [Nat.mod_eq_of_lt (lt_of_not_ge hlt)] at hw'
            linarith [Nat.zero_le (w % D)]
          have hsub_lt : w % D + g % D - D < D := by linarith [Nat.sub_add_cancel hge]
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hw'
          linarith [Nat.sub_add_cancel hge]
        linarith
      exact hcancel _ _ hmod1 hmod2
    have hχ_neg : χ (D - g % D) = - χ g := by
      have h1 : χ ((D - 1) * g) = χ (D - g % D) := by
        rw [← hχ.hper ((D - 1) * g), ← hχ.hper (D - g % D), hmod_neg]
      rw [hχ.hmul, hD1] at h1
      linarith
    linarith
  · intro hD7
    have h1 : -1 ≤ χ g := by rcases hχ.hvals g with h | h | h <;> linarith
    have h2 : -1 ≤ χ (D - g % D) := by rcases hχ.hvals (D - g % D) with h | h | h <;> linarith
    have hpos_z : (0 : ℤ) < ((charChannelResidues D step b₁ b₂ χ (-1) (-1)).card : ℤ) := by linarith
    exact_mod_cast hpos_z

/-- **`R11.6`:** Exact Korial-3 Gate 4 Bilateral Split-Prime Conservation & Quadratic Covariance (ZERO Overcounting!):
    Upgrades `R10.5`'s union-bound inequality on Korial-3 `[q^2, q^3)` to **EXACT EQUALITIES**:
    1. `T_m_split = ∑_{p ∈ P_split} |{n ∈ S_mm : p ∣ n}| = |{n ∈ S_mm : ¬ Prime n}|` (zero overcounting!),
    2. `T_p_split = ∑_{p ∈ P_split} |{n ∈ S_mm : p ∣ (n + gap)}| = |{n ∈ S_mm : ¬ Prime (n + gap)}|` (zero overcounting!),
    3. **Exact Gate 4 Master Conservation:** `|S_mm| + J_both_split = |S_primePair| + T_m_split + T_p_split`,
    4. **Exact Gate 4 Quadratic Covariance Identity (`R1.4` on `S_mm`):**
       `|S_mm| * |S_primePair| = (|S_mm| - T_m_split)(|S_mm| - T_p_split) + (|S_mm| * J_both_split - T_m_split * T_p_split)`,
    5. **Strict Survival Margin (even when `T_m_split + T_p_split ≥ |S_mm|` via `J_both_split`!):**
       `T_m_split + T_p_split < |S_mm| + J_both_split → 1 ≤ |S_primePair|`! -/
theorem korial3_gate4_exact_split_prime_conservation_and_quadratic_cov
    (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi gap : ℕ} (hχ : IsDiscreteQuadChar χ)
    (hhi : hi + gap < q ^ 3)
    (hS : ∀ n ∈ S_mm, 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + gap) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + gap))) :
    let P_split := (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1)
    let S_primePair := S_mm.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + gap))
    let S_bothComp := S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + gap))
    let T_m_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ n)).card
    let T_p_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ (n + gap))).card
    T_m_split = (S_mm.filter (fun n => ¬ Nat.Prime n)).card ∧
    T_p_split = (S_mm.filter (fun n => ¬ Nat.Prime (n + gap))).card ∧
    S_mm.card + S_bothComp.card = S_primePair.card + T_m_split + T_p_split ∧
    ((S_mm.card : ℤ) * (S_primePair.card : ℤ) =
      ((S_mm.card : ℤ) - (T_m_split : ℤ)) * ((S_mm.card : ℤ) - (T_p_split : ℤ)) +
      ((S_mm.card : ℤ) * (S_bothComp.card : ℤ) - (T_m_split : ℤ) * (T_p_split : ℤ))) ∧
    (T_m_split + T_p_split < S_mm.card + S_bothComp.card → 1 ≤ S_primePair.card) := by
  dsimp only
  set P_split := (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1)
  set S_primePair := S_mm.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + gap))
  set S_bothComp := S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + gap))
  set T_m_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ n)).card
  set T_p_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ (n + gap))).card
  -- Helper: exact split-prime fiber partition for any rail map `rail : ℕ → ℕ`
  have hrail_exact : ∀ (rail : ℕ → ℕ),
      (∀ n ∈ S_mm, 2 ≤ rail n ∧ rail n ≤ hi + gap ∧ χ (rail n) = -1 ∧
        ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ rail n)) →
      (∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ rail n)).card) =
        (S_mm.filter (fun n => ¬ Nat.Prime (rail n))).card := by
    intro rail hrail
    have hdisj : Set.PairwiseDisjoint (P_split : Set ℕ) (fun p => S_mm.filter (fun n => p ∣ rail n)) := by
      intro p1 hp1 p2 hp2 hne
      refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
      obtain ⟨hnS, hd1⟩ := Finset.mem_filter.mp hn1
      obtain ⟨_, hd2⟩ := Finset.mem_filter.mp hn2
      obtain ⟨hr2, hrhi, hχr, hrough⟩ := hrail n hnS
      obtain ⟨_, hp1_pr, hχ1⟩ := Finset.mem_filter.mp hp1
      obtain ⟨_, hp2_pr, hχ2⟩ := Finset.mem_filter.mp hp2
      have hnp : ¬ Nat.Prime (rail n) := by
        intro hpr
        have heq := (Nat.prime_dvd_prime_iff_eq hp1_pr hpr).mp hd1
        rw [heq, hχr] at hχ1; norm_num at hχ1
      obtain ⟨p0, _, _, _, _, _, huniq⟩ :=
        (completely_multiplicative_char_semiprime_unique_split_factor hχ hr2 (by linarith) hrough).1 hχr hnp
      exact hne ((huniq p1 hp1_pr hd1 hχ1).trans (huniq p2 hp2_pr hd2 hχ2).symm)
    have hunion : P_split.biUnion (fun p => S_mm.filter (fun n => p ∣ rail n)) =
        S_mm.filter (fun n => ¬ Nat.Prime (rail n)) := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨p, hp, hnS, hd⟩
        obtain ⟨_, hp_pr, hχp⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, _, hχr, _⟩ := hrail n hnS
        refine ⟨hnS, fun hpr => ?_⟩
        have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp hd
        rw [heq, hχr] at hχp; norm_num at hχp
      · rintro ⟨hnS, hnp⟩
        obtain ⟨hr2, hrhi, hχr, hrough⟩ := hrail n hnS
        obtain ⟨p, hp_pr, hqp, hp_le, hp_dvd, hχp, _⟩ :=
          (completely_multiplicative_char_semiprime_unique_split_factor hχ hr2 (by linarith) hrough).1 hχr hnp
        have hp_le_hi : p ≤ (hi + gap) / q := le_trans hp_le (Nat.div_le_div_right hrhi)
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp, hp_le_hi⟩, hp_pr, hχp⟩, hnS, hp_dvd⟩
    rw [← Finset.card_biUnion hdisj, hunion]
  have hTm : T_m_split = (S_mm.filter (fun n => ¬ Nat.Prime n)).card :=
    hrail_exact (fun n => n) fun n hn => by
      obtain ⟨hn2, hnhi, hχ1, _, hrough⟩ := hS n hn
      exact ⟨hn2, by linarith, hχ1, fun ℓ hℓ hp => (hrough ℓ hℓ hp).1⟩
  have hTp : T_p_split = (S_mm.filter (fun n => ¬ Nat.Prime (n + gap))).card :=
    hrail_exact (fun n => n + gap) fun n hn => by
      obtain ⟨hn2, hnhi, _, hχ2, hrough⟩ := hS n hn
      exact ⟨by linarith, by linarith, hχ2, fun ℓ hℓ hp => (hrough ℓ hℓ hp).2⟩
  have hbilat := bilateral_m64_conservation_and_quadratic_covariance S_mm
    (fun n => ¬ Nat.Prime n) (fun n => ¬ Nat.Prime (n + gap))
  have hprimePair_eq : S_mm.filter (fun n => ¬ ¬ Nat.Prime n ∧ ¬ ¬ Nat.Prime (n + gap)) = S_primePair :=
    Finset.filter_congr fun _ _ => by simp only [not_not]
  have hcons : S_mm.card + S_bothComp.card = S_primePair.card + T_m_split + T_p_split := by
    have h := hbilat.2.2.1
    rw [hprimePair_eq, ← hTm, ← hTp] at h
    linarith
  have hqcov : (S_mm.card : ℤ) * (S_primePair.card : ℤ) =
      ((S_mm.card : ℤ) - (T_m_split : ℤ)) * ((S_mm.card : ℤ) - (T_p_split : ℤ)) +
      ((S_mm.card : ℤ) * (S_bothComp.card : ℤ) - (T_m_split : ℤ) * (T_p_split : ℤ)) := by
    have hcons_z : (S_mm.card : ℤ) + (S_bothComp.card : ℤ) =
        (S_primePair.card : ℤ) + (T_m_split : ℤ) + (T_p_split : ℤ) := by exact_mod_cast hcons
    have hTw_z : (S_primePair.card : ℤ) =
        (S_mm.card : ℤ) + (S_bothComp.card : ℤ) - (T_m_split : ℤ) - (T_p_split : ℤ) := by linarith
    rw [hTw_z]; ring
  exact ⟨hTm, hTp, hcons, hqcov, fun hlt => by linarith⟩

/-- **`R11.7`:** Gate 3 × Gate 4 Synergy — Exact CRT `(-1, -1)` Character-Channel Supply,
    Strict Non-Zero-Lag Autocorrelation Deficit & Multiplicative CRT Autocorrelation Factorization:
    For ANY harmonic prime set `Q` (`q ≥ 5`, `Coprime step q`, `¬ q ∣ g`) and ANY `IsPrimeQuadChar D χ`
    (`D ∉ Q`, `7 ≤ D`, `Coprime step D`, `¬ D ∣ g`), letting `P_tot = D * ∏ Q`, `f_ch` be the combined
    `0/1` indicator of `Q`-open ∧ `χ = (-1, -1)`, and `f_D` be the `D`-local `χ = (-1, -1)` indicator:
    1. **Exact Full-Period CRT Character-Channel Supply:**
       `periodicTotal P_tot f_ch = |charChannelResidues D step b₁ b₂ χ (-1) (-1)| * ∏_{q ∈ Q} (q - 2)`;
    2. **Strict Non-Extinction & Non-Triviality (`0 < S_ch < P_tot`)** plus **Strict Non-Zero-Lag Deficit (`R10.2`):**
       `P_tot * (∑_{1 ≤ d < P_tot} C_{f_ch}(d)) + S_ch^2 < P_tot * S_ch^2`;
    3. **Exact CRT Autocorrelation Factorization (validating Probe 18C):**
       `periodicAutocorr P_tot f_ch d = periodicAutocorr D f_D d * ∏_{q ∈ Q} (q - twinAutocorrForbiddenCount step g q d)`! -/
theorem gate3_gate4_crt_character_channel_supply_and_nonzero_lag_deficit
    (Q : Finset ℕ) {D step b₁ b₂ : ℕ} {χ : ℕ → ℤ}
    (hχ : IsPrimeQuadChar D χ) (hDnQ : D ∉ Q) (hD7 : 7 ≤ D)
    (hb : b₁ ≤ b₂) (hcopD : Nat.Coprime step D) (hgapD : ¬ (D ∣ (b₂ - b₁)))
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let P_tot := D * P
    let f_D : ℕ → ℕ := fun j => if χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1 then 1 else 0
    let f_ch : ℕ → ℕ := fun j =>
      if harmonicBothOpenInd Q step b₁ b₂ j = 1 ∧ χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1
      then 1 else 0
    periodicTotal P_tot f_ch = (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card * Tw ∧
    0 < periodicTotal P_tot f_ch ∧
    periodicTotal P_tot f_ch < P_tot ∧
    P_tot * (∑ d ∈ Finset.Ico 1 P_tot, periodicAutocorr P_tot f_ch d) + (periodicTotal P_tot f_ch) ^ 2 <
      P_tot * (periodicTotal P_tot f_ch) ^ 2 ∧
    (∀ d : ℕ, periodicAutocorr P_tot f_ch d =
      periodicAutocorr D f_D d *
        ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set P_tot := D * P
  set f_D : ℕ → ℕ := fun j => if χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1 then 1 else 0
  set f_ch : ℕ → ℕ := fun j =>
    if harmonicBothOpenInd Q step b₁ b₂ j = 1 ∧ χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1
    then 1 else 0
  have hQ_pr : ∀ q ∈ Q, Nat.Prime q := fun q hq => (hQ q hq).1
  have hQ'_pr : ∀ r ∈ insert D Q, Nat.Prime r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hq
    · exact hχ.hprime
    · exact hQ_pr r hq
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ_pr q hq).pos
  have hPtot_eq : ∏ r ∈ insert D Q, r = P_tot := Finset.prod_insert hDnQ
  have hPtot_pos : 0 < P_tot := Nat.mul_pos hχ.hprime.pos hP_pos
  have hχ_per_shift : ∀ (b j : ℕ), χ (step * j + b) = χ (step * (j % D) + b) := by
    intro b j
    rw [← hχ.hper (step * j + b), ← hχ.hper (step * (j % D) + b)]
    congr 1
    rw [Nat.add_mod, Nat.mul_mod step j, Nat.add_mod (step * (j % D)), Nat.mul_mod step (j % D), Nat.mod_mod]
  have hdvd_per : ∀ (b r j : ℕ), (r ∣ (step * j + b)) ↔ (r ∣ (step * (j % r) + b)) := by
    intro b r j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod (step * j) b r, Nat.mul_mod step j r,
      Nat.add_mod (step * (j % r)) b r, Nat.mul_mod step (j % r) r, Nat.mod_mod]
  -- Part 1: Exact periodicTotal P_tot f_ch via R4.2 crt_periodic_filter_card_prod (insert D Q)
  have htot : periodicTotal P_tot f_ch = (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card * Tw := by
    set F : ℕ → ℕ → Prop := fun r j =>
      if r = D then χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1
      else ¬ (r ∣ (step * j + b₁)) ∧ ¬ (r ∣ (step * j + b₂))
    have hF_per : ∀ r ∈ insert D Q, ∀ j : ℕ, F r j ↔ F r (j % r) := by
      intro r _ j
      dsimp only [F]
      by_cases hD : r = D
      · subst hD; simp only [↓reduceIte, ← hχ_per_shift b₁ j, ← hχ_per_shift b₂ j]
      · simp only [eq_false hD, ↓reduceIte]
        exact and_congr (not_congr (hdvd_per b₁ r j)) (not_congr (hdvd_per b₂ r j))
    have hcrt := crt_periodic_filter_card_prod (insert D Q) hQ'_pr F hF_per
    rw [hPtot_eq, Finset.prod_insert hDnQ] at hcrt
    have hlhs : periodicTotal P_tot f_ch =
        ((Finset.range P_tot).filter (fun j => ∀ r ∈ insert D Q, F r j)).card := by
      unfold periodicTotal f_ch
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : (harmonicBothOpenInd Q step b₁ b₂ j = 1 ∧ χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1) ↔
          (∀ r ∈ insert D Q, F r j) := by
        constructor
        · rintro ⟨h1, hχ1, hχ2⟩ r hr
          dsimp only [F]
          rcases Finset.mem_insert.mp hr with rfl | hq
          · simp only [↓reduceIte]; exact ⟨hχ1, hχ2⟩
          · have hne : r ≠ D := fun h => hDnQ (h ▸ hq)
            simp only [eq_false hne, ↓reduceIte]
            unfold harmonicBothOpenInd at h1
            by_contra hnot
            have hall_f : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) :=
              fun hall => hnot (hall r hq)
            simp only [eq_false hall_f, ↓reduceIte] at h1; norm_num at h1
        · intro hall
          have hD_part := hall D (Finset.mem_insert_self D Q)
          dsimp only [F] at hD_part; simp only [↓reduceIte] at hD_part
          have hQ_part : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) := by
            intro q hq
            have h := hall q (Finset.mem_insert_of_mem hq)
            have hne : q ≠ D := fun he => hDnQ (he ▸ hq)
            dsimp only [F] at h; simp only [eq_false hne, ↓reduceIte] at h
            exact h
          refine ⟨?_, hD_part.1, hD_part.2⟩
          unfold harmonicBothOpenInd; simp only [eq_true hQ_part, ↓reduceIte]
      by_cases h : harmonicBothOpenInd Q step b₁ b₂ j = 1 ∧ χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1
      · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
      · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte]
    have hD_card : ((Finset.range D).filter (F D)).card = (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card := by
      unfold charChannelResidues; congr 1; ext j; simp only [F, Finset.mem_filter, ↓reduceIte]
    have hQ_prod : (∏ r ∈ Q, ((Finset.range r).filter (F r)).card) = Tw := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ D := fun h => hDnQ (h ▸ hr)
      have hfilt : (Finset.range r).filter (F r) =
          (Finset.range r).filter (fun j => ¬ (r ∣ (step * j + b₁)) ∧ ¬ (r ∣ (step * j + b₂))) := by
        ext j; simp only [F, Finset.mem_filter, eq_false hne, ↓reduceIte]
      rw [hfilt]
      obtain ⟨hr_pr, _, hcop_r, hgap_r⟩ := hQ r hr
      exact (affine_single_prime_full_period_counts hr_pr hcop_r hb hgap_r).2.2.2.2
    rw [hlhs, hcrt, hD_card, hQ_prod]
  -- Part 2: 0 < S_ch < P_tot & strict non-zero-lag deficit via R10.2!
  have hNmm_pos : 1 ≤ (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card :=
    (jacobsthal_prime_quad_char_sum_and_four_channel_card hχ hb hcopD hgapD).2.2.2.2 hD7
  have hNmm_lt : (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card < D := by
    have h4 := (jacobsthal_prime_quad_char_sum_and_four_channel_card hχ hb hcopD hgapD).2.2.1
    have h1 : χ (b₂ - b₁) ≤ 1 := by rcases hχ.hvals (b₂ - b₁) with h | h | h <;> linarith
    have h2 : χ (D - (b₂ - b₁) % D) ≤ 1 := by rcases hχ.hvals _ with h | h | h <;> linarith
    have hlt_z : ((charChannelResidues D step b₁ b₂ χ (-1) (-1)).card : ℤ) < (D : ℤ) := by linarith
    exact_mod_cast hlt_z
  have hTw_pos : 0 < Tw := Finset.prod_pos fun q hq => by
    have hq5 := (hQ q hq).2.1
    linarith [Nat.sub_add_cancel (show 2 ≤ q by linarith)]
  have hTw_le : Tw ≤ P := Finset.prod_le_prod fun q _ => Nat.sub_le q 2
  have htot_pos : 0 < periodicTotal P_tot f_ch := by
    rw [htot]; exact Nat.mul_pos (by linarith) hTw_pos
  have htot_lt : periodicTotal P_tot f_ch < P_tot := by
    rw [htot]
    calc (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card * Tw
        ≤ (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card * P := Nat.mul_le_mul_left _ hTw_le
      _ < D * P := Nat.mul_lt_mul_of_pos_right hNmm_lt hP_pos
  have h01 : ∀ j < P_tot, f_ch j = 0 ∨ f_ch j = 1 := by
    intro j _; dsimp only [f_ch]; split_ifs <;> simp
  have hdeficit := (autocorr_full_period_sum_and_strict_nonzero_lag_deficit hPtot_pos f_ch h01).2.2
    htot_pos htot_lt
  refine ⟨htot, htot_pos, htot_lt, hdeficit, fun d => ?_⟩
  -- Part 3: Exact CRT Autocorrelation Factorization on the (-1, -1) character channel!
  set G : ℕ → ℕ → Prop := fun r j =>
    if r = D then
      χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1 ∧
      χ (step * (j + d) + b₁) = -1 ∧ χ (step * (j + d) + b₂) = -1
    else
      ¬ (r ∣ (step * j + b₁)) ∧ ¬ (r ∣ (step * j + b₂)) ∧
      ¬ (r ∣ (step * (j + d) + b₁)) ∧ ¬ (r ∣ (step * (j + d) + b₂))
  have hG_per : ∀ r ∈ insert D Q, ∀ j : ℕ, G r j ↔ G r (j % r) := by
    intro r _ j
    dsimp only [G]
    by_cases hD : r = D
    · subst r
      simp only [↓reduceIte]
      have hs1 : χ (step * (j + d) + b₁) = χ (step * (j % D + d) + b₁) := by
        rw [← hχ.hper (step * (j + d) + b₁), ← hχ.hper (step * (j % D + d) + b₁)]
        congr 1
        rw [Nat.add_mod, Nat.mul_mod step (j + d), Nat.add_mod j d,
          Nat.add_mod (step * (j % D + d)), Nat.mul_mod step (j % D + d), Nat.add_mod (j % D) d, Nat.mod_mod]
      have hs2 : χ (step * (j + d) + b₂) = χ (step * (j % D + d) + b₂) := by
        rw [← hχ.hper (step * (j + d) + b₂), ← hχ.hper (step * (j % D + d) + b₂)]
        congr 1
        rw [Nat.add_mod, Nat.mul_mod step (j + d), Nat.add_mod j d,
          Nat.add_mod (step * (j % D + d)), Nat.mul_mod step (j % D + d), Nat.add_mod (j % D) d, Nat.mod_mod]
      rw [← hχ_per_shift b₁ j, ← hχ_per_shift b₂ j, hs1, hs2]
    · simp only [eq_false hD, ↓reduceIte]
      have hd_shift : ∀ b : ℕ, (r ∣ (step * (j + d) + b)) ↔ (r ∣ (step * (j % r + d) + b)) := by
        intro b
        rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
          Nat.add_mod, Nat.mul_mod step (j + d), Nat.add_mod j d,
          Nat.add_mod (step * (j % r + d)), Nat.mul_mod step (j % r + d), Nat.add_mod (j % r) d, Nat.mod_mod]
      exact and_congr (not_congr (hdvd_per b₁ r j))
        (and_congr (not_congr (hdvd_per b₂ r j))
          (and_congr (not_congr (hd_shift b₁)) (not_congr (hd_shift b₂))))
  have hcrt_ac := crt_periodic_filter_card_prod (insert D Q) hQ'_pr G hG_per
  rw [hPtot_eq, Finset.prod_insert hDnQ] at hcrt_ac
  have hlhs_ac : periodicAutocorr P_tot f_ch d =
      ((Finset.range P_tot).filter (fun j => ∀ r ∈ insert D Q, G r j)).card := by
    unfold periodicAutocorr
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hPtot_D : D ∣ P_tot := dvd_mul_right D P
    have hPtot_Q : ∀ q ∈ Q, q ∣ P_tot := fun q hq =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hq) D
    have hiff : (f_ch j = 1 ∧ f_ch ((j + d) % P_tot) = 1) ↔ (∀ r ∈ insert D Q, G r j) := by
      have hmod_D : ((j + d) % P_tot) % D = (j + d) % D := Nat.mod_mod_of_dvd _ hPtot_D
      have hχ_s1 : χ (step * ((j + d) % P_tot) + b₁) = χ (step * (j + d) + b₁) := by
        rw [hχ_per_shift b₁ ((j + d) % P_tot), hmod_D, ← hχ_per_shift b₁ (j + d)]
      have hχ_s2 : χ (step * ((j + d) % P_tot) + b₂) = χ (step * (j + d) + b₂) := by
        rw [hχ_per_shift b₂ ((j + d) % P_tot), hmod_D, ← hχ_per_shift b₂ (j + d)]
      have hd_q : ∀ q ∈ Q, ∀ b : ℕ,
          (q ∣ (step * ((j + d) % P_tot) + b)) ↔ (q ∣ (step * (j + d) + b)) := by
        intro q hq b
        rw [hdvd_per b q ((j + d) % P_tot), Nat.mod_mod_of_dvd _ (hPtot_Q q hq), ← hdvd_per b q (j + d)]
      have hf1 : ∀ x : ℕ, f_ch x = 1 ↔
          ((∀ q ∈ Q, ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))) ∧
           χ (step * x + b₁) = -1 ∧ χ (step * x + b₂) = -1) := by
        intro x; dsimp only [f_ch]; unfold harmonicBothOpenInd
        by_cases h1 : ∀ q ∈ Q, ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))
        · by_cases h2 : χ (step * x + b₁) = -1 ∧ χ (step * x + b₂) = -1
          · simp only [eq_true h1, eq_true h2, ↓reduceIte, and_self]
          · simp only [eq_true h1, eq_false h2, ↓reduceIte, and_false, zero_ne_one]
        · simp only [eq_false h1, ↓reduceIte, zero_ne_one, false_and]
      rw [hf1 j, hf1 ((j + d) % P_tot), hχ_s1, hχ_s2]
      constructor
      · rintro ⟨⟨hq1, hc1, hc2⟩, ⟨hq2, hc3, hc4⟩⟩ r hr
        dsimp only [G]
        rcases Finset.mem_insert.mp hr with rfl | hq
        · simp only [↓reduceIte]; exact ⟨hc1, hc2, hc3, hc4⟩
        · have hne : r ≠ D := fun h => hDnQ (h ▸ hq)
          simp only [eq_false hne, ↓reduceIte]
          exact ⟨(hq1 r hq).1, (hq1 r hq).2,
            fun h => (hq2 r hq).1 ((hd_q r hq b₁).mpr h),
            fun h => (hq2 r hq).2 ((hd_q r hq b₂).mpr h)⟩
      · intro hall
        have hD_p := hall D (Finset.mem_insert_self D Q)
        dsimp only [G] at hD_p; simp only [↓reduceIte] at hD_p
        refine ⟨⟨fun q hq => ?_, hD_p.1, hD_p.2.1⟩, ⟨fun q hq => ?_, hD_p.2.2.1, hD_p.2.2.2⟩⟩
        · have hq_p := hall q (Finset.mem_insert_of_mem hq)
          have hne : q ≠ D := fun h => hDnQ (h ▸ hq)
          dsimp only [G] at hq_p; simp only [eq_false hne, ↓reduceIte] at hq_p
          exact ⟨hq_p.1, hq_p.2.1⟩
        · have hq_p := hall q (Finset.mem_insert_of_mem hq)
          have hne : q ≠ D := fun h => hDnQ (h ▸ hq)
          dsimp only [G] at hq_p; simp only [eq_false hne, ↓reduceIte] at hq_p
          exact ⟨fun h => hq_p.2.2.1 ((hd_q q hq b₁).mp h), fun h => hq_p.2.2.2 ((hd_q q hq b₂).mp h)⟩
    have hf01 : f_ch j * f_ch ((j + d) % P_tot) =
        if f_ch j = 1 ∧ f_ch ((j + d) % P_tot) = 1 then 1 else 0 := by
      rcases h01 j (Finset.mem_range.mp hj) with h1 | h1 <;>
        rcases h01 ((j + d) % P_tot) (Nat.mod_lt _ hPtot_pos) with h2 | h2 <;>
        simp [h1, h2]
    rw [hf01]
    by_cases h : f_ch j = 1 ∧ f_ch ((j + d) % P_tot) = 1
    · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
    · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte]
  have hD_ac : ((Finset.range D).filter (G D)).card = periodicAutocorr D f_D d := by
    unfold periodicAutocorr
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hχ_s1 : χ (step * ((j + d) % D) + b₁) = χ (step * (j + d) + b₁) := by
      rw [hχ_per_shift b₁ ((j + d) % D), Nat.mod_mod, ← hχ_per_shift b₁ (j + d)]
    have hχ_s2 : χ (step * ((j + d) % D) + b₂) = χ (step * (j + d) + b₂) := by
      rw [hχ_per_shift b₂ ((j + d) % D), Nat.mod_mod, ← hχ_per_shift b₂ (j + d)]
    dsimp only [G, f_D]
    simp only [↓reduceIte, hχ_s1, hχ_s2]
    by_cases ha : χ (step * j + b₁) = -1 <;> by_cases hb' : χ (step * j + b₂) = -1 <;>
      by_cases hc : χ (step * (j + d) + b₁) = -1 <;> by_cases hd' : χ (step * (j + d) + b₂) = -1 <;>
      simp [ha, hb', hc, hd']
  have hQ_ac : (∏ r ∈ Q, ((Finset.range r).filter (G r)).card) =
      ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hne : r ≠ D := fun h => hDnQ (h ▸ hr)
    obtain ⟨hr_pr, hr5, hcop_r, hgap_r⟩ := hQ r hr
    have hsing_ac := closed_form_crt_twin_autocorrelation {r} (step := step) (b₁ := b₁) (b₂ := b₂)
      (d := d) hb (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact ⟨hr_pr, hr5, hcop_r, hgap_r⟩)
    rw [Finset.prod_singleton, Finset.prod_singleton] at hsing_ac
    rw [← hsing_ac]
    unfold periodicAutocorr harmonicBothOpenInd
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eq_false hne, ↓reduceIte, Finset.mem_singleton, forall_eq]
    have hd1 : (r ∣ (step * ((j + d) % r) + b₁)) ↔ (r ∣ (step * (j + d) + b₁)) := by
      rw [hdvd_per b₁ r ((j + d) % r), Nat.mod_mod, ← hdvd_per b₁ r (j + d)]
    have hd2 : (r ∣ (step * ((j + d) % r) + b₂)) ↔ (r ∣ (step * (j + d) + b₂)) := by
      rw [hdvd_per b₂ r ((j + d) % r), Nat.mod_mod, ← hdvd_per b₂ r (j + d)]
    simp only [hd1, hd2]
    by_cases ha : r ∣ (step * j + b₁) <;> by_cases hb' : r ∣ (step * j + b₂) <;>
      by_cases hc : r ∣ (step * (j + d) + b₁) <;> by_cases hd' : r ∣ (step * (j + d) + b₂) <;>
      simp [ha, hb', hc, hd']
  rw [hlhs_ac, hcrt_ac, hD_ac, hQ_ac]


end

#print axioms jacobsthal_prime_quad_char_sum_and_four_channel_card
#print axioms korial3_gate4_exact_split_prime_conservation_and_quadratic_cov
#print axioms gate3_gate4_crt_character_channel_supply_and_nonzero_lag_deficit

end ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation
