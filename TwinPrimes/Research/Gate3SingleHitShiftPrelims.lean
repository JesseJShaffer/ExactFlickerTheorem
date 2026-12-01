module

public import TwinPrimes.Research.Gate3HigherMomentsInterChannelAndGate4Duality

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3SingleHitShiftPrelims

open ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr
open ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovAndOnePrimeStep
open ExactFlickerTheorem.TwinPrimes.Research.Gate3HalfResonantAndFejerBounds
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SelbergMirrorDriftAndSuperLength
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
open ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelBankSelection
open ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation
open ExactFlickerTheorem.TwinPrimes.Research.Gate3HigherMomentsInterChannelAndGate4Duality

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: SINGLE-HIT EXACT DISTRIBUTION MASTER LAW, ALL-ORDER FACTORIAL
--            MOMENTS, & PURE-ℕ EXPONENTIAL CHERNOFF CONTRACTION (`R13.1`–`R13.3`)
-- ============================================================================

/-- Pure-`ℕ` Chernoff zero-desert upper-bound numerator for adjoining a single-hit prime set
    `(P₂, Tw₂)` to a `P₁`-periodic `0/1` base indicator `f₁` over windows of length `L`:
    `∑_{a₁ < P₁} (P₂ - Tw₂)^{N₁(a₁)} * P₂^{L - N₁(a₁)}`. -/
def singleHitZeroDesertChernoffNum (P₁ L P₂ Tw₂ : ℕ) (f₁ : ℕ → ℕ) : ℕ :=
  ∑ a₁ ∈ Finset.range P₁,
    (P₂ - Tw₂) ^ (slidingWindowCount P₁ L f₁ a₁) * P₂ ^ (L - slidingWindowCount P₁ L f₁ a₁)

/-- Private helper: constructive modular inverse via `Nat.chineseRemainder`. -/
private theorem exists_nat_mod_inv_r13a {a m : ℕ} (hcop : Nat.Coprime a m) :
    ∃ v : ℕ, (a * v) % m = 1 % m := by
  set cr := Nat.chineseRemainder hcop 0 1
  have ha_dvd : a ∣ cr.val := by
    have h0 : cr.val % a = 0 % a := cr.property.1
    rw [Nat.zero_mod] at h0
    exact Nat.dvd_of_mod_eq_zero h0
  refine ⟨cr.val / a, ?_⟩
  rw [Nat.mul_div_cancel' ha_dvd]
  exact cr.property.2

/-- Private helper: `slidingWindowCount P L f a ≤ L` for any `0/1`-valued `f`. -/
theorem slidingWindowCount_le_L_of_01 {P L : ℕ} {f : ℕ → ℕ}
    (hf01 : ∀ x : ℕ, f x = 0 ∨ f x = 1) (a : ℕ) :
    slidingWindowCount P L f a ≤ L := by
  unfold slidingWindowCount
  calc ∑ j ∈ Finset.range L, f ((a + j) % P)
      ≤ ∑ _j ∈ Finset.range L, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases hf01 ((a + j) % P) with h | h
        · simp [h]
        · simp [h]
    _ = L := by simp

/-- Private helper: CRT bijection `range (P₁ * P₂) ↔ range P₁ ×ˢ range P₂` for `Nat.Coprime P₁ P₂`. -/
private theorem sum_range_mul_eq_double_sum_crt {M : Type*} [AddCommMonoid M]
    {P₁ P₂ : ℕ} (hcop : Nat.Coprime P₁ P₂) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (F : ℕ → ℕ → M) :
    (∑ a ∈ Finset.range (P₁ * P₂), F (a % P₁) (a % P₂)) =
      ∑ a₁ ∈ Finset.range P₁, ∑ a₂ ∈ Finset.range P₂, F a₁ a₂ := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun a _ => (a % P₁, a % P₂)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hP₁),
      Finset.mem_range.mpr (Nat.mod_lt a hP₂)⟩
  · intro a ha b hb heq
    have ha_lt : a < P₁ * P₂ := Finset.mem_range.mp ha
    have hb_lt : b < P₁ * P₂ := Finset.mem_range.mp hb
    have h1 : a % P₁ = b % P₁ := congrArg Prod.fst heq
    have h2 : a % P₂ = b % P₂ := congrArg Prod.snd heq
    have hmod : a ≡ b [MOD (P₁ * P₂)] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
  · rintro ⟨a₁, a₂⟩ hp
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp hp
    have ha₁_lt : a₁ < P₁ := Finset.mem_range.mp ha₁
    have ha₂_lt : a₂ < P₂ := Finset.mem_range.mp ha₂
    set cr := Nat.chineseRemainder hcop a₁ a₂
    have hlt : cr.val < P₁ * P₂ :=
      Nat.chineseRemainder_lt_mul hcop a₁ a₂ (Nat.ne_of_gt hP₁) (Nat.ne_of_gt hP₂)
    refine ⟨cr.val, Finset.mem_range.mpr hlt, Prod.ext ?_ ?_⟩
    · have h1 := cr.property.1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha₁_lt] at h1
    · have h2 := cr.property.2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha₂_lt] at h2

/-- Private helper: `harmonicBothOpenInd` factorization for `insert q Q'`. -/
theorem harmonicBothOpenInd_insert_eq_mul (q : ℕ) (Q' : Finset ℕ) (step b₁ b₂ x : ℕ) :
    harmonicBothOpenInd (insert q Q') step b₁ b₂ x =
      harmonicBothOpenInd Q' step b₁ b₂ x * harmonicBothOpenInd {q} step b₁ b₂ x := by
  unfold harmonicBothOpenInd
  by_cases h1 : ∀ p ∈ Q', ¬ (p ∣ (step * x + b₁)) ∧ ¬ (p ∣ (step * x + b₂))
  · by_cases h2 : ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))
    · have hall : ∀ p ∈ insert q Q', ¬ (p ∣ (step * x + b₁)) ∧ ¬ (p ∣ (step * x + b₂)) := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact h2
        · exact h1 p hp'
      have h2' : ∀ p ∈ ({q} : Finset ℕ), ¬ (p ∣ (step * x + b₁)) ∧ ¬ (p ∣ (step * x + b₂)) := by
        intro p hp; rw [Finset.mem_singleton.mp hp]; exact h2
      simp only [eq_true hall, eq_true h1, eq_true h2', ↓reduceIte, mul_one]
    · have hall : ¬ ∀ p ∈ insert q Q', ¬ (p ∣ (step * x + b₁)) ∧ ¬ (p ∣ (step * x + b₂)) :=
        fun h => h2 (h q (Finset.mem_insert_self q Q'))
      have h2' : ¬ ∀ p ∈ ({q} : Finset ℕ), ¬ (p ∣ (step * x + b₁)) ∧ ¬ (p ∣ (step * x + b₂)) :=
        fun h => h2 (h q (Finset.mem_singleton_self q))
      simp only [eq_false hall, eq_true h1, eq_false h2', ↓reduceIte, mul_zero]
  · have hall : ¬ ∀ p ∈ insert q Q', ¬ (p ∣ (step * x + b₁)) ∧ ¬ (p ∣ (step * x + b₂)) :=
      fun h => h1 (fun p hp => h p (Finset.mem_insert_of_mem hp))
    simp only [eq_false hall, eq_false h1, ↓reduceIte, zero_mul]

/-- Private helper: `harmonicBothOpenInd` is `P`-periodic where `P = ∏ q ∈ Q, q`. -/
theorem harmonicBothOpenInd_per (Q : Finset ℕ) (step b₁ b₂ x : ℕ) :
    harmonicBothOpenInd Q step b₁ b₂ (x % ∏ q ∈ Q, q) =
      harmonicBothOpenInd Q step b₁ b₂ x := by
  set P := ∏ q ∈ Q, q
  have hiff : ∀ q ∈ Q, ∀ b : ℕ,
      (q ∣ (step * (x % P) + b)) ↔ (q ∣ (step * x + b)) := by
    intro q hq b
    have hqP : q ∣ P := Finset.dvd_prod_of_mem _ hq
    have hmod : (step * (x % P) + b) % q = (step * x + b) % q := by
      rw [Nat.add_mod, Nat.mul_mod step (x % P), Nat.mod_mod_of_dvd x hqP,
        ← Nat.mul_mod, ← Nat.add_mod]
    simp only [Nat.dvd_iff_mod_eq_zero, hmod]
  unfold harmonicBothOpenInd
  congr 1; apply propext
  exact ⟨fun h q hq => ⟨(hiff q hq b₁).not.mp (h q hq).1, (hiff q hq b₂).not.mp (h q hq).2⟩,
    fun h q hq => ⟨(hiff q hq b₁).not.mpr (h q hq).1, (hiff q hq b₂).not.mpr (h q hq).2⟩⟩

/-- Private helper: exact single-hit master identity in any `AddCommMonoid M` via `nsmul`. -/
theorem single_hit_prime_master_nsmul {M : Type*} [AddCommMonoid M]
    {P₁ q step b₁ b₂ L : ℕ} {f₁ : ℕ → ℕ}
    (hP₁ : 0 < P₁) (hf₁_01 : ∀ x : ℕ, f₁ x = 0 ∨ f₁ x = 1)
    (hf₁_per : ∀ x : ℕ, f₁ (x % P₁) = f₁ x)
    (hcopP : Nat.Coprime P₁ q) (hb : b₁ ≤ b₂)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hsh : ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) q d = 4)
    (Φ : ℕ → M) :
    let f_q := harmonicBothOpenInd {q} step b₁ b₂
    let f₁₂ := fun a => f₁ a * f_q a
    2 * L ≤ q ∧
    (∑ a ∈ Finset.range (P₁ * q), Φ (slidingWindowCount (P₁ * q) L f₁₂ a)) =
      ∑ a₁ ∈ Finset.range P₁,
        ((q - 2 * slidingWindowCount P₁ L f₁ a₁) • Φ (slidingWindowCount P₁ L f₁ a₁) +
         (2 * slidingWindowCount P₁ L f₁ a₁) • Φ (slidingWindowCount P₁ L f₁ a₁ - 1)) := by
  dsimp only
  rcases hq with ⟨hq_pr, hq5, hcop_s, hgap⟩
  have hq_pos : 0 < q := by linarith
  set f_q := harmonicBothOpenInd {q} step b₁ b₂
  set f₁₂ : ℕ → ℕ := fun a => f₁ a * f_q a
  set g := b₂ - b₁
  obtain ⟨sinv, hsinv⟩ := exists_nat_mod_inv_r13a hcop_s
  rw [Nat.mod_eq_of_lt (by linarith : 1 < q)] at hsinv
  set r₁ := (sinv * (q - b₁ % q)) % q
  set r₂ := (sinv * (q - b₂ % q)) % q
  have hr₁_lt : r₁ < q := Nat.mod_lt _ hq_pos
  have hr₂_lt : r₂ < q := Nat.mod_lt _ hq_pos
  have hdvd_iff : ∀ (b x : ℕ), (q ∣ (step * x + b)) ↔ x % q = (sinv * (q - b % q)) % q := by
    intro b x
    constructor
    · intro hd
      have h0 : (step * x + b) % q = 0 := Nat.mod_eq_zero_of_dvd hd
      have h1 : (sinv * (step * x + b)) % q = 0 := by
        rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod]
      have h2 : (sinv * (step * x + b)) % q = (x + sinv * (b % q)) % q := by
        have : sinv * (step * x + b) = (step * sinv) * x + sinv * b := by ring
        rw [this, Nat.add_mod, Nat.mul_mod (step * sinv) x, hsinv, one_mul, Nat.mod_mod,
          Nat.mul_mod sinv b, Nat.add_mod x (sinv * (b % q)), Nat.mul_mod sinv (b % q), Nat.mod_mod]
      have h3 : (x + sinv * (b % q)) % q = 0 := by rw [← h2]; exact h1
      have h4 : ((x + sinv * (b % q)) + sinv * (q - b % q)) % q = (sinv * (q - b % q)) % q := by
        rw [Nat.add_mod, h3, zero_add, Nat.mod_mod]
      have h5 : (x + sinv * (b % q)) + sinv * (q - b % q) = x + sinv * q := by
        have hle : b % q ≤ q := Nat.le_of_lt (Nat.mod_lt b hq_pos)
        calc (x + sinv * (b % q)) + sinv * (q - b % q)
            = x + sinv * (b % q + (q - b % q)) := by ring
          _ = x + sinv * q := by rw [Nat.add_sub_of_le hle]
      rw [h5, mul_comm sinv q, Nat.add_mul_mod_self_left] at h4
      exact h4
    · intro hx
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod step x, hx, ← Nat.mul_mod,
        show step * (sinv * (q - b % q)) = (step * sinv) * (q - b % q) by ring,
        Nat.mul_mod (step * sinv), hsinv, one_mul, Nat.mod_mod]
      have hle : b % q ≤ q := Nat.le_of_lt (Nat.mod_lt b hq_pos)
      rw [Nat.mod_add_mod, Nat.sub_add_cancel hle, Nat.mod_self]
  have hr_ne : r₁ ≠ r₂ := by
    intro heq
    have h1 : q ∣ (step * r₁ + b₁) := (hdvd_iff b₁ r₁).mpr (Nat.mod_eq_of_lt hr₁_lt)
    have h2 : q ∣ (step * r₁ + b₂) := (hdvd_iff b₂ r₁).mpr (by rw [Nat.mod_eq_of_lt hr₁_lt, heq])
    have hsub : q ∣ ((step * r₁ + b₂) - (step * r₁ + b₁)) := Nat.dvd_sub h2 h1
    have hrew : (step * r₁ + b₂) - (step * r₁ + b₁) = b₂ - b₁ := Nat.add_sub_add_left (step * r₁) b₂ b₁
    rw [hrew] at hsub
    exact hgap hsub
  have hfq_val : ∀ x : ℕ, f_q x = if (x % q = r₁ ∨ x % q = r₂) then 0 else 1 := by
    intro x
    have hq_iff : (∀ p ∈ ({q} : Finset ℕ), ¬ (p ∣ (step * x + b₁)) ∧ ¬ (p ∣ (step * x + b₂))) ↔
        ¬ (x % q = r₁ ∨ x % q = r₂) := by
      simp only [Finset.mem_singleton, forall_eq, hdvd_iff b₁ x, hdvd_iff b₂ x, not_or]; rfl
    unfold f_q harmonicBothOpenInd
    by_cases h : x % q = r₁ ∨ x % q = r₂
    · have hnot : ¬ ∀ p ∈ ({q} : Finset ℕ), ¬ (p ∣ (step * x + b₁)) ∧ ¬ (p ∣ (step * x + b₂)) :=
        fun hall => hq_iff.mp hall h
      simp only [eq_true h, eq_false hnot, ↓reduceIte]
    · have hok : ∀ p ∈ ({q} : Finset ℕ), ¬ (p ∣ (step * x + b₁)) ∧ ¬ (p ∣ (step * x + b₂)) :=
        hq_iff.mpr h
      simp only [eq_false h, eq_true hok, ↓reduceIte]
  have hno_two_hits : ∀ (a₂ j₁ j₂ : ℕ), j₁ < j₂ → j₂ < L →
      ((a₂ + j₁) % q = r₁ ∨ (a₂ + j₁) % q = r₂) →
      ((a₂ + j₂) % q = r₁ ∨ (a₂ + j₂) % q = r₂) → False := by
    intro a₂ j₁ j₂ hj12 hj2L h1 h2
    set d := j₂ - j₁
    have hd_pos : 1 ≤ d := Nat.sub_pos_of_lt hj12
    have hd_lt : d < L := lt_of_le_of_lt (Nat.sub_le j₂ j₁) hj2L
    have h4 := hsh d (Finset.mem_Ico.mpr ⟨hd_pos, hd_lt⟩)
    have hndvd_d : ¬ (q ∣ d) := by
      intro hd; unfold twinAutocorrForbiddenCount at h4
      simp only [eq_true hd, ↓reduceIte] at h4; linarith
    have hndvd_pm : ¬ (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∨
        ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) := by
      intro hpm; unfold twinAutocorrForbiddenCount at h4
      simp only [eq_false hndvd_d, eq_true hpm, ↓reduceIte] at h4; linarith
    have hd_add : a₂ + j₂ = (a₂ + j₁) + d := by
      have : j₁ + d = j₂ := Nat.add_sub_of_le (Nat.le_of_lt hj12)
      linarith
    have hsame : (a₂ + j₁) % q = (a₂ + j₂) % q → False := by
      intro heq
      have hz1 : ((a₂ + j₁ : ℕ) : ℤ) % (q : ℤ) = ((a₂ + j₂ : ℕ) : ℤ) % (q : ℤ) := by
        exact_mod_cast heq
      have hzd : (q : ℤ) ∣ (((a₂ + j₂ : ℕ) : ℤ) - ((a₂ + j₁ : ℕ) : ℤ)) :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, ← hz1, sub_self, Int.zero_emod])
      have hrew : ((a₂ + j₂ : ℕ) : ℤ) - ((a₂ + j₁ : ℕ) : ℤ) = (d : ℤ) := by
        rw [hd_add, Nat.cast_add]; ring
      rw [hrew] at hzd
      exact hndvd_d (Int.natCast_dvd_natCast.mp hzd)
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · exact hsame (by rw [h1a, h2a])
    · have hd1 : (q : ℤ) ∣ ((step * (a₂ + j₁) + b₁ : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((hdvd_iff b₁ (a₂ + j₁)).mpr h1a)
      have hd2 : (q : ℤ) ∣ ((step * (a₂ + j₂) + b₂ : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((hdvd_iff b₂ (a₂ + j₂)).mpr h2b)
      have hdiff := dvd_sub hd2 hd1
      have hrew : ((step * (a₂ + j₂) + b₂ : ℕ) : ℤ) - ((step * (a₂ + j₁) + b₁ : ℕ) : ℤ) =
          (step : ℤ) * (d : ℤ) + (g : ℤ) := by
        have hg_z : (g : ℤ) = (b₂ : ℤ) - (b₁ : ℤ) := Int.ofNat_sub hb
        rw [hd_add, hg_z]; push_cast; ring
      rw [hrew] at hdiff
      exact hndvd_pm (Or.inr hdiff)
    · have hd1 : (q : ℤ) ∣ ((step * (a₂ + j₁) + b₂ : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((hdvd_iff b₂ (a₂ + j₁)).mpr h1b)
      have hd2 : (q : ℤ) ∣ ((step * (a₂ + j₂) + b₁ : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((hdvd_iff b₁ (a₂ + j₂)).mpr h2a)
      have hdiff := dvd_sub hd2 hd1
      have hrew : ((step * (a₂ + j₂) + b₁ : ℕ) : ℤ) - ((step * (a₂ + j₁) + b₂ : ℕ) : ℤ) =
          (step : ℤ) * (d : ℤ) - (g : ℤ) := by
        have hg_z : (g : ℤ) = (b₂ : ℤ) - (b₁ : ℤ) := Int.ofNat_sub hb
        rw [hd_add, hg_z]; push_cast; ring
      rw [hrew] at hdiff
      exact hndvd_pm (Or.inl hdiff)
    · exact hsame (by rw [h1b, h2b])
  -- Hit-shift map `(j, rail) ↦ a₂ ∈ range q`
  let hitShift : ℕ × ℕ → ℕ := fun p => ((if p.2 = 0 then r₁ else r₂) + q - p.1 % q) % q
  have hhit_lt : ∀ p : ℕ × ℕ, hitShift p < q := fun _ => Nat.mod_lt _ hq_pos
  have hhit_mod : ∀ p : ℕ × ℕ, (hitShift p + p.1) % q = if p.2 = 0 then r₁ else r₂ := by
    intro ⟨j, rail⟩
    dsimp only [hitShift]
    set rr := if rail = 0 then r₁ else r₂
    have hrr_lt : rr < q := by dsimp only [rr]; split_ifs <;> assumption
    have hj_le : j % q ≤ rr + q := by have := Nat.mod_lt j hq_pos; linarith
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod, Nat.sub_add_cancel hj_le,
      Nat.add_mod_right, Nat.mod_eq_of_lt hrr_lt]
  have hsolve_shift : ∀ (a₂ j rr : ℕ), a₂ < q → (a₂ + j) % q = rr → (rr + q - j % q) % q = a₂ := by
    intro a₂ j rr ha₂ hmod
    have hj_le : j % q ≤ (a₂ + j) % q + q := by have := Nat.mod_lt j hq_pos; linarith
    have hadd : ((a₂ + j) % q + q - j % q + j % q) % q = (a₂ + j % q) % q := by
      rw [Nat.sub_add_cancel hj_le, Nat.add_mod_right, Nat.mod_mod,
        Nat.add_mod a₂ j q, Nat.add_mod a₂ (j % q) q, Nat.mod_mod]
    have hle' : j % q ≤ q := Nat.le_of_lt (Nat.mod_lt j hq_pos)
    have hstep : (((a₂ + j) % q + q - j % q + j % q) + (q - j % q)) % q =
        ((a₂ + j % q) + (q - j % q)) % q := by
      rw [Nat.add_mod, hadd, ← Nat.add_mod]
    rw [add_assoc, Nat.add_sub_of_le hle', Nat.add_mod_right,
      add_assoc, Nat.add_sub_of_le hle', Nat.add_mod_right, hmod, Nat.mod_eq_of_lt ha₂] at hstep
    exact hstep
  have hlt2 : ∀ x : ℕ, x < 2 → x = 0 ∨ x = 1 := by
    intro x hx
    cases x with
    | zero => exact Or.inl rfl
    | succ y =>
      cases y with
      | zero => exact Or.inr rfl
      | succ _ => linarith
  set domH := Finset.range L ×ˢ Finset.range 2
  have hhit_inj : Set.InjOn hitShift domH := by
    rintro ⟨j₁, b₁'⟩ h1 ⟨j₂, b₂'⟩ h2 heq
    obtain ⟨hj₁, hb₁'⟩ := Finset.mem_product.mp h1
    obtain ⟨hj₂, hb₂'⟩ := Finset.mem_product.mp h2
    have hj₁_lt : j₁ < L := Finset.mem_range.mp hj₁
    have hj₂_lt : j₂ < L := Finset.mem_range.mp hj₂
    have hb₁_lt : b₁' < 2 := Finset.mem_range.mp hb₁'
    have hb₂_lt : b₂' < 2 := Finset.mem_range.mp hb₂'
    have hm1 : (hitShift (j₁, b₁') + j₁) % q = r₁ ∨ (hitShift (j₁, b₁') + j₁) % q = r₂ := by
      rw [hhit_mod (j₁, b₁')]; split_ifs <;> simp
    have hm2 : (hitShift (j₁, b₁') + j₂) % q = r₁ ∨ (hitShift (j₁, b₁') + j₂) % q = r₂ := by
      rw [heq, hhit_mod (j₂, b₂')]; split_ifs <;> simp
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact False.elim (hno_two_hits (hitShift (j₁, b₁')) j₁ j₂ hlt hj₂_lt hm1 hm2)
    · have hrr : (if b₁' = 0 then r₁ else r₂) = (if b₂' = 0 then r₁ else r₂) := by
        rw [← hhit_mod (j₁, b₁'), heq, hhit_mod (j₁, b₂')]
      rcases hlt2 b₁' hb₁_lt with rfl | rfl <;> rcases hlt2 b₂' hb₂_lt with rfl | rfl
      · rfl
      · simp at hrr; exact False.elim (hr_ne hrr)
      · simp at hrr; exact False.elim (hr_ne hrr.symm)
      · rfl
    · exact False.elim (hno_two_hits (hitShift (j₁, b₁')) j₂ j₁ hgt hj₁_lt hm2 hm1)
  set H := domH.image hitShift
  have hH_sub : H ⊆ Finset.range q := by
    intro a₂ ha₂
    rcases Finset.mem_image.mp ha₂ with ⟨p, _, rfl⟩
    exact Finset.mem_range.mpr (hhit_lt p)
  have hH_card : H.card = 2 * L := by
    rw [Finset.card_image_of_injOn hhit_inj, Finset.card_product, Finset.card_range,
      Finset.card_range, mul_comm]
  have h2L_le_q : 2 * L ≤ q := by
    have hle := Finset.card_le_card hH_sub
    rw [hH_card, Finset.card_range] at hle
    exact hle
  -- CRT factorization of `slidingWindowCount (P₁ * q) L f₁₂ a`
  have hwin_crt : ∀ a : ℕ, slidingWindowCount (P₁ * q) L f₁₂ a =
      ∑ j ∈ Finset.range L, f₁ (a % P₁ + j) * f_q (a % q + j) := by
    intro a
    unfold slidingWindowCount
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f₁₂]
    have hmod1 : (a + j) % P₁ = (a % P₁ + j) % P₁ := by
      rw [Nat.add_mod a j P₁]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    have h1 : f₁ ((a + j) % (P₁ * q)) = f₁ (a % P₁ + j) := by
      rw [← hf₁_per ((a + j) % (P₁ * q)), Nat.mod_mod_of_dvd (a + j) (dvd_mul_right P₁ q),
        hmod1, hf₁_per]
    have hfq_per : ∀ x : ℕ, f_q (x % q) = f_q x := fun x => by
      have := harmonicBothOpenInd_per {q} step b₁ b₂ x
      simpa only [Finset.prod_singleton] using this
    have hmod2 : (a + j) % q = (a % q + j) % q := by
      rw [Nat.add_mod a j q]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    have h2 : f_q ((a + j) % (P₁ * q)) = f_q (a % q + j) := by
      rw [← hfq_per ((a + j) % (P₁ * q)), Nat.mod_mod_of_dvd (a + j) (dvd_mul_left q P₁),
        hmod2, hfq_per]
    rw [h1, h2]
  have hcrt := sum_range_mul_eq_double_sum_crt hcopP hP₁ hq_pos
    (fun a₁ a₂ => Φ (∑ j ∈ Finset.range L, f₁ (a₁ + j) * f_q (a₂ + j)))
  refine ⟨h2L_le_q, ?_⟩
  rw [Finset.sum_congr rfl fun a _ => by rw [hwin_crt a], hcrt]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  set N₁ := slidingWindowCount P₁ L f₁ a₁
  have hN₁_eq : N₁ = ∑ j ∈ Finset.range L, f₁ (a₁ + j) := by
    unfold N₁ slidingWindowCount
    exact Finset.sum_congr rfl fun j _ => hf₁_per (a₁ + j)
  have hN₁_le_L : N₁ ≤ L := slidingWindowCount_le_L_of_01 hf₁_01 a₁
  rw [← Finset.sum_sdiff hH_sub]
  -- Part A: non-hit shifts `a₂ ∈ range q \ H`
  have hnonhit : ∀ a₂ ∈ Finset.range q \ H,
      (∑ j ∈ Finset.range L, f₁ (a₁ + j) * f_q (a₂ + j)) = N₁ := by
    intro a₂ ha₂
    obtain ⟨ha₂_r, ha₂_nH⟩ := Finset.mem_sdiff.mp ha₂
    have ha₂_lt : a₂ < q := Finset.mem_range.mp ha₂_r
    rw [hN₁_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hno : ¬ ((a₂ + j) % q = r₁ ∨ (a₂ + j) % q = r₂) := by
      rintro (h1 | h2)
      · have heq : hitShift (j, 0) = a₂ := by
          dsimp only [hitShift]; simp only [↓reduceIte]
          exact hsolve_shift a₂ j r₁ ha₂_lt h1
        exact ha₂_nH (Finset.mem_image.mpr ⟨(j, 0),
          Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr (by linarith)⟩, heq⟩)
      · have heq : hitShift (j, 1) = a₂ := by
          dsimp only [hitShift]; simp only [Nat.one_ne_zero, ↓reduceIte]
          exact hsolve_shift a₂ j r₂ ha₂_lt h2
        exact ha₂_nH (Finset.mem_image.mpr ⟨(j, 1),
          Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr (by linarith)⟩, heq⟩)
    rw [hfq_val]; simp only [eq_false hno, ↓reduceIte, mul_one]
  have hpartA : (∑ a₂ ∈ Finset.range q \ H, Φ (∑ j ∈ Finset.range L, f₁ (a₁ + j) * f_q (a₂ + j))) =
      (q - 2 * L) • Φ N₁ := by
    rw [Finset.sum_congr rfl fun a₂ ha₂ => by rw [hnonhit a₂ ha₂],
      Finset.sum_const, Finset.card_sdiff_of_subset hH_sub, Finset.card_range, hH_card]
  -- Part B: hit shifts `a₂ ∈ H`
  have hhit_val : ∀ p ∈ domH,
      (∑ j' ∈ Finset.range L, f₁ (a₁ + j') * f_q (hitShift p + j')) = N₁ - f₁ (a₁ + p.1) := by
    rintro ⟨j, rail⟩ hp
    obtain ⟨hj, _⟩ := Finset.mem_product.mp hp
    have hj_lt : j < L := Finset.mem_range.mp hj
    have hm_j : (hitShift (j, rail) + j) % q = r₁ ∨ (hitShift (j, rail) + j) % q = r₂ := by
      rw [hhit_mod (j, rail)]; split_ifs <;> simp
    have hfq_j : f_q (hitShift (j, rail) + j) = 0 := by
      rw [hfq_val]; simp only [eq_true hm_j, ↓reduceIte]
    have hfq_ne : ∀ j' ∈ (Finset.range L).erase j, f_q (hitShift (j, rail) + j') = 1 := by
      intro j' hj'
      have hj'_ne : j' ≠ j := (Finset.mem_erase.mp hj').1
      have hj'_lt : j' < L := Finset.mem_range.mp (Finset.mem_erase.mp hj').2
      have hno' : ¬ ((hitShift (j, rail) + j') % q = r₁ ∨ (hitShift (j, rail) + j') % q = r₂) := by
        intro hhit'
        rcases lt_or_gt_of_ne hj'_ne with hlt | hgt
        · exact hno_two_hits (hitShift (j, rail)) j' j hlt hj_lt hhit' hm_j
        · exact hno_two_hits (hitShift (j, rail)) j j' hgt hj'_lt hm_j hhit'
      rw [hfq_val]; simp only [eq_false hno', ↓reduceIte]
    rw [← Finset.add_sum_erase (Finset.range L) (fun j' => f₁ (a₁ + j') * f_q (hitShift (j, rail) + j')) hj,
      hfq_j, mul_zero, zero_add,
      Finset.sum_congr rfl fun j' hj' => by rw [hfq_ne j' hj', mul_one]]
    have hsplit : f₁ (a₁ + j) + ∑ j' ∈ (Finset.range L).erase j, f₁ (a₁ + j') = N₁ := by
      rw [hN₁_eq]; exact Finset.add_sum_erase (Finset.range L) (fun j' => f₁ (a₁ + j')) hj
    exact eq_tsub_of_add_eq (by rw [add_comm]; exact hsplit)
  have hpartB : (∑ a₂ ∈ H, Φ (∑ j' ∈ Finset.range L, f₁ (a₁ + j') * f_q (a₂ + j'))) =
      (2 * (L - N₁)) • Φ N₁ + (2 * N₁) • Φ (N₁ - 1) := by
    rw [Finset.sum_image (f := fun a₂ => Φ (∑ j' ∈ Finset.range L, f₁ (a₁ + j') * f_q (a₂ + j'))) hhit_inj]
    rw [Finset.sum_congr rfl fun p hp => by rw [hhit_val p hp]]
    rw [Finset.sum_product]
    have hpair : ∀ j ∈ Finset.range L,
        (∑ _rail ∈ Finset.range 2, Φ (N₁ - f₁ (a₁ + j))) = 2 • Φ (N₁ - f₁ (a₁ + j)) := by
      intro j _; simp
    rw [Finset.sum_congr rfl hpair]
    set S1 := (Finset.range L).filter (fun j => f₁ (a₁ + j) = 1)
    have hS1_sub : S1 ⊆ Finset.range L := Finset.filter_subset _ _
    have hS1_card : S1.card = N₁ := by
      rw [hN₁_eq, ← Finset.sum_sdiff hS1_sub]
      have hzero : (∑ j ∈ Finset.range L \ S1, f₁ (a₁ + j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot1 : f₁ (a₁ + j) ≠ 1 := fun h1 =>
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h1⟩)
        rcases hf₁_01 (a₁ + j) with h0 | h1
        · exact h0
        · exact False.elim (hnot1 h1)
      have hone : (∑ j ∈ S1, f₁ (a₁ + j)) = S1.card := by
        rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hzero, zero_add, hone]
    rw [← Finset.sum_sdiff hS1_sub]
    have hs0 : (∑ j ∈ Finset.range L \ S1, 2 • Φ (N₁ - f₁ (a₁ + j))) = (2 * (L - N₁)) • Φ N₁ := by
      have hterm : ∀ j ∈ Finset.range L \ S1, 2 • Φ (N₁ - f₁ (a₁ + j)) = 2 • Φ N₁ := by
        intro j hj
        have hnot1 : f₁ (a₁ + j) ≠ 1 := fun h1 =>
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h1⟩)
        rcases hf₁_01 (a₁ + j) with h0 | h1
        · rw [h0, Nat.sub_zero]
        · exact False.elim (hnot1 h1)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_sdiff_of_subset hS1_sub,
        Finset.card_range, hS1_card, smul_smul, mul_comm]
    have hs1 : (∑ j ∈ S1, 2 • Φ (N₁ - f₁ (a₁ + j))) = (2 * N₁) • Φ (N₁ - 1) := by
      rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2],
        Finset.sum_const, hS1_card, smul_smul, mul_comm]
    rw [hs0, hs1]
  rw [hpartA, hpartB, ← add_assoc, ← add_nsmul]
  have hcoeff : (q - 2 * L) + 2 * (L - N₁) = q - 2 * N₁ := by
    have h2N : 2 * N₁ ≤ 2 * L := by linarith
    have hsub : 2 * (L - N₁) = 2 * L - 2 * N₁ := Nat.mul_sub_left_distrib 2 L N₁
    rw [hsub]
    have h1 : (q - 2 * L) + (2 * L - 2 * N₁) + 2 * N₁ = q := by
      rw [add_assoc, Nat.sub_add_cancel h2N, Nat.sub_add_cancel h2L_le_q]
    exact eq_tsub_of_add_eq h1
  rw [hcoeff]


end

end ExactFlickerTheorem.TwinPrimes.Research.Gate3SingleHitShiftPrelims
