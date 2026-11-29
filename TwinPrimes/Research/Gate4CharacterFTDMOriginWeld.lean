module

public import TwinPrimes.Research.Gate3SingleHitChernoffContraction

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld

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
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SingleHitChernoffContraction

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: SINGLE-PRIME PERIODIC AMPLITUDE CEILING & ALL-2^t-TH MOMENTS (`R13.4`)
-- ============================================================================

/-- Coupled Gate 3 × Gate 4 live FTDM channel bank modulo `D * P_sel`:
    residues `r ∈ [0, D * P_sel)` with `χ(step·r + b₁) = -1`, `χ(step·r + b₂) = -1`,
    and open to every prime in `Q_sel`. -/
def charFTDMLiveChannels (D : ℕ) (χ : ℕ → ℤ) (Q_sel : Finset ℕ) (step b₁ b₂ : ℕ) : Finset ℕ :=
  (Finset.range (D * ∏ q ∈ Q_sel, q)).filter (fun r =>
    χ (step * r + b₁) = -1 ∧ χ (step * r + b₂) = -1 ∧ harmonicBothOpenInd Q_sel step b₁ b₂ r = 1)

/-- Private helper: `slidingWindowCount P L f a ≤ L` for any `0/1`-valued `f`. -/
private theorem slidingWindowCount_le_L_r13b {P L : ℕ} {f : ℕ → ℕ}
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

/-- Private helper: `harmonicBothOpenInd` is `P`-periodic. -/
private theorem harmonicBothOpenInd_per_r13b (Q : Finset ℕ) (step b₁ b₂ x : ℕ) :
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

/-- Private helper: CRT bijection `range (P₁ * P₂) ↔ range P₁ ×ˢ range P₂`. -/
private theorem sum_range_mul_crt_r13b {P₁ P₂ : ℕ} (hcop : Nat.Coprime P₁ P₂)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (F : ℕ → ℕ → ℕ) :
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

/-- **`R13.4`:** Single-Prime Exact `q`-Periodicity, Uniform Amplitude Ceiling `|Z_q| ≤ 2(q - 2)`,
    and Unconditional ALL-`2^t`-th Moment Upper Bound (`∀ t ≥ 1`):
    For ANY prime `q ≥ 5` (`Coprime step q`, `¬ q ∣ (b₂ - b₁)`), ANY `a, L : ℕ`:
    1. Exact `q`-periodicity of centered fluctuation:
       `q · N_q(a; L) - L · (q - 2) = q · N_q(a; L % q) - (L % q) · (q - 2)`;
    2. Uniform `L`-independent amplitude ceiling:
       `(q · N_q(a; L) - L · (q - 2))^2 ≤ (2 · (q - 2))^2`;
    3. Unconditional ALL-`2^t`-th central moment ceiling (`∀ t ≥ 1`):
       `M_{2^t}(q, L, f_q) ≤ (2 · (q - 2))^{2^t - 2} · Var_int(q, L, f_q)`. -/
theorem single_prime_periodic_fluctuation_bound_and_all_even_moments
    {q step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let f_q := harmonicBothOpenInd {q} step b₁ b₂
    (∀ a : ℕ, (q : ℤ) * (slidingWindowCount q L f_q a : ℤ) - (L : ℤ) * ((q - 2 : ℕ) : ℤ) =
      (q : ℤ) * (slidingWindowCount q (L % q) f_q a : ℤ) - ((L % q : ℕ) : ℤ) * ((q - 2 : ℕ) : ℤ)) ∧
    (∀ a : ℕ, ((q : ℤ) * (slidingWindowCount q L f_q a : ℤ) - (L : ℤ) * ((q - 2 : ℕ) : ℤ)) ^ 2 ≤
      (2 * ((q - 2 : ℕ) : ℤ)) ^ 2) ∧
    (∀ t : ℕ, 1 ≤ t →
      windowCentralMomentInt q L (2 ^ t) f_q ≤
        (2 * ((q - 2 : ℕ) : ℤ)) ^ (2 ^ t - 2) * windowClippingVarianceInt q L f_q) := by
  dsimp only
  rcases hq with ⟨hq_pr, hq5, hcop_s, hgap⟩
  have hq_pos : 0 < q := by linarith
  set f_q := harmonicBothOpenInd {q} step b₁ b₂
  have hf_01 : ∀ x : ℕ, f_q x = 0 ∨ f_q x = 1 := by
    intro x; unfold f_q harmonicBothOpenInd; split_ifs <;> simp
  have htot : periodicTotal q f_q = q - 2 := by
    have hcrt := harmonic_crt_exact_counts_and_periodic_non_extinction {q} step b₁ b₂
      (fun r hr => by rw [Finset.mem_singleton.mp hr]; exact ⟨hq_pr, hq5, hcop_s, hgap⟩) hb
    have hcard : (harmonicBothOpen {q} step b₁ b₂).card = q - 2 := by
      simpa only [Finset.prod_singleton] using hcrt.1
    unfold periodicTotal f_q harmonicBothOpenInd
    rw [Finset.sum_boole, Nat.cast_id]
    simpa only [harmonicBothOpen, Finset.prod_singleton] using hcard
  have hfull_block : ∀ a : ℕ, slidingWindowCount q q f_q a = q - 2 := by
    intro a
    unfold slidingWindowCount
    rw [Finset.sum_congr rfl fun i _ => by rw [add_comm a i], sum_range_cyclic_shift hq_pos a f_q]
    exact htot
  have hper_L : ∀ a : ℕ, (q : ℤ) * (slidingWindowCount q L f_q a : ℤ) - (L : ℤ) * ((q - 2 : ℕ) : ℤ) =
      (q : ℤ) * (slidingWindowCount q (L % q) f_q a : ℤ) - ((L % q : ℕ) : ℤ) * ((q - 2 : ℕ) : ℤ) := by
    intro a
    have hwin_div : ∀ k r : ℕ, slidingWindowCount q (k * q + r) f_q a =
        k * (q - 2) + slidingWindowCount q r f_q a := by
      intro k r
      induction k with
      | zero => simp
      | succ k ih =>
        have hrew : (k + 1) * q + r = (k * q + r) + q := by ring
        rw [hrew]
        conv_lhs => unfold slidingWindowCount
        rw [Finset.sum_range_add]
        have htail : (∑ x ∈ Finset.range q, f_q ((a + (k * q + r + x)) % q)) = q - 2 := by
          have : (∑ x ∈ Finset.range q, f_q ((a + (k * q + r + x)) % q)) =
              slidingWindowCount q q f_q (a + (k * q + r)) := by
            unfold slidingWindowCount
            exact Finset.sum_congr rfl fun x _ => by rw [← add_assoc]
          rw [this, hfull_block]
        have hhead : (∑ x ∈ Finset.range (k * q + r), f_q ((a + x) % q)) =
            k * (q - 2) + slidingWindowCount q r f_q a := ih
        rw [hhead, htail]; ring
    have hdiv_mod : L = (L / q) * q + L % q := by rw [mul_comm]; exact (Nat.div_add_mod L q).symm
    have hcnt : slidingWindowCount q L f_q a = (L / q) * (q - 2) + slidingWindowCount q (L % q) f_q a := by
      conv_lhs => rw [hdiv_mod]
      exact hwin_div (L / q) (L % q)
    rw [hcnt]
    conv_lhs => arg 2; rw [hdiv_mod]
    push_cast; ring
  have hamp : ∀ a : ℕ,
      ((q : ℤ) * (slidingWindowCount q L f_q a : ℤ) - (L : ℤ) * ((q - 2 : ℕ) : ℤ)) ^ 2 ≤
        (2 * ((q - 2 : ℕ) : ℤ)) ^ 2 := by
    intro a
    rw [hper_L a]
    set r := L % q
    have hr_lt : r < q := Nat.mod_lt L hq_pos
    set N := slidingWindowCount q r f_q a
    have hinj : Set.InjOn (fun j => (a + j) % q) (Finset.range r) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hj₁_lt : j₁ < q := lt_trans (Finset.mem_range.mp hj₁) hr_lt
      have hj₂_lt : j₂ < q := lt_trans (Finset.mem_range.mp hj₂) hr_lt
      have hz1 : ((a + j₁ : ℕ) : ℤ) % (q : ℤ) = ((a + j₂ : ℕ) : ℤ) % (q : ℤ) := by
        exact_mod_cast heq
      have h0 : (q : ℤ) ∣ (((a + j₂ : ℕ) : ℤ) - ((a + j₁ : ℕ) : ℤ)) :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, ← hz1, sub_self, Int.zero_emod])
      have hrew : ((a + j₂ : ℕ) : ℤ) - ((a + j₁ : ℕ) : ℤ) = (j₂ : ℤ) - (j₁ : ℤ) := by
        push_cast; ring
      have hdiff : (q : ℤ) ∣ ((j₂ : ℤ) - (j₁ : ℤ)) := by rwa [hrew] at h0
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have hle := Int.le_of_dvd (by linarith) hdiff; linarith
      · rfl
      · have hneg : (q : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := by
          rw [show (j₁ : ℤ) - (j₂ : ℤ) = -((j₂ : ℤ) - (j₁ : ℤ)) by ring]; exact dvd_neg.mpr hdiff
        have hle := Int.le_of_dvd (by linarith) hneg; linarith
    set Zset := (Finset.range q).filter (fun u => f_q u = 0)
    set Oset := (Finset.range q).filter (fun u => f_q u = 1)
    have hO_card : Oset.card = q - 2 := by
      have : periodicTotal q f_q = Oset.card := by
        unfold periodicTotal Oset
        have hterm : ∀ u ∈ Finset.range q, f_q u = if f_q u = 1 then 1 else 0 := by
          intro u _; rcases hf_01 u with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
      rw [← this, htot]
    have hZ_card : Zset.card = 2 := by
      have hdisj : Disjoint Zset Oset := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by linarith
      have hunion : Zset ∪ Oset = Finset.range q := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Zset, Oset]
        exact ⟨fun h => by rcases h with h1 | h2; exact h1.1; exact h2.1,
          fun hu => by rcases hf_01 u with h0 | h1; exact Or.inl ⟨hu, h0⟩; exact Or.inr ⟨hu, h1⟩⟩
      have hsum : Zset.card + Oset.card = q := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
      have hq2 : 2 ≤ q := by linarith
      rw [hO_card] at hsum
      exact Nat.add_right_cancel (by rw [hsum, add_comm, Nat.sub_add_cancel hq2])
    set Hset := (Finset.range r).filter (fun j => f_q ((a + j) % q) = 0)
    set Gset := (Finset.range r).filter (fun j => f_q ((a + j) % q) = 1)
    have hG_card : Gset.card = N := by
      unfold N slidingWindowCount Gset
      have hterm : ∀ j ∈ Finset.range r, f_q ((a + j) % q) = if f_q ((a + j) % q) = 1 then 1 else 0 := by
        intro j _; rcases hf_01 ((a + j) % q) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
    have hHG_sum : Hset.card + Gset.card = r := by
      have hdisj : Disjoint Hset Gset := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by linarith
      have hunion : Hset ∪ Gset = Finset.range r := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Hset, Gset]
        exact ⟨fun h => by rcases h with h1 | h2; exact h1.1; exact h2.1,
          fun hj => by rcases hf_01 ((a + j) % q) with h0 | h1; exact Or.inl ⟨hj, h0⟩; exact Or.inr ⟨hj, h1⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have hH_le2 : Hset.card ≤ 2 := by
      have himg_sub : Hset.image (fun j => (a + j) % q) ⊆ Zset := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), (Finset.mem_filter.mp hj).2⟩
      have hinjH : Set.InjOn (fun j => (a + j) % q) Hset := hinj.mono (Finset.filter_subset _ _)
      have hle := Finset.card_le_card himg_sub
      rw [Finset.card_image_of_injOn hinjH, hZ_card] at hle
      exact hle
    have hG_le_q2 : Gset.card ≤ q - 2 := by
      have himg_sub : Gset.image (fun j => (a + j) % q) ⊆ Oset := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), (Finset.mem_filter.mp hj).2⟩
      have hinjG : Set.InjOn (fun j => (a + j) % q) Gset := hinj.mono (Finset.filter_subset _ _)
      have hle := Finset.card_le_card himg_sub
      rw [Finset.card_image_of_injOn hinjG, hO_card] at hle
      exact hle
    have hZ_eq : (q : ℤ) * (N : ℤ) - (r : ℤ) * ((q - 2 : ℕ) : ℤ) =
        2 * (r : ℤ) - (q : ℤ) * (Hset.card : ℤ) := by
      have hq2 : 2 ≤ q := by linarith
      have hrN : (N : ℤ) = (r : ℤ) - (Hset.card : ℤ) := by
        have : Hset.card + N = r := by rw [← hG_card]; exact hHG_sum
        have hz : (Hset.card : ℤ) + (N : ℤ) = (r : ℤ) := by exact_mod_cast this
        linarith
      rw [hrN, Nat.cast_sub hq2]; push_cast; ring
    rw [hZ_eq]
    have hq2_z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by linarith)
    rw [hq2_z]
    have hbounds : -(2 * ((q : ℤ) - 2)) ≤ 2 * (r : ℤ) - (q : ℤ) * (Hset.card : ℤ) ∧
        2 * (r : ℤ) - (q : ℤ) * (Hset.card : ℤ) ≤ 2 * ((q : ℤ) - 2) := by
      have hN_le_q2 : N ≤ q - 2 := by rw [← hG_card]; exact hG_le_q2
      have hN_le_q2_z : (N : ℤ) ≤ (q : ℤ) - 2 := by
        have : (N : ℤ) ≤ ((q - 2 : ℕ) : ℤ) := by exact_mod_cast hN_le_q2
        linarith [hq2_z]
      have hH_le_r : Hset.card ≤ r := by linarith [hHG_sum]
      have hH_le_r_z : (Hset.card : ℤ) ≤ (r : ℤ) := by exact_mod_cast hH_le_r
      have hr_lt_z : (r : ℤ) ≤ (q : ℤ) - 1 := by
        have : r + 1 ≤ q := hr_lt
        have : (r : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast this
        linarith
      have hq5_z : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq5
      have hcases : Hset.card = 0 ∨ Hset.card = 1 ∨ Hset.card = 2 := by
        cases hH : Hset.card with
        | zero => exact Or.inl rfl
        | succ m =>
          cases m with
          | zero => exact Or.inr (Or.inl rfl)
          | succ m' =>
            cases m' with
            | zero => exact Or.inr (Or.inr rfl)
            | succ _ => rw [hH] at hH_le2; linarith
      rcases hcases with h0 | h1 | h2
      · have hr_eq_N : r = N := by rw [h0, zero_add, hG_card] at hHG_sum; exact hHG_sum.symm
        have hr_le : (r : ℤ) ≤ (q : ℤ) - 2 := by rw [hr_eq_N]; exact hN_le_q2_z
        rw [h0]; push_cast; constructor <;> linarith
      · rw [h1]; push_cast; constructor <;> linarith
      · rw [h2] at hH_le_r_z ⊢; push_cast at hH_le_r_z ⊢; constructor <;> linarith
    nlinarith [hbounds.1, hbounds.2]
  refine ⟨hper_L, hamp, fun t ht => ?_⟩
  unfold windowCentralMomentInt windowClippingVarianceInt
  rw [htot, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  set Z := (q : ℤ) * (slidingWindowCount q L f_q a : ℤ) - (L : ℤ) * ((q - 2 : ℕ) : ℤ)
  set C := 2 * ((q - 2 : ℕ) : ℤ)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h2t : 2 ^ (1 + k) = 2 * (2 ^ k - 1) + 2 := by
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by linarith)
    rw [pow_add, pow_one, Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (by linarith)]
  have hsub2 : 2 ^ (1 + k) - 2 = 2 * (2 ^ k - 1) := by rw [h2t, Nat.add_sub_cancel]
  rw [hsub2]
  calc Z ^ (2 ^ (1 + k))
      = (Z ^ 2) ^ (2 ^ k - 1) * Z ^ 2 := by rw [h2t, pow_add, pow_mul]
    _ ≤ (C ^ 2) ^ (2 ^ k - 1) * Z ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg Z) (hamp a) _) (sq_nonneg Z)
    _ = C ^ (2 * (2 ^ k - 1)) * Z ^ 2 := by rw [pow_mul]

-- ============================================================================
-- SECTION 2: GATE 3B × GATE 4 CHARACTER-CHANNEL FTDM BANK ORIGIN WELD &
--            KORIAL-3 INERT-CHAMPION TWIN-PRIME SURVIVAL BRIDGE (`R13.5`–`R13.6`)
-- ============================================================================

private theorem charFTDMLiveChannels_card_eq {D step b₁ b₂ : ℕ} {χ : ℕ → ℤ}
    (Q_sel : Finset ℕ) (hχ : IsPrimeQuadChar D χ) (hD7 : 7 ≤ D) (hD34 : χ (D - 1) = -1)
    (hb : b₁ ≤ b₂) (hcop_sD : Nat.Coprime step D) (hgap_D : ¬ (D ∣ (b₂ - b₁))) (hD_sel : D ∉ Q_sel)
    (hQsel : ∀ q ∈ Q_sel, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    4 * ((charFTDMLiveChannels D χ Q_sel step b₁ b₂).card : ℤ) =
      ((D : ℤ) - 3) * ((∏ q ∈ Q_sel, (q - 2) : ℕ) : ℤ) := by
  set P_sel := ∏ q ∈ Q_sel, q
  have hD_pos : 0 < D := by linarith
  have hPsel_pos : 0 < P_sel := Finset.prod_pos fun q hq => by have := (hQsel q hq).2.1; linarith
  have hcop : Nat.Coprime D P_sel := Nat.Coprime.prod_right fun q hq => (hχ.hprime.coprime_iff_not_dvd).mpr
    fun hd => hD_sel (((Nat.prime_dvd_prime_iff_eq hχ.hprime (hQsel q hq).1).mp hd) ▸ hq)
  let g1 : ℕ → ℕ := fun r => if χ (step * r + b₁) = -1 ∧ χ (step * r + b₂) = -1 then 1 else 0
  have hchi : ∀ b r, χ (step * (r % D) + b) = χ (step * r + b) := fun b r => by
    rw [← hχ.hper, Nat.add_mod, Nat.mul_mod step (r % D), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hχ.hper]
  have hS : (charFTDMLiveChannels D χ Q_sel step b₁ b₂).card =
      ∑ r ∈ Finset.range (D * P_sel), g1 (r % D) * harmonicBothOpenInd Q_sel step b₁ b₂ (r % P_sel) := by
    have htm : ∀ r, g1 (r % D) * harmonicBothOpenInd Q_sel step b₁ b₂ (r % P_sel) =
        if χ (step * r + b₁) = -1 ∧ χ (step * r + b₂) = -1 ∧ harmonicBothOpenInd Q_sel step b₁ b₂ r = 1 then 1 else 0 := fun r => by
      have hg : g1 (r % D) = g1 r := by dsimp only [g1]; rw [hchi b₁ r, hchi b₂ r]
      rw [hg, harmonicBothOpenInd_per_r13b]; dsimp only [g1]; unfold harmonicBothOpenInd; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun r _ => htm r, Finset.sum_boole, Nat.cast_id]; rfl
  rw [hS, sum_range_mul_crt_r13b hcop hD_pos hPsel_pos (fun a₁ a₂ => g1 a₁ * harmonicBothOpenInd Q_sel step b₁ b₂ a₂)]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : (∑ a₁ ∈ Finset.range D, g1 a₁) = (charChannelResidues D step b₁ b₂ χ (-1) (-1)).card := by
    dsimp only [g1]; rw [Finset.sum_boole, Nat.cast_id]; rfl
  have h2 : (∑ a₂ ∈ Finset.range P_sel, harmonicBothOpenInd Q_sel step b₁ b₂ a₂) = ∏ q ∈ Q_sel, (q - 2) := by
    have hcrt := (harmonic_crt_exact_counts_and_periodic_non_extinction Q_sel step b₁ b₂ hQsel hb).1
    unfold harmonicBothOpenInd; rw [Finset.sum_boole, Nat.cast_id]; simpa only [harmonicBothOpen] using hcrt
  rw [h1, h2, Nat.cast_mul, ← mul_assoc, (jacobsthal_prime_quad_char_sum_and_four_channel_card hχ hb hcop_sD hgap_D).2.2.2.1 hD34]

/-- **`R13.5`:** Gate 3B × Gate 4 Coupled Character-Channel FTDM Bank `2^t`-th Moment Origin Weld:
    For ANY odd prime `D ≥ 7` with `D ≡ 3 (mod 4)` (`IsPrimeQuadChar D χ`, `χ(D - 1) = -1`),
    ANY disjoint prime sets `Q_sel, Q_rem` (`D ∉ Q_sel`, `D ∉ Q_rem`, `q ≥ 5`), ANY `m : ℕ`,
    and modular inverse `v` (`(D * P_sel * v) % P_rem = 1 % P_rem`):
    1. Exact coupled live-channel cardinality: `4 · |charFTDMLiveChannels| = (D - 3) · Tw_sel`;
    2. Exact parallel channel-bank decomposition of Gate 4's `(-1, -1)` rough-pair window counter
       at frame-locked length `L = m · D · P_sel`;
    3. Whenever `D · P_sel ≤ P_rem`, ALL `D · P_sel` shifts mod `P_rem` are pairwise distinct;
    4. For EVERY shift `a : ℕ` (including physical Korial-3 origin `a = k_lo`!), EVERY subset
       `S_ch ⊆ charFTDMLiveChannels` with injective shifts mod `P_rem`, and EVERY `t ≥ 1`:
       - **Higher-Moment Pigeonhole:** `(m · Tw_rem)^{2^t} · |S_ch| ≤ (m · Tw_rem)^{2^t} · N_char(a) + M_{2^t, ch}`;
       - **Higher-Moment Deficit Lower Bound:**
         `P_rem · N_char(a) ≤ m · |S_ch| · Tw_rem → (m · |S_ch| · Tw_rem - P_rem · N_char(a))^{2^t} ≤ |S_ch|^{2^t - 1} · M_{2^t, ch}`! -/
theorem gate4_character_ftdm_channel_bank_higher_moment_origin_weld
    {D step b₁ b₂ m v : ℕ} {χ : ℕ → ℤ} (Q_sel Q_rem : Finset ℕ)
    (hχ : IsPrimeQuadChar D χ) (hD7 : 7 ≤ D) (hD34 : χ (D - 1) = -1)
    (hb : b₁ ≤ b₂) (hcop_sD : Nat.Coprime step D) (hgap_D : ¬ (D ∣ (b₂ - b₁)))
    (hdisj : Disjoint Q_sel Q_rem) (hD_sel : D ∉ Q_sel) (hD_rem : D ∉ Q_rem)
    (hQsel : ∀ q ∈ Q_sel, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQrem : ∀ q ∈ Q_rem, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hv : (D * (∏ q ∈ Q_sel, q) * v) % (∏ q ∈ Q_rem, q) = 1 % (∏ q ∈ Q_rem, q)) :
    let P_sel := ∏ q ∈ Q_sel, q
    let Tw_sel := ∏ q ∈ Q_sel, (q - 2)
    let P_tot_sel := D * P_sel
    let P_rem := ∏ q ∈ Q_rem, q
    let Tw_rem := ∏ q ∈ Q_rem, (q - 2)
    let S_live := charFTDMLiveChannels D χ Q_sel step b₁ b₂
    let f_ch := harmonicBothOpenInd Q_rem (step * P_tot_sel) b₁ b₂
    let f_all : ℕ → ℕ := fun j =>
      (if χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1 then 1 else 0) *
        harmonicBothOpenInd (Q_sel ∪ Q_rem) step b₁ b₂ j
    let shift : ℕ → ℕ → ℕ := fun a r =>
      ((a + (r + P_tot_sel - a % P_tot_sel) % P_tot_sel) * v) % P_rem
    (4 * (S_live.card : ℤ) = ((D : ℤ) - 3) * (Tw_sel : ℤ)) ∧
    (∀ a : ℕ, slidingWindowCount (P_tot_sel * P_rem) (m * P_tot_sel) f_all a =
      ∑ r ∈ S_live, slidingWindowCount P_rem m f_ch (shift a r)) ∧
    (P_tot_sel ≤ P_rem → ∀ a : ℕ, Set.InjOn (shift a) (Finset.range P_tot_sel)) ∧
    (∀ (a : ℕ) (S_ch : Finset ℕ) (t : ℕ), S_ch ⊆ S_live → Set.InjOn (shift a) S_ch → 1 ≤ t →
      let M_ch := windowCentralMomentInt P_rem m (2 ^ t) f_ch
      ((m : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) * (S_ch.card : ℤ) ≤
        ((m : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) * (slidingWindowCount (P_tot_sel * P_rem) (m * P_tot_sel) f_all a : ℤ) + M_ch ∧
      ((P_rem : ℤ) * (slidingWindowCount (P_tot_sel * P_rem) (m * P_tot_sel) f_all a : ℤ) ≤
          (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) →
        ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) -
          (P_rem : ℤ) * (slidingWindowCount (P_tot_sel * P_rem) (m * P_tot_sel) f_all a : ℤ)) ^ (2 ^ t) ≤
          (S_ch.card : ℤ) ^ (2 ^ t - 1) * M_ch)) := by
  dsimp only
  set P_sel := ∏ q ∈ Q_sel, q
  set Tw_sel := ∏ q ∈ Q_sel, (q - 2)
  set P_tot_sel := D * P_sel
  set P_rem := ∏ q ∈ Q_rem, q
  set Tw_rem := ∏ q ∈ Q_rem, (q - 2)
  set S_live := charFTDMLiveChannels D χ Q_sel step b₁ b₂
  set f_ch := harmonicBothOpenInd Q_rem (step * P_tot_sel) b₁ b₂
  set f_all : ℕ → ℕ := fun j =>
    (if χ (step * j + b₁) = -1 ∧ χ (step * j + b₂) = -1 then 1 else 0) *
      harmonicBothOpenInd (Q_sel ∪ Q_rem) step b₁ b₂ j
  set shift : ℕ → ℕ → ℕ := fun a r =>
    ((a + (r + P_tot_sel - a % P_tot_sel) % P_tot_sel) * v) % P_rem
  have hD_pos : 0 < D := by linarith
  have hPsel_pos : 0 < P_sel := Finset.prod_pos fun q hq => by have := (hQsel q hq).2.1; linarith
  have hPtot_pos : 0 < P_tot_sel := Nat.mul_pos hD_pos hPsel_pos
  have hPrem_pos : 0 < P_rem := Finset.prod_pos fun q hq => by have := (hQrem q hq).2.1; linarith
  have hcop_D_sel : Nat.Coprime D P_sel :=
    Nat.Coprime.prod_right fun q hq => (hχ.hprime.coprime_iff_not_dvd).mpr (fun hd =>
      hD_sel (((Nat.prime_dvd_prime_iff_eq hχ.hprime (hQsel q hq).1).mp hd) ▸ hq))
  have hcop_D_rem : Nat.Coprime D P_rem :=
    Nat.Coprime.prod_right fun q hq => (hχ.hprime.coprime_iff_not_dvd).mpr (fun hd =>
      hD_rem (((Nat.prime_dvd_prime_iff_eq hχ.hprime (hQrem q hq).1).mp hd) ▸ hq))
  have hcop_sel_rem : Nat.Coprime P_sel P_rem :=
    Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      ((hQsel p hp).1.coprime_iff_not_dvd).mpr (fun hd =>
        Finset.disjoint_left.mp hdisj hp (((Nat.prime_dvd_prime_iff_eq (hQsel p hp).1 (hQrem q hq).1).mp hd) ▸ hq))
  have hcop_tot_rem : Nat.Coprime P_tot_sel P_rem := Nat.Coprime.mul_left hcop_D_rem hcop_sel_rem
  -- Part 1: Exact coupled channel cardinality `4 * |S_live| = (D - 3) * Tw_sel`
  have hcard : 4 * (S_live.card : ℤ) = ((D : ℤ) - 3) * (Tw_sel : ℤ) :=
    charFTDMLiveChannels_card_eq Q_sel hχ hD7 hD34 hb hcop_sD hgap_D hD_sel hQsel
  -- Part 2: Exact parallel channel-bank decomposition
  have hdecomp : ∀ a : ℕ, slidingWindowCount (P_tot_sel * P_rem) (m * P_tot_sel) f_all a =
      ∑ r ∈ S_live, slidingWindowCount P_rem m f_ch (shift a r) := by
    intro a
    have hreidx : slidingWindowCount (P_tot_sel * P_rem) (m * P_tot_sel) f_all a =
        ∑ r ∈ Finset.range P_tot_sel, ∑ k ∈ Finset.range m,
          f_all ((a + (k * P_tot_sel + (r + P_tot_sel - a % P_tot_sel) % P_tot_sel)) % (P_tot_sel * P_rem)) := by
      unfold slidingWindowCount
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij
        (fun p _ => p.2 * P_tot_sel + (p.1 + P_tot_sel - a % P_tot_sel) % P_tot_sel) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨r, k⟩ hp
        obtain ⟨_, hk⟩ := Finset.mem_product.mp hp
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hd_lt : (r + P_tot_sel - a % P_tot_sel) % P_tot_sel < P_tot_sel := Nat.mod_lt _ hPtot_pos
        have h1 : (k + 1) * P_tot_sel ≤ m * P_tot_sel :=
          Nat.mul_le_mul_right P_tot_sel (Nat.succ_le_of_lt hk_lt)
        exact Finset.mem_range.mpr (by nlinarith)
      · rintro ⟨r₁, k₁⟩ hp1 ⟨r₂, k₂⟩ hp2 heq
        dsimp only at heq
        have hr₁ : r₁ < P_tot_sel := Finset.mem_range.mp (Finset.mem_product.mp hp1).1
        have hr₂ : r₂ < P_tot_sel := Finset.mem_range.mp (Finset.mem_product.mp hp2).1
        have hd₁ : (r₁ + P_tot_sel - a % P_tot_sel) % P_tot_sel < P_tot_sel := Nat.mod_lt _ hPtot_pos
        have hd₂ : (r₂ + P_tot_sel - a % P_tot_sel) % P_tot_sel < P_tot_sel := Nat.mod_lt _ hPtot_pos
        have hk : k₁ = k₂ := by
          have hdiv := congrArg (· / P_tot_sel) heq
          rw [mul_comm k₁ P_tot_sel, mul_comm k₂ P_tot_sel,
            Nat.mul_add_div hPtot_pos, Nat.mul_add_div hPtot_pos,
            Nat.div_eq_of_lt hd₁, Nat.div_eq_of_lt hd₂, add_zero, add_zero] at hdiv
          exact hdiv
        subst hk
        have hmod : (r₁ + P_tot_sel - a % P_tot_sel) % P_tot_sel =
            (r₂ + P_tot_sel - a % P_tot_sel) % P_tot_sel := by linarith
        have ha_le1 : a % P_tot_sel ≤ r₁ + P_tot_sel := by have := Nat.mod_lt a hPtot_pos; linarith
        have ha_le2 : a % P_tot_sel ≤ r₂ + P_tot_sel := by have := Nat.mod_lt a hPtot_pos; linarith
        have hadd : ((r₁ + P_tot_sel - a % P_tot_sel) + a % P_tot_sel) % P_tot_sel =
            ((r₂ + P_tot_sel - a % P_tot_sel) + a % P_tot_sel) % P_tot_sel := by
          rw [Nat.add_mod, hmod, ← Nat.add_mod]
        rw [Nat.sub_add_cancel ha_le1, Nat.sub_add_cancel ha_le2,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hadd
        exact Prod.ext hadd rfl
      · intro j hj
        have hj_lt : j < m * P_tot_sel := Finset.mem_range.mp hj
        set r := (a + j) % P_tot_sel
        have hr_lt : r < P_tot_sel := Nat.mod_lt _ hPtot_pos
        have hk_lt : j / P_tot_sel < m := (Nat.div_lt_iff_lt_mul hPtot_pos).mpr hj_lt
        refine ⟨(r, j / P_tot_sel),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr_lt, Finset.mem_range.mpr hk_lt⟩, ?_⟩
        dsimp only
        have hrem : (r + P_tot_sel - a % P_tot_sel) % P_tot_sel = j % P_tot_sel := by
          have ha_le : a % P_tot_sel ≤ r + P_tot_sel := by have := Nat.mod_lt a hPtot_pos; linarith
          have h1 : ((r + P_tot_sel - a % P_tot_sel) + a % P_tot_sel) % P_tot_sel =
              (j % P_tot_sel + a % P_tot_sel) % P_tot_sel := by
            rw [Nat.sub_add_cancel ha_le, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt,
              add_comm (j % P_tot_sel)]
            dsimp only [r]
            rw [Nat.add_mod a j P_tot_sel,
              Nat.add_mod (a % P_tot_sel) (j % P_tot_sel) P_tot_sel, Nat.mod_mod, Nat.mod_mod]
          have hle_a : a % P_tot_sel ≤ P_tot_sel := Nat.le_of_lt (Nat.mod_lt a hPtot_pos)
          have h2 : (((r + P_tot_sel - a % P_tot_sel) + a % P_tot_sel) + (P_tot_sel - a % P_tot_sel)) % P_tot_sel =
              ((j % P_tot_sel + a % P_tot_sel) + (P_tot_sel - a % P_tot_sel)) % P_tot_sel := by
            rw [Nat.add_mod, h1, ← Nat.add_mod]
          rw [add_assoc, Nat.add_sub_of_le hle_a, Nat.add_mod_right,
            add_assoc, Nat.add_sub_of_le hle_a, Nat.add_mod_right, Nat.mod_mod] at h2
          exact h2
        rw [hrem, mul_comm (j / P_tot_sel) P_tot_sel]
        exact Nat.div_add_mod j P_tot_sel
    rw [hreidx]
    have hinner : ∀ r ∈ Finset.range P_tot_sel, ∀ k : ℕ,
        f_all ((a + (k * P_tot_sel + (r + P_tot_sel - a % P_tot_sel) % P_tot_sel)) % (P_tot_sel * P_rem)) =
          (if r ∈ S_live then 1 else 0) * f_ch ((shift a r + k) % P_rem) := by
      intro r hr k
      have hr_lt : r < P_tot_sel := Finset.mem_range.mp hr
      set d := (r + P_tot_sel - a % P_tot_sel) % P_tot_sel
      set x := a + (k * P_tot_sel + d)
      have hx_mod_tot : x % P_tot_sel = r := by
        have ha_le : a % P_tot_sel ≤ r + P_tot_sel := by have := Nat.mod_lt a hPtot_pos; linarith
        have hrew : x = (a + d) + k * P_tot_sel := by dsimp only [x]; ring
        rw [hrew, Nat.add_mul_mod_self_right, Nat.add_mod]
        dsimp only [d]
        rw [Nat.mod_mod, Nat.add_mod_mod, add_comm (a % P_tot_sel), Nat.sub_add_cancel ha_le,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
      have hx_mod_rem : x % P_rem = (P_tot_sel * ((shift a r + k) % P_rem)) % P_rem := by
        dsimp only [shift]
        have h1 : P_tot_sel * ((((a + d) * v) % P_rem + k) % P_rem) % P_rem =
            (P_tot_sel * (((a + d) * v) % P_rem + k)) % P_rem := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h2 : (P_tot_sel * (((a + d) * v) % P_rem + k)) % P_rem =
            ((P_tot_sel * v) * (a + d) + k * P_tot_sel) % P_rem := by
          rw [mul_add, Nat.add_mod, Nat.mul_mod P_tot_sel (((a + d) * v) % P_rem), Nat.mod_mod,
            ← Nat.mul_mod, mul_comm P_tot_sel k,
            show P_tot_sel * ((a + d) * v) = (P_tot_sel * v) * (a + d) by ring, ← Nat.add_mod]
        have h3 : ((P_tot_sel * v) * (a + d) + k * P_tot_sel) % P_rem =
            ((a + d) + k * P_tot_sel) % P_rem := by
          rw [Nat.add_mod, Nat.mul_mod (P_tot_sel * v) (a + d), hv, ← Nat.mul_mod, one_mul, ← Nat.add_mod]
        have h4 : x = (a + d) + k * P_tot_sel := by dsimp only [x]; ring
        rw [h1, h2, h3, ← h4]
      have hchar_eq : (χ (step * (x % (P_tot_sel * P_rem)) + b₁) = -1 ∧
          χ (step * (x % (P_tot_sel * P_rem)) + b₂) = -1) ↔
          (χ (step * r + b₁) = -1 ∧ χ (step * r + b₂) = -1) := by
        have hD_dvd_tot : D ∣ P_tot_sel := dvd_mul_right D P_sel
        have hD_dvd_all : D ∣ (P_tot_sel * P_rem) := dvd_mul_of_dvd_left hD_dvd_tot P_rem
        have hmodD : (x % (P_tot_sel * P_rem)) % D = r % D := by
          rw [Nat.mod_mod_of_dvd x hD_dvd_all, ← hx_mod_tot, Nat.mod_mod_of_dvd x hD_dvd_tot]
        have hc : ∀ b, χ (step * (x % (P_tot_sel * P_rem)) + b) = χ (step * r + b) := fun b => by
          rw [← hχ.hper, Nat.add_mod, Nat.mul_mod step (x % (P_tot_sel * P_rem)), hmodD,
            ← Nat.mul_mod, ← Nat.add_mod, hχ.hper]
        rw [hc b₁, hc b₂]
      have hopen_union : harmonicBothOpenInd (Q_sel ∪ Q_rem) step b₁ b₂ (x % (P_tot_sel * P_rem)) =
          harmonicBothOpenInd Q_sel step b₁ b₂ r * f_ch ((shift a r + k) % P_rem) := by
        have hsel_eq : harmonicBothOpenInd Q_sel step b₁ b₂ (x % (P_tot_sel * P_rem)) =
            harmonicBothOpenInd Q_sel step b₁ b₂ r := by
          have hP_dvd_tot : P_sel ∣ P_tot_sel := dvd_mul_left P_sel D
          have hP_dvd_all : P_sel ∣ (P_tot_sel * P_rem) := dvd_mul_of_dvd_left hP_dvd_tot P_rem
          have hmodP : (x % (P_tot_sel * P_rem)) % P_sel = r % P_sel := by
            rw [Nat.mod_mod_of_dvd x hP_dvd_all, ← hx_mod_tot, Nat.mod_mod_of_dvd x hP_dvd_tot]
          rw [← harmonicBothOpenInd_per_r13b Q_sel, hmodP, harmonicBothOpenInd_per_r13b]
        have hrem_eq : harmonicBothOpenInd Q_rem step b₁ b₂ (x % (P_tot_sel * P_rem)) =
            f_ch ((shift a r + k) % P_rem) := by
          have hmodR : (x % (P_tot_sel * P_rem)) % P_rem = (P_tot_sel * ((shift a r + k) % P_rem)) % P_rem := by
            rw [Nat.mod_mod_of_dvd x (dvd_mul_left P_rem P_tot_sel), hx_mod_rem]
          unfold f_ch harmonicBothOpenInd
          congr 1; apply propext
          have hiff : ∀ q ∈ Q_rem, ∀ b,
              (q ∣ (step * (x % (P_tot_sel * P_rem)) + b)) ↔
              (q ∣ ((step * P_tot_sel) * ((shift a r + k) % P_rem) + b)) := by
            intro q hq b
            have hqR : q ∣ P_rem := Finset.dvd_prod_of_mem _ hq
            have h1 : (step * (x % (P_tot_sel * P_rem)) + b) % q =
                ((step * P_tot_sel) * ((shift a r + k) % P_rem) + b) % q := by
              rw [Nat.add_mod, Nat.mul_mod step (x % (P_tot_sel * P_rem)),
                ← Nat.mod_mod_of_dvd (x % (P_tot_sel * P_rem)) hqR, hmodR,
                Nat.mod_mod_of_dvd _ hqR, ← Nat.mul_mod, ← Nat.add_mod, ← mul_assoc]
            simp only [Nat.dvd_iff_mod_eq_zero, h1]
          exact ⟨fun h q hq => ⟨(hiff q hq b₁).not.mp (h q hq).1, (hiff q hq b₂).not.mp (h q hq).2⟩,
            fun h q hq => ⟨(hiff q hq b₁).not.mpr (h q hq).1, (hiff q hq b₂).not.mpr (h q hq).2⟩⟩
        have hsplit_union : ∀ y, harmonicBothOpenInd (Q_sel ∪ Q_rem) step b₁ b₂ y =
            harmonicBothOpenInd Q_sel step b₁ b₂ y * harmonicBothOpenInd Q_rem step b₁ b₂ y := by
          intro y; unfold harmonicBothOpenInd
          by_cases h1 : ∀ p ∈ Q_sel, ¬ (p ∣ (step * y + b₁)) ∧ ¬ (p ∣ (step * y + b₂))
          · by_cases h2 : ∀ p ∈ Q_rem, ¬ (p ∣ (step * y + b₁)) ∧ ¬ (p ∣ (step * y + b₂))
            · have hall : ∀ p ∈ Q_sel ∪ Q_rem, ¬ (p ∣ (step * y + b₁)) ∧ ¬ (p ∣ (step * y + b₂)) := by
                intro p hp; rcases Finset.mem_union.mp hp with h | h; exact h1 p h; exact h2 p h
              simp only [eq_true hall, eq_true h1, eq_true h2, ↓reduceIte, mul_one]
            · have hall : ¬ ∀ p ∈ Q_sel ∪ Q_rem, ¬ (p ∣ (step * y + b₁)) ∧ ¬ (p ∣ (step * y + b₂)) :=
                fun h => h2 (fun p hp => h p (Finset.mem_union_right _ hp))
              simp only [eq_false hall, eq_true h1, eq_false h2, ↓reduceIte, mul_zero]
          · have hall : ¬ ∀ p ∈ Q_sel ∪ Q_rem, ¬ (p ∣ (step * y + b₁)) ∧ ¬ (p ∣ (step * y + b₂)) :=
              fun h => h1 (fun p hp => h p (Finset.mem_union_left _ hp))
            simp only [eq_false hall, eq_false h1, ↓reduceIte, zero_mul]
        rw [hsplit_union, hsel_eq, hrem_eq]
      dsimp only [f_all]
      rw [hopen_union, ← mul_assoc]
      congr 1
      by_cases hrS : r ∈ S_live
      · have hmem := (Finset.mem_filter.mp hrS).2
        have hct : χ (step * (x % (P_tot_sel * P_rem)) + b₁) = -1 ∧
            χ (step * (x % (P_tot_sel * P_rem)) + b₂) = -1 := hchar_eq.mpr ⟨hmem.1, hmem.2.1⟩
        simp only [eq_true hrS, eq_true hct, ↓reduceIte, hmem.2.2, mul_one]
      · simp only [eq_false hrS, ↓reduceIte]
        by_cases hc : χ (step * r + b₁) = -1 ∧ χ (step * r + b₂) = -1
        · have hne1 : harmonicBothOpenInd Q_sel step b₁ b₂ r ≠ 1 := fun h1 =>
            hrS (Finset.mem_filter.mpr ⟨hr, hc.1, hc.2, h1⟩)
          have h0 : harmonicBothOpenInd Q_sel step b₁ b₂ r = 0 := by
            unfold harmonicBothOpenInd at hne1 ⊢; split_ifs at hne1 ⊢ <;> simp_all
          rw [h0, mul_zero]
        · have hcf : ¬ (χ (step * (x % (P_tot_sel * P_rem)) + b₁) = -1 ∧
              χ (step * (x % (P_tot_sel * P_rem)) + b₂) = -1) := fun h => hc (hchar_eq.mp h)
          simp only [eq_false hcf, ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun k _ => hinner r hr k]
    have hfactor : ∀ r ∈ Finset.range P_tot_sel,
        (∑ k ∈ Finset.range m, (if r ∈ S_live then 1 else 0) * f_ch ((shift a r + k) % P_rem)) =
        if r ∈ S_live then slidingWindowCount P_rem m f_ch (shift a r) else 0 := by
      intro r _
      by_cases hrS : r ∈ S_live
      · simp only [eq_true hrS, ↓reduceIte, one_mul]; rfl
      · simp only [eq_false hrS, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hfactor, ← Finset.sum_filter]
    have hfilt : (Finset.range P_tot_sel).filter (fun r => r ∈ S_live) = S_live := by
      ext r; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfilt]
  -- Part 3: Injectivity of `shift a` on `range P_tot_sel` whenever `P_tot_sel ≤ P_rem`
  have hinj_all : P_tot_sel ≤ P_rem → ∀ a : ℕ, Set.InjOn (shift a) (Finset.range P_tot_sel) := by
    intro hle a r₁ hr₁ r₂ hr₂ heq
    have hr₁_lt : r₁ < P_tot_sel := Finset.mem_range.mp hr₁
    have hr₂_lt : r₂ < P_tot_sel := Finset.mem_range.mp hr₂
    set d₁ := (r₁ + P_tot_sel - a % P_tot_sel) % P_tot_sel
    set d₂ := (r₂ + P_tot_sel - a % P_tot_sel) % P_tot_sel
    have hd₁_lt : d₁ < P_tot_sel := Nat.mod_lt _ hPtot_pos
    have hd₂_lt : d₂ < P_tot_sel := Nat.mod_lt _ hPtot_pos
    have heq' : ((a + d₁) * v) % P_rem = ((a + d₂) * v) % P_rem := heq
    have hmulP : (P_tot_sel * ((a + d₁) * v)) % P_rem = (P_tot_sel * ((a + d₂) * v)) % P_rem := by
      rw [Nat.mul_mod P_tot_sel ((a + d₁) * v), heq', ← Nat.mul_mod]
    have hcancel : (a + d₁) % P_rem = (a + d₂) % P_rem := by
      have h1 : P_tot_sel * ((a + d₁) * v) = (P_tot_sel * v) * (a + d₁) := by ring
      have h2 : P_tot_sel * ((a + d₂) * v) = (P_tot_sel * v) * (a + d₂) := by ring
      rw [h1, h2, Nat.mul_mod (P_tot_sel * v) (a + d₁), hv, ← Nat.mul_mod, one_mul,
        Nat.mul_mod (P_tot_sel * v) (a + d₂), hv, ← Nat.mul_mod, one_mul] at hmulP
      exact hmulP
    have hd_eq : d₁ = d₂ := by
      have h1 : d₁ < P_rem := lt_of_lt_of_le hd₁_lt hle
      have h2 : d₂ < P_rem := lt_of_lt_of_le hd₂_lt hle
      have hz : ((a + d₁ : ℕ) : ℤ) % (P_rem : ℤ) = ((a + d₂ : ℕ) : ℤ) % (P_rem : ℤ) := by
        exact_mod_cast hcancel
      have h0 : (P_rem : ℤ) ∣ (((a + d₂ : ℕ) : ℤ) - ((a + d₁ : ℕ) : ℤ)) :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, ← hz, sub_self, Int.zero_emod])
      have hrew : ((a + d₂ : ℕ) : ℤ) - ((a + d₁ : ℕ) : ℤ) = (d₂ : ℤ) - (d₁ : ℤ) := by
        push_cast; ring
      have hsub_z : (P_rem : ℤ) ∣ ((d₂ : ℤ) - (d₁ : ℤ)) := by rwa [hrew] at h0
      rcases lt_trichotomy d₁ d₂ with hlt | heq'' | hgt
      · have := Int.le_of_dvd (by linarith) hsub_z; linarith
      · exact heq''
      · have hneg : (P_rem : ℤ) ∣ ((d₁ : ℤ) - (d₂ : ℤ)) := by
          rw [show (d₁ : ℤ) - (d₂ : ℤ) = -((d₂ : ℤ) - (d₁ : ℤ)) by ring]; exact dvd_neg.mpr hsub_z
        have := Int.le_of_dvd (by linarith) hneg; linarith
    have ha_le1 : a % P_tot_sel ≤ r₁ + P_tot_sel := by have := Nat.mod_lt a hPtot_pos; linarith
    have ha_le2 : a % P_tot_sel ≤ r₂ + P_tot_sel := by have := Nat.mod_lt a hPtot_pos; linarith
    have hadd : ((r₁ + P_tot_sel - a % P_tot_sel) + a % P_tot_sel) % P_tot_sel =
        ((r₂ + P_tot_sel - a % P_tot_sel) + a % P_tot_sel) % P_tot_sel := by
      rw [Nat.add_mod (r₁ + P_tot_sel - a % P_tot_sel), Nat.add_mod (r₂ + P_tot_sel - a % P_tot_sel)]
      exact congrArg (fun u => (u + a % P_tot_sel % P_tot_sel) % P_tot_sel) hd_eq
    rw [Nat.sub_add_cancel ha_le1, Nat.sub_add_cancel ha_le2,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hadd
    exact hadd
  -- Part 4: 2^t-th Moment Pigeonhole & Deficit-to-Count Origin Lower Bounds
  have hQrem_ch : ∀ q ∈ Q_rem, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime (step * P_tot_sel) q ∧ ¬ (q ∣ (b₂ - b₁)) := by
    intro q hq
    rcases hQrem q hq with ⟨hpr, h5, hcs, hg⟩
    have hc_tot : Nat.Coprime P_tot_sel q :=
      Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem _ hq) hcop_tot_rem
    exact ⟨hpr, h5, Nat.Coprime.mul_left hcs hc_tot, hg⟩
  have hSf_ch : periodicTotal P_rem f_ch = Tw_rem := by
    have hcrt := (harmonic_crt_exact_counts_and_periodic_non_extinction Q_rem (step * P_tot_sel) b₁ b₂ hQrem_ch hb).1
    unfold periodicTotal f_ch harmonicBothOpenInd
    rw [Finset.sum_boole, Nat.cast_id]
    simpa only [harmonicBothOpen] using hcrt
  refine ⟨hcard, hdecomp, hinj_all, fun a S_ch t hSch_sub hSch_inj ht => ?_⟩
  set N_all := slidingWindowCount (P_tot_sel * P_rem) (m * P_tot_sel) f_all a
  set N_sel := ∑ r ∈ S_ch, slidingWindowCount P_rem m f_ch (shift a r)
  set M_ch := windowCentralMomentInt P_rem m (2 ^ t) f_ch
  have hNsel_le : N_sel ≤ N_all := by
    dsimp only [N_all, N_sel]; rw [hdecomp a]; exact Finset.sum_le_sum_of_subset hSch_sub
  set S_zero := (Finset.range P_rem).filter (fun u => slidingWindowCount P_rem m f_ch u = 0)
  have h12_3 := power_of_two_sum_ineq_and_higher_moment_zero_desert_bound
    S_ch (fun r => (m : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (shift a r) : ℤ))
    ht P_rem m f_ch
  have hzero_bd : (S_zero.card : ℤ) * ((m : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) ≤ M_ch := by
    have h := h12_3.2.1; rw [hSf_ch] at h; exact h
  have hpig : ((m : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) * (S_ch.card : ℤ) ≤
      ((m : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) * (N_all : ℤ) + M_ch := by
    set S_pos := S_ch.filter (fun r => 1 ≤ slidingWindowCount P_rem m f_ch (shift a r))
    set S_z := S_ch.filter (fun r => slidingWindowCount P_rem m f_ch (shift a r) = 0)
    have hcard_split : S_ch.card = S_pos.card + S_z.card := by
      have hdisj_ch : Disjoint S_pos S_z := Finset.disjoint_filter.mpr fun _ _ h1 h0 => by linarith
      have hunion_ch : S_pos ∪ S_z = S_ch := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter, S_pos, S_z]
        exact ⟨fun h => by rcases h with h1 | h2; exact h1.1; exact h2.1,
          fun hr => by
            cases h0 : slidingWindowCount P_rem m f_ch (shift a r) with
            | zero => exact Or.inr ⟨hr, rfl⟩
            | succ k => exact Or.inl ⟨hr, Nat.succ_pos k⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj_ch, hunion_ch]
    have hpos_le : S_pos.card ≤ N_sel := by
      calc S_pos.card = ∑ _r ∈ S_pos, 1 := by simp
        _ ≤ ∑ r ∈ S_pos, slidingWindowCount P_rem m f_ch (shift a r) :=
            Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
        _ ≤ N_sel := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hz_le : S_z.card ≤ S_zero.card := by
      have himg_sub : S_z.image (shift a) ⊆ S_zero := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hPrem_pos), (Finset.mem_filter.mp hr).2⟩
      have hinj_z : Set.InjOn (shift a) S_z := hSch_inj.mono (Finset.filter_subset _ _)
      have hle := Finset.card_le_card himg_sub
      rwa [Finset.card_image_of_injOn hinj_z] at hle
    have hS_le : S_ch.card ≤ N_all + S_zero.card := by linarith
    have hS_le_z : (S_ch.card : ℤ) ≤ (N_all : ℤ) + (S_zero.card : ℤ) := by exact_mod_cast hS_le
    have hc_nn : (0 : ℤ) ≤ ((m : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) :=
      pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    nlinarith [mul_le_mul_of_nonneg_left hS_le_z hc_nn, hzero_bd]
  refine ⟨hpig, fun hdef => ?_⟩
  have hsum_def : (∑ r ∈ S_ch,
      ((m : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (shift a r) : ℤ))) =
      (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (N_sel : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum]
    ring
  have h2t_even : ∀ z : ℤ, (-z) ^ (2 ^ t) = z ^ (2 ^ t) := by
    intro z
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add, pow_one, pow_mul, neg_sq, ← pow_mul]
  have himg_sub : S_ch.image (shift a) ⊆ Finset.range P_rem := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hPrem_pos)
  have hmom_sub : (∑ r ∈ S_ch,
      ((m : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (shift a r) : ℤ)) ^ (2 ^ t)) ≤ M_ch := by
    have hflip : ∀ r ∈ S_ch,
        ((m : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (shift a r) : ℤ)) ^ (2 ^ t) =
        ((P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (shift a r) : ℤ) - (m : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t) := by
      intro r _
      rw [show (m : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (shift a r) : ℤ) =
          -((P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (shift a r) : ℤ) - (m : ℤ) * (Tw_rem : ℤ)) by ring,
        h2t_even]
    rw [Finset.sum_congr rfl hflip,
      ← Finset.sum_image (f := fun u => ((P_rem : ℤ) * (slidingWindowCount P_rem m f_ch u : ℤ) - (m : ℤ) * (Tw_rem : ℤ)) ^ (2 ^ t)) hSch_inj]
    unfold M_ch windowCentralMomentInt; rw [hSf_ch]
    refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun u _ _ => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add, pow_one, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hpow_mono : ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (N_all : ℤ)) ^ (2 ^ t) ≤
      ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (N_sel : ℤ)) ^ (2 ^ t) := by
    have h1 : (0 : ℤ) ≤ (m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (N_all : ℤ) := by linarith
    have h2 : (P_rem : ℤ) * (N_sel : ℤ) ≤ (P_rem : ℤ) * (N_all : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hNsel_le) (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ h1 (by linarith) (2 ^ t)
  calc ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (N_all : ℤ)) ^ (2 ^ t)
      ≤ ((m : ℤ) * (S_ch.card : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (N_sel : ℤ)) ^ (2 ^ t) := hpow_mono
    _ = (∑ r ∈ S_ch, ((m : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (shift a r) : ℤ))) ^ (2 ^ t) := by
        rw [hsum_def]
    _ ≤ (S_ch.card : ℤ) ^ (2 ^ t - 1) * ∑ r ∈ S_ch,
          ((m : ℤ) * (Tw_rem : ℤ) - (P_rem : ℤ) * (slidingWindowCount P_rem m f_ch (shift a r) : ℤ)) ^ (2 ^ t) := h12_3.1
    _ ≤ (S_ch.card : ℤ) ^ (2 ^ t - 1) * M_ch :=
        mul_le_mul_of_nonneg_left hmom_sub (pow_nonneg (Nat.cast_nonneg _) _)

/-- **`R13.6`:** Unified Gate 3B × Gate 4 Korial-3 Origin-Pinned Twin-Prime Survival Bridge
    (with Inert-Champion Pure-`InertSmall` Reduction):
    Given ANY Korial-3 `(-1, -1)` carrier `S_mm` inside `[q^2, hi]` (`hi + gap < q^3`, `2 ≤ q`)
    equipped with ANY physical-origin lower bound `L_mm ≤ S_mm.card` (such as from `R13.5`!):
    1. **Origin-Pinned Survival Criterion:**
       `T_m_split + T_p_split < L_mm + J_both → ∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + gap)`;
    2. **Inert-Champion Pure-`InertSmall` Reduction:**
       If EVERY prime `p` with `q ≤ p ≤ √(hi + gap)` is non-split (`χ p ≠ 1`, e.g. inert `χ p = -1`),
       then `P_split_sq = ∅` identically, EVERY composite rail element in `S_mm` lies purely in
       `InertSmall`, and `InertSmall_lo + InertSmall_hi < L_mm + J_both` unconditionally produces
       a genuine twin/Polignac prime pair `(n, n + gap)` inside `[q^2, hi]`! -/
theorem gate3b_gate4_korial3_origin_pinned_twin_survival_bridge
    (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi gap L_mm : ℕ} (hχ : IsDiscreteQuadChar χ)
    (hq2 : 2 ≤ q) (hhi : hi + gap < q ^ 3) (hLmm : L_mm ≤ S_mm.card)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + gap) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + gap))) :
    let P_split := (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1)
    let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun r => Nat.Prime r ∧ χ r = -1)
    let S_lo_comp := S_mm.filter (fun n => ¬ Nat.Prime n)
    let S_hi_comp := S_mm.filter (fun n => ¬ Nat.Prime (n + gap))
    let S_bothComp := S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + gap))
    let T_m_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ n)).card
    let T_p_split := ∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ (n + gap))).card
    let InertSmall_lo := ∑ r ∈ P_inert_sq, (S_lo_comp.filter (fun n => n.minFac = r)).card
    let InertSmall_hi := ∑ r ∈ P_inert_sq, (S_hi_comp.filter (fun n => (n + gap).minFac = r)).card
    (T_m_split + T_p_split < L_mm + S_bothComp.card →
      ∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + gap)) ∧
    ((∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + gap) → Nat.Prime p → χ p ≠ 1) →
      T_m_split = InertSmall_lo ∧
      T_p_split = InertSmall_hi ∧
      (InertSmall_lo + InertSmall_hi < L_mm + S_bothComp.card →
        ∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + gap))) := by
  dsimp only
  have hS_2 : ∀ n ∈ S_mm, 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + gap) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + gap)) := by
    intro n hn
    rcases hS n hn with ⟨hqn, hnhi, hc1, hc2, hrough⟩
    exact ⟨by nlinarith, hnhi, hc1, hc2, hrough⟩
  have hcons := korial3_gate4_exact_split_prime_conservation_and_quadratic_cov S_mm hχ hhi hS_2
  have hdual := korial3_gate4_square_immunity_split_inert_duality_and_sqrt_bisection S_mm hχ hq2 hhi hS
  have hsurv :
      (∑ p ∈ (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1),
          (S_mm.filter (fun n => p ∣ n)).card) +
      (∑ p ∈ (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1),
          (S_mm.filter (fun n => p ∣ (n + gap))).card) <
        L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + gap))).card →
      ∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + gap) := by
    intro hlt
    have hpos : 1 ≤ (S_mm.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + gap))).card :=
      hcons.2.2.2.2 (lt_of_lt_of_le hlt (Nat.add_le_add_right hLmm _))
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by linarith))
    obtain ⟨hnS, hp1, hp2⟩ := Finset.mem_filter.mp hn
    exact ⟨n, hnS, hp1, hp2⟩
  refine ⟨hsurv, fun hinert => ?_⟩
  have hPsplit_empty :
      ((Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun p => Nat.Prime p ∧ χ p = 1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp ⟨hpr, h1⟩
    obtain ⟨hqp, hp_sq⟩ := Finset.mem_Icc.mp hp
    exact hinert p hqp hp_sq hpr h1
  have hTm : (∑ p ∈ (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1),
        (S_mm.filter (fun n => p ∣ n)).card) =
      ∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun r => Nat.Prime r ∧ χ r = -1),
        ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card := by
    rw [hcons.1, hdual.2.2.2.1, hPsplit_empty, Finset.sum_empty, zero_add]
  have hTp : (∑ p ∈ (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1),
        (S_mm.filter (fun n => p ∣ (n + gap))).card) =
      ∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun r => Nat.Prime r ∧ χ r = -1),
        ((S_mm.filter (fun n => ¬ Nat.Prime (n + gap))).filter (fun n => (n + gap).minFac = r)).card := by
    rw [hcons.2.1, hdual.2.2.2.2, hPsplit_empty, Finset.sum_empty, zero_add]
  refine ⟨hTm, hTp, fun hlt => hsurv (by rw [hTm, hTp]; exact hlt)⟩

/-- **`R13a → R13b` Unconditional Gate 4 Character-FTDM Exponential Chernoff Contraction Weld:**
    Wires Gate 4's character-selected FTDM live bank (`P₁ = D · P_sel`, `4 · |S_live| = (D - 3) · Tw_sel`)
    directly into `R13a`'s `single_hit_pure_nat_chernoff_contraction_and_zero_desert_bound` across `Q₂`,
    yielding the frame-locked (`L = m · D · P_sel`) uniform exponential zero-desert ceiling
    `P₂^{m · |S_live|} · |S_zero| ≤ (D · P_sel) · P₂ · (P₂ - Tw₂)^{m · |S_live|}`! -/
theorem gate4_character_ftdm_exponential_chernoff_origin_weld
    {D step b₁ b₂ L m : ℕ} {χ : ℕ → ℤ} (Q_sel Q₂ : Finset ℕ)
    (hχ : IsPrimeQuadChar D χ) (hD7 : 7 ≤ D) (hD34 : χ (D - 1) = -1)
    (hb : b₁ ≤ b₂) (hcop_sD : Nat.Coprime step D) (hgap_D : ¬ (D ∣ (b₂ - b₁)))
    (hdisj : Disjoint Q_sel Q₂) (hD_sel : D ∉ Q_sel) (hD_Q₂ : D ∉ Q₂)
    (hQsel : ∀ q ∈ Q_sel, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQ₂ : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) ∧
      ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) q d = 4) :
    let P₁ := D * ∏ q ∈ Q_sel, q; let P₂ := ∏ q ∈ Q₂, q; let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let S_live := charFTDMLiveChannels D χ Q_sel step b₁ b₂
    let f₁ : ℕ → ℕ := fun r => (if χ (step * r + b₁) = -1 ∧ χ (step * r + b₂) = -1 then 1 else 0) *
      harmonicBothOpenInd Q_sel step b₁ b₂ r
    let S_zero := (Finset.range (P₁ * P₂)).filter
      (fun a => slidingWindowCount (P₁ * P₂) L (fun j => f₁ j * harmonicBothOpenInd Q₂ step b₁ b₂ j) a = 0)
    4 * (S_live.card : ℤ) = ((D : ℤ) - 3) * ((∏ q ∈ Q_sel, (q - 2) : ℕ) : ℤ) ∧
    (P₂ ^ L * S_zero.card ≤ P₂ * singleHitZeroDesertChernoffNum P₁ L P₂ Tw₂ f₁) ∧
    (∀ N_min : ℕ, (∀ a₁ ∈ Finset.range P₁, N_min ≤ slidingWindowCount P₁ L f₁ a₁) →
      P₂ ^ N_min * S_zero.card ≤ P₁ * P₂ * (P₂ - Tw₂) ^ N_min) ∧
    (L = m * P₁ → P₂ ^ (m * S_live.card) * S_zero.card ≤ P₁ * P₂ * (P₂ - Tw₂) ^ (m * S_live.card)) := by
  dsimp only
  set P_sel := ∏ q ∈ Q_sel, q; set P₁ := D * P_sel
  set S_live := charFTDMLiveChannels D χ Q_sel step b₁ b₂
  set f₁ : ℕ → ℕ := fun r => (if χ (step * r + b₁) = -1 ∧ χ (step * r + b₂) = -1 then 1 else 0) *
    harmonicBothOpenInd Q_sel step b₁ b₂ r
  have hP₁ : 0 < P₁ := Nat.mul_pos (by linarith) (Finset.prod_pos fun q hq => by have := (hQsel q hq).2.1; linarith)
  have hf₁_01 : ∀ x, f₁ x = 0 ∨ f₁ x = 1 := fun x => by dsimp only [f₁]; unfold harmonicBothOpenInd; split_ifs <;> simp
  have hf₁_per : ∀ x, f₁ (x % P₁) = f₁ x := fun x => by
    have hchi : ∀ b, χ (step * (x % P₁) + b) = χ (step * x + b) := fun b => by
      rw [← hχ.hper, Nat.add_mod, Nat.mul_mod step (x % P₁), Nat.mod_mod_of_dvd x (dvd_mul_right D P_sel),
        ← Nat.mul_mod, ← Nat.add_mod, hχ.hper]
    have h3 : harmonicBothOpenInd Q_sel step b₁ b₂ (x % P₁) = harmonicBothOpenInd Q_sel step b₁ b₂ x := by
      rw [← harmonicBothOpenInd_per_r13b, Nat.mod_mod_of_dvd x (dvd_mul_left P_sel D), harmonicBothOpenInd_per_r13b]
    dsimp only [f₁]; rw [hchi b₁, hchi b₂, h3]
  have hQ₂_full : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime P₁ q ∧ Nat.Coprime step q ∧
      ¬ (q ∣ (b₂ - b₁)) ∧ ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) q d = 4 := fun q hq => by
    rcases hQ₂ q hq with ⟨hq_pr, hq5, hcop_s, hgap_q, htw⟩
    exact ⟨hq_pr, hq5, Nat.Coprime.mul_left ((hχ.hprime.coprime_iff_not_dvd).mpr fun hd =>
      hD_Q₂ (((Nat.prime_dvd_prime_iff_eq hχ.hprime hq_pr).mp hd) ▸ hq))
      (Nat.Coprime.prod_left fun p hp => ((hQsel p hp).1.coprime_iff_not_dvd).mpr fun hd =>
        Finset.disjoint_left.mp hdisj hp (((Nat.prime_dvd_prime_iff_eq (hQsel p hp).1 hq_pr).mp hd) ▸ hq)), hcop_s, hgap_q, htw⟩
  have hch := single_hit_pure_nat_chernoff_contraction_and_zero_desert_bound Q₂ hP₁ hf₁_01 hf₁_per hb hQ₂_full
  refine ⟨charFTDMLiveChannels_card_eq Q_sel hχ hD7 hD34 hb hcop_sD hgap_D hD_sel hQsel, hch.2.2.1, hch.2.2.2, fun hLm => ?_⟩
  refine hch.2.2.2 (m * S_live.card) fun a₁ _ => ?_
  rw [hLm]
  have hper : ∀ k, slidingWindowCount P₁ (k * P₁) f₁ a₁ = k * S_live.card := fun k => by
    induction k with
    | zero => simp [slidingWindowCount]
    | succ k ih =>
      rw [show (k + 1) * P₁ = k * P₁ + P₁ by ring]; unfold slidingWindowCount; rw [Finset.sum_range_add]
      have htl : (∑ x ∈ Finset.range P₁, f₁ ((a₁ + (k * P₁ + x)) % P₁)) = S_live.card := by
        have hs : ∀ x, f₁ ((a₁ + (k * P₁ + x)) % P₁) = f₁ ((x + a₁) % P₁) := fun x => by
          rw [show a₁ + (k * P₁ + x) = (x + a₁) + k * P₁ by ring, Nat.add_mul_mod_self_right]
        rw [Finset.sum_congr rfl fun x _ => hs x, sum_range_cyclic_shift hP₁ a₁ f₁]
        have hfx : ∀ r, f₁ r = if χ (step * r + b₁) = -1 ∧ χ (step * r + b₂) = -1 ∧
            harmonicBothOpenInd Q_sel step b₁ b₂ r = 1 then 1 else 0 := fun r => by
          dsimp only [f₁]; unfold harmonicBothOpenInd; split_ifs <;> simp_all
        rw [Finset.sum_congr rfl fun r _ => hfx r, Finset.sum_boole, Nat.cast_id]; rfl
      rw [show (∑ x ∈ Finset.range (k * P₁), f₁ ((a₁ + x) % P₁)) = k * S_live.card from ih, htl, add_mul, one_mul]
  exact (hper m).ge

end

#print axioms single_prime_periodic_fluctuation_bound_and_all_even_moments
#print axioms gate4_character_ftdm_channel_bank_higher_moment_origin_weld
#print axioms gate3b_gate4_korial3_origin_pinned_twin_survival_bridge
#print axioms gate4_character_ftdm_exponential_chernoff_origin_weld

end ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld
